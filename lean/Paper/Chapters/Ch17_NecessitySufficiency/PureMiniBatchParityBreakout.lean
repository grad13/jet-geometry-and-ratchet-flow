module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Chapters.Ch17_NecessitySufficiency.XORCaseBCResolution
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.StoppedMartingaleArrival
public import Paper.Library.Common.LinearAlgebra
import Mathlib.Tactic

/-!
# Chapter 17: Pure `B = 3` Without-Replacement Mini-Batch Parity Phase-2 Breakout

Pure `B = 3` (`|B_3(r)| = 3 < 4 = N`) without-replacement single-corner-omitted mini-batch logistic SGD breakout on `{±1}²`
parity with **zero `B = 4` full-batch switch**, 100% algebraically (`0 MeasureTheory`,
`0 Filter.Tendsto`, `0 HasDerivAt`, `0 sSup`):
1. `logistic_self_bounding_and_convexity`: exact `1 - p_i ≤ ℓ_i`, linear & quadratic gradient
   self-bounding `‖g_B‖ ≤ B_Ψ L_B`, `‖g_B‖² ≤ B_Ψ² L_B`, convexity, and 1-step Lyapunov bound.
2. `uniform_pure_B3_parity_expected_arrival`: exact `E_r[L_B] = L_full` finite-horizon
   stopped supermartingale over `Fin T → Fin 4` with `0 < 1 - δ ≤ probT` arrival at `L_full ≤ ε_goal`.
3. `cyclic_pure_B3_parity_lyapunov_arrival`: 4-step cyclic Lyapunov drop `-2 η ε_goal` for
   `η B_Ψ² ≤ 1 / 4` and deterministic finite-time arrival `τ_* ≤ 4 ⌈‖θ₀ - θ_*‖² / (2 η ε_goal)⌉`.
4. `m2_pure_B3_xor_breakout_witness`: end-to-end `(M2)` discharge via `(1, m2XorCurvFeature)`.
-/

@[expose] public section
namespace Paper.Chapters.Ch17_NecessitySufficiency.PureMiniBatchParityBreakout

open scoped BigOperators
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra
open Paper.Chapters.Ch17_NecessitySufficiency.XORCaseBCResolution
open Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
  (avgT probT stoppedIter stoppedSteps)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Pure `B = 3` Single-Corner-Omitted Mini-Batch Definitions -/

/-- Per-sample binary logistic loss `ℓ_i(θ) = log(1 + exp(-y_i ⟨θ, Ψ_i⟩))`. -/
def sampleLogLoss {p : ℕ} (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) (i : Fin 4) (θ : Fin p → ℝ) : ℝ := Real.log (1 + Real.exp (-y i * (θ ⬝ᵥ Ψ i)))
/-- Per-sample logistic probability `p_i(θ) = 1 / (1 + exp(-y_i ⟨θ, Ψ_i⟩))`. -/
def sampleLogProb {p : ℕ} (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) (i : Fin 4) (θ : Fin p → ℝ) : ℝ := 1 / (1 + Real.exp (-y i * (θ ⬝ᵥ Ψ i)))
/-- Per-sample binary logistic gradient `g_i(θ) = (-(1 - p_i(θ)) y_i) • Ψ_i`. -/
def sampleLogGrad {p : ℕ} (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) (i : Fin 4) (θ : Fin p → ℝ) : Fin p → ℝ := (-(1 - sampleLogProb y Ψ i θ) * y i) • Ψ i
/-- Pure `B = 3` without-replacement single-corner-omitted mini-batch `B_3(r) = Finset.univ.erase r` (`|B_3(r)| = 3 < 4`). -/
def omittedCornerBatch3 (r : Fin 4) : Finset (Fin 4) := Finset.univ.erase r
/-- Pure `B = 3` mini-batch logistic loss `L_B(r, θ) = (1 / 3) ∑_{i ∈ B_3(r)} ℓ_i(θ)`. -/
def miniBatch3Loss {p : ℕ} (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) (r : Fin 4) (θ : Fin p → ℝ) : ℝ := (1 / 3 : ℝ) * ∑ i ∈ omittedCornerBatch3 r, sampleLogLoss y Ψ i θ
/-- Pure `B = 3` mini-batch logistic gradient `g_B(r, θ) = (1 / 3) • ∑_{i ∈ B_3(r)} g_i(θ)`. -/
def miniBatch3Grad {p : ℕ} (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) (r : Fin 4) (θ : Fin p → ℝ) : Fin p → ℝ := (1 / 3 : ℝ) • ∑ i ∈ omittedCornerBatch3 r, sampleLogGrad y Ψ i θ
/-- Full 4-point empirical parity logistic loss `L_full(θ) = (1 / 4) ∑_{i : Fin 4} ℓ_i(θ)`. -/
def fullParityLoss {p : ℕ} (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) (θ : Fin p → ℝ) : ℝ := (1 / 4 : ℝ) * ∑ i : Fin 4, sampleLogLoss y Ψ i θ
/-- One pure `B = 3` mini-batch SGD step `θ - η • g_B(r, θ)`. -/
def miniBatch3Step {p : ℕ} (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) (η : ℝ) (θ : Fin p → ℝ) (r : Fin 4) : Fin p → ℝ := θ - η • miniBatch3Grad y Ψ r θ
/-- Deterministic cyclic without-replacement B = 3 mini-batch index `r_cyc(t) = ⟨t % 4, ...⟩ : Fin 4`. -/
def cyclicBatchIdx (t : ℕ) : Fin 4 := ⟨t % 4, Nat.mod_lt t (by decide)⟩
/-- Deterministic cyclic pure `B = 3` mini-batch SGD trajectory (zero `B = 4` full-batch steps). -/
def cyclicB3Iter {p : ℕ} (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) (η : ℝ) (θ₀ : Fin p → ℝ) : ℕ → Fin p → ℝ
  | 0 => θ₀
  | t + 1 => miniBatch3Step y Ψ η (cyclicB3Iter y Ψ η θ₀ t) (cyclicBatchIdx t)
/-- Concrete 2-channel `(M2)` XOR feature map `(1, m2XorCurvFeature W z_2)` on `{±1}²`. -/
def m2XorFeatureMap (W : OrderKJetMotherWavelet) (z_2 : ℝ) (k : Fin 4) : Fin 2 → ℝ := ![1, m2XorCurvFeature W z_2 (parityInput k)]

/-! ## Section 2 — Elementary Euclidean & Logistic Algebra Primitives -/

private lemma vecNormSq_nonneg {p : ℕ} (v : Fin p → ℝ) : 0 ≤ vecNormSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
private lemma vecNorm_sq {p : ℕ} (v : Fin p → ℝ) : (vecNorm v) ^ 2 = vecNormSq v := Real.sq_sqrt (vecNormSq_nonneg v)
private lemma vecNormSq_smul {p : ℕ} (c : ℝ) (v : Fin p → ℝ) : vecNormSq (c • v) = c ^ 2 * vecNormSq v := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
private lemma vecNorm_smul {p : ℕ} (c : ℝ) (v : Fin p → ℝ) : vecNorm (c • v) = |c| * vecNorm v := by
  rw [vecNorm, vecNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]; rfl
private lemma vecNormSq_sub {p : ℕ} (u v : Fin p → ℝ) : vecNormSq (u - v) = vecNormSq u - 2 * (u ⬝ᵥ v) + vecNormSq v := by
  simp only [vecNormSq, dotProduct, Pi.sub_apply]
  rw [Finset.sum_congr rfl fun j _ => show (u j - v j) ^ 2 = u j ^ 2 - 2 * (u j * v j) + v j ^ 2 by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
private lemma abs_dotProduct_le_vecNorm_mul {p : ℕ} (u v : Fin p → ℝ) : |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := by
  unfold vecNorm; rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (vecNormSq_nonneg u)]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v)
private lemma vecNorm_add_le {p : ℕ} (u v : Fin p → ℝ) : vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hnn : 0 ≤ vecNorm u + vecNorm v := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [vecNorm, ← Real.sqrt_sq hnn]; refine Real.sqrt_le_sqrt ?_
  have hexp : vecNormSq (u + v) = vecNormSq u + 2 * (u ⬝ᵥ v) + vecNormSq v := by
    simp only [vecNormSq, dotProduct, Pi.add_apply]
    rw [Finset.sum_congr rfl fun j _ => show (u j + v j) ^ 2 = u j ^ 2 + 2 * (u j * v j) + v j ^ 2 by ring,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, add_sq, vecNorm_sq, vecNorm_sq]; linarith [(le_abs_self _).trans (abs_dotProduct_le_vecNorm_mul u v)]
private lemma vecNorm_sum_le {ι : Type*} {p : ℕ} (s : Finset ι) (f : ι → Fin p → ℝ) :
    vecNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vecNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecNorm, vecNormSq]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (vecNorm_add_le _ _).trans (add_le_add le_rfl ih)
private lemma omittedCornerBatch3_card (r : Fin 4) : (omittedCornerBatch3 r).card = 3 := by simp [omittedCornerBatch3, Finset.card_erase_of_mem (Finset.mem_univ r)]
private lemma avg_miniBatch3Loss_eq_full {p : ℕ} (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) (θ : Fin p → ℝ) :
    (1 / 4 : ℝ) * ∑ r : Fin 4, miniBatch3Loss y Ψ r θ = fullParityLoss y Ψ θ := by
  unfold miniBatch3Loss fullParityLoss omittedCornerBatch3; rw [← Finset.mul_sum]
  have her : ∀ r : Fin 4, ∑ i ∈ Finset.univ.erase r, sampleLogLoss y Ψ i θ = (∑ i : Fin 4, sampleLogLoss y Ψ i θ) - sampleLogLoss y Ψ r θ := fun r => by
    linarith [Finset.add_sum_erase Finset.univ (fun i => sampleLogLoss y Ψ i θ) (Finset.mem_univ r)]
  simp_rw [her, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
private lemma one_sub_inv_one_add_le_log {u : ℝ} (hu : 0 < u) : u / (1 + u) ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hexp : 1 / (1 + u) ≤ Real.exp (-(u / (1 + u))) := by
    have h := Real.add_one_le_exp (-(u / (1 + u))); rwa [show -(u / (1 + u)) + 1 = 1 / (1 + u) by field_simp [h1u.ne']; ring] at h
  have hlog := Real.log_le_log (one_div_pos.mpr h1u) hexp
  rw [Real.log_div one_ne_zero h1u.ne', Real.log_one, Real.log_exp] at hlog; linarith
private lemma log_one_add_exp_convex (a b : ℝ) :
    Real.log (1 + Real.exp a) - Real.log (1 + Real.exp b) ≤ (Real.exp a / (1 + Real.exp a)) * (a - b) := by
  have h1a : 0 < 1 + Real.exp a := by linarith [Real.exp_pos a]
  have h1b : 0 < 1 + Real.exp b := by linarith [Real.exp_pos b]
  set q := Real.exp a / (1 + Real.exp a); set t := b - a
  have hq0 : 0 ≤ q := (div_pos (Real.exp_pos a) h1a).le; have hq1 : q ≤ 1 := (div_le_one h1a).mpr (by linarith)
  have hcomb : 1 ≤ (1 - q) * Real.exp (-(q * t)) + q * Real.exp ((1 - q) * t) := by
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(q * t))) (sub_nonneg.mpr hq1),
              mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((1 - q) * t)) hq0]
  have hconv := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (q * t)).le
  rw [one_mul, add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, show -(q * t) + q * t = 0 by ring, Real.exp_zero, mul_one,
      show (1 - q) * t + q * t = t by ring, show 1 - q = 1 / (1 + Real.exp a) by dsimp [q]; field_simp [h1a.ne']; ring,
      show q * Real.exp t = Real.exp b / (1 + Real.exp a) by dsimp [q, t]; rw [div_mul_eq_mul_div, ← Real.exp_add, show a + (b - a) = b by ring],
      ← add_div] at hconv
  have hlog := Real.log_le_log (Real.exp_pos _) hconv; rw [Real.log_exp, Real.log_div h1b.ne' h1a.ne'] at hlog; dsimp only [t] at hlog; linarith
private lemma log_one_add_exp_lipschitz (a b : ℝ) : Real.log (1 + Real.exp a) - Real.log (1 + Real.exp b) ≤ |a - b| := by
  have h1a : 0 < 1 + Real.exp a := by linarith [Real.exp_pos a]
  exact (log_one_add_exp_convex a b).trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (div_pos (Real.exp_pos a) h1a).le).trans
    ((mul_le_mul_of_nonneg_right ((div_le_one h1a).mpr (by linarith)) (abs_nonneg _)).trans_eq (one_mul _)))
private lemma sampleLogLoss_nonneg {p : ℕ} (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) (i : Fin 4) (θ : Fin p → ℝ) : 0 ≤ sampleLogLoss y Ψ i θ :=
  Real.log_nonneg (by linarith [Real.exp_pos (-y i * (θ ⬝ᵥ Ψ i))])
private lemma miniBatch3Loss_nonneg {p : ℕ} (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) (r : Fin 4) (θ : Fin p → ℝ) : 0 ≤ miniBatch3Loss y Ψ r θ :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sampleLogLoss_nonneg y Ψ i θ)
private lemma fullParityLoss_nonneg {p : ℕ} (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) (θ : Fin p → ℝ) : 0 ≤ fullParityLoss y Ψ θ :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sampleLogLoss_nonneg y Ψ i θ)
private lemma abs_sign_eq_one {s : ℝ} (hs : s = 1 ∨ s = -1) : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num

/-! ## Section 3 — Theorem 1: Exact Logistic Self-Bounding & Convex Bregman Inequality -/

/-- **Theorem 1 (Exact Logistic Self-Bounding & Convexity for Pure `B = 3` Mini-Batches)**:
Purely algebraically (`0` calculus), proves `0 < p_i < 1`, `0 ≤ 1 - p_i ≤ ℓ_i`, linear & quadratic
gradient self-bounding `‖g_B(r, θ)‖ ≤ B_Ψ L_B(r, θ)` and `‖g_B(r, θ)‖² ≤ B_Ψ² L_B(r, θ)`,
first-order convexity, and the exact 1-step Lyapunov descent inequality for every `0 ≤ η`. -/
theorem logistic_self_bounding_and_convexity {p : ℕ}
    (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) {B_Ψ : ℝ}
    (hy : ∀ i : Fin 4, y i = 1 ∨ y i = -1) (hB : 0 ≤ B_Ψ) (hΨ : ∀ i : Fin 4, vecNormSq (Ψ i) ≤ B_Ψ ^ 2) :
    (∀ (i : Fin 4) (θ : Fin p → ℝ), 0 < sampleLogProb y Ψ i θ ∧ sampleLogProb y Ψ i θ < 1 ∧
      0 ≤ 1 - sampleLogProb y Ψ i θ ∧ 1 - sampleLogProb y Ψ i θ ≤ sampleLogLoss y Ψ i θ) ∧
    (∀ (r : Fin 4) (θ : Fin p → ℝ), vecNorm (miniBatch3Grad y Ψ r θ) ≤ B_Ψ * miniBatch3Loss y Ψ r θ ∧
      vecNormSq (miniBatch3Grad y Ψ r θ) ≤ B_Ψ ^ 2 * miniBatch3Loss y Ψ r θ) ∧
    (∀ (i : Fin 4) (θ θ_star : Fin p → ℝ), sampleLogLoss y Ψ i θ - sampleLogLoss y Ψ i θ_star ≤ sampleLogGrad y Ψ i θ ⬝ᵥ (θ - θ_star)) ∧
    (∀ (r : Fin 4) (θ θ_star : Fin p → ℝ), miniBatch3Loss y Ψ r θ - miniBatch3Loss y Ψ r θ_star ≤ miniBatch3Grad y Ψ r θ ⬝ᵥ (θ - θ_star)) ∧
    (∀ (r : Fin 4) (θ θ_star : Fin p → ℝ) (η : ℝ), 0 ≤ η →
      vecNormSq (miniBatch3Step y Ψ η θ r - θ_star) ≤
        vecNormSq (θ - θ_star) - 2 * η * (miniBatch3Loss y Ψ r θ - miniBatch3Loss y Ψ r θ_star) +
          η ^ 2 * B_Ψ ^ 2 * miniBatch3Loss y Ψ r θ) := by
  have hprob : ∀ (i : Fin 4) (θ : Fin p → ℝ), 0 < sampleLogProb y Ψ i θ ∧ sampleLogProb y Ψ i θ < 1 ∧
      0 ≤ 1 - sampleLogProb y Ψ i θ ∧ 1 - sampleLogProb y Ψ i θ ≤ sampleLogLoss y Ψ i θ := fun i θ => by
    set u := Real.exp (-y i * (θ ⬝ᵥ Ψ i))
    have hu : 0 < u := Real.exp_pos _; have h1u : 0 < 1 + u := by linarith
    have h1mp : 1 - sampleLogProb y Ψ i θ = u / (1 + u) := by change 1 - 1 / (1 + u) = u / (1 + u); field_simp [h1u.ne']; ring
    refine ⟨one_div_pos.mpr h1u, (div_lt_one h1u).mpr (by linarith), by rw [h1mp]; positivity, ?_⟩
    rw [h1mp]; exact one_sub_inv_one_add_le_log hu
  have hgrad : ∀ (r : Fin 4) (θ : Fin p → ℝ), vecNorm (miniBatch3Grad y Ψ r θ) ≤ B_Ψ * miniBatch3Loss y Ψ r θ ∧
      vecNormSq (miniBatch3Grad y Ψ r θ) ≤ B_Ψ ^ 2 * miniBatch3Loss y Ψ r θ := fun r θ => by
    have hgi : ∀ i : Fin 4, vecNorm (sampleLogGrad y Ψ i θ) ≤ (1 - sampleLogProb y Ψ i θ) * B_Ψ := fun i => by
      have hΨn : vecNorm (Ψ i) ≤ B_Ψ := by rw [vecNorm, ← Real.sqrt_sq hB]; exact Real.sqrt_le_sqrt (hΨ i)
      unfold sampleLogGrad; rw [vecNorm_smul, abs_mul, abs_neg, abs_of_nonneg (hprob i θ).2.2.1, abs_sign_eq_one (hy i), mul_one]
      exact mul_le_mul_of_nonneg_left hΨn (hprob i θ).2.2.1
    have htri : vecNorm (miniBatch3Grad y Ψ r θ) ≤ (1 / 3 : ℝ) * ∑ i ∈ omittedCornerBatch3 r, (1 - sampleLogProb y Ψ i θ) * B_Ψ := by
      unfold miniBatch3Grad; rw [vecNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      exact mul_le_mul_of_nonneg_left ((vecNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hgi i)) (by norm_num)
    have hlin : vecNorm (miniBatch3Grad y Ψ r θ) ≤ B_Ψ * miniBatch3Loss y Ψ r θ := by
      have hs := Finset.sum_le_sum (s := omittedCornerBatch3 r) fun i _ => (hprob i θ).2.2.2
      unfold miniBatch3Loss; rw [← Finset.sum_mul] at htri; nlinarith [htri, hs, hB]
    have hcap : vecNorm (miniBatch3Grad y Ψ r θ) ≤ B_Ψ := htri.trans (by
      have hle : ∑ i ∈ omittedCornerBatch3 r, (1 - sampleLogProb y Ψ i θ) * B_Ψ ≤ ∑ _i ∈ omittedCornerBatch3 r, B_Ψ :=
        Finset.sum_le_sum fun i _ => by nlinarith [(hprob i θ).1]
      have hcard : ((omittedCornerBatch3 r).card : ℝ) = 3 := by exact_mod_cast omittedCornerBatch3_card r
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at hle; linarith)
    exact ⟨hlin, by rw [← vecNorm_sq, sq, sq, mul_assoc]; exact mul_le_mul hcap hlin (Real.sqrt_nonneg _) hB⟩
  have hconv_i : ∀ (i : Fin 4) (θ θ_star : Fin p → ℝ),
      sampleLogLoss y Ψ i θ - sampleLogLoss y Ψ i θ_star ≤ sampleLogGrad y Ψ i θ ⬝ᵥ (θ - θ_star) := fun i θ θ_star => by
    set a := -y i * (θ ⬝ᵥ Ψ i); set b := -y i * (θ_star ⬝ᵥ Ψ i)
    have h1a : 0 < 1 + Real.exp a := by linarith [Real.exp_pos a]
    have h1mp : Real.exp a / (1 + Real.exp a) = 1 - sampleLogProb y Ψ i θ := by
      change Real.exp a / (1 + Real.exp a) = 1 - 1 / (1 + Real.exp a); field_simp [h1a.ne']; ring
    have hdot : (1 - sampleLogProb y Ψ i θ) * (a - b) = sampleLogGrad y Ψ i θ ⬝ᵥ (θ - θ_star) := by
      unfold sampleLogGrad; rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, sub_dotProduct]; dsimp only [a, b]; ring
    simpa only [sampleLogLoss, h1mp, hdot] using log_one_add_exp_convex a b
  have hconv_r : ∀ (r : Fin 4) (θ θ_star : Fin p → ℝ),
      miniBatch3Loss y Ψ r θ - miniBatch3Loss y Ψ r θ_star ≤ miniBatch3Grad y Ψ r θ ⬝ᵥ (θ - θ_star) := fun r θ θ_star => by
    unfold miniBatch3Loss miniBatch3Grad
    have hsd : (∑ i ∈ omittedCornerBatch3 r, sampleLogGrad y Ψ i θ) ⬝ᵥ (θ - θ_star) = ∑ i ∈ omittedCornerBatch3 r, sampleLogGrad y Ψ i θ ⬝ᵥ (θ - θ_star) := by
      simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
    rw [← mul_sub, ← Finset.sum_sub_distrib, smul_dotProduct, smul_eq_mul, hsd]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hconv_i i θ θ_star) (by norm_num)
  refine ⟨hprob, hgrad, hconv_i, hconv_r, fun r θ θ_star η hη => ?_⟩
  rw [show miniBatch3Step y Ψ η θ r - θ_star = (θ - θ_star) - η • miniBatch3Grad y Ψ r θ by unfold miniBatch3Step; ext j; simp; ring,
      vecNormSq_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm, vecNormSq_smul]
  nlinarith [hconv_r r θ θ_star, (hgrad r θ).2, sq_nonneg η]

/-! ## Section 4 — Theorem 2a: Uniform Without-Replacement `B = 3` Supermartingale Arrival -/

private lemma avgT_succ_fin4 {t : ℕ} (f : (Fin (t + 1) → Fin 4) → ℝ) :
    avgT (t + 1) f = avgT t fun ω' => (1 / 4 : ℝ) * ∑ r : Fin 4, f (Fin.snoc ω' r) := by
  let e : (Fin t → Fin 4) × Fin 4 ≃ (Fin (t + 1) → Fin 4) :=
    ⟨fun p => Fin.snoc p.1 p.2, fun ω => (fun i => ω i.castSucc, ω (Fin.last t)),
     fun p => Prod.ext (funext fun i => by simp [Fin.snoc_castSucc]) (by simp [Fin.snoc_last]),
     fun ω => funext fun i => Fin.lastCases (by simp) (fun j => by simp) i⟩
  have hsum : ∑ ω : Fin (t + 1) → Fin 4, f ω = ∑ ω' : Fin t → Fin 4, ∑ r : Fin 4, f (Fin.snoc ω' r) := by
    rw [← Fintype.sum_prod_type']; exact (Fintype.sum_equiv e (fun p => f (Fin.snoc p.1 p.2)) f (fun _ => rfl)).symm
  unfold avgT; simp only [Fintype.card_fin, Nat.cast_ofNat]; rw [hsum, ← Finset.mul_sum, pow_succ]
  have h4t : (4 : ℝ) ^ t ≠ 0 := by positivity
  field_simp [h4t]
private lemma stoppedSteps_props_local {State : Type*} (stop : State → Prop) [DecidablePred stop]
    (step : State → Fin 4 → State) (x₀ : State) :
    ∀ t ω, 0 ≤ stoppedSteps stop step x₀ t ω ∧ (¬ stop (stoppedIter stop step x₀ t ω) → stoppedSteps stop step x₀ t ω = (t : ℝ))
  | 0, _ => ⟨le_rfl, fun _ => by simp [stoppedSteps]⟩
  | t + 1, ω => by
      have ih := stoppedSteps_props_local stop step x₀ t (fun i => ω i.castSucc)
      refine ⟨add_nonneg ih.1 (by split_ifs <;> norm_num), fun hns => ?_⟩
      have hp : ¬ stop (stoppedIter stop step x₀ t (fun i => ω i.castSucc)) := fun hs => hns (by simp [stoppedIter, hs])
      simp [stoppedSteps, hp, ih.2 hp]
private lemma stopped_four_state_expected_drop {State : Type*} (stop : State → Prop) [DecidablePred stop]
    (step : State → Fin 4 → State) (x₀ : State) (Φ : State → ℝ) (c : ℝ)
    (hstep : ∀ x, ¬ stop x → (1 / 4 : ℝ) * ∑ r : Fin 4, Φ (step x r) ≤ Φ x + c) :
    ∀ t : ℕ, avgT t (fun ω => Φ (stoppedIter stop step x₀ t ω)) ≤ Φ x₀ + c * avgT t (stoppedSteps stop step x₀ t) := by
  intro t; induction t with
  | zero => simp [avgT, stoppedIter, stoppedSteps]
  | succ t ih =>
      let xt := stoppedIter stop step x₀ t; let ind : (Fin t → Fin 4) → ℝ := fun ω' => if stop (xt ω') then 0 else 1
      have hEτ : avgT (t + 1) (stoppedSteps stop step x₀ (t + 1)) = avgT t (stoppedSteps stop step x₀ t) + avgT t ind := by
        rw [avgT_succ_fin4]; dsimp only [avgT]
        rw [Finset.sum_congr rfl fun ω' _ => show (1 / 4 : ℝ) * ∑ r : Fin 4, stoppedSteps stop step x₀ (t + 1) (Fin.snoc ω' r) =
              stoppedSteps stop step x₀ t ω' + ind ω' by
              rw [Finset.sum_congr rfl fun r _ => show stoppedSteps stop step x₀ (t + 1) (Fin.snoc ω' r) =
                    stoppedSteps stop step x₀ t ω' + ind ω' by simp [stoppedSteps, Fin.snoc_castSucc, ind, xt],
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring, Finset.sum_add_distrib, mul_add]
      have hcond : ∀ ω' : Fin t → Fin 4,
          (1 / 4 : ℝ) * ∑ r : Fin 4, Φ (stoppedIter stop step x₀ (t + 1) (Fin.snoc ω' r)) ≤ Φ (xt ω') + c * ind ω' := fun ω' => by
        by_cases hst : stop (xt ω')
        · rw [Finset.sum_congr rfl fun r _ => show Φ (stoppedIter stop step x₀ (t + 1) (Fin.snoc ω' r)) = Φ (xt ω') by
                simp [stoppedIter, Fin.snoc_castSucc, xt, hst], Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp [ind, hst]
        · rw [Finset.sum_congr rfl fun r _ => show Φ (stoppedIter stop step x₀ (t + 1) (Fin.snoc ω' r)) = Φ (step (xt ω') r) by
                simp [stoppedIter, Fin.snoc_castSucc, Fin.snoc_last, xt, hst]]
          simp only [ind, hst, ↓reduceIte, mul_one]; exact hstep (xt ω') hst
      have havg := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun ω' _ => hcond ω')
        (one_div_nonneg.mpr (by positivity : (0 : ℝ) ≤ (Fintype.card (Fin 4) : ℝ) ^ t))
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at havg
      rw [avgT_succ_fin4, hEτ]; dsimp only [avgT, xt] at ih havg ⊢
      rw [← Finset.mul_sum]; rw [mul_left_comm (1 / ((Fintype.card (Fin 4) : ℝ) ^ t)) c] at havg; linarith only [ih, havg]
private lemma probT_fin4_markov_compl {T : ℕ} (f : (Fin T → Fin 4) → ℝ)
    (P : (Fin T → Fin 4) → Prop) [DecidablePred P] {M θ δ : ℝ}
    (hf : ∀ ω, 0 ≤ f ω) (hθ : 0 < θ) (hP : ∀ ω, ¬ P ω → θ ≤ f ω) (havg : avgT T f ≤ M) (hbud : M / θ ≤ δ) :
    1 - δ ≤ probT T P := by
  have hC : (0 : ℝ) < (Fintype.card (Fin 4) : ℝ) ^ T := by positivity
  have h1 : ((Finset.univ.filter fun ω => ¬ P ω).card : ℝ) * θ ≤ ∑ ω : Fin T → Fin 4, f ω :=
    (by rw [Finset.sum_const, nsmul_eq_mul] :
      ((Finset.univ.filter fun ω => ¬ P ω).card : ℝ) * θ = ∑ _ω ∈ Finset.univ.filter (fun ω => ¬ P ω), θ).trans_le
      ((Finset.sum_le_sum fun ω hω => hP ω (Finset.mem_filter.mp hω).2).trans (Finset.sum_le_univ_sum_of_nonneg hf))
  have h2 : ∑ ω : Fin T → Fin 4, f ω ≤ M * (Fintype.card (Fin 4) : ℝ) ^ T := by
    have hm := mul_le_mul_of_nonneg_right havg hC.le
    rwa [show avgT T f * (Fintype.card (Fin 4) : ℝ) ^ T = ∑ ω : Fin T → Fin 4, f ω by unfold avgT; field_simp [hC.ne']] at hm
  have hnot : ((Finset.univ.filter fun ω => ¬ P ω).card : ℝ) ≤ δ * (Fintype.card (Fin 4) : ℝ) ^ T :=
    le_of_mul_le_mul_right (by have hM := (div_le_iff₀ hθ).mp hbud; nlinarith [h1, h2, hC]) hθ
  have htot : ((Finset.univ.filter P).card : ℝ) + ((Finset.univ.filter fun ω => ¬ P ω).card : ℝ) = (Fintype.card (Fin 4) : ℝ) ^ T := by
    rw [← show (Fintype.card (Fin T → Fin 4) : ℝ) = (Fintype.card (Fin 4) : ℝ) ^ T by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow], ← Finset.card_univ]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [probT, le_div_iff₀ hC]; nlinarith [hnot, htot]

/-- **Theorem 2a (Uniform Without-Replacement `B = 3` Supermartingale Descent & Arrival)**:
Drawing a uniformly random `B = 3` batch `r : Fin 4` at every step (zero `B = 4` switch) yields an
exact 1-step expected Lyapunov supermartingale and high-probability arrival `0 < 1 - δ ≤ probT`
at `L_full ≤ ε_goal` over `Fin T → Fin 4` for every `T ≥ 2 ‖θ₀ - θ_*‖² / (δ η ε_goal)`. -/
theorem uniform_pure_B3_parity_expected_arrival {p : ℕ}
    (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) {B_Ψ η ε_goal δ : ℝ}
    (hy : ∀ i : Fin 4, y i = 1 ∨ y i = -1) (hB : 0 ≤ B_Ψ) (hΨ : ∀ i : Fin 4, vecNormSq (Ψ i) ≤ B_Ψ ^ 2)
    (θ₀ θ_star : Fin p → ℝ) (hη : 0 < η) (hηB : η * B_Ψ ^ 2 ≤ 1)
    (hε : 0 < ε_goal) (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hstar : fullParityLoss y Ψ θ_star ≤ ε_goal / 4) (T : ℕ) :
    let stop : (Fin p → ℝ) → Prop := fun θ => fullParityLoss y Ψ θ ≤ ε_goal
    let step : (Fin p → ℝ) → Fin 4 → (Fin p → ℝ) := miniBatch3Step y Ψ η
    let θ_T := stoppedIter stop step θ₀ T; let τ_T := stoppedSteps stop step θ₀ T
    (∀ θ : Fin p → ℝ, (1 / 4 : ℝ) * ∑ r : Fin 4, vecNormSq (step θ r - θ_star) ≤
      vecNormSq (θ - θ_star) - (2 - η * B_Ψ ^ 2) * η * fullParityLoss y Ψ θ + 2 * η * fullParityLoss y Ψ θ_star) ∧
    avgT T (fun ω => vecNormSq (θ_T ω - θ_star)) + ((η / 2) * ε_goal) * avgT T τ_T ≤ vecNormSq (θ₀ - θ_star) ∧
    (2 * vecNormSq (θ₀ - θ_star) / (δ * η * ε_goal) ≤ (T : ℝ) →
      0 < 1 - δ ∧ 1 - δ ≤ probT T (fun ω => fullParityLoss y Ψ (θ_T ω) ≤ ε_goal)) := by
  intro stop step θ_T τ_T
  have h1s := (logistic_self_bounding_and_convexity y Ψ hy hB hΨ).2.2.2.2
  have hexp : ∀ θ : Fin p → ℝ, (1 / 4 : ℝ) * ∑ r : Fin 4, vecNormSq (step θ r - θ_star) ≤
      vecNormSq (θ - θ_star) - (2 - η * B_Ψ ^ 2) * η * fullParityLoss y Ψ θ + 2 * η * fullParityLoss y Ψ θ_star := fun θ => by
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun r _ => h1s r θ θ_star η hη.le) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hrew : ∑ r : Fin 4, (vecNormSq (θ - θ_star) - 2 * η * (miniBatch3Loss y Ψ r θ - miniBatch3Loss y Ψ r θ_star) +
        η ^ 2 * B_Ψ ^ 2 * miniBatch3Loss y Ψ r θ) = 4 * vecNormSq (θ - θ_star) -
        (2 - η * B_Ψ ^ 2) * η * (∑ r : Fin 4, miniBatch3Loss y Ψ r θ) + 2 * η * (∑ r : Fin 4, miniBatch3Loss y Ψ r θ_star) := by
      rw [Finset.sum_congr rfl fun r _ => show vecNormSq (θ - θ_star) - 2 * η * (miniBatch3Loss y Ψ r θ - miniBatch3Loss y Ψ r θ_star) +
            η ^ 2 * B_Ψ ^ 2 * miniBatch3Loss y Ψ r θ = vecNormSq (θ - θ_star) - (2 - η * B_Ψ ^ 2) * η * miniBatch3Loss y Ψ r θ +
            2 * η * miniBatch3Loss y Ψ r θ_star by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    rw [hrew, show ∑ r : Fin 4, miniBatch3Loss y Ψ r θ = 4 * fullParityLoss y Ψ θ by linarith [avg_miniBatch3Loss_eq_full y Ψ θ],
        show ∑ r : Fin 4, miniBatch3Loss y Ψ r θ_star = 4 * fullParityLoss y Ψ θ_star by linarith [avg_miniBatch3Loss_eq_full y Ψ θ_star]] at hsum
    dsimp only [step]; linarith
  have hpot := stopped_four_state_expected_drop stop step θ₀ (fun θ => vecNormSq (θ - θ_star)) (-((η / 2) * ε_goal)) (fun θ hns => by
    have hgt : ε_goal < fullParityLoss y Ψ θ := lt_of_not_ge hns
    have hlin : η * fullParityLoss y Ψ θ ≤ (2 - η * B_Ψ ^ 2) * η * fullParityLoss y Ψ θ := by nlinarith [hηB, mul_nonneg hη.le (fullParityLoss_nonneg y Ψ θ)]
    nlinarith [hexp θ, hlin, hstar, hη]) T
  have htele : avgT T (fun ω => vecNormSq (θ_T ω - θ_star)) + ((η / 2) * ε_goal) * avgT T τ_T ≤ vecNormSq (θ₀ - θ_star) := by linarith
  refine ⟨hexp, htele, fun hT => ⟨by linarith, ?_⟩⟩
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · have hsq0 : vecNormSq (θ₀ - θ_star) = 0 := by
      linarith [(div_le_iff₀ (by positivity : 0 < δ * η * ε_goal)).mp (by simpa using hT), vecNormSq_nonneg (θ₀ - θ_star)]
    have heq : θ₀ = θ_star := funext fun j => sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (fun k _ => sq_nonneg (θ₀ k - θ_star k)) (Finset.mem_univ j)).trans hsq0.le) (sq_nonneg _)))
    have hfilt : (Finset.univ.filter fun ω : Fin 0 → Fin 4 => fullParityLoss y Ψ (θ_T ω) ≤ ε_goal) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ => by dsimp [θ_T, stoppedIter]; rw [heq]; linarith
    rw [probT, hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; norm_num; linarith
  · have hTposR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
    have hEτ_le : avgT T τ_T ≤ 2 * vecNormSq (θ₀ - θ_star) / (η * ε_goal) := by
      have hnn : 0 ≤ avgT T (fun ω => vecNormSq (θ_T ω - θ_star)) := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _)
      rw [le_div_iff₀ (mul_pos hη hε)]; linarith
    have hbud : (2 * vecNormSq (θ₀ - θ_star) / (η * ε_goal)) / (T : ℝ) ≤ δ := by
      rw [div_le_iff₀ hTposR, div_le_iff₀ (mul_pos hη hε)]; linarith [(div_le_iff₀ (by positivity : 0 < δ * η * ε_goal)).mp hT]
    exact probT_fin4_markov_compl τ_T (fun ω => fullParityLoss y Ψ (θ_T ω) ≤ ε_goal)
      (fun ω => (stoppedSteps_props_local stop step θ₀ T ω).1) hTposR (fun ω hω => ((stoppedSteps_props_local stop step θ₀ T ω).2 hω).ge) hEτ_le hbud

/-! ## Section 5 — Theorem 2b: Deterministic 4-Step Cyclic `B = 3` Lyapunov Descent & Arrival -/

private lemma miniBatch3Loss_lipschitz {p : ℕ} (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) {B_Ψ : ℝ}
    (hy : ∀ i : Fin 4, y i = 1 ∨ y i = -1) (hB : 0 ≤ B_Ψ) (hΨ : ∀ i : Fin 4, vecNormSq (Ψ i) ≤ B_Ψ ^ 2)
    (r : Fin 4) (θ θ' : Fin p → ℝ) : miniBatch3Loss y Ψ r θ - miniBatch3Loss y Ψ r θ' ≤ B_Ψ * vecNorm (θ - θ') := by
  unfold miniBatch3Loss; rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hpt : ∀ i : Fin 4, sampleLogLoss y Ψ i θ - sampleLogLoss y Ψ i θ' ≤ B_Ψ * vecNorm (θ - θ') := fun i => by
    have hΨn : vecNorm (Ψ i) ≤ B_Ψ := by rw [vecNorm, ← Real.sqrt_sq hB]; exact Real.sqrt_le_sqrt (hΨ i)
    refine (log_one_add_exp_lipschitz _ _).trans ?_
    rw [show -y i * (θ ⬝ᵥ Ψ i) - (-y i * (θ' ⬝ᵥ Ψ i)) = -y i * ((θ - θ') ⬝ᵥ Ψ i) by rw [sub_dotProduct]; ring,
        abs_mul, abs_neg, abs_sign_eq_one (hy i), one_mul]
    exact (abs_dotProduct_le_vecNorm_mul (θ - θ') (Ψ i)).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hΨn (Real.sqrt_nonneg _))
  have hsum := Finset.sum_le_sum (s := omittedCornerBatch3 r) fun i _ => hpt i
  have hcard : ((omittedCornerBatch3 r).card : ℝ) = 3 := by exact_mod_cast omittedCornerBatch3_card r
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum; linarith
private lemma sum_cyclicBatchIdx_four (t : ℕ) (f : Fin 4 → ℝ) :
    f (cyclicBatchIdx t) + f (cyclicBatchIdx (t + 1)) + f (cyclicBatchIdx (t + 2)) + f (cyclicBatchIdx (t + 3)) = ∑ r : Fin 4, f r := by
  rw [Fin.sum_univ_four]
  have hk : ∀ k (r : Fin 4), (t + k) % 4 = r.val → cyclicBatchIdx (t + k) = r := fun _ _ h => Fin.ext h
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · rw [show cyclicBatchIdx t = 0 from Fin.ext h, hk 1 1 (by omega), hk 2 2 (by omega), hk 3 3 (by omega)]
  · rw [show cyclicBatchIdx t = 1 from Fin.ext h, hk 1 2 (by omega), hk 2 3 (by omega), hk 3 0 (by omega)]; ring
  · rw [show cyclicBatchIdx t = 2 from Fin.ext h, hk 1 3 (by omega), hk 2 0 (by omega), hk 3 1 (by omega)]; ring
  · rw [show cyclicBatchIdx t = 3 from Fin.ext h, hk 1 0 (by omega), hk 2 1 (by omega), hk 3 2 (by omega)]; ring

/-- **Theorem 2b (Deterministic 4-Step Cyclic Pure `B = 3` Lyapunov Descent & Arrival)**:
For cyclic pure `B = 3` SGD (`θ_{t+1} = θ_t - η g_B(r_cyc(t), θ_t)`) with `0 < η`, `η B_Ψ² ≤ 1 / 4`,
proves the unconditional 4-step Lyapunov bound, `-2 η ε_goal` drop whenever `ε_goal < L_full(θ_t)`,
and deterministic finite-time arrival `∃ τ_* ≤ 4 ⌈‖θ₀ - θ_*‖² / (2 η ε_goal)⌉, L_full(θ_{τ_*}) ≤ ε_goal`. -/
theorem cyclic_pure_B3_parity_lyapunov_arrival {p : ℕ}
    (y : Fin 4 → ℝ) (Ψ : Fin 4 → Fin p → ℝ) {B_Ψ η ε_goal : ℝ}
    (hy : ∀ i : Fin 4, y i = 1 ∨ y i = -1) (hB : 0 ≤ B_Ψ) (hΨ : ∀ i : Fin 4, vecNormSq (Ψ i) ≤ B_Ψ ^ 2)
    (θ₀ θ_star : Fin p → ℝ) (hη : 0 < η) (hηB : η * B_Ψ ^ 2 ≤ 1 / 4)
    (hε : 0 < ε_goal) (hstar : fullParityLoss y Ψ θ_star ≤ ε_goal / 4) :
    let θ := cyclicB3Iter y Ψ η θ₀
    (∀ t : ℕ, vecNormSq (θ (t + 4) - θ_star) ≤
      vecNormSq (θ t - θ_star) - 4 * η * fullParityLoss y Ψ (θ t) + 8 * η * fullParityLoss y Ψ θ_star) ∧
    (∀ t : ℕ, ε_goal < fullParityLoss y Ψ (θ t) →
      vecNormSq (θ (t + 4) - θ_star) ≤ vecNormSq (θ t - θ_star) - 2 * η * ε_goal) ∧
    (∃ τ_star ≤ 4 * Nat.ceil (vecNormSq (θ₀ - θ_star) / (2 * η * ε_goal)),
      fullParityLoss y Ψ (θ τ_star) ≤ ε_goal) := by
  intro θ
  have hsb := logistic_self_bounding_and_convexity y Ψ hy hB hΨ
  have hlip := miniBatch3Loss_lipschitz y Ψ hy hB hΨ
  have h4step : ∀ t : ℕ, vecNormSq (θ (t + 4) - θ_star) ≤
      vecNormSq (θ t - θ_star) - 4 * η * fullParityLoss y Ψ (θ t) + 8 * η * fullParityLoss y Ψ θ_star := fun t => by
    set r0 := cyclicBatchIdx t; set r1 := cyclicBatchIdx (t + 1)
    set r2 := cyclicBatchIdx (t + 2); set r3 := cyclicBatchIdx (t + 3)
    set L0 := miniBatch3Loss y Ψ r0 (θ t); set L1 := miniBatch3Loss y Ψ r1 (θ (t + 1))
    set L2 := miniBatch3Loss y Ψ r2 (θ (t + 2)); set L3 := miniBatch3Loss y Ψ r3 (θ (t + 3))
    have hLnn : 0 ≤ L0 ∧ 0 ≤ L1 ∧ 0 ≤ L2 ∧ 0 ≤ L3 :=
      ⟨miniBatch3Loss_nonneg _ _ _ _, miniBatch3Loss_nonneg _ _ _ _, miniBatch3Loss_nonneg _ _ _ _, miniBatch3Loss_nonneg _ _ _ _⟩
    have hdisp : ∀ k : ℕ, vecNorm (θ k - θ (k + 1)) ≤ η * B_Ψ * miniBatch3Loss y Ψ (cyclicBatchIdx k) (θ k) := fun k => by
      rw [show θ k - θ (k + 1) = η • miniBatch3Grad y Ψ (cyclicBatchIdx k) (θ k) by
            dsimp only [θ, cyclicB3Iter, miniBatch3Step]; ext j; simp,
          vecNorm_smul, abs_of_pos hη, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsb.2.1 _ _).1 hη.le
    have hd01 := hdisp t; have hd12 := hdisp (t + 1); have hd23 := hdisp (t + 2)
    have hd02 : vecNorm (θ t - θ (t + 2)) ≤ η * B_Ψ * (L0 + L1) := by
      have h := vecNorm_add_le (θ t - θ (t + 1)) (θ (t + 1) - θ (t + 2)); rw [sub_add_sub_cancel] at h; linarith
    have hd03 : vecNorm (θ t - θ (t + 3)) ≤ η * B_Ψ * (L0 + L1 + L2) := by
      have h := vecNorm_add_le (θ t - θ (t + 2)) (θ (t + 2) - θ (t + 3)); rw [sub_add_sub_cancel] at h; linarith
    have hcomp1 : miniBatch3Loss y Ψ r1 (θ t) ≤ L1 + η * B_Ψ ^ 2 * L0 := by nlinarith [hlip r1 (θ t) (θ (t + 1)), hd01, hB]
    have hcomp2 : miniBatch3Loss y Ψ r2 (θ t) ≤ L2 + η * B_Ψ ^ 2 * (L0 + L1) := by nlinarith [hlip r2 (θ t) (θ (t + 2)), hd02, hB]
    have hcomp3 : miniBatch3Loss y Ψ r3 (θ t) ≤ L3 + η * B_Ψ ^ 2 * (L0 + L1 + L2) := by nlinarith [hlip r3 (θ t) (θ (t + 3)), hd03, hB]
    have hsum_t : 4 * fullParityLoss y Ψ (θ t) = miniBatch3Loss y Ψ r0 (θ t) + miniBatch3Loss y Ψ r1 (θ t) +
        miniBatch3Loss y Ψ r2 (θ t) + miniBatch3Loss y Ψ r3 (θ t) := by
      rw [sum_cyclicBatchIdx_four t (fun r => miniBatch3Loss y Ψ r (θ t))]; linarith [avg_miniBatch3Loss_eq_full y Ψ (θ t)]
    have hsum_s : 4 * fullParityLoss y Ψ θ_star = miniBatch3Loss y Ψ r0 θ_star + miniBatch3Loss y Ψ r1 θ_star +
        miniBatch3Loss y Ψ r2 θ_star + miniBatch3Loss y Ψ r3 θ_star := by
      rw [sum_cyclicBatchIdx_four t (fun r => miniBatch3Loss y Ψ r θ_star)]; linarith [avg_miniBatch3Loss_eq_full y Ψ θ_star]
    have hL_dom : 4 * fullParityLoss y Ψ (θ t) ≤ (2 - η * B_Ψ ^ 2) * (L0 + L1 + L2 + L3) := by
      have h1 : 4 * fullParityLoss y Ψ (θ t) ≤ (1 + 3 * (η * B_Ψ ^ 2)) * (L0 + L1 + L2 + L3) := by
        nlinarith [hsum_t, hcomp1, hcomp2, hcomp3, hLnn.1, hLnn.2.1, hLnn.2.2.1, hLnn.2.2.2, mul_nonneg hη.le (sq_nonneg B_Ψ)]
      nlinarith [h1, hηB, hLnn.1, hLnn.2.1, hLnn.2.2.1, hLnn.2.2.2]
    have hs0 : vecNormSq (θ (t + 1) - θ_star) ≤ _ := hsb.2.2.2.2 r0 (θ t) θ_star η hη.le
    have hs1 : vecNormSq (θ (t + 2) - θ_star) ≤ _ := hsb.2.2.2.2 r1 (θ (t + 1)) θ_star η hη.le
    have hs2 : vecNormSq (θ (t + 3) - θ_star) ≤ _ := hsb.2.2.2.2 r2 (θ (t + 2)) θ_star η hη.le
    have hs3 : vecNormSq (θ (t + 4) - θ_star) ≤ _ := hsb.2.2.2.2 r3 (θ (t + 3)) θ_star η hη.le
    nlinarith [hs0, hs1, hs2, hs3, hL_dom, hsum_s, hη]
  have hdrop : ∀ t : ℕ, ε_goal < fullParityLoss y Ψ (θ t) →
      vecNormSq (θ (t + 4) - θ_star) ≤ vecNormSq (θ t - θ_star) - 2 * η * ε_goal := fun t hgt => by nlinarith [h4step t, hstar, hη]
  refine ⟨h4step, hdrop, ?_⟩
  set M := Nat.ceil (vecNormSq (θ₀ - θ_star) / (2 * η * ε_goal))
  by_contra hno; push Not at hno
  have hind : ∀ n : ℕ, n ≤ M + 1 → vecNormSq (θ (4 * n) - θ_star) ≤ vecNormSq (θ₀ - θ_star) - (n : ℝ) * (2 * η * ε_goal) := by
    intro n; induction n with
    | zero => intro _; simp [θ, cyclicB3Iter]
    | succ n ih => intro hn; rw [show 4 * (n + 1) = 4 * n + 4 by ring]; push_cast; linarith [ih (by omega), hdrop (4 * n) (hno (4 * n) (by omega))]
  have hfin := hind (M + 1) le_rfl; push_cast at hfin
  have hceil := (div_le_iff₀ (by positivity : 0 < 2 * η * ε_goal)).mp (Nat.le_ceil (vecNormSq (θ₀ - θ_star) / (2 * η * ε_goal)))
  nlinarith [hfin, hceil, vecNormSq_nonneg (θ (4 * (M + 1)) - θ_star), mul_pos hη hε]

/-! ## Section 6 — Theorem 3: End-to-End `(M2)` Pure `B = 3` XOR Phase-2 Breakout Witness -/

/-- **Theorem 3 (Concrete `(M2)` Parity Phase-2 Breakout Using Pure `B = 3` Mini-Batches)**:
For EVERY `OrderKJetMotherWavelet` `W` and EVERY active anchor `z_star ∈ W.S_active`, the 2-channel
`(M2)` feature map `(1, m2XorCurvFeature W z_2)` (`p = 2 < 4 = N`) discharges BOTH uniform random
(`0 < 1 - δ ≤ probT`) AND deterministic cyclic pure `B = 3` (`|B_3(r)| = 3 < 4`) mini-batch SGD
arrival to `parityLogisticRisk ≤ ε_goal` for every `θ₀ : Fin 2 → ℝ` and every `ε_goal > 0`. -/
theorem m2_pure_B3_xor_breakout_witness (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active) :
    ∃ r ≤ W.k_star - 2,
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      let Ψ : Fin 4 → Fin 2 → ℝ := m2XorFeatureMap W z_2
      let B_Ψ : ℝ := Real.sqrt (1 + (jet2 W.σ W.h z_2 / 2) ^ 2)
      (∀ b : Fin 4, (omittedCornerBatch3 b).card = 3 ∧ (omittedCornerBatch3 b).card < 4) ∧
      (0 < B_Ψ ∧ ∀ k : Fin 4, vecNormSq (Ψ k) ≤ B_Ψ ^ 2) ∧
      (∀ θ : Fin 2 → ℝ, fullParityLoss paritySign Ψ θ =
        parityLogisticRisk (fun x => θ 0 + θ 1 * m2XorCurvFeature W z_2 x)) ∧
      (∀ (θ₀ : Fin 2 → ℝ) {ε_goal : ℝ}, 0 < ε_goal →
        ∃ θ_star : Fin 2 → ℝ, fullParityLoss paritySign Ψ θ_star ≤ ε_goal / 4 ∧
          (∀ {η δ : ℝ} (T : ℕ), 0 < η → η * B_Ψ ^ 2 ≤ 1 → 0 < δ → δ < 1 →
            2 * vecNormSq (θ₀ - θ_star) / (δ * η * ε_goal) ≤ (T : ℝ) →
            0 < 1 - δ ∧ 1 - δ ≤ probT T (fun ω => fullParityLoss paritySign Ψ
              (stoppedIter (fun θ => fullParityLoss paritySign Ψ θ ≤ ε_goal)
                (miniBatch3Step paritySign Ψ η) θ₀ T ω) ≤ ε_goal)) ∧
          (∀ {η : ℝ}, 0 < η → η * B_Ψ ^ 2 ≤ 1 / 4 →
            ∃ τ_star ≤ 4 * Nat.ceil (vecNormSq (θ₀ - θ_star) / (2 * η * ε_goal)),
              fullParityLoss paritySign Ψ (cyclicB3Iter paritySign Ψ η θ₀ τ_star) ≤ ε_goal)) := by
  obtain ⟨r, hr_le, hjet2⟩ := (W.automatic_twoJet_and_arbitrary_depth_escape hz_star).1
  refine ⟨r, hr_le, ?_⟩; intro z_2 Ψ B_Ψ
  have hsign : ∀ k : Fin 4, paritySign k = 1 ∨ paritySign k = -1 := fun k => by fin_cases k <;> simp [paritySign, parityInput]
  have hBpos : 0 < B_Ψ := Real.sqrt_pos.mpr (by positivity)
  have hev := m2XorCurvFeature_parity_eval W z_2
  have hΨ_bd : ∀ k : Fin 4, vecNormSq (Ψ k) ≤ B_Ψ ^ 2 := fun k => by
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (jet2 W.σ W.h z_2 / 2) ^ 2)]
    unfold vecNormSq Ψ m2XorFeatureMap; rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
    rcases hsign k with hk | hk
    · rw [hev.1 k hk]
    · rw [hev.2 k hk, zero_pow (by norm_num)]; linarith [sq_nonneg (jet2 W.σ W.h z_2 / 2)]
  have hloss_eq : ∀ θ : Fin 2 → ℝ, fullParityLoss paritySign Ψ θ =
      parityLogisticRisk (fun x => θ 0 + θ 1 * m2XorCurvFeature W z_2 x) := fun θ => by
    unfold fullParityLoss parityLogisticRisk sampleLogLoss Ψ m2XorFeatureMap
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [dotProduct, Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  have hD : xorDet 1 1 (jet2 W.σ W.h z_2 / 2) 0 ≠ 0 := by
    have hjet_ne : jet2 W.σ W.h z_2 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (div_pos W.hκ_pos (by positivity)) hjet2)
    unfold xorDet; intro h; apply hjet_ne; linarith
  have horb : IsXorOrbitPair (fun _ => (1 : ℝ)) (m2XorCurvFeature W z_2) 1 1 (jet2 W.σ W.h z_2 / 2) 0 :=
    ⟨fun k hk => ⟨rfl, hev.1 k hk⟩, fun k hk => ⟨rfl, hev.2 k hk⟩⟩
  refine ⟨fun b => ⟨omittedCornerBatch3_card b, by rw [omittedCornerBatch3_card]; norm_num⟩, ⟨hBpos, hΨ_bd⟩, hloss_eq, ?_⟩
  intro θ₀ ε_goal hε
  obtain ⟨w, hw⟩ := (xor_caseA_unique_exact_separation hD horb).2 (ε_goal / 4) (by linarith)
  let θ_star : Fin 2 → ℝ := ![w.1, w.2]
  have hstar : fullParityLoss paritySign Ψ θ_star ≤ ε_goal / 4 := by rw [hloss_eq θ_star]; simpa [θ_star] using hw.le
  exact ⟨θ_star, hstar,
    fun {η δ} T hη hηB hδ0 hδ1 hT => (uniform_pure_B3_parity_expected_arrival paritySign Ψ hsign hBpos.le hΨ_bd
      θ₀ θ_star hη hηB hε hδ0 hδ1 hstar T).2.2 hT,
    fun {η} hη hηB => (cyclic_pure_B3_parity_lyapunov_arrival paritySign Ψ hsign hBpos.le hΨ_bd
      θ₀ θ_star hη hηB hε hstar).2.2⟩

end
end Paper.Chapters.Ch17_NecessitySufficiency.PureMiniBatchParityBreakout
