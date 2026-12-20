module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.LinearAlgebra
import Mathlib.Tactic

/-!
# `EulerEqualRateCore`

Core definitions and pure discrete-time helpers for positively `1`-homogeneous half-wave Euler
imbalance contraction, Rademacher sign-init coverage, and exact `1:1` equal-rate antipodal
two-class CE-SGD arrival (`0 sorry`, pure abstract rectifier).
-/

@[expose] public section
namespace Paper.Library.RatchetFlow.HyperbolicCoupled.EulerEqualRateCore

open scoped BigOperators
open Paper.Library.Common.LinearAlgebra

noncomputable section
set_option autoImplicit false

/-- Active-gated batch gradient vector `(1/B) ∑_{s : 0 < w₁ ⬝ᵥ x_s} r_s • x_s`. -/
def activeBatchGradVec {B d : ℕ} (w₁ : Fin d → ℝ) (x : Fin B → Fin d → ℝ) (r : Fin B → ℝ) : Fin d → ℝ :=
  (1 / (B : ℝ)) • ∑ s : Fin B, (if 0 < w₁ ⬝ᵥ x s then r s else 0) • x s

/-- Two-layer scalar network `∑_j w₂_j * σ (w₁_j ⬝ᵥ x)` for a rectifier `σ`. -/
def twoLayerRectifier {m d : ℕ} (σ : ℝ → ℝ) (w₁ : Fin m → Fin d → ℝ) (w₂ : Fin m → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin m, w₂ j * σ (w₁ j ⬝ᵥ x)

/-- Mean binary logistic loss on an opposing pair `(f_pos, f_neg)` with labels `(+1, -1)`. -/
def binaryLogisticPairLoss (f_pos f_neg : ℝ) : ℝ :=
  (1 / 2) * (Real.log (1 + Real.exp (-f_pos)) + Real.log (1 + Real.exp f_neg))

/-- Full-batch binary logistic residuals on the antipodal pair `(μ, -μ)`. -/
def antipodalPairResidualFor {m d : ℕ} (σ : ℝ → ℝ) (μ : Fin d → ℝ) (w₁ : Fin m → Fin d → ℝ) (w₂ : Fin m → ℝ) : Fin 2 → ℝ :=
  ![-(1 / (1 + Real.exp (twoLayerRectifier σ w₁ w₂ μ))), 1 / (1 + Real.exp (-(twoLayerRectifier σ w₁ w₂ (-μ))))]

/-- Exact `1:1` equal-rate discrete CE-SGD trajectory on the antipodal two-layer `σ`-network. -/
def antipodalEqualRateTrajFor {m d : ℕ} (σ : ℝ → ℝ) (η : ℝ) (μ : Fin d → ℝ)
    (w₁₀ : Fin m → Fin d → ℝ) (w₂₀ : Fin m → ℝ) : ℕ → (Fin m → Fin d → ℝ) × (Fin m → ℝ)
  | 0 => (w₁₀, w₂₀)
  | t + 1 =>
      let st := antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t
      let r := antipodalPairResidualFor σ μ st.1 st.2
      (fun j => st.1 j - η • (st.2 j • activeBatchGradVec (st.1 j) ![μ, -μ] r),
       fun j => st.2 j - η * (st.1 j ⬝ᵥ activeBatchGradVec (st.1 j) ![μ, -μ] r))

lemma vecNormSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _

lemma sq_vecNorm {d : ℕ} (v : Fin d → ℝ) : vecNorm v ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

lemma abs_dot_le_vecNorm_mul {d : ℕ} (a b : Fin d → ℝ) : |a ⬝ᵥ b| ≤ vecNorm a * vecNorm b := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (vecNorm_nonneg a) (vecNorm_nonneg b))]
  exact Real.sqrt_le_sqrt (by rw [mul_pow, sq_vecNorm, sq_vecNorm]; exact Finset.sum_mul_sq_le_sq_mul_sq _ a b)

private lemma vnsq_sub_smul {d : ℕ} (a b : Fin d → ℝ) (c : ℝ) :
    vecNormSq (a - c • b) = vecNormSq a - 2 * c * (a ⬝ᵥ b) + c ^ 2 * vecNormSq b := by
  unfold vecNormSq dotProduct
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma bernoulli_pow {s : ℝ} (hs : 0 ≤ s) : ∀ n : ℕ, 1 + (n : ℝ) * s ≤ (1 + s) ^ n
  | 0 => by simp
  | n + 1 => by
      push_cast; rw [pow_succ]
      nlinarith [bernoulli_pow hs n, mul_nonneg (Nat.cast_nonneg n) (sq_nonneg s)]

private lemma rect_scale {σ : ℝ → ℝ} (hneg : ∀ z, z ≤ 0 → σ z = 0) (hpos : ∀ z, 0 ≤ z → σ z = z)
    {a c : ℝ} (hc : 0 < c) : c * σ (a / c) = σ a := by
  rcases le_or_gt a 0 with ha | ha
  · rw [hneg _ (div_nonpos_of_nonpos_of_nonneg ha hc.le), hneg _ ha, mul_zero]
  · rw [hpos _ (div_nonneg ha.le hc.le), hpos _ ha.le]; field_simp [hc.ne']

private lemma pair_step_mono {σ : ℝ → ℝ} (hneg : ∀ z, z ≤ 0 → σ z = 0) (hpos : ∀ z, 0 ≤ z → σ z = z)
    {b w s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    w * σ b ≤ (w + s * b) * σ (b + s * w) := by
  rcases le_or_gt b 0 with hb | hb
  · rw [hneg _ hb, mul_zero]; rcases le_or_gt (b + s * w) 0 with hb' | hb'
    · rw [hneg _ hb', mul_zero]
    · rw [hpos _ hb'.le]
      have hs_pos : 0 < s := lt_of_le_of_ne hs0 fun h0 => by rw [← h0, zero_mul, add_zero] at hb'; linarith
      have hw_pos : 0 < w := by nlinarith
      exact mul_nonneg (by nlinarith [mul_le_mul_of_nonpos_right (by nlinarith : s ^ 2 ≤ 1) hb]) hb'.le
  · rw [hpos _ hb.le]; rcases le_or_gt 0 (b + s * w) with hb' | hb'
    · rw [hpos _ hb']
      have hq : 0 ≤ b ^ 2 + w ^ 2 + s * w * b := by
        have h1 : 0 ≤ (1 - s) * (b ^ 2 + w ^ 2) := mul_nonneg (by linarith) (by positivity)
        have h2 : 0 ≤ s * ((b + w) ^ 2 / 2 + (b ^ 2 + w ^ 2) / 2) := mul_nonneg hs0 (by positivity)
        linarith
      linarith [mul_nonneg hs0 hq]
    · rw [hneg _ hb'.le, mul_zero]; exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hb.le

private lemma pos_cone_inv {b w s : ℕ → ℝ} (hs : ∀ t, 0 ≤ s t)
    (hstep : ∀ t, b (t + 1) = b t + s t * w t ∧ w (t + 1) = w t + s t * b t)
    (hb0 : 0 < b 0) (hw0 : 0 < w 0) : ∀ t, 0 < w t ∧ 0 < b t
  | 0 => ⟨hw0, hb0⟩
  | t + 1 => by
      obtain ⟨hwt, hbt⟩ := pos_cone_inv hs hstep hb0 hw0 t
      have hst := hs t; exact ⟨by rw [(hstep t).2]; nlinarith, by rw [(hstep t).1]; nlinarith⟩

private lemma log_loss_le_of_log_inv {u ε : ℝ} (hε : 0 < ε) (hu : Real.log (1 / ε) ≤ u) :
    Real.log (1 + Real.exp (-u)) ≤ ε := by
  have he : Real.exp (-u) ≤ ε := by
    have := Real.exp_le_exp.mpr (by linarith : -u ≤ -Real.log (1 / ε))
    rwa [one_div, Real.log_inv, neg_neg, Real.exp_log hε] at this
  exact (Real.log_le_log (by positivity) (by linarith [Real.add_one_le_exp ε])).trans_eq (Real.log_exp ε)

private lemma mono_chain {f : ℕ → ℝ} (hf : ∀ t, f t ≤ f (t + 1)) {a b : ℕ} (h : a ≤ b) : f a ≤ f b := by
  induction h with | refl => exact le_rfl | step _ ih => exact ih.trans (hf _)

private lemma q_ge_of_lt_log_inv {u ε : ℝ} (hε : 0 < ε) (hu : u < Real.log (1 / ε)) :
    ε / (2 * (1 + ε)) ≤ 1 / (2 * (1 + Real.exp u)) := by
  have hexp : Real.exp u ≤ 1 / ε := by
    have := Real.exp_le_exp.mpr hu.le; rwa [Real.exp_log (one_div_pos.mpr hε)] at this
  exact (show ε / (2 * (1 + ε)) = 1 / (2 * (1 + 1 / ε)) by field_simp [hε.ne']; ring).le.trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))

private lemma signed_cone_reach {σ : ℝ → ℝ} (hneg : ∀ z, z ≤ 0 → σ z = 0) (hpos : ∀ z, 0 ≤ z → σ z = z)
    {m : ℕ} {μn s_min ε_goal : ℝ} (hμ : 0 < μn) (hsmin : 0 < s_min)
    (b w s : ℕ → Fin m → ℝ) (f : ℕ → ℝ) (j₀ : Fin m)
    (hf_eq : ∀ t, f t = μn * ∑ j : Fin m, w t j * σ (b t j))
    (hs_bd : ∀ t j, 0 ≤ s t j ∧ s t j ≤ 1)
    (hstep : ∀ t j, b (t + 1) j = b t j + s t j * w t j ∧ w (t + 1) j = w t j + s t j * b t j)
    (hb0 : 0 < b 0 j₀) (hw0 : 0 < w 0 j₀)
    (hs_lb : ∀ t, 0 < b t j₀ → 0 < w t j₀ → f t < Real.log (1 / ε_goal) → s_min ≤ s t j₀) :
    (∀ t, f t ≤ f (t + 1)) ∧ ∃ T : ℕ, ∀ t, T ≤ t → Real.log (1 / ε_goal) ≤ f t := by
  have hinv := pos_cone_inv (b := fun t => b t j₀) (w := fun t => w t j₀) (s := fun t => s t j₀)
    (fun t => (hs_bd t j₀).1) (fun t => hstep t j₀) hb0 hw0
  have hmj : ∀ t j, w t j * σ (b t j) ≤ w (t + 1) j * σ (b (t + 1) j) := fun t j => by
    rw [(hstep t j).1, (hstep t j).2]; exact pair_step_mono hneg hpos (hs_bd t j).1 (hs_bd t j).2
  have hmono : ∀ t, f t ≤ f (t + 1) := fun t => by
    rw [hf_eq t, hf_eq (t + 1)]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hmj t j) hμ.le
  refine ⟨hmono, ?_⟩
  let M := Real.log (1 / ε_goal)
  let c₀ := f 0 - μn * (w 0 j₀ * σ (b 0 j₀))
  let S₀ := b 0 j₀ + w 0 j₀
  let D₀ := w 0 j₀ - b 0 j₀
  let R := max 0 (4 * (M - c₀) / μn + D₀ ^ 2)
  obtain ⟨T, hT0⟩ := exists_nat_ge (Real.sqrt R / (s_min * S₀))
  have hT : R ≤ ((1 + (T : ℝ) * s_min) * S₀) ^ 2 := by
    have h1 := (div_le_iff₀ (mul_pos hsmin (add_pos hb0 hw0))).mp hT0
    have hle : Real.sqrt R ≤ (1 + (T : ℝ) * s_min) * S₀ := by
      have hS0 : 0 < S₀ := add_pos hb0 hw0; linarith
    exact (Real.sq_sqrt (le_max_left 0 _)).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2)
  have hreach : M ≤ f T := by
    by_contra hlt; push Not at hlt
    have hgrow : ∀ t ≤ T, (1 + s_min) ^ t * S₀ ≤ b t j₀ + w t j₀ ∧ |w t j₀ - b t j₀| ≤ |D₀| := by
      intro t; induction t with
      | zero => exact fun _ => by simp [S₀, D₀]
      | succ t ih =>
        intro ht; obtain ⟨hS, hD⟩ := ih (Nat.le_of_succ_le ht)
        obtain ⟨hs0, hs1⟩ := hs_bd t j₀; obtain ⟨hb', hw'⟩ := hstep t j₀
        have hst := hs_lb t (hinv t).2 (hinv t).1 (lt_of_le_of_lt (mono_chain hmono (Nat.le_of_succ_le ht)) hlt)
        exact ⟨by rw [hb', hw', pow_succ']; nlinarith [mul_le_mul (by linarith : 1 + s_min ≤ 1 + s t j₀) hS (by positivity) (by linarith)],
          by rw [hb', hw', show w t j₀ + s t j₀ * b t j₀ - (b t j₀ + s t j₀ * w t j₀) = (1 - s t j₀) * (w t j₀ - b t j₀) by ring,
               abs_mul, abs_of_nonneg (by linarith)]; exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hD⟩
    have hrest : c₀ ≤ μn * ∑ j ∈ Finset.univ.erase j₀, w T j * σ (b T j) := by
      have hc0 : c₀ = μn * ∑ j ∈ Finset.univ.erase j₀, w 0 j * σ (b 0 j) := by
        dsimp [c₀]; rw [hf_eq 0, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]; ring
      exact hc0.le.trans (mul_le_mul_of_nonneg_left
        (mono_chain (fun t => Finset.sum_le_sum fun j _ => hmj t j) (Nat.zero_le T)) hμ.le)
    obtain ⟨hST, hDT⟩ := hgrow T le_rfl
    have hSsq : R ≤ (b T j₀ + w T j₀) ^ 2 :=
      hT.trans (pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_right (bernoulli_pow hsmin.le T) (by positivity)).trans hST) 2)
    have hDsq : (w T j₀ - b T j₀) ^ 2 ≤ D₀ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hDT 2
    have hjp : M - c₀ ≤ μn * (w T j₀ * σ (b T j₀)) := by
      rw [hpos _ (hinv T).2.le,
          show μn * (w T j₀ * b T j₀) = (μn / 4) * ((b T j₀ + w T j₀) ^ 2 - (w T j₀ - b T j₀) ^ 2) by ring]
      have hm := mul_le_mul_of_nonneg_left
        (by linarith [le_max_right (0 : ℝ) (4 * (M - c₀) / μn + D₀ ^ 2)] :
          4 * (M - c₀) / μn ≤ (b T j₀ + w T j₀) ^ 2 - (w T j₀ - b T j₀) ^ 2)
        (by positivity : 0 ≤ μn / 4)
      rwa [show (μn / 4) * (4 * (M - c₀) / μn) = M - c₀ by field_simp [hμ.ne']] at hm
    rw [hf_eq T, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), mul_add] at hlt; linarith
  exact ⟨T, fun t ht => hreach.trans (mono_chain hmono ht)⟩

/-- Rademacher sign-init coverage probability: at least `1 - 2 * (3/4)^m` of `{±1}²`-sign
assignments across `m` neurons populate both `G_+` and `G_-`. -/
theorem rademacher_two_class_init_prob_ge (m : ℕ) :
    1 - 2 * (3 / 4 : ℝ) ^ m ≤
      ((Finset.univ.filter fun s : Fin m → Bool × Bool =>
          (∃ j : Fin m, s j = (true, true)) ∧ (∃ j : Fin m, s j = (false, false))).card : ℝ) / (4 : ℝ) ^ m := by
  let G := Finset.univ.filter fun s : Fin m → Bool × Bool => (∃ j, s j = (true, true)) ∧ (∃ j, s j = (false, false))
  let Ap := Finset.univ.filter fun s : Fin m → Bool × Bool => ∀ j, s j ≠ (true, true)
  let An := Finset.univ.filter fun s : Fin m → Bool × Bool => ∀ j, s j ≠ (false, false)
  have h4 : Fintype.card (Bool × Bool) = 4 := by decide
  have havoid : ∀ p : Bool × Bool, (Finset.univ.filter fun s : Fin m → Bool × Bool => ∀ j, s j ≠ p).card = 3 ^ m := fun p => by
    have hEq : (Finset.univ.filter fun s : Fin m → Bool × Bool => ∀ j, s j ≠ p) =
        Fintype.piFinset (fun _ : Fin m => Finset.univ.erase p) := by ext s; simp [Fintype.mem_piFinset]
    rw [hEq, Fintype.card_piFinset]; simp [Finset.card_erase_of_mem (Finset.mem_univ p), h4]
  have hunion : Finset.univ = G ∪ (Ap ∪ An) := by
    ext s; simp only [G, Ap, An, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    by_cases hp : ∃ j, s j = (true, true)
    · by_cases hn : ∃ j, s j = (false, false); · exact Or.inl ⟨hp, hn⟩
      · push Not at hn; exact Or.inr (Or.inr hn)
    · push Not at hp; exact Or.inr (Or.inl hp)
  have hcard : 4 ^ m ≤ G.card + 3 ^ m + 3 ^ m :=
    calc 4 ^ m = (G ∪ (Ap ∪ An)).card := by rw [← hunion, Finset.card_univ, Fintype.card_pi]; simp [h4]
      _ ≤ G.card + (Ap.card + An.card) := (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ = G.card + 3 ^ m + 3 ^ m := by rw [havoid (true, true), havoid (false, false)]; omega
  have hreal : (4 : ℝ) ^ m - 2 * (3 : ℝ) ^ m ≤ (G.card : ℝ) := by
    have hc : ((4 ^ m : ℕ) : ℝ) ≤ ((G.card + 3 ^ m + 3 ^ m : ℕ) : ℝ) := by exact_mod_cast hcard
    push_cast at hc; linarith only [hc]
  have h4p : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  exact (le_div_iff₀ h4p).mpr ((show (1 - 2 * (3 / 4 : ℝ) ^ m) * (4 : ℝ) ^ m = (4 : ℝ) ^ m - 2 * (3 : ℝ) ^ m by
    rw [div_pow]; field_simp [h4p.ne']).le.trans hreal)

/-- Core theorem: exact discrete Euler imbalance identity (with nonnegative Cauchy–Schwarz Lagrange
defect), parallel-projection contraction, and exact `1:1` equal-rate antipodal `unitRamp` arrival. -/
theorem euler_imbalance_contraction_and_antipodal_closure
    {σ : ℝ → ℝ} (hσ_neg : ∀ z, z ≤ 0 → σ z = 0) (hσ_pos : ∀ z, 0 ≤ z → σ z = z)
    {m d : ℕ} (η : ℝ) (w₁_u : Fin d → ℝ) (w₂_u : ℝ) (u μ : Fin d → ℝ)
    (w₁₀ : Fin m → Fin d → ℝ) (w₂₀ : Fin m → ℝ)
    {ε_goal : ℝ} (hμ : 0 < vecNormSq μ) (hη0 : 0 < η) (hη_step : η * vecNorm μ ≤ 2) (hε : 0 < ε_goal)
    (hGpos : ∃ j : Fin m, 0 < w₂₀ j ∧ 0 < w₁₀ j ⬝ᵥ μ)
    (hGneg : ∃ j : Fin m, w₂₀ j < 0 ∧ w₁₀ j ⬝ᵥ μ < 0) :
    let w₁' : Fin d → ℝ := w₁_u - η • (w₂_u • u)
    let w₂' : ℝ := w₂_u - η * (w₁_u ⬝ᵥ u)
    let defect := vecNormSq w₁_u * vecNormSq u - (w₁_u ⬝ᵥ u) ^ 2
    (w₂' ^ 2 - vecNormSq w₁' = (1 - η ^ 2 * vecNormSq u) * (w₂_u ^ 2 - vecNormSq w₁_u) - η ^ 2 * defect ∧
      0 ≤ defect ∧
      (defect = 0 → w₂' ^ 2 - vecNormSq w₁' = (1 - η ^ 2 * vecNormSq u) * (w₂_u ^ 2 - vecNormSq w₁_u)) ∧
      (defect = 0 → η ^ 2 * vecNormSq u ≤ 1 → |w₂' ^ 2 - vecNormSq w₁'| ≤ |w₂_u ^ 2 - vecNormSq w₁_u|) ∧
      (∀ c : ℝ, let u_par := c • μ; let w₁p := w₁_u - η • (w₂_u • u_par); let w₂p := w₂_u - η * (w₁_u ⬝ᵥ u_par)
        w₂p ^ 2 - (w₁p ⬝ᵥ μ) ^ 2 / vecNormSq μ = (1 - η ^ 2 * vecNormSq u_par) * (w₂_u ^ 2 - (w₁_u ⬝ᵥ μ) ^ 2 / vecNormSq μ))) ∧
    (let traj := antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀;
      (∀ t : ℕ, ∀ j : Fin m,
        (0 < w₂₀ j → 0 < w₁₀ j ⬝ᵥ μ → 0 < (traj t).2 j ∧ 0 < (traj t).1 j ⬝ᵥ μ ∧ σ ((traj t).1 j ⬝ᵥ (-μ)) = 0) ∧
        (w₂₀ j < 0 → w₁₀ j ⬝ᵥ μ < 0 → (traj t).2 j < 0 ∧ (traj t).1 j ⬝ᵥ μ < 0 ∧ σ ((traj t).1 j ⬝ᵥ μ) = 0)) ∧
      (∀ t : ℕ, twoLayerRectifier σ (traj t).1 (traj t).2 μ ≤ twoLayerRectifier σ (traj (t + 1)).1 (traj (t + 1)).2 μ ∧
        twoLayerRectifier σ (traj (t + 1)).1 (traj (t + 1)).2 (-μ) ≤ twoLayerRectifier σ (traj t).1 (traj t).2 (-μ)) ∧
      (∃ T : ℕ, ∀ t : ℕ, T ≤ t → binaryLogisticPairLoss (twoLayerRectifier σ (traj t).1 (traj t).2 μ)
        (twoLayerRectifier σ (traj t).1 (traj t).2 (-μ)) ≤ ε_goal)) := by
  refine ⟨?_, ?_⟩
  · have hid : (w₂_u - η * (w₁_u ⬝ᵥ u)) ^ 2 - vecNormSq (w₁_u - η • (w₂_u • u)) =
        (1 - η ^ 2 * vecNormSq u) * (w₂_u ^ 2 - vecNormSq w₁_u) -
          η ^ 2 * (vecNormSq w₁_u * vecNormSq u - (w₁_u ⬝ᵥ u) ^ 2) := by
      rw [smul_smul, vnsq_sub_smul]; ring
    refine ⟨hid, sub_nonneg.mpr (Finset.sum_mul_sq_le_sq_mul_sq _ w₁_u u),
      fun hd => by rw [hid, hd, mul_zero, sub_zero],
      fun hd hs => by
        rw [hid, hd, mul_zero, sub_zero, abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [sq_nonneg η, vecNormSq_nonneg u]), ?_⟩
    intro c; dsimp only
    have hun : vecNormSq (c • μ) = c ^ 2 * vecNormSq μ := by
      unfold vecNormSq; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hpd : (w₁_u - η • (w₂_u • (c • μ))) ⬝ᵥ μ = w₁_u ⬝ᵥ μ - η * w₂_u * c * vecNormSq μ := by
      have hμμ : μ ⬝ᵥ μ = vecNormSq μ := Finset.sum_congr rfl fun _ _ => (sq _).symm
      simp [sub_dotProduct, smul_dotProduct, hμμ]; ring
    rw [hun, dotProduct_smul, smul_eq_mul, hpd]; field_simp [hμ.ne']; ring
  · intro traj; have hμn : 0 < vecNorm μ := Real.sqrt_pos.mpr hμ
    let bp : ℕ → Fin m → ℝ := fun t j => (traj t).1 j ⬝ᵥ μ / vecNorm μ
    let wp : ℕ → Fin m → ℝ := fun t j => (traj t).2 j
    let fp : ℕ → ℝ := fun t => twoLayerRectifier σ (traj t).1 (traj t).2 μ
    let fn : ℕ → ℝ := fun t => -(twoLayerRectifier σ (traj t).1 (traj t).2 (-μ))
    let q_p := fun t => 1 / (2 * (1 + Real.exp (fp t))); let q_n := fun t => 1 / (2 * (1 + Real.exp (fn t)))
    let s_fn : ℕ → Fin m → ℝ := fun t j =>
      if 0 < (traj t).1 j ⬝ᵥ μ then η * vecNorm μ * q_p t
      else if (traj t).1 j ⬝ᵥ μ < 0 then η * vecNorm μ * q_n t else 0
    have hqh : ∀ u : ℝ, 1 / (2 * (1 + Real.exp u)) ≤ 1 / 2 := fun u =>
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.exp_pos u])
    have hs_bd : ∀ t j, 0 ≤ s_fn t j ∧ s_fn t j ≤ 1 := fun t j => by
      dsimp only [s_fn]; split_ifs
      · exact ⟨by dsimp [q_p]; positivity, (mul_le_mul_of_nonneg_left (hqh (fp t)) (by positivity)).trans (by linarith)⟩
      · exact ⟨by dsimp [q_n]; positivity, (mul_le_mul_of_nonneg_left (hqh (fn t)) (by positivity)).trans (by linarith)⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hstep : ∀ t j, bp (t + 1) j = bp t j + s_fn t j * wp t j ∧ wp (t + 1) j = wp t j + s_fn t j * bp t j := fun t j => by
      have hneg := dotProduct_neg ((traj t).1 j) μ
      have hp' : ∀ q, activeBatchGradVec ((traj t).1 j) ![μ, -μ] (antipodalPairResidualFor σ μ (traj t).1 (traj t).2) = (-q) • μ →
          s_fn t j = η * vecNorm μ * q → bp (t + 1) j = bp t j + s_fn t j * wp t j ∧ wp (t + 1) j = wp t j + s_fn t j * bp t j := fun q hg hs =>
        ⟨by change ((traj t).1 j - η • ((traj t).2 j • activeBatchGradVec _ _ _)) ⬝ᵥ μ / vecNorm μ = _
            rw [hg, hs]; dsimp [bp, wp]; simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
            have hμsq : μ ⬝ᵥ μ = vecNorm μ ^ 2 := by rw [sq_vecNorm]; exact Finset.sum_congr rfl fun _ _ => (sq _).symm
            rw [hμsq]; field_simp [hμn.ne']; ring,
         by change (traj t).2 j - η * ((traj t).1 j ⬝ᵥ activeBatchGradVec _ _ _) = _
            rw [hg, hs]; dsimp [bp, wp]; simp only [dotProduct_smul, smul_eq_mul]; field_simp [hμn.ne']; ring⟩
      rcases lt_trichotomy ((traj t).1 j ⬝ᵥ μ) 0 with hn | hz | hp
      · exact hp' (q_n t) (by ext i; simp [activeBatchGradVec, Fin.sum_univ_two, antipodalPairResidualFor, hneg, hn, not_lt.mpr hn.le, q_n, fn]; ring)
          (by simp [s_fn, hn, not_lt.mpr hn.le])
      · exact hp' 0 (by ext i; simp [activeBatchGradVec, Fin.sum_univ_two, hneg, hz]) (by simp [s_fn, hz])
      · exact hp' (q_p t) (by ext i; simp [activeBatchGradVec, Fin.sum_univ_two, antipodalPairResidualFor, hneg, hp, not_lt.mpr hp.le, q_p, fp]; ring)
          (by simp [s_fn, hp])
    have hfp_eq : ∀ t, fp t = vecNorm μ * ∑ j : Fin m, wp t j * σ (bp t j) := fun t => by
      dsimp [fp, twoLayerRectifier, bp, wp]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [← rect_scale hσ_neg hσ_pos hμn]; ring
    have hfn_eq : ∀ t, fn t = vecNorm μ * ∑ j : Fin m, (-wp t j) * σ (-bp t j) := fun t => by
      dsimp [fn, twoLayerRectifier, bp, wp]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [dotProduct_neg, ← rect_scale hσ_neg hσ_pos (a := -((traj t).1 j ⬝ᵥ μ)) hμn, neg_div]; ring
    let s_min := η * vecNorm μ * (ε_goal / (2 * (1 + ε_goal)))
    obtain ⟨j_p, hwp0, hap0⟩ := hGpos; obtain ⟨j_n, hwn0, han0⟩ := hGneg
    have hrp := signed_cone_reach hσ_neg hσ_pos hμn (by positivity : 0 < s_min) bp wp s_fn fp j_p hfp_eq hs_bd hstep (div_pos hap0 hμn) hwp0 fun t hbt _ hlt => by
      simp only [s_fn, (div_pos_iff_of_pos_right hμn).mp hbt, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (q_ge_of_lt_log_inv hε hlt) (by positivity)
    have hrn := signed_cone_reach hσ_neg hσ_pos hμn (by positivity : 0 < s_min) (fun t j => -bp t j) (fun t j => -wp t j) s_fn fn j_n hfn_eq hs_bd
      (fun t j => ⟨by linarith [(hstep t j).1], by linarith [(hstep t j).2]⟩)
      (by dsimp [bp, traj, antipodalEqualRateTrajFor]; linarith [div_neg_of_neg_of_pos han0 hμn])
      (by dsimp [wp, traj, antipodalEqualRateTrajFor]; linarith) fun t hbt _ hlt => by
        have hn : (traj t).1 j_n ⬝ᵥ μ < 0 := by
          have h1 : (traj t).1 j_n ⬝ᵥ μ / vecNorm μ < 0 := by dsimp [bp] at hbt; linarith
          rwa [div_lt_iff₀ hμn, zero_mul] at h1
        simp only [s_fn, not_lt.mpr hn.le, ↓reduceIte, hn]; exact mul_le_mul_of_nonneg_left (q_ge_of_lt_log_inv hε hlt) (by positivity)
    refine ⟨fun t j => ⟨fun hw ha => ?_, fun hw ha => ?_⟩,
      fun t => ⟨hrp.1 t, by dsimp [fn] at hrn; linarith [hrn.1 t]⟩, ?_⟩
    · have h := pos_cone_inv (b := fun k => bp k j) (w := fun k => wp k j) (s := fun k => s_fn k j)
        (fun k => (hs_bd k j).1) (fun k => hstep k j) (div_pos ha hμn) hw t
      have ha' := (div_pos_iff_of_pos_right hμn).mp h.2
      exact ⟨h.1, ha', by rw [dotProduct_neg]; exact hσ_neg _ (by linarith)⟩
    · have h := pos_cone_inv (b := fun k => -bp k j) (w := fun k => -wp k j) (s := fun k => s_fn k j)
        (fun k => (hs_bd k j).1) (fun k => ⟨by linarith [(hstep k j).1], by linarith [(hstep k j).2]⟩)
        (by dsimp [bp, traj, antipodalEqualRateTrajFor]; linarith [div_neg_of_neg_of_pos ha hμn])
        (by dsimp [wp, traj, antipodalEqualRateTrajFor]; linarith) t
      have ha' : (traj t).1 j ⬝ᵥ μ < 0 := by
        have h1 : (traj t).1 j ⬝ᵥ μ / vecNorm μ < 0 := by dsimp [bp] at h; linarith [h.2]
        rwa [div_lt_iff₀ hμn, zero_mul] at h1
      exact ⟨by dsimp [wp] at h; linarith [h.1], ha', hσ_neg _ ha'.le⟩
    · obtain ⟨T₁, hT₁⟩ := hrp.2; obtain ⟨T₂, hT₂⟩ := hrn.2
      exact ⟨max T₁ T₂, fun t ht => by
        unfold binaryLogisticPairLoss
        have hp_l := log_loss_le_of_log_inv hε (hT₁ t ((le_max_left T₁ T₂).trans ht))
        have hn_l := by simpa [fn] using log_loss_le_of_log_inv hε (hT₂ t ((le_max_right T₁ T₂).trans ht))
        linarith⟩

/-- Global Lipschitz bound on a two-layer `σ`-network (`|σ a - σ b| ≤ |a - b|`) and AM–GM ceiling. -/
lemma twoLayerRectifier_lipschitz {σ : ℝ → ℝ} (hσ_lip : ∀ a b : ℝ, |σ a - σ b| ≤ |a - b|)
    {m d : ℕ} (w₁ : Fin m → Fin d → ℝ) (w₂ : Fin m → ℝ) (x x₀ : Fin d → ℝ) :
    let L_lip : ℝ := ∑ j : Fin m, |w₂ j| * vecNorm (w₁ j)
    |twoLayerRectifier σ w₁ w₂ x - twoLayerRectifier σ w₁ w₂ x₀| ≤ L_lip * vecNorm (x - x₀) ∧
      L_lip ≤ (1 / 2) * ∑ j : Fin m, (w₂ j ^ 2 + vecNormSq (w₁ j)) := by
  intro L_lip; refine ⟨?_, ?_⟩
  · have hsub : twoLayerRectifier σ w₁ w₂ x - twoLayerRectifier σ w₁ w₂ x₀ =
        ∑ j : Fin m, w₂ j * (σ (w₁ j ⬝ᵥ x) - σ (w₁ j ⬝ᵥ x₀)) := by
      dsimp [twoLayerRectifier]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsub]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_; rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hσ_lip _ _).trans ?_) (abs_nonneg _)
    rw [← dotProduct_sub]; exact abs_dot_le_vecNorm_mul (w₁ j) (x - x₀)
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => by
      nlinarith [sq_nonneg (|w₂ j| - vecNorm (w₁ j)), sq_abs (w₂ j), sq_vecNorm (w₁ j)]

lemma antipodalEqualRateTrajFor_grad_collinear {σ : ℝ → ℝ} {m d : ℕ} (η : ℝ) (μ : Fin d → ℝ)
    (w₁₀ : Fin m → Fin d → ℝ) (w₂₀ : Fin m → ℝ) (t : ℕ) (j : Fin m) :
    ∃ q : ℝ, 0 ≤ q ∧
      activeBatchGradVec ((antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).1 j) ![μ, -μ]
        (antipodalPairResidualFor σ μ (antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).1
          (antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).2) = (-q) • μ := by
  set st := antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t
  have hneg := dotProduct_neg (st.1 j) μ
  rcases lt_trichotomy (st.1 j ⬝ᵥ μ) 0 with hn | hz | hp
  · refine ⟨1 / (2 * (1 + Real.exp (-(twoLayerRectifier σ st.1 st.2 (-μ))))), by positivity, ?_⟩
    ext i; simp [activeBatchGradVec, Fin.sum_univ_two, antipodalPairResidualFor,
      hneg, hn, not_lt.mpr hn.le]; ring
  · refine ⟨0, le_rfl, ?_⟩
    ext i; simp [activeBatchGradVec, Fin.sum_univ_two, hneg, hz]
  · refine ⟨1 / (2 * (1 + Real.exp (twoLayerRectifier σ st.1 st.2 μ))), by positivity, ?_⟩
    ext i; simp [activeBatchGradVec, Fin.sum_univ_two, antipodalPairResidualFor,
      hneg, hp, not_lt.mpr hp.le]; ring

lemma antipodalEqualRateTrajFor_span_mu {σ : ℝ → ℝ} {m d : ℕ} (η : ℝ) (μ : Fin d → ℝ)
    (w₁₀ : Fin m → Fin d → ℝ) (w₂₀ : Fin m → ℝ) (t : ℕ) (j : Fin m) :
    ∃ α : ℝ, (antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).1 j = w₁₀ j + α • μ := by
  induction t with
  | zero => exact ⟨0, by simp [antipodalEqualRateTrajFor]⟩
  | succ t ih =>
    obtain ⟨α, hα⟩ := ih
    obtain ⟨q, _, hq⟩ := antipodalEqualRateTrajFor_grad_collinear (σ := σ) η μ w₁₀ w₂₀ t j
    refine ⟨α + η * (antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).2 j * q, ?_⟩
    change (antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).1 j -
      η • ((antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).2 j • activeBatchGradVec _ _ _) = _
    rw [hq, hα]; ext i; simp; ring

lemma antipodalEqualRateTrajFor_aligned_sign {σ : ℝ → ℝ} {m d : ℕ} {η : ℝ} (hη0 : 0 < η)
    (μ : Fin d → ℝ) (w₁₀ : Fin m → Fin d → ℝ) (w₂₀ : Fin m → ℝ) (j : Fin m) {c₀ : ℝ}
    (hc₀ : w₁₀ j = c₀ • μ) (hs₀ : (0 ≤ w₂₀ j ∧ 0 ≤ c₀) ∨ (w₂₀ j ≤ 0 ∧ c₀ ≤ 0)) :
    ∀ t : ℕ, ∃ c : ℝ, (antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).1 j = c • μ ∧
      ((0 ≤ (antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).2 j ∧ 0 ≤ c) ∨
        ((antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).2 j ≤ 0 ∧ c ≤ 0)) := by
  have hμμ : μ ⬝ᵥ μ = vecNormSq μ := Finset.sum_congr rfl fun _ _ => (sq _).symm
  have hμnn : 0 ≤ vecNormSq μ := vecNormSq_nonneg μ
  intro t; induction t with
  | zero => exact ⟨c₀, hc₀, hs₀⟩
  | succ t ih =>
    obtain ⟨c, hc, hs⟩ := ih
    obtain ⟨q, hq0, hq⟩ := antipodalEqualRateTrajFor_grad_collinear (σ := σ) η μ w₁₀ w₂₀ t j
    have hηq : 0 ≤ η * q := mul_nonneg hη0.le hq0
    refine ⟨c + η * q * (antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).2 j, ?_, ?_⟩
    · change (antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).1 j -
        η • ((antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).2 j • activeBatchGradVec _ _ _) = _
      rw [hq, hc]; ext i; simp; ring
    · have hw' : (antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ (t + 1)).2 j =
          (antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).2 j + η * q * vecNormSq μ * c := by
        change (antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).2 j -
          η * ((antipodalEqualRateTrajFor σ η μ w₁₀ w₂₀ t).1 j ⬝ᵥ activeBatchGradVec _ _ _) = _
        rw [hq, hc]; simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hμμ]; ring
      rw [hw']; rcases hs with ⟨hw, hc'⟩ | ⟨hw, hc'⟩
      · exact Or.inl ⟨by nlinarith [mul_nonneg hηq hμnn], by nlinarith⟩
      · exact Or.inr ⟨by nlinarith [mul_nonneg hηq hμnn], by nlinarith⟩

end
end Paper.Library.RatchetFlow.HyperbolicCoupled.EulerEqualRateCore
