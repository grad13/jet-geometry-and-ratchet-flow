module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic
public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
public import Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity

/-!
# TrajectoryDischarge.Core: Single-Neuron Separation & CE Self-Quenching Braking
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.PillarNecessity.AntiMonopolyValleyIFF
open Paper.Library.Common.LinearAlgebra
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Universal `(M2)` Single-Neuron Valley Exclusivity `IFF` & Convex-Hull Obstruction -/
/-- Single-neuron multiclass logit `v_c * W.σ(α ⟨w, x⟩ + b₁) + b_{out, c}`. -/
def singleNeuronLogit (W : OrderKJetMotherWavelet) {d C : ℕ}
    (w : Fin d → ℝ) (α b₁ : ℝ) (v b_out : Fin C → ℝ) (x : Fin d → ℝ) (c : Fin C) : ℝ :=
  v c * W.σ (α * (w ⬝ᵥ x) + b₁) + b_out c

lemma singleNeuronLogit_sub (W : OrderKJetMotherWavelet) {d C : ℕ}
    (w : Fin d → ℝ) (α b₁ : ℝ) (v b_out : Fin C → ℝ) (x : Fin d → ℝ) (y₁ y₂ : Fin C) :
    singleNeuronLogit W w α b₁ v b_out x y₁ - singleNeuronLogit W w α b₁ v b_out x y₂ =
      (v y₁ - v y₂) * W.σ (α * (w ⬝ᵥ x) + b₁) + (b_out y₁ - b_out y₂) := by
  unfold singleNeuronLogit; ring

private lemma jetK_exists_jet2_bound (σ : ℝ → ℝ) (h : ℝ) :
    ∀ (d : ℕ) (z : ℝ), ∃ r ≤ d,
      |jetK σ h (d + 2) z| ≤ (2 : ℝ) ^ d * |jet2 σ h (z + ((r : ℝ) + 1) * h)|
  | 0, z => ⟨0, le_rfl, by
      rw [pow_zero, one_mul]; refine le_of_eq (congrArg abs ?_)
      simp only [jetK, jet2, Nat.cast_zero, zero_add, one_mul, add_sub_cancel_right]; ring⟩
  | d + 1, z => by
      obtain ⟨r₁, hr₁, h₁⟩ := jetK_exists_jet2_bound σ h d (z + h)
      obtain ⟨r₂, hr₂, h₂⟩ := jetK_exists_jet2_bound σ h d z
      have hsh : (z + h) + ((r₁ : ℝ) + 1) * h = z + (((r₁ + 1 : ℕ) : ℝ) + 1) * h := by push_cast; ring
      rw [hsh] at h₁
      have htri : |jetK σ h (d + 1 + 2) z| ≤
          |jetK σ h (d + 2) (z + h)| + |jetK σ h (d + 2) z| := abs_sub _ _
      rcases le_total |jet2 σ h (z + (((r₁ + 1 : ℕ) : ℝ) + 1) * h)|
          |jet2 σ h (z + ((r₂ : ℝ) + 1) * h)| with hle | hle
      · refine ⟨r₂, Nat.le_succ_of_le hr₂, htri.trans ?_⟩
        rw [pow_succ]; nlinarith [ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d) ]
      · refine ⟨r₁ + 1, Nat.succ_le_succ hr₁, htri.trans ?_⟩
        rw [pow_succ]; nlinarith [ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d) ]

lemma single_neuron_sep_construct
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {ι : Type*} {d C : ℕ} (S S_opp : Finset ι) (hS : S.Nonempty) (hSopp : S_opp.Nonempty)
    (x : ι → (Fin d → ℝ)) (w : Fin d → ℝ)
    (y_pos y_neg : Fin C) (hy : y_pos ≠ y_neg) {γ : ℝ} (hγ : 0 < γ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S_opp, w ⬝ᵥ x j < w ⬝ᵥ x i) :
    ∃ (α b₁ : ℝ) (v b_out : Fin C → ℝ), 0 < α ∧
      (∀ i ∈ S, γ ≤ singleNeuronLogit W w α b₁ v b_out (x i) y_pos -
                    singleNeuronLogit W w α b₁ v b_out (x i) y_neg) ∧
      (∀ j ∈ S_opp, γ ≤ singleNeuronLogit W w α b₁ v b_out (x j) y_neg -
                        singleNeuronLogit W w α b₁ v b_out (x j) y_pos) := by
  classical
  obtain ⟨r, _, hr_bd⟩ := jetK_exists_jet2_bound W.σ W.h (W.k_star - 2) z_star
  rw [Nat.sub_add_cancel W.hk_ge_two] at hr_bd
  set z₂ : ℝ := z_star + ((r : ℝ) + 1) * W.h
  set Δσ : ℝ := W.σ (z₂ + W.h) - W.σ (z₂ - W.h)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (W.k_star - 2) := by positivity
  have hjet_le : |jet2 W.σ W.h z₂| ≤ Δσ := by
    have ha := W.hσ_mono z₂ (z₂ + W.h) (by linarith [W.hh_pos])
    have hb := W.hσ_mono (z₂ - W.h) z₂ (by linarith [W.hh_pos])
    dsimp [Δσ]; unfold jet2; rw [abs_le]; constructor <;> linarith
  have hgap : W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) ≤ Δσ := by
    rw [div_le_iff₀ hpow_pos, mul_comm]
    exact (W.hactive_floor z_star hz_star).trans (hr_bd.trans (mul_le_mul_of_nonneg_left hjet_le hpow_pos.le))
  have hΔ_pos : 0 < Δσ := lt_of_lt_of_le (div_pos W.hκ_pos hpow_pos) hgap
  let P : Finset ℝ := S.image (fun i => w ⬝ᵥ x i); let Q : Finset ℝ := S_opp.image (fun j => w ⬝ᵥ x j)
  let m_pos : ℝ := P.min' (hS.image _); let M_neg : ℝ := Q.max' (hSopp.image _)
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem P (hS.image _))
  obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.mem_image.mp (Finset.max'_mem Q (hSopp.image _))
  have hdiff_pos : 0 < m_pos - M_neg :=
    sub_pos.mpr (by dsimp [m_pos, M_neg]; rw [← hi₀_eq, ← hj₀_eq]; exact hsep i₀ hi₀ j₀ hj₀)
  let α : ℝ := 2 * W.h / (m_pos - M_neg); have hα_pos : 0 < α := div_pos (mul_pos two_pos W.hh_pos) hdiff_pos
  let b₁ : ℝ := (z₂ + W.h) - α * m_pos; let A : ℝ := 2 * γ / Δσ
  have hA_pos : 0 < A := div_pos (mul_pos two_pos hγ) hΔ_pos
  let σ_mid : ℝ := (W.σ (z₂ + W.h) + W.σ (z₂ - W.h)) / 2
  let v : Fin C → ℝ := fun c => if c = y_pos then A else 0
  let b_out : Fin C → ℝ := fun c => if c = y_pos then -A * σ_mid else 0
  have hv_diff : v y_pos - v y_neg = A := by simp [v, hy.symm]
  have hb_diff : b_out y_pos - b_out y_neg = -A * σ_mid := by simp [b_out, hy.symm]
  refine ⟨α, b₁, v, b_out, hα_pos, fun i hi => ?_, fun j hj => ?_⟩
  · have hmi : m_pos ≤ w ⬝ᵥ x i := Finset.min'_le P _ (Finset.mem_image_of_mem _ hi)
    have hσi := W.hσ_mono _ _ (by dsimp [b₁]; linarith [mul_le_mul_of_nonneg_left hmi hα_pos.le] :
      z₂ + W.h ≤ α * (w ⬝ᵥ x i) + b₁)
    rw [singleNeuronLogit_sub, hv_diff, hb_diff]
    have htarget : A * W.σ (z₂ + W.h) + -A * σ_mid = γ := by dsimp [A, σ_mid]; field_simp [hΔ_pos.ne']; dsimp [Δσ]; ring
    linarith [mul_le_mul_of_nonneg_left hσi hA_pos.le]
  · have hMj : w ⬝ᵥ x j ≤ M_neg := Finset.le_max' Q _ (Finset.mem_image_of_mem _ hj)
    have hM_eq : α * M_neg + b₁ = z₂ - W.h := by dsimp [α, b₁]; field_simp [hdiff_pos.ne']; ring
    have hσj := W.hσ_mono _ _ (by rw [← hM_eq]; linarith [mul_le_mul_of_nonneg_left hMj hα_pos.le] :
      α * (w ⬝ᵥ x j) + b₁ ≤ z₂ - W.h)
    rw [singleNeuronLogit_sub, show v y_neg - v y_pos = -A by linarith,
      show b_out y_neg - b_out y_pos = A * σ_mid by linarith]
    have htarget : -A * W.σ (z₂ - W.h) + A * σ_mid = γ := by dsimp [A, σ_mid]; field_simp [hΔ_pos.ne']; dsimp [Δσ]; ring
    linarith [mul_le_mul_of_nonneg_left hσj hA_pos.le]

/-- **Universal `(M2)` Single-Neuron Convex-Hull Sign-Obstruction Theorem**:
No single `(M2)` neuron (for any `α, b₁ ∈ ℝ` and any `v, b_out`) can assign margin `γ > 0` for
`y_pos` over `y_neg` at `x₁, x₂` while assigning margin `γ > 0` for `y_neg` over `y_pos` at a
convex combination `x_opp = lam • x₁ + (1 - lam) • x₂` (`0 ≤ lam ≤ 1`). -/
theorem OrderKJetMotherWavelet.signed_single_neuron_convex_hull_impossibility
    (W : OrderKJetMotherWavelet) {d C : ℕ}
    (w : Fin d → ℝ) (α b₁ : ℝ) (v b_out : Fin C → ℝ)
    (y_pos y_neg : Fin C) {γ lam : ℝ} (hγ : 0 < γ)
    (x₁ x₂ x_opp : Fin d → ℝ) (hconv : x_opp = lam • x₁ + (1 - lam) • x₂)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ¬(γ ≤ singleNeuronLogit W w α b₁ v b_out x₁ y_pos -
            singleNeuronLogit W w α b₁ v b_out x₁ y_neg ∧
      γ ≤ singleNeuronLogit W w α b₁ v b_out x₂ y_pos -
            singleNeuronLogit W w α b₁ v b_out x₂ y_neg ∧
      γ ≤ singleNeuronLogit W w α b₁ v b_out x_opp y_neg -
            singleNeuronLogit W w α b₁ v b_out x_opp y_pos) := by
  rintro ⟨h1, h2, h3⟩
  rw [singleNeuronLogit_sub] at h1 h2 h3
  set u₁ : ℝ := α * (w ⬝ᵥ x₁) + b₁
  set u₂ : ℝ := α * (w ⬝ᵥ x₂) + b₁
  set u_opp : ℝ := α * (w ⬝ᵥ x_opp) + b₁
  have hu_conv : u_opp = lam * u₁ + (1 - lam) * u₂ := by
    dsimp [u₁, u₂, u_opp]
    rw [hconv, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hpair1 : 2 * γ ≤ (v y_pos - v y_neg) * (W.σ u₁ - W.σ u_opp) := by linarith
  have hpair2 : 2 * γ ≤ (v y_pos - v y_neg) * (W.σ u₂ - W.σ u_opp) := by linarith
  rcases le_total u₁ u₂ with h12 | h21
  · have hlo : W.σ u₁ ≤ W.σ u_opp := W.hσ_mono u₁ u_opp (by rw [hu_conv]; nlinarith)
    have hhi : W.σ u_opp ≤ W.σ u₂ := W.hσ_mono u_opp u₂ (by rw [hu_conv]; nlinarith)
    rcases le_or_gt 0 (v y_pos - v y_neg) with hv | hv <;> nlinarith
  · have hlo : W.σ u₂ ≤ W.σ u_opp := W.hσ_mono u₂ u_opp (by rw [hu_conv]; nlinarith)
    have hhi : W.σ u_opp ≤ W.σ u₁ := W.hσ_mono u_opp u₁ (by rw [hu_conv]; nlinarith)
    rcases le_or_gt 0 (v y_pos - v y_neg) with hv | hv <;> nlinarith

/-! ## Section 2 — CE Self-Quenching, Probability-Dominance Cross-Valley Braking & Balanced Cap -/
private lemma sum_exp_pos' {C : ℕ} [NeZero C] (z : Fin C → ℝ) : 0 < ∑ c : Fin C, Real.exp (z c) :=
  Finset.sum_pos (fun c _ => Real.exp_pos (z c)) Finset.univ_nonempty
private lemma softmaxProb_pos' {C : ℕ} [NeZero C] (z : Fin C → ℝ) (c : Fin C) : 0 < softmaxProb z c :=
  div_pos (Real.exp_pos _) (sum_exp_pos' z)
private lemma sum_softmaxProb' {C : ℕ} [NeZero C] (z : Fin C → ℝ) : ∑ c : Fin C, softmaxProb z c = 1 := by
  unfold softmaxProb; rw [← Finset.sum_div, div_self (sum_exp_pos' z).ne']

/-- **Multiclass CE Residual Self-Quenching, Probability-Dominance Braking & Balanced Layer Cap**:
1. **(a) Exponential Same-Class Residual Quenching** (`1 - p_{y_i} ≤ (C - 1) e^{-γ_i}` and
   `‖p - e_{y_i}‖₂ ≤ √2 (C - 1) e^{-γ_i}`),
2. **(b) Exact Multiclass Probability-Dominance Cross-Valley Braking** (`< 0` whenever
   `p_{y_*} > (v_{y_i} - v_min) / (v_{y_*} - v_min)`, and unconditionally `< 0` for all `z` at `C = 2`),
3. **(c) Oscillation-Proof `(τ, η)`-Free Balanced Frobenius Cap** (`‖W_ℓ‖_F² ≤ M_prod + B_bal`). -/
theorem ce_self_quenching_braking_and_euler_cap :
    (∀ {C : ℕ} (z : Fin C → ℝ) (y_i : Fin C) {γ_i : ℝ},
      (∀ c : Fin C, c ≠ y_i → γ_i ≤ z y_i - z c) →
      1 - softmaxProb z y_i ≤ ((C : ℝ) - 1) * Real.exp (-γ_i) ∧
        Real.sqrt (∑ c : Fin C, (softmaxProb z c - if c = y_i then 1 else 0) ^ 2) ≤
          Real.sqrt 2 * ((C : ℝ) - 1) * Real.exp (-γ_i)) ∧
    (∀ {C : ℕ} (z v : Fin C → ℝ) (y_i y_star : Fin C) {v_min : ℝ},
      y_star ≠ y_i → (∀ c : Fin C, v c ≤ v y_star) → v y_i < v y_star →
      (∀ c : Fin C, v_min ≤ v c) →
      (v y_i - v_min) / (v y_star - v_min) < softmaxProb z y_star →
      - (∑ c : Fin C, (softmaxProb z c - if c = y_i then 1 else 0) * v c) < 0) ∧
    (∀ (z v : Fin 2 → ℝ) (y_i y_star : Fin 2),
      y_star ≠ y_i → v y_i < v y_star →
      - (∑ c : Fin 2, (softmaxProb z c - if c = y_i then 1 else 0) * v c) < 0) ∧
    (∀ {m₁ d₁ m₂ d₂ : ℕ} (W₁ : Matrix (Fin m₁) (Fin d₁) ℝ) (W₂ : Matrix (Fin m₂) (Fin d₂) ℝ)
      {Δ_bal B_bal M_prod : ℝ},
      frobSq W₁ - frobSq W₂ = Δ_bal → |Δ_bal| ≤ B_bal →
      frobSq W₁ * frobSq W₂ ≤ M_prod ^ 2 → 0 ≤ M_prod →
      frobSq W₁ ≤ M_prod + B_bal ∧ frobSq W₂ ≤ M_prod + B_bal) := by
  have hbrake : ∀ {C : ℕ} (z v : Fin C → ℝ) (y_i y_star : Fin C) {v_min : ℝ},
      y_star ≠ y_i → (∀ c : Fin C, v c ≤ v y_star) → v y_i < v y_star →
      (∀ c : Fin C, v_min ≤ v c) →
      (v y_i - v_min) / (v y_star - v_min) < softmaxProb z y_star →
      - (∑ c : Fin C, (softmaxProb z c - if c = y_i then 1 else 0) * v c) < 0 := by
    intro C z v y_i y_star v_min _hy_ne _hv_max hv_strict hv_min hprob
    have : NeZero C := ⟨y_i.pos.ne'⟩
    have hdenom : 0 < v y_star - v_min := by linarith [hv_min y_i]
    have hgt : v y_i - v_min < softmaxProb z y_star * (v y_star - v_min) := (div_lt_iff₀ hdenom).mp hprob
    have hsplit : ∑ c : Fin C, softmaxProb z c * v c =
        v_min + ∑ c : Fin C, softmaxProb z c * (v c - v_min) := by
      simp_rw [show ∀ c : Fin C, softmaxProb z c * v c =
        softmaxProb z c * v_min + softmaxProb z c * (v c - v_min) from fun _ => by ring,
        Finset.sum_add_distrib, ← Finset.sum_mul, sum_softmaxProb' z, one_mul]
    have hsingle := Finset.single_le_sum
      (f := fun c : Fin C => softmaxProb z c * (v c - v_min))
      (fun c _ => mul_nonneg (softmaxProb_pos' z c).le (sub_nonneg.mpr (hv_min c))) (Finset.mem_univ y_star)
    have hgrad : ∑ c : Fin C, (softmaxProb z c - if c = y_i then 1 else 0) * v c =
        (∑ c : Fin C, softmaxProb z c * v c) - v y_i := by simp [sub_mul, Finset.sum_sub_distrib]
    linarith
  refine ⟨?_, hbrake, ?_, ?_⟩
  · intro C z y_i γ_i hmargin
    have : NeZero C := ⟨y_i.pos.ne'⟩
    have hC1 : 1 ≤ C := y_i.pos
    set E := Finset.univ.erase y_i
    have hcardE : (E.card : ℝ) = (C : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y_i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hC1, Nat.cast_one]
    have herase_sum : ∑ c ∈ E, softmaxProb z c = 1 - softmaxProb z y_i := by
      linarith [Finset.add_sum_erase Finset.univ (softmaxProb z) (Finset.mem_univ y_i), sum_softmaxProb' z]
    have hpc_ub : ∀ c ∈ E, softmaxProb z c ≤ Real.exp (-γ_i) := fun c hc => by
      have hne : c ≠ y_i := Finset.ne_of_mem_erase hc
      have hexp_le : Real.exp (z c) ≤ Real.exp (-γ_i) * Real.exp (z y_i) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hmargin c hne])
      have hy_le : Real.exp (z y_i) ≤ ∑ k : Fin C, Real.exp (z k) :=
        Finset.single_le_sum (fun k _ => (Real.exp_pos (z k)).le) (Finset.mem_univ y_i)
      unfold softmaxProb
      rw [div_le_iff₀ (sum_exp_pos' z)]
      exact hexp_le.trans (mul_le_mul_of_nonneg_left hy_le (Real.exp_pos _).le)
    have h1 : 1 - softmaxProb z y_i ≤ ((C : ℝ) - 1) * Real.exp (-γ_i) := by
      rw [← herase_sum, ← hcardE]
      exact (Finset.sum_le_sum hpc_ub).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    have h1_nn : 0 ≤ 1 - softmaxProb z y_i := by
      rw [← herase_sum]; exact Finset.sum_nonneg fun c _ => (softmaxProb_pos' z c).le
    have hsq_sum : ∑ c : Fin C, (softmaxProb z c - if c = y_i then 1 else 0) ^ 2 ≤
        2 * (1 - softmaxProb z y_i) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y_i)]
      simp only [↓reduceIte]
      have hE_sq : ∑ c ∈ E, (softmaxProb z c - if c = y_i then 1 else 0) ^ 2 ≤
          (1 - softmaxProb z y_i) ^ 2 := by
        calc ∑ c ∈ E, (softmaxProb z c - if c = y_i then 1 else 0) ^ 2
            = ∑ c ∈ E, softmaxProb z c * softmaxProb z c :=
                Finset.sum_congr rfl fun c hc => by simp [Finset.ne_of_mem_erase hc, sq]
          _ ≤ ∑ c ∈ E, softmaxProb z c * (1 - softmaxProb z y_i) :=
                Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
                  (herase_sum ▸ Finset.single_le_sum (fun k _ => (softmaxProb_pos' z k).le) hc)
                  (softmaxProb_pos' z c).le
          _ = (1 - softmaxProb z y_i) ^ 2 := by rw [← Finset.sum_mul, herase_sum, sq]
      linarith [show (softmaxProb z y_i - 1) ^ 2 = (1 - softmaxProb z y_i) ^ 2 by ring]
    have hrhs_nn : 0 ≤ Real.sqrt 2 * ((C : ℝ) - 1) * Real.exp (-γ_i) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith [h1_nn.trans h1])) (Real.exp_pos _).le
    have hsq_ub : ∑ c : Fin C, (softmaxProb z c - if c = y_i then 1 else 0) ^ 2 ≤
        (Real.sqrt 2 * ((C : ℝ) - 1) * Real.exp (-γ_i)) ^ 2 := by
      have hrew : 2 * (((C : ℝ) - 1) * Real.exp (-γ_i)) ^ 2 =
          (Real.sqrt 2 * ((C : ℝ) - 1) * Real.exp (-γ_i)) ^ 2 := by
        calc 2 * (((C : ℝ) - 1) * Real.exp (-γ_i)) ^ 2
            = (Real.sqrt 2) ^ 2 * (((C : ℝ) - 1) * Real.exp (-γ_i)) ^ 2 := by rw [Real.sq_sqrt two_pos.le]
          _ = (Real.sqrt 2 * ((C : ℝ) - 1) * Real.exp (-γ_i)) ^ 2 := by ring
      exact hsq_sum.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1_nn h1 2) two_pos.le).trans_eq hrew)
    exact ⟨h1, (Real.sqrt_le_sqrt hsq_ub).trans_eq (Real.sqrt_sq hrhs_nn)⟩
  · intro z v y_i y_star hy_ne hv_strict
    have hv_max : ∀ c : Fin 2, v c ≤ v y_star := fun c => by
      fin_cases c <;> fin_cases y_i <;> fin_cases y_star <;> simp at hy_ne hv_strict ⊢ <;> linarith
    have hv_min : ∀ c : Fin 2, v y_i ≤ v c := fun c => by
      fin_cases c <;> fin_cases y_i <;> fin_cases y_star <;> simp at hy_ne hv_strict ⊢ <;> linarith
    exact hbrake z v y_i y_star hy_ne hv_max hv_strict hv_min
      (by rw [sub_self, zero_div]; exact softmaxProb_pos' z y_star)
  · intro m₁ d₁ m₂ d₂ W₁ W₂ Δ_bal B_bal M_prod hbal hΔ hprod hM
    obtain ⟨hΔ_lo, hΔ_hi⟩ := abs_le.mp hΔ
    refine ⟨by by_contra hgt; nlinarith, by by_contra hgt; nlinarith⟩

/-- **Multiclass `C = 3` Small-Amplitude Non-Braking Sharpness Witness**:
At `C = 3`, `v = ![1, 9/10, -10]`, `z = ![0, 0, 0]`, `y_i = 1`, `y_star = 0`, `softmaxProb z y_star = 1/3`
lies below `(v y_i - v_min) / (v y_star - v_min) = (109/10) / 11 = 109/110`, and the negative-gradient
drive `- ∑_c (p_c - 1_{c = y_i}) v_c = 18 / 5 > 0` fails to brake! -/
theorem multiclass_small_amplitude_non_braking_witness :
    let v : Fin 3 → ℝ := ![1, (9 : ℝ) / 10, -10]
    let z : Fin 3 → ℝ := ![0, 0, 0]
    let y_i : Fin 3 := 1
    let y_star : Fin 3 := 0
    y_star ≠ y_i ∧ (∀ c : Fin 3, v c ≤ v y_star) ∧ v y_i < v y_star ∧
      - ∑ c : Fin 3, (softmaxProb z c - if c = y_i then 1 else 0) * v c > 0 := by
  dsimp only
  refine ⟨by decide, fun c => by fin_cases c <;> norm_num, by norm_num, ?_⟩
  simp [Fin.sum_univ_three, softmaxProb]
  norm_num

end
end Paper.Library.CoherentFitting.PillarNecessity.AntiMonopolyValleyIFF
