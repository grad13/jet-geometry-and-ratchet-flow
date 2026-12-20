module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.HyperbolicCoupled.CoupledOptimizerSelfAlignment
public import Paper.Library.Common.SchurRationalMatrixLemmas

/-!
# `Paper.Chapters.Ch12_HyperbolicCoupledAlignment.OddRankHolonomyEscape`

Chapter 12:
Odd-Rank Skew-Commutator Obstruction (`det(SK + KS) = 0`) and
Multi-Batch (`r ≥ 2`, including odd `r ≥ 3`) Discrete Holonomy Saddle Escape.

For any symmetric `S` and skew-symmetric `K` (`Kᵀ = -K`), the anticommutator
`A = S * K + K * S` is skew-symmetric (`Aᵀ = -A`), so at every odd rank `r`
one has `A.det = 0` identically: a single 2-batch skew pair `(S + K, S - K)`
always leaves a trapped kernel direction (and at `r = 1`, `K = 0` is forced).
Using two skew perturbations `K₁, K₂` (equivalently the unbiased 3-batch cycle
`B₁ = S + K₁`, `B₂ = S + K₂`, `B₃ = S - K₁ - K₂`) whose anticommutators
`A₁, A₂` have trivial joint kernel `ker(A₁) ∩ ker(A₂) = {0}`, both the sum of
two-pair bonding Grams and the cumulative 3-batch holonomy commutator Gram are
strictly positive definite (`PosDef`) with explicit rational Schur quadratic floors
for every rank `r ≥ 2` (even and odd alike), witnessed concretely at `r = 3`.
-/

namespace Paper.Chapters.Ch12_HyperbolicCoupledAlignment.OddRankHolonomyEscape

open Matrix
open scoped BigOperators Matrix
open Paper.Library.RatchetFlow.HyperbolicCoupled.CoupledOptimizerSelfAlignment

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Odd-Rank Skew-Commutator Determinant Obstruction -/

/-- The anticommutator `S * K + K * S` of a symmetric matrix `S` and a skew-symmetric matrix `K`
is skew-symmetric. -/
lemma symm_skew_anticommutator_skew {r : ℕ}
    (S K : Matrix (Fin r) (Fin r) ℝ) (hS : Sᵀ = S) (hK : Kᵀ = -K) :
    (S * K + K * S)ᵀ = -(S * K + K * S) := by
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hS, hK]
  simp [add_comm]

/-- Every skew-symmetric `r × r` real matrix of odd rank `r` has determinant `0`. -/
lemma odd_rank_skew_det_zero {r : ℕ} (hr : Odd r)
    (A : Matrix (Fin r) (Fin r) ℝ) (hA : Aᵀ = -A) : A.det = 0 := by
  have hdet : A.det = (-1 : ℝ) ^ r * A.det := by
    calc A.det = Aᵀ.det := (Matrix.det_transpose A).symm
      _ = (-A).det := by rw [hA]
      _ = (-1 : ℝ) ^ r * A.det := by rw [Matrix.det_neg, Fintype.card_fin]
  rw [hr.neg_one_pow] at hdet
  linarith

/-- **Odd-Rank Skew-Commutator Obstruction (`det(SK + KS) = 0`)**:
For every odd rank `r`, symmetric `S`, and skew-symmetric `K`, the single-pair
anticommutator `S * K + K * S` has determinant `0` identically. -/
theorem odd_rank_skew_commutator_det_zero {r : ℕ} (hr : Odd r)
    (S K : Matrix (Fin r) (Fin r) ℝ) (hS : Sᵀ = S) (hK : Kᵀ = -K) :
    (S * K + K * S).det = 0 :=
  odd_rank_skew_det_zero hr (S * K + K * S) (symm_skew_anticommutator_skew S K hS hK)

/-- **Rank-1 Skew Triviality**: at `r = 1`, no nonzero skew-symmetric perturbation exists. -/
theorem rank_one_skew_eq_zero (K : Matrix (Fin 1) (Fin 1) ℝ) (hK : Kᵀ = -K) : K = 0 := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi; subst hj
  have h00 : K 0 0 = -K 0 0 := by simpa using congrFun (congrFun hK 0) 0
  simp only [Matrix.zero_apply]; linarith

/-- **Odd-Rank Single-Pair Bonding-Gram Singularity**:
At every odd rank `r`, a single 2-batch skew pair `(S + K, S - K)` from a dead saddle
always produces a singular bonding Gram (`det = 0`, `¬ PosDef`). -/
theorem odd_rank_single_pair_bonding_gram_singular {m r : ℕ} (hr : Odd r) (η : ℝ)
    (S K : Matrix (Fin r) (Fin r) ℝ) (hS : Sᵀ = S) (hK : Kᵀ = -K)
    (C₀ V₀ : Matrix (Fin m) (Fin r) ℝ) (hdead : bonding (C₀, V₀) = 0) :
    let CV_12 := coupledStep η (S - K) (coupledStep η (S + K) (C₀, V₀))
    (gram (bonding CV_12)).det = 0 ∧ ¬ (gram (bonding CV_12)).PosDef := by
  intro CV_12
  let A : Matrix (Fin r) (Fin r) ℝ := S * K + K * S
  have hkick : bonding CV_12 = (2 * η ^ 2) • (C₀ * A) :=
    (two_batch_discrete_holonomy_bonding_kick η S K hS hK C₀ V₀ hdead).1
  have hgram : gram (bonding CV_12) = (2 * η ^ 2) ^ 2 • (Aᵀ * gram C₀ * A) := by
    rw [hkick, gram_smul]
    simp [gram, Matrix.transpose_mul, Matrix.mul_assoc]
  have hdetA : A.det = 0 := odd_rank_skew_commutator_det_zero hr S K hS hK
  have hdetG : (gram (bonding CV_12)).det = 0 := by
    rw [hgram, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetA]
    ring
  exact ⟨hdetG, fun hpos =>
    (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hpos).ne' hdetG⟩

/-! ## Section 2 — Rational Schur Floor & Multi-Batch (`r ≥ 2`) Discrete Holonomy Saddle Escape -/

private lemma mulVec_eq_zero_of_quadForm_gram_eq_zero {m r : ℕ}
    (X : Matrix (Fin m) (Fin r) ℝ) {v : Fin r → ℝ} (h0 : quadForm (gram X) v = 0) :
    X *ᵥ v = 0 := by
  rw [quadForm_gram_eq_sum_sq] at h0
  have hsq : ∀ i : Fin m, (X *ᵥ v) i ^ 2 = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((X *ᵥ v) j))).mp h0 i (Finset.mem_univ i)
  ext i
  exact sq_eq_zero_iff.mp (hsq i)

/-- **Joint-Kernel Characterization of `PosDef` Gram Sum**:
If `ker(A₁) ∩ ker(A₂) = {0}`, then `gram A₁ + gram A₂` is strictly positive definite. -/
lemma gram_sum_posDef_of_trivial_joint_ker {r : ℕ}
    (A₁ A₂ : Matrix (Fin r) (Fin r) ℝ)
    (hker : ∀ v : Fin r → ℝ, A₁ *ᵥ v = 0 → A₂ *ᵥ v = 0 → v = 0) :
    (gram A₁ + gram A₂).PosDef := by
  have hherm : (gram A₁ + gram A₂).IsHermitian :=
    (gram_isHermitian A₁).add (gram_isHermitian A₂)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv => ?_
  have hq : star v ⬝ᵥ ((gram A₁ + gram A₂) *ᵥ v) = quadForm (gram A₁) v + quadForm (gram A₂) v := by
    simp [quadForm, Matrix.add_mulVec, dotProduct_add]
  rw [hq]
  have h1 := quadForm_gram_nonneg A₁ v
  have h2 := quadForm_gram_nonneg A₂ v
  by_contra hle
  push Not at hle
  have hA₁ : A₁ *ᵥ v = 0 := mulVec_eq_zero_of_quadForm_gram_eq_zero A₁ (by linarith)
  have hA₂ : A₂ *ᵥ v = 0 := mulVec_eq_zero_of_quadForm_gram_eq_zero A₂ (by linarith)
  exact hv (hker v hA₁ hA₂)

/-- **Exact Two-Step Pairwise Discrete Holonomy Commutator Kick**:
For any symmetric `S` and any two skew-symmetric batch perturbations `K_a, K_b`,
the ordering commutator starting from a dead saddle `(C₀, V₀)` is exact at `O(η²)`
with zero higher-order remainder. -/
theorem two_step_holonomy_commutator_kick {m r : ℕ} (η : ℝ)
    (S K_a K_b : Matrix (Fin r) (Fin r) ℝ)
    (hS : Sᵀ = S) (hKa : K_aᵀ = -K_a) (hKb : K_bᵀ = -K_b)
    (C₀ V₀ : Matrix (Fin m) (Fin r) ℝ) (hdead : bonding (C₀, V₀) = 0) :
    let CV_ab := coupledStep η (S + K_b) (coupledStep η (S + K_a) (C₀, V₀))
    let CV_ba := coupledStep η (S + K_a) (coupledStep η (S + K_b) (C₀, V₀))
    bonding CV_ab - bonding CV_ba =
      (2 * η ^ 2) • (C₀ * ((S * K_a + K_a * S) - (S * K_b + K_b * S))) := by
  have hV₀ : V₀ = -C₀ := eq_neg_of_add_eq_zero_right hdead
  have hTa : (S + K_a)ᵀ = S - K_a := by rw [Matrix.transpose_add, hS, hKa, sub_eq_add_neg]
  have hTb : (S + K_b)ᵀ = S - K_b := by rw [Matrix.transpose_add, hS, hKb, sub_eq_add_neg]
  intro CV_ab CV_ba
  simp only [CV_ab, CV_ba, bonding, coupledStep, hV₀, hTa, hTb, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_sub, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc,
    smul_add, smul_sub, smul_neg, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma quadForm_gram_scaled_mul {m r : ℕ} (c : ℝ)
    (C₀ : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin r) (Fin r) ℝ) (v : Fin r → ℝ) :
    quadForm (gram (c • (C₀ * A))) v = c ^ 2 * quadForm (gram C₀) (A *ᵥ v) := by
  rw [gram_smul, ← quadForm_congruence A (gram C₀) v]
  simp [quadForm, gram, Matrix.transpose_mul, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Matrix.mul_assoc]

/-- **All-Rank (`r ≥ 2`, Even & Odd) Two-Skew / Three-Batch Discrete Holonomy Saddle Escape**:
Given any rank `r ≥ 2`, symmetric `S`, two skew-symmetric batch perturbations `K₁, K₂` whose
anticommutators `A₁ = S K₁ + K₁ S` and `A₂ = S K₂ + K₂ S` have trivial joint kernel
`ker(A₁) ∩ ker(A₂) = {0}`, and a dead saddle `(C₀, V₀)` with `(gram C₀).PosDef`:
1. The unbiased 3-batch cycle `B₁ = S + K₁`, `B₂ = S + K₂`, `B₃ = S - K₁ - K₂` averages to `S`;
2. `gram A₁ + gram A₂` is strictly `PosDef`;
3. Both the sum of two-pair bonding Grams `G_pairs = gram(bonding CV₁) + gram(bonding CV₂)`
   and the cumulative 3-batch pairwise holonomy commutator Gram
   `G_cycle = gram H₁₂ + gram H₂₃ + gram H₃₁` are strictly `PosDef`;
4. Explicit positive rational Schur floors `μ_A, μ_C > 0` yield global quadratic and determinant lower
   bounds `(4 η⁴ μ_C μ_A) (v ⬝ᵥ v) ≤ quadForm G_pairs v` and
   `(12 η⁴ μ_C μ_A) (v ⬝ᵥ v) ≤ quadForm G_cycle v`. -/
theorem three_batch_two_skew_holonomy_saddle_escape {m r : ℕ} (hr : 2 ≤ r) {η : ℝ} (hη : 0 < η)
    {S K₁ K₂ : Matrix (Fin r) (Fin r) ℝ} (hS : Sᵀ = S) (hK₁ : K₁ᵀ = -K₁) (hK₂ : K₂ᵀ = -K₂)
    (hker : ∀ v : Fin r → ℝ, (S * K₁ + K₁ * S) *ᵥ v = 0 → (S * K₂ + K₂ * S) *ᵥ v = 0 → v = 0)
    (C₀ V₀ : Matrix (Fin m) (Fin r) ℝ) (hdead : bonding (C₀, V₀) = 0) (hC₀ : (gram C₀).PosDef) :
    let A₁ := S * K₁ + K₁ * S
    let A₂ := S * K₂ + K₂ * S
    let CV₁ := coupledStep η (S - K₁) (coupledStep η (S + K₁) (C₀, V₀))
    let CV₂ := coupledStep η (S - K₂) (coupledStep η (S + K₂) (C₀, V₀))
    let G_pairs := gram (bonding CV₁) + gram (bonding CV₂)
    let B₁ := S + K₁
    let B₂ := S + K₂
    let B₃ := S - K₁ - K₂
    let H₁₂ := bonding (coupledStep η B₂ (coupledStep η B₁ (C₀, V₀))) -
      bonding (coupledStep η B₁ (coupledStep η B₂ (C₀, V₀)))
    let H₂₃ := bonding (coupledStep η B₃ (coupledStep η B₂ (C₀, V₀))) -
      bonding (coupledStep η B₂ (coupledStep η B₃ (C₀, V₀)))
    let H₃₁ := bonding (coupledStep η B₁ (coupledStep η B₃ (C₀, V₀))) -
      bonding (coupledStep η B₃ (coupledStep η B₁ (C₀, V₀)))
    let G_cycle := gram H₁₂ + gram H₂₃ + gram H₃₁
    B₁ + B₂ + B₃ = (3 : ℝ) • S ∧
      (gram A₁ + gram A₂).PosDef ∧
      G_pairs.PosDef ∧ G_cycle.PosDef ∧
      ∃ μ_A > 0, ∃ μ_C > 0,
        (∀ v : Fin r → ℝ, μ_A * (v ⬝ᵥ v) ≤ quadForm (gram A₁ + gram A₂) v) ∧
        (∀ v : Fin r → ℝ, μ_C * (v ⬝ᵥ v) ≤ quadForm (gram C₀) v) ∧
        (∀ v : Fin r → ℝ, (4 * η ^ 4 * μ_C * μ_A) * (v ⬝ᵥ v) ≤ quadForm G_pairs v) ∧
        (∀ v : Fin r → ℝ, (12 * η ^ 4 * μ_C * μ_A) * (v ⬝ᵥ v) ≤ quadForm G_cycle v) ∧
        (4 * η ^ 4 * μ_C * μ_A) ^ r ≤ G_pairs.det ∧
        (12 * η ^ 4 * μ_C * μ_A) ^ r ≤ G_cycle.det := by
  intro A₁ A₂ CV₁ CV₂ G_pairs B₁ B₂ B₃ H₁₂ H₂₃ H₃₁ G_cycle
  have hr_pos : 0 < r := by omega
  have havg : B₁ + B₂ + B₃ = (3 : ℝ) • S := by
    ext i j; simp [B₁, B₂, B₃]; ring
  have hA_pos : (gram A₁ + gram A₂).PosDef := gram_sum_posDef_of_trivial_joint_ker A₁ A₂ hker
  let μ_A : ℝ := (gram A₁ + gram A₂).det / (gram A₁ + gram A₂).trace ^ (r - 1)
  have hμA_spec : 0 < μ_A ∧
      ∀ v : Fin r → ℝ, μ_A * (v ⬝ᵥ v) ≤ quadForm (gram A₁ + gram A₂) v :=
    Paper.Library.Common.SchurRationalMatrixLemmas.posDef_rational_floor hr_pos hA_pos
  obtain ⟨hμA_pos, hμA_lb⟩ := hμA_spec
  let μ_C : ℝ := (gram C₀).det / (gram C₀).trace ^ (r - 1)
  have hμC_spec : 0 < μ_C ∧ ∀ v : Fin r → ℝ, μ_C * (v ⬝ᵥ v) ≤ quadForm (gram C₀) v :=
    Paper.Library.Common.SchurRationalMatrixLemmas.posDef_rational_floor hr_pos hC₀
  obtain ⟨hμC_pos, hμC_lb⟩ := hμC_spec
  have hkick₁ : bonding CV₁ = (2 * η ^ 2) • (C₀ * A₁) :=
    (two_batch_discrete_holonomy_bonding_kick η S K₁ hS hK₁ C₀ V₀ hdead).1
  have hkick₂ : bonding CV₂ = (2 * η ^ 2) • (C₀ * A₂) :=
    (two_batch_discrete_holonomy_bonding_kick η S K₂ hS hK₂ C₀ V₀ hdead).1
  have hK₃ : (-K₁ - K₂)ᵀ = -(-K₁ - K₂) := by
    rw [Matrix.transpose_sub, Matrix.transpose_neg, hK₁, hK₂]; abel
  have hB₃_eq : B₃ = S + (-K₁ - K₂) := by
    ext i j; simp [B₃]; ring
  have hH₁₂ : H₁₂ = (2 * η ^ 2) • (C₀ * (A₁ - A₂)) :=
    two_step_holonomy_commutator_kick η S K₁ K₂ hS hK₁ hK₂ C₀ V₀ hdead
  have hH₂₃ : H₂₃ = (2 * η ^ 2) • (C₀ * (A₁ + (2 : ℝ) • A₂)) := by
    have h := two_step_holonomy_commutator_kick η S K₂ (-K₁ - K₂) hS hK₂ hK₃ C₀ V₀ hdead
    have hmat : (S * K₂ + K₂ * S) - (S * (-K₁ - K₂) + (-K₁ - K₂) * S) = A₁ + (2 : ℝ) • A₂ := by
      simp only [A₁, A₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul]
      ext i j; simp; ring
    simpa [H₂₃, B₂, hB₃_eq, hmat] using h
  have hH₃₁ : H₃₁ = (2 * η ^ 2) • (C₀ * -((2 : ℝ) • A₁ + A₂)) := by
    have h := two_step_holonomy_commutator_kick η S (-K₁ - K₂) K₁ hS hK₃ hK₁ C₀ V₀ hdead
    have hmat : (S * (-K₁ - K₂) + (-K₁ - K₂) * S) - (S * K₁ + K₁ * S) = -((2 : ℝ) • A₁ + A₂) := by
      simp only [A₁, A₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul]
      ext i j; simp; ring
    simpa [H₃₁, B₁, hB₃_eq, hmat] using h
  have hpairs_lb : ∀ v : Fin r → ℝ, (4 * η ^ 4 * μ_C * μ_A) * (v ⬝ᵥ v) ≤ quadForm G_pairs v := by
    intro v
    have hq_pairs : quadForm G_pairs v =
        (4 * η ^ 4) * (quadForm (gram C₀) (A₁ *ᵥ v) + quadForm (gram C₀) (A₂ *ᵥ v)) := by
      have hsplit : quadForm G_pairs v =
          quadForm (gram (bonding CV₁)) v + quadForm (gram (bonding CV₂)) v := by
        simp [G_pairs, quadForm, Matrix.add_mulVec, dotProduct_add]
      rw [hsplit, hkick₁, hkick₂, quadForm_gram_scaled_mul, quadForm_gram_scaled_mul]
      ring
    have h1 := hμC_lb (A₁ *ᵥ v)
    have h2 := hμC_lb (A₂ *ᵥ v)
    have hdot₁ : (A₁ *ᵥ v) ⬝ᵥ (A₁ *ᵥ v) = quadForm (gram A₁) v := by
      simp [quadForm_gram_eq_sum_sq, dotProduct, sq]
    have hdot₂ : (A₂ *ᵥ v) ⬝ᵥ (A₂ *ᵥ v) = quadForm (gram A₂) v := by
      simp [quadForm_gram_eq_sum_sq, dotProduct, sq]
    have hsumA : quadForm (gram A₁) v + quadForm (gram A₂) v = quadForm (gram A₁ + gram A₂) v := by
      simp [quadForm, Matrix.add_mulVec, dotProduct_add]
    have hμA := hμA_lb v
    rw [hdot₁] at h1; rw [hdot₂] at h2
    have hstep1 : μ_C * quadForm (gram A₁ + gram A₂) v ≤
        quadForm (gram C₀) (A₁ *ᵥ v) + quadForm (gram C₀) (A₂ *ᵥ v) := by
      rw [← hsumA]; linarith
    have hstep2 : μ_C * (μ_A * (v ⬝ᵥ v)) ≤ μ_C * quadForm (gram A₁ + gram A₂) v :=
      mul_le_mul_of_nonneg_left hμA hμC_pos.le
    rw [hq_pairs]
    nlinarith [pow_pos hη 4]
  have hcycle_ge_3pairs : ∀ v : Fin r → ℝ, 3 * quadForm G_pairs v ≤ quadForm G_cycle v := by
    intro v
    let a : Fin m → ℝ := (C₀ * A₁) *ᵥ v
    let b : Fin m → ℝ := (C₀ * A₂) *ᵥ v
    have hGp : quadForm G_pairs v = (4 * η ^ 4) * ∑ i : Fin m, (a i ^ 2 + b i ^ 2) := by
      simp only [G_pairs, quadForm, Matrix.add_mulVec, dotProduct_add]
      change quadForm (gram (bonding CV₁)) v + quadForm (gram (bonding CV₂)) v = _
      rw [hkick₁, hkick₂, gram_smul, gram_smul]
      simp only [quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      change (2 * η ^ 2) ^ 2 * quadForm (gram (C₀ * A₁)) v +
          (2 * η ^ 2) ^ 2 * quadForm (gram (C₀ * A₂)) v = _
      rw [quadForm_gram_eq_sum_sq, quadForm_gram_eq_sum_sq, Finset.sum_add_distrib]
      dsimp only [a, b]; ring
    have hGc : quadForm G_cycle v =
        (4 * η ^ 4) * ∑ i : Fin m, ((a i - b i) ^ 2 + (a i + 2 * b i) ^ 2 + (-(2 * a i + b i)) ^ 2) := by
      have hsplit : quadForm G_cycle v =
          quadForm (gram H₁₂) v + quadForm (gram H₂₃) v + quadForm (gram H₃₁) v := by
        simp [G_cycle, quadForm, Matrix.add_mulVec, dotProduct_add]
      rw [hsplit, hH₁₂, hH₂₃, hH₃₁, gram_smul, gram_smul, gram_smul]
      have hscale : ∀ M : Matrix (Fin m) (Fin r) ℝ,
          quadForm ((2 * η ^ 2) ^ 2 • gram M) v = (4 * η ^ 4) * ∑ i : Fin m, (M *ᵥ v) i ^ 2 := fun M => by
        simp only [quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        change (2 * η ^ 2) ^ 2 * quadForm (gram M) v = _
        rw [quadForm_gram_eq_sum_sq]; ring
      rw [hscale, hscale, hscale]
      have h12 : ∀ i : Fin m, ((C₀ * (A₁ - A₂)) *ᵥ v) i = a i - b i := fun i => by
        simp [a, b, Matrix.mul_sub, Matrix.sub_mulVec]
      have h23 : ∀ i : Fin m, ((C₀ * (A₁ + (2 : ℝ) • A₂)) *ᵥ v) i = a i + 2 * b i := fun i => by
        simp [a, b, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mulVec, Matrix.smul_mulVec]
      have h31 : ∀ i : Fin m, ((C₀ * -((2 : ℝ) • A₁ + A₂)) *ᵥ v) i = -(2 * a i + b i) := fun i => by
        simp [a, b, Matrix.mul_neg, Matrix.mul_add, Matrix.mul_smul, Matrix.neg_mulVec,
          Matrix.add_mulVec, Matrix.smul_mulVec]
      simp_rw [h12, h23, h31, ← mul_add, ← Finset.sum_add_distrib]
    rw [hGp, hGc]
    have hsum_le : 3 * ∑ i : Fin m, (a i ^ 2 + b i ^ 2) ≤
        ∑ i : Fin m, ((a i - b i) ^ 2 + (a i + 2 * b i) ^ 2 + (-(2 * a i + b i)) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (a i + b i)]
    nlinarith [pow_pos hη 4]
  have hcycle_lb : ∀ v : Fin r → ℝ, (12 * η ^ 4 * μ_C * μ_A) * (v ⬝ᵥ v) ≤ quadForm G_cycle v :=
    fun v => by linarith [hpairs_lb v, hcycle_ge_3pairs v]
  have hGp_herm : G_pairs.IsHermitian :=
    (gram_isHermitian (bonding CV₁)).add (gram_isHermitian (bonding CV₂))
  have hGc_herm : G_cycle.IsHermitian :=
    ((gram_isHermitian H₁₂).add (gram_isHermitian H₂₃)).add (gram_isHermitian H₃₁)
  have hrel_pairs : RelLower (1 : Matrix (Fin r) (Fin r) ℝ) G_pairs (4 * η ^ 4 * μ_C * μ_A) :=
    fun v => by simpa [quadForm] using hpairs_lb v
  have hrel_cycle : RelLower (1 : Matrix (Fin r) (Fin r) ℝ) G_cycle (12 * η ^ 4 * μ_C * μ_A) :=
    fun v => by simpa [quadForm] using hcycle_lb v
  have hc_pairs_pos : 0 < 4 * η ^ 4 * μ_C * μ_A := by positivity
  have hc_cycle_pos : 0 < 12 * η ^ 4 * μ_C * μ_A := by positivity
  have hGp_pos : G_pairs.PosDef := relLower_posDef posDef_one hGp_herm hc_pairs_pos hrel_pairs
  have hGc_pos : G_cycle.PosDef := relLower_posDef posDef_one hGc_herm hc_cycle_pos hrel_cycle
  have hGp_det : (4 * η ^ 4 * μ_C * μ_A) ^ r ≤ G_pairs.det := by
    simpa using relLower_det_transfer posDef_one hGp_herm hc_pairs_pos.le hrel_pairs
  have hGc_det : (12 * η ^ 4 * μ_C * μ_A) ^ r ≤ G_cycle.det := by
    simpa using relLower_det_transfer posDef_one hGc_herm hc_cycle_pos.le hrel_cycle
  exact ⟨havg, hA_pos, hGp_pos, hGc_pos, μ_A, hμA_pos, μ_C, hμC_pos,
    hμA_lb, hμC_lb, hpairs_lb, hcycle_lb, hGp_det, hGc_det⟩

/-! ## Section 3 — Concrete Odd-Rank `r = 3` Holonomy Escape Witness -/

/-- Concrete skew generator `E_{01} - E_{10}` on `Fin 3`. -/
def witnessK₁ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]

/-- Concrete skew generator `E_{12} - E_{21}` on `Fin 3`. -/
def witnessK₂ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]]

/-- **Concrete Odd-Rank `r = 3` Discrete Holonomy Witness**:
With `S = 1`, `K₁ = E_{01} - E_{10}`, `K₂ = E_{12} - E_{21}` on `Fin 3`:
- Neither single pair escapes: `(S * K₁ + K₁ * S).det = 0` and `(S * K₂ + K₂ * S).det = 0`;
- Joint kernel is trivial: `ker(A₁) ∩ ker(A₂) = {0}`;
- `gram A₁ + gram A₂ = diagonal ![4, 8, 4]` is strictly `PosDef` with quadratic floor `4`
  and determinant `128`. -/
theorem odd_rank_three_concrete_holonomy_witness :
    let S : Matrix (Fin 3) (Fin 3) ℝ := 1
    let K₁ : Matrix (Fin 3) (Fin 3) ℝ := witnessK₁
    let K₂ : Matrix (Fin 3) (Fin 3) ℝ := witnessK₂
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := S * K₁ + K₁ * S
    let A₂ : Matrix (Fin 3) (Fin 3) ℝ := S * K₂ + K₂ * S
    Sᵀ = S ∧ K₁ᵀ = -K₁ ∧ K₂ᵀ = -K₂ ∧
      A₁.det = 0 ∧ A₂.det = 0 ∧
      (∀ v : Fin 3 → ℝ, A₁ *ᵥ v = 0 → A₂ *ᵥ v = 0 → v = 0) ∧
      gram A₁ + gram A₂ = Matrix.diagonal ![4, 8, 4] ∧
      (gram A₁ + gram A₂).PosDef ∧
      (∀ v : Fin 3 → ℝ, 4 * (v ⬝ᵥ v) ≤ quadForm (gram A₁ + gram A₂) v) ∧
      (gram A₁ + gram A₂).det = 128 := by
  intro S K₁ K₂ A₁ A₂
  have hS : Sᵀ = S := Matrix.transpose_one
  have hK₁ : K₁ᵀ = -K₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K₁, witnessK₁]
  have hK₂ : K₂ᵀ = -K₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K₂, witnessK₂]
  have hodd3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hdet₁ : A₁.det = 0 := odd_rank_skew_commutator_det_zero hodd3 S K₁ hS hK₁
  have hdet₂ : A₂.det = 0 := odd_rank_skew_commutator_det_zero hodd3 S K₂ hS hK₂
  have hA₁_eq : A₁ = (2 : ℝ) • witnessK₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, S, K₁, witnessK₁] <;> ring
  have hA₂_eq : A₂ = (2 : ℝ) • witnessK₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, S, K₂, witnessK₂] <;> ring
  have hker : ∀ v : Fin 3 → ℝ, A₁ *ᵥ v = 0 → A₂ *ᵥ v = 0 → v = 0 := by
    intro v h1 h2
    have hv0 : v 0 = 0 := by
      have := congrFun h1 1
      simp [hA₁_eq, witnessK₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
      linarith
    have hv1 : v 1 = 0 := by
      have := congrFun h1 0
      simp [hA₁_eq, witnessK₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
      linarith
    have hv2 : v 2 = 0 := by
      have := congrFun h2 1
      simp [hA₂_eq, witnessK₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
      linarith
    ext i; fin_cases i <;> simp [hv0, hv1, hv2]
  have hdiag : gram A₁ + gram A₂ = Matrix.diagonal ![4, 8, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gram, hA₁_eq, hA₂_eq, witnessK₁, witnessK₂, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  have hpos : (gram A₁ + gram A₂).PosDef := gram_sum_posDef_of_trivial_joint_ker A₁ A₂ hker
  have hfloor : ∀ v : Fin 3 → ℝ, 4 * (v ⬝ᵥ v) ≤ quadForm (gram A₁ + gram A₂) v := fun v => by
    rw [hdiag]
    simp only [quadForm, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
    dsimp
    nlinarith [sq_nonneg (v 1)]
  have hdet_sum : (gram A₁ + gram A₂).det = 128 := by
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  exact ⟨hS, hK₁, hK₂, hdet₁, hdet₂, hker, hdiag, hpos, hfloor, hdet_sum⟩

/-- **Odd-Rank `r = 3` Full-Rank Saddle Escape Corollary**:
Instantiates `odd_rank_three_concrete_holonomy_witness` on any full-rank dead saddle
`(C₀, V₀)` in `ℝ^{m × 3}`, contrasting single-pair singularity against full-rank
3-batch holonomy `PosDef` escape. -/
theorem odd_rank_three_concrete_saddle_escape {m : ℕ} {η : ℝ} (hη : 0 < η)
    (C₀ V₀ : Matrix (Fin m) (Fin 3) ℝ) (hdead : bonding (C₀, V₀) = 0) (hC₀ : (gram C₀).PosDef) :
    let S : Matrix (Fin 3) (Fin 3) ℝ := 1
    let CV₁ := coupledStep η (S - witnessK₁) (coupledStep η (S + witnessK₁) (C₀, V₀))
    let CV₂ := coupledStep η (S - witnessK₂) (coupledStep η (S + witnessK₂) (C₀, V₀))
    let B₁ := S + witnessK₁
    let B₂ := S + witnessK₂
    let B₃ := S - witnessK₁ - witnessK₂
    let H₁₂ := bonding (coupledStep η B₂ (coupledStep η B₁ (C₀, V₀))) -
      bonding (coupledStep η B₁ (coupledStep η B₂ (C₀, V₀)))
    let H₂₃ := bonding (coupledStep η B₃ (coupledStep η B₂ (C₀, V₀))) -
      bonding (coupledStep η B₂ (coupledStep η B₃ (C₀, V₀)))
    let H₃₁ := bonding (coupledStep η B₁ (coupledStep η B₃ (C₀, V₀))) -
      bonding (coupledStep η B₃ (coupledStep η B₁ (C₀, V₀)))
    (gram (bonding CV₁)).det = 0 ∧ ¬ (gram (bonding CV₁)).PosDef ∧
      (gram (bonding CV₂)).det = 0 ∧ ¬ (gram (bonding CV₂)).PosDef ∧
      (gram (bonding CV₁) + gram (bonding CV₂)).PosDef ∧
      (gram H₁₂ + gram H₂₃ + gram H₃₁).PosDef := by
  intro S CV₁ CV₂ B₁ B₂ B₃ H₁₂ H₂₃ H₃₁
  obtain ⟨hS, hK₁, hK₂, _, _, hker, _, _, _, _⟩ := odd_rank_three_concrete_holonomy_witness
  have hodd3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hs1 := odd_rank_single_pair_bonding_gram_singular hodd3 η S witnessK₁ hS hK₁ C₀ V₀ hdead
  have hs2 := odd_rank_single_pair_bonding_gram_singular hodd3 η S witnessK₂ hS hK₂ C₀ V₀ hdead
  obtain ⟨_, _, hGp_pos, hGc_pos, _⟩ :=
    three_batch_two_skew_holonomy_saddle_escape (by norm_num : 2 ≤ 3) hη hS hK₁ hK₂ hker C₀ V₀ hdead hC₀
  exact ⟨hs1.1, hs1.2, hs2.1, hs2.2, hGp_pos, hGc_pos⟩

end
end
end Paper.Chapters.Ch12_HyperbolicCoupledAlignment.OddRankHolonomyEscape
