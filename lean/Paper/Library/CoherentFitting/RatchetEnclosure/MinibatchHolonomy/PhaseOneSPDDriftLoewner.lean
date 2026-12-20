module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.GramLoewner
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.GaussNewtonHarmonicDecay
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.LargeStepCatapult
public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanDischarge.ActiveShellStability

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.PhaseOneSPDDriftLoewner`

Part (c) of the end-to-end pure without-replacement mini-batch Phase-I arrival (`t = 0 → T_1`):
symmetric-part SPD singular-value floor, Weyl matrix perturbation under orthonormal projections,
stage-by-stage cumulative SPD coherent drift (`T_1 = L * ⌈3 C_ig / (2 η_0 δ_bar_ig)⌉`), and
simultaneous full-rank bilateral cone entry across all `L` layers without ball exit.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner
  (gram quadForm RelLower gram_isHermitian quadForm_eq_sum quadForm_gram_eq_sum_sq
   isHermitian_of_transpose_eq posDef_of_quad_pos relLower_posDef relLower_det_transfer)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_add_le vecNorm_sub_le
   dotProduct_le_vecNorm_mul)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear
  (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge (frob_sub_le)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Symmetric-Part SPD Floor, Gram Spectral Transfer & Weyl Perturbation -/

/-- Symmetric part `(1 / 2) • (A + Aᵀ)` of a square real matrix. -/
def symPart {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

private lemma dotProduct_self_eq_vecNormSq {p : ℕ} (u : Fin p → ℝ) : u ⬝ᵥ u = vecNormSq u := by
  simp only [dotProduct, vecNormSq, sq]

private lemma quadForm_transpose {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) :
    quadForm Aᵀ u = quadForm A u := by
  rw [quadForm_eq_sum, quadForm_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [Matrix.transpose_apply]; ring

/-- Quadratic form of the symmetric part equals the bilinear pairing `u ⬝ᵥ (A *ᵥ u)`. -/
lemma quadForm_symPart_eq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) :
    quadForm (symPart A) u = u ⬝ᵥ (A *ᵥ u) := by
  have hT := quadForm_transpose A u; unfold symPart quadForm at hT ⊢
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul, hT]; ring

/-- **Symmetric-Part SPD Floor → Exact Singular-Value & Gram Coercivity Floor**:
If `∀ u, μ (u ⬝ᵥ u) ≤ uᵀ symPart(A) u` (`0 ≤ μ`), then Cauchy–Schwarz yields
`μ ‖u‖ ≤ ‖A u‖` and `μ² (u ⬝ᵥ u) ≤ uᵀ (Aᵀ A) u`. -/
theorem sym_part_lower_implies_sigma_min {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) {μ : ℝ}
    (hμ : 0 ≤ μ) (hSym : ∀ u : Fin r → ℝ, μ * (u ⬝ᵥ u) ≤ quadForm (symPart A) u) :
    (∀ u : Fin r → ℝ, μ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A *ᵥ u)) ∧
    (∀ u : Fin r → ℝ, μ * vecNorm u ≤ vecNorm (A *ᵥ u)) ∧
    (∀ u : Fin r → ℝ, μ ^ 2 * (u ⬝ᵥ u) ≤ quadForm (gram A) u) := by
  have hpair : ∀ u : Fin r → ℝ, μ * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A *ᵥ u) := fun u => by
    simpa only [quadForm_symPart_eq] using hSym u
  have hsig : ∀ u : Fin r → ℝ, μ * vecNorm u ≤ vecNorm (A *ᵥ u) := fun u => by
    by_cases hu0 : vecNorm u = 0
    · rw [hu0, mul_zero]; exact vecNorm_nonneg _
    · have hu_pos : 0 < vecNorm u := lt_of_le_of_ne (vecNorm_nonneg u) (Ne.symm hu0)
      have h1 : μ * vecNorm u ^ 2 ≤ vecNorm u * vecNorm (A *ᵥ u) := by
        have hdot : u ⬝ᵥ u = vecNorm u ^ 2 := by rw [dotProduct_self_eq_vecNormSq, sq_vecNorm]
        exact (hdot ▸ hpair u).trans (dotProduct_le_vecNorm_mul u (A *ᵥ u))
      exact le_of_mul_le_mul_left (by linarith [sq (vecNorm u)] :
        vecNorm u * (μ * vecNorm u) ≤ vecNorm u * vecNorm (A *ᵥ u)) hu_pos
  refine ⟨hpair, hsig, fun u => ?_⟩
  have hsq := pow_le_pow_left₀ (mul_nonneg hμ (vecNorm_nonneg u)) (hsig u) 2
  rw [mul_pow, sq_vecNorm, sq_vecNorm, ← dotProduct_self_eq_vecNormSq] at hsq
  simpa only [quadForm_gram_eq_sum_sq, vecNormSq] using hsq

private lemma identity_posDef (r : ℕ) : (1 : Matrix (Fin r) (Fin r) ℝ).PosDef :=
  posDef_of_quad_pos (isHermitian_of_transpose_eq Matrix.transpose_one) fun u hu => by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    rw [Matrix.one_mulVec, dotProduct_self_eq_vecNormSq]
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (f := fun j : Fin r => (u j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- **Singular-Value Floor → Gram PosDef, Loewner Dominance & Determinant Floor**:
Any `m × r` matrix `A` with `∀ u, σ ‖u‖ ≤ ‖A u‖` (`0 < σ`) satisfies `gram A ⪰ σ² I`,
`(gram A).PosDef`, and `σ^{2 r} ≤ det(gram A)`. -/
theorem gram_posDef_and_det_of_sigma_min {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) {σ : ℝ}
    (hσ : 0 < σ) (hlo : ∀ u : Fin r → ℝ, σ * vecNorm u ≤ vecNorm (A *ᵥ u)) :
    (∀ u : Fin r → ℝ, σ ^ 2 * (u ⬝ᵥ u) ≤ quadForm (gram A) u) ∧
    RelLower (1 : Matrix (Fin r) (Fin r) ℝ) (gram A) (σ ^ 2) ∧
    (gram A).PosDef ∧
    σ ^ (2 * r) ≤ (gram A).det := by
  have hgram : ∀ u : Fin r → ℝ, σ ^ 2 * (u ⬝ᵥ u) ≤ quadForm (gram A) u := fun u => by
    have hsq := pow_le_pow_left₀ (mul_nonneg hσ.le (vecNorm_nonneg u)) (hlo u) 2
    rw [mul_pow, sq_vecNorm, sq_vecNorm, ← dotProduct_self_eq_vecNormSq] at hsq
    simpa only [quadForm_gram_eq_sum_sq, vecNormSq] using hsq
  have hrel : RelLower (1 : Matrix (Fin r) (Fin r) ℝ) (gram A) (σ ^ 2) := fun u => by
    simpa only [quadForm, Matrix.one_mulVec] using hgram u
  have h1pd := identity_posDef r
  exact ⟨hgram, hrel, relLower_posDef h1pd (gram_isHermitian A) (sq_pos_of_pos hσ) hrel, by
    simpa only [Matrix.det_one, mul_one, ← pow_mul] using
      relLower_det_transfer h1pd (gram_isHermitian A) (sq_nonneg σ) hrel⟩

/-- **Weyl Singular-Value Perturbation**:
If `σ_A ‖u‖ ≤ ‖A u‖` and `‖E u‖ ≤ ε_op ‖u‖`, then `(σ_A - ε_op) ‖u‖ ≤ ‖(A + E) u‖`, and
whenever `ε_op < σ_A`, `gram (A + E)` is positive definite with determinant `≥ (σ_A - ε_op)^{2 r}`. -/
theorem loewner_matrix_perturbation_sigma_min {m r : ℕ} (A E : Matrix (Fin m) (Fin r) ℝ)
    {σ_A ε_op : ℝ}
    (hA : ∀ u : Fin r → ℝ, σ_A * vecNorm u ≤ vecNorm (A *ᵥ u))
    (hE : ∀ u : Fin r → ℝ, vecNorm (E *ᵥ u) ≤ ε_op * vecNorm u) :
    (∀ u : Fin r → ℝ, (σ_A - ε_op) * vecNorm u ≤ vecNorm ((A + E) *ᵥ u)) ∧
    (ε_op < σ_A →
      (gram (A + E)).PosDef ∧
      (∀ u : Fin r → ℝ, (σ_A - ε_op) ^ 2 * (u ⬝ᵥ u) ≤ quadForm (gram (A + E)) u) ∧
      (σ_A - ε_op) ^ (2 * r) ≤ (gram (A + E)).det) := by
  have hlo : ∀ u : Fin r → ℝ, (σ_A - ε_op) * vecNorm u ≤ vecNorm ((A + E) *ᵥ u) := fun u => by
    have htri : vecNorm (A *ᵥ u) ≤ vecNorm ((A + E) *ᵥ u) + vecNorm (E *ᵥ u) := by
      rw [show A *ᵥ u = (A + E) *ᵥ u - E *ᵥ u by rw [Matrix.add_mulVec]; abel]
      exact vecNorm_sub_le _ _
    linarith [hA u, hE u]
  refine ⟨hlo, fun hlt => ?_⟩
  obtain ⟨hgram, _, hpd, hdet⟩ := gram_posDef_and_det_of_sigma_min (A + E) (sub_pos.mpr hlt) hlo
  exact ⟨hpd, hgram, hdet⟩

/-- **Weyl Perturbation from Symmetric-Part SPD Drift & Operator-Norm Error**:
Combines `sym_part_lower_implies_sigma_min` on `D_t` with `loewner_matrix_perturbation_sigma_min`
on `D_t + E_t`. -/
theorem loewner_sigma_min_of_symPart_and_pert {r : ℕ} (D_t E_t : Matrix (Fin r) (Fin r) ℝ)
    {μ_D ε_op : ℝ} (hμ : 0 ≤ μ_D)
    (hD : ∀ u : Fin r → ℝ, μ_D * (u ⬝ᵥ u) ≤ quadForm (symPart D_t) u)
    (hE : ∀ u : Fin r → ℝ, vecNorm (E_t *ᵥ u) ≤ ε_op * vecNorm u) :
    (∀ u : Fin r → ℝ, (μ_D - ε_op) * vecNorm u ≤ vecNorm ((D_t + E_t) *ᵥ u)) ∧
    (ε_op < μ_D →
      (gram (D_t + E_t)).PosDef ∧
      (∀ u : Fin r → ℝ, (μ_D - ε_op) ^ 2 * (u ⬝ᵥ u) ≤ quadForm (gram (D_t + E_t)) u) ∧
      (μ_D - ε_op) ^ (2 * r) ≤ (gram (D_t + E_t)).det) :=
  loewner_matrix_perturbation_sigma_min D_t E_t (sym_part_lower_implies_sigma_min D_t hμ hD).2.1 hE

/-- **Weyl Perturbation from Symmetric-Part SPD Drift & Frobenius Error Bound**:
Automatically transfers `frobSq E_t ≤ ε_op ^ 2` (`0 ≤ ε_op`) to operator norm `≤ ε_op` via
`mat_mulVec_norm_le_frob`. -/
theorem loewner_sigma_min_of_symPart_and_frob {r : ℕ} (D_t E_t : Matrix (Fin r) (Fin r) ℝ)
    {μ_D ε_op : ℝ} (hμ : 0 ≤ μ_D) (hε : 0 ≤ ε_op)
    (hD : ∀ u : Fin r → ℝ, μ_D * (u ⬝ᵥ u) ≤ quadForm (symPart D_t) u)
    (hE_frob : frobSq E_t ≤ ε_op ^ 2) :
    (∀ u : Fin r → ℝ, (μ_D - ε_op) * vecNorm u ≤ vecNorm ((D_t + E_t) *ᵥ u)) ∧
    (ε_op < μ_D →
      (gram (D_t + E_t)).PosDef ∧
      (∀ u : Fin r → ℝ, (μ_D - ε_op) ^ 2 * (u ⬝ᵥ u) ≤ quadForm (gram (D_t + E_t)) u) ∧
      (μ_D - ε_op) ^ (2 * r) ≤ (gram (D_t + E_t)).det) := by
  have hE_op : ∀ u : Fin r → ℝ, vecNorm (E_t *ᵥ u) ≤ ε_op * vecNorm u := fun u => by
    have hsqrt : Real.sqrt (frobSq E_t) ≤ ε_op := by
      simpa only [Real.sqrt_sq hε] using Real.sqrt_le_sqrt hE_frob
    exact (mat_mulVec_norm_le_frob E_t u).trans
      (mul_le_mul_of_nonneg_right hsqrt (vecNorm_nonneg u))
  exact loewner_sigma_min_of_symPart_and_pert D_t E_t hμ hD hE_op

/-! ## Section 2 — Orthonormal Projection Contraction & Lifted Weyl Transfer -/

/-- Orthonormal columns `Qᵀ Q = 1` are exact Euclidean isometries: `‖Q u‖ = ‖u‖`. -/
lemma vecNorm_mulVec_isometry_of_orthonormal {m r : ℕ} (Q : Matrix (Fin m) (Fin r) ℝ)
    (hQ : Qᵀ * Q = 1) (u : Fin r → ℝ) :
    vecNorm (Q *ᵥ u) = vecNorm u := by
  unfold vecNorm; congr 1
  rw [← dotProduct_self_eq_vecNormSq, ← dotProduct_self_eq_vecNormSq]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec]

/-- Transpose of orthonormal columns `Qᵀ Q = 1` is a Euclidean contraction: `‖Qᵀ v‖ ≤ ‖v‖`. -/
lemma vecNorm_transpose_mulVec_le_of_orthonormal {m r : ℕ} (Q : Matrix (Fin m) (Fin r) ℝ)
    (hQ : Qᵀ * Q = 1) (v : Fin m → ℝ) :
    vecNorm (Qᵀ *ᵥ v) ≤ vecNorm v := by
  have hpar : (Q *ᵥ (Qᵀ *ᵥ v)) ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ v)) = (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec]
  have hcross : (v - Q *ᵥ (Qᵀ *ᵥ v)) ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ v)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, sub_self, zero_dotProduct]
  have hpyth : vecNormSq v = vecNormSq (Qᵀ *ᵥ v) + vecNormSq (v - Q *ᵥ (Qᵀ *ᵥ v)) := by
    rw [← dotProduct_self_eq_vecNormSq, ← dotProduct_self_eq_vecNormSq, ← dotProduct_self_eq_vecNormSq]
    conv_lhs => rw [show v = Q *ᵥ (Qᵀ *ᵥ v) + (v - Q *ᵥ (Qᵀ *ᵥ v)) by abel]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hpar, hcross, dotProduct_comm _ (v - _), hcross]; ring
  exact Real.sqrt_le_sqrt (by linarith [vecNormSq_nonneg (v - Q *ᵥ (Qᵀ *ᵥ v))])

/-- **Factor-1 Frobenius-to-Projected-Operator Transfer**:
For orthonormal frames `Q_outᵀ Q_out = 1` and `Q_inᵀ Q_in = 1`,
`‖(Q_outᵀ M Q_in) u‖ ≤ ‖M‖_F ‖u‖`. -/
lemma vecNorm_proj_mulVec_le_frob {m_out m_in r : ℕ}
    (Q_out : Matrix (Fin m_out) (Fin r) ℝ) (Q_in : Matrix (Fin m_in) (Fin r) ℝ)
    (M_mat : Matrix (Fin m_out) (Fin m_in) ℝ)
    (hQ_out : Q_outᵀ * Q_out = 1) (hQ_in : Q_inᵀ * Q_in = 1) (u : Fin r → ℝ) :
    vecNorm ((Q_outᵀ * M_mat * Q_in) *ᵥ u) ≤ Real.sqrt (frobSq M_mat) * vecNorm u := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  calc vecNorm (Q_outᵀ *ᵥ (M_mat *ᵥ (Q_in *ᵥ u)))
      ≤ vecNorm (M_mat *ᵥ (Q_in *ᵥ u)) :=
        vecNorm_transpose_mulVec_le_of_orthonormal Q_out hQ_out _
    _ ≤ Real.sqrt (frobSq M_mat) * vecNorm (Q_in *ᵥ u) :=
        mat_mulVec_norm_le_frob M_mat _
    _ = Real.sqrt (frobSq M_mat) * vecNorm u := by
        rw [vecNorm_mulVec_isometry_of_orthonormal Q_in hQ_in]

/-- **Factor-1 Martingale Difference Operator Bound**:
Uniform Frobenius excursion bounds `‖M_cur‖_F ≤ ε_I` and `‖M_prev‖_F ≤ ε_I` transfer with
factor `1` through orthonormal projections `Q_out, Q_in` to `‖Q_outᵀ (M_cur - M_prev) Q_in u‖ ≤ 2 ε_I ‖u‖`. -/
lemma proj_centered_diff_op_le_two_eps {m_out m_in r : ℕ}
    (Q_out : Matrix (Fin m_out) (Fin r) ℝ) (Q_in : Matrix (Fin m_in) (Fin r) ℝ)
    (M_cur M_prev : Matrix (Fin m_out) (Fin m_in) ℝ) {ε_I : ℝ}
    (hQ_out : Q_outᵀ * Q_out = 1) (hQ_in : Q_inᵀ * Q_in = 1)
    (hcur : Real.sqrt (frobSq M_cur) ≤ ε_I) (hprev : Real.sqrt (frobSq M_prev) ≤ ε_I)
    (u : Fin r → ℝ) :
    vecNorm ((Q_outᵀ * (M_cur - M_prev) * Q_in) *ᵥ u) ≤ (2 * ε_I) * vecNorm u := by
  have hfrob : Real.sqrt (frobSq (M_cur - M_prev)) ≤ 2 * ε_I :=
    (frob_sub_le M_cur M_prev).trans (by linarith)
  exact (vecNorm_proj_mulVec_le_frob Q_out Q_in (M_cur - M_prev) hQ_out hQ_in u).trans
    (mul_le_mul_of_nonneg_right hfrob (vecNorm_nonneg u))

/-- **Lifted Orthonormal-Frame Weyl Perturbation**:
For `Q_outᵀ (D_mat + M_mat) Q_in` with orthonormal `Q_out, Q_in`, symmetric-part SPD floor `μ_D`
on `Q_outᵀ D_mat Q_in`, and Frobenius error `‖M_mat‖_F ≤ ε_op`, yields `(μ_D - ε_op)` singular-value
floor and (when `ε_op < μ_D`) full-rank Gram PosDef & determinant floor `(μ_D - ε_op)^{2 r}`. -/
theorem loewner_sigma_min_of_proj_symPart_and_frob {m_out m_in r : ℕ}
    (Q_out : Matrix (Fin m_out) (Fin r) ℝ) (Q_in : Matrix (Fin m_in) (Fin r) ℝ)
    (D_mat M_mat : Matrix (Fin m_out) (Fin m_in) ℝ) {μ_D ε_op : ℝ}
    (hQ_out : Q_outᵀ * Q_out = 1) (hQ_in : Q_inᵀ * Q_in = 1) (hμ : 0 ≤ μ_D)
    (hD : ∀ u : Fin r → ℝ, μ_D * (u ⬝ᵥ u) ≤ quadForm (symPart (Q_outᵀ * D_mat * Q_in)) u)
    (hM : Real.sqrt (frobSq M_mat) ≤ ε_op) :
    (∀ u : Fin r → ℝ, (μ_D - ε_op) * vecNorm u ≤ vecNorm ((Q_outᵀ * (D_mat + M_mat) * Q_in) *ᵥ u)) ∧
    (ε_op < μ_D →
      (gram (Q_outᵀ * (D_mat + M_mat) * Q_in)).PosDef ∧
      (∀ u : Fin r → ℝ,
        (μ_D - ε_op) ^ 2 * (u ⬝ᵥ u) ≤ quadForm (gram (Q_outᵀ * (D_mat + M_mat) * Q_in)) u) ∧
      (μ_D - ε_op) ^ (2 * r) ≤ (gram (Q_outᵀ * (D_mat + M_mat) * Q_in)).det) := by
  have hsplit : Q_outᵀ * (D_mat + M_mat) * Q_in =
      Q_outᵀ * D_mat * Q_in + Q_outᵀ * M_mat * Q_in := by
    rw [Matrix.mul_add, Matrix.add_mul]
  rw [hsplit]
  refine loewner_sigma_min_of_symPart_and_pert (Q_outᵀ * D_mat * Q_in) (Q_outᵀ * M_mat * Q_in)
    hμ hD fun u => ?_
  exact (vecNorm_proj_mulVec_le_frob Q_out Q_in M_mat hQ_out hQ_in u).trans
    (mul_le_mul_of_nonneg_right hM (vecNorm_nonneg u))

/-! ## Section 3 — Stage-by-Stage Cumulative SPD Drift Schedule & Bilateral Cone Entry -/

/-- Steps per Phase-I stage `T_stage = ⌈3 C_ig / (2 η_0 δ_bar_ig)⌉`. -/
def phaseOneStageSteps (C_ig η_0 δ_bar_ig : ℝ) : ℕ :=
  Nat.ceil (3 * C_ig / (2 * η_0 * δ_bar_ig))

/-- Total Phase-I horizon `T_1 = L * T_stage` across `L` sequential stages. -/
def phaseOneHorizon (L : ℕ) (C_ig η_0 δ_bar_ig : ℝ) : ℕ :=
  L * phaseOneStageSteps C_ig η_0 δ_bar_ig

/-- **Phase-I Step-Horizon & Effective-Time Budget (`τ_eff^I`)**:
For `1 ≤ L`, `0 < C_ig`, `0 < η_0 ≤ 1`, `0 < δ_bar_ig`, each stage achieves cumulative drift
`≥ (3 / 2) C_ig`, while total effective time `T_1 η_0` is uniformly bounded by the
`(ε_goal, N, d, m, η_0)`-free ceiling `L (3 C_ig / (2 δ_bar_ig) + 1)`. -/
theorem phaseOneHorizon_bounds {L : ℕ} {C_ig η_0 δ_bar_ig : ℝ}
    (hL : 1 ≤ L) (hC : 0 < C_ig) (hη_pos : 0 < η_0) (hη_le : η_0 ≤ 1) (hδ : 0 < δ_bar_ig) :
    1 ≤ phaseOneStageSteps C_ig η_0 δ_bar_ig ∧
    1 ≤ phaseOneHorizon L C_ig η_0 δ_bar_ig ∧
    (3 / 2 : ℝ) * C_ig ≤ (phaseOneStageSteps C_ig η_0 δ_bar_ig : ℝ) * η_0 * δ_bar_ig ∧
    (phaseOneHorizon L C_ig η_0 δ_bar_ig : ℝ) * η_0 ≤
      (L : ℝ) * (3 * C_ig / (2 * δ_bar_ig) + 1) := by
  set x : ℝ := 3 * C_ig / (2 * η_0 * δ_bar_ig)
  have hx_pos : 0 < x := div_pos (by linarith) (by positivity)
  have hTst_pos : 1 ≤ phaseOneStageSteps C_ig η_0 δ_bar_ig := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hx_pos)
  have hT1_pos : 1 ≤ phaseOneHorizon L C_ig η_0 δ_bar_ig := Nat.mul_pos hL hTst_pos
  have hdrift : (3 / 2 : ℝ) * C_ig ≤ (phaseOneStageSteps C_ig η_0 δ_bar_ig : ℝ) * η_0 * δ_bar_ig := by
    have hmul : x * (η_0 * δ_bar_ig) ≤ (phaseOneStageSteps C_ig η_0 δ_bar_ig : ℝ) * (η_0 * δ_bar_ig) :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil x) (mul_pos hη_pos hδ).le
    have hx_eq : x * (η_0 * δ_bar_ig) = (3 / 2 : ℝ) * C_ig := by dsimp [x]; field_simp [hη_pos.ne', hδ.ne']
    linarith [show (phaseOneStageSteps C_ig η_0 δ_bar_ig : ℝ) * (η_0 * δ_bar_ig) =
      (phaseOneStageSteps C_ig η_0 δ_bar_ig : ℝ) * η_0 * δ_bar_ig by ring]
  have htau : (phaseOneHorizon L C_ig η_0 δ_bar_ig : ℝ) * η_0 ≤ (L : ℝ) * (3 * C_ig / (2 * δ_bar_ig) + 1) := by
    have hst_tau : (phaseOneStageSteps C_ig η_0 δ_bar_ig : ℝ) * η_0 ≤ 3 * C_ig / (2 * δ_bar_ig) + 1 := by
      have hmul : (phaseOneStageSteps C_ig η_0 δ_bar_ig : ℝ) * η_0 ≤ (x + 1) * η_0 :=
        mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hx_pos.le).le hη_pos.le
      have hxη : (x + 1) * η_0 = 3 * C_ig / (2 * δ_bar_ig) + η_0 := by dsimp [x]; field_simp [hη_pos.ne', hδ.ne']
      linarith
    unfold phaseOneHorizon; rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hst_tau (Nat.cast_nonneg L)
  exact ⟨hTst_pos, hT1_pos, hdrift, htau⟩

/-- **Main Part (c) Theorem — Stage-by-Stage Cumulative SPD Drift & Simultaneous Full-Rank
Bilateral Cone Entry (`t = 0 → T_1`)**:
On any trajectory satisfying uniform martingale excursion `‖M ℓ t‖_F ≤ ε_I ≤ C_ig / 8`,
pre-stage noise `≤ C_ig / 4`, stage-`ℓ` linear SPD drift growth `≥ (t - t_start ℓ) η_0 δ_bar_ig`,
post-stage SPD retention `≥ T_st η_0 δ_bar_ig`, and ball budget `driftNorm t ≤ B_I - ε_I` with
`martNorm t ≤ ε_I`:
1. The trajectory stays inside the Phase-I ball `driftNorm t + martNorm t ≤ B_I` for all `t ≤ T_1`;
2. Every layer `ℓ` exhibits real-time singular-value growth `≥ (t - t_start ℓ) η_0 δ_bar_ig - 2 ε_I - C_ig / 4`
   during `[t_start ℓ, t_end ℓ]`;
3. Every layer `ℓ` retains bilateral cone entry (`σ_min ≥ C_ig`, `PosDef`, `gram ⪰ C_ig² I`,
   `det ≥ C_ig^{2 r}`) across `[t_end ℓ, T_1]`, and hence all `L` layers stand simultaneously inside
   the full-rank bilateral cone at `t = T_1`. -/
theorem phase1_stage_by_stage_spd_drift_cone_entry
    {L r : ℕ} {m_out m_in : Fin L → ℕ}
    (U_coh D M : ∀ ℓ : Fin L, ℕ → Matrix (Fin (m_out ℓ)) (Fin (m_in ℓ)) ℝ)
    (Q_out : ∀ ℓ : Fin L, Matrix (Fin (m_out ℓ)) (Fin r) ℝ)
    (Q_in : ∀ ℓ : Fin L, Matrix (Fin (m_in ℓ)) (Fin r) ℝ)
    (driftNorm martNorm : ℕ → ℝ)
    {C_ig η_0 δ_bar_ig ε_I B_I : ℝ}
    (hL : 1 ≤ L) (hC_pos : 0 < C_ig) (hη_pos : 0 < η_0) (hη_le : η_0 ≤ 1)
    (hδ_pos : 0 < δ_bar_ig) (hε_le : ε_I ≤ C_ig / 8)
    (hQ_out : ∀ ℓ : Fin L, (Q_out ℓ)ᵀ * Q_out ℓ = 1)
    (hQ_in : ∀ ℓ : Fin L, (Q_in ℓ)ᵀ * Q_in ℓ = 1)
    (h_decomp : ∀ ℓ : Fin L, ∀ t,
      ℓ.val * phaseOneStageSteps C_ig η_0 δ_bar_ig ≤ t →
      t ≤ phaseOneHorizon L C_ig η_0 δ_bar_ig →
      U_coh ℓ t - U_coh ℓ (ℓ.val * phaseOneStageSteps C_ig η_0 δ_bar_ig) =
        (D ℓ t - D ℓ (ℓ.val * phaseOneStageSteps C_ig η_0 δ_bar_ig)) +
        (M ℓ t - M ℓ (ℓ.val * phaseOneStageSteps C_ig η_0 δ_bar_ig)))
    (h_mart : ∀ t ≤ phaseOneHorizon L C_ig η_0 δ_bar_ig, ∀ ℓ : Fin L,
      Real.sqrt (frobSq (M ℓ t)) ≤ ε_I)
    (h_init : ∀ ℓ : Fin L, ∀ u : Fin r → ℝ,
      vecNorm (((Q_out ℓ)ᵀ * U_coh ℓ (ℓ.val * phaseOneStageSteps C_ig η_0 δ_bar_ig) * Q_in ℓ) *ᵥ u) ≤
        (C_ig / 4) * vecNorm u)
    (h_stage_drift : ∀ ℓ : Fin L, ∀ t,
      ℓ.val * phaseOneStageSteps C_ig η_0 δ_bar_ig ≤ t →
      t ≤ (ℓ.val + 1) * phaseOneStageSteps C_ig η_0 δ_bar_ig →
      ∀ u : Fin r → ℝ,
        ((t - ℓ.val * phaseOneStageSteps C_ig η_0 δ_bar_ig : ℕ) : ℝ) * η_0 * δ_bar_ig * (u ⬝ᵥ u) ≤
          quadForm (symPart ((Q_out ℓ)ᵀ *
            (D ℓ t - D ℓ (ℓ.val * phaseOneStageSteps C_ig η_0 δ_bar_ig)) * Q_in ℓ)) u)
    (h_post_drift : ∀ ℓ : Fin L, ∀ t,
      (ℓ.val + 1) * phaseOneStageSteps C_ig η_0 δ_bar_ig ≤ t →
      t ≤ phaseOneHorizon L C_ig η_0 δ_bar_ig →
      ∀ u : Fin r → ℝ,
        ((phaseOneStageSteps C_ig η_0 δ_bar_ig : ℝ) * η_0 * δ_bar_ig) * (u ⬝ᵥ u) ≤
          quadForm (symPart ((Q_out ℓ)ᵀ *
            (D ℓ t - D ℓ (ℓ.val * phaseOneStageSteps C_ig η_0 δ_bar_ig)) * Q_in ℓ)) u)
    (h_drift_ball : ∀ t ≤ phaseOneHorizon L C_ig η_0 δ_bar_ig, driftNorm t ≤ B_I - ε_I)
    (h_mart_ball : ∀ t ≤ phaseOneHorizon L C_ig η_0 δ_bar_ig, martNorm t ≤ ε_I) :
    let T_st := phaseOneStageSteps C_ig η_0 δ_bar_ig
    let T_1 := phaseOneHorizon L C_ig η_0 δ_bar_ig
    let t_start : Fin L → ℕ := fun ℓ => ℓ.val * T_st
    let t_end : Fin L → ℕ := fun ℓ => (ℓ.val + 1) * T_st
    (1 ≤ T_st ∧ 1 ≤ T_1 ∧ (T_1 : ℝ) * η_0 ≤ (L : ℝ) * (3 * C_ig / (2 * δ_bar_ig) + 1)) ∧
    (∀ t ≤ T_1, driftNorm t + martNorm t ≤ B_I) ∧
    (∀ ℓ : Fin L, ∀ t, t_start ℓ ≤ t → t ≤ t_end ℓ → ∀ u : Fin r → ℝ,
      (((t - t_start ℓ : ℕ) : ℝ) * η_0 * δ_bar_ig - 2 * ε_I - C_ig / 4) * vecNorm u ≤
        vecNorm (((Q_out ℓ)ᵀ * U_coh ℓ t * Q_in ℓ) *ᵥ u)) ∧
    (∀ ℓ : Fin L, ∀ t, t_end ℓ ≤ t → t ≤ T_1 →
      (∀ u : Fin r → ℝ, C_ig * vecNorm u ≤ vecNorm (((Q_out ℓ)ᵀ * U_coh ℓ t * Q_in ℓ) *ᵥ u)) ∧
      (gram ((Q_out ℓ)ᵀ * U_coh ℓ t * Q_in ℓ)).PosDef ∧
      (∀ u : Fin r → ℝ,
        C_ig ^ 2 * (u ⬝ᵥ u) ≤ quadForm (gram ((Q_out ℓ)ᵀ * U_coh ℓ t * Q_in ℓ)) u) ∧
      C_ig ^ (2 * r) ≤ (gram ((Q_out ℓ)ᵀ * U_coh ℓ t * Q_in ℓ)).det) ∧
    (∀ ℓ : Fin L,
      (∀ u : Fin r → ℝ, C_ig * vecNorm u ≤ vecNorm (((Q_out ℓ)ᵀ * U_coh ℓ T_1 * Q_in ℓ) *ᵥ u)) ∧
      (gram ((Q_out ℓ)ᵀ * U_coh ℓ T_1 * Q_in ℓ)).PosDef ∧
      (∀ u : Fin r → ℝ,
        C_ig ^ 2 * (u ⬝ᵥ u) ≤ quadForm (gram ((Q_out ℓ)ᵀ * U_coh ℓ T_1 * Q_in ℓ)) u) ∧
      C_ig ^ (2 * r) ≤ (gram ((Q_out ℓ)ᵀ * U_coh ℓ T_1 * Q_in ℓ)).det) := by
  intro T_st T_1 t_start t_end
  obtain ⟨hTst_pos, hT1_pos, hdrift_min, htau_ub⟩ :=
    phaseOneHorizon_bounds hL hC_pos hη_pos hη_le hδ_pos
  have htend_le_T1 : ∀ ℓ : Fin L, t_end ℓ ≤ T_1 := fun ℓ =>
    Nat.mul_le_mul_right T_st (Nat.succ_le_of_lt ℓ.isLt)
  have htstart_le_tend : ∀ ℓ : Fin L, t_start ℓ ≤ t_end ℓ := fun ℓ =>
    Nat.mul_le_mul_right T_st (Nat.le_succ ℓ.val)
  have hproj_step : ∀ (ℓ : Fin L) (t : ℕ) (ht_lo : t_start ℓ ≤ t) (ht_hi : t ≤ T_1) {μ_D : ℝ},
      0 ≤ μ_D →
      (∀ u : Fin r → ℝ, μ_D * (u ⬝ᵥ u) ≤
        quadForm (symPart ((Q_out ℓ)ᵀ * (D ℓ t - D ℓ (t_start ℓ)) * Q_in ℓ)) u) →
      ∀ u : Fin r → ℝ,
        (μ_D - 2 * ε_I - C_ig / 4) * vecNorm u ≤
          vecNorm (((Q_out ℓ)ᵀ * U_coh ℓ t * Q_in ℓ) *ᵥ u) := by
    intro ℓ t ht_lo ht_hi μ_D hμ_nn hD_lo u
    have hU_eq : U_coh ℓ t = (D ℓ t - D ℓ (t_start ℓ)) + ((M ℓ t - M ℓ (t_start ℓ)) + U_coh ℓ (t_start ℓ)) := by
      have hd := h_decomp ℓ t ht_lo ht_hi
      calc U_coh ℓ t = (U_coh ℓ t - U_coh ℓ (t_start ℓ)) + U_coh ℓ (t_start ℓ) := by abel
        _ = (D ℓ t - D ℓ (t_start ℓ)) + ((M ℓ t - M ℓ (t_start ℓ)) + U_coh ℓ (t_start ℓ)) := by rw [hd]; abel
    have hproj_eq : (Q_out ℓ)ᵀ * U_coh ℓ t * Q_in ℓ = (Q_out ℓ)ᵀ * (D ℓ t - D ℓ (t_start ℓ)) * Q_in ℓ +
        ((Q_out ℓ)ᵀ * (M ℓ t - M ℓ (t_start ℓ)) * Q_in ℓ + (Q_out ℓ)ᵀ * U_coh ℓ (t_start ℓ) * Q_in ℓ) := by
      rw [hU_eq, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    have hE_op : ∀ v : Fin r → ℝ,
        vecNorm (((Q_out ℓ)ᵀ * (M ℓ t - M ℓ (t_start ℓ)) * Q_in ℓ +
          (Q_out ℓ)ᵀ * U_coh ℓ (t_start ℓ) * Q_in ℓ) *ᵥ v) ≤ (2 * ε_I + C_ig / 4) * vecNorm v := fun v => by
      rw [Matrix.add_mulVec]
      have hM_op := proj_centered_diff_op_le_two_eps (Q_out ℓ) (Q_in ℓ) (M ℓ t) (M ℓ (t_start ℓ))
        (hQ_out ℓ) (hQ_in ℓ) (h_mart t ht_hi ℓ) (h_mart (t_start ℓ) (ht_lo.trans ht_hi) ℓ) v
      have hI_op := h_init ℓ v
      have htri := vecNorm_add_le (((Q_out ℓ)ᵀ * (M ℓ t - M ℓ (t_start ℓ)) * Q_in ℓ) *ᵥ v)
        (((Q_out ℓ)ᵀ * U_coh ℓ (t_start ℓ) * Q_in ℓ) *ᵥ v)
      linarith
    have hw := (loewner_sigma_min_of_symPart_and_pert
      ((Q_out ℓ)ᵀ * (D ℓ t - D ℓ (t_start ℓ)) * Q_in ℓ)
      ((Q_out ℓ)ᵀ * (M ℓ t - M ℓ (t_start ℓ)) * Q_in ℓ + (Q_out ℓ)ᵀ * U_coh ℓ (t_start ℓ) * Q_in ℓ)
      hμ_nn hD_lo hE_op).1 u
    rw [← hproj_eq] at hw; linarith
  have hpost : ∀ ℓ : Fin L, ∀ t, t_end ℓ ≤ t → t ≤ T_1 →
      (∀ u : Fin r → ℝ, C_ig * vecNorm u ≤ vecNorm (((Q_out ℓ)ᵀ * U_coh ℓ t * Q_in ℓ) *ᵥ u)) ∧
      (gram ((Q_out ℓ)ᵀ * U_coh ℓ t * Q_in ℓ)).PosDef ∧
      (∀ u : Fin r → ℝ,
        C_ig ^ 2 * (u ⬝ᵥ u) ≤ quadForm (gram ((Q_out ℓ)ᵀ * U_coh ℓ t * Q_in ℓ)) u) ∧
      C_ig ^ (2 * r) ≤ (gram ((Q_out ℓ)ᵀ * U_coh ℓ t * Q_in ℓ)).det := by
    intro ℓ t ht_lo ht_hi
    have hμ_nn : 0 ≤ (T_st : ℝ) * η_0 * δ_bar_ig := by positivity
    have hsig : ∀ u : Fin r → ℝ,
        C_ig * vecNorm u ≤ vecNorm (((Q_out ℓ)ᵀ * U_coh ℓ t * Q_in ℓ) *ᵥ u) := fun u => by
      have hstep := hproj_step ℓ t ((htstart_le_tend ℓ).trans ht_lo) ht_hi hμ_nn
        (h_post_drift ℓ t ht_lo ht_hi) u
      have hcoef : C_ig ≤ (T_st : ℝ) * η_0 * δ_bar_ig - 2 * ε_I - C_ig / 4 := by linarith
      exact (mul_le_mul_of_nonneg_right hcoef (vecNorm_nonneg u)).trans hstep
    obtain ⟨hgram, _, hpd, hdet⟩ :=
      gram_posDef_and_det_of_sigma_min ((Q_out ℓ)ᵀ * U_coh ℓ t * Q_in ℓ) hC_pos hsig
    exact ⟨hsig, hpd, hgram, hdet⟩
  refine ⟨⟨hTst_pos, hT1_pos, htau_ub⟩,
    fun t ht => by linarith [h_drift_ball t ht, h_mart_ball t ht],
    fun ℓ t ht_lo ht_hi u =>
      hproj_step ℓ t ht_lo (ht_hi.trans (htend_le_T1 ℓ)) (by positivity)
        (h_stage_drift ℓ t ht_lo ht_hi) u,
    hpost,
    fun ℓ => hpost ℓ T_1 (htend_le_T1 ℓ) le_rfl⟩

end
end Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
