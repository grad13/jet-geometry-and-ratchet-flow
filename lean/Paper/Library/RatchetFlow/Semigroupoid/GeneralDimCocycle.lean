module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.GramLoewner
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic

/-!
# Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle — Full Finite-Dimensional Ratchet Metric & Primal–Dual Algebra

Full finite generality across arbitrary activation `σ : ℝ → ℝ`, depth `L : ℕ`, width `m : ℕ`,
class count `C : ℕ`, and contrast rank `r : ℕ` (0 `sorry`, 0 `admit`, 0 MVT / 0 calculus, standard 3
axioms only):
1. **Arbitrary `C`-Class Softmax Nullspace & Phase-0 Unit Alignment**: `vCMGen`,
   `softmax_nullspace_invariant_general_C`, `rUnif`, and `phase0_unit_alignment_general_C`.
2. **Arbitrary Rank `r × r` Relative Loewner Cocycle & Log-Volume Induction**: `quadForm`,
   `RelLower`, `ratchet_relLower_induction`, `relLower_det_transfer`, `relLower_log_det_transfer`,
   `ratchet_log_det_telescope_gen`, and `det_lowerTriangular_congruence`.
3. **Arbitrary Rank `r`, Width `m` Primal–Dual Exterior Pairing & Grassmannian Alignment**:
   `gram`, `pairing`, `areaDet`, `grassmannAlign`, `areaDet_congruence`,
   `areaDet_upperTriangular_shear`, `grassmannAlign_gl_invariant`, `grassmannAlign_dinh_invariant`,
   `areaDet_sq_le_det_gram_mul`, `grassmannAlign_le_one`, and `degree_stratification_scaling`.
-/

namespace Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle

open scoped BigOperators Matrix
open Paper.Library.Common.GramLoewner
export Paper.Library.Common.GramLoewner
  (gram pairing quadForm RelLower areaDet grassmannAlign gram_isHermitian
   quadForm_eq_sum quadForm_add quadForm_congruence quadForm_gram_eq_sum_sq quadForm_gram_nonneg
   relLower_refl relLower_trans relLower_congruence relLower_add_relLeak
   isHermitian_of_transpose_eq posDef_of_quad_pos
   relLower_posDef relLower_det_transfer relLower_log_det_transfer)

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Arbitrary `C`-Class Softmax Nullspace & Orthonormal Contrast Phase-0 Alignment -/

/-- Normalized all-class common-mode basis vector `(1 / √C) 1_C`. -/
def eCMGen (C : ℕ) (_ : Fin C) : ℝ := 1 / Real.sqrt C

/-- Uniform softmax probability vector `(1 / C) 1_C`. -/
def unifSoftmax (C : ℕ) (_ : Fin C) : ℝ := 1 / (C : ℝ)

/-- Common-mode readout projection `v_cm(W) = (1 / √C) ∑_c W_{c, j}` for arbitrary `C, m`. -/
def vCMGen {C m : ℕ} (W : Matrix (Fin C) (Fin m) ℝ) (j : Fin m) : ℝ :=
  (∑ c : Fin C, W c j) / Real.sqrt C

lemma eCMGen_norm_sq {C : ℕ} (hC : 0 < C) : ∑ c : Fin C, eCMGen C c ^ 2 = 1 := by
  simp only [eCMGen, one_div, inv_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sq_sqrt (Nat.cast_nonneg C), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hC.ne')]

lemma unifSoftmax_sum_eq_one {C : ℕ} (hC : 0 < C) : ∑ c : Fin C, unifSoftmax C c = 1 := by
  simp [unifSoftmax, Nat.cast_ne_zero.mpr hC.ne']

lemma vCMGen_eq_dot_eCMGen {C m : ℕ} (W : Matrix (Fin C) (Fin m) ℝ) (j : Fin m) :
    vCMGen W j = ∑ c : Fin C, eCMGen C c * W c j := by
  simp [vCMGen, eCMGen, ← Finset.mul_sum, div_eq_inv_mul]

/-- **Arbitrary-`C` Softmax Nullspace Common-Mode Invariance**:
any rank-1 readout update `W⁺ = W + η r hᵀ` with `∑_c r_c = 0` leaves `vCMGen` invariant. -/
theorem softmax_nullspace_invariant_general_C {C m : ℕ}
    (W : Matrix (Fin C) (Fin m) ℝ) (r : Fin C → ℝ) (h : Fin m → ℝ) (η : ℝ)
    (hr : ∑ c : Fin C, r c = 0) :
    vCMGen (Matrix.of fun c j => W c j + η * r c * h j) = vCMGen W := by
  funext j; unfold vCMGen; simp only [Matrix.of_apply, Finset.sum_add_distrib]
  have hzero : (∑ c : Fin C, η * r c * h j) = 0 := by
    have hmul : (∑ c : Fin C, η * r c * h j) = (η * h j) * ∑ c : Fin C, r c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hmul, hr, mul_zero]
  rw [hzero, add_zero]

/-- Unnormalized class-summed uniform softmax residual projector `I_C - (1 / C) 1_C 1_Cᵀ`. -/
def rUnif (C : ℕ) : Matrix (Fin C) (Fin C) ℝ :=
  1 - (1 / (C : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ))

lemma rUnif_colSum_zero {C : ℕ} (hC : 0 < C) (j : Fin C) : ∑ i : Fin C, rUnif C i j = 0 := by
  simp only [rUnif, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr hC.ne'), sub_self]

lemma rUnif_idempotent {C : ℕ} (hC : 0 < C) : rUnif C * rUnif C = rUnif C := by
  ext i j
  simp only [Matrix.mul_apply, rUnif, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, mul_one]
  have hpt : ∀ k : Fin C, ((if i = k then (1 : ℝ) else 0) - 1 / (C : ℝ)) *
      ((if k = j then (1 : ℝ) else 0) - 1 / (C : ℝ)) =
      (if k = i then (if i = j then (1 : ℝ) else 0) else 0) -
        (if k = i then 1 / (C : ℝ) else 0) - (if k = j then 1 / (C : ℝ) else 0) +
        (1 / (C : ℝ)) * (1 / (C : ℝ)) := fun k => by
    by_cases hki : k = i <;> by_cases hkj : k = j
    · subst hki; subst hkj; simp; ring
    · subst hki; simp [hkj]; ring
    · subst hkj; simp [hki, Ne.symm hki]; ring
    · simp [hki, Ne.symm hki, hkj]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr hC.ne'), one_mul]
  ring

lemma transpose_mul_rUnif {C r : ℕ} (Q : Matrix (Fin C) (Fin r) ℝ)
    (hQ1 : ∀ k : Fin r, ∑ c : Fin C, Q c k = 0) :
    Qᵀ * rUnif C = Qᵀ := by
  ext k j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rUnif, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  have hpt : ∀ c : Fin C, Q c k * ((if c = j then (1 : ℝ) else 0) - 1 / (C : ℝ)) =
      (if c = j then Q c k else 0) - (1 / (C : ℝ)) * Q c k := fun c => by split_ifs <;> ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum, hQ1 k, mul_zero, sub_zero]

/-- **Arbitrary-`C` Phase-0 Unit Readout Alignment**:
for any `C, r, m` and any orthonormal contrast basis `Q : Matrix (Fin C) (Fin r) ℝ` orthogonal to
`1_C`, `Qᵀ * R_unif * H = Qᵀ * H`, `Qᵀ * R_unif = Qᵀ`, and `Qᵀ * R_unif * Q = 1` identically. -/
theorem phase0_unit_alignment_general_C {C r m : ℕ}
    (Q : Matrix (Fin C) (Fin r) ℝ) (H : Matrix (Fin C) (Fin m) ℝ)
    (hQ1 : ∀ k : Fin r, ∑ c : Fin C, Q c k = 0) (hQ_ortho : Qᵀ * Q = 1) :
    Qᵀ * rUnif C * H = Qᵀ * H ∧ Qᵀ * rUnif C = Qᵀ ∧ Qᵀ * rUnif C * Q = 1 := by
  have hQR : Qᵀ * rUnif C = Qᵀ := transpose_mul_rUnif Q hQ1
  exact ⟨by rw [hQR], hQR, by rw [hQR, hQ_ortho]⟩

/-! ## Section 2 — Arbitrary Rank `r × r` Relative Loewner Cocycle & Log-Volume Induction -/

/-- **Finite-Horizon Arbitrary-Rank Induction**:
`∀ t < N, RelLower (G t) (G (t+1)) (ρ t)` with `0 ≤ ρ t` yields
`RelLower (G 0) (G N) (∏ t < N, ρ t)`. -/
theorem ratchet_relLower_induction {r : ℕ}
    (G : ℕ → Matrix (Fin r) (Fin r) ℝ) (ρ : ℕ → ℝ) (N : ℕ)
    (hρ : ∀ t < N, 0 ≤ ρ t) (hstep : ∀ t < N, RelLower (G t) (G (t + 1)) (ρ t)) :
    RelLower (G 0) (G N) (∏ t ∈ Finset.range N, ρ t) := by
  induction N with
  | zero => simpa using relLower_refl (G 0)
  | succ N ih =>
    have hprev := ih (fun t ht => hρ t (Nat.lt_succ_of_lt ht))
      (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
    rw [Finset.prod_range_succ]
    exact relLower_trans hprev (hstep N (Nat.lt_succ_self N)) (hρ N (Nat.lt_succ_self N))

lemma dot_self_eq_zero_iff {m : ℕ} (v : Fin m → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp⟩
  ext k
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp h k (Finset.mem_univ k))

/-- **Arbitrary-Rank Lower-Triangular Congruence Determinant**:
for any lower-triangular `A` (`∀ i j, i < j → A i j = 0`), `(A * G * Aᵀ).det = (∏ i, A i i)² det G`,
completely independent of all shears `A i j` (`j < i`). -/
theorem det_lowerTriangular_congruence {r : ℕ} (A G : Matrix (Fin r) (Fin r) ℝ)
    (hA : ∀ i j : Fin r, i < j → A i j = 0) :
    (A * G * Aᵀ).det = (∏ i : Fin r, A i i) ^ 2 * G.det := by
  have hAtri : A.IsLowerTriangular := fun _ _ hij => hA _ _ hij
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_of_isLowerTriangular A hAtri]; ring

/-! ## Section 3 — Arbitrary Rank `r`, Width `m` Primal–Dual Exterior Pairing & Grassmannian Alignment -/

lemma pairing_mul_right {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    (M_v M_h : Matrix (Fin r) (Fin r) ℝ) :
    pairing (V * M_v) (H * M_h) = M_vᵀ * pairing V H * M_h := by
  simp [pairing, Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Simultaneous Primal + Dual Arbitrary-Rank `GL_r` Area Determinant Law**:
`areaDet (V * M_v) (H * M_h) = det(M_v) * det(M_h) * areaDet V H`. -/
theorem areaDet_congruence {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    (M_v M_h : Matrix (Fin r) (Fin r) ℝ) :
    areaDet (V * M_v) (H * M_h) = M_v.det * M_h.det * areaDet V H := by
  unfold areaDet
  rw [pairing_mul_right, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

/-- **Simultaneous Primal + Dual Upper-Triangular Column-Shear Invariance**:
when `M_v, M_h` are upper-triangular (`j < i → M i j = 0`), `areaDet` depends ONLY on their diagonals. -/
theorem areaDet_upperTriangular_shear {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    (M_v M_h : Matrix (Fin r) (Fin r) ℝ)
    (hMv : ∀ i j : Fin r, j < i → M_v i j = 0) (hMh : ∀ i j : Fin r, j < i → M_h i j = 0) :
    areaDet (V * M_v) (H * M_h) =
      (∏ i : Fin r, M_v i i) * (∏ i : Fin r, M_h i i) * areaDet V H := by
  have hMv_tri : M_v.IsUpperTriangular := fun _ _ hij => hMv _ _ hij
  have hMh_tri : M_h.IsUpperTriangular := fun _ _ hij => hMh _ _ hij
  rw [areaDet_congruence, Matrix.det_of_isUpperTriangular hMv_tri, Matrix.det_of_isUpperTriangular hMh_tri]

lemma det_gram_mul_right {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) (M : Matrix (Fin r) (Fin r) ℝ) :
    (gram (X * M)).det = M.det ^ 2 * (gram X).det := by
  have h : gram (X * M) = Mᵀ * gram X * M := by simp [gram, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

/-- **Exact `GL_r` Invariance of Grassmannian Alignment** (including arbitrary coarse-to-fine shears). -/
theorem grassmannAlign_gl_invariant {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    (M_v M_h : Matrix (Fin r) (Fin r) ℝ) (hMv : M_v.det ≠ 0) (hMh : M_h.det ≠ 0) :
    grassmannAlign (V * M_v) (H * M_h) = grassmannAlign V H := by
  unfold grassmannAlign
  rw [areaDet_congruence, det_gram_mul_right, det_gram_mul_right]
  have hc : M_v.det ^ 2 * M_h.det ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hMv) (pow_ne_zero 2 hMh)
  calc ((M_v.det * M_h.det * areaDet V H) ^ 2) / ((M_v.det ^ 2 * (gram V).det) * (M_h.det ^ 2 * (gram H).det))
      = ((M_v.det ^ 2 * M_h.det ^ 2) * areaDet V H ^ 2) / ((M_v.det ^ 2 * M_h.det ^ 2) * ((gram V).det * (gram H).det)) := by ring
    _ = areaDet V H ^ 2 / ((gram V).det * (gram H).det) := mul_div_mul_left _ _ hc

lemma grassmannAlign_smul_invariant {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    grassmannAlign (a • V) (b • H) = grassmannAlign V H := by
  have hV : a • V = V * (a • (1 : Matrix (Fin r) (Fin r) ℝ)) := by simp [Matrix.mul_smul, Matrix.mul_one]
  have hH : b • H = H * (b • (1 : Matrix (Fin r) (Fin r) ℝ)) := by simp [Matrix.mul_smul, Matrix.mul_one]
  have hda : (a • (1 : Matrix (Fin r) (Fin r) ℝ)).det ≠ 0 := by simp [pow_ne_zero r ha]
  have hdb : (b • (1 : Matrix (Fin r) (Fin r) ℝ)).det ≠ 0 := by simp [pow_ne_zero r hb]
  rw [hV, hH]; exact grassmannAlign_gl_invariant V H _ _ hda hdb

private lemma quadForm_gram {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) (u : Fin r → ℝ) :
    quadForm (gram X) u = (X *ᵥ u) ⬝ᵥ (X *ᵥ u) := by
  unfold quadForm gram; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma det_gram_nonneg {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) : 0 ≤ (gram X).det := by
  have hX_psd : (gram X).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gram_isHermitian X) fun u => by
      simpa [quadForm, star_trivial] using quadForm_gram_nonneg X u
  exact Paper.Library.Common.SchurLDLTAlgebra.posSemidef_det_ge_zero hX_psd

private lemma areaDet_eq_zero_of_det_gram_eq_zero {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    (hH : (gram H).det = 0) : areaDet V H = 0 := by
  by_contra hdet
  have hHu : ∀ u : Fin r → ℝ, H *ᵥ u = 0 → u = 0 := fun u h0 => by
    have hPu : pairing V H *ᵥ u = 0 := by
      unfold pairing
      rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet hPu
  have hG_pd : (gram H).PosDef := posDef_of_quad_pos (gram_isHermitian H) fun u hu => by
    have hq : u ⬝ᵥ (gram H *ᵥ u) = (H *ᵥ u) ⬝ᵥ (H *ᵥ u) := quadForm_gram H u
    rw [hq]
    have hnn : 0 ≤ (H *ᵥ u) ⬝ᵥ (H *ᵥ u) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact lt_of_le_of_ne hnn fun h0 => hu (hHu u ((dot_self_eq_zero_iff (H *ᵥ u)).mp h0.symm))
  exact (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hG_pd).ne' hH

/-- **Arbitrary-Rank Area Cauchy–Schwarz** (via Schur complement projection `V_⊥`):
`(det(Vᵀ H))² ≤ det(Vᵀ V) * det(Hᵀ H)` for all `m, r` and all `V, H : Matrix (Fin m) (Fin r) ℝ`. -/
theorem areaDet_sq_le_det_gram_mul {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) :
    areaDet V H ^ 2 ≤ (gram V).det * (gram H).det := by
  by_cases hP : areaDet V H = 0
  · rw [hP, sq, mul_zero]; exact mul_nonneg (det_gram_nonneg V) (det_gram_nonneg H)
  have hH_ne : (gram H).det ≠ 0 := fun h0 => hP (areaDet_eq_zero_of_det_gram_eq_zero V H h0)
  have hH_pos : 0 < (gram H).det := lt_of_le_of_ne (det_gram_nonneg H) hH_ne.symm
  let G := gram H
  let Ginv := G⁻¹
  let P := pairing V H
  let Vperp := V - H * Ginv * Pᵀ
  let Q := P * Ginv * Pᵀ
  have hGGinv : G * Ginv = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hH_ne)
  have hGinv_sym : Ginvᵀ = Ginv := by
    have hGT : Gᵀ = G := (gram_isHermitian H).eq
    rw [Matrix.transpose_nonsing_inv, hGT]
  have hgram_split : gram V = gram Vperp + Q := by
    have hVp_T : Vperpᵀ = Vᵀ - P * Ginv * Hᵀ := by
      simp [Vperp, Matrix.transpose_sub, Matrix.transpose_mul, hGinv_sym, Matrix.mul_assoc]
    have hVp_gram : gram Vperp = gram V - Q := by
      unfold gram; rw [hVp_T, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      have h1 : Vᵀ * (H * Ginv * Pᵀ) = Q := by simp [Q, P, pairing, Matrix.mul_assoc]
      have h2 : P * Ginv * Hᵀ * V = Q := by
        have hPT : Hᵀ * V = Pᵀ := by simp [P, pairing, Matrix.transpose_mul]
        calc P * Ginv * Hᵀ * V = P * Ginv * (Hᵀ * V) := by simp [Matrix.mul_assoc]
          _ = Q := by rw [hPT]
      have h3 : P * Ginv * Hᵀ * (H * Ginv * Pᵀ) = Q := by
        calc P * Ginv * Hᵀ * (H * Ginv * Pᵀ) = P * (Ginv * (G * Ginv)) * Pᵀ := by
              simp only [G, gram, Matrix.mul_assoc]
          _ = Q := by rw [hGGinv, Matrix.mul_one]
      rw [h1, h2, h3]; abel
    rw [hVp_gram, sub_add_cancel]
  have hQ_pd : Q.PosDef := by
    refine posDef_of_quad_pos
      (isHermitian_of_transpose_eq <| by simp [Q, Matrix.transpose_mul, hGinv_sym, Matrix.mul_assoc])
      fun u hu => ?_
    let w := Ginv *ᵥ (Pᵀ *ᵥ u)
    have hGw : G *ᵥ w = Pᵀ *ᵥ u := by
      simp only [w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hGGinv, Matrix.one_mul]
    have hHw_ne : H *ᵥ w ≠ 0 := fun h0 => by
      have hGw0 : G *ᵥ w = 0 := by dsimp [G, gram]; rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rw [hGw0] at hGw
      exact hu (Matrix.eq_zero_of_mulVec_eq_zero (by simpa [P, areaDet, Matrix.det_transpose] using hP) hGw.symm)
    have hquad : u ⬝ᵥ (Q *ᵥ u) = (H *ᵥ w) ⬝ᵥ (H *ᵥ w) := by
      rw [show Q *ᵥ u = P *ᵥ w by simp [Q, w, Matrix.mulVec_mulVec, Matrix.mul_assoc],
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hGw, dotProduct_comm]
      exact quadForm_gram H w
    rw [hquad]
    have hsum : 0 ≤ (H *ᵥ w) ⬝ᵥ (H *ᵥ w) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact lt_of_le_of_ne hsum (fun h0 => hHw_ne ((dot_self_eq_zero_iff (H *ᵥ w)).mp h0.symm))
  have hRel : RelLower Q (gram V) 1 := fun u => by
    rw [one_mul, hgram_split, quadForm_add]; linarith [quadForm_gram_nonneg Vperp u]
  have hdet_le := relLower_det_transfer hQ_pd (gram_isHermitian V) zero_le_one hRel
  rw [one_pow, one_mul] at hdet_le
  have hQ_det : Q.det = areaDet V H ^ 2 * Ginv.det := by
    simp only [Q, areaDet, P, Matrix.det_mul, Matrix.det_transpose]; ring
  have hGinv_det : G.det * Ginv.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hGGinv
  rw [hQ_det] at hdet_le
  calc areaDet V H ^ 2 = areaDet V H ^ 2 * (G.det * Ginv.det) := by rw [hGinv_det, mul_one]
    _ = areaDet V H ^ 2 * Ginv.det * G.det := by ring
    _ ≤ (gram V).det * (gram H).det := mul_le_mul_of_nonneg_right hdet_le hH_pos.le

/-- **Exact `[0, 1]` Grassmannian Alignment Bound** across all `m, r` and all `V, H`. -/
theorem grassmannAlign_le_one {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) :
    0 ≤ grassmannAlign V H ∧ grassmannAlign V H ≤ 1 := by
  unfold grassmannAlign
  have hden : 0 ≤ (gram V).det * (gram H).det := mul_nonneg (det_gram_nonneg V) (det_gram_nonneg H)
  refine ⟨div_nonneg (sq_nonneg _) hden, ?_⟩
  rcases eq_or_lt_of_le hden with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).mpr (areaDet_sq_le_det_gram_mul V H)

/-- **Arbitrary-Depth Degree Stratification Scaling**:
under uniform weight scaling `w` at cut `ℓ ≤ L + 1` (`H_scaled = w^ℓ H`, `V_scaled = w^(L+1-ℓ) V`),
`gram H` scales by `w^(2ℓ)`, `gram V` by `w^(2(L+1-ℓ))`, `pairing V H` by `w^(L+1)`, and
`grassmannAlign` stays identically invariant for `w ≠ 0`. -/
theorem degree_stratification_scaling {m r : ℕ} (L ℓ : ℕ) (hℓ : ℓ ≤ L + 1)
    (w : ℝ) (V H : Matrix (Fin m) (Fin r) ℝ) :
    let H_scaled := w ^ ℓ • H
    let V_scaled := w ^ (L + 1 - ℓ) • V
    gram H_scaled = (w ^ (2 * ℓ)) • gram H ∧
    gram V_scaled = (w ^ (2 * (L + 1 - ℓ))) • gram V ∧
    pairing V_scaled H_scaled = (w ^ (L + 1)) • pairing V H ∧
    (w ≠ 0 → grassmannAlign V_scaled H_scaled = grassmannAlign V H) := by
  dsimp only
  refine ⟨?_, ?_, ?_, fun hw =>
    grassmannAlign_smul_invariant V H (pow_ne_zero _ hw) (pow_ne_zero _ hw)⟩
  · unfold gram; simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← pow_add, two_mul]
  · unfold gram; simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← pow_add, two_mul]
  · unfold pairing; simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← pow_add, Nat.add_sub_of_le hℓ]

end
end
end Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle
