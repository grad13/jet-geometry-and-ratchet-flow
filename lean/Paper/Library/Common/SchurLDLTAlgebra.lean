module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Tactic
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Paper.Library.Common.SchurLDLTAlgebra — Pure-Rational 1-Step Schur (`LDLᵀ`) Core

Shared Mathlib-only Lean 4 (`v4.35.0`) pure-rational block elimination primitives
(zero `sorry`, zero `admit`, zero eigenvalues, zero spectral theorem, zero square roots):
- `headTailEquiv`, `toBlk`, `ofBlk`, `subMat`, `schurStep`, `diagBlk`, `elimBlk`, `elimInvBlk`
- `schur_factor_blk`, `schur_elim_blk`, `schur_det_step`, `schur_quad_blk`, `trace_mul_schur_step`
- `posDef_det_gt_zero`, `posDef_of_posSemidef_det_pos`, `posSemidef_det_ge_zero`
- `posDef_add_posSemidef_det_ge_schur`
-/

namespace Paper.Library.Common.SchurLDLTAlgebra

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

def headTailEquiv (r : ℕ) : Fin 1 ⊕ Fin r ≃ Fin (r + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by cases x with | inl i => fin_cases i; rfl | inr _ => simp
  right_inv x := Fin.cases (by simp) (fun _ => by simp) x

abbrev toBlk {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :=
  Matrix.reindex (headTailEquiv r).symm (headTailEquiv r).symm A
abbrev ofBlk {r : ℕ} (M : Matrix (Fin 1 ⊕ Fin r) (Fin 1 ⊕ Fin r) ℝ) :=
  Matrix.reindex (headTailEquiv r) (headTailEquiv r) M
abbrev subMat {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => A i.succ j.succ
def schurStep {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0
abbrev diagBlk {r : ℕ} (a : ℝ) (S : Matrix (Fin r) (Fin r) ℝ) :=
  Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => a) 0 0 S
abbrev elimBlk {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :=
  Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
    (Matrix.of fun (i : Fin r) (_ : Fin 1) => A i.succ 0 / A 0 0) (1 : Matrix (Fin r) (Fin r) ℝ)
abbrev elimInvBlk {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :=
  Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
    (Matrix.of fun (i : Fin r) (_ : Fin 1) => -(A i.succ 0 / A 0 0)) (1 : Matrix (Fin r) (Fin r) ℝ)

lemma sym_entry {ι : Type*} {A : Matrix ι ι ℝ} (hS : Aᵀ = A) (i j : ι) :
    A j i = A i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hS i) j

lemma toBlk_ofBlk {r : ℕ} (M : Matrix (Fin 1 ⊕ Fin r) (Fin 1 ⊕ Fin r) ℝ) : toBlk (ofBlk M) = M := by
  ext x y; simp [toBlk, ofBlk, Matrix.reindex_apply, Matrix.submatrix_apply]
lemma ofBlk_toBlk {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) : ofBlk (toBlk A) = A := by
  ext i j; simp [toBlk, ofBlk, Matrix.reindex_apply, Matrix.submatrix_apply]
lemma elimBlk_det {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) : (elimBlk A).det = 1 := by
  rw [elimBlk, Matrix.det_fromBlocks_zero₁₂]; simp
lemma elimInvBlk_det {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) : (elimInvBlk A).det = 1 := by
  rw [elimInvBlk, Matrix.det_fromBlocks_zero₁₂]; simp
lemma toBlk_trace {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) : (toBlk A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, toBlk, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Fintype.sum_sum_type, Fin.sum_univ_one, headTailEquiv, Equiv.coe_fn_mk,
    Sum.elim_inl, Sum.elim_inr]
  exact (Fin.sum_univ_succ fun i => A i i).symm

lemma toBlk_mul {r : ℕ} (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
    toBlk (A * B) = toBlk A * toBlk B := by
  ext x y
  simp only [toBlk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.mul_apply]
  exact ((headTailEquiv r).sum_comp fun k => A (headTailEquiv r x) k * B k (headTailEquiv r y)).symm

lemma toBlk_quad {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (z : Fin 1 ⊕ Fin r → ℝ) :
    z ⬝ᵥ (toBlk A *ᵥ z) = (z ∘ (headTailEquiv r).symm) ⬝ᵥ (A *ᵥ (z ∘ (headTailEquiv r).symm)) := by
  simp only [dotProduct, Matrix.mulVec, toBlk, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Function.comp_apply]
  rw [← (headTailEquiv r).sum_comp]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Equiv.symm_apply_apply]; congr 1
  rw [← (headTailEquiv r).sum_comp]
  exact Finset.sum_congr rfl fun _ _ => by simp only [Equiv.symm_apply_apply]

lemma ofBlk_quad {r : ℕ} (M : Matrix (Fin 1 ⊕ Fin r) (Fin 1 ⊕ Fin r) ℝ) (v : Fin (r + 1) → ℝ) :
    v ⬝ᵥ (ofBlk M *ᵥ v) = (v ∘ headTailEquiv r) ⬝ᵥ (M *ᵥ (v ∘ headTailEquiv r)) := by
  have h := (toBlk_quad (ofBlk M) (v ∘ headTailEquiv r)).symm
  rw [toBlk_ofBlk] at h
  simpa [Function.comp_def] using h

lemma dot_congr_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M G : Matrix ι ι ℝ) (v : ι → ℝ) : v ⬝ᵥ ((M * G * Mᵀ) *ᵥ v) = (Mᵀ *ᵥ v) ⬝ᵥ (G *ᵥ (Mᵀ *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

lemma congr_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (M : Matrix ι ι ℝ) : (M * B * Mᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.mul_mul_conjTranspose_same M

lemma congr_pd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) :
    (M * B * Mᵀ).PosDef := by
  have hBT : Bᵀ = B := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
  have huMT : IsUnit Mᵀ.det := isUnit_iff_ne_zero.mpr (by simpa [Matrix.det_transpose] using hM)
  have hherm : (M * B * Mᵀ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (by simp [Matrix.IsSymm, Matrix.transpose_mul, hBT, Matrix.mul_assoc])
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv => ?_
  have hMTv : Mᵀ *ᵥ v ≠ 0 := fun h0 => hv <| by
    rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul Mᵀ huMT, ← Matrix.mulVec_mulVec, h0,
      Matrix.mulVec_zero]
  rw [star_trivial, dot_congr_mul]
  simpa [star_trivial] using hB.dotProduct_mulVec_pos hMTv

lemma posSemidef_diag_nn {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (i : Fin r) :
    0 ≤ A i i := by
  simpa [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply] using
    hA.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))

lemma posDef_diag_gt {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) (i : Fin r) :
    0 < A i i := by
  have hne : (Pi.single i (1 : ℝ) : Fin r → ℝ) ≠ 0 := fun h0 => by
    have h1 : (1 : ℝ) = 0 := by simpa using congrFun h0 i
    exact one_ne_zero h1
  simpa [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply] using hA.dotProduct_mulVec_pos hne

lemma schurStep_symm {r : ℕ} {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hSym : Aᵀ = A) :
    (schurStep A)ᵀ = schurStep A := by
  ext i j
  simp only [Matrix.transpose_apply, schurStep, Matrix.of_apply,
    sym_entry hSym i.succ j.succ, sym_entry hSym 0 j.succ, sym_entry hSym i.succ 0]
  ring

lemma schur_factor_blk {r : ℕ} {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hSym : Aᵀ = A) (h0 : A 0 0 ≠ 0) :
    toBlk A = elimBlk A * diagBlk (A 0 0) (schurStep A) * (elimBlk A)ᵀ := by
  rw [elimBlk, diagBlk, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  ext x y
  rcases x with i | i <;> rcases y with j | j
  · fin_cases i; fin_cases j
    simp [toBlk, headTailEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
  · fin_cases i
    simp only [toBlk, headTailEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks,
      Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
    rw [mul_div_cancel₀ _ h0, sym_entry hSym j.succ 0]
  · fin_cases j
    simp only [toBlk, headTailEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks,
      Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one]
    exact (div_mul_cancel₀ _ h0).symm
  · simp only [toBlk, headTailEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.coe_fn_mk, Sum.elim_inr, Matrix.fromBlocks,
      Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Fin.sum_univ_one, schurStep, div_mul_cancel₀ _ h0, sym_entry hSym 0 j.succ]
    rw [← mul_div_assoc]; ring

lemma schur_elim_blk {r : ℕ} {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hSym : Aᵀ = A) (h0 : A 0 0 ≠ 0) :
    elimInvBlk A * toBlk A * (elimInvBlk A)ᵀ = diagBlk (A 0 0) (schurStep A) := by
  have hinv : elimInvBlk A * elimBlk A = 1 := by
    rw [elimInvBlk, elimBlk, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    congr 1; ext i j; simp
  calc elimInvBlk A * toBlk A * (elimInvBlk A)ᵀ
      = (elimInvBlk A * elimBlk A) * diagBlk (A 0 0) (schurStep A) *
          (elimInvBlk A * elimBlk A)ᵀ := by
          rw [schur_factor_blk hSym h0]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = diagBlk (A 0 0) (schurStep A) := by
          rw [hinv, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]

lemma schur_det_step {r : ℕ} {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hSym : Aᵀ = A) (h0 : A 0 0 ≠ 0) : A.det = A 0 0 * (schurStep A).det := by
  rw [← Matrix.det_reindex_self (headTailEquiv r).symm A]
  change (toBlk A).det = _
  rw [schur_factor_blk hSym h0, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    elimBlk_det, diagBlk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one,
    Matrix.of_apply, one_mul, mul_one]

lemma schur_quad_blk {r : ℕ} {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hSym : Aᵀ = A) (h0 : A 0 0 ≠ 0) (z : Fin 1 ⊕ Fin r → ℝ) :
    z ⬝ᵥ (toBlk A *ᵥ z) =
      A 0 0 * (z (Sum.inl 0) + ∑ k : Fin r, (A k.succ 0 / A 0 0) * z (Sum.inr k)) ^ 2 +
        (z ∘ Sum.inr) ⬝ᵥ (schurStep A *ᵥ (z ∘ Sum.inr)) := by
  rw [schur_factor_blk hSym h0, dot_congr_mul]
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext x; cases x <;> rfl
  have hw : (elimBlk A)ᵀ *ᵥ z =
      Sum.elim (fun _ => z (Sum.inl 0) + ∑ k : Fin r, (A k.succ 0 / A 0 0) * z (Sum.inr k))
        (z ∘ Sum.inr) := by
    conv_lhs => rw [hz]
    rw [elimBlk, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_mulVec]
    ext x; cases x with | inl i => fin_cases i; simp [Matrix.mulVec, dotProduct] | inr _ => simp
  rw [hw, diagBlk, Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr,
    Matrix.mulVec, Matrix.zero_mulVec, add_zero, zero_add, Matrix.of_apply, Function.comp_apply]
  ring

lemma schurStep_psd {r : ℕ} {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hA : A.PosSemidef) (h0 : 0 < A 0 0) : (schurStep A).PosSemidef := by
  have hSym : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (schurStep_symm hSym)) fun y => ?_
  let z : Fin 1 ⊕ Fin r → ℝ := Sum.elim (fun _ => -(∑ k : Fin r, (A k.succ 0 / A 0 0) * y k)) y
  have hnn : 0 ≤ z ⬝ᵥ (toBlk A *ᵥ z) := by
    rw [toBlk_quad]; simpa [star_trivial] using hA.dotProduct_mulVec_nonneg (z ∘ (headTailEquiv r).symm)
  have hq := schur_quad_blk hSym h0.ne' z
  have hz0 : z (Sum.inl 0) + ∑ k : Fin r, (A k.succ 0 / A 0 0) * z (Sum.inr k) = 0 := by simp [z]
  have hzr : z ∘ Sum.inr = y := rfl
  rw [hz0, hzr] at hq; rw [star_trivial]; linarith

lemma schurStep_pd {r : ℕ} {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hA : A.PosDef) (h0 : 0 < A 0 0) : (schurStep A).PosDef := by
  have hSym : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (schurStep_symm hSym)) fun y hy => ?_
  let z : Fin 1 ⊕ Fin r → ℝ := Sum.elim (fun _ => -(∑ k : Fin r, (A k.succ 0 / A 0 0) * y k)) y
  have hv : z ∘ (headTailEquiv r).symm ≠ 0 := fun h0 => hy <| funext fun k => by
    simpa [z, headTailEquiv] using congrFun h0 k.succ
  have hpos : 0 < z ⬝ᵥ (toBlk A *ᵥ z) := by
    rw [toBlk_quad]; simpa [star_trivial] using hA.dotProduct_mulVec_pos hv
  have hq := schur_quad_blk hSym h0.ne' z
  have hz0 : z (Sum.inl 0) + ∑ k : Fin r, (A k.succ 0 / A 0 0) * z (Sum.inr k) = 0 := by simp [z]
  have hzr : z ∘ Sum.inr = y := rfl
  rw [hz0, hzr] at hq; rw [star_trivial]; linarith

lemma posSemidef_zero_pivot {r : ℕ} {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hA : A.PosSemidef) (h0 : A 0 0 = 0) (i : Fin r) : A i.succ 0 = 0 ∧ A 0 i.succ = 0 := by
  have hi0 : A 0 i.succ = A i.succ 0 :=
    sym_entry (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) i.succ 0
  have hzero : A i.succ 0 = 0 := by
    by_contra hne
    let t : ℝ := -(A i.succ i.succ + 1) / (2 * A i.succ 0)
    let v : Fin (r + 1) → ℝ := Fin.cons t (Pi.single i (1 : ℝ))
    have hq : v ⬝ᵥ (A *ᵥ v) = 2 * t * A i.succ 0 + A i.succ i.succ := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ,
        Pi.single_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h0, hi0]
      ring
    have hev : 2 * t * A i.succ 0 + A i.succ i.succ = -1 := by
      rw [show 2 * t * A i.succ 0 = t * (2 * A i.succ 0) by ring]
      dsimp [t]; rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hne)]; ring
    linarith [show 0 ≤ v ⬝ᵥ (A *ᵥ v) by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg v]
  exact ⟨hzero, hi0.trans hzero⟩

lemma posSemidef_zero_pivot_blk {r : ℕ} {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hA : A.PosSemidef) (h0 : A 0 0 = 0) : toBlk A = diagBlk 0 (subMat A) := by
  ext x y; rcases x with i | i <;> rcases y with j | j
  · fin_cases i; fin_cases j
    simp [toBlk, headTailEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, h0]
  · fin_cases i; simp [toBlk, headTailEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      (posSemidef_zero_pivot hA h0 j).2]
  · fin_cases j; simp [toBlk, headTailEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      (posSemidef_zero_pivot hA h0 i).1]
  · simp [toBlk, headTailEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, subMat]

lemma posSemidef_zero_pivot_det {r : ℕ} {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hA : A.PosSemidef) (h0 : A 0 0 = 0) : A.det = 0 := by
  rw [← Matrix.det_reindex_self (headTailEquiv r).symm A]
  change (toBlk A).det = 0
  rw [posSemidef_zero_pivot_blk hA h0, diagBlk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]
  simp

lemma subMat_psd {r : ℕ} {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hA : A.PosSemidef) :
    (subMat A).PosSemidef := by
  have hSym : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; exact sym_entry hSym i.succ j.succ)) fun y => ?_
  have hnn : 0 ≤ Fin.cons (0 : ℝ) y ⬝ᵥ (A *ᵥ Fin.cons (0 : ℝ) y) := by
    simpa [star_trivial] using hA.dotProduct_mulVec_nonneg (Fin.cons (0 : ℝ) y)
  have heq : Fin.cons (0 : ℝ) y ⬝ᵥ (A *ᵥ Fin.cons (0 : ℝ) y) = y ⬝ᵥ (subMat A *ᵥ y) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, subMat]
  rw [star_trivial]; linarith

lemma trace_diagBlk_mul {r : ℕ} (a : ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (M : Matrix (Fin 1 ⊕ Fin r) (Fin 1 ⊕ Fin r) ℝ) :
    (diagBlk a S * M).trace = a * (ofBlk M) 0 0 + (S * subMat (ofBlk M)).trace := by
  simp [diagBlk, ofBlk, subMat, headTailEquiv, Matrix.trace, Matrix.diag,
    Fintype.sum_sum_type, Matrix.mul_apply]

lemma trace_mul_schur_step {r : ℕ} {A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hSym : Aᵀ = A) (h0 : A 0 0 ≠ 0) :
    let Bt := ofBlk ((elimBlk A)ᵀ * toBlk B * elimBlk A)
    (A * B).trace = A 0 0 * Bt 0 0 + (schurStep A * subMat Bt).trace := by
  intro Bt
  calc (A * B).trace = (toBlk (A * B)).trace := (toBlk_trace _).symm
    _ = (elimBlk A * ((diagBlk (A 0 0) (schurStep A) * (elimBlk A)ᵀ) * toBlk B)).trace := by
          rw [toBlk_mul, schur_factor_blk hSym h0]; simp only [Matrix.mul_assoc]
    _ = (((diagBlk (A 0 0) (schurStep A) * (elimBlk A)ᵀ) * toBlk B) * elimBlk A).trace :=
          Matrix.trace_mul_comm _ _
    _ = (diagBlk (A 0 0) (schurStep A) * ((elimBlk A)ᵀ * toBlk B * elimBlk A)).trace := by
          simp only [Matrix.mul_assoc]
    _ = A 0 0 * Bt 0 0 + (schurStep A * subMat Bt).trace := trace_diagBlk_mul _ _ _

lemma schurStep_quad_le_subMat {r : ℕ} {B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hBs : Bᵀ = B) (hB0 : 0 < B 0 0) (y : Fin r → ℝ) :
    y ⬝ᵥ (schurStep B *ᵥ y) ≤ y ⬝ᵥ (subMat B *ᵥ y) := by
  have hsq : (∑ i : Fin r, B i.succ 0 * y i) ^ 2 =
      ∑ i : Fin r, ∑ j : Fin r, (B i.succ 0 * y i) * (B j.succ 0 * y j) := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  have hdiff : y ⬝ᵥ (subMat B *ᵥ y) - y ⬝ᵥ (schurStep B *ᵥ y) =
      (B 0 0)⁻¹ * (∑ i : Fin r, B i.succ 0 * y i) ^ 2 := by
    rw [hsq]; simp only [dotProduct, Matrix.mulVec, subMat, schurStep, Matrix.of_apply,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sym_entry hBs j.succ 0]; ring
  linarith [mul_nonneg (inv_nonneg.mpr hB0.le) (sq_nonneg (∑ i : Fin r, B i.succ 0 * y i))]

lemma posSemidef_toBlk {r : ℕ} {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hA : A.PosSemidef) :
    (toBlk A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (by
      ext x y; simpa [Matrix.transpose_apply, toBlk, Matrix.reindex_apply, Matrix.submatrix_apply]
        using sym_entry (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) _ _)) fun z => ?_
  rw [star_trivial, toBlk_quad]
  simpa [star_trivial] using hA.dotProduct_mulVec_nonneg (z ∘ (headTailEquiv r).symm)

lemma posDef_toBlk {r : ℕ} {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} (hA : A.PosDef) :
    (toBlk A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by
      ext x y; simpa [Matrix.transpose_apply, toBlk, Matrix.reindex_apply, Matrix.submatrix_apply]
        using sym_entry (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) _ _)) fun z hz => ?_
  have hv : z ∘ (headTailEquiv r).symm ≠ 0 := fun h0 => hz <| funext fun x => by
    simpa using congrFun h0 (headTailEquiv r x)
  rw [star_trivial, toBlk_quad]; simpa [star_trivial] using hA.dotProduct_mulVec_pos hv

lemma posSemidef_ofBlk {r : ℕ} {M : Matrix (Fin 1 ⊕ Fin r) (Fin 1 ⊕ Fin r) ℝ} (hM : M.PosSemidef) :
    (ofBlk M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (by
      ext i j; simpa [Matrix.transpose_apply, ofBlk, Matrix.reindex_apply, Matrix.submatrix_apply]
        using sym_entry (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) _ _)) fun v => ?_
  rw [star_trivial, ofBlk_quad]
  simpa [star_trivial] using hM.dotProduct_mulVec_nonneg (v ∘ headTailEquiv r)

lemma posDef_ofBlk {r : ℕ} {M : Matrix (Fin 1 ⊕ Fin r) (Fin 1 ⊕ Fin r) ℝ} (hM : M.PosDef) :
    (ofBlk M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by
      ext i j; simpa [Matrix.transpose_apply, ofBlk, Matrix.reindex_apply, Matrix.submatrix_apply]
        using sym_entry (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) _ _)) fun v hv => ?_
  have hz : v ∘ headTailEquiv r ≠ 0 := fun h0 => hv <| funext fun i => by
    simpa using congrFun h0 ((headTailEquiv r).symm i)
  rw [star_trivial, ofBlk_quad]; simpa [star_trivial] using hM.dotProduct_mulVec_pos hz

/-- Positive-definite determinant positivity via 1-step Schur induction (zero eigenvalues). -/
theorem posDef_det_gt_zero : ∀ {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}, A.PosDef → 0 < A.det
  | 0, _, _ => by simp
  | _ + 1, A, hA => by
    have h0 := posDef_diag_gt hA 0
    rw [schur_det_step (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) h0.ne']
    exact mul_pos h0 (posDef_det_gt_zero (schurStep_pd hA h0))

/-- A PSD matrix with strictly positive determinant is positive definite (zero eigenvalues). -/
theorem posDef_of_posSemidef_det_pos :
    ∀ {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}, A.PosSemidef → 0 < A.det → A.PosDef
  | 0, _, _, _ => Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.ext fun i _ => Fin.elim0 i))
      (fun x hx => (hx (funext fun i => Fin.elim0 i)).elim)
  | _ + 1, A, hA, hdet => by
    have hSym : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    rcases (posSemidef_diag_nn hA 0).eq_or_lt with h0eq | h0pos
    · exact absurd (posSemidef_zero_pivot_det hA h0eq.symm ▸ hdet) (lt_irrefl 0)
    · have hSdet : 0 < (schurStep A).det :=
        pos_of_mul_pos_right (schur_det_step hSym h0pos.ne' ▸ hdet) h0pos.le
      have hS := posDef_of_posSemidef_det_pos (schurStep_psd hA h0pos) hSdet
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hA.isHermitian fun v hv => ?_
      rw [star_trivial]
      let z : Fin 1 ⊕ Fin _ → ℝ := v ∘ headTailEquiv _
      have hzq : v ⬝ᵥ (A *ᵥ v) = z ⬝ᵥ (toBlk A *ᵥ z) := by
        simpa [z, Function.comp_def] using (toBlk_quad A z).symm
      rw [hzq, schur_quad_blk hSym h0pos.ne' z]
      by_cases hy : (z ∘ Sum.inr) = 0
      · have hz0 : z (Sum.inl 0) ≠ 0 := fun hz => hv <| funext fun i =>
          Fin.cases (by simpa [z, headTailEquiv] using hz)
            (fun k => by simpa [z, headTailEquiv] using congrFun hy k) i
        have hsum0 : ∑ k, (A k.succ 0 / A 0 0) * z (Sum.inr k) = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [show z (Sum.inr k) = 0 from congrFun hy k, mul_zero]
        rw [hy, hsum0, add_zero, Matrix.mulVec_zero, dotProduct_zero, add_zero]
        exact mul_pos h0pos (sq_pos_of_ne_zero hz0)
      · have hpos : 0 < (z ∘ Sum.inr) ⬝ᵥ (schurStep A *ᵥ (z ∘ Sum.inr)) := by
          simpa [star_trivial] using hS.dotProduct_mulVec_pos hy
        exact add_pos_of_nonneg_of_pos (mul_nonneg h0pos.le (sq_nonneg _)) hpos

theorem posSemidef_det_ge_zero :
    ∀ {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}, A.PosSemidef → 0 ≤ A.det
  | 0, _, _ => by simp
  | _ + 1, A, hA => by
    rcases (posSemidef_diag_nn hA 0).eq_or_lt with h0eq | h0pos
    · exact (posSemidef_zero_pivot_det hA h0eq.symm).ge
    · rw [schur_det_step (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) h0pos.ne']
      exact mul_nonneg h0pos.le (posSemidef_det_ge_zero (schurStep_psd hA h0pos))

/-- Loewner determinant monotonicity via 1-step Schur induction (zero eigenvalues). -/
theorem posDef_add_posSemidef_det_ge_schur :
    ∀ {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ}, A.PosDef → B.PosSemidef → A.det ≤ (A + B).det
  | 0, _, _, _, _ => by simp
  | _ + 1, A, B, hA, hB => by
    have hAs : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    have ha0 : 0 < A 0 0 := posDef_diag_gt hA 0
    have hSA : (schurStep A).PosDef := schurStep_pd hA ha0
    let Bt := ofBlk (elimInvBlk A * toBlk B * (elimInvBlk A)ᵀ)
    have hBt : Bt.PosSemidef := posSemidef_ofBlk (congr_psd (posSemidef_toBlk hB) (elimInvBlk A))
    have hBs : Btᵀ = Bt := Matrix.isHermitian_iff_isSymm.mp hBt.isHermitian
    let C := ofBlk (diagBlk (A 0 0) (schurStep A)) + Bt
    have hC_det : C.det = (A + B).det := by
      have hblk : toBlk C = elimInvBlk A * toBlk (A + B) * (elimInvBlk A)ᵀ := by
        have hadd : toBlk (A + B) = toBlk A + toBlk B := by ext x y; rfl
        have hcadd : toBlk C = diagBlk (A 0 0) (schurStep A) + toBlk Bt := by
          ext x y; simp [C, toBlk, ofBlk, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [hadd, Matrix.mul_add, Matrix.add_mul, schur_elim_blk hAs ha0.ne', hcadd, toBlk_ofBlk]
      have h1 : (toBlk C).det = C.det := Matrix.det_reindex_self (headTailEquiv _).symm C
      have h2 : (toBlk (A + B)).det = (A + B).det :=
        Matrix.det_reindex_self (headTailEquiv _).symm (A + B)
      rw [← h1, hblk, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, elimInvBlk_det, h2]
      ring
    have hCs : Cᵀ = C := by
      dsimp only [C]; rw [Matrix.transpose_add, hBs]; congr 1; ext i j
      refine Fin.cases ?_ (fun m => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
      · rfl
      · rfl
      · rfl
      · simp only [Matrix.transpose_apply, ofBlk, diagBlk, headTailEquiv, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.coe_fn_symm_mk, Fin.cases_succ, Matrix.fromBlocks_apply₂₂]
        exact sym_entry (schurStep_symm hAs) m l
    have hC0_eq : C 0 0 = A 0 0 + Bt 0 0 := by
      simp [C, ofBlk, diagBlk, headTailEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hb0_nn : 0 ≤ Bt 0 0 := posSemidef_diag_nn hBt 0
    have hC0_pos : 0 < C 0 0 := by linarith
    let Δ : Matrix (Fin _) (Fin _) ℝ :=
      Matrix.of fun i j => Bt i.succ j.succ - Bt i.succ 0 * Bt 0 j.succ / C 0 0
    have hSC : schurStep C = schurStep A + Δ := by
      ext i j; simp [schurStep, C, Δ, ofBlk, diagBlk, headTailEquiv, Matrix.reindex_apply,
        Matrix.submatrix_apply]; ring
    have hΔ_psd : Δ.PosSemidef := by
      rcases hb0_nn.eq_or_lt with hb0eq | hb0pos
      · rw [show Δ = subMat Bt from Matrix.ext fun i j => by
          simp [Δ, subMat, (posSemidef_zero_pivot hBt hb0eq.symm i).1]]
        exact subMat_psd hBt
      · have hΔs : Δᵀ = Δ := by
          ext i j; simp only [Matrix.transpose_apply, Δ, Matrix.of_apply,
            sym_entry hBs i.succ j.succ, sym_entry hBs 0 j.succ, sym_entry hBs i.succ 0]; ring
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (Matrix.isHermitian_iff_isSymm.mpr hΔs) fun y => ?_
        have hsq : (∑ i : Fin _, Bt i.succ 0 * y i) ^ 2 =
            ∑ i : Fin _, ∑ j : Fin _, (Bt i.succ 0 * y i) * (Bt j.succ 0 * y j) := by
          rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        have hdiff : y ⬝ᵥ (Δ *ᵥ y) - y ⬝ᵥ (schurStep Bt *ᵥ y) =
            ((Bt 0 0)⁻¹ - (C 0 0)⁻¹) * (∑ i : Fin _, Bt i.succ 0 * y i) ^ 2 := by
          rw [hsq]; simp only [dotProduct, Matrix.mulVec, Δ, schurStep, Matrix.of_apply,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun j _ => ?_
          rw [sym_entry hBs j.succ 0]; ring
        have hSnn : 0 ≤ y ⬝ᵥ (schurStep Bt *ᵥ y) := by
          simpa [star_trivial] using (schurStep_psd hBt hb0pos).dotProduct_mulVec_nonneg y
        have hinv : 0 ≤ (Bt 0 0)⁻¹ - (C 0 0)⁻¹ := sub_nonneg.mpr (inv_anti₀ hb0pos (by linarith))
        rw [star_trivial]; linarith [mul_nonneg hinv (sq_nonneg (∑ i : Fin _, Bt i.succ 0 * y i))]
    have ih := posDef_add_posSemidef_det_ge_schur hSA hΔ_psd
    rw [schur_det_step hAs ha0.ne', ← hC_det, schur_det_step hCs hC0_pos.ne', hSC]
    exact mul_le_mul (by linarith) ih (posDef_det_gt_zero hSA).le hC0_pos.le

end
end
end Paper.Library.Common.SchurLDLTAlgebra
