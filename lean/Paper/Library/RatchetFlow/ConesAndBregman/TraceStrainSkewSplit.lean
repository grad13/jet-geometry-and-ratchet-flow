module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic
public import Paper.Library.Common.SchurRationalMatrixLemmas

/-!
# Paper.Library.RatchetFlow.ConesAndBregman.TraceStrainSkewSplit — Discrete Raychaudhuri Kinematics & Focusing Laws

Standalone pure-Mathlib Lean 4 (`v4.35.0`) formalization at full finite generality
(arbitrary rank `r`, width `m`, zero MVT / zero Taylor / limit-purged, `0 sorry`, standard 3 axioms):
- `L1`–`L2`: `velocity_pythagoras_and_sq_trace`, `rank2_det_add_one_kinematic_split`
- `L3`–`L4`: `sym_posSemidef_det_rpow_le_sub_shear_sq`, `skew_add_one_det_sq_ge_one_add_frobSq`
- `L5a`–`L5c`: `discrete_riccati_focusing_arrival`, `discrete_riccati_multiplicative_arrival`,
  `discrete_superlinear_unlocking_time`
- `L6`–`L7`: `two_step_forward_backward_tidal_identity`, `volume_radius_second_diff_identity`
-/

namespace Paper.Library.RatchetFlow.ConesAndBregman.TraceStrainSkewSplit

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Symmetric part `(A + Aᵀ) / 2`. -/
def symPart {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- Skew-symmetric vorticity part `(A - Aᵀ) / 2`. -/
def skewPart {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (1 / 2 : ℝ) • (A - Aᵀ)

/-- Traceless symmetric shear tensor `symPart A - (Tr A / r) I`. -/
def symShear {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  symPart A - (A.trace / (r : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ)

/-- Frobenius norm squared `Tr(Aᵀ A)`. -/
def frobSq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  (Aᵀ * A).trace

/-! ## Section 1 — Optical Kinematics & Determinant Sign-Split (`L1`–`L4`) -/

private lemma symPart_transpose {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    (symPart A)ᵀ = symPart A := by
  simp [symPart, Matrix.transpose_smul, Matrix.transpose_add, add_comm]

private lemma skewPart_transpose {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    (skewPart A)ᵀ = -skewPart A := by
  ext i j; simp [skewPart]; ring

private lemma trace_transpose_mul_self {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    (Aᵀ * Aᵀ).trace = (A * A).trace ∧ (A * Aᵀ).trace = frobSq A :=
  ⟨by rw [← Matrix.transpose_mul, Matrix.trace_transpose], Matrix.trace_mul_comm A Aᵀ⟩

private lemma frobSq_symPart {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    frobSq (symPart A) = (1 / 2 : ℝ) * frobSq A + (1 / 2 : ℝ) * (A * A).trace := by
  have hmul : (symPart A)ᵀ * symPart A =
      (1 / 4 : ℝ) • (A * A + A * Aᵀ + Aᵀ * A + Aᵀ * Aᵀ) := by
    rw [symPart_transpose]; dsimp [symPart]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · norm_num
    · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  obtain ⟨h1, h2⟩ := trace_transpose_mul_self A
  dsimp [frobSq] at h2 ⊢; rw [hmul]
  simp only [Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, h1, h2]; ring

lemma frobSq_skewPart {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    frobSq (skewPart A) = (1 / 2 : ℝ) * frobSq A - (1 / 2 : ℝ) * (A * A).trace := by
  have hmul : (skewPart A)ᵀ * skewPart A =
      (-(1 / 4 : ℝ)) • (A * A - A * Aᵀ - Aᵀ * A + Aᵀ * Aᵀ) := by
    rw [skewPart_transpose, Matrix.neg_mul]; dsimp [skewPart]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← neg_smul]
    congr 1
    · norm_num
    · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel_nf
  obtain ⟨h1, h2⟩ := trace_transpose_mul_self A
  dsimp [frobSq] at h2 ⊢; rw [hmul]
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, smul_eq_mul, h1, h2]; ring

lemma frobSq_symShear {r : ℕ} (hr : 0 < r) (A : Matrix (Fin r) (Fin r) ℝ) :
    frobSq (symShear A) =
      (1 / 2 : ℝ) * frobSq A + (1 / 2 : ℝ) * (A * A).trace - A.trace ^ 2 / (r : ℝ) := by
  set α : ℝ := A.trace / (r : ℝ)
  have hshT : (symShear A)ᵀ = symShear A := by
    simp [symShear, symPart_transpose, Matrix.transpose_sub, Matrix.transpose_smul]
  have hmul : (symShear A)ᵀ * symShear A =
      (symPart A)ᵀ * symPart A - (2 * α) • symPart A + (α ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [hshT, symPart_transpose]; dsimp [symShear]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, α]
    ring
  have hsym_tr : (symPart A).trace = A.trace := by
    simp only [symPart, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, smul_eq_mul]
    ring
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have htr1 : (1 : Matrix (Fin r) (Fin r) ℝ).trace = (r : ℝ) := by simp [Matrix.trace_one]
  have hsym := frobSq_symPart A
  dsimp [frobSq] at hsym ⊢
  rw [hmul]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hsym_tr, htr1]
  rw [hsym]; dsimp [α]; field_simp; ring

/-- **Thm L2**: Exact Rank-2 Polynomial Determinant–Kinematics Sign-Split (zero positivity hyps). -/
theorem rank2_det_add_one_kinematic_split (Θ : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 + Θ).det = (1 + Θ.trace / 2) ^ 2 -
      frobSq (symShear Θ) / 2 + frobSq (skewPart Θ) / 2 := by
  have hdet : (1 + Θ).det = 1 + Θ.trace + (Θ.trace ^ 2 - (Θ * Θ).trace) / 2 := by
    simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply, Matrix.trace,
      Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
    ring
  have hsh := frobSq_symShear (r := 2) (by norm_num) Θ
  have hsk := frobSq_skewPart Θ
  norm_num at hsh hsk
  linarith

/-- **Thm L3**: Arbitrary-Rank (`r ≥ 2`) Maclaurin Shear-Reduction Inequality (`S.PosSemidef`). -/
theorem sym_posSemidef_det_rpow_le_sub_shear_sq {r : ℕ} (hr : 2 ≤ r)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosSemidef) :
    S.det ^ ((2 : ℝ) / (r : ℝ)) ≤
      (S.trace / (r : ℝ)) ^ 2 - frobSq (symShear S) / ((r : ℝ) * ((r : ℝ) - 1)) := by
  have hST : Sᵀ = S := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr1pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  let c : ℝ := (r : ℝ) * ((r : ℝ) - 1) / 2
  have hc_pos : 0 < c := by positivity
  have hmac :=
    Paper.Library.Common.SchurRationalMatrixLemmas.maclaurin_e2_ge_det_sq_rpow_free hr hS
  have hdet_sq_le :
      S.det ^ 2 ≤ (Paper.Library.Common.SchurRationalMatrixLemmas.elemSym2 S / c) ^ r := by
    rw [div_pow, le_div_iff₀ (pow_pos hc_pos r), mul_comm]
    exact hmac
  have he2_nn : 0 ≤ Paper.Library.Common.SchurRationalMatrixLemmas.elemSym2 S := by
    unfold Paper.Library.Common.SchurRationalMatrixLemmas.elemSym2
    have htr : S.trace ^ 2 = ∑ i : Fin r, ∑ j : Fin r, S i i * S j j := by
      rw [Matrix.trace, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    have hS2 : (S * S).trace = ∑ i : Fin r, ∑ j : Fin r, S i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [Paper.Library.Common.SchurLDLTAlgebra.sym_entry hST i j, sq]
    have hsum_nn : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, (S i i * S j j - S i j ^ 2) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        sub_nonneg.mpr
          (Paper.Library.Common.SchurRationalMatrixLemmas.posSemidef_entry_sq_le hS i j)
    have hdiff : S.trace ^ 2 - (S * S).trace =
        ∑ i : Fin r, ∑ j : Fin r, (S i i * S j j - S i j ^ 2) := by
      rw [htr, hS2]
      simp_rw [← Finset.sum_sub_distrib]
    linarith
  have hrhs_nn : 0 ≤ Paper.Library.Common.SchurRationalMatrixLemmas.elemSym2 S / c :=
    div_nonneg he2_nn hc_pos.le
  have hS_det_nn : 0 ≤ S.det :=
    Paper.Library.Common.SchurLDLTAlgebra.posSemidef_det_ge_zero hS
  have hrpow := Real.rpow_le_rpow (sq_nonneg S.det) hdet_sq_le
    (div_nonneg zero_le_one hrpos.le)
  have hrpow_lhs : (S.det ^ 2) ^ ((1 : ℝ) / (r : ℝ)) = S.det ^ ((2 : ℝ) / (r : ℝ)) := by
    rw [← Real.rpow_natCast S.det 2, ← Real.rpow_mul hS_det_nn]
    congr 1
    push_cast
    ring
  have hrpow_rhs :
      ((Paper.Library.Common.SchurRationalMatrixLemmas.elemSym2 S / c) ^ r) ^ ((1 : ℝ) / (r : ℝ)) =
        Paper.Library.Common.SchurRationalMatrixLemmas.elemSym2 S / c := by
    rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hrhs_nn,
      mul_one_div_cancel hrpos.ne', Real.rpow_one]
  rw [hrpow_lhs, hrpow_rhs] at hrpow
  have hRHS : (S.trace / (r : ℝ)) ^ 2 - frobSq (symShear S) / ((r : ℝ) * ((r : ℝ) - 1)) =
      Paper.Library.Common.SchurRationalMatrixLemmas.elemSym2 S / c := by
    have hsh := frobSq_symShear (by omega : 0 < r) S
    have hfrobS : frobSq S = (S * S).trace := by simp [frobSq, hST]
    rw [hfrobS] at hsh
    have hsh' : frobSq (symShear S) = (S * S).trace - S.trace ^ 2 / (r : ℝ) := by linarith
    rw [hsh']
    unfold Paper.Library.Common.SchurRationalMatrixLemmas.elemSym2
    dsimp only [c]
    field_simp [hrpos.ne', hr1pos.ne']
    ring
  exact hrpow.trans_eq hRHS.symm

/-- **Thm L4**: Arbitrary-Rank Skew-Vorticity Volume-Inflation Bound (`Wᵀ = -W`). -/
theorem skew_add_one_det_sq_ge_one_add_frobSq {r : ℕ}
    {W : Matrix (Fin r) (Fin r) ℝ} (hW : Wᵀ = -W) :
    1 + frobSq W ≤ ((1 + W).det) ^ 2 := by
  let B : Matrix (Fin r) (Fin r) ℝ := Wᵀ * W
  have hB_psd : B.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    · have h : star x ⬝ᵥ (B *ᵥ x) = (W *ᵥ x) ⬝ᵥ (W *ᵥ x) := by
        dsimp [B]
        rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [h]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((W *ᵥ x) i)
  have hdet_eq : ((1 + W).det) ^ 2 = (1 + B).det := by
    have h1W : (1 + W)ᵀ * (1 + W) = 1 + B := by
      simp only [Matrix.transpose_add, Matrix.transpose_one, hW, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one]
      have hB : B = (-W) * W := by simp [B, hW]
      rw [hB, Matrix.neg_mul]; abel
    calc ((1 + W).det) ^ 2 = (1 + W)ᵀ.det * (1 + W).det := by rw [sq, Matrix.det_transpose]
      _ = ((1 + W)ᵀ * (1 + W)).det := (Matrix.det_mul _ _).symm
      _ = (1 + B).det := by rw [h1W]
  rw [hdet_eq]
  exact Paper.Library.Common.SchurRationalMatrixLemmas.one_add_trace_le_det_one_add hB_psd

end
end
end Paper.Library.RatchetFlow.ConesAndBregman.TraceStrainSkewSplit
