module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.SchurLDLTAlgebra
public import Paper.Library.Common.SchurSandwichAMGM

/-!
# Paper.Library.RatchetFlow.GrassmannAMGM.MatrixAMGMFloor — Arbitrary-Depth/Rank Matrix AM–GM Floor

Standalone Mathlib-only Lean 4 (`v4.35.0`) formalization at full finite generality
(arbitrary finite rank `r : ℕ`, zero `sorry`, zero `admit`, zero eigenvalues, zero spectral theorem,
zero square roots in the matrix Schur proofs, standard axioms only):
- `sym2_trace_mul_sq_ge_four_det`, `sym2_trace_mul_ge_two_sqrt_det`: elementary `2 × 2`
  trace-determinant inequalities.
- `posDef_trace_mul_pow_ge_det_mul_det`, `posSemidef_trace_mul_pow_ge_det_mul_det`:
  pure-polynomial arbitrary-rank floor `r^r · det A · det B ≤ (Tr(A B))^r` (zero `rpow`).
- `posSemidef_trace_mul_ge_r_det`, `posDef_trace_mul_ge_r_det`: arbitrary rank `r > 0`
  trace-determinant floor `r · (det A · det B)^(1/r) ≤ Tr(A B)`.
- `posDef_add_posSemidef_det_ge`: Loewner determinant monotonicity via 1-step Schur elimination.
- `proj_sandwich_schur_loewner_floor`: re-exported from `Paper.Library.Common.SchurSandwichAMGM`.
-/

namespace Paper.Library.RatchetFlow.GrassmannAMGM.MatrixAMGMFloor

open Matrix Paper.Library.Common.SchurLDLTAlgebra Paper.Library.Common.SchurSandwichAMGM
open scoped BigOperators Matrix

export Paper.Library.Common.SchurLDLTAlgebra
  (posDef_det_gt_zero posDef_of_posSemidef_det_pos)
export Paper.Library.Common.SchurSandwichAMGM
  (proj_sandwich_schur_loewner_floor)

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Elementary `2 × 2` Square-Root-Free Trace–Determinant Floor -/

/-- Nonnegativity of the `2 × 2` trace inner product `Tr(A B)` for symmetric PSD entries. -/
lemma sym2_trace_mul_nonneg {a00 a01 a11 b00 b01 b11 : ℝ}
    (ha00 : 0 ≤ a00) (ha11 : 0 ≤ a11) (hda : 0 ≤ a00 * a11 - a01 ^ 2)
    (hb00 : 0 ≤ b00) (hb11 : 0 ≤ b11) (hdb : 0 ≤ b00 * b11 - b01 ^ 2) :
    0 ≤ a00 * b00 + 2 * a01 * b01 + a11 * b11 := by
  have h12 : (a01 * b01) ^ 2 ≤ (a00 * b00) * (a11 * b11) := by
    calc (a01 * b01) ^ 2 = a01 ^ 2 * b01 ^ 2 := by ring
      _ ≤ (a00 * a11) * (b00 * b11) :=
          mul_le_mul (by linarith) (by linarith) (sq_nonneg _) (mul_nonneg ha00 ha11)
      _ = (a00 * b00) * (a11 * b11) := by ring
  have hsq : (-(2 * a01 * b01)) ^ 2 ≤ (a00 * b00 + a11 * b11) ^ 2 := by
    nlinarith [sq_nonneg (a00 * b00 - a11 * b11)]
  have hsum_nn : 0 ≤ a00 * b00 + a11 * b11 := by positivity
  by_contra! hneg
  nlinarith

/-- Elementary `2 × 2` square-root-free trace-determinant inequality for symmetric PSD parameters:
`4 (a00 a11 - a01²)(b00 b11 - b01²) ≤ (a00 b00 + 2 a01 b01 + a11 b11)²`. -/
theorem sym2_trace_mul_sq_ge_four_det {a00 a01 a11 b00 b01 b11 : ℝ}
    (ha00 : 0 ≤ a00) (_ha11 : 0 ≤ a11) (hda : 0 ≤ a00 * a11 - a01 ^ 2)
    (hb00 : 0 ≤ b00) (_hb11 : 0 ≤ b11) (hdb : 0 ≤ b00 * b11 - b01 ^ 2) :
    4 * (a00 * a11 - a01 ^ 2) * (b00 * b11 - b01 ^ 2) ≤
      (a00 * b00 + 2 * a01 * b01 + a11 * b11) ^ 2 := by
  rcases ha00.eq_or_lt with rfl | ha00_pos
  · have ha01 : a01 = 0 := by nlinarith
    simp [ha01]; positivity
  rcases hb00.eq_or_lt with rfl | hb00_pos
  · have hb01 : b01 = 0 := by nlinarith
    simp [hb01]; positivity
  set p : ℝ := a00 * b00
  set q : ℝ := a01 * b01
  set da : ℝ := a00 * a11 - a01 ^ 2
  set db : ℝ := b00 * b11 - b01 ^ 2
  set T : ℝ := a00 * b00 + 2 * a01 * b01 + a11 * b11
  set X : ℝ := (p + q) ^ 2 + da * db
  set Y : ℝ := da * b01 ^ 2 + db * a01 ^ 2
  have hp_pos : 0 < p := mul_pos ha00_pos hb00_pos
  have hpT : p * T = X + Y := by dsimp [p, q, da, db, T, X, Y]; ring
  have hX_sq : 4 * (p + q) ^ 2 * (da * db) ≤ X ^ 2 := by
    have := sq_nonneg ((p + q) ^ 2 - da * db)
    dsimp [X]
    linarith
  have hY_sq : 4 * q ^ 2 * (da * db) ≤ Y ^ 2 := by
    have := sq_nonneg (da * b01 ^ 2 - db * a01 ^ 2)
    have hq : 4 * q ^ 2 * (da * db) = 4 * (da * b01 ^ 2) * (db * a01 ^ 2) := by dsimp [q]; ring
    dsimp [Y]; linarith
  have hXY_sq : (4 * (p + q) * q * (da * db)) ^ 2 ≤ (X * Y) ^ 2 := by
    calc (4 * (p + q) * q * (da * db)) ^ 2
        = (4 * (p + q) ^ 2 * (da * db)) * (4 * q ^ 2 * (da * db)) := by ring
      _ ≤ X ^ 2 * Y ^ 2 := mul_le_mul hX_sq hY_sq (by positivity) (by positivity)
      _ = (X * Y) ^ 2 := by ring
  have hXY_cross : -(4 * (p + q) * q * (da * db)) ≤ X * Y := by
    have hnn : 0 ≤ X * Y := mul_nonneg (by positivity) (by positivity)
    by_contra! hlt; nlinarith
  have hp_sq_ineq : p ^ 2 * (4 * da * db) ≤ p ^ 2 * T ^ 2 := by
    have hid : (p * T) ^ 2 - p ^ 2 * (4 * da * db) =
        (X ^ 2 - 4 * (p + q) ^ 2 * (da * db)) + (Y ^ 2 - 4 * q ^ 2 * (da * db)) +
          2 * (X * Y + 4 * (p + q) * q * (da * db)) := by rw [hpT]; ring
    nlinarith
  simpa [da, db, T, mul_assoc] using le_of_mul_le_mul_left hp_sq_ineq (pow_pos hp_pos 2)

/-- Square-root corollary of `sym2_trace_mul_sq_ge_four_det`: `2 √(det A · det B) ≤ Tr(A B)`. -/
theorem sym2_trace_mul_ge_two_sqrt_det {a00 a01 a11 b00 b01 b11 : ℝ}
    (ha00 : 0 ≤ a00) (ha11 : 0 ≤ a11) (hda : 0 ≤ a00 * a11 - a01 ^ 2)
    (hb00 : 0 ≤ b00) (hb11 : 0 ≤ b11) (hdb : 0 ≤ b00 * b11 - b01 ^ 2) :
    2 * Real.sqrt ((a00 * a11 - a01 ^ 2) * (b00 * b11 - b01 ^ 2)) ≤
      a00 * b00 + 2 * a01 * b01 + a11 * b11 := by
  have htr := sym2_trace_mul_nonneg ha00 ha11 hda hb00 hb11 hdb
  have hsq : (2 * Real.sqrt ((a00 * a11 - a01 ^ 2) * (b00 * b11 - b01 ^ 2))) ^ 2 ≤
      (a00 * b00 + 2 * a01 * b01 + a11 * b11) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hda hdb)]
    linarith [sym2_trace_mul_sq_ge_four_det ha00 ha11 hda hb00 hb11 hdb]
  nlinarith [Real.sqrt_nonneg ((a00 * a11 - a01 ^ 2) * (b00 * b11 - b01 ^ 2))]

/-! ## Section 2 — Pure-Polynomial Trace–Determinant Induction (`LDLᵀ` Heights) -/

private lemma trace_mul_subMat_ge_schurStep {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ}
    {B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hS : S.PosSemidef) (hBs : Bᵀ = B) (hB0 : 0 < B 0 0) :
    (S * schurStep B).trace ≤ (S * subMat B).trace := by
  let w : Fin r → ℝ := fun i => B i.succ 0
  have hdiff : (S * subMat B).trace - (S * schurStep B).trace =
      (B 0 0)⁻¹ * (w ⬝ᵥ (S *ᵥ w)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, subMat, schurStep, Matrix.of_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun _ _ => ?_
    dsimp [w]; rw [sym_entry hBs i.succ 0]; ring
  have hnn : 0 ≤ (B 0 0)⁻¹ * (w ⬝ᵥ (S *ᵥ w)) :=
    mul_nonneg (inv_nonneg.mpr hB0.le) (by simpa [star_trivial] using hS.dotProduct_mulVec_nonneg w)
  linarith

private theorem posSemidef_trace_mul_nn :
    ∀ {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ}, A.PosSemidef → B.PosSemidef → 0 ≤ (A * B).trace
  | 0, _, _, _, _ => by simp
  | _ + 1, A, B, hA, hB => by
    have hSym : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    rcases (posSemidef_diag_nn hA 0).eq_or_lt with h0eq | h0pos
    · have htr : (A * B).trace = (subMat A * subMat B).trace := by
        rw [← toBlk_trace, toBlk_mul, posSemidef_zero_pivot_blk hA h0eq.symm, trace_diagBlk_mul,
          ofBlk_toBlk, zero_mul, zero_add]
      rw [htr]; exact posSemidef_trace_mul_nn (subMat_psd hA) (subMat_psd hB)
    · let Bt := ofBlk ((elimBlk A)ᵀ * toBlk B * elimBlk A)
      have hBt : Bt.PosSemidef := posSemidef_ofBlk <| by
        simpa [Matrix.transpose_transpose] using congr_psd (posSemidef_toBlk hB) (elimBlk A)ᵀ
      rw [trace_mul_schur_step hSym h0pos.ne']
      exact add_nonneg (mul_nonneg h0pos.le (posSemidef_diag_nn hBt 0))
        (posSemidef_trace_mul_nn (schurStep_psd hA h0pos) (subMat_psd hBt))

private theorem schur_heights_pd :
    ∀ {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ}, A.PosDef → B.PosDef →
      ∃ s : Fin r → ℝ, (∀ k : Fin r, 0 < s k) ∧
        ∏ k : Fin r, s k = A.det * B.det ∧ ∑ k : Fin r, s k ≤ (A * B).trace
  | 0, _, _, _, _ => ⟨Fin.elim0, fun k => Fin.elim0 k, by simp, by simp⟩
  | _ + 1, A, B, hA, hB => by
    have hSym : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    have ha0 : 0 < A 0 0 := posDef_diag_gt hA 0
    have hSA : (schurStep A).PosDef := schurStep_pd hA ha0
    have hETdet : (elimBlk A)ᵀ.det = 1 := by rw [Matrix.det_transpose, elimBlk_det]
    let M := (elimBlk A)ᵀ * toBlk B * elimBlk A
    let Bt := ofBlk M
    have hBt : Bt.PosDef := posDef_ofBlk <| by
      have hpd := congr_pd (posDef_toBlk hB) (M := (elimBlk A)ᵀ) (by rw [hETdet]; exact one_ne_zero)
      simpa [M, Matrix.transpose_transpose] using hpd
    have hBt_det : Bt.det = B.det := by
      have h1 : Bt.det = M.det := Matrix.det_reindex_self (headTailEquiv _) M
      have h2 : (toBlk B).det = B.det := Matrix.det_reindex_self (headTailEquiv _).symm B
      rw [h1]; dsimp only [M]
      rw [Matrix.det_mul, Matrix.det_mul, hETdet, elimBlk_det, h2, one_mul, mul_one]
    have hBt_sym : Btᵀ = Bt := Matrix.isHermitian_iff_isSymm.mp hBt.isHermitian
    have hb0 : 0 < Bt 0 0 := posDef_diag_gt hBt 0
    have hSBt : (schurStep Bt).PosDef := schurStep_pd hBt hb0
    have htr_eq := trace_mul_schur_step (B := B) hSym ha0.ne'
    have htr_ge := trace_mul_subMat_ge_schurStep hSA.posSemidef hBt_sym hb0
    obtain ⟨s', hs'_pos, hs'_prod, hs'_sum⟩ := schur_heights_pd hSA hSBt
    refine ⟨Fin.cons (A 0 0 * Bt 0 0) s', Fin.cases (mul_pos ha0 hb0) hs'_pos, ?_, ?_⟩
    · rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
      rw [hs'_prod, ← hBt_det, schur_det_step hSym ha0.ne', schur_det_step hBt_sym hb0.ne']; ring
    · rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; linarith

/-- Pure-polynomial `PosDef` trace-determinant floor `r^r · det A · det B ≤ (Tr(A B))^r`
via rational `LDLᵀ` Schur heights and Bernoulli polynomial AM–GM (zero `rpow`, zero eigenvalues). -/
theorem posDef_trace_mul_pow_ge_det_mul_det {r : ℕ}
    {A B : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (r : ℝ) ^ r * (A.det * B.det) ≤ (A * B).trace ^ r := by
  obtain ⟨s, hs_pos, hs_prod, hs_sum⟩ := schur_heights_pd hA hB
  have hamgm := poly_amgm_fin s fun k => (hs_pos k).le
  rw [hs_prod] at hamgm
  exact hamgm.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => (hs_pos k).le) hs_sum r)

/-- Pure-polynomial `PosSemidef` trace-determinant floor `r^r · det A · det B ≤ (Tr(A B))^r`. -/
theorem posSemidef_trace_mul_pow_ge_det_mul_det {r : ℕ}
    {A B : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (r : ℝ) ^ r * (A.det * B.det) ≤ (A * B).trace ^ r := by
  rcases (posSemidef_det_ge_zero hA).eq_or_lt with hA0 | hApos
  · rw [← hA0, zero_mul, mul_zero]; exact pow_nonneg (posSemidef_trace_mul_nn hA hB) r
  rcases (posSemidef_det_ge_zero hB).eq_or_lt with hB0 | hBpos
  · rw [← hB0, mul_zero, mul_zero]; exact pow_nonneg (posSemidef_trace_mul_nn hA hB) r
  exact posDef_trace_mul_pow_ge_det_mul_det (posDef_of_posSemidef_det_pos hA hApos)
    (posDef_of_posSemidef_det_pos hB hBpos)

/-- Positive-definite arbitrary-rank trace-determinant floor `r · (det A · det B)^(1/r) ≤ Tr(A B)`. -/
theorem posDef_trace_mul_ge_r_det {r : ℕ} (hr : 0 < r)
    {A B : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (r : ℝ) * (A.det * B.det) ^ ((1 : ℝ) / (r : ℝ)) ≤ (A * B).trace := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hprod_nn : 0 ≤ A.det * B.det :=
    mul_nonneg (posDef_det_gt_zero hA).le (posDef_det_gt_zero hB).le
  have htr_nn : 0 ≤ (A * B).trace := posSemidef_trace_mul_nn hA.posSemidef hB.posSemidef
  have hpow := posDef_trace_mul_pow_ge_det_mul_det hA hB
  have hroot := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hr_pos.le r) hprod_nn) hpow
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (r : ℝ))
  rw [Real.mul_rpow (pow_nonneg hr_pos.le r) hprod_nn,
    ← Real.rpow_natCast (r : ℝ) r, ← Real.rpow_mul hr_pos.le,
    ← Real.rpow_natCast (A * B).trace r, ← Real.rpow_mul htr_nn,
    mul_one_div_cancel hr_pos.ne', Real.rpow_one, Real.rpow_one] at hroot
  exact hroot

/-- General `r × r` PSD trace-determinant floor `r · (det A · det B)^(1/r) ≤ Tr(A B)`. -/
theorem posSemidef_trace_mul_ge_r_det {r : ℕ} (hr : 0 < r)
    {A B : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (r : ℝ) * (A.det * B.det) ^ ((1 : ℝ) / (r : ℝ)) ≤ (A * B).trace := by
  have hne : (1 : ℝ) / (r : ℝ) ≠ 0 := div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hr.ne')
  rcases (posSemidef_det_ge_zero hA).eq_or_lt with hA0 | hApos
  · rw [← hA0, zero_mul, Real.zero_rpow hne, mul_zero]; exact posSemidef_trace_mul_nn hA hB
  rcases (posSemidef_det_ge_zero hB).eq_or_lt with hB0 | hBpos
  · rw [← hB0, mul_zero, Real.zero_rpow hne, mul_zero]; exact posSemidef_trace_mul_nn hA hB
  exact posDef_trace_mul_ge_r_det hr (posDef_of_posSemidef_det_pos hA hApos)
    (posDef_of_posSemidef_det_pos hB hBpos)

lemma posSemidef_transpose_mul_self {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) : (Aᵀ * A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  · have h : star x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((A *ᵥ x) i)

lemma posDef_transpose_mul_self {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (hA : Function.Injective A.mulVec) : (Aᵀ * A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (posSemidef_transpose_mul_self A).isHermitian fun x hx => ?_
  have hAx : A *ᵥ x ≠ 0 := fun h => hx (hA (h.trans (Matrix.mulVec_zero A).symm))
  have h : star x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = ∑ i : Fin m, (A *ᵥ x) i ^ 2 := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  rw [h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hAx
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- Loewner determinant monotonicity: for `A` positive definite and `B` PSD, `det A ≤ det (A + B)`. -/
theorem posDef_add_posSemidef_det_ge {r : ℕ}
    {A B : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    A.det ≤ (A + B).det :=
  posDef_add_posSemidef_det_ge_schur hA hB

end
end
end Paper.Library.RatchetFlow.GrassmannAMGM.MatrixAMGMFloor
