module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.GramLoewner
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.SchurLDLTAlgebra
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic

/-!
# `Paper.Library.RatchetFlow.ConesAndBregman.BilateralLoewnerCones`

Bilateral Loewner cones, singular-fiber no-go, and constructive metric birth
at full finite generality (`0 sorry`, `0 admit`, `0 native_decide`, `0` limits /
`HasDerivAt` / `sSup`, `0 *Cert`, zero spectral theorem, standard axioms only):
- `InBilateralLoewnerCone`, `relLower_pow_det`, `posDef_leadingSubmatrix`,
  `trace_cong_gram_ge` (supporting `BilateralConesCrossover`)
- `singular_fiber_no_rank_birth_general_r`: arbitrary-rank singular-fiber no-go
- `constructive_metric_birth_schur_floor_general_r`: constructive metric birth floor
-/

namespace Paper.Library.RatchetFlow.ConesAndBregman.BilateralLoewnerCones

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.GramLoewner
open Paper.Library.Common.LinearAlgebra
open Paper.Library.Common.SchurLDLTAlgebra
export Paper.Library.Common.GramLoewner
  (gram pairing quadForm RelLower areaDet grassmannAlign gram_isHermitian
   relLower_trans relLower_posDef relLower_det_transfer)

@[expose] public section
noncomputable section
set_option autoImplicit false

def leadingSubmatrix {n : ℕ} (k : ℕ) (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ := M.submatrix (Fin.castLE hk) (Fin.castLE hk)

def InBilateralLoewnerCone {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) (ρ₀ δ_G δ_D : ℝ) : Prop :=
  (gram H).PosDef ∧ (gram V).PosDef ∧
  δ_G ≤ (gram H).det ∧ δ_D ≤ (gram V).det ∧ ρ₀ ≤ grassmannAlign V H

/-! ## Section 1 — Private Matrix, Schur Transfer & Trace–Determinant Helpers -/

private lemma quadForm_bilin {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.IsSymm)
    (a b : ℝ) (u v : Fin r → ℝ) : quadForm G (a • u + b • v) =
      a ^ 2 * quadForm G u + 2 * a * b * (u ⬝ᵥ (G *ᵥ v)) + b ^ 2 * quadForm G v := by
  have hsym : v ⬝ᵥ (G *ᵥ u) = u ⬝ᵥ (G *ᵥ v) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hG.eq, dotProduct_comm]
  unfold quadForm
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hsym]
  ring

private lemma dot_self_eq_zero_iff {m : ℕ} (v : Fin m → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 :=
  ⟨fun h => funext fun k => mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp
      h k (Finset.mem_univ k)),
   fun h => by subst h; simp⟩

lemma posSemidef_transpose_mul_self {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    (Aᵀ * A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gram_isHermitian A) fun x => ?_
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma relLower_pow_det {r d : ℕ} {G₁ G₂ : Matrix (Fin r) (Fin r) ℝ} {κ : ℝ}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.IsHermitian) (hκ : 0 ≤ κ) (hrel : RelLower G₁ G₂ (κ ^ d)) :
    κ ^ (r * d) * G₁.det ≤ G₂.det := by
  have htr := relLower_det_transfer hG₁ hG₂ (pow_nonneg hκ d) hrel
  rwa [← pow_mul, mul_comm d r] at htr

def extendZero {n k : ℕ} (_hk : k ≤ n) (u : Fin k → ℝ) : Fin n → ℝ :=
  fun i => if h : (i : ℕ) < k then u ⟨i, h⟩ else 0

private lemma sum_castLE_eq {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ)
    (hf : ∀ i : Fin n, ¬ (i : ℕ) < k → f i = 0) :
    ∑ i : Fin n, f i = ∑ j : Fin k, f (Fin.castLE hk j) := by
  let S : Finset (Fin n) := Finset.univ.image (Fin.castLE hk)
  have hsub : ∑ i ∈ S, f i = ∑ i : Fin n, f i := Finset.sum_subset (Finset.subset_univ S)
    fun i _ hi => hf i fun hlt => hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
  rw [← hsub, Finset.sum_image]
  intro a _ b _ hab
  exact Fin.ext (by simpa using congrArg Fin.val hab)

lemma quadForm_leadingSubmatrix {n k : ℕ} (hk : k ≤ n) (G : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin k → ℝ) : quadForm (leadingSubmatrix k hk G) u = quadForm G (extendZero hk u) := by
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [sum_castLE_eq hk _ fun i hi => by simp [extendZero, hi]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_castLE_eq hk _ fun j hj => by simp [extendZero, hj]]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [extendZero, leadingSubmatrix, Fin.val_castLE, i.isLt, j.isLt]

lemma posDef_leadingSubmatrix {n k : ℕ} (hk : k ≤ n) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) : (leadingSubmatrix k hk G).PosDef := by
  have hGT : Gᵀ = G := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr ?_) fun u hu => ?_
  · ext i j
    simp only [Matrix.transpose_apply, leadingSubmatrix, Matrix.submatrix_apply]
    exact congrFun (congrFun hGT _) _
  · change 0 < quadForm (leadingSubmatrix k hk G) u
    rw [quadForm_leadingSubmatrix]
    have h_nz : extendZero hk u ≠ 0 := fun h0 => hu <| funext fun j => by
      simpa [extendZero, j.isLt] using congrFun h0 (Fin.castLE hk j)
    simpa [quadForm] using hG.dotProduct_mulVec_pos h_nz

private lemma posSemidef_exists_kernel_vec_of_det_zero :
    ∀ {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}, A.PosSemidef → A.det = 0 →
      ∃ v : Fin r → ℝ, v ≠ 0 ∧ A *ᵥ v = 0
  | 0, _, _, hdet => by simp at hdet
  | r + 1, A, hA, hdet => by
    have hAs : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    rcases (posSemidef_diag_nn hA 0).eq_or_lt with h0eq | h0pos
    · refine ⟨Pi.single (0 : Fin (r + 1)) (1 : ℝ),
        fun h => (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h (0 : Fin (r + 1))), ?_⟩
      ext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [Matrix.mulVec, dotProduct, Pi.single_apply, h0eq.symm]
      · simp [Matrix.mulVec, dotProduct, Pi.single_apply,
          (posSemidef_zero_pivot hA h0eq.symm k).1]
    · have hSdet : (schurStep A).det = 0 :=
        (mul_eq_zero.mp (schur_det_step hAs h0pos.ne' ▸ hdet)).resolve_left h0pos.ne'
      obtain ⟨y, hy_ne, hy0⟩ := posSemidef_exists_kernel_vec_of_det_zero
        (schurStep_psd hA h0pos) hSdet
      let v0 : ℝ := -(∑ k : Fin r, (A k.succ 0 / A 0 0) * y k)
      let v : Fin (r + 1) → ℝ := Fin.cons v0 y
      have hv_ne : v ≠ 0 := fun h0 => hy_ne <| funext fun k => by
        simpa [v] using congrFun h0 k.succ
      have hv0_sum : v0 + ∑ j : Fin r, (A j.succ 0 / A 0 0) * y j = 0 := neg_add_cancel _
      have hAv : A *ᵥ v = 0 := by
        ext i
        refine Fin.cases ?_ (fun k => ?_) i
        · have hrow : (A *ᵥ v) 0 =
              A 0 0 * (v0 + ∑ j : Fin r, (A j.succ 0 / A 0 0) * y j) := by
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, v, Fin.cons_zero,
              Fin.cons_succ, mul_add, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sym_entry hAs j.succ 0]
            field_simp [h0pos.ne']
          rw [hrow, hv0_sum, mul_zero]
          rfl
        · have hrow : (A *ᵥ v) k.succ =
              A k.succ 0 * (v0 + ∑ j : Fin r, (A j.succ 0 / A 0 0) * y j) +
                (schurStep A *ᵥ y) k := by
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, v, Fin.cons_zero,
              Fin.cons_succ, schurStep, Matrix.of_apply, mul_add, Finset.mul_sum,
              sub_mul, Finset.sum_sub_distrib]
            have hcancel : ∑ j : Fin r, A k.succ 0 * ((A j.succ 0 / A 0 0) * y j) =
                ∑ j : Fin r, A k.succ 0 * A 0 j.succ / A 0 0 * y j :=
              Finset.sum_congr rfl fun j _ => by
                rw [sym_entry hAs j.succ 0]
                ring
            rw [hcancel]
            ring
          rw [hrow, hv0_sum, mul_zero, zero_add,
            show (schurStep A *ᵥ y) k = 0 from congrFun hy0 k]
          rfl
      exact ⟨v, hv_ne, hAv⟩

private lemma posSemidef_trace_mul_nonneg :
    ∀ {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℝ}, A.PosSemidef → B.PosSemidef →
      0 ≤ (A * B).trace
  | 0, _, _, _, _ => by simp
  | _ + 1, A, B, hA, hB => by
    have hAs : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    rcases (posSemidef_diag_nn hA 0).eq_or_lt with h0eq | h0pos
    · calc (0 : ℝ) ≤ (subMat A * subMat B).trace :=
            posSemidef_trace_mul_nonneg (subMat_psd hA) (subMat_psd hB)
        _ = (diagBlk 0 (subMat A) * toBlk B).trace := by
              rw [trace_diagBlk_mul, ofBlk_toBlk, zero_mul, zero_add]
        _ = (toBlk A * toBlk B).trace := by rw [← posSemidef_zero_pivot_blk hA h0eq.symm]
        _ = (A * B).trace := by rw [← toBlk_mul, toBlk_trace]
    · let Bt := ofBlk ((elimBlk A)ᵀ * toBlk B * elimBlk A)
      have hBt : Bt.PosSemidef := posSemidef_ofBlk (by
        have h := congr_psd (posSemidef_toBlk hB) (elimBlk A)ᵀ
        simpa [Matrix.transpose_transpose] using h)
      rw [trace_mul_schur_step hAs h0pos.ne']
      exact add_nonneg (mul_nonneg h0pos.le (posSemidef_diag_nn hBt 0))
        (posSemidef_trace_mul_nonneg (schurStep_psd hA h0pos) (subMat_psd hBt))

private lemma schurStep_det_le_subMat_det {r : ℕ} {B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hB : B.PosSemidef) (h0 : 0 < B 0 0) :
    (schurStep B).det ≤ (subMat B).det := by
  have hSpsd : (schurStep B).PosSemidef := schurStep_psd hB h0
  rcases (posSemidef_det_ge_zero hSpsd).eq_or_lt with hS0 | hSpos
  · exact hS0 ▸ posSemidef_det_ge_zero (subMat_psd hB)
  · have hSpd : (schurStep B).PosDef := posDef_of_posSemidef_det_pos hSpsd hSpos
    have hBs : Bᵀ = B := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
    let R : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.of fun i j => B i.succ 0 * B 0 j.succ / B 0 0
    have hdecomp : subMat B = schurStep B + R := by
      ext i j
      simp [subMat, schurStep, R]
    have hRs : Rᵀ = R := by
      ext i j
      simp only [Matrix.transpose_apply, R, Matrix.of_apply,
        sym_entry hBs i.succ 0, sym_entry hBs 0 j.succ]
      ring
    have hRpsd : R.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hRs) fun y => by
        have hsq : (∑ i : Fin r, B i.succ 0 * y i) ^ 2 =
            ∑ i : Fin r, ∑ j : Fin r, (B i.succ 0 * y i) * (B j.succ 0 * y j) := by
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        have heq : y ⬝ᵥ (R *ᵥ y) = (B 0 0)⁻¹ * (∑ i : Fin r, B i.succ 0 * y i) ^ 2 := by
          rw [hsq]
          simp only [dotProduct, Matrix.mulVec, R, Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun j _ => ?_
          rw [sym_entry hBs j.succ 0]
          ring
        rw [star_trivial, heq]
        exact mul_nonneg (inv_nonneg.mpr h0.le) (sq_nonneg _)
    rw [hdecomp]
    exact posDef_add_posSemidef_det_ge_schur hSpd hRpsd

private lemma posSemidef_trace_mul_ge_r_det :
    ∀ {r : ℕ}, 0 < r → ∀ {A B : Matrix (Fin r) (Fin r) ℝ}, A.PosSemidef → B.PosSemidef →
      (r : ℝ) * (A.det * B.det) ^ ((1 : ℝ) / (r : ℝ)) ≤ (A * B).trace
  | 0, hr, _, _, _, _ => (Nat.lt_irrefl 0 hr).elim
  | 1, _, A, B, _, _ => by
    simp [Matrix.trace, Matrix.mul_apply]
  | r + 2, _, A, B, hA, hB => by
    set n : ℕ := r + 1
    have hn_pos : 0 < n := Nat.succ_pos r
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have htot_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hAs : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    have htr_nn : 0 ≤ (A * B).trace := posSemidef_trace_mul_nonneg hA hB
    rcases (posSemidef_diag_nn hA 0).eq_or_lt with hA0eq | hA0pos
    · rw [posSemidef_zero_pivot_det hA hA0eq.symm, zero_mul,
        Real.zero_rpow (one_div_ne_zero htot_pos.ne'), mul_zero]
      exact htr_nn
    let Bt := ofBlk ((elimBlk A)ᵀ * toBlk B * elimBlk A)
    have hBt : Bt.PosSemidef := posSemidef_ofBlk (by
      have h := congr_psd (posSemidef_toBlk hB) (elimBlk A)ᵀ
      simpa [Matrix.transpose_transpose] using h)
    have hBt_det : Bt.det = B.det := by
      have h1 : (toBlk Bt).det = Bt.det := Matrix.det_reindex_self (headTailEquiv n).symm Bt
      have h2 : (toBlk B).det = B.det := Matrix.det_reindex_self (headTailEquiv n).symm B
      rw [← h1, toBlk_ofBlk, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        elimBlk_det, h2]
      ring
    rcases (posSemidef_diag_nn hBt 0).eq_or_lt with hB0eq | hB0pos
    · rw [← hBt_det, posSemidef_zero_pivot_det hBt hB0eq.symm, mul_zero,
        Real.zero_rpow (one_div_ne_zero htot_pos.ne'), mul_zero]
      exact htr_nn
    have hBts : Btᵀ = Bt := Matrix.isHermitian_iff_isSymm.mp hBt.isHermitian
    have hS_tr_nn : 0 ≤ (schurStep A * subMat Bt).trace :=
      posSemidef_trace_mul_nonneg (schurStep_psd hA hA0pos) (subMat_psd hBt)
    have hS_det_nn : 0 ≤ (schurStep A).det := posSemidef_det_ge_zero (schurStep_psd hA hA0pos)
    have hB_det_nn : 0 ≤ (subMat Bt).det := posSemidef_det_ge_zero (subMat_psd hBt)
    have hdet_le : A.det * B.det ≤
        (A 0 0 * Bt 0 0) * ((schurStep A).det * (subMat Bt).det) := by
      rw [schur_det_step hAs hA0pos.ne', ← hBt_det, schur_det_step hBts hB0pos.ne']
      calc A 0 0 * (schurStep A).det * (Bt 0 0 * (schurStep Bt).det)
          = A 0 0 * Bt 0 0 * (schurStep A).det * (schurStep Bt).det := by ring
        _ ≤ A 0 0 * Bt 0 0 * (schurStep A).det * (subMat Bt).det :=
            mul_le_mul_of_nonneg_left (schurStep_det_le_subMat_det hBt hB0pos)
              (mul_nonneg (mul_nonneg hA0pos.le hB0pos.le) hS_det_nn)
        _ = (A 0 0 * Bt 0 0) * ((schurStep A).det * (subMat Bt).det) := by ring
    have ih := posSemidef_trace_mul_ge_r_det hn_pos (schurStep_psd hA hA0pos) (subMat_psd hBt)
    let x : ℝ := A 0 0 * Bt 0 0
    let y : ℝ := (schurStep A * subMat Bt).trace / (n : ℝ)
    have hx_nn : 0 ≤ x := mul_nonneg hA0pos.le hB0pos.le
    have hy_nn : 0 ≤ y := div_nonneg hS_tr_nn hnr_pos.le
    have hdet_xy : A.det * B.det ≤ x * y ^ n := by
      have h1 : ((schurStep A).det * (subMat Bt).det) ^ ((1 : ℝ) / (n : ℝ)) ≤ y :=
        (le_div_iff₀' hnr_pos).mpr ih
      have h2 := pow_le_pow_left₀
        (Real.rpow_nonneg (mul_nonneg hS_det_nn hB_det_nn) _) h1 n
      have hlhs :
          (((schurStep A).det * (subMat Bt).det) ^ ((1 : ℝ) / (n : ℝ))) ^ n =
            (schurStep A).det * (subMat Bt).det := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hS_det_nn hB_det_nn),
          one_div_mul_cancel hnr_pos.ne', Real.rpow_one]
      rw [hlhs] at h2
      exact hdet_le.trans (mul_le_mul_of_nonneg_left h2 hx_nn)
    let f : Fin (n + 1) → ℝ := Fin.cons x (fun _ : Fin n => y)
    have hcons_nn : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ f i := fun i _ => by
      refine Fin.cases ?_ (fun _ => ?_) i
      · exact hx_nn
      · exact hy_nn
    have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (n + 1)))
      (fun _ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) f
      (fun _ _ => by positivity)
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]; exact mul_inv_cancel₀ htot_pos.ne')
      hcons_nn
    have hprod_eq : ∏ i : Fin (n + 1), f i = x * y ^ n := by
      simp [f, Fin.prod_univ_succ]
    have hsum_eq :
        ∑ i : Fin (n + 1), (1 / ((n + 1 : ℕ) : ℝ)) * f i =
          (A * B).trace / ((n + 1 : ℕ) : ℝ) := by
      rw [← Finset.mul_sum, Fin.sum_univ_succ]
      simp only [f, Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [trace_mul_schur_step hAs hA0pos.ne']
      dsimp only [x, y, Bt]
      rw [mul_div_cancel₀ _ hnr_pos.ne', one_div_mul_eq_div]
    rw [Real.finsetProd_rpow _ _ hcons_nn, hprod_eq, hsum_eq] at hamgm
    have hmono := Real.rpow_le_rpow
      (mul_nonneg (posSemidef_det_ge_zero hA) (posSemidef_det_ge_zero hB)) hdet_xy
      (show (0 : ℝ) ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) by positivity)
    change ((n + 1 : ℕ) : ℝ) * (A.det * B.det) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ (A * B).trace
    exact (le_div_iff₀' htot_pos).mp (hmono.trans hamgm)

lemma trace_cong_gram_ge {m r : ℕ} (hr : 0 < r) (M : Matrix (Fin r) (Fin r) ℝ)
    {D : Matrix (Fin r) (Fin r) ℝ} (hD : D.PosSemidef) (X : Matrix (Fin m) (Fin r) ℝ) :
    (r : ℝ) * (|M.det| ^ 2) ^ ((1 : ℝ) / (r : ℝ)) * (D.det * (gram X).det) ^ ((1 : ℝ) / (r : ℝ)) ≤
      ((Mᵀ * D * M) * gram X).trace := by
  have hMDM : (Mᵀ * D * M).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same M
  have hX_psd : (gram X).PosSemidef := posSemidef_transpose_mul_self X
  have htr := posSemidef_trace_mul_ge_r_det hr hMDM hX_psd
  change (r : ℝ) * ((Mᵀ * D * M).det * (gram X).det) ^ ((1 : ℝ) / (r : ℝ)) ≤
    ((Mᵀ * D * M) * gram X).trace at htr
  rw [show (Mᵀ * D * M).det * (gram X).det = |M.det| ^ 2 * (D.det * (gram X).det) by
      simp only [Matrix.det_mul, Matrix.det_transpose, sq_abs]; ring,
    Real.mul_rpow (sq_nonneg _)
      (mul_nonneg (posSemidef_det_ge_zero hD) (posSemidef_det_ge_zero hX_psd)),
    ← mul_assoc] at htr
  exact htr

/-! ## Section 2 — Singular-Fiber No-Go & Constructive Metric Birth -/

/-- Arbitrary-rank singular-fiber no-go under pure relative error (`(G_cong + E).det = 0`). -/
theorem singular_fiber_no_rank_birth_general_r {r : ℕ}
    (G_cong E : Matrix (Fin r) (Fin r) ℝ) (ε : ℝ)
    (hG_psd : G_cong.PosSemidef) (hE_sym : E.IsSymm) (hdet0 : G_cong.det = 0)
    (hrel : ∀ u : Fin r → ℝ, |quadForm E u| ≤ ε * quadForm G_cong u) :
    (∀ v : Fin r → ℝ, G_cong *ᵥ v = 0 → E *ᵥ v = 0) ∧
    (G_cong + E).det = 0 ∧
    (ε < 1 → (G_cong + E).PosSemidef ∧ ¬ (G_cong + E).PosDef) := by
  have hG_sym : G_cong.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG_psd.isHermitian
  have hker : ∀ v : Fin r → ℝ, G_cong *ᵥ v = 0 → E *ᵥ v = 0 := fun v hv => by
    have hGv : quadForm G_cong v = 0 := by simp [quadForm, hv]
    have hEv : quadForm E v = 0 :=
      abs_eq_zero.mp (le_antisymm (by simpa [hGv] using hrel v) (abs_nonneg _))
    have horth : ∀ w : Fin r → ℝ, w ⬝ᵥ (E *ᵥ v) = 0 := fun w => by
      set b : ℝ := 2 * (w ⬝ᵥ (E *ᵥ v))
      set K : ℝ := |quadForm E w| + |ε| * quadForm G_cong w
      have hGw_nn : 0 ≤ quadForm G_cong w := by
        simpa [quadForm] using hG_psd.dotProduct_mulVec_nonneg w
      have hbt : ∀ t : ℝ, |b * t| ≤ K * t ^ 2 := fun t => by
        have ht := hrel (t • w + (1 : ℝ) • v)
        rw [quadForm_bilin hE_sym t 1 w v, quadForm_bilin hG_sym t 1 w v, hGv, hEv,
          show w ⬝ᵥ (G_cong *ᵥ v) = 0 by rw [hv, dotProduct_zero],
          show t ^ 2 * quadForm G_cong w + 2 * t * 1 * 0 + 1 ^ 2 * 0 =
            t ^ 2 * quadForm G_cong w by ring,
          show t ^ 2 * quadForm E w + 2 * t * 1 * (w ⬝ᵥ (E *ᵥ v)) + 1 ^ 2 * 0 =
            t ^ 2 * quadForm E w + b * t by dsimp [b]; ring] at ht
        have hε := (mul_le_mul_of_nonneg_right (le_abs_self ε)
          (mul_nonneg (sq_nonneg t) hGw_nn)).trans_eq
          (by ring : |ε| * (t ^ 2 * quadForm G_cong w) = |ε| * quadForm G_cong w * t ^ 2)
        have htri := abs_sub (t ^ 2 * quadForm E w + b * t) (t ^ 2 * quadForm E w)
        rw [add_sub_cancel_left, abs_mul (t ^ 2) (quadForm E w),
          abs_of_nonneg (sq_nonneg t)] at htri
        dsimp [K]
        linarith
      have hb0 : b = 0 := by
        by_contra hne
        have hK1 : 0 < K + 1 := by
          dsimp [K]
          positivity
        let t : ℝ := |b| / (2 * (K + 1))
        have ht_pos : 0 < t := div_pos (abs_pos.mpr hne) (by positivity)
        have h1 := hbt t
        rw [abs_mul, abs_of_pos ht_pos, sq, ← mul_assoc] at h1
        have h2 := mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right h1 ht_pos)
          (by positivity : 0 ≤ 2 * (K + 1))
        rw [show K * t * (2 * (K + 1)) = K * |b| by dsimp [t]; field_simp [hK1.ne']] at h2
        nlinarith [abs_pos.mpr hne]
      dsimp [b] at hb0
      linarith
    exact (dot_self_eq_zero_iff (E *ᵥ v)).mp (horth (E *ᵥ v))
  have hdet_sum : (G_cong + E).det = 0 := by
    obtain ⟨v, hv_ne, hv0⟩ := posSemidef_exists_kernel_vec_of_det_zero hG_psd hdet0
    exact det_eq_zero_of_mulVec_eq_zero (G_cong + E) hv_ne
      (by rw [Matrix.add_mulVec, hv0, hker v hv0, add_zero])
  refine ⟨hker, hdet_sum, fun hε => ⟨?_, fun hPD => by
    linarith [posDef_det_gt_zero hPD, hdet_sum]⟩⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hG_psd.isHermitian.add (Matrix.isHermitian_iff_isSymm.mpr hE_sym)) fun u => ?_
  have hGu : 0 ≤ quadForm G_cong u := by simpa [quadForm] using hG_psd.dotProduct_mulVec_nonneg u
  have hEu := (abs_le.mp (hrel u)).1
  change 0 ≤ quadForm (G_cong + E) u
  rw [quadForm_add]
  nlinarith

/-- Arbitrary-rank and corank constructive metric birth floor
(zero square roots, allows `Λ_pos = 0`). -/
theorem constructive_metric_birth_schur_floor_general_r {r : ℕ}
    (G_cong E_birth E_err : Matrix (Fin r) (Fin r) ℝ)
    (hG_sym : G_cong.IsSymm) (hE_psd : E_birth.PosSemidef) (hErr_sym : E_err.IsSymm)
    {lam_pos Λ_pos μ_birth ε_abs : ℝ}
    (hlam : 0 < lam_pos) (hΛ : 0 ≤ Λ_pos) (hμ : 0 < μ_birth) (hε : 0 ≤ ε_abs)
    (hsplit : ∀ u : Fin r → ℝ, ∃ u_par u_perp : Fin r → ℝ,
      u = u_par + u_perp ∧ u_par ⬝ᵥ u_perp = 0 ∧ G_cong *ᵥ u_perp = 0 ∧
      lam_pos * (u_par ⬝ᵥ u_par) ≤ quadForm G_cong u_par ∧
      quadForm E_birth u_par ≤ Λ_pos * (u_par ⬝ᵥ u_par))
    (hE_perp : ∀ v : Fin r → ℝ, G_cong *ᵥ v = 0 → μ_birth * (v ⬝ᵥ v) ≤ quadForm E_birth v)
    (hErr_bound : ∀ u : Fin r → ℝ, |quadForm E_err u| ≤ ε_abs * (u ⬝ᵥ u))
    (hHorizon : ε_abs * (lam_pos + Λ_pos) < μ_birth * (lam_pos - ε_abs)) :
    let δ_birth : ℝ := (lam_pos * μ_birth) / (lam_pos + Λ_pos + μ_birth) - ε_abs
    0 < δ_birth ∧ (∀ u : Fin r → ℝ, δ_birth * (u ⬝ᵥ u) ≤ quadForm (G_cong + E_birth + E_err) u) ∧
    (G_cong + E_birth + E_err).PosDef := by
  dsimp only
  have _ := hΛ
  have _ := hε
  have hq_pos : 0 < lam_pos + Λ_pos + μ_birth := by linarith
  have hδ_pos : 0 < (lam_pos * μ_birth) / (lam_pos + Λ_pos + μ_birth) - ε_abs := by
    rw [sub_pos, lt_div_iff₀ hq_pos]
    linarith
  have hFloor : ∀ u : Fin r → ℝ,
      ((lam_pos * μ_birth) / (lam_pos + Λ_pos + μ_birth) - ε_abs) * (u ⬝ᵥ u) ≤
        quadForm (G_cong + E_birth + E_err) u := fun u => by
    obtain ⟨u_par, u_perp, rfl, h_orth, h_ker, hG_par, hE_par⟩ := hsplit u
    set p : ℝ := Λ_pos + μ_birth
    set q : ℝ := lam_pos + Λ_pos + μ_birth
    have hpq_pos : 0 < p * q := mul_pos (by linarith) hq_pos
    have hE_sym : E_birth.IsSymm := Matrix.isHermitian_iff_isSymm.mp hE_psd.isHermitian
    have h_norm : (u_par + u_perp) ⬝ᵥ (u_par + u_perp) = u_par ⬝ᵥ u_par + u_perp ⬝ᵥ u_perp := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, h_orth,
        dotProduct_comm u_perp u_par, h_orth]
      ring
    have hG_eq : quadForm G_cong (u_par + u_perp) = quadForm G_cong u_par := by
      have h1 := quadForm_bilin hG_sym 1 1 u_par u_perp
      simp only [one_smul, one_pow, one_mul, mul_one] at h1
      rw [h1, show u_par ⬝ᵥ (G_cong *ᵥ u_perp) = 0 by rw [h_ker, dotProduct_zero],
        show quadForm G_cong u_perp = 0 by simp [quadForm, h_ker]]
      ring
    have hE_exp : quadForm E_birth (u_par + u_perp) =
        quadForm E_birth u_par + 2 * (u_par ⬝ᵥ (E_birth *ᵥ u_perp)) + quadForm E_birth u_perp := by
      simpa only [one_smul, one_pow, one_mul, mul_one] using quadForm_bilin hE_sym 1 1 u_par u_perp
    have hE_cs : 0 ≤ q ^ 2 * quadForm E_birth u_par +
        2 * p * q * (u_par ⬝ᵥ (E_birth *ᵥ u_perp)) + p ^ 2 * quadForm E_birth u_perp := by
      have heq := quadForm_bilin hE_sym q p u_par u_perp
      rw [show 2 * q * p = 2 * p * q by ring] at heq
      rw [← heq]
      simpa [quadForm, star_trivial] using
        hE_psd.dotProduct_mulVec_nonneg (q • u_par + p • u_perp)
    have h_sum_pq : p * lam_pos * μ_birth * (u_par ⬝ᵥ u_par + u_perp ⬝ᵥ u_perp) ≤
        p * q * (quadForm G_cong (u_par + u_perp) + quadForm E_birth (u_par + u_perp)) := by
      have h1 : 0 ≤ p * q * (quadForm G_cong u_par - lam_pos * (u_par ⬝ᵥ u_par)) :=
        mul_nonneg hpq_pos.le (sub_nonneg.mpr hG_par)
      have h2 : 0 ≤ (q ^ 2 - p * q) * (Λ_pos * (u_par ⬝ᵥ u_par) - quadForm E_birth u_par) :=
        mul_nonneg (by dsimp [p, q]; nlinarith) (sub_nonneg.mpr hE_par)
      have h3 : 0 ≤ (p * q - p ^ 2) * (quadForm E_birth u_perp - μ_birth * (u_perp ⬝ᵥ u_perp)) :=
        mul_nonneg (by dsimp [p, q]; nlinarith) (sub_nonneg.mpr (hE_perp u_perp h_ker))
      have h4 : 0 ≤ (q - p) * lam_pos * μ_birth * (u_par ⬝ᵥ u_par) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [p, q]; linarith) hlam.le) hμ.le)
          (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      have hid : p * q * (quadForm G_cong (u_par + u_perp) + quadForm E_birth (u_par + u_perp)) -
          p * lam_pos * μ_birth * (u_par ⬝ᵥ u_par + u_perp ⬝ᵥ u_perp) =
          p * q * (quadForm G_cong u_par - lam_pos * (u_par ⬝ᵥ u_par)) +
          (q ^ 2 - p * q) * (Λ_pos * (u_par ⬝ᵥ u_par) - quadForm E_birth u_par) +
          (p * q - p ^ 2) * (quadForm E_birth u_perp - μ_birth * (u_perp ⬝ᵥ u_perp)) +
          (q - p) * lam_pos * μ_birth * (u_par ⬝ᵥ u_par) +
          (q ^ 2 * quadForm E_birth u_par + 2 * p * q * (u_par ⬝ᵥ (E_birth *ᵥ u_perp)) +
            p ^ 2 * quadForm E_birth u_perp) := by
        rw [hG_eq, hE_exp]
        dsimp [p, q]
        ring
      linarith
    have hGE_lb : (lam_pos * μ_birth / q) * ((u_par + u_perp) ⬝ᵥ (u_par + u_perp)) ≤
        quadForm (G_cong + E_birth) (u_par + u_perp) := by
      rw [quadForm_add, h_norm]
      refine le_of_mul_le_mul_left ?_ hpq_pos
      calc p * q * ((lam_pos * μ_birth / q) * (u_par ⬝ᵥ u_par + u_perp ⬝ᵥ u_perp))
          = p * lam_pos * μ_birth * (u_par ⬝ᵥ u_par + u_perp ⬝ᵥ u_perp) := by
              field_simp [hq_pos.ne']
        _ ≤ p * q * (quadForm G_cong (u_par + u_perp) + quadForm E_birth (u_par + u_perp)) :=
              h_sum_pq
    have hErr := (abs_le.mp (hErr_bound (u_par + u_perp))).1
    rw [quadForm_add]
    linarith
  refine ⟨hδ_pos, hFloor, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu => ?_⟩
  · exact (Matrix.isHermitian_iff_isSymm.mpr hG_sym).add hE_psd.isHermitian |>.add
      (Matrix.isHermitian_iff_isSymm.mpr hErr_sym)
  · have hpos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      fun h0 => hu ((dot_self_eq_zero_iff u).mp h0.symm)
    simpa [quadForm] using lt_of_lt_of_le (mul_pos hδ_pos hpos) (hFloor u)

end
end
end Paper.Library.RatchetFlow.ConesAndBregman.BilateralLoewnerCones
