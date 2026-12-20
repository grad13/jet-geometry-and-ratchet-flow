module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.GrassmannAMGM.MatrixTraceDetAMGM
public import Mathlib.Tactic
public import Mathlib.Analysis.Matrix.PosDef
public import Paper.Library.Common.SchurLDLTAlgebra
import Mathlib.Analysis.MeanInequalities

/-!
# Paper.Library.RatchetFlow.GrassmannAMGM.MatrixAMGMFloor — Arbitrary-Depth/Rank Matrix AM–GM Self-Boosting NTK Floor

Gram-matrix area Cauchy–Schwarz (`gram_areaPairing_sq_le_det_mul_det`), arbitrary-depth `L`,
arbitrary-rank `r` matrix AM–GM self-boosting NTK floor (`arbitrary_depth_rank_matrix_amgm_floor`),
and the `L = 3, r = 2` specialization (`depth3_rank2_matrix_amgm_floor`).
Re-exports `Paper.Library.RatchetFlow.GrassmannAMGM.MatrixTraceDetAMGM`.
-/

namespace Paper.Library.RatchetFlow.GrassmannAMGM.MatrixAMGMFloor

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Arbitrary-width, arbitrary-rank **Primal–Dual Area Cauchy–Schwarz**:
for any `C, V : Matrix (Fin m) (Fin r) ℝ`, `(det(Vᵀ C))² ≤ det(Cᵀ C) · det(Vᵀ V)`. -/
theorem gram_areaPairing_sq_le_det_mul_det {m r : ℕ}
    (C V : Matrix (Fin m) (Fin r) ℝ) :
    (Vᵀ * C).det ^ 2 ≤ (Cᵀ * C).det * (Vᵀ * V).det := by
  let G : Matrix (Fin r) (Fin r) ℝ := Cᵀ * C
  let D : Matrix (Fin r) (Fin r) ℝ := Vᵀ * V
  let F : Matrix (Fin r) (Fin r) ℝ := Vᵀ * C
  have hG_psd : G.PosSemidef := posSemidef_transpose_mul_self C
  have hD_psd : D.PosSemidef := posSemidef_transpose_mul_self V
  by_cases hF0 : F.det = 0
  · rw [hF0, sq, mul_zero]; exact mul_nonneg (Paper.Library.Common.SchurLDLTAlgebra.posSemidef_det_ge_zero hG_psd) (Paper.Library.Common.SchurLDLTAlgebra.posSemidef_det_ge_zero hD_psd)
  have hF_unit : IsUnit F := (Matrix.isUnit_iff_isUnit_det F).mpr (isUnit_iff_ne_zero.mpr hF0)
  have hC_inj : Function.Injective C.mulVec := fun x y hxy =>
    (Matrix.mulVec_injective_of_isUnit hF_unit) (by dsimp [F]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy])
  have hG_pd : G.PosDef := posDef_transpose_mul_self C hC_inj
  have hG_det_pos : 0 < G.det := (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hG_pd)
  have hGGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG_det_pos.ne')
  have hGT : Gᵀ = G := by simp [G, Matrix.transpose_mul]
  have hGinv_sym : G⁻¹ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hGT]
  let Vperp : Matrix (Fin m) (Fin r) ℝ := V - C * G⁻¹ * Fᵀ
  have hSchur_psd : (D - F * G⁻¹ * Fᵀ).PosSemidef := by
    have hVp_eq : Vperpᵀ * Vperp = D - F * G⁻¹ * Fᵀ := by
      have hVpT : Vperpᵀ = Vᵀ - F * G⁻¹ * Cᵀ := by
        simp [Vperp, Matrix.transpose_sub, Matrix.transpose_mul, hGinv_sym, Matrix.mul_assoc]
      rw [hVpT, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      have h1 : Vᵀ * (C * G⁻¹ * Fᵀ) = F * G⁻¹ * Fᵀ := by simp [F, Matrix.mul_assoc]
      have h2 : F * G⁻¹ * Cᵀ * V = F * G⁻¹ * Fᵀ := by
        have hCTV : Cᵀ * V = Fᵀ := by simp [F, Matrix.transpose_mul]
        calc F * G⁻¹ * Cᵀ * V = F * G⁻¹ * (Cᵀ * V) := by simp [Matrix.mul_assoc]
          _ = F * G⁻¹ * Fᵀ := by rw [hCTV]
      have h3 : F * G⁻¹ * Cᵀ * (C * G⁻¹ * Fᵀ) = F * G⁻¹ * Fᵀ := by
        calc F * G⁻¹ * Cᵀ * (C * G⁻¹ * Fᵀ) = F * (G⁻¹ * (G * G⁻¹)) * Fᵀ := by
              simp only [G, Matrix.mul_assoc]
          _ = F * G⁻¹ * Fᵀ := by rw [hGGinv, Matrix.mul_one]
      rw [h1, h2, h3]; abel
    rw [← hVp_eq]; exact posSemidef_transpose_mul_self Vperp
  have hFGinvFT_pd : (F * G⁻¹ * Fᵀ).PosDef := by
    let Mf : Matrix (Fin m) (Fin r) ℝ := C * G⁻¹ * Fᵀ
    have hMf_eq : Mfᵀ * Mf = F * G⁻¹ * Fᵀ := by
      have h1 : Mfᵀ = F * G⁻¹ * Cᵀ := by
        simp [Mf, Matrix.transpose_mul, hGinv_sym, Matrix.mul_assoc]
      rw [h1]
      calc (F * G⁻¹ * Cᵀ) * (C * G⁻¹ * Fᵀ)
          = F * (G⁻¹ * (G * G⁻¹)) * Fᵀ := by simp only [G, Matrix.mul_assoc]
        _ = F * G⁻¹ * Fᵀ := by rw [hGGinv, Matrix.mul_one]
    have hMf_inj : Function.Injective Mf.mulVec := fun x y hxy => by
      have h1 : C *ᵥ (G⁻¹ *ᵥ (Fᵀ *ᵥ x)) = C *ᵥ (G⁻¹ *ᵥ (Fᵀ *ᵥ y)) := by
        simpa [Mf, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hxy
      have h2 := hC_inj h1
      have h3 : G *ᵥ (G⁻¹ *ᵥ (Fᵀ *ᵥ x)) = G *ᵥ (G⁻¹ *ᵥ (Fᵀ *ᵥ y)) := congrArg (G *ᵥ ·) h2
      rw [Matrix.mulVec_mulVec, hGGinv, Matrix.one_mulVec] at h3
      rw [Matrix.mulVec_mulVec, hGGinv, Matrix.one_mulVec] at h3
      exact Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det Fᵀ).mpr (by simpa [Matrix.det_transpose] using isUnit_iff_ne_zero.mpr hF0)) h3
    rw [← hMf_eq]; exact posDef_transpose_mul_self Mf hMf_inj
  have hdet_le := posDef_add_posSemidef_det_ge hFGinvFT_pd hSchur_psd
  rw [add_sub_cancel] at hdet_le
  have hdet_eq : (F * G⁻¹ * Fᵀ).det = F.det ^ 2 * G.det⁻¹ := by
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    ring
  rw [hdet_eq] at hdet_le
  have hfin := mul_le_mul_of_nonneg_right hdet_le hG_det_pos.le
  rwa [mul_assoc, inv_mul_cancel₀ hG_det_pos.ne', mul_one, mul_comm D.det G.det] at hfin

/-- **Arbitrary-Depth `L`, Arbitrary-Rank `r` Matrix AM–GM Self-Boosting NTK Floor**:
`(L + 1) · r · (|detM|²)^(1/r) · dMin^(2L/(L+1)) · (detG_0 · ∏ areaF_l²)^(1/(r(L+1))) ≤ ∑ K_k`. -/
theorem arbitrary_depth_rank_matrix_amgm_floor {L r : ℕ} (hr : 0 < r)
    (detG : Fin (L + 1) → ℝ) (detD : Fin L → ℝ) (areaF : Fin L → ℝ) (K : Fin (L + 1) → ℝ)
    {dMin detM : ℝ} (hd : 0 ≤ dMin)
    (hG0 : 0 ≤ detG 0) (hG_nonneg : ∀ l : Fin L, 0 ≤ detG l.succ)
    (hD_nonneg : ∀ l : Fin L, 0 ≤ detD l)
    (hK_top : (r : ℝ) * (detM ^ 2 * detG (Fin.last L)) ^ ((1 : ℝ) / (r : ℝ)) ≤ K (Fin.last L))
    (hK_hid : ∀ l : Fin L,
      dMin ^ 2 * ((r : ℝ) * (detM ^ 2 * detD l * detG l.castSucc) ^ ((1 : ℝ) / (r : ℝ))) ≤
        K l.castSucc)
    (hArea : ∀ l : Fin L, areaF l ^ 2 ≤ detD l * detG l.succ) :
    ((L + 1 : ℕ) : ℝ) * (r : ℝ) * (|detM| ^ 2) ^ ((1 : ℝ) / (r : ℝ)) *
      dMin ^ ((2 * (L : ℝ)) / ((L + 1 : ℕ) : ℝ)) *
      (detG 0 * ∏ l : Fin L, areaF l ^ 2) ^ ((1 : ℝ) / ((r : ℝ) * ((L + 1 : ℕ) : ℝ))) ≤
      ∑ k : Fin (L + 1), K k := by
  let R : ℝ := (r : ℝ)
  let N : ℝ := ((L + 1 : ℕ) : ℝ)
  have hRpos : 0 < R := Nat.cast_pos.mpr hr
  have hNpos : 0 < N := by positivity
  have hG_all_nn : ∀ k : Fin (L + 1), 0 ≤ detG k := Fin.cases hG0 hG_nonneg
  have hG_last_nn : 0 ≤ detG (Fin.last L) := hG_all_nn (Fin.last L)
  have hterm_nn : ∀ l : Fin L, 0 ≤ detM ^ 2 * detD l * detG l.castSucc := fun l =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (hD_nonneg l)) (hG_all_nn l.castSucc)
  have hhid_nn : ∀ l : Fin L,
      0 ≤ dMin ^ 2 * (R * (detM ^ 2 * detD l * detG l.castSucc) ^ ((1 : ℝ) / R)) := fun l =>
    mul_nonneg (sq_nonneg _) (mul_nonneg hRpos.le (Real.rpow_nonneg (hterm_nn l) _))
  have hK_nn : ∀ k : Fin (L + 1), 0 ≤ K k := fun k => Fin.lastCases
    (le_trans (mul_nonneg hRpos.le (Real.rpow_nonneg (mul_nonneg (sq_nonneg _) hG_last_nn) _)) hK_top)
    (fun l => le_trans (hhid_nn l) (hK_hid l)) k
  have hprod_K_lower :
      (R * (detM ^ 2 * detG (Fin.last L)) ^ ((1 : ℝ) / R)) *
          ∏ l : Fin L, (dMin ^ 2 * (R * (detM ^ 2 * detD l * detG l.castSucc) ^ ((1 : ℝ) / R))) ≤
        ∏ k : Fin (L + 1), K k := by
    rw [Fin.prod_univ_castSucc, mul_comm (∏ l : Fin L, K l.castSucc) (K (Fin.last L))]
    exact mul_le_mul hK_top (Finset.prod_le_prod₀ (fun l _ => hhid_nn l) (fun l _ => hK_hid l))
      (Finset.prod_nonneg fun l _ => hhid_nn l) (hK_nn _)
  have hshift : detG (Fin.last L) * ∏ l : Fin L, detG l.castSucc = detG 0 * ∏ l : Fin L, detG l.succ := by
    have h1 := Fin.prod_univ_castSucc detG; have h2 := Fin.prod_univ_succ detG; linarith
  have hdet_prod_lower :
      detG 0 * ∏ l : Fin L, areaF l ^ 2 ≤ detG (Fin.last L) * ∏ l : Fin L, (detD l * detG l.castSucc) := by
    have htele : detG (Fin.last L) * ∏ l : Fin L, (detD l * detG l.castSucc) =
        detG 0 * ∏ l : Fin L, (detD l * detG l.succ) := by
      simp only [Finset.prod_mul_distrib]
      calc detG (Fin.last L) * ((∏ l : Fin L, detD l) * ∏ l : Fin L, detG l.castSucc)
          = (detG (Fin.last L) * ∏ l : Fin L, detG l.castSucc) * ∏ l : Fin L, detD l := by ring
        _ = (detG 0 * ∏ l : Fin L, detG l.succ) * ∏ l : Fin L, detD l := by rw [hshift]
        _ = detG 0 * ((∏ l : Fin L, detD l) * ∏ l : Fin L, detG l.succ) := by ring
    rw [htele]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun l _ => sq_nonneg _) (fun l _ => hArea l)) hG0
  have hdet_rpow :
      (detM ^ 2) ^ ((L + 1 : ℕ) : ℝ) * (detG 0 * ∏ l : Fin L, areaF l ^ 2) ≤
        (detM ^ 2 * detG (Fin.last L)) * ∏ l : Fin L, (detM ^ 2 * detD l * detG l.castSucc) := by
    have hM_pow : (detM ^ 2) ^ (L + 1) = detM ^ 2 * ∏ _l : Fin L, detM ^ 2 := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ']
    have hRHS_eq : (detM ^ 2 * detG (Fin.last L)) * ∏ l : Fin L, (detM ^ 2 * detD l * detG l.castSucc) =
        (detM ^ 2 * ∏ _l : Fin L, detM ^ 2) * (detG (Fin.last L) * ∏ l : Fin L, (detD l * detG l.castSucc)) := by
      simp only [Finset.prod_mul_distrib]; ring
    rw [hRHS_eq, ← hM_pow, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left hdet_prod_lower (pow_nonneg (sq_nonneg detM) (L + 1))
  have hLHS_rpow :
      (R ^ (L + 1) * dMin ^ (2 * L)) *
          ((detM ^ 2) ^ ((L + 1 : ℕ) : ℝ) * (detG 0 * ∏ l : Fin L, areaF l ^ 2)) ^ ((1 : ℝ) / R) ≤
        ∏ k : Fin (L + 1), K k := by
    have hrpow_le := Real.rpow_le_rpow (by positivity) hdet_rpow (by positivity : (0 : ℝ) ≤ 1 / R)
    have hrpow_prod :
        ((detM ^ 2 * detG (Fin.last L)) * ∏ l : Fin L, (detM ^ 2 * detD l * detG l.castSucc)) ^ ((1 : ℝ) / R) =
          (detM ^ 2 * detG (Fin.last L)) ^ ((1 : ℝ) / R) *
            ∏ l : Fin L, (detM ^ 2 * detD l * detG l.castSucc) ^ ((1 : ℝ) / R) := by
      rw [Real.mul_rpow (mul_nonneg (sq_nonneg _) hG_last_nn) (Finset.prod_nonneg fun l _ => hterm_nn l),
        ← Real.finsetProd_rpow Finset.univ (fun l => detM ^ 2 * detD l * detG l.castSucc) (fun l _ => hterm_nn l)]
    have hrearr :
        (R ^ (L + 1) * dMin ^ (2 * L)) * ((detM ^ 2 * detG (Fin.last L)) ^ ((1 : ℝ) / R) *
            ∏ l : Fin L, (detM ^ 2 * detD l * detG l.castSucc) ^ ((1 : ℝ) / R)) =
          (R * (detM ^ 2 * detG (Fin.last L)) ^ ((1 : ℝ) / R)) *
            ∏ l : Fin L, (dMin ^ 2 * (R * (detM ^ 2 * detD l * detG l.castSucc) ^ ((1 : ℝ) / R))) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul, pow_succ']; ring
    calc _ ≤ (R ^ (L + 1) * dMin ^ (2 * L)) *
            ((detM ^ 2 * detG (Fin.last L)) * ∏ l : Fin L, (detM ^ 2 * detD l * detG l.castSucc)) ^ ((1 : ℝ) / R) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = _ := by rw [hrpow_prod, hrearr]
      _ ≤ ∏ k : Fin (L + 1), K k := hprod_K_lower
  have hw_sum : ∑ _k : Fin (L + 1), (1 : ℝ) / N = 1 := by
    dsimp [N]; simp [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ (by positivity)
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (L + 1)))
    (fun _ => (1 : ℝ) / N) K (fun _ _ => by positivity) hw_sum (fun k _ => hK_nn k)
  rw [Real.finsetProd_rpow _ _ (fun k _ => hK_nn k), ← Finset.mul_sum, one_div_mul_eq_div] at hamgm
  have hrpow_N := Real.rpow_le_rpow (by positivity) hLHS_rpow (by positivity : (0 : ℝ) ≤ 1 / N)
  have hsimplify :
      ((R ^ (L + 1) * dMin ^ (2 * L)) *
          ((detM ^ 2) ^ ((L + 1 : ℕ) : ℝ) * (detG 0 * ∏ l : Fin L, areaF l ^ 2)) ^ ((1 : ℝ) / R)) ^ ((1 : ℝ) / N) =
        R * (|detM| ^ 2) ^ ((1 : ℝ) / R) * dMin ^ ((2 * (L : ℝ)) / N) *
          (detG 0 * ∏ l : Fin L, areaF l ^ 2) ^ ((1 : ℝ) / (R * N)) := by
    have hd_pow : (dMin ^ (2 * L)) ^ ((1 : ℝ) / N) = dMin ^ ((2 * (L : ℝ)) / N) := by
      rw [← Real.rpow_natCast dMin (2 * L), ← Real.rpow_mul hd]; push_cast; rw [mul_one_div]
    have hR_pow : (R ^ (L + 1)) ^ ((1 : ℝ) / N) = R := by
      rw [← Real.rpow_natCast R (L + 1), ← Real.rpow_mul hRpos.le,
        mul_one_div_cancel hNpos.ne', Real.rpow_one]
    have hM_pow : (((detM ^ 2) ^ ((L + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / R)) ^ ((1 : ℝ) / N) =
        (|detM| ^ 2) ^ ((1 : ℝ) / R) := by
      rw [← Real.rpow_mul (sq_nonneg detM), ← Real.rpow_mul (sq_nonneg detM),
        mul_right_comm ((L + 1 : ℕ) : ℝ) ((1 : ℝ) / R) ((1 : ℝ) / N),
        show ((L + 1 : ℕ) : ℝ) * ((1 : ℝ) / N) = 1 from mul_one_div_cancel hNpos.ne',
        one_mul, sq_abs]
    have hA_pow : ((detG 0 * ∏ l : Fin L, areaF l ^ 2) ^ ((1 : ℝ) / R)) ^ ((1 : ℝ) / N) =
        (detG 0 * ∏ l : Fin L, areaF l ^ 2) ^ ((1 : ℝ) / (R * N)) := by
      rw [← Real.rpow_mul (mul_nonneg hG0 (Finset.prod_nonneg fun l _ => sq_nonneg _)), one_div_mul_one_div]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (mul_nonneg hG0 (Finset.prod_nonneg fun l _ => sq_nonneg _)),
      Real.mul_rpow (by positivity) (by positivity), hR_pow, hd_pow, hM_pow, hA_pow]
    ring
  have hfinal := le_trans hrpow_N hamgm
  rw [hsimplify, le_div_iff₀ hNpos] at hfinal
  calc N * R * (|detM| ^ 2) ^ ((1 : ℝ) / R) * dMin ^ ((2 * (L : ℝ)) / N) *
        (detG 0 * ∏ l : Fin L, areaF l ^ 2) ^ ((1 : ℝ) / (R * N))
      = R * (|detM| ^ 2) ^ ((1 : ℝ) / R) * dMin ^ ((2 * (L : ℝ)) / N) *
          (detG 0 * ∏ l : Fin L, areaF l ^ 2) ^ ((1 : ℝ) / (R * N)) * N := by ring
    _ ≤ ∑ k : Fin (L + 1), K k := hfinal

/-- **Pillar-1 Specialization (`L = 3, r = 2`)**:
exact `8 * |det M| * d_min^(3/2) * (det G₀)^(1/8) * (|A₁| |A₂| |A₃|)^(1/4) ≤ K₀ + K₁ + K₂ + K₃`. -/
theorem depth3_rank2_matrix_amgm_floor
    {detG0 detG1 detG2 detG3 detD1 detD2 detD3 areaF1 areaF2 areaF3 K0 K1 K2 K3 dMin detM : ℝ}
    (hd : 0 ≤ dMin) (hG0 : 0 ≤ detG0) (hG1 : 0 ≤ detG1) (hG2 : 0 ≤ detG2) (hG3 : 0 ≤ detG3)
    (hD1 : 0 ≤ detD1) (hD2 : 0 ≤ detD2) (hD3 : 0 ≤ detD3)
    (hK0 : dMin ^ 2 * (2 * Real.sqrt (detM ^ 2 * detD1 * detG0)) ≤ K0)
    (hK1 : dMin ^ 2 * (2 * Real.sqrt (detM ^ 2 * detD2 * detG1)) ≤ K1)
    (hK2 : dMin ^ 2 * (2 * Real.sqrt (detM ^ 2 * detD3 * detG2)) ≤ K2)
    (hK3 : 2 * Real.sqrt (detM ^ 2 * detG3) ≤ K3)
    (hA1 : areaF1 ^ 2 ≤ detD1 * detG1) (hA2 : areaF2 ^ 2 ≤ detD2 * detG2)
    (hA3 : areaF3 ^ 2 ≤ detD3 * detG3) :
    8 * |detM| * dMin ^ ((3 : ℝ) / 2) * detG0 ^ ((1 : ℝ) / 8) *
      (|areaF1| * |areaF2| * |areaF3|) ^ ((1 : ℝ) / 4) ≤ K0 + K1 + K2 + K3 := by
  let detG : Fin 4 → ℝ := ![detG0, detG1, detG2, detG3]
  let detD : Fin 3 → ℝ := ![detD1, detD2, detD3]
  let areaF : Fin 3 → ℝ := ![areaF1, areaF2, areaF3]
  let K : Fin 4 → ℝ := ![K0, K1, K2, K3]
  have hG_nn : ∀ l : Fin 3, 0 ≤ detG l.succ := fun l => by fin_cases l <;> assumption
  have hD_nn : ∀ l : Fin 3, 0 ≤ detD l := fun l => by fin_cases l <;> assumption
  have hK_top : (2 : ℝ) * (detM ^ 2 * detG (Fin.last 3)) ^ ((1 : ℝ) / (2 : ℝ)) ≤ K (Fin.last 3) := by
    simpa [detG, K, Real.sqrt_eq_rpow] using hK3
  have hK_hid : ∀ l : Fin 3,
      dMin ^ 2 * ((2 : ℝ) * (detM ^ 2 * detD l * detG l.castSucc) ^ ((1 : ℝ) / (2 : ℝ))) ≤
        K l.castSucc := fun l => by
    fin_cases l
    · simpa [detG, detD, K, Real.sqrt_eq_rpow] using hK0
    · simpa [detG, detD, K, Real.sqrt_eq_rpow] using hK1
    · simpa [detG, detD, K, Real.sqrt_eq_rpow] using hK2
  have hArea : ∀ l : Fin 3, areaF l ^ 2 ≤ detD l * detG l.succ := fun l => by
    fin_cases l
    · simpa [detG, detD, areaF] using hA1
    · simpa [detG, detD, areaF] using hA2
    · simpa [detG, detD, areaF] using hA3
  have hgen := arbitrary_depth_rank_matrix_amgm_floor (L := 3) (r := 2) (by norm_num)
    detG detD areaF K hd hG0 hG_nn hD_nn hK_top hK_hid hArea
  have hsum : ∑ k : Fin 4, K k = K0 + K1 + K2 + K3 := by simp [K, Fin.sum_univ_four]
  have hprod : ∏ l : Fin 3, areaF l ^ 2 = areaF1 ^ 2 * areaF2 ^ 2 * areaF3 ^ 2 := by
    simp [areaF, Fin.prod_univ_three]
  have hM : (detM ^ 2) ^ ((1 : ℝ) / 2) = |detM| := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  have hA : (detG0 * (areaF1 ^ 2 * areaF2 ^ 2 * areaF3 ^ 2)) ^ ((1 : ℝ) / 8) =
      detG0 ^ ((1 : ℝ) / 8) * (|areaF1| * |areaF2| * |areaF3|) ^ ((1 : ℝ) / 4) := by
    have hsq : areaF1 ^ 2 * areaF2 ^ 2 * areaF3 ^ 2 = (|areaF1| * |areaF2| * |areaF3|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
    rw [Real.mul_rpow hG0 (by positivity), hsq,
      ← Real.rpow_natCast (|areaF1| * |areaF2| * |areaF3|) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hsum, hprod] at hgen
  norm_num [detG] at hgen
  rw [hM, hA] at hgen
  linarith

end
end
end Paper.Library.RatchetFlow.GrassmannAMGM.MatrixAMGMFloor
