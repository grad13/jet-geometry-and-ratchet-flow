module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerStep

/-! # `EpochHolonomyMultiLayerOpBounds` — Operator, Adjoint & Norm Bounds on `StateInv`
Pure `(M2)` operator/adjoint bundle for the two-hidden-layer `relu` witness (`N = 8, K = 2,
B_sz = 4, L = 2`): Frobenius norms of `GCoh`, readout and hidden-layer operator bounds, exact
adjointness of `JHid`, and residual norm cap on `StateInv`. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerOpBounds

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (logisticResidual)
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobInner)
open Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge (fullGrad)
open Paper.Library.CoherentFitting.SpacetimeClosure.NonFrozenSecondJetCoherentAlly (frobNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerBounds
  (vec2 xInp z1Net h1Net h2Net fNet gRaw StateInv
   frobSq_col8_le logisticResidual_bounds mul_logisticResidual_le_third cbrt_cube)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerCone
  (stateInv_bounds inCone_of_stateInv)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerStep
  (ηEp FMap RGrad HMap JHid GCoh gFullRaw inCone_active_eval inCone_batch_same
   gFullRaw_inCone RGrad_inCone_eq HMap_mul_RGrad_eq)

noncomputable section
set_option autoImplicit false

private lemma frobSq_1x1 (a : ℝ) :
    frobSq (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => a) = a ^ 2 := by
  simp only [frobSq, Fin.sum_univ_one, Matrix.of_apply]

private lemma frobSq_1x2 (a b : ℝ) :
    frobSq (Matrix.of fun (_ : Fin 1) (k : Fin 2) => if k.val = 0 then a else b) =
      a ^ 2 + b ^ 2 := by
  simp only [frobSq, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]

lemma stateInv_op_adj_bundle {θ : Fin 4 → ℝ} (hS : StateInv θ) :
    let R := RGrad (FMap θ)
    let g_o := (HMap θ)ᵀ * R
    frobSq (HMap θ * g_o) ≤ (3 / 2 : ℝ) ^ 2 * frobSq g_o ∧
    (∀ ℓ : Fin 2, frobInner R (JHid θ ℓ (GCoh θ ℓ)) = frobSq (GCoh θ ℓ)) ∧
    (∀ ℓ : Fin 2, frobSq (JHid θ ℓ (GCoh θ ℓ)) ≤ (5 / 2 : ℝ) ^ 2 * frobSq (GCoh θ ℓ)) ∧
    frobNorm R ≤ 1 ∧ ∑ ℓ : Fin 2, ηEp * frobNorm (GCoh θ ℓ) ≤ 2 * ηEp ∧
    frobSq (GCoh θ 0) = (gFullRaw θ 0) ^ 2 ∧
    frobSq (GCoh θ 1) = (gFullRaw θ 2) ^ 2 + (gFullRaw θ 3) ^ 2 ∧
    frobSq g_o = (gFullRaw θ 0) ^ 2 ∧ |gFullRaw θ 0| ≤ 1 / 3 := by
  intro R g_o
  have hη_p : 0 < ηEp := by dsimp only [ηEp]; norm_num
  have hC := inCone_of_stateInv hS
  have hs_b := stateInv_bounds hS
  set w := θ 0
  set z0 := z1Net θ 0
  set z4 := z1Net θ 4
  set f0 := fNet θ 0
  set f4 := fNet θ 4
  set r0 := logisticResidual f0
  set r4 := logisticResidual f4
  have hw1 : 1 ≤ w := hS.2.1
  have hzi_b : ∀ i : Fin 8, (2 / 3 : ℝ) * w ≤ z1Net θ i ∧ z1Net θ i ≤ 3 * w := fun i => by
    dsimp only [z1Net, xInp]
    split_ifs <;> (dsimp only [vec2]; constructor <;>
      linarith only [hs_b.1, hs_b.2.1, hs_b.2.2.1, hs_b.2.2.2])
  have hfi_l : ∀ i : Fin 8, (2 / 3 : ℝ) * w ^ 3 ≤ fNet θ i := fun i => by
    rw [(inCone_active_eval hC i).2.2.2.1]; nlinarith only [(hzi_b i).1, sq_nonneg w]
  have hfi_p : ∀ i : Fin 8, 0 < fNet θ i := fun i => (inCone_active_eval hC i).2.2.2.2
  have hy_eq : ∀ i : Fin 8, FMap θ i 0 = (fNet θ i) ^ ((1 : ℝ) / 3) := fun i => by
    dsimp only [FMap]; simp only [Matrix.of_apply, max_eq_right (hfi_p i).le]
  have hy_p : ∀ i : Fin 8, 0 < FMap θ i 0 := fun i => by
    rw [hy_eq i]; exact Real.rpow_pos_of_pos (hfi_p i) _
  have hy_c : ∀ i : Fin 8, (FMap θ i 0) ^ 3 = fNet θ i := fun i => by
    rw [hy_eq i]; exact cbrt_cube (hfi_p i).le
  have hg_out_eq : g_o = Matrix.of fun _ _ => gFullRaw θ 0 := HMap_mul_RGrad_eq hC
  have hgo_eq : gFullRaw θ 0 = -(1 / 2 : ℝ) * w * (r0 * z0 + r4 * z4) := by
    rw [gFullRaw_inCone hC]; rfl
  have hg1_eq : gFullRaw θ 1 = gFullRaw θ 0 := by rw [gFullRaw_inCone hC]; rfl
  have hg2_eq : gFullRaw θ 2 = -(1 / 2 : ℝ) * w ^ 2 * ((3 / 2 : ℝ) * r0 + (1 / 2 : ℝ) * r4) := by
    rw [gFullRaw_inCone hC]; rfl
  have hg3_eq : gFullRaw θ 3 = -(1 / 2 : ℝ) * w ^ 2 * ((1 / 2 : ℝ) * r0 + (3 / 2 : ℝ) * r4) := by
    rw [gFullRaw_inCone hC]; rfl
  have hr0_b := logisticResidual_bounds f0
  have hr4_b := logisticResidual_bounds f4
  have hr0f0 : r0 * f0 ≤ 1 / 3 := by
    have h3 := mul_logisticResidual_le_third (hfi_p 0).le; rw [mul_comm] at h3; exact h3
  have hr4f4 : r4 * f4 ≤ 1 / 3 := by
    have h3 := mul_logisticResidual_le_third (hfi_p 4).le; rw [mul_comm] at h3; exact h3
  have hgo_frob : frobSq g_o = (gFullRaw θ 0) ^ 2 := by
    rw [hg_out_eq]; exact frobSq_1x1 (gFullRaw θ 0)
  have hg_frob0 : frobSq (GCoh θ 0) = (gFullRaw θ 0) ^ 2 :=
    (frobSq_1x1 (gFullRaw θ 1)).trans (congrArg (· ^ 2) hg1_eq)
  have hg_frob1 : frobSq (GCoh θ 1) = (gFullRaw θ 2) ^ 2 + (gFullRaw θ 3) ^ 2 :=
    frobSq_1x2 (gFullRaw θ 2) (gFullRaw θ 3)
  have hH_coeff : ∀ i : Fin 8, 0 ≤ h2Net θ i / (3 * (FMap θ i 0) ^ 2) ∧
      h2Net θ i / (3 * (FMap θ i 0) ^ 2) ≤ 1 / 2 := fun i => by
    have ha := inCone_active_eval hC i
    have hw_p : 0 < w := by linarith only [hw1]
    have hz_p : 0 < z1Net θ i := ha.1
    refine ⟨by rw [ha.2.2.1]; exact div_nonneg (mul_nonneg hw_p.le hz_p.le) (by positivity), ?_⟩
    have hpow : (h2Net θ i / (3 * (FMap θ i 0) ^ 2)) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := by
      rw [div_pow, show (3 * (FMap θ i 0) ^ 2) ^ 3 = 27 * ((FMap θ i 0) ^ 3) ^ 2 by ring,
        hy_c i, ha.2.2.2.1, ha.2.2.1, div_le_iff₀ (by positivity)]
      have hprod : 0 ≤ w ^ 3 * (z1Net θ i) ^ 2 * ((27 / 8 : ℝ) * w - z1Net θ i) :=
        mul_nonneg (mul_nonneg (pow_nonneg hw_p.le 3) (sq_nonneg _))
          (by linarith only [(hzi_b i).2, hw1])
      linarith only [hprod, show (1 / 2 : ℝ) ^ 3 * (27 * (w ^ 2 * z1Net θ i) ^ 2) -
        (w * z1Net θ i) ^ 3 = w ^ 3 * (z1Net θ i) ^ 2 * ((27 / 8 : ℝ) * w - z1Net θ i) by ring]
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num) hpow
  have hJ1_coeff : ∀ i : Fin 8, 0 ≤ w ^ 2 / (3 * (FMap θ i 0) ^ 2) ∧
      w ^ 2 / (3 * (FMap θ i 0) ^ 2) ≤ 1 / 2 := fun i => by
    have hw_p : 0 < w := by linarith only [hw1]
    have hz_p : 0 < z1Net θ i := (inCone_active_eval hC i).1
    refine ⟨by positivity, ?_⟩
    have hpow : (w ^ 2 / (3 * (FMap θ i 0) ^ 2)) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := by
      rw [div_pow, show (3 * (FMap θ i 0) ^ 2) ^ 3 = 27 * ((FMap θ i 0) ^ 3) ^ 2 by ring,
        hy_c i, (inCone_active_eval hC i).2.2.2.1, div_le_iff₀ (by positivity)]
      ring_nf
      have hz2 : (4 / 9 : ℝ) * w ^ 2 ≤ (z1Net θ i) ^ 2 := by
        have hp := pow_le_pow_left₀ (by linarith only [hw1]) (hzi_b i).1 2
        rw [mul_pow] at hp; norm_num at hp; exact hp
      have hw4 : 0 ≤ w ^ 4 := pow_nonneg (by linarith only [hw1]) 4
      nlinarith only [mul_le_mul_of_nonneg_left hz2 hw4, hw1, hw4]
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num) hpow
  have hg0_le : |gFullRaw θ 0| ≤ 1 / 3 := by
    have hpos : 0 < w * (r0 * z0 + r4 * z4) :=
      mul_pos (by linarith only [hw1])
        (add_pos (mul_pos hr0_b.1 (inCone_active_eval hC 0).1)
          (mul_pos hr4_b.1 (inCone_active_eval hC 4).1))
    rw [hgo_eq, abs_of_neg (by linarith only [hpos])]
    have ht0 : w * (r0 * z0) ≤ r0 * f0 := by
      have h1 : w * z0 ≤ f0 := by
        have hle := le_mul_of_one_le_left
          (mul_nonneg (by linarith only [hw1]) (inCone_active_eval hC 0).1.le) hw1
        have hf_eq : f0 = w * (w * z0) := by
          have h := (inCone_active_eval hC 0).2.2.2.1; dsimp only [f0, w, z0]
          linarith only [h, show θ 0 ^ 2 * z1Net θ 0 = θ 0 * (θ 0 * z1Net θ 0) by ring]
        linarith only [hle, hf_eq]
      nlinarith only [mul_le_mul_of_nonneg_left h1 hr0_b.1.le]
    have ht4 : w * (r4 * z4) ≤ r4 * f4 := by
      have h1 : w * z4 ≤ f4 := by
        have hle := le_mul_of_one_le_left
          (mul_nonneg (by linarith only [hw1]) (inCone_active_eval hC 4).1.le) hw1
        have hf_eq : f4 = w * (w * z4) := by
          have h := (inCone_active_eval hC 4).2.2.2.1; dsimp only [f4, w, z4]
          linarith only [h, show θ 0 ^ 2 * z1Net θ 4 = θ 0 * (θ 0 * z1Net θ 4) by ring]
        linarith only [hle, hf_eq]
      nlinarith only [mul_le_mul_of_nonneg_left h1 hr4_b.1.le]
    linarith only [ht0, ht4, hr0f0, hr4f4]
  have hw2r0 : w ^ 2 * r0 ≤ 1 / 2 := by nlinarith only [hfi_l 0, hw1, sq_nonneg w, hr0f0, hr0_b.1]
  have hw2r4 : w ^ 2 * r4 ≤ 1 / 2 := by nlinarith only [hfi_l 4, hw1, sq_nonneg w, hr4f4, hr4_b.1]
  have hg1_le : frobNorm (GCoh θ 1) ≤ 1 := by
    have hsq : frobSq (GCoh θ 1) ≤ 1 := by
      rw [hg_frob1, hg2_eq, hg3_eq]
      nlinarith only [hw2r0, hw2r4, mul_nonneg (sq_nonneg w) hr0_b.1.le,
        mul_nonneg (sq_nonneg w) hr4_b.1.le]
    exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
  have hs_cap : ∑ ℓ : Fin 2, ηEp * frobNorm (GCoh θ ℓ) ≤ 2 * ηEp := by
    rw [Fin.sum_univ_two]
    have hn0 : frobNorm (GCoh θ 0) ≤ 1 / 3 := by
      rw [show frobNorm (GCoh θ 0) = Real.sqrt (frobSq (GCoh θ 0)) from rfl, hg_frob0,
        Real.sqrt_sq_eq_abs]
      exact hg0_le
    nlinarith only [hn0, hg1_le, hη_p]
  have hOp_o : frobSq (HMap θ * g_o) ≤ (3 / 2 : ℝ) ^ 2 * frobSq g_o := by
    rw [hgo_frob, hg_out_eq]
    have hsum : frobSq (HMap θ * Matrix.of fun (_ : Fin 1) (_ : Fin 1) => gFullRaw θ 0) =
        (∑ i : Fin 8, (h2Net θ i / (3 * (FMap θ i 0) ^ 2)) ^ 2) * (gFullRaw θ 0) ^ 2 := by
      dsimp only [frobSq, HMap]
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
        max_eq_right (hfi_p _).le, ← hy_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    have hbd := frobSq_col8_le (fun i => h2Net θ i / (3 * (FMap θ i 0) ^ 2))
      (B := 1 / 2) (fun i => by rw [abs_of_nonneg (hH_coeff i).1]; exact (hH_coeff i).2)
    nlinarith only [hbd, sq_nonneg (gFullRaw θ 0)]
  have hAdj : ∀ ℓ : Fin 2, frobInner R (JHid θ ℓ (GCoh θ ℓ)) = frobSq (GCoh θ ℓ) := fun ℓ => by
    rcases (by fin_cases ℓ <;> simp : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
    · rw [hg_frob0]
      dsimp only [frobInner, R, JHid, GCoh]
      simp only [Fin.sum_univ_one, Matrix.of_apply, max_eq_right (hfi_p _).le, ← hy_eq]
      have hterm : ∀ i : Fin 8,
          RGrad (FMap θ) i 0 * (θ 0 * h1Net θ i / (3 * (FMap θ i 0) ^ 2) * gFullRaw θ 1) =
          (-(1 / 8 : ℝ) * logisticResidual (fNet θ i) * h2Net θ i) * gFullRaw θ 0 := fun i => by
        have ha := inCone_active_eval hC i
        have hFne : FMap θ i 0 ≠ 0 := (hy_p i).ne'
        rw [RGrad_inCone_eq hC i, ha.2.1, ha.2.2.1, hg1_eq]; field_simp [hFne]
      change ∑ i : Fin 8, RGrad (FMap θ) i 0 *
        (θ 0 * h1Net θ i / (3 * (FMap θ i 0) ^ 2) * gFullRaw θ 1) = _
      simp only [Fin.sum_univ_eight, hterm]
      rw [((inCone_batch_same hC 0).1 (by norm_num)).2.1,
        ((inCone_batch_same hC 0).1 (by norm_num)).2.2.1,
        ((inCone_batch_same hC 1).1 (by norm_num)).2.1,
        ((inCone_batch_same hC 1).1 (by norm_num)).2.2.1,
        ((inCone_batch_same hC 2).1 (by norm_num)).2.1,
        ((inCone_batch_same hC 2).1 (by norm_num)).2.2.1,
        ((inCone_batch_same hC 3).1 (by norm_num)).2.1,
        ((inCone_batch_same hC 3).1 (by norm_num)).2.2.1,
        ((inCone_batch_same hC 4).2 (by norm_num)).2.1,
        ((inCone_batch_same hC 4).2 (by norm_num)).2.2.1,
        ((inCone_batch_same hC 5).2 (by norm_num)).2.1,
        ((inCone_batch_same hC 5).2 (by norm_num)).2.2.1,
        ((inCone_batch_same hC 6).2 (by norm_num)).2.1,
        ((inCone_batch_same hC 6).2 (by norm_num)).2.2.1,
        ((inCone_batch_same hC 7).2 (by norm_num)).2.1,
        ((inCone_batch_same hC 7).2 (by norm_num)).2.2.1, hgo_eq]
      ring
    · rw [hg_frob1]
      dsimp only [frobInner, R, JHid, GCoh]
      simp only [Fin.sum_univ_one, Matrix.of_apply,
        max_eq_right (hfi_p _).le, ← hy_eq, ↓reduceIte, one_ne_zero]
      have hterm : ∀ i : Fin 8,
          RGrad (FMap θ) i 0 * (θ 0 * θ 1 / (3 * (FMap θ i 0) ^ 2) *
            (gFullRaw θ 2 * xInp i 0 + gFullRaw θ 3 * xInp i 1)) =
          (-(1 / 8 : ℝ) * logisticResidual (fNet θ i) * w ^ 2) *
            (gFullRaw θ 2 * xInp i 0 + gFullRaw θ 3 * xInp i 1) := fun i => by
        have hFne : FMap θ i 0 ≠ 0 := (hy_p i).ne'
        rw [RGrad_inCone_eq hC i, ← hS.1]; field_simp [hFne]; ring
      change ∑ i : Fin 8, RGrad (FMap θ) i 0 * (θ 0 * θ 1 / (3 * (FMap θ i 0) ^ 2) *
        (gFullRaw θ 2 * xInp i 0 + gFullRaw θ 3 * xInp i 1)) = _
      simp only [Fin.sum_univ_eight, hterm]
      rw [((inCone_batch_same hC 0).1 (by norm_num)).2.1,
        ((inCone_batch_same hC 0).1 (by norm_num)).2.2.2.1,
        ((inCone_batch_same hC 0).1 (by norm_num)).2.2.2.2,
        ((inCone_batch_same hC 1).1 (by norm_num)).2.1,
        ((inCone_batch_same hC 1).1 (by norm_num)).2.2.2.1,
        ((inCone_batch_same hC 1).1 (by norm_num)).2.2.2.2,
        ((inCone_batch_same hC 2).1 (by norm_num)).2.1,
        ((inCone_batch_same hC 2).1 (by norm_num)).2.2.2.1,
        ((inCone_batch_same hC 2).1 (by norm_num)).2.2.2.2,
        ((inCone_batch_same hC 3).1 (by norm_num)).2.1,
        ((inCone_batch_same hC 3).1 (by norm_num)).2.2.2.1,
        ((inCone_batch_same hC 3).1 (by norm_num)).2.2.2.2,
        ((inCone_batch_same hC 4).2 (by norm_num)).2.1,
        ((inCone_batch_same hC 4).2 (by norm_num)).2.2.2.1,
        ((inCone_batch_same hC 4).2 (by norm_num)).2.2.2.2,
        ((inCone_batch_same hC 5).2 (by norm_num)).2.1,
        ((inCone_batch_same hC 5).2 (by norm_num)).2.2.2.1,
        ((inCone_batch_same hC 5).2 (by norm_num)).2.2.2.2,
        ((inCone_batch_same hC 6).2 (by norm_num)).2.1,
        ((inCone_batch_same hC 6).2 (by norm_num)).2.2.2.1,
        ((inCone_batch_same hC 6).2 (by norm_num)).2.2.2.2,
        ((inCone_batch_same hC 7).2 (by norm_num)).2.1,
        ((inCone_batch_same hC 7).2 (by norm_num)).2.2.2.1,
        ((inCone_batch_same hC 7).2 (by norm_num)).2.2.2.2, hg2_eq, hg3_eq]
      ring
  have hOp_h : ∀ ℓ : Fin 2, frobSq (JHid θ ℓ (GCoh θ ℓ)) ≤ (5 / 2 : ℝ) ^ 2 * frobSq (GCoh θ ℓ) :=
    fun ℓ => by
      rcases (by fin_cases ℓ <;> simp : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
      · rw [hg_frob0]
        have heq : frobSq (JHid θ 0 (GCoh θ 0)) =
            (∑ i : Fin 8, (h2Net θ i / (3 * (FMap θ i 0) ^ 2)) ^ 2) * (gFullRaw θ 0) ^ 2 := by
          dsimp only [frobSq, JHid, GCoh]
          simp only [Fin.sum_univ_one, Matrix.of_apply, max_eq_right (hfi_p _).le, ← hy_eq,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have ha := inCone_active_eval hC i
          rw [ha.2.1, ha.2.2.1, show fullGrad (fun i => gRaw i θ) 1 = gFullRaw θ 0 from hg1_eq]
          ring
        rw [heq]
        have hbd := frobSq_col8_le (fun i => h2Net θ i / (3 * (FMap θ i 0) ^ 2))
          (B := 1 / 2) (fun i => by rw [abs_of_nonneg (hH_coeff i).1]; exact (hH_coeff i).2)
        nlinarith only [hbd, sq_nonneg (gFullRaw θ 0)]
      · rw [hg_frob1]
        have hsum := Finset.sum_le_sum fun (i : Fin 8) (_ : i ∈ Finset.univ) => by
          have hc := hJ1_coeff i
          have hx2 : (gFullRaw θ 2 * xInp i 0 + gFullRaw θ 3 * xInp i 1) ^ 2 ≤
              (5 / 2 : ℝ) * ((gFullRaw θ 2) ^ 2 + (gFullRaw θ 3) ^ 2) := by
            dsimp only [xInp]
            split_ifs
            · dsimp only [vec2]
              nlinarith only [sq_nonneg (gFullRaw θ 2 - 3 * gFullRaw θ 3)]
            · dsimp only [vec2]
              nlinarith only [sq_nonneg (3 * gFullRaw θ 2 - gFullRaw θ 3)]
          have hc2 : (θ 0 * θ 1 / (3 * (FMap θ i 0) ^ 2)) ^ 2 ≤ 1 / 4 := by
            rw [← hS.1, ← sq]; nlinarith only [hc.1, hc.2]
          calc (θ 0 * θ 1 / (3 * (FMap θ i 0) ^ 2) *
                  (gFullRaw θ 2 * xInp i 0 + gFullRaw θ 3 * xInp i 1)) ^ 2
              = (θ 0 * θ 1 / (3 * (FMap θ i 0) ^ 2)) ^ 2 *
                  (gFullRaw θ 2 * xInp i 0 + gFullRaw θ 3 * xInp i 1) ^ 2 := by ring
            _ ≤ (1 / 4 : ℝ) * ((5 / 2 : ℝ) * ((gFullRaw θ 2) ^ 2 + (gFullRaw θ 3) ^ 2)) :=
                mul_le_mul hc2 hx2 (sq_nonneg _) (by norm_num)
        have hbd : frobSq (JHid θ 1 (GCoh θ 1)) ≤
            8 * ((1 / 4 : ℝ) * ((5 / 2 : ℝ) * ((gFullRaw θ 2) ^ 2 + (gFullRaw θ 3) ^ 2))) := by
          dsimp only [frobSq, JHid, GCoh]
          simp only [Fin.sum_univ_one, Matrix.of_apply, max_eq_right (hfi_p _).le, ← hy_eq,
            ↓reduceIte, one_ne_zero]
          change ∑ i : Fin 8, (θ 0 * θ 1 / (3 * (FMap θ i 0) ^ 2) *
            (gFullRaw θ 2 * xInp i 0 + gFullRaw θ 3 * xInp i 1)) ^ 2 ≤ _
          exact hsum.trans_eq (by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_ofNat])
        nlinarith only [hbd, sq_nonneg (gFullRaw θ 2), sq_nonneg (gFullRaw θ 3)]
  have hRb : frobNorm R ≤ 1 := by
    have hsq : frobSq R ≤ 1 := by
      dsimp only [frobSq, R]; simp only [Fin.sum_univ_one]
      have hbd := frobSq_col8_le (fun i => RGrad (FMap θ) i 0) (B := 1 / 8) fun i => by
        rw [RGrad_inCone_eq hC i]
        have hle1 : (FMap θ i 0) ^ 2 ≤ fNet θ i := by
          have hf2 : 2 ≤ fNet θ i := by
            rw [(inCone_active_eval hC i).2.2.2.1]
            have hz2 : 2 ≤ z1Net θ i := by
              dsimp only [z1Net, xInp]
              split_ifs <;> (dsimp only [vec2]; linarith only [hS.2.2.1, hS.2.2.2.1])
            nlinarith only [hw1, hz2]
          have hp3 : ((FMap θ i 0) ^ 2) ^ 3 ≤ (fNet θ i) ^ 3 := by
            rw [show ((FMap θ i 0) ^ 2) ^ 3 = ((FMap θ i 0) ^ 3) ^ 2 by ring, hy_c i]
            nlinarith only [hf2, sq_nonneg (fNet θ i)]
          exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (hfi_p i).le hp3
        rw [show -(3 / 8 : ℝ) * (FMap θ i 0) ^ 2 * logisticResidual (fNet θ i) =
          -((3 / 8 : ℝ) * ((FMap θ i 0) ^ 2 * logisticResidual (fNet θ i))) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg (by norm_num)
            (mul_nonneg (sq_nonneg _) (logisticResidual_bounds (fNet θ i)).1.le))]
        nlinarith only [mul_le_mul_of_nonneg_right hle1 (logisticResidual_bounds (fNet θ i)).1.le,
          mul_logisticResidual_le_third (hfi_p i).le]
      linarith only [hbd]
    exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
  exact ⟨hOp_o, hAdj, hOp_h, hRb, hs_cap, hg_frob0, hg_frob1, hgo_frob, hg0_le⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerOpBounds
