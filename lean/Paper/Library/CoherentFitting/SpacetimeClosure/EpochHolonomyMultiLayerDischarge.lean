module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerOpBounds

/-! # `EpochHolonomyMultiLayerDischarge` — Carry, Holonomy Push & Full `StateInv` Discharge
Pure `(M2)` dynamic discharge for `epoch_nonfrozen_second_jet_ally_arrival` on the
two-hidden-layer `relu` witness: cube-root 2nd-jet Carry bound, holonomy pushforward bound,
variance/coercivity/energy comparison, and combined `stateInv_step_discharge`. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerDischarge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (logisticResidual)
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobInner)
open Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
  (batchGrad fullGrad epochInnerTraj epochStep epochHolonomyDefect
   epoch_partition_sum_eq_full_grad epoch_macro_step_commutator_identity witnessPartition8)
open Paper.Library.CoherentFitting.SpacetimeClosure.NonFrozenSecondJetCoherentAlly (frobNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerBounds
  (wVec vec2 xInp z1Net h1Net z2Net h2Net fNet gRaw StateInv InCone piCone
   vecNormSq_four frobSq_col8_le logisticResidual_bounds mul_logisticResidual_le_third cbrt_cube)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerCone
  (stateInv_bounds inCone_of_stateInv piCone_eq_self_of_inCone gRaw_eq_of_inCone)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerAlgebra
  (batchGrad_gRaw_eq stateInv_epoch_step cbrt_carry_entry_le cbrt_hol_entry_le)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerStep
  (ηEp ηBatch FMap RGrad HMap JHid GCoh gCone gBatchRaw gFullRaw stepRaw θFStep
   ΔFOut ΔFHid ΔFCarry ΔFHol EGrad inCone_active_eval inCone_batch_same gFullRaw_inCone
   RGrad_inCone_eq HMap_mul_RGrad_eq stepRaw_eq_cone)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerOpBounds
  (stateInv_op_adj_bundle)

noncomputable section
set_option autoImplicit false

private lemma stateInv_hol_bound (θ : Fin 4 → ℝ) (hS : StateInv θ)
    (hS_next : StateInv (stepRaw θ))
    (hw_lt : θ 0 < stepRaw θ 0) (hw_hi : stepRaw θ 0 ≤ (5 / 4 : ℝ) * θ 0)
    (hu_lt : θ 2 < stepRaw θ 2) (hu_hi : stepRaw θ 2 ≤ 2 * θ 0)
    (hv_lt : θ 3 < stepRaw θ 3) (hv_hi : stepRaw θ 3 ≤ 2 * θ 0)
    (hg0_le : |gFullRaw θ 0| ≤ 1 / 3) :
    let g_batch : Fin 2 → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
      fun j u => batchGrad witnessPartition8 (fun i => gCone i u) j
    frobNorm (ΔFHol θ) ≤ 22 * vecNorm ((max ηEp ηEp / ((2 : ℕ) : ℝ)) •
      epochHolonomyDefect g_batch (max ηEp ηEp / ((2 : ℕ) : ℝ)) θ) := by
  intro g_batch
  have hη_p : 0 < ηEp := by dsimp only [ηEp]; norm_num
  have hη_le4 : ηEp ≤ 1 / 4 := by dsimp only [ηEp]; norm_num
  have hη_eq : max ηEp ηEp / ((2 : ℕ) : ℝ) = ηBatch := by
    rw [max_self]; dsimp only [ηBatch]; norm_num
  have hC := inCone_of_stateInv hS
  have hs_b := stateInv_bounds hS
  set w := θ 0
  set u := θ 2
  set v := θ 3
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
  have hr0_b := logisticResidual_bounds f0
  have hr4_b := logisticResidual_bounds f4
  have hr0f0 : r0 * f0 ≤ 1 / 3 := by
    rw [mul_comm]; exact mul_logisticResidual_le_third (inCone_active_eval hC 0).2.2.2.2.le
  have hr4f4 : r4 * f4 ≤ 1 / 3 := by
    rw [mul_comm]; exact mul_logisticResidual_le_third (inCone_active_eval hC 4).2.2.2.2.le
  have hw2r0 : w ^ 2 * r0 ≤ 1 / 2 := by nlinarith only [hfi_l 0, hw1, sq_nonneg w, hr0f0, hr0_b.1]
  have hw2r4 : w ^ 2 * r4 ≤ 1 / 2 := by nlinarith only [hfi_l 4, hw1, sq_nonneg w, hr4f4, hr4_b.1]
  have hgo_eq : gFullRaw θ 0 = -(1 / 2 : ℝ) * w * (r0 * z1Net θ 0 + r4 * z1Net θ 4) := by
    rw [gFullRaw_inCone hC]; rfl
  have hg1_eq : gFullRaw θ 1 = gFullRaw θ 0 := by rw [gFullRaw_inCone hC]; rfl
  have hg2_eq : gFullRaw θ 2 = -(1 / 2 : ℝ) * w ^ 2 * ((3 / 2 : ℝ) * r0 + (1 / 2 : ℝ) * r4) := by
    rw [gFullRaw_inCone hC]; rfl
  have hg3_eq : gFullRaw θ 3 = -(1 / 2 : ℝ) * w ^ 2 * ((1 / 2 : ℝ) * r0 + (3 / 2 : ℝ) * r4) := by
    rw [gFullRaw_inCone hC]; rfl
  have hgo_neg : gFullRaw θ 0 < 0 := by
    have hp := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (by linarith only [hw1] : 0 < w))
      (add_pos (mul_pos hr0_b.1 (inCone_active_eval hC 0).1)
        (mul_pos hr4_b.1 (inCone_active_eval hC 4).1))
    rw [hgo_eq]; linarith only [hp]
  have hg2_nn : 0 ≤ -gFullRaw θ 2 := by
    have hp := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg w))
      (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hr0_b.1.le)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hr4_b.1.le))
    rw [hg2_eq]; linarith only [hp]
  have hg3_nn : 0 ≤ -gFullRaw θ 3 := by
    have hp := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg w))
      (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hr0_b.1.le)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hr4_b.1.le))
    rw [hg3_eq]; linarith only [hp]
  rw [hη_eq]
  have hstep_sub : stepRaw θ - θFStep θ = (-ηBatch) • epochHolonomyDefect g_batch ηBatch θ := by
    have hsc := stepRaw_eq_cone hS
    have hid := epoch_macro_step_commutator_identity witnessPartition8 gCone ηBatch θ
    have h2η : ((2 : ℕ) : ℝ) * ηBatch = ηEp := by dsimp only [ηBatch]; ring
    have hcf : fullGrad (fun i => gCone i θ) = gFullRaw θ := by
      change gFullRaw (piCone θ) = gFullRaw θ; rw [piCone_eq_self_of_inCone hC]
    rw [hsc.1]
    dsimp only [θFStep]
    rw [show epochStep g_batch ηBatch θ - (θ + (-ηEp) • gFullRaw θ) =
      (epochStep g_batch ηBatch θ - θ) - (-ηEp) • gFullRaw θ by abel, hid, h2η]
    dsimp only; rw [hcf]
    ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hθf_b : w ≤ θFStep θ 0 ∧ θFStep θ 0 ≤ (5 / 4 : ℝ) * w ∧
      w / 3 ≤ θFStep θ 2 ∧ θFStep θ 2 ≤ 2 * w ∧
      w / 3 ≤ θFStep θ 3 ∧ θFStep θ 3 ≤ 2 * w ∧ θFStep θ 0 = θFStep θ 1 := by
    have hw_f : θFStep θ 0 = w + (-ηEp) * gFullRaw θ 0 := rfl
    have hu_f : θFStep θ 2 = u + (-ηEp) * gFullRaw θ 2 := rfl
    have hv_f : θFStep θ 3 = v + (-ηEp) * gFullRaw θ 3 := rfl
    have hg2_hi : -gFullRaw θ 2 ≤ 1 := by rw [hg2_eq]; nlinarith only [hw2r0, hw2r4]
    have hg3_hi : -gFullRaw θ 3 ≤ 1 := by rw [hg3_eq]; nlinarith only [hw2r0, hw2r4]
    have hgw_hi : -gFullRaw θ 0 ≤ 1 / 3 := by linarith only [(abs_le.mp hg0_le).1]
    have hgw_nn : 0 ≤ -gFullRaw θ 0 := by linarith only [hgo_neg]
    have heq1 : θFStep θ 0 = θFStep θ 1 := by
      dsimp only [θFStep]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg1_eq, hS.1]
    exact ⟨by rw [hw_f]; nlinarith only [hgw_nn, hη_p],
      by rw [hw_f]; nlinarith only [hgw_hi, hη_p, hη_le4, hw1],
      by rw [hu_f]; nlinarith only [hs_b.1, hg2_nn, hη_p],
      by rw [hu_f]; nlinarith only [hs_b.2.1, hg2_hi, hη_p, hη_le4, hw1],
      by rw [hv_f]; nlinarith only [hs_b.2.2.1, hg3_nn, hη_p],
      by rw [hv_f]; nlinarith only [hs_b.2.2.2, hg3_hi, hη_p, hη_le4, hw1], heq1⟩
  have hCf : InCone (θFStep θ) := by
    have hu_ge1 : 1 ≤ θFStep θ 2 := by
      change 1 ≤ u + (-ηEp) * gFullRaw θ 2; nlinarith only [hS.2.2.1, hg2_nn, hη_p]
    have hv_ge1 : 1 ≤ θFStep θ 3 := by
      change 1 ≤ v + (-ηEp) * gFullRaw θ 3; nlinarith only [hS.2.2.2.1, hg3_nn, hη_p]
    exact ⟨hθf_b.2.2.2.2.2.2, hθf_b.1.trans' hw1, hu_ge1, hv_ge1,
      by linarith only [hθf_b.2.1, hθf_b.2.2.1, hw1], by linarith only [hθf_b.1, hθf_b.2.2.2.1],
      by linarith only [hθf_b.2.1, hθf_b.2.2.2.2.1, hw1],
      by linarith only [hθf_b.1, hθf_b.2.2.2.2.2.1]⟩
  have hCs := inCone_of_stateInv hS_next
  set dhol := stepRaw θ - θFStep θ
  have hent : ∀ i : Fin 8, |ΔFHol θ i 0| ≤ 7 * |dhol 0| + 2 * |dhol 2| + 2 * |dhol 3| := fun i => by
    dsimp only [ΔFHol, FMap]
    simp only [Matrix.sub_apply, Matrix.of_apply,
      max_eq_right (inCone_active_eval hCs i).2.2.2.2.le,
      max_eq_right (inCone_active_eval hCf i).2.2.2.2.le]
    rw [(inCone_active_eval hCs i).2.2.2.1, (inCone_active_eval hCf i).2.2.2.1]
    set p := xInp i 0
    set q := xInp i 1
    have hpq_b : 1 / 2 ≤ p ∧ p ≤ 3 / 2 ∧ 1 / 2 ≤ q ∧ q ≤ 3 / 2 ∧ p + q = 2 := by
      dsimp only [p, q, xInp]; split_ifs <;> (dsimp only [vec2]; norm_num)
    have hzs : z1Net (stepRaw θ) i = p * stepRaw θ 2 + q * stepRaw θ 3 := by
      dsimp only [z1Net, p, q]; ring
    have hzf : z1Net (θFStep θ) i = p * θFStep θ 2 + q * θFStep θ 3 := by
      dsimp only [z1Net, p, q]; ring
    rw [hzs, hzf, show dhol 0 = stepRaw θ 0 - θFStep θ 0 from rfl,
      show dhol 2 = stepRaw θ 2 - θFStep θ 2 from rfl,
      show dhol 3 = stepRaw θ 3 - θFStep θ 3 from rfl]
    exact cbrt_hol_entry_le hw1 hpq_b.1 hpq_b.2.1 hpq_b.2.2.1 hpq_b.2.2.2.1 hpq_b.2.2.2.2
      hw_lt.le hw_hi hθf_b.1 hθf_b.2.1
      (by linarith only [hs_b.1, hu_lt]) hu_hi (by linarith only [hs_b.2.2.1, hv_lt]) hv_hi
      hθf_b.2.2.1 hθf_b.2.2.2.1 hθf_b.2.2.2.2.1 hθf_b.2.2.2.2.2.1
  have hsq : frobSq (ΔFHol θ) ≤ (22 * vecNorm dhol) ^ 2 := by
    dsimp only [frobSq]; simp only [Fin.sum_univ_one]
    have hbd := frobSq_col8_le (fun i => ΔFHol θ i 0) hent
    rw [mul_pow, sq_vecNorm, vecNormSq_four]
    have hcs : (7 * |dhol 0| + 2 * |dhol 2| + 2 * |dhol 3|) ^ 2 ≤
        57 * ((dhol 0) ^ 2 + (dhol 1) ^ 2 + (dhol 2) ^ 2 + (dhol 3) ^ 2) := by
      nlinarith only [sq_abs (dhol 0), sq_abs (dhol 2), sq_abs (dhol 3),
        sq_nonneg (2 * |dhol 0| - 7 * |dhol 2|), sq_nonneg (2 * |dhol 0| - 7 * |dhol 3|),
        sq_nonneg (|dhol 2| - |dhol 3|), sq_nonneg (dhol 1)]
    nlinarith only [hbd, hcs, sq_nonneg (dhol 0), sq_nonneg (dhol 1),
      sq_nonneg (dhol 2), sq_nonneg (dhol 3)]
  have hnorm := (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (by norm_num) (vecNorm_nonneg dhol)))
  have hneg : vecNorm dhol = vecNorm (ηBatch • epochHolonomyDefect g_batch ηBatch θ) := by
    rw [hstep_sub, vecNorm_smul, vecNorm_smul, abs_neg]
  exact hnorm.trans_eq (by rw [hneg])

private lemma stateInv_var_bound (θ : Fin 4 → ℝ) (hS : StateInv θ) :
    (∑ j : Fin 2, vecNormSq (batchGrad witnessPartition8 (fun i => gCone i θ) j)) ≤
      ((2 : ℕ) : ℝ) * (1 + 5 / 4) * vecNormSq (fullGrad (fun i => gCone i θ)) := by
  have hC := inCone_of_stateInv hS
  have hw1 : 1 ≤ θ 0 := hS.2.1
  have h2 := epoch_partition_sum_eq_full_grad witnessPartition8 (fun i => gRaw i θ)
  rw [Fin.sum_univ_two, batchGrad_gRaw_eq 0 θ, batchGrad_gRaw_eq 1 θ] at h2
  simp only [↓reduceIte, one_ne_zero] at h2
  have hcoord : ∀ k : Fin 4, (gRaw 0 θ k) ^ 2 + (gRaw 4 θ k) ^ 2 ≤ 4 * (gFullRaw θ k) ^ 2 :=
    fun k => by
      have hk := congr_fun h2 k
      have hsign : gRaw 0 θ k ≤ 0 ∧ gRaw 4 θ k ≤ 0 := by
        have hwz0 : 0 ≤ logisticResidual ((θ 0) ^ 2 * z1Net θ 0) * (θ 0 * z1Net θ 0) :=
          mul_nonneg (logisticResidual_bounds _).1.le
            (mul_nonneg (by linarith only [hw1]) (inCone_active_eval hC 0).1.le)
        have hwz4 : 0 ≤ logisticResidual ((θ 0) ^ 2 * z1Net θ 4) * (θ 0 * z1Net θ 4) :=
          mul_nonneg (logisticResidual_bounds _).1.le
            (mul_nonneg (by linarith only [hw1]) (inCone_active_eval hC 4).1.le)
        have hrw0 : 0 ≤ logisticResidual ((θ 0) ^ 2 * z1Net θ 0) * (θ 0) ^ 2 :=
          mul_nonneg (logisticResidual_bounds _).1.le (sq_nonneg _)
        have hrw4 : 0 ≤ logisticResidual ((θ 0) ^ 2 * z1Net θ 4) * (θ 0) ^ 2 :=
          mul_nonneg (logisticResidual_bounds _).1.le (sq_nonneg _)
        rw [gRaw_eq_of_inCone 0 hC, gRaw_eq_of_inCone 4 hC]
        rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with
          rfl | rfl | rfl | rfl <;> (
          simp only [Pi.smul_apply, smul_eq_mul, wVec, xInp, vec2,
            show (0 : Fin 8).val < 4 by norm_num, show ¬((4 : Fin 8).val < 4) by norm_num,
            ↓reduceIte]
          constructor <;> linarith only [hwz0, hwz4, hrw0, hrw4])
      change gRaw 0 θ k + gRaw 4 θ k = 2 * gFullRaw θ k at hk
      nlinarith only [hk, hsign.1, hsign.2]
  rw [Fin.sum_univ_two]
  change vecNormSq (gBatchRaw 0 (piCone θ)) + vecNormSq (gBatchRaw 1 (piCone θ)) ≤
    ((2 : ℕ) : ℝ) * (1 + 5 / 4) * vecNormSq (gFullRaw (piCone θ))
  rw [piCone_eq_self_of_inCone hC, gBatchRaw, gBatchRaw,
    batchGrad_gRaw_eq 0 θ, batchGrad_gRaw_eq 1 θ]
  simp only [↓reduceIte, one_ne_zero, Nat.cast_ofNat]
  rw [vecNormSq_four, vecNormSq_four, vecNormSq_four]
  linarith only [hcoord 0, hcoord 1, hcoord 2, hcoord 3, sq_nonneg (gFullRaw θ 0),
    sq_nonneg (gFullRaw θ 1), sq_nonneg (gFullRaw θ 2), sq_nonneg (gFullRaw θ 3)]

private lemma stateInv_rc_bound (θ : Fin 4 → ℝ) (hS : StateInv θ) :
    frobNorm (RGrad (FMap θ)) ≤ 2 * vecNorm (fullGrad (fun i => gCone i θ)) := by
  have hC := inCone_of_stateInv hS
  have hs_b := stateInv_bounds hS
  set w := θ 0
  set r0 := logisticResidual (fNet θ 0)
  set r4 := logisticResidual (fNet θ 4)
  have hw1 : 1 ≤ w := hS.2.1
  have hfi_p : ∀ i : Fin 8, 0 < fNet θ i := fun i => (inCone_active_eval hC i).2.2.2.2
  have hfi_h : ∀ i : Fin 8, fNet θ i ≤ 3 * w ^ 3 := fun i => by
    have hz : z1Net θ i ≤ 3 * w := by
      dsimp only [z1Net, xInp]; split_ifs <;> (dsimp only [vec2]; linarith only [hs_b.2.1, hs_b.2.2.2])
    rw [(inCone_active_eval hC i).2.2.2.1]; nlinarith only [hz, sq_nonneg w]
  have hy_c : ∀ i : Fin 8, (FMap θ i 0) ^ 3 = fNet θ i := fun i => by
    dsimp only [FMap]; simp only [Matrix.of_apply, max_eq_right (hfi_p i).le]; exact cbrt_cube (hfi_p i).le
  have hg0_eq : gFullRaw θ 0 = -(1 / 2 : ℝ) * w * (r0 * z1Net θ 0 + r4 * z1Net θ 4) := by
    rw [gFullRaw_inCone hC]; rfl
  have hg2_eq : gFullRaw θ 2 = -(1 / 2 : ℝ) * w ^ 2 * ((3 / 2 : ℝ) * r0 + (1 / 2 : ℝ) * r4) := by
    rw [gFullRaw_inCone hC]; rfl
  have hg3_eq : gFullRaw θ 3 = -(1 / 2 : ℝ) * w ^ 2 * ((1 / 2 : ℝ) * r0 + (3 / 2 : ℝ) * r4) := by
    rw [gFullRaw_inCone hC]; rfl
  have hr0_nn : 0 ≤ r0 := (logisticResidual_bounds _).1.le
  have hr4_nn : 0 ≤ r4 := (logisticResidual_bounds _).1.le
  have hcf : fullGrad (fun i => gCone i θ) = gFullRaw θ := by
    change gFullRaw (piCone θ) = gFullRaw θ; rw [piCone_eq_self_of_inCone hC]
  rw [hcf]
  have hsq : frobSq (RGrad (FMap θ)) ≤ (2 * vecNorm (gFullRaw θ)) ^ 2 := by
    dsimp only [frobSq]; simp only [Fin.sum_univ_one]
    rw [mul_pow, sq_vecNorm, vecNormSq_four, hg0_eq, hg2_eq, hg3_eq]
    have hy4_le : ∀ i : Fin 8, (FMap θ i 0) ^ 4 ≤ (9 / 2 : ℝ) * w ^ 4 := fun i => by
      have hp3 : ((FMap θ i 0) ^ 4) ^ 3 ≤ ((9 / 2 : ℝ) * w ^ 4) ^ 3 := by
        rw [show ((FMap θ i 0) ^ 4) ^ 3 = ((FMap θ i 0) ^ 3) ^ 4 by ring, hy_c i]
        have hp4 := pow_le_pow_left₀ (hfi_p i).le (hfi_h i) 4
        rw [mul_pow, ← pow_mul] at hp4; rw [mul_pow, ← pow_mul]; norm_num at hp4 ⊢
        nlinarith only [hp4, pow_nonneg (by linarith only [hw1] : 0 ≤ w) 12]
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hp3
    have hterm : ∀ i : Fin 8, (RGrad (FMap θ) i 0) ^ 2 ≤
        (81 / 128 : ℝ) * w ^ 4 * (logisticResidual (fNet θ i)) ^ 2 := fun i => by
      rw [RGrad_inCone_eq hC i, show (-(3 / 8 : ℝ) * (FMap θ i 0) ^ 2 *
        logisticResidual (fNet θ i)) ^ 2 =
        (9 / 64 : ℝ) * (FMap θ i 0) ^ 4 * (logisticResidual (fNet θ i)) ^ 2 by ring]
      nlinarith only [hy4_le i, sq_nonneg (logisticResidual (fNet θ i))]
    have hs := Finset.sum_le_sum fun (i : Fin 8) (_ : i ∈ Finset.univ) => hterm i
    simp only [Fin.sum_univ_eight] at hs
    rw [((inCone_batch_same hC 1).1 (by norm_num)).2.1,
      ((inCone_batch_same hC 2).1 (by norm_num)).2.1,
      ((inCone_batch_same hC 3).1 (by norm_num)).2.1,
      ((inCone_batch_same hC 5).2 (by norm_num)).2.1,
      ((inCone_batch_same hC 6).2 (by norm_num)).2.1,
      ((inCone_batch_same hC 7).2 (by norm_num)).2.1] at hs
    have hs' : (∑ i : Fin 8, (RGrad (FMap θ) i 0) ^ 2) ≤ (81 / 32 : ℝ) * w ^ 4 * (r0 ^ 2 + r4 ^ 2) := by
      rw [Fin.sum_univ_eight]
      linarith only [hs, show (81 / 32 : ℝ) * w ^ 4 * (r0 ^ 2 + r4 ^ 2) =
        4 * ((81 / 128 : ℝ) * w ^ 4 * r0 ^ 2) + 4 * ((81 / 128 : ℝ) * w ^ 4 * r4 ^ 2) by ring]
    have hw4_nn : 0 ≤ w ^ 4 := pow_nonneg (by linarith only [hw1]) 4
    have hz0_l : (2 / 3 : ℝ) * w ≤ z1Net θ 0 := by
      dsimp only [z1Net, xInp]; simp only [show (0 : Fin 8).val < 4 by norm_num, ↓reduceIte]
      dsimp only [vec2]; linarith only [hs_b.1, hs_b.2.2.1]
    have hz4_l : (2 / 3 : ℝ) * w ≤ z1Net θ 4 := by
      dsimp only [z1Net, xInp]; simp only [show ¬((4 : Fin 8).val < 4) by norm_num, ↓reduceIte]
      dsimp only [vec2]; linarith only [hs_b.1, hs_b.2.2.1]
    have hsum_lo : (2 / 3 : ℝ) * w * (r0 + r4) ≤ r0 * z1Net θ 0 + r4 * z1Net θ 4 := by
      nlinarith only [hz0_l, hz4_l, hr0_nn, hr4_nn]
    have hsum_sq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hw1]))
      (add_nonneg hr0_nn hr4_nn)) hsum_lo 2
    rw [mul_pow, mul_pow] at hsum_sq; norm_num at hsum_sq
    have hg0_sq : (1 / 9 : ℝ) * w ^ 4 * (r0 + r4) ^ 2 ≤
        (-(1 / 2 : ℝ) * w * (r0 * z1Net θ 0 + r4 * z1Net θ 4)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hsum_sq (by positivity : 0 ≤ (1 / 4 : ℝ) * w ^ 2)
      rw [show (1 / 4 : ℝ) * w ^ 2 * ((4 / 9 : ℝ) * w ^ 2 * (r0 + r4) ^ 2) =
          (1 / 9 : ℝ) * w ^ 4 * (r0 + r4) ^ 2 by ring,
        show (1 / 4 : ℝ) * w ^ 2 * (r0 * z1Net θ 0 + r4 * z1Net θ 4) ^ 2 =
          (-(1 / 2 : ℝ) * w * (r0 * z1Net θ 0 + r4 * z1Net θ 4)) ^ 2 by ring] at hm
      exact hm
    nlinarith only [hs', hg0_sq, sq_nonneg (gFullRaw θ 1),
      mul_nonneg hw4_nn (mul_nonneg hr0_nn hr4_nn),
      mul_nonneg hw4_nn (sq_nonneg r0), mul_nonneg hw4_nn (sq_nonneg r4)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (by norm_num) (vecNorm_nonneg _)))

lemma stateInv_step_discharge (θ : Fin 4 → ℝ) (hS : StateInv θ) :
    let g_batch : Fin 2 → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
      fun j u => batchGrad witnessPartition8 (fun i => gCone i u) j
    let g_full : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun u => fullGrad (fun i => gCone i u)
    let R := RGrad (FMap θ)
    let g_o := (HMap θ)ᵀ * R
    StateInv (stepRaw θ) ∧ stepRaw θ = epochStep g_batch (max ηEp ηEp / ((2 : ℕ) : ℝ)) θ ∧
    FMap (stepRaw θ) = FMap θ + ((-ηEp) • (HMap θ * g_o) + ΔFHid θ + ΔFCarry θ + ΔFHol θ) ∧
    0 ≤ EGrad θ ∧ frobSq (HMap θ * g_o) ≤ (3 / 2 : ℝ) ^ 2 * frobSq g_o ∧
    (∀ ℓ : Fin 2, frobInner R (JHid θ ℓ (GCoh θ ℓ)) = frobSq (GCoh θ ℓ)) ∧
    (∀ ℓ : Fin 2, frobSq (JHid θ ℓ (GCoh θ ℓ)) ≤ (5 / 2 : ℝ) ^ 2 * frobSq (GCoh θ ℓ)) ∧
    frobNorm R ≤ 1 ∧ ∑ ℓ : Fin 2, ηEp * frobNorm (GCoh θ ℓ) ≤ 1 / 128 ∧
    frobNorm (ΔFCarry θ) ≤ 128 * (∑ ℓ : Fin 2, ηEp * frobNorm (GCoh θ ℓ)) ^ 2 ∧
    ΔFHid θ = (∑ ℓ : Fin 2, (-ηEp) • JHid θ ℓ (GCoh θ ℓ)) + 0 ∧
    (7 / 6 : ℝ) * EGrad θ ≤ ∑ ℓ : Fin 2, frobSq (GCoh θ ℓ) ∧
    frobNorm (0 : Matrix (Fin 8) (Fin 1) ℝ) ≤ (0 : ℝ) * (0 : ℝ) ∧
    (1 : ℝ) * ((0 : ℝ) * (0 : ℝ)) ≤ (1 / 8 : ℝ) * (ηEp * (7 / 6 : ℝ) * EGrad θ) ∧
    4 * (5 : ℝ) * ((0 : ℝ) * (0 : ℝ)) ^ 2 ≤ (1 / 16 : ℝ) * (ηEp * (7 / 6 : ℝ) * EGrad θ) ∧
    (∑ j : Fin 2, vecNormSq (g_batch j θ)) ≤ ((2 : ℕ) : ℝ) * (1 + 5 / 4) * vecNormSq (g_full θ) ∧
    frobNorm (ΔFHol θ) ≤ 22 * vecNorm ((max ηEp ηEp / ((2 : ℕ) : ℝ)) •
      epochHolonomyDefect g_batch (max ηEp ηEp / ((2 : ℕ) : ℝ)) θ) ∧
    frobNorm R ≤ 2 * vecNorm (g_full θ) ∧
    max ηEp ηEp * vecNormSq (g_full θ) ≤
      4 * (ηEp * frobSq g_o + ηEp * (7 / 6 : ℝ) * EGrad θ) := by
  intro g_batch g_full R g_o
  have hη_p : 0 < ηEp := by dsimp only [ηEp]; norm_num
  have hη_b_p : 0 < ηBatch := by dsimp only [ηBatch, ηEp]; norm_num
  have hη_b_64 : ηBatch ≤ 1 / 64 := by dsimp only [ηBatch, ηEp]; norm_num
  have hη_eq : max ηEp ηEp / ((2 : ℕ) : ℝ) = ηBatch := by
    rw [max_self]; dsimp only [ηBatch]; norm_num
  have hC := inCone_of_stateInv hS
  have hs_b := stateInv_bounds hS
  have hsr_eq : stepRaw θ = θ - ηBatch • (fun j u => batchGrad witnessPartition8 (fun i => gRaw i u) j) 0 θ -
      ηBatch • (fun j u => batchGrad witnessPartition8 (fun i => gRaw i u) j) 1
        (θ - ηBatch • (fun j u => batchGrad witnessPartition8 (fun i => gRaw i u) j) 0 θ) := by
    simp only [stepRaw, epochStep, epochInnerTraj, gBatchRaw, show (0 : ℕ) < 2 by norm_num,
      show (1 : ℕ) < 2 by norm_num, ↓reduceDIte]; rfl
  obtain ⟨_, hS_next, hw_lt, hw_hi, hu_lt, hu_hi, hv_lt, hv_hi, _⟩ :=
    stateInv_epoch_step hS hη_b_p hη_b_64
  rw [← hsr_eq] at hS_next hw_lt hw_hi hu_lt hu_hi hv_lt hv_hi
  obtain ⟨hOp_o, hAdj, hOp_h, hRb, hs_cap, hg_frob0, hg_frob1, hgo_frob, hg0_le⟩ :=
    stateInv_op_adj_bundle hS
  set w := θ 0
  set u := θ 2
  set v := θ 3
  set z0 := z1Net θ 0
  set z4 := z1Net θ 4
  set f0 := fNet θ 0
  set f4 := fNet θ 4
  set r0 := logisticResidual f0
  set r4 := logisticResidual f4
  have hw1 : 1 ≤ w := hS.2.1
  have hzi_b : ∀ i : Fin 8, (2 / 3 : ℝ) * w ≤ z1Net θ i ∧ z1Net θ i ≤ 3 * w := fun i => by
    dsimp only [z1Net, xInp]
    split_ifs <;> (dsimp only [vec2]; constructor <;> linarith only [hs_b.1, hs_b.2.1, hs_b.2.2.1, hs_b.2.2.2])
  have hfi_l : ∀ i : Fin 8, (2 / 3 : ℝ) * w ^ 3 ≤ fNet θ i := fun i => by
    rw [(inCone_active_eval hC i).2.2.2.1]; nlinarith only [(hzi_b i).1, sq_nonneg w]
  have hfi_p : ∀ i : Fin 8, 0 < fNet θ i := fun i => (inCone_active_eval hC i).2.2.2.2
  have hy_eq : ∀ i : Fin 8, FMap θ i 0 = (fNet θ i) ^ ((1 : ℝ) / 3) := fun i => by
    dsimp only [FMap]; simp only [Matrix.of_apply, max_eq_right (hfi_p i).le]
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
  have hw2r0 : w ^ 2 * r0 ≤ 1 / 2 := by nlinarith only [hfi_l 0, hw1, sq_nonneg w, hr0f0, hr0_b.1]
  have hw2r4 : w ^ 2 * r4 ≤ 1 / 2 := by nlinarith only [hfi_l 4, hw1, sq_nonneg w, hr4f4, hr4_b.1]
  have hgo_neg : gFullRaw θ 0 < 0 := by
    have hp := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (by linarith only [hw1] : 0 < w))
      (add_pos (mul_pos hr0_b.1 (inCone_active_eval hC 0).1)
        (mul_pos hr4_b.1 (inCone_active_eval hC 4).1))
    rw [hgo_eq]; linarith only [hp]
  have hg2_nn : 0 ≤ -gFullRaw θ 2 := by
    have hp := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg w))
      (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hr0_b.1.le)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hr4_b.1.le))
    rw [hg2_eq]; linarith only [hp]
  have hg3_nn : 0 ≤ -gFullRaw θ 3 := by
    have hp := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg w))
      (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hr0_b.1.le)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hr4_b.1.le))
    rw [hg3_eq]; linarith only [hp]
  have hCb : frobNorm (ΔFCarry θ) ≤ 128 * (∑ ℓ : Fin 2, ηEp * frobNorm (GCoh θ ℓ)) ^ 2 := by
    set s := ∑ ℓ : Fin 2, ηEp * frobNorm (GCoh θ ℓ)
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ => mul_nonneg hη_p.le (Real.sqrt_nonneg _)
    have hs_hi : s ≤ 1 / 128 := hs_cap.trans (by dsimp only [ηEp]; norm_num)
    set dw := -ηEp * gFullRaw θ 0
    set du := -ηEp * gFullRaw θ 2
    set dv := -ηEp * gFullRaw θ 3
    have hdw0 : 0 ≤ dw := by dsimp only [dw]; nlinarith only [hη_p, hgo_neg]
    have hdu0 : 0 ≤ du := by dsimp only [du]; nlinarith only [hη_p, hg2_nn]
    have hdv0 : 0 ≤ dv := by dsimp only [dv]; nlinarith only [hη_p, hg3_nn]
    have hdw_le : dw ≤ s := by
      have hs0 : s = ηEp * frobNorm (GCoh θ 0) + ηEp * frobNorm (GCoh θ 1) := Fin.sum_univ_two _
      have hn0 : frobNorm (GCoh θ 0) = |gFullRaw θ 0| := by
        rw [show frobNorm (GCoh θ 0) = Real.sqrt (frobSq (GCoh θ 0)) from rfl, hg_frob0,
          Real.sqrt_sq_eq_abs]
      have hdw_eq : dw = ηEp * |gFullRaw θ 0| := by
        dsimp only [dw]; rw [abs_of_neg hgo_neg]; ring
      have hnn1 : 0 ≤ ηEp * frobNorm (GCoh θ 1) := mul_nonneg hη_p.le (Real.sqrt_nonneg _)
      rw [hs0, hn0, hdw_eq]; linarith only [hnn1]
    have hduv_le : ∀ i : Fin 8, du * xInp i 0 + dv * xInp i 1 ≤ 2 * s := fun i => by
      have hsq1 : (du * xInp i 0 + dv * xInp i 1) ^ 2 ≤ (5 / 2 : ℝ) * (du ^ 2 + dv ^ 2) := by
        dsimp only [xInp]
        split_ifs
        · dsimp only [vec2]; nlinarith only [sq_nonneg (du - 3 * dv)]
        · dsimp only [vec2]; nlinarith only [sq_nonneg (3 * du - dv)]
      have hnorm1 : du ^ 2 + dv ^ 2 = (ηEp * frobNorm (GCoh θ 1)) ^ 2 := by
        dsimp only [du, dv]
        rw [mul_pow, mul_pow, mul_pow, show frobNorm (GCoh θ 1) ^ 2 = frobSq (GCoh θ 1) from
          Real.sq_sqrt (by rw [hg_frob1]; positivity), hg_frob1]; ring
      have hle1 : ηEp * frobNorm (GCoh θ 1) ≤ s := by
        have hnn0 : 0 ≤ ηEp * frobNorm (GCoh θ 0) := mul_nonneg hη_p.le (Real.sqrt_nonneg _)
        rw [show s = ηEp * frobNorm (GCoh θ 0) + ηEp * frobNorm (GCoh θ 1) from Fin.sum_univ_two _]
        linarith only [hnn0]
      have hsq2 : (du * xInp i 0 + dv * xInp i 1) ^ 2 ≤ (2 * s) ^ 2 := by
        rw [hnorm1] at hsq1
        have hp : (ηEp * frobNorm (GCoh θ 1)) ^ 2 ≤ s ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hη_p.le (Real.sqrt_nonneg _)) hle1 2
        linarith only [hsq1, hp, sq_nonneg s, show (2 * s) ^ 2 = 4 * s ^ 2 by ring]
      nlinarith only [hsq2, hs_nn]
    have hcent : ∀ i : Fin 8, |ΔFCarry θ i 0| ≤ 36 * s ^ 2 := fun i => by
      have ha := inCone_active_eval hC i
      set zi := z1Net θ i
      set dzi := du * xInp i 0 + dv * xInp i 1
      have hdzi0 : 0 ≤ dzi := by
        dsimp only [dzi, xInp]; split_ifs <;> (dsimp only [vec2]; linarith only [hdu0, hdv0])
      have hθf_z1 : z1Net (θFStep θ) i = zi + dzi := by
        dsimp only [θFStep, z1Net, zi, dzi, du, dv]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hθf_h1 : h1Net (θFStep θ) i = zi + dzi := by
        rw [h1Net, hθf_z1]; exact max_eq_right (by linarith only [(hzi_b i).1, hw1, hdzi0])
      have hθf_w : θFStep θ 0 = w + dw ∧ θFStep θ 1 = w + dw := by
        constructor
        · dsimp only [θFStep, dw, w]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        · dsimp only [θFStep, dw, w]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg1_eq, hS.1]
      have hθf_h2 : h2Net (θFStep θ) i = (w + dw) * (zi + dzi) := by
        rw [h2Net, z2Net, hθf_h1, hθf_w.2]
        exact max_eq_right (mul_nonneg (by linarith only [hw1, hdw0])
          (by linarith only [(hzi_b i).1, hw1, hdzi0]))
      have hθf_f : fNet (θFStep θ) i = fNet θ i + (2 * dw * w * zi + w ^ 2 * dzi) +
          (dw * dw * zi + 2 * dw * w * dzi + dw * dw * dzi) := by
        rw [fNet, hθf_w.1, hθf_h2, ha.2.2.2.1]; ring
      have hθf_nn : 0 ≤ fNet (θFStep θ) i := by
        rw [fNet, hθf_w.1, hθf_h2]
        exact mul_nonneg (by linarith only [hw1, hdw0])
          (mul_nonneg (by linarith only [hw1, hdw0]) (by linarith only [(hzi_b i).1, hw1, hdzi0]))
      have hlin_eq : (ΔFOut θ + ΔFHid θ) i 0 =
          (2 * dw * w * zi + w ^ 2 * dzi) / (3 * (FMap θ i 0) ^ 2) := by
        dsimp only [ΔFOut, ΔFHid]
        rw [Fin.sum_univ_two, show (HMap θ)ᵀ * RGrad (FMap θ) =
          Matrix.of fun _ _ => gFullRaw θ 0 from hg_out_eq]
        dsimp only [HMap, JHid, GCoh]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.of_apply, smul_eq_mul, max_eq_right (hfi_p i).le, ← hy_eq i,
          ↓reduceIte, one_ne_zero, ha.2.1, ha.2.2.1, ← hS.1,
          show fullGrad (fun i => gRaw i θ) = gFullRaw θ from rfl, hg1_eq]
        dsimp only [dw, du, dv, dzi]; ring
      have hcar_eq : ΔFCarry θ i 0 =
          (fNet θ i + (2 * dw * w * zi + w ^ 2 * dzi) +
            (dw * dw * zi + 2 * dw * w * dzi + dw * dw * dzi)) ^ ((1 : ℝ) / 3) -
          ((fNet θ i) ^ ((1 : ℝ) / 3) +
            (2 * dw * w * zi + w ^ 2 * dzi) / (3 * ((fNet θ i) ^ ((1 : ℝ) / 3)) ^ 2)) := by
        dsimp only [ΔFCarry, FMap]
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
          max_eq_right hθf_nn, max_eq_right (hfi_p i).le]
        rw [add_assoc ((fNet θ i) ^ ((1 : ℝ) / 3)) (ΔFOut θ i 0) (ΔFHid θ i 0),
          show ΔFOut θ i 0 + ΔFHid θ i 0 = (ΔFOut θ + ΔFHid θ) i 0 from rfl,
          hlin_eq, hθf_f, hy_eq i]
      rw [hcar_eq]
      exact cbrt_carry_entry_le hw1 (hzi_b i).1 (hzi_b i).2 ha.2.2.2.1
        hdw0 hdzi0 hdw_le (hduv_le i) hs_hi
    have hsq : frobSq (ΔFCarry θ) ≤ (128 * s ^ 2) ^ 2 := by
      dsimp only [frobSq]; simp only [Fin.sum_univ_one]
      nlinarith only [frobSq_col8_le (fun i => ΔFCarry θ i 0) hcent, pow_nonneg hs_nn 4]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hHol_p : frobNorm (ΔFHol θ) ≤ 22 * vecNorm ((max ηEp ηEp / ((2 : ℕ) : ℝ)) •
      epochHolonomyDefect g_batch (max ηEp ηEp / ((2 : ℕ) : ℝ)) θ) :=
    stateInv_hol_bound θ hS hS_next hw_lt hw_hi hu_lt hu_hi hv_lt hv_hi hg0_le
  have hvar : (∑ j : Fin 2, vecNormSq (g_batch j θ)) ≤
      ((2 : ℕ) : ℝ) * (1 + 5 / 4) * vecNormSq (g_full θ) := stateInv_var_bound θ hS
  have hRC : frobNorm R ≤ 2 * vecNorm (g_full θ) := stateInv_rc_bound θ hS
  have hg1_cmp : (1 / 6 : ℝ) * (gFullRaw θ 0) ^ 2 ≤ frobSq (GCoh θ 1) ∧
      frobSq (GCoh θ 1) ≤ (45 / 8 : ℝ) * (gFullRaw θ 0) ^ 2 := by
    rw [hg_frob1, hgo_eq, hg2_eq, hg3_eq]
    have hsum_hi : r0 * z0 + r4 * z4 ≤ 3 * w * (r0 + r4) := by
      have h0 := mul_le_mul_of_nonneg_left (hzi_b 0).2 hr0_b.1.le
      have h4 := mul_le_mul_of_nonneg_left (hzi_b 4).2 hr4_b.1.le
      linarith only [h0, h4, show r0 * (3 * w) + r4 * (3 * w) = 3 * w * (r0 + r4) by ring]
    have hsum_lo : (2 / 3 : ℝ) * w * (r0 + r4) ≤ r0 * z0 + r4 * z4 := by
      have h0 := mul_le_mul_of_nonneg_left (hzi_b 0).1 hr0_b.1.le
      have h4 := mul_le_mul_of_nonneg_left (hzi_b 4).1 hr4_b.1.le
      linarith only [h0, h4, show r0 * ((2 / 3 : ℝ) * w) + r4 * ((2 / 3 : ℝ) * w) =
        (2 / 3 : ℝ) * w * (r0 + r4) by ring]
    have hnn_lhs : 0 ≤ r0 * z0 + r4 * z4 :=
      add_nonneg (mul_nonneg hr0_b.1.le (inCone_active_eval hC 0).1.le)
        (mul_nonneg hr4_b.1.le (inCone_active_eval hC 4).1.le)
    have hnn_lo : 0 ≤ (2 / 3 : ℝ) * w * (r0 + r4) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hw1]))
        (add_nonneg hr0_b.1.le hr4_b.1.le)
    have hsq_hi := pow_le_pow_left₀ hnn_lhs hsum_hi 2
    have hsq_lo := pow_le_pow_left₀ hnn_lo hsum_lo 2
    rw [mul_pow, mul_pow] at hsq_hi hsq_lo
    norm_num at hsq_hi hsq_lo
    have hw4_nn : 0 ≤ w ^ 4 := pow_nonneg (by linarith only [hw1]) 4
    exact ⟨by nlinarith only [hsq_hi, hw4_nn, sq_nonneg (r0 - r4)],
      by nlinarith only [hsq_lo, hw4_nn, mul_nonneg hr0_b.1.le hr4_b.1.le]⟩
  have hfsq_nn : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), 0 ≤ frobSq A :=
    fun A => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hzero_frob : frobNorm (0 : Matrix (Fin 8) (Fin 1) ℝ) = 0 := by unfold frobNorm frobSq; simp
  refine ⟨hS_next, by rw [hη_eq]; exact (stepRaw_eq_cone hS).1,
    by dsimp only [ΔFCarry, ΔFHol, ΔFOut]; abel, hfsq_nn _, hOp_o, hAdj, hOp_h, hRb,
    hs_cap.trans (by dsimp only [ηEp]; norm_num), hCb, (add_zero _).symm,
    by rw [Fin.sum_univ_two, hg_frob0]; dsimp only [EGrad]; rw [hgo_frob]; linarith only [hg1_cmp.1],
    by rw [hzero_frob]; norm_num,
    by rw [zero_mul, mul_zero]
       exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hη_p.le (by norm_num)) (hfsq_nn _)),
    by rw [zero_mul, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
       exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hη_p.le (by norm_num)) (hfsq_nn _)),
    hvar, hHol_p, hRC, ?_⟩
  have hcf : g_full θ = gFullRaw θ := by
    change gFullRaw (piCone θ) = gFullRaw θ; rw [piCone_eq_self_of_inCone hC]
  rw [max_self, hcf, vecNormSq_four, hg1_eq,
    add_assoc _ (gFullRaw θ 2 ^ 2) (gFullRaw θ 3 ^ 2), ← hg_frob1]
  dsimp only [EGrad]; rw [hgo_frob]
  nlinarith only [hg1_cmp.2, sq_nonneg (gFullRaw θ 0), hη_p]

end
end Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerDischarge
