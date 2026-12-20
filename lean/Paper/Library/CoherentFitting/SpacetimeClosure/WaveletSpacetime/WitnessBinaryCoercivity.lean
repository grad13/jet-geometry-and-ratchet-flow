module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.HidGradDriftBound

/-!
# `WaveletSpacetime.WitnessBinaryCoercivity`

Logistic residual bounds, monotonicity helpers for `m2StageZCap` / `m2StageLipCoeff`,
and binary augmented feature coercivity (`bareMLP_aug_binary_coercivity`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
  (logisticResidual binaryLogisticLoss logitProb baseResidual empiricalCELoss empiricalCELossFromProb)
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss (infoNCELoss infoNCEProb infoNCEGrad)
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (gram)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_add_le vecNorm_sub_le vecNorm_smul)
open Paper.Library.CoherentFitting.PillarNecessity.WaveletAbsorbedRatchetClosure
  (waveletDual tailOutliers waveletOutlierPairing)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (pairing)
open Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle (RatchetState RatchetFlowCocycle)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame (unifProb unifProb_mono radMatrix radRow)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopMGFPrimitives (unifProb_eq_zero_of_false)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
  (meanZeroProj meanZeroProj_zero meanZeroProj_sub vecNormSq_meanZeroProj_le abs_dot_le_vecNorm_mul)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
  (BareRandomEnsemble m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration
  Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
  Paper.Library.CoherentFitting.SpacetimeClosure.WaveletRatchetClosure
  Paper.Library.CoherentFitting.PillarNecessity.WaveletNecessityBarriers
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
  Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra
  Paper.Library.CoherentFitting.SpacetimeClosure.TemporalRatchetChain
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (bareMLPStageOp bareMLPStageBias bareMLPTrace_eq_generalStageTrace)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (base_residual_frobenius_floor_of_loss_gt logitProb_pos logitProb_sum_one)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobSq_nonneg)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (bareMLPHidDist bareMLP_hidden_lipschitz_l2_on_ball m2_multistage_hidden_lipschitz_on_ball
   m2StageZCap m2StageHCap m2StageLipCoeff m2StageZCap_nonneg m2StageLipCoeff_nonneg
   bregman_empirical_ce_trajectory_discharge frob_add_le frob_smul frobSq_transpose frobSq_mul_le)
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze
  (logisticResidual_bounds log_one_add_exp_neg_le_exp)

noncomputable section
set_option autoImplicit false

/-! ## Section 3 — Level-10 Anti-Vacuity Direct Witness Setup -/

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have hm := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hm
    linarith
  have hpow : Real.exp 1 = Real.exp (1 / 6 : ℝ) ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  exact (pow_le_pow_left₀ hpos.le h2 6).trans (by norm_num)

lemma abs_le_one_imp_logisticResidual_ge_quarter {u : ℝ} (hu : |u| ≤ 1) :
    (1 / 4 : ℝ) ≤ logisticResidual u := by
  unfold logisticResidual
  have hexp : Real.exp u ≤ 3 := (Real.exp_le_exp.mpr (abs_le.mp hu).2).trans exp_one_le_three
  rw [le_div_iff₀ (by linarith [Real.exp_pos u])]; linarith

protected lemma quarter_lt_log_three_halves : (1 / 4 : ℝ) < Real.log (3 / 2 : ℝ) := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have hm := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hm
    linarith
  have hlt : Real.exp (1 / 4 : ℝ) < 3 / 2 := lt_of_le_of_lt h2 (by norm_num)
  have hlog := Real.log_lt_log hpos hlt
  rwa [Real.log_exp] at hlog

lemma m2StageZCap_mono (W : OrderKJetMotherWavelet) (m : ℕ → ℕ)
    {G₁ B₁ Gs₁ Bst₁ G₂ B₂ Gs₂ Bst₂ r : ℝ}
    (hG1 : 0 ≤ G₁) (hB1 : 0 ≤ B₁) (hGs1 : 0 ≤ Gs₁) (hBst1 : 0 ≤ Bst₁) (hr : 0 ≤ r)
    (hG : G₁ ≤ G₂) (hB : B₁ ≤ B₂) (hGs : Gs₁ ≤ Gs₂) (hBst : Bst₁ ≤ Bst₂) :
    ∀ ℓ : ℕ, m2StageZCap W m G₁ B₁ Gs₁ Bst₁ r ℓ ≤ m2StageZCap W m G₂ B₂ Gs₂ Bst₂ r ℓ
  | 0 => by dsimp [m2StageZCap]; nlinarith
  | ℓ + 1 => by
      dsimp [m2StageZCap]
      have hz1 := m2StageZCap_nonneg W m hG1 hB1 hGs1 hBst1 hr ℓ
      have hz := m2StageZCap_mono W m hG1 hB1 hGs1 hBst1 hr hG hB hGs hBst ℓ
      have hL := W.hL_pos.le
      have hinner1 : 0 ≤ |W.σ 0| * Real.sqrt (m ℓ) + W.L_σ * m2StageZCap W m G₁ B₁ Gs₁ Bst₁ r ℓ := by positivity
      have hinner : |W.σ 0| * Real.sqrt (m ℓ) + W.L_σ * m2StageZCap W m G₁ B₁ Gs₁ Bst₁ r ℓ ≤
          |W.σ 0| * Real.sqrt (m ℓ) + W.L_σ * m2StageZCap W m G₂ B₂ Gs₂ Bst₂ r ℓ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hL)
      exact add_le_add (mul_le_mul hGs hinner hinner1 (hGs1.trans hGs)) hBst

lemma m2StageLipCoeff_mono (W : OrderKJetMotherWavelet) (m : ℕ → ℕ)
    {G₁ B₁ Gs₁ Bst₁ G₂ B₂ Gs₂ Bst₂ r : ℝ}
    (hG1 : 0 ≤ G₁) (hB1 : 0 ≤ B₁) (hGs1 : 0 ≤ Gs₁) (hBst1 : 0 ≤ Bst₁) (hr : 0 ≤ r)
    (hG : G₁ ≤ G₂) (hB : B₁ ≤ B₂) (hGs : Gs₁ ≤ Gs₂) (hBst : Bst₁ ≤ Bst₂) :
    ∀ ℓ : ℕ, m2StageLipCoeff W m G₁ B₁ Gs₁ Bst₁ r ℓ ≤ m2StageLipCoeff W m G₂ B₂ Gs₂ Bst₂ r ℓ
  | 0 => le_rfl
  | ℓ + 1 => by
      dsimp [m2StageLipCoeff, m2StageHCap]
      have hL := W.hL_pos.le
      have hl1 := m2StageLipCoeff_nonneg W m hG1 hB1 hGs1 hBst1 hr ℓ
      have hl := m2StageLipCoeff_mono W m hG1 hB1 hGs1 hBst1 hr hG hB hGs hBst ℓ
      have hz := m2StageZCap_mono W m hG1 hB1 hGs1 hBst1 hr hG hB hGs hBst ℓ
      have h1 : W.L_σ * Gs₁ * m2StageLipCoeff W m G₁ B₁ Gs₁ Bst₁ r ℓ ≤
          W.L_σ * Gs₂ * m2StageLipCoeff W m G₂ B₂ Gs₂ Bst₂ r ℓ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hGs hL) hl hl1 (mul_nonneg hL (hGs1.trans hGs))
      have h2 : |W.σ 0| * Real.sqrt (m ℓ) + W.L_σ * m2StageZCap W m G₁ B₁ Gs₁ Bst₁ r ℓ ≤
          |W.σ 0| * Real.sqrt (m ℓ) + W.L_σ * m2StageZCap W m G₂ B₂ Gs₂ Bst₂ r ℓ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hL)
      linarith

protected lemma bareMLP_aug_binary_coercivity {m : ℕ} (h_p h_n : Fin m → ℝ) :
    let H_0 : Matrix (Fin 2) (Fin (m + 1)) ℝ :=
      Matrix.of fun i => Fin.snoc (if i = 0 then h_p else h_n) (1 : ℝ)
    let μ_raw : ℝ := min (vecNormSq (h_p - h_n) / (2 * (2 + vecNormSq (h_p + h_n)))) (3 / 2 : ℝ)
    ∀ v : Fin 2 → ℝ, μ_raw * (v ⬝ᵥ v) ≤ ((H_0)ᵀ *ᵥ v) ⬝ᵥ ((H_0)ᵀ *ᵥ v) := by
  intro H_0 μ_raw v
  let a : Fin m → ℝ := h_p - h_n
  let b : Fin m → ℝ := h_p + h_n
  let x : ℝ := (v 0 - v 1) / 2
  let y : ℝ := (v 0 + v 1) / 2
  have hvv : v ⬝ᵥ v = 2 * (x ^ 2 + y ^ 2) := by
    simp only [Fin.sum_univ_two, dotProduct, x, y]; ring
  have hquad : ((H_0)ᵀ *ᵥ v) ⬝ᵥ ((H_0)ᵀ *ᵥ v) =
      vecNormSq (fun j : Fin m => x * a j + y * b j) + 4 * y ^ 2 := by
    have hsplit : (H_0)ᵀ *ᵥ v = Fin.snoc (fun j : Fin m => x * a j + y * b j) (2 * y) := by
      ext r; induction r using Fin.lastCases with
      | last => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, H_0, Fin.snoc, y]; ring
      | cast j =>
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
          H_0, Matrix.of_apply, Fin.snoc_castSucc, a, b, x, y]
        simp; ring
    rw [hsplit]; unfold dotProduct vecNormSq; rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [show (2 * y) * (2 * y) = 4 * y ^ 2 by ring]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  set t : ℝ := 1 + vecNormSq b
  have ht_pos : 0 < t := by dsimp [t]; linarith [vecNormSq_nonneg b]
  have hpt : ∀ j : Fin m, (x * a j) ^ 2 / (1 + t) ≤ (x * a j + y * b j) ^ 2 + (y * b j) ^ 2 / t := fun j => by
    rw [div_le_iff₀ (by linarith : 0 < 1 + t)]
    have hid : (t * (x * a j + y * b j) + y * b j) ^ 2 ≥ 0 := sq_nonneg _
    have hmul : t * (x * a j) ^ 2 ≤ t * (1 + t) * (x * a j + y * b j) ^ 2 + (1 + t) * (y * b j) ^ 2 := by
      nlinarith [show x * a j = (x * a j + y * b j) - y * b j by ring]
    exact le_of_mul_le_mul_left (hmul.trans_eq (by field_simp [ht_pos.ne'])) ht_pos
  have hsum : x ^ 2 * vecNormSq a / (1 + t) ≤ vecNormSq (fun j => x * a j + y * b j) + y ^ 2 * vecNormSq b / t := by
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div] at hs
    have hL : ∑ j : Fin m, (x * a j) ^ 2 = x ^ 2 * vecNormSq a := by
      unfold vecNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hR : ∑ j : Fin m, (y * b j) ^ 2 = y ^ 2 * vecNormSq b := by
      unfold vecNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rwa [hL, hR] at hs
  have hbt : y ^ 2 * vecNormSq b / t ≤ y ^ 2 := by
    rw [div_le_iff₀ ht_pos]; dsimp [t]; nlinarith [sq_nonneg y, vecNormSq_nonneg b]
  have hlow : (vecNormSq a / (2 + vecNormSq b)) * x ^ 2 + 3 * y ^ 2 ≤
      vecNormSq (fun j => x * a j + y * b j) + 4 * y ^ 2 := by
    have h1 : 1 + t = 2 + vecNormSq b := by dsimp [t]; ring
    rw [h1, show x ^ 2 * vecNormSq a / (2 + vecNormSq b) = (vecNormSq a / (2 + vecNormSq b)) * x ^ 2 by ring] at hsum
    linarith
  have hmin1 : 2 * μ_raw ≤ vecNormSq a / (2 + vecNormSq b) := by
    dsimp [a, b]
    have hm : μ_raw ≤ vecNormSq (h_p - h_n) / (2 * (2 + vecNormSq (h_p + h_n))) := min_le_left _ _
    have h0 : 2 * (vecNormSq (h_p - h_n) / (2 * (2 + vecNormSq (h_p + h_n)))) =
        vecNormSq (h_p - h_n) / (2 + vecNormSq (h_p + h_n)) := by
      field_simp [(by linarith [vecNormSq_nonneg (h_p + h_n)] : (2 + vecNormSq (h_p + h_n)) ≠ 0)]
    linarith only [hm, h0]
  have hmin2 : 2 * μ_raw ≤ 3 := by
    dsimp [μ_raw]; linarith [min_le_right (vecNormSq (h_p - h_n) / (2 * (2 + vecNormSq (h_p + h_n)))) (3 / 2 : ℝ)]
  rw [hvv, hquad]; nlinarith [sq_nonneg x, sq_nonneg y]

end
end Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure
