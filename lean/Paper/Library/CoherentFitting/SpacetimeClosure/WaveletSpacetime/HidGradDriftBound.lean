module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.TwoPhaseTraj

/-!
# `WaveletSpacetime.HidGradDriftBound`

Automatic 1-step hidden drift bound on the `θ_1`-ball (`bareMLPCESGDStep_hidDist_le_on_ball`)
under pure `L^2(μ)` data bound `R_X` and coupled step sizes.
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

private lemma m2StageZCap_affine (W : OrderKJetMotherWavelet) (m : ℕ → ℕ)
    {G_in B_b0 G_st B_bst : ℝ} (hGin : 0 ≤ G_in) (hBb0 : 0 ≤ B_b0)
    (hGst : 0 ≤ G_st) (hBbst : 0 ≤ B_bst) :
    ∀ ℓ : ℕ, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ r : ℝ, m2StageZCap W m G_in B_b0 G_st B_bst r ℓ = a * r + b
  | 0 => ⟨G_in, B_b0, hGin, hBb0, fun _ => rfl⟩
  | ℓ + 1 => by
      obtain ⟨a, b, ha, hb, hZ⟩ := m2StageZCap_affine W m hGin hBb0 hGst hBbst ℓ
      have hL := W.hL_pos.le
      exact ⟨G_st * W.L_σ * a, G_st * (|W.σ 0| * Real.sqrt (m ℓ) + W.L_σ * b) + B_bst,
        by positivity, by positivity, fun r => by dsimp [m2StageZCap]; rw [hZ r]; ring⟩

private lemma m2StageHCap_le_one_mul_add_one (W : OrderKJetMotherWavelet) (m : ℕ → ℕ)
    {G_in B_b0 G_st B_bst r : ℝ} (hGin : 0 ≤ G_in) (hBb0 : 0 ≤ B_b0)
    (hGst : 0 ≤ G_st) (hBbst : 0 ≤ B_bst) (hr : 0 ≤ r) (ℓ : ℕ) :
    m2StageHCap W m G_in B_b0 G_st B_bst r ℓ ≤
      m2StageHCap W m G_in B_b0 G_st B_bst 1 ℓ * (r + 1) := by
  obtain ⟨a, b, ha, hb, hZ⟩ := m2StageZCap_affine W m hGin hBb0 hGst hBbst ℓ
  dsimp only [m2StageHCap]; rw [hZ r, hZ 1]
  have hL := W.hL_pos.le
  have hc0 : 0 ≤ |W.σ 0| * Real.sqrt (m ℓ) := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [mul_nonneg hL ha, mul_nonneg hL hb, mul_nonneg hc0 hr, mul_nonneg (mul_nonneg hL hb) hr]

lemma bareMLPHidGradCap_nonneg (W : OrderKJetMotherWavelet) (k m : ℕ)
    {G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W : ℝ}
    (hG11 : 0 ≤ G_11) (hBb11 : 0 ≤ B_b11) (hGst1 : 0 ≤ G_st1) (hBbst1 : 0 ≤ B_bst1)
    (hRX : 0 ≤ R_X) (hBhid2 : 0 ≤ B_hid2) (hΛW : 0 ≤ Λ_W) :
    0 ≤ bareMLPHidGradCap W k m G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W := by
  dsimp only [bareMLPHidGradCap]
  have hL := W.hL_pos.le
  have hM : 0 ≤ (max 1 (W.L_σ * (G_st1 + B_hid2))) ^ (k + 1) * (W.L_σ * Λ_W * Real.sqrt 2) := by
    have h1 : (0 : ℝ) ≤ max 1 (W.L_σ * (G_st1 + B_hid2)) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hH : 0 ≤ ∑ ℓ : Fin (k + 1),
      m2StageHCap W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2) (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 ℓ.val := by
    refine Finset.sum_nonneg fun ℓ _ => ?_
    dsimp only [m2StageHCap]
    have hz := m2StageZCap_nonneg W (fun _ => m) (add_nonneg hG11 hBhid2) (add_nonneg hBb11 hBhid2)
      (add_nonneg hGst1 hBhid2) (add_nonneg hBbst1 hBhid2) zero_le_one ℓ.val
    positivity
  positivity

/-- **Automatic 1-Step Hidden Drift Bound on the `θ_1`-Ball (Pure `L^2(μ)` Data Bound, Coupled Step Sizes)**:
proves `bareMLPHidDist (bareMLPCESGDStep ... θ) θ ≤ η_hid_sc * bareMLPHidGradCap ...` deterministically
from `bareMLPCESGDStep_frob_step_bounds`, `bareMLPDeltaTrace_norm_le_of_op`, and
`m2_multistage_hidden_lipschitz_on_ball` (zero black-box `hStep_hid` premise!). -/
theorem bareMLPCESGDStep_hidDist_le_on_ball (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (hN : 1 ≤ N) (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) (θ_1 : BareMLPParam k m d C)
    {G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W η_hid_sc η₁ η_b1 η_out η_bout : ℝ}
    (η_hid η_bhid : Fin (k + 1) → ℝ)
    (hG11 : 0 ≤ G_11) (hBb11 : 0 ≤ B_b11) (hGst1 : 0 ≤ G_st1) (hBbst1 : 0 ≤ B_bst1)
    (hRX : 0 ≤ R_X) (hBhid2 : 0 ≤ B_hid2) (hΛW : 0 ≤ Λ_W) (hη_sc : 0 ≤ η_hid_sc)
    (hη₁_nn : 0 ≤ η₁) (hη₁_le : η₁ ≤ η_hid_sc)
    (hηb1_nn : 0 ≤ η_b1) (hηb1_le : η_b1 ≤ η_hid_sc)
    (hηhid_nn : ∀ ℓ, 0 ≤ η_hid ℓ) (hηhid_le : ∀ ℓ, η_hid ℓ ≤ η_hid_sc)
    (hηbhid_nn : ∀ ℓ, 0 ≤ η_bhid ℓ) (hηbhid_le : ∀ ℓ, η_bhid ℓ ≤ η_hid_sc)
    (hηout_nn : 0 ≤ η_out) (hηbout_nn : 0 ≤ η_bout)
    (hX_l2 : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ R_X ^ 2)
    (hW1_1 : ∀ v : Fin d → ℝ, vecNorm (θ_1.W₁ *ᵥ v) ≤ G_11 * vecNorm v)
    (hb1_1 : vecNorm θ_1.b₁ ≤ B_b11)
    (hWst_1 : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm (θ_1.W_hid ℓ *ᵥ v) ≤ G_st1 * vecNorm v)
    (hWstT_1 : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm ((θ_1.W_hid ℓ)ᵀ *ᵥ v) ≤ G_st1 * vecNorm v)
    (hbst_1 : ∀ ℓ : Fin (k + 1), vecNorm (θ_1.b_hid ℓ) ≤ B_bst1)
    (θ : BareMLPParam k m d C)
    (hθ_hid : bareMLPHidDist θ θ_1 ≤ B_hid2)
    (hθ_out : Real.sqrt (frobSq θ.W_out + vecNormSq θ.b_out) ≤ Λ_W) :
    bareMLPHidDist (bareMLPCESGDStep W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ) θ ≤
      η_hid_sc * bareMLPHidGradCap W k m G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hL := W.hL_pos.le
  -- Component differences bounded by `B_hid2`
  have hs_nn : 0 ≤ ∑ ℓ : Fin (k + 1),
      (frobSq (θ.W_hid ℓ - θ_1.W_hid ℓ) + vecNormSq (θ.b_hid ℓ - θ_1.b_hid ℓ)) :=
    Finset.sum_nonneg fun ℓ _ => add_nonneg (frobSq_nonneg _) (vecNormSq_nonneg _)
  have hW1_d : Real.sqrt (frobSq (θ.W₁ - θ_1.W₁)) ≤ B_hid2 :=
    (Real.sqrt_le_sqrt (by linarith [vecNormSq_nonneg (θ.b₁ - θ_1.b₁), hs_nn])).trans hθ_hid
  have hb1_d : vecNorm (θ.b₁ - θ_1.b₁) ≤ B_hid2 :=
    (Real.sqrt_le_sqrt (by linarith [frobSq_nonneg (θ.W₁ - θ_1.W₁), hs_nn])).trans hθ_hid
  have hWh_d : ∀ ℓ : Fin (k + 1), Real.sqrt (frobSq (θ.W_hid ℓ - θ_1.W_hid ℓ)) ≤ B_hid2 := fun ℓ => by
    have h1 := Finset.single_le_sum
      (f := fun r : Fin (k + 1) => frobSq (θ.W_hid r - θ_1.W_hid r) + vecNormSq (θ.b_hid r - θ_1.b_hid r))
      (fun r _ => add_nonneg (frobSq_nonneg _) (vecNormSq_nonneg _)) (Finset.mem_univ ℓ)
    have hle : frobSq (θ.W_hid ℓ - θ_1.W_hid ℓ) ≤ frobSq (θ.W₁ - θ_1.W₁) + vecNormSq (θ.b₁ - θ_1.b₁) +
        ∑ r : Fin (k + 1), (frobSq (θ.W_hid r - θ_1.W_hid r) + vecNormSq (θ.b_hid r - θ_1.b_hid r)) := by
      linarith [frobSq_nonneg (θ.W₁ - θ_1.W₁), vecNormSq_nonneg (θ.b₁ - θ_1.b₁),
        vecNormSq_nonneg (θ.b_hid ℓ - θ_1.b_hid ℓ)]
    exact (Real.sqrt_le_sqrt hle).trans hθ_hid
  have hbh_d : ∀ ℓ : Fin (k + 1), vecNorm (θ.b_hid ℓ - θ_1.b_hid ℓ) ≤ B_hid2 := fun ℓ => by
    have h1 := Finset.single_le_sum
      (f := fun r : Fin (k + 1) => frobSq (θ.W_hid r - θ_1.W_hid r) + vecNormSq (θ.b_hid r - θ_1.b_hid r))
      (fun r _ => add_nonneg (frobSq_nonneg _) (vecNormSq_nonneg _)) (Finset.mem_univ ℓ)
    have hle : vecNormSq (θ.b_hid ℓ - θ_1.b_hid ℓ) ≤ frobSq (θ.W₁ - θ_1.W₁) + vecNormSq (θ.b₁ - θ_1.b₁) +
        ∑ r : Fin (k + 1), (frobSq (θ.W_hid r - θ_1.W_hid r) + vecNormSq (θ.b_hid r - θ_1.b_hid r)) := by
      linarith [frobSq_nonneg (θ.W₁ - θ_1.W₁), vecNormSq_nonneg (θ.b₁ - θ_1.b₁),
        frobSq_nonneg (θ.W_hid ℓ - θ_1.W_hid ℓ)]
    exact (Real.sqrt_le_sqrt hle).trans hθ_hid
  -- Operator bounds at `θ`
  have hW1_op : ∀ v : Fin d → ℝ, vecNorm (θ.W₁ *ᵥ v) ≤ (G_11 + B_hid2) * vecNorm v := fun v => by
    have hsp : θ.W₁ *ᵥ v = θ_1.W₁ *ᵥ v + (θ.W₁ - θ_1.W₁) *ᵥ v := by rw [Matrix.sub_mulVec]; simp
    rw [hsp]
    exact (vecNorm_add_le _ _).trans ((add_le_add (hW1_1 v)
      ((mat_mulVec_norm_le_frob _ v).trans (mul_le_mul_of_nonneg_right hW1_d (vecNorm_nonneg v)))).trans_eq (by ring))
  have hb1_op : vecNorm θ.b₁ ≤ B_b11 + B_hid2 := by
    have hsp : θ.b₁ = θ_1.b₁ + (θ.b₁ - θ_1.b₁) := by abel
    exact (hsp ▸ vecNorm_add_le _ _).trans (add_le_add hb1_1 hb1_d)
  have hWst_op : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm (θ.W_hid ℓ *ᵥ v) ≤ (G_st1 + B_hid2) * vecNorm v :=
    fun ℓ v => by
      have hsp : θ.W_hid ℓ *ᵥ v = θ_1.W_hid ℓ *ᵥ v + (θ.W_hid ℓ - θ_1.W_hid ℓ) *ᵥ v := by rw [Matrix.sub_mulVec]; simp
      rw [hsp]
      exact (vecNorm_add_le _ _).trans ((add_le_add (hWst_1 ℓ v)
        ((mat_mulVec_norm_le_frob _ v).trans (mul_le_mul_of_nonneg_right (hWh_d ℓ) (vecNorm_nonneg v)))).trans_eq (by ring))
  have hWstT_op : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm ((θ.W_hid ℓ)ᵀ *ᵥ v) ≤ (G_st1 + B_hid2) * vecNorm v :=
    fun ℓ v => by
      have hsp : (θ.W_hid ℓ)ᵀ *ᵥ v = (θ_1.W_hid ℓ)ᵀ *ᵥ v + (θ.W_hid ℓ - θ_1.W_hid ℓ)ᵀ *ᵥ v := by
        rw [Matrix.transpose_sub, Matrix.sub_mulVec]; simp
      rw [hsp]
      have hT : Real.sqrt (frobSq (θ.W_hid ℓ - θ_1.W_hid ℓ)ᵀ) ≤ B_hid2 := by
        rw [frobSq_transpose]; exact hWh_d ℓ
      exact (vecNorm_add_le _ _).trans ((add_le_add (hWstT_1 ℓ v)
        ((mat_mulVec_norm_le_frob _ v).trans (mul_le_mul_of_nonneg_right hT (vecNorm_nonneg v)))).trans_eq (by ring))
  have hbst_op : ∀ ℓ : Fin (k + 1), vecNorm (θ.b_hid ℓ) ≤ B_bst1 + B_hid2 := fun ℓ => by
    have hsp : θ.b_hid ℓ = θ_1.b_hid ℓ + (θ.b_hid ℓ - θ_1.b_hid ℓ) := by abel
    exact (hsp ▸ vecNorm_add_le _ _).trans (add_le_add (hbst_1 ℓ) (hbh_d ℓ))
  have hWoutT_op : ∀ u : Fin C → ℝ, vecNorm ((θ.W_out)ᵀ *ᵥ u) ≤ Λ_W * vecNorm u := fun u => by
    have hT : Real.sqrt (frobSq (θ.W_out)ᵀ) ≤ Λ_W := by
      rw [frobSq_transpose]
      exact (Real.sqrt_le_sqrt (by linarith [vecNormSq_nonneg θ.b_out])).trans hθ_out
    exact (mat_mulVec_norm_le_frob _ u).trans (mul_le_mul_of_nonneg_right hT (vecNorm_nonneg u))
  -- Uniform delta bound `M_δ`
  let G_st := G_st1 + B_hid2
  let M_δ := (max 1 (W.L_σ * G_st)) ^ (k + 1) * (W.L_σ * Λ_W * Real.sqrt 2)
  have hMδ_nn : 0 ≤ M_δ := by
    have h1 : (0 : ℝ) ≤ max 1 (W.L_σ * G_st) := le_trans zero_le_one (le_max_left _ _)
    dsimp [M_δ]; positivity
  have hδ_bd : ∀ s : Fin N, ∀ ℓ : Fin (k + 2), vecNorm (bareMLPDeltaTrace W θ (X s) (y s) ℓ) ≤ M_δ := fun s ℓ => by
    have hd1 := (bareMLPDeltaTrace_norm_le_of_op W θ (X s) (y s) (add_nonneg hGst1 hBhid2) hΛW hWstT_op hWoutT_op ℓ).1
    have hg := (bareMLPLogitGrad_norm_bounds W.σ θ (X s) (y s)).2.2
    have hpow : (W.L_σ * G_st) ^ (k + 1 - ℓ.val) ≤ (max 1 (W.L_σ * G_st)) ^ (k + 1) :=
      (pow_le_pow_left₀ (mul_nonneg hL (add_nonneg hGst1 hBhid2)) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _))
    exact hd1.trans (mul_le_mul hpow (mul_le_mul_of_nonneg_left hg (mul_nonneg hL hΛW))
      (mul_nonneg (mul_nonneg hL hΛW) (vecNorm_nonneg _))
      (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))
  -- Sample-averaged `L^1` input norm bound `(1 / N) ∑ s, vecNorm (X s) ≤ R_X`
  have hX_avg : (1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (X s) ≤ R_X := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ => (1 : ℝ)) (fun s => vecNorm (X s))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_vecNorm] at hcs
    have hsq : ((1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (X s)) ^ 2 ≤ R_X ^ 2 := by
      calc ((1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (X s)) ^ 2
          = (1 / (N : ℝ) ^ 2) * (∑ s : Fin N, vecNorm (X s)) ^ 2 := by ring
        _ ≤ (1 / (N : ℝ) ^ 2) * ((N : ℝ) * ∑ s : Fin N, vecNormSq (X s)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) := by field_simp [hN_pos.ne']
        _ ≤ R_X ^ 2 := hX_l2
    exact (Real.sqrt_sq (mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => vecNorm_nonneg _))).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hRX))
  -- Forward post-activation bound at every sample `s` and stage `ℓ`
  have hh_bd : ∀ s : Fin N, ∀ ℓ : Fin (k + 1),
      vecNorm (bareMLPHTrace W.σ θ (X s) ℓ.castSucc) ≤
        m2StageHCap W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2) (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 ℓ.val *
          (vecNorm (X s) + 1) := fun s ℓ => by
    have hm2 := (m2_multistage_hidden_lipschitz_on_ball W (fun _ => m) (k + 1)
      ⟨θ.W₁.mulVecLin, θ.b₁, bareMLPStageOp θ, bareMLPStageBias θ⟩
      ⟨θ.W₁.mulVecLin, θ.b₁, bareMLPStageOp θ, bareMLPStageBias θ⟩ (X s)
      (add_nonneg hG11 hBhid2) (add_nonneg hBb11 hBhid2) (add_nonneg hGst1 hBhid2) (add_nonneg hBbst1 hBhid2)
      (vecNorm_nonneg (X s))
      (hW1_op (X s)) hb1_op
      (fun r hr v => by simp only [bareMLPStageOp, hr, ↓reduceDIte, Matrix.mulVecLin_apply]; exact hWst_op ⟨r, hr⟩ v)
      (fun r hr v => by simp only [bareMLPStageOp, hr, ↓reduceDIte, Matrix.mulVecLin_apply]; exact hWst_op ⟨r, hr⟩ v)
      (fun r hr => by simp only [bareMLPStageBias, hr, ↓reduceDIte]; exact hbst_op ⟨r, hr⟩)
      (by simp [vecNorm, vecNormSq]) (by simp [vecNorm, vecNormSq])
      (fun _ _ _ => by simp [vecNorm, vecNormSq]) (fun _ _ => by simp [vecNorm, vecNormSq])
      0 le_rfl le_rfl le_rfl le_rfl le_rfl ℓ.val (Nat.le_of_lt ℓ.isLt)).2.1
    rw [(bareMLPTrace_eq_generalStageTrace W.σ θ (X s) ℓ.castSucc).2, Fin.val_castSucc]
    exact hm2.trans (m2StageHCap_le_one_mul_add_one W (fun _ => m)
      (add_nonneg hG11 hBhid2) (add_nonneg hBb11 hBhid2) (add_nonneg hGst1 hBhid2) (add_nonneg hBbst1 hBhid2)
      (vecNorm_nonneg _) ℓ.val)
  -- Apply `bareMLPCESGDStep_frob_step_bounds`
  let θ' := bareMLPCESGDStep W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ
  obtain ⟨hS_W1, hS_b1, hS_Wh, hS_bh, _, _⟩ :=
    bareMLPCESGDStep_frob_step_bounds W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ
      hη₁_nn hηb1_nn hηhid_nn hηbhid_nn hηout_nn hηbout_nn
  have hstep_W1 : Real.sqrt (frobSq (θ'.W₁ - θ.W₁)) ≤ η_hid_sc * (M_δ * R_X) := by
    have hsum : (1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (bareMLPDeltaTrace W θ (X s) (y s) 0) * vecNorm (X s) ≤
        M_δ * R_X := by
      calc (1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (bareMLPDeltaTrace W θ (X s) (y s) 0) * vecNorm (X s)
          ≤ (1 / (N : ℝ)) * ∑ s : Fin N, M_δ * vecNorm (X s) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
                mul_le_mul_of_nonneg_right (hδ_bd s 0) (vecNorm_nonneg _)) (by positivity)
        _ = M_δ * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (X s)) := by rw [← Finset.mul_sum]; ring
        _ ≤ M_δ * R_X := mul_le_mul_of_nonneg_left hX_avg hMδ_nn
    exact hS_W1.trans (mul_le_mul hη₁_le hsum
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))) hη_sc)
  have hstep_b1 : vecNorm (θ'.b₁ - θ.b₁) ≤ η_hid_sc * M_δ := by
    have hsum : (1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (bareMLPDeltaTrace W θ (X s) (y s) 0) ≤ M_δ := by
      calc (1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (bareMLPDeltaTrace W θ (X s) (y s) 0)
          ≤ (1 / (N : ℝ)) * ∑ _s : Fin N, M_δ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hδ_bd s 0) (by positivity)
        _ = M_δ := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hN_pos.ne']
    exact hS_b1.trans (mul_le_mul hηb1_le hsum
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => vecNorm_nonneg _)) hη_sc)
  have hstep_Wh : ∀ ℓ : Fin (k + 1), Real.sqrt (frobSq (θ'.W_hid ℓ - θ.W_hid ℓ)) ≤
      η_hid_sc * (M_δ * (m2StageHCap W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
        (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 ℓ.val * (R_X + 1))) := fun ℓ => by
    let H_l := m2StageHCap W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2) (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 ℓ.val
    have hHl_nn : 0 ≤ H_l := by
      dsimp [H_l, m2StageHCap]
      have hz := m2StageZCap_nonneg W (fun _ => m) (add_nonneg hG11 hBhid2) (add_nonneg hBb11 hBhid2)
        (add_nonneg hGst1 hBhid2) (add_nonneg hBbst1 hBhid2) zero_le_one ℓ.val
      positivity
    have hsum : (1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (bareMLPDeltaTrace W θ (X s) (y s) ℓ.succ) *
        vecNorm (bareMLPHTrace W.σ θ (X s) ℓ.castSucc) ≤ M_δ * (H_l * (R_X + 1)) := by
      calc (1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (bareMLPDeltaTrace W θ (X s) (y s) ℓ.succ) *
              vecNorm (bareMLPHTrace W.σ θ (X s) ℓ.castSucc)
          ≤ (1 / (N : ℝ)) * ∑ s : Fin N, M_δ * (H_l * (vecNorm (X s) + 1)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
                mul_le_mul (hδ_bd s ℓ.succ) (hh_bd s ℓ) (vecNorm_nonneg _) hMδ_nn) (by positivity)
        _ = M_δ * (H_l * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (X s) + 1)) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
              field_simp [hN_pos.ne']
        _ ≤ M_δ * (H_l * (R_X + 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hHl_nn) hMδ_nn
    exact (hS_Wh ℓ).trans (mul_le_mul (hηhid_le ℓ) hsum
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))) hη_sc)
  have hstep_bh : ∀ ℓ : Fin (k + 1), vecNorm (θ'.b_hid ℓ - θ.b_hid ℓ) ≤ η_hid_sc * M_δ := fun ℓ => by
    have hsum : (1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (bareMLPDeltaTrace W θ (X s) (y s) ℓ.succ) ≤ M_δ := by
      calc (1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (bareMLPDeltaTrace W θ (X s) (y s) ℓ.succ)
          ≤ (1 / (N : ℝ)) * ∑ _s : Fin N, M_δ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hδ_bd s ℓ.succ) (by positivity)
        _ = M_δ := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hN_pos.ne']
    exact (hS_bh ℓ).trans (mul_le_mul (hηbhid_le ℓ) hsum
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => vecNorm_nonneg _)) hη_sc)
  -- `√(∑ x_i^2) ≤ ∑ x_i` for nonneg terms
  have hsq_le_sum_sq : ∀ (S : Finset (Fin (k + 1))) (f : Fin (k + 1) → ℝ),
      (∀ i ∈ S, 0 ≤ f i) → ∑ i ∈ S, (f i) ^ 2 ≤ (∑ i ∈ S, f i) ^ 2 := by
    classical
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      nlinarith
  have hdist_le_l1 : bareMLPHidDist θ' θ ≤
      Real.sqrt (frobSq (θ'.W₁ - θ.W₁)) + vecNorm (θ'.b₁ - θ.b₁) +
      ∑ ℓ : Fin (k + 1), (Real.sqrt (frobSq (θ'.W_hid ℓ - θ.W_hid ℓ)) + vecNorm (θ'.b_hid ℓ - θ.b_hid ℓ)) := by
    let a := Real.sqrt (frobSq (θ'.W₁ - θ.W₁))
    let b := vecNorm (θ'.b₁ - θ.b₁)
    let c := ∑ ℓ : Fin (k + 1), (Real.sqrt (frobSq (θ'.W_hid ℓ - θ.W_hid ℓ)) + vecNorm (θ'.b_hid ℓ - θ.b_hid ℓ))
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 ≤ b := vecNorm_nonneg _
    have hc : 0 ≤ c := Finset.sum_nonneg fun ℓ _ => add_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _)
    have hsum_sq : ∑ ℓ : Fin (k + 1), (frobSq (θ'.W_hid ℓ - θ.W_hid ℓ) + vecNormSq (θ'.b_hid ℓ - θ.b_hid ℓ)) ≤
        c ^ 2 := by
      calc ∑ ℓ : Fin (k + 1), (frobSq (θ'.W_hid ℓ - θ.W_hid ℓ) + vecNormSq (θ'.b_hid ℓ - θ.b_hid ℓ))
          ≤ ∑ ℓ : Fin (k + 1), (Real.sqrt (frobSq (θ'.W_hid ℓ - θ.W_hid ℓ)) + vecNorm (θ'.b_hid ℓ - θ.b_hid ℓ)) ^ 2 := by
              refine Finset.sum_le_sum fun ℓ _ => ?_
              rw [add_sq, Real.sq_sqrt (frobSq_nonneg _), sq_vecNorm]
              nlinarith [Real.sqrt_nonneg (frobSq (θ'.W_hid ℓ - θ.W_hid ℓ)), vecNorm_nonneg (θ'.b_hid ℓ - θ.b_hid ℓ)]
        _ ≤ c ^ 2 := hsq_le_sum_sq Finset.univ _ fun ℓ _ => add_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg _)
    have htot_sq : frobSq (θ'.W₁ - θ.W₁) + vecNormSq (θ'.b₁ - θ.b₁) +
        ∑ ℓ : Fin (k + 1), (frobSq (θ'.W_hid ℓ - θ.W_hid ℓ) + vecNormSq (θ'.b_hid ℓ - θ.b_hid ℓ)) ≤
        (a + b + c) ^ 2 := by
      have ha2 : a ^ 2 = frobSq (θ'.W₁ - θ.W₁) := Real.sq_sqrt (frobSq_nonneg _)
      have hb2 : b ^ 2 = vecNormSq (θ'.b₁ - θ.b₁) := sq_vecNorm _
      nlinarith
    exact (Real.sqrt_le_sqrt htot_sq).trans_eq (Real.sqrt_sq (by linarith))
  refine hdist_le_l1.trans ?_
  have hsum_ℓ : ∑ ℓ : Fin (k + 1), (Real.sqrt (frobSq (θ'.W_hid ℓ - θ.W_hid ℓ)) + vecNorm (θ'.b_hid ℓ - θ.b_hid ℓ)) ≤
      η_hid_sc * (M_δ * ((R_X + 1) * ∑ ℓ : Fin (k + 1),
        m2StageHCap W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2) (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 ℓ.val +
        ((k + 1 : ℕ) : ℝ))) := by
    calc ∑ ℓ : Fin (k + 1), (Real.sqrt (frobSq (θ'.W_hid ℓ - θ.W_hid ℓ)) + vecNorm (θ'.b_hid ℓ - θ.b_hid ℓ))
        ≤ ∑ ℓ : Fin (k + 1), (η_hid_sc * (M_δ * (m2StageHCap W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
            (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 ℓ.val * (R_X + 1))) + η_hid_sc * M_δ) :=
            Finset.sum_le_sum fun ℓ _ => add_le_add (hstep_Wh ℓ) (hstep_bh ℓ)
      _ = η_hid_sc * (M_δ * ((R_X + 1) * ∑ ℓ : Fin (k + 1),
            m2StageHCap W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2) (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 ℓ.val +
            ((k + 1 : ℕ) : ℝ))) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hfac : ∑ ℓ : Fin (k + 1), η_hid_sc * (M_δ * (m2StageHCap W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
                (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 ℓ.val * (R_X + 1))) =
                η_hid_sc * (M_δ * ((R_X + 1) * ∑ ℓ : Fin (k + 1),
                  m2StageHCap W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2) (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 ℓ.val)) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun ℓ _ => by ring
            rw [hfac]; ring
  dsimp only [bareMLPHidGradCap]
  linarith [hstep_W1, hstep_b1, hsum_ℓ]

end
end Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure
