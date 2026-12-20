module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.TwoPhaseDischarge
public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.ProbabilisticClosure
public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.WitnessPhaseOneInit

/-!
# `WaveletSpacetime.UniversalM2Witness`

Phase-II witness parameter construction (`witness_phase2_params_exist`), direct Level-10
anti-vacuity instantiation (`two_phase_nonlazy_full_trajectory_discharge_witness`), and the
universal `(M2)` arbitrary-depth witness (`wavelet_spacetime_universal_m2_witness`).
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
  (meanZeroProj meanZeroProj_zero meanZeroProj_sub vecNormSq_meanZeroProj_le abs_dot_le_vecNorm_mul subsetEntropy)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
  (BareRandomEnsemble m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration
  Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
  Paper.Library.CoherentFitting.SpacetimeClosure.WaveletRatchetClosure
  Paper.Library.CoherentFitting.PillarNecessity.WaveletNecessityBarriers
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
  Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra
  Paper.Library.CoherentFitting.SpacetimeClosure.TemporalRatchetChain
  Paper.Library.CoherentFitting.SpacetimeClosure.MultihopWaveletIgnition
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

private lemma witness_phase2_params_exist (W : OrderKJetMotherWavelet) (k : ℕ)
    {Δ_1 G_11 B_b11 G_st1 B_bst1 Λ_0 L_1 W_out1 μ_act c_U : ℝ}
    (hΔ1 : 0 < Δ_1) (hG11 : 0 ≤ G_11) (hBb11 : 0 ≤ B_b11) (hGst1 : 0 ≤ G_st1) (hBbst1 : 0 ≤ B_bst1)
    (hΛ0 : 0 ≤ Λ_0) (hL1 : 0 ≤ L_1) (hWout1 : 0 ≤ W_out1) (hμ_act : 0 < μ_act) (hcU : 0 < c_U) :
    let c_act : ℝ := (1 - (1 / 2 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
    let Λ_W1 : ℝ := W_out1 + Real.sqrt ((4 * L_1 / c_act + 1) * (4 * L_1))
    ∃ (B_H2 B_hid2 η_out_II η_hid_II : ℝ),
      0 < B_H2 ∧ 0 < B_hid2 ∧ 0 < η_out_II ∧ η_out_II ≤ 1 ∧ 0 < η_hid_II ∧
      B_H2 ≤ (1 / 4 : ℝ) * Real.sqrt μ_act ∧
      ((0 : ℝ) + B_H2) ^ 2 * 2 ≤ (1 / 2 : ℝ) ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U) ∧
      B_hid2 ≤ Δ_1 / 2 ∧
      (W.L_σ * m2StageLipCoeff W (fun _ => 2) (G_11 + B_hid2) (B_b11 + B_hid2)
        (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt ((1 : ℝ) ^ 2 + 1)) * B_hid2 ≤ B_H2 ∧
      η_out_II * 2 * (Λ_0 + B_H2) ^ 2 ≤ 1 / 2 ∧
      η_out_II * (Λ_0 + B_H2) * Real.sqrt 2 ≤ 1 ∧
      (4 * L_1 / c_act + 1) * (η_hid_II * bareMLPHidGradCap W k 2 G_11 B_b11 G_st1 B_bst1 1 B_hid2 Λ_W1) ≤
        η_out_II * B_hid2 ∧
      Real.sqrt 2 * ((W.L_σ * m2StageLipCoeff W (fun _ => 2) (G_11 + B_hid2) (B_b11 + B_hid2)
        (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt ((1 : ℝ) ^ 2 + 1)) * (Λ_W1 + 1) *
        bareMLPHidGradCap W k 2 G_11 B_b11 G_st1 B_bst1 1 B_hid2 Λ_W1) * η_hid_II ≤ (η_out_II / 8) * c_act ∧
      2 * ((W.L_σ * m2StageLipCoeff W (fun _ => 2) (G_11 + B_hid2) (B_b11 + B_hid2)
        (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt ((1 : ℝ) ^ 2 + 1)) * (Λ_W1 + 1) *
        bareMLPHidGradCap W k 2 G_11 B_b11 G_st1 B_bst1 1 B_hid2 Λ_W1) ^ 2 * η_hid_II ^ 2 ≤
        (η_out_II / 8) * c_act := by
  intro c_act Λ_W1
  have hc_act_pos : 0 < c_act := by dsimp [c_act]; positivity
  have hΛW1_nn : 0 ≤ Λ_W1 := add_nonneg hWout1 (Real.sqrt_nonneg _)
  let B_H2 : ℝ := min ((1 / 4 : ℝ) * Real.sqrt μ_act) ((1 / 4 : ℝ) * Real.sqrt (μ_act * c_U))
  have hBH2_pos : 0 < B_H2 := lt_min (by positivity) (by positivity)
  have hLeakCap : ((0 : ℝ) + B_H2) ^ 2 * 2 ≤ (1 / 2 : ℝ) ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U) := by
    have hbl : B_H2 ≤ (1 / 4 : ℝ) * Real.sqrt (μ_act * c_U) := min_le_right _ _
    have hsq := pow_le_pow_left₀ hBH2_pos.le hbl 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hμ_act.le hcU.le)] at hsq
    nlinarith [mul_pos hμ_act hcU]
  have hΔhalf_pos : 0 < Δ_1 / 2 := half_pos hΔ1
  let L_H_max : ℝ := W.L_σ * m2StageLipCoeff W (fun _ => 2) (G_11 + Δ_1 / 2) (B_b11 + Δ_1 / 2)
    (G_st1 + Δ_1 / 2) (B_bst1 + Δ_1 / 2) 1 (k + 1) * Real.sqrt ((1 : ℝ) ^ 2 + 1)
  have hLHmax_nn : 0 ≤ L_H_max :=
    mul_nonneg (mul_nonneg W.hL_pos.le (m2StageLipCoeff_nonneg W (fun _ => 2)
      (by linarith) (by linarith) (by linarith) (by linarith) zero_le_one (k + 1))) (Real.sqrt_nonneg _)
  let B_hid2 : ℝ := min (Δ_1 / 2) (B_H2 / (L_H_max + 1))
  have hLHmax1_pos : 0 < L_H_max + 1 := by linarith
  have hBhid2_pos : 0 < B_hid2 := lt_min hΔhalf_pos (div_pos hBH2_pos hLHmax1_pos)
  have hBH2_hid : (W.L_σ * m2StageLipCoeff W (fun _ => 2) (G_11 + B_hid2) (B_b11 + B_hid2)
      (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt ((1 : ℝ) ^ 2 + 1)) * B_hid2 ≤ B_H2 := by
    have hB_le : B_hid2 ≤ Δ_1 / 2 := min_le_left _ _
    have hL_mono : W.L_σ * m2StageLipCoeff W (fun _ => 2) (G_11 + B_hid2) (B_b11 + B_hid2)
        (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt ((1 : ℝ) ^ 2 + 1) ≤ L_H_max :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (m2StageLipCoeff_mono W (fun _ => 2)
        (by linarith) (by linarith) (by linarith) (by linarith) zero_le_one
        (by linarith) (by linarith) (by linarith) (by linarith) (k + 1)) W.hL_pos.le) (Real.sqrt_nonneg _)
    calc _ ≤ (L_H_max + 1) * B_hid2 := mul_le_mul_of_nonneg_right (by linarith) hBhid2_pos.le
      _ ≤ (L_H_max + 1) * (B_H2 / (L_H_max + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hLHmax1_pos.le
      _ = B_H2 := mul_div_cancel₀ _ hLHmax1_pos.ne'
  let η_out_II : ℝ := min 1 (min (1 / (4 * ((Λ_0 + B_H2) ^ 2 + 1))) (1 / ((Λ_0 + B_H2) * Real.sqrt 2 + 1)))
  have hden_o1 : (0 : ℝ) < 4 * ((Λ_0 + B_H2) ^ 2 + 1) := by positivity
  have hden_o2 : (0 : ℝ) < (Λ_0 + B_H2) * Real.sqrt 2 + 1 := by positivity
  have hη_out_pos : 0 < η_out_II := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hη_out_curv : η_out_II * 2 * (Λ_0 + B_H2) ^ 2 ≤ 1 / 2 := by
    have h1 : η_out_II ≤ 1 / (4 * ((Λ_0 + B_H2) ^ 2 + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc η_out_II * 2 * (Λ_0 + B_H2) ^ 2
        ≤ (1 / (4 * ((Λ_0 + B_H2) ^ 2 + 1))) * (2 * ((Λ_0 + B_H2) ^ 2 + 1)) := by
            have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (Λ_0 + B_H2) ^ 2)
            have hadd := mul_le_mul_of_nonneg_left
              (show 2 * (Λ_0 + B_H2) ^ 2 ≤ 2 * ((Λ_0 + B_H2) ^ 2 + 1) by linarith)
              (div_nonneg zero_le_one hden_o1.le)
            linarith
      _ = 1 / 2 := by field_simp [hden_o1.ne']; ring
  have hη_out_W : η_out_II * (Λ_0 + B_H2) * Real.sqrt 2 ≤ 1 := by
    have h1 : η_out_II ≤ 1 / ((Λ_0 + B_H2) * Real.sqrt 2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
    calc η_out_II * (Λ_0 + B_H2) * Real.sqrt 2
        ≤ (1 / ((Λ_0 + B_H2) * Real.sqrt 2 + 1)) * ((Λ_0 + B_H2) * Real.sqrt 2 + 1) := by
            have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (Λ_0 + B_H2) * Real.sqrt 2)
            have hadd := mul_le_mul_of_nonneg_left
              (show (Λ_0 + B_H2) * Real.sqrt 2 ≤ (Λ_0 + B_H2) * Real.sqrt 2 + 1 by linarith)
              (div_nonneg zero_le_one hden_o2.le)
            linarith
      _ = 1 := one_div_mul_cancel hden_o2.ne'
  let L_H_l2 : ℝ := W.L_σ * m2StageLipCoeff W (fun _ => 2) (G_11 + B_hid2) (B_b11 + B_hid2)
    (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt ((1 : ℝ) ^ 2 + 1)
  let G_hid_cap : ℝ := bareMLPHidGradCap W k 2 G_11 B_b11 G_st1 B_bst1 1 B_hid2 Λ_W1
  have hLHl2_nn : 0 ≤ L_H_l2 :=
    mul_nonneg (mul_nonneg W.hL_pos.le (m2StageLipCoeff_nonneg W (fun _ => 2)
      (by linarith) (by linarith) (by linarith) (by linarith) zero_le_one (k + 1))) (Real.sqrt_nonneg _)
  have hGhid_nn : 0 ≤ G_hid_cap :=
    bareMLPHidGradCap_nonneg W k 2 hG11 hBb11 hGst1 hBbst1 zero_le_one hBhid2_pos.le hΛW1_nn
  let C_H : ℝ := L_H_l2 * (Λ_W1 + 1) * G_hid_cap
  have hCH_nn : 0 ≤ C_H := by dsimp [C_H]; positivity
  let η_hid_II : ℝ := min
    (η_out_II * B_hid2 / ((4 * L_1 / c_act + 1) * G_hid_cap + 1))
    (min ((η_out_II / 8) * c_act / (Real.sqrt 2 * C_H + 1))
         (Real.sqrt ((η_out_II / 8) * c_act / (2 * C_H ^ 2 + 1))))
  have hden_h1 : (0 : ℝ) < (4 * L_1 / c_act + 1) * G_hid_cap + 1 := by positivity
  have hden_h2 : (0 : ℝ) < Real.sqrt 2 * C_H + 1 := by positivity
  have hden_h3 : (0 : ℝ) < 2 * C_H ^ 2 + 1 := by positivity
  have hrhs_pos : 0 < (η_out_II / 8) * c_act := by positivity
  have hη_hid_pos : 0 < η_hid_II :=
    lt_min (div_pos (mul_pos hη_out_pos hBhid2_pos) hden_h1)
      (lt_min (div_pos hrhs_pos hden_h2) (Real.sqrt_pos.mpr (div_pos hrhs_pos hden_h3)))
  have hη_drift : (4 * L_1 / c_act + 1) * (η_hid_II * G_hid_cap) ≤ η_out_II * B_hid2 := by
    have h1 : η_hid_II ≤ η_out_II * B_hid2 / ((4 * L_1 / c_act + 1) * G_hid_cap + 1) := min_le_left _ _
    calc (4 * L_1 / c_act + 1) * (η_hid_II * G_hid_cap)
        = η_hid_II * ((4 * L_1 / c_act + 1) * G_hid_cap) := by ring
      _ ≤ (η_out_II * B_hid2 / ((4 * L_1 / c_act + 1) * G_hid_cap + 1)) * ((4 * L_1 / c_act + 1) * G_hid_cap + 1) :=
          mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      _ = η_out_II * B_hid2 := div_mul_cancel₀ _ hden_h1.ne'
  have hη_lin : Real.sqrt 2 * C_H * η_hid_II ≤ (η_out_II / 8) * c_act := by
    have h1 : η_hid_II ≤ (η_out_II / 8) * c_act / (Real.sqrt 2 * C_H + 1) :=
      (min_le_right _ _).trans (min_le_left _ _)
    calc Real.sqrt 2 * C_H * η_hid_II
        = η_hid_II * (Real.sqrt 2 * C_H) := by ring
      _ ≤ ((η_out_II / 8) * c_act / (Real.sqrt 2 * C_H + 1)) * (Real.sqrt 2 * C_H + 1) :=
          mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      _ = (η_out_II / 8) * c_act := div_mul_cancel₀ _ hden_h2.ne'
  have hη_quad : 2 * C_H ^ 2 * η_hid_II ^ 2 ≤ (η_out_II / 8) * c_act := by
    have h1 : η_hid_II ≤ Real.sqrt ((η_out_II / 8) * c_act / (2 * C_H ^ 2 + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hsq : η_hid_II ^ 2 ≤ (η_out_II / 8) * c_act / (2 * C_H ^ 2 + 1) :=
      (pow_le_pow_left₀ hη_hid_pos.le h1 2).trans_eq (Real.sq_sqrt (div_nonneg hrhs_pos.le hden_h3.le))
    calc 2 * C_H ^ 2 * η_hid_II ^ 2
        = η_hid_II ^ 2 * (2 * C_H ^ 2) := by ring
      _ ≤ ((η_out_II / 8) * c_act / (2 * C_H ^ 2 + 1)) * (2 * C_H ^ 2 + 1) :=
          mul_le_mul hsq (by linarith) (by positivity) (by positivity)
      _ = (η_out_II / 8) * c_act := div_mul_cancel₀ _ hden_h3.ne'
  exact ⟨B_H2, B_hid2, η_out_II, η_hid_II, hBH2_pos, hBhid2_pos, hη_out_pos, min_le_left _ _, hη_hid_pos,
    min_le_left _ _, hLeakCap, min_le_left _ _, hBH2_hid, hη_out_curv, hη_out_W, hη_drift, hη_lin, hη_quad⟩

/-- **Level-10 Anti-Vacuity Direct Instantiation Witness (`two_phase_nonlazy_full_trajectory_discharge_witness`)**:
for ANY `W : OrderKJetMotherWavelet`, ANY `hz_star : z_star ∈ W.S_active`, and ANY depth `k : ℕ`,
constructs a concrete `BareMLPParam k 2 1 2` (`m = 2, d = 1, C = 2, N = 2`, zero `P_⊥`,
trainable biases `(b₁, b_hid, b_out)`) and **LITERALLY INVOKES `two_phase_nonlazy_full_trajectory_discharge`**
with:
- **Explicit strictly positive `0 < σ_1`** (`0 < frobSq θ_0.W₁`, both Layer-1 weights strictly positive);
- **Strictly un-converged initialization** `(1 / 4 : ℝ) < bareMLPEmpCELoss W.σ θ_0 X y` (`ε_goal < L(θ_0)`);
- **Strictly positive Phase I & Phase II step sizes** `0 < η_I`, `0 < η_hid_II`, `0 < η_out_II`;
proving `∃ τ_star, 1 ≤ τ_star ∧ bareMLPEmpCELoss W.σ (traj τ_star) X y ≤ 1 / 4 ∧ 0 < frobSq ((traj τ_star).W₁ - θ_0.W₁)`
and exact Law-4 output common-mode conservation. Because Lean checks this direct instantiation,
mutual contradiction of the hypotheses of `two_phase_nonlazy_full_trajectory_discharge` is
mathematically impossible. -/
theorem two_phase_nonlazy_full_trajectory_discharge_witness
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active) (k : ℕ) :
    let X : Fin 2 → Fin 1 → ℝ := fun s _ => if s = 0 then 1 else -1
    let y : Fin 2 → Fin 2 := fun s => s
    ∃ (θ_0 : BareMLPParam k 2 1 2) (η_I η_hid_II η_out_II : ℝ),
      0 < frobSq θ_0.W₁ ∧
      (1 / 4 : ℝ) < bareMLPEmpCELoss W.σ θ_0 X y ∧
      0 < η_I ∧ 0 < η_hid_II ∧ 0 < η_out_II ∧
      let traj := bareMLPTwoPhaseCESGDTraj W X y 1
        η_I η_I (fun _ => η_I) (fun _ => η_I) η_I η_I
        η_hid_II η_hid_II (fun _ => η_hid_II) (fun _ => η_hid_II) η_out_II η_out_II θ_0
      (∀ t : ℕ,
        ((traj t).W_out)ᵀ *ᵥ (fun _ => 1) = θ_0.W_outᵀ *ᵥ (fun _ => 1) ∧
        ∑ c : Fin 2, (traj t).b_out c = ∑ c : Fin 2, θ_0.b_out c) ∧
      ∃ τ_star : ℕ, 1 ≤ τ_star ∧
        bareMLPEmpCELoss W.σ (traj τ_star) X y ≤ 1 / 4 ∧
        0 < frobSq ((traj τ_star).W₁ - θ_0.W₁) ∧
        (traj τ_star).W₁ ≠ θ_0.W₁ := by
  intro X y
  obtain ⟨θ_0, hW1_pos, hloss0_gt, ⟨Δ_1, hΔ1_pos, hPhase1_disp⟩, ⟨μ_act, hμ_act_pos, hCoerc1⟩⟩ :=
    witnessBareMLPInit_phase1 W hz_star k
  let θ_1 := bareMLPCESGDTraj W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0 1
  -- Static norms & explicit Phase-II step sizes `(η_out_II > 0, η_hid_II > 0)`
  let G_11 := Real.sqrt (frobSq θ_1.W₁)
  let B_b11 := vecNorm θ_1.b₁
  let G_st1 := ∑ ℓ : Fin (k + 1), Real.sqrt (frobSq (θ_1.W_hid ℓ))
  let B_bst1 := ∑ ℓ : Fin (k + 1), vecNorm (θ_1.b_hid ℓ)
  let Λ_0 := Real.sqrt (frobSq ((1 / Real.sqrt (2 : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1))
  have hG11_nn : 0 ≤ G_11 := Real.sqrt_nonneg _
  have hBb11_nn : 0 ≤ B_b11 := vecNorm_nonneg _
  have hGst1_nn : 0 ≤ G_st1 := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hBbst1_nn : 0 ≤ B_bst1 := Finset.sum_nonneg fun _ _ => vecNorm_nonneg _
  have hΛ0_nn : 0 ≤ Λ_0 := Real.sqrt_nonneg _
  let c_U : ℝ := (1 - Real.exp (-(1 / 4 : ℝ))) ^ 2
  have hcU_pos : 0 < c_U := sq_pos_of_pos (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 4 : ℝ) < 0)])
  let L_1 : ℝ := bareMLPEmpCELoss W.σ θ_1 X y
  have hL1_nn : 0 ≤ L_1 := bareMLPEmpCELoss_nonneg W.σ θ_1 X y
  let c_act : ℝ := (1 - (1 / 2 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
  let Λ_W1 : ℝ := Real.sqrt (frobSq θ_1.W_out + vecNormSq θ_1.b_out) +
    Real.sqrt ((4 * L_1 / c_act + 1) * (4 * L_1))
  obtain ⟨B_H2, B_hid2, η_out_II, η_hid_II, hBH2_pos, hBhid2_pos, hη_out_pos, hη_out_1, hη_hid_pos,
      hBH2_act, hLeakCap, hBhid2_nonlazy, hBH2_hid, hη_out_curv, hη_out_W, hη_drift, hη_lin, hη_quad⟩ :=
    witness_phase2_params_exist W k (W_out1 := Real.sqrt (frobSq θ_1.W_out + vecNormSq θ_1.b_out))
      hΔ1_pos hG11_nn hBb11_nn hGst1_nn hBbst1_nn hΛ0_nn hL1_nn
      (Real.sqrt_nonneg _) hμ_act_pos hcU_pos
  -- Direct invocation of `two_phase_nonlazy_full_trajectory_discharge`!
  have hSub : ∀ θ : BareMLPParam k 2 1 2,
      bareMLPHidDist θ θ_1 ≤ B_hid2 →
      Real.sqrt (frobSq θ.W_out + vecNormSq θ.b_out) ≤ Λ_W1 →
      (1 / 4 : ℝ) < bareMLPEmpCELoss W.σ θ X y →
      c_U ≤ frobSq ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * Matrix.of fun s c =>
        Real.sqrt (2 : ℝ) * baseResidual (logitProb fun i' c' => bareMLPLogit W.σ θ (X i') c') y s c) := by
    intro θ _ _ hlt
    rw [Matrix.transpose_one, Matrix.one_mul]
    rw [bareMLP_empCELoss_eq_empiricalCELoss] at hlt
    have hfl := (base_residual_frobenius_floor_of_loss_gt (N := 2) (C := 2) (by omega) (by omega)
      (logitProb fun i' c' => bareMLPLogit W.σ θ (X i') c') y
      (fun i c => logitProb_pos (by omega) _ i c)
      (fun i => logitProb_sum_one (by omega) _ i) (by norm_num : (0 : ℝ) < 1 / 4) hlt.le).2.2.1
    have hfsq : frobSq (Matrix.of fun s c =>
        Real.sqrt (2 : ℝ) * baseResidual (logitProb fun i' c' => bareMLPLogit W.σ θ (X i') c') y s c) =
        (2 : ℝ) * Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses.baseNormSq
          (baseResidual (logitProb fun i' c' => bareMLPLogit W.σ θ (X i') c') y) := by
      unfold frobSq Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses.baseNormSq
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Matrix.of_apply, mul_pow, Real.sq_sqrt zero_le_two]
    rw [hfsq]
    have hmul := mul_le_mul_of_nonneg_left hfl zero_le_two
    refine le_trans ?_ hmul
    dsimp [c_U]; norm_num; linarith
  have hWst1_op : ∀ ℓ : Fin (k + 1), ∀ v : Fin 2 → ℝ, vecNorm (θ_1.W_hid ℓ *ᵥ v) ≤ G_st1 * vecNorm v := fun ℓ v =>
    (mat_mulVec_norm_le_frob _ v).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun r : Fin (k + 1) => Real.sqrt (frobSq (θ_1.W_hid r)))
        (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ ℓ)) (vecNorm_nonneg v))
  have hWstT1_op : ∀ ℓ : Fin (k + 1), ∀ v : Fin 2 → ℝ, vecNorm ((θ_1.W_hid ℓ)ᵀ *ᵥ v) ≤ G_st1 * vecNorm v := fun ℓ v => by
    have hT : Real.sqrt (frobSq (θ_1.W_hid ℓ)ᵀ) ≤ G_st1 := by
      rw [frobSq_transpose]
      exact Finset.single_le_sum (f := fun r : Fin (k + 1) => Real.sqrt (frobSq (θ_1.W_hid r)))
        (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ ℓ)
    exact (mat_mulVec_norm_le_frob _ v).trans (mul_le_mul_of_nonneg_right hT (vecNorm_nonneg v))
  have hbst1_op : ∀ ℓ : Fin (k + 1), vecNorm (θ_1.b_hid ℓ) ≤ B_bst1 := fun ℓ =>
    Finset.single_le_sum (f := fun r : Fin (k + 1) => vecNorm (θ_1.b_hid r))
      (fun _ _ => vecNorm_nonneg _) (Finset.mem_univ ℓ)
  have h2ph := two_phase_nonlazy_full_trajectory_discharge W
    (k := k) (m := 2) (d := 1) (C := 2) (N := 2) (r_task := 2) (by omega) (by omega)
    X y (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 le_rfl
    1 1 (fun _ => 1) (fun _ => 1) 1 1
    η_hid_II η_hid_II (fun _ => η_hid_II) (fun _ => η_hid_II) η_out_II θ_0
    (Δ_1 := Δ_1) (R_X := 1) (G_11 := G_11) (B_b11 := B_b11) (G_st1 := G_st1) (B_bst1 := B_bst1)
    (μ_act := μ_act) (δ_0 := 0) (Λ_0 := Λ_0) (B_H2 := B_H2) (B_hid2 := B_hid2)
    (c_U := c_U) (θ_leak := 1 / 2) (η_hid_sc := η_hid_II) (ε_goal := 1 / 4)
    (by simp) hΔ1_pos zero_le_one hG11_nn hBb11_nn hGst1_nn hBbst1_nn
    hμ_act_pos le_rfl hΛ0_nn hBH2_pos.le hBhid2_pos.le hcU_pos (by norm_num) (by norm_num) (by norm_num)
    (by simp [vecNormSq, X])
    hPhase1_disp
    (fun v => mat_mulVec_norm_le_frob _ v)
    le_rfl hWst1_op hWstT1_op hbst1_op
    hCoerc1
    (fun Z => by simp [frobSq])
    (fun G => (frobSq_mul_le _ G).trans_eq (by dsimp [Λ_0]; rw [Real.sq_sqrt (frobSq_nonneg _)]))
    hLeakCap hSub hBH2_act hBH2_hid hBhid2_nonlazy
    hη_out_pos hη_out_1 hη_out_curv hη_out_W hη_hid_pos.le
    hη_hid_pos.le le_rfl hη_hid_pos.le le_rfl (fun _ => hη_hid_pos.le) (fun _ => le_rfl)
    (fun _ => hη_hid_pos.le) (fun _ => le_rfl)
    hη_drift hη_lin hη_quad
  obtain ⟨_, hLaw4, _, τ_star, hT1_le, _, hloss_arr, _, _, _, _, hmacro_sq, hne⟩ := h2ph
  exact ⟨θ_0, 1, η_hid_II, η_out_II, hW1_pos, hloss0_gt, zero_lt_one, hη_hid_pos, hη_out_pos,
    hLaw4, τ_star, hT1_le, hloss_arr, lt_of_lt_of_le (by positivity) hmacro_sq, hne⟩

/-- **Universal `(M2)` Non-Vacuity Witness (Arbitrary Depth `k : ℕ`, Explicit `0 < σ_1`, Direct
Instantiation of `two_phase_nonlazy_full_trajectory_discharge`)**:
universally quantified over ANY `W : OrderKJetMotherWavelet`, `hz_star : z_star ∈ W.S_active`, and
ANY depth `k : ℕ`, certifying BOTH:
1. Bare-random-init high-probability spatial ignition (`0 < σ_1`, prob `≥ 1/2`, strict Step-1 breakout);
2. Direct Level-10 anti-vacuity instantiation of `two_phase_nonlazy_full_trajectory_discharge` on
   `BareMLPParam k 2 1 2` with `0 < frobSq θ_0.W₁`, strictly un-converged initialization
   `1/4 < bareMLPEmpCELoss W.σ θ_0 X y`, strictly positive Phase I/II step sizes, finite CE arrival
   `bareMLPEmpCELoss W.σ (traj τ_*) X y ≤ 1/4`, persistent macroscopic Layer-1 movement
   `0 < frobSq ((traj τ_*).W₁ - θ_0.W₁)`, and exact Law-4 output common-mode conservation (zero
   `witnessTempTraj` fallback!). -/
theorem wavelet_spacetime_universal_m2_witness (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) (k : ℕ) :
    let z_2 := m2ActiveCenter W hz_star
    let w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    let c_w := w_min ^ (k + 2) / (4 * ((k : ℝ) + 2) * (4 * W.L_σ) ^ (k + 1) * W.L_σ)
    let ρ_out := min (1 / 2 : ℝ) (c_w ^ 4 / (16 * 50000))
    let m := multihopCriticalWidth k ρ_out (1 / 2)
    let G_rms := (max 1 (2 * W.L_σ)) ^ (k + 1)
    let σ_1 := min
      (min (r_act * Real.sqrt (ρ_out / 2) / G_rms) (W.h * c_w * Real.sqrt ρ_out / (2 * G_rms)))
      (min (1 / (W.L_σ * Real.sqrt (m : ℝ) * G_rms))
           (w_min ^ (k + 2) * (1 / 2 : ℝ) ^ (k + 1) / (32 * Real.sqrt (m : ℝ))))
    let μ : Fin 1 → ℝ := fun _ => 1
    let C_mat : Fin (k + 2) → Matrix (Fin m) (Fin 1) ℝ := fun _ => Matrix.of fun _ _ => (1 : ℝ)
    let X : Fin 2 → Fin 1 → ℝ := fun s _ => if s = 0 then 1 else -1
    let y : Fin 2 → Fin 2 := fun s => s
    (0 < ρ_out ∧ ρ_out ≤ 1 ∧ 0 < m ∧ 0 < σ_1 ∧
      (1 / 2 : ℝ) ≤ unifProb (fun ω : BareRandomEnsemble k m 1 1 =>
        MultihopWaveletIgnitionProp W hz_star μ 1 σ_1 (1 / 2) 1 ρ_out (W.Z_tail + 1) C_mat ω) ∧
      ∃ ω : BareRandomEnsemble k m 1 1,
        MultihopWaveletIgnitionProp W hz_star μ 1 σ_1 (1 / 2) 1 ρ_out (W.Z_tail + 1) C_mat ω ∧
        0 < multihopPullbackVec (1 / 2) 1 ω 0 0 ⬝ᵥ
          simMultiDz1 (simMultiCESGDStep W z_2 μ 1 (fun _ => 1) 1 1 (simMultiBareInit σ_1 (1 / 2) 1 ω)) μ ∧
        0 < frobSq ((simMultiCESGDStep W z_2 μ 1 (fun _ => 1) 1 1 (simMultiBareInit σ_1 (1 / 2) 1 ω)).W₁ -
          (simMultiBareInit σ_1 (1 / 2) 1 ω).W₁)) ∧
    (∃ (θ_0 : BareMLPParam k 2 1 2) (η_I η_hid_II η_out_II : ℝ),
      0 < frobSq θ_0.W₁ ∧
      (1 / 4 : ℝ) < bareMLPEmpCELoss W.σ θ_0 X y ∧
      0 < η_I ∧ 0 < η_hid_II ∧ 0 < η_out_II ∧
      let traj := bareMLPTwoPhaseCESGDTraj W X y 1
        η_I η_I (fun _ => η_I) (fun _ => η_I) η_I η_I
        η_hid_II η_hid_II (fun _ => η_hid_II) (fun _ => η_hid_II) η_out_II η_out_II θ_0
      (∀ t : ℕ,
        ((traj t).W_out)ᵀ *ᵥ (fun _ => 1) = θ_0.W_outᵀ *ᵥ (fun _ => 1) ∧
        ∑ c : Fin 2, (traj t).b_out c = ∑ c : Fin 2, θ_0.b_out c) ∧
      ∃ τ_star : ℕ, 1 ≤ τ_star ∧
        bareMLPEmpCELoss W.σ (traj τ_star) X y ≤ 1 / 4 ∧
        0 < frobSq ((traj τ_star).W₁ - θ_0.W₁) ∧
        (traj τ_star).W₁ ≠ θ_0.W₁) := by
  intro z_2 w_min r_act c_w ρ_out m G_rms σ_1 μ C_mat X y
  obtain ⟨_, hw_pos, hr_act_pos, _, _, hs0_ge, _⟩ := m2ActiveCenter_spec W hz_star
  have hL : 0 < W.L_σ := W.hL_pos
  have hh : 0 < W.h := W.hh_pos
  have hc_pos : 0 < c_w := by dsimp [c_w]; positivity
  have hρ0 : 0 < ρ_out := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ_out ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hm_pos_nat : 0 < m := Nat.succ_pos _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hG_ge1 : (1 : ℝ) ≤ max 1 (2 * W.L_σ) := le_max_left _ _
  have hG_pos : 0 < G_rms := by dsimp [G_rms]; exact pow_pos (by linarith) _
  have hσ1_pos : 0 < σ_1 := by
    dsimp [σ_1]
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hZ0 : 0 < W.Z_tail + 1 := by linarith [W.hZ_tail_nonneg]
  have hrms_le : ∀ ℓ : Fin (k + 2), initLayerRMS W σ_1 (1 / 2) 1 ℓ.val ≤ G_rms * σ_1 := fun ℓ => by
    unfold initLayerRMS
    have hbase : 4 * (1 / 2 : ℝ) * W.L_σ = 2 * W.L_σ := by ring
    rw [hbase, mul_one]
    have hpow : (2 * W.L_σ) ^ ℓ.val ≤ G_rms := by
      calc (2 * W.L_σ) ^ ℓ.val
          ≤ (max 1 (2 * W.L_σ)) ^ ℓ.val := pow_le_pow_left₀ (by positivity) (le_max_right _ _) ℓ.val
        _ ≤ (max 1 (2 * W.L_σ)) ^ (k + 1) := pow_le_pow_right₀ hG_ge1 (Nat.lt_succ_iff.mp ℓ.isLt)
    exact mul_le_mul_of_nonneg_right hpow hσ1_pos.le
  have hσ1_a : σ_1 ≤ r_act * Real.sqrt (ρ_out / 2) / G_rms := (min_le_left _ _).trans (min_le_left _ _)
  have hσ1_b : σ_1 ≤ W.h * c_w * Real.sqrt ρ_out / (2 * G_rms) := (min_le_left _ _).trans (min_le_right _ _)
  have hσ1_c : σ_1 ≤ 1 / (W.L_σ * Real.sqrt (m : ℝ) * G_rms) := (min_le_right _ _).trans (min_le_left _ _)
  have hσ1_d : σ_1 ≤ w_min ^ (k + 2) * (1 / 2 : ℝ) ^ (k + 1) / (32 * Real.sqrt (m : ℝ)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hρ_rms : ∀ ℓ : Fin (k + 2),
      2 * (initLayerRMS W σ_1 (1 / 2) 1 ℓ.val / r_act) ^ 2 ≤ ρ_out := fun ℓ => by
    have h1 : initLayerRMS W σ_1 (1 / 2) 1 ℓ.val ≤ r_act * Real.sqrt (ρ_out / 2) :=
      (hrms_le ℓ).trans ((mul_le_mul_of_nonneg_left hσ1_a hG_pos.le).trans_eq (by field_simp [hG_pos.ne']))
    have hdiv : initLayerRMS W σ_1 (1 / 2) 1 ℓ.val / r_act ≤ Real.sqrt (ρ_out / 2) :=
      (div_le_iff₀ hr_act_pos).mpr (by linarith)
    have hnn : 0 ≤ initLayerRMS W σ_1 (1 / 2) 1 ℓ.val / r_act := by unfold initLayerRMS; positivity
    have hsq := pow_le_pow_left₀ hnn hdiv 2
    rw [Real.sq_sqrt (by positivity)] at hsq; linarith
  have hsr_le : Real.sqrt (66 * subsetEntropy ρ_out) ≤ c_w / 2 := by
    set s := Real.sqrt ρ_out; have hs : 0 < s := Real.sqrt_pos.mpr hρ0; have hs_sq : s ^ 2 = ρ_out := Real.sq_sqrt hρ0.le
    have h1 := Real.log_mul (show 0 < 2 / (3 * s) by positivity).ne' (by norm_num : (3 / 2 : ℝ) ≠ 0)
    rw [show 2 / (3 * s) * (3 / 2) = 1 / s by field_simp [hs.ne']] at h1
    have hlog : Real.log (1 / ρ_out) = 2 * Real.log (2 / (3 * s)) + 2 * Real.log (3 / 2) := by
      rw [show 1 / ρ_out = (1 / s) ^ 2 by rw [div_pow, one_pow, hs_sq], Real.log_pow, h1]; norm_num; ring
    have hbd : 1 + Real.log (1 / ρ_out) ≤ 4 / (3 * s) := by
      linarith [hlog, Real.log_le_sub_one_of_pos (show 0 < 2 / (3 * s) by positivity),
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num), show (2 : ℝ) * (2 / (3 * s)) = 4 / (3 * s) by field_simp [hs.ne']; ring]
    have hent : subsetEntropy ρ_out ≤ (4 / 3 : ℝ) * s := (mul_le_mul_of_nonneg_left hbd hρ0.le).trans_eq
      (by rw [← hs_sq]; field_simp [hs.ne'])
    have hsr : s ≤ c_w ^ 2 / 800 := (Real.sqrt_le_sqrt ((min_le_right _ _).trans
      (by conv_rhs => rw [div_pow, ← pow_mul]
          exact div_le_div_of_nonneg_left (pow_nonneg hc_pos.le 4) (by norm_num : (0 : ℝ) < 800 ^ 2) (by norm_num : (800 : ℝ) ^ 2 ≤ 16 * 50000)))).trans_eq (Real.sqrt_sq (by positivity))
    exact (Real.sqrt_le_sqrt (by rw [div_pow]; norm_num; linarith [hent, hsr, sq_nonneg c_w] :
      66 * subsetEntropy ρ_out ≤ (c_w / 2) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))
  have hε_max : ∀ ℓ : Fin (k + 2),
      (W.L_σ / W.h) * (initLayerRMS W σ_1 (1 / 2) 1 ℓ.val / Real.sqrt ρ_out) +
        W.L_σ * Real.sqrt (66 * subsetEntropy ρ_out) ≤ W.L_σ * c_w := fun ℓ => by
    have h1 : initLayerRMS W σ_1 (1 / 2) 1 ℓ.val ≤ W.h * c_w * Real.sqrt ρ_out / 2 :=
      (hrms_le ℓ).trans ((mul_le_mul_of_nonneg_left hσ1_b hG_pos.le).trans_eq (by field_simp [hG_pos.ne']))
    have ht1 : (W.L_σ / W.h) * (initLayerRMS W σ_1 (1 / 2) 1 ℓ.val / Real.sqrt ρ_out) ≤ (1 / 2 : ℝ) * (W.L_σ * c_w) := by
      have hdiv : initLayerRMS W σ_1 (1 / 2) 1 ℓ.val / Real.sqrt ρ_out ≤ W.h * c_w / 2 :=
        (div_le_iff₀ (Real.sqrt_pos.mpr hρ0)).mpr (by linarith)
      exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by field_simp [hh.ne'])
    linarith [mul_le_mul_of_nonneg_left hsr_le hL.le]
  have hdom : 4 * ((k : ℝ) + 2) * (4 * W.L_σ) ^ (k + 1) * (W.L_σ * c_w) ≤ w_min ^ (k + 2) := by
    rw [show 4 * ((k : ℝ) + 2) * (4 * W.L_σ) ^ (k + 1) * (W.L_σ * c_w) = w_min ^ (k + 2) by
      dsimp [c_w]; field_simp [(by positivity : (0 : ℝ) < 4 * ((k : ℝ) + 2) * (4 * W.L_σ) ^ (k + 1) * W.L_σ).ne']]
  have hprob := multihop_wavelet_spatial_ignition_prob W hz_star (k := k) (m := m) (d := 1) zero_lt_one μ
    (R_mu := 1) (σ_1 := σ_1) (σ_hid := 1 / 2) (σ_out := 1) (ρ_out := ρ_out) (δ := 1 / 2)
    (Z_0 := W.Z_tail + 1) (ε_max := W.L_σ * c_w) zero_le_one hσ1_pos.le (by norm_num) zero_lt_one
    hρ0 hρ1 (by norm_num) (by norm_num) hZ0 (le_add_of_nonneg_right zero_le_one)
    (by simp [vecNormSq, μ]) le_rfl C_mat (fun _ _ _ => by simp [C_mat]) hρ_rms hε_max hdom
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hprob
  have hex : ∃ ω : BareRandomEnsemble k m 1 1,
      MultihopWaveletIgnitionProp W hz_star μ 1 σ_1 (1 / 2) 1 ρ_out (W.Z_tail + 1) C_mat ω := by
    by_contra hno; push Not at hno; rw [unifProb_eq_zero_of_false hno] at hprob; linarith
  obtain ⟨ω, hign⟩ := hex
  let θ_0 := simMultiBareInit σ_1 (1 / 2) 1 ω
  let v_0 := multihopPullbackVec (1 / 2) 1 ω 0 0
  let step0 := simMultiCESGDStep W z_2 μ 1 (fun _ => 1) 1 1 θ_0
  have hv0_sq_lo : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * (k + 1)) ≤ vecNormSq v_0 := by
    have hl := (hign.1.2.2.2.1 0).1; simp only [Fin.val_zero, Nat.sub_zero, one_pow, mul_one] at hl
    exact hl
  have hv0_pos : 0 < vecNormSq v_0 := lt_of_lt_of_le (by positivity) hv0_sq_lo
  have hv0_vn_lo : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) ≤ vecNorm v_0 := by
    have hsq : ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) ^ 2 ≤ vecNormSq v_0 := by
      calc ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) ^ 2
          = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * (k + 1)) := by rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2]; ring
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * (k + 1)) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * (k + 1))]
        _ ≤ vecNormSq v_0 := hv0_sq_lo
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hlogit_le1 : ∀ x : Fin 1 → ℝ, (x = μ ∨ x = -μ) → |simMultiLogit W.σ z_2 θ_0 x| ≤ 1 := fun x hx => by
    unfold simMultiLogit
    have hb0 : θ_0.b_out = 0 := rfl
    rw [hb0, add_zero]
    have hw_vn : vecNorm θ_0.w_out = 1 := by
      unfold vecNorm; rw [(simMultiBareInit_norms hm_pos_nat zero_lt_one σ_1 (1 / 2) 1 ω).1, one_pow, Real.sqrt_one]
    have hz_rms := simMultiBareInit_forward_rms_le W z_2 μ zero_le_one hσ1_pos.le (by norm_num)
      hign.1 x hx (Fin.last (k + 1))
    have hz_vn : vecNorm (fun i => simMultiZTrace W.σ z_2 θ_0 x (Fin.last (k + 1)) i - z_2) ≤
        Real.sqrt (m : ℝ) * (G_rms * σ_1) := by
      have h1 : vecNorm (fun i => simMultiZTrace W.σ z_2 θ_0 x (Fin.last (k + 1)) i - z_2) ≤
          Real.sqrt (m : ℝ) * initLayerRMS W σ_1 (1 / 2) 1 (k + 1) :=
        (Real.sqrt_le_sqrt hz_rms).trans_eq
          (by rw [Real.sqrt_mul hm_pos.le, Real.sqrt_sq (by unfold initLayerRMS; positivity), Fin.val_last])
      exact h1.trans (mul_le_mul_of_nonneg_left (hrms_le (Fin.last (k + 1))) (Real.sqrt_nonneg _))
    calc |θ_0.w_out ⬝ᵥ simMultiHTrace W.σ z_2 θ_0 x (Fin.last (k + 1))|
        ≤ vecNorm θ_0.w_out * vecNorm (simMultiHTrace W.σ z_2 θ_0 x (Fin.last (k + 1))) :=
          abs_dot_le_vecNorm_mul _ _
      _ = vecNorm (simMultiHTrace W.σ z_2 θ_0 x (Fin.last (k + 1))) := by rw [hw_vn, one_mul]
      _ ≤ W.L_σ * vecNorm (fun i => simMultiZTrace W.σ z_2 θ_0 x (Fin.last (k + 1)) i - z_2) :=
          simMultiHTrace_norm_le W z_2 θ_0 x (Fin.last (k + 1))
      _ ≤ W.L_σ * (Real.sqrt (m : ℝ) * (G_rms * σ_1)) := mul_le_mul_of_nonneg_left hz_vn hL.le
      _ ≤ W.L_σ * (Real.sqrt (m : ℝ) * (G_rms * (1 / (W.L_σ * Real.sqrt (m : ℝ) * G_rms)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hσ1_c hG_pos.le) (Real.sqrt_nonneg _)) hL.le
      _ = 1 := by field_simp [hL.ne', (Real.sqrt_pos.mpr hm_pos).ne', hG_pos.ne']
  have hq_sum : (1 / 2 : ℝ) ≤ simMultiQPos W z_2 μ θ_0 + simMultiQNeg W z_2 μ θ_0 := by
    have hqp := abs_le_one_imp_logisticResidual_ge_quarter (hlogit_le1 μ (Or.inl rfl))
    have hqm := abs_le_one_imp_logisticResidual_ge_quarter (by rw [abs_neg]; exact hlogit_le1 (-μ) (Or.inr rfl))
    unfold simMultiQPos simMultiQNeg; linarith
  have hinc_lo : (1 / 8 : ℝ) * w_min ^ (k + 2) * vecNormSq v_0 ≤
      v_0 ⬝ᵥ (simMultiDz1 step0 μ - simMultiDz1 θ_0 μ) := by
    have hstep : simMultiDz1 step0 μ - simMultiDz1 θ_0 μ =
        (1 / 2 : ℝ) • (simMultiQPos W z_2 μ θ_0 • simMultiDeltaTrace W z_2 θ_0 μ 0 +
          simMultiQNeg W z_2 μ θ_0 • simMultiDeltaTrace W z_2 θ_0 (-μ) 0) := by
      dsimp [step0]; rw [simMultiDz1_succ W z_2 μ (by simp [vecNormSq, μ] : vecNormSq μ = (1 : ℝ) ^ 2)]
      simp only [one_pow, mul_one]; abel
    rw [hstep, dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hfl : (1 / 2 : ℝ) * w_min ^ (k + 2) * vecNormSq v_0 ≤
        (1 / 2 : ℝ) * (symSecant W.σ W.h z_2) ^ (k + 2) * vecNormSq v_0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw_pos.le hs0_ge (k + 2)) (by norm_num)) hv0_pos.le
    have hp := hfl.trans hign.2.2.2.2.2.1
    have hn := hfl.trans hign.2.2.2.2.2.2
    have hq_b := simMultiQ_bounds W z_2 μ θ_0
    have hcomb : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * w_min ^ (k + 2) * vecNormSq v_0) ≤
        simMultiQPos W z_2 μ θ_0 * (v_0 ⬝ᵥ simMultiDeltaTrace W z_2 θ_0 μ 0) +
        simMultiQNeg W z_2 μ θ_0 * (v_0 ⬝ᵥ simMultiDeltaTrace W z_2 θ_0 (-μ) 0) :=
      (mul_le_mul_of_nonneg_right hq_sum (by positivity)).trans (by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hp hq_b.1.1.le)
          (mul_le_mul_of_nonneg_left hn hq_b.2.1.le))
    linarith only [hcomb]
  have hdz0_bd : |v_0 ⬝ᵥ simMultiDz1 θ_0 μ| ≤ (1 / 16 : ℝ) * w_min ^ (k + 2) * vecNormSq v_0 := by
    have hW1_sq : vecNormSq (θ_0.W₁ *ᵥ μ) ≤ (m : ℝ) * σ_1 ^ 2 := by
      have h1 : vecNormSq (θ_0.W₁ *ᵥ μ) ≤ (m : ℝ) * σ_1 ^ 2 * (1 : ℝ) ^ 2 := hign.1.2.1
      linarith only [h1]
    have hsq0 : vecNormSq (simMultiDz1 θ_0 μ) ≤ (m : ℝ) * σ_1 ^ 2 :=
      (vecNormSq_meanZeroProj_le _).trans hW1_sq
    have hdz0 : vecNorm (simMultiDz1 θ_0 μ) ≤ Real.sqrt (m : ℝ) * σ_1 :=
      (Real.sqrt_le_sqrt hsq0).trans_eq (by rw [Real.sqrt_mul hm_pos.le, Real.sqrt_sq hσ1_pos.le])
    calc |v_0 ⬝ᵥ simMultiDz1 θ_0 μ|
        ≤ vecNorm v_0 * vecNorm (simMultiDz1 θ_0 μ) := abs_dot_le_vecNorm_mul _ _
      _ ≤ vecNorm v_0 * (Real.sqrt (m : ℝ) * σ_1) := mul_le_mul_of_nonneg_left hdz0 (vecNorm_nonneg _)
      _ ≤ vecNorm v_0 * (Real.sqrt (m : ℝ) * (w_min ^ (k + 2) * (1 / 2 : ℝ) ^ (k + 1) / (32 * Real.sqrt (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ1_d (Real.sqrt_nonneg _)) (vecNorm_nonneg _)
      _ = vecNorm v_0 * (w_min ^ (k + 2) * (1 / 2 : ℝ) ^ (k + 1) / 32) := by
          field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
      _ ≤ vecNorm v_0 * (w_min ^ (k + 2) * (2 * vecNorm v_0) / 32) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [hv0_vn_lo]) (by positivity)) (by norm_num)) (vecNorm_nonneg _)
      _ = (1 / 16 : ℝ) * w_min ^ (k + 2) * vecNormSq v_0 := by
          rw [show vecNorm v_0 * (w_min ^ (k + 2) * (2 * vecNorm v_0) / 32) =
            (1 / 16 : ℝ) * w_min ^ (k + 2) * (vecNorm v_0) ^ 2 by ring, sq_vecNorm]
  have hstep1 : 0 < v_0 ⬝ᵥ simMultiDz1 step0 μ := by
    have habs := (abs_le.mp hdz0_bd).1
    have hdot_sub : v_0 ⬝ᵥ (simMultiDz1 step0 μ - simMultiDz1 θ_0 μ) =
        v_0 ⬝ᵥ simMultiDz1 step0 μ - v_0 ⬝ᵥ simMultiDz1 θ_0 μ := dotProduct_sub _ _ _
    have hpos_m : 0 < (1 / 16 : ℝ) * w_min ^ (k + 2) * vecNormSq v_0 := by positivity
    linarith only [hinc_lo, habs, hdot_sub, hpos_m]
  have hfrob1 : 0 < frobSq (step0.W₁ - θ_0.W₁) := by
    have hv_vn : 0 < vecNorm v_0 := Real.sqrt_pos.mpr hv0_pos
    let δ1 : ℝ := (1 / 8 : ℝ) * w_min ^ (k + 2) * vecNormSq v_0
    let c_p : ℝ := δ1 / (vecNorm v_0 * Real.sqrt (m : ℝ))
    have hproj : c_p * vecNorm v_0 * Real.sqrt (m : ℝ) ≤ |v_0 ⬝ᵥ meanZeroProj ((step0.W₁ - θ_0.W₁) *ᵥ μ)| := by
      rw [Matrix.sub_mulVec, meanZeroProj_sub,
        show c_p * vecNorm v_0 * Real.sqrt (m : ℝ) = δ1 by
          dsimp [c_p]; field_simp [hv_vn.ne', (Real.sqrt_pos.mpr hm_pos).ne']]
      exact hinc_lo.trans (le_abs_self _)
    have hmb := temporal_macroscopic_frob_of_proj θ_0.W₁ step0.W₁ μ v_0 zero_lt_one
      (by simp [vecNormSq, μ]) hv0_pos (by dsimp [c_p, δ1]; positivity) hproj
    exact lt_of_lt_of_le (by dsimp [c_p, δ1]; positivity) hmb
  exact ⟨⟨hρ0, hρ1, hm_pos_nat, hσ1_pos, hprob, ω, hign, hstep1, hfrob1⟩,
    two_phase_nonlazy_full_trajectory_discharge_witness W hz_star k⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure
