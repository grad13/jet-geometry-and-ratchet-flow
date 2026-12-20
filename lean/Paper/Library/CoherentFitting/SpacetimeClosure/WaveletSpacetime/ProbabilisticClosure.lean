module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.TwoPhaseDischarge
public import Paper.Library.CoherentFitting.SpacetimeClosure.MultihopWaveletIgnition

/-!
# `WaveletSpacetime.ProbabilisticClosure`

Full-rank autonomous Bare-MLP spacetime closure (`bareMLP_spacetime_closure`), high-probability
arbitrary-depth spacetime ignition & breakout (`simMultiCESGDTraj_spacetime_closure_prob`), and
integrated sufficiency + necessity characterization (`wavelet_spacetime_sufficiency_and_necessity`).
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

/-- **Full-Rank (`U = 1_N`) Autonomous Bare-MLP Spacetime Closure Corollary**:
for ANY `(N, C, k, m, d)` with `1 ≤ N, 2 ≤ C`, automatically discharges `hSub_floor`, `hLeak1`,
and `hLeakCap` via `base_residual_frobenius_floor_of_loss_gt` (`δ_0 = 0, θ_leak = 1 / 2`,
`c_U = (C / (N * (C - 1))) * (1 - exp(-ε_goal))^2`), leaving ONLY static entry conditions at
`θ_1 = traj T_1` and coupled Phase-II step sizes! Zero `∀ t`, zero `P_⊥`, zero black-box premises. -/
theorem bareMLP_spacetime_closure
    (W : OrderKJetMotherWavelet) {k m d C N : ℕ} (hN : 1 ≤ N) (hC : 2 ≤ C)
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C)
    (T_1 : ℕ) (hT1 : 1 ≤ T_1)
    (η₁_I η_b1_I : ℝ) (η_hid_I η_bhid_I : Fin (k + 1) → ℝ) (η_out_I η_bout_I : ℝ)
    (η₁_II η_b1_II : ℝ) (η_hid_II η_bhid_II : Fin (k + 1) → ℝ) (η_out_II : ℝ)
    (θ_0 : BareMLPParam k m d C)
    {Δ_1 R_X G_11 B_b11 G_st1 B_bst1 μ_act Λ_0 B_H2 B_hid2 η_hid_sc ε_goal : ℝ}
    (hΔ1 : 0 < Δ_1) (hRX : 0 ≤ R_X)
    (hG11 : 0 ≤ G_11) (hBb11 : 0 ≤ B_b11) (hGst1 : 0 ≤ G_st1) (hBbst1 : 0 ≤ B_bst1)
    (hμ_act : 0 < μ_act) (hΛ0 : 0 ≤ Λ_0) (hBH2 : 0 ≤ B_H2) (hBhid2 : 0 ≤ B_hid2)
    (hε_goal : 0 < ε_goal)
    (hX_l2 : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ R_X ^ 2)
    (hPhase1_disp : Δ_1 ≤ Real.sqrt (frobSq
      ((bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1).W₁ - θ_0.W₁)))
    (hW1_1 : ∀ v : Fin d → ℝ, vecNorm
      ((bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1).W₁ *ᵥ v) ≤ G_11 * vecNorm v)
    (hb1_1 : vecNorm (bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1).b₁ ≤ B_b11)
    (hWst_1 : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm
      ((bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1).W_hid ℓ *ᵥ v) ≤ G_st1 * vecNorm v)
    (hWstT_1 : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm
      (((bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1).W_hid ℓ)ᵀ *ᵥ v) ≤ G_st1 * vecNorm v)
    (hbst_1 : ∀ ℓ : Fin (k + 1), vecNorm
      ((bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1).b_hid ℓ) ≤ B_bst1)
    (hCoerc1 : ∀ v : Fin N → ℝ, μ_act * (v ⬝ᵥ v) ≤
      (((1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X
        (bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1))ᵀ *ᵥ v) ⬝ᵥ
      (((1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X
        (bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1))ᵀ *ᵥ v))
    (hOp1 : ∀ G : Matrix (Fin (m + 1)) (Fin C) ℝ,
      frobSq (((1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X
        (bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1)) * G) ≤
        Λ_0 ^ 2 * frobSq G)
    (hBH2_act : B_H2 ≤ (1 / 4 : ℝ) * Real.sqrt μ_act)
    (hBH2_leak : B_H2 ≤ (1 / 4 : ℝ) * Real.sqrt
      (μ_act * (((C : ℝ) / ((N : ℝ) * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2)))
    (hBH2_hid :
      (W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
        (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)) * B_hid2 ≤ B_H2)
    (hBhid2_nonlazy : B_hid2 ≤ Δ_1 / 2)
    (hη_out_pos : 0 < η_out_II) (hη_out_1 : η_out_II ≤ 1)
    (hη_out_curv : η_out_II * 2 * (Λ_0 + B_H2) ^ 2 ≤ 1 / 2)
    (hη_out_W : η_out_II * (Λ_0 + B_H2) * Real.sqrt 2 ≤ 1)
    (hη_hid_sc_nn : 0 ≤ η_hid_sc)
    (hη1_II_nn : 0 ≤ η₁_II) (hη1_II_le : η₁_II ≤ η_hid_sc)
    (hηb1_II_nn : 0 ≤ η_b1_II) (hηb1_II_le : η_b1_II ≤ η_hid_sc)
    (hηhid_II_nn : ∀ ℓ, 0 ≤ η_hid_II ℓ) (hηhid_II_le : ∀ ℓ, η_hid_II ℓ ≤ η_hid_sc)
    (hηbhid_II_nn : ∀ ℓ, 0 ≤ η_bhid_II ℓ) (hηbhid_II_le : ∀ ℓ, η_bhid_II ℓ ≤ η_hid_sc)
    (hη_hid_drift :
      let θ_1 := bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1
      let L_1 := bareMLPEmpCELoss W.σ θ_1 X y
      let c_U := ((C : ℝ) / ((N : ℝ) * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2
      let c_act := (1 - (1 / 2 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let Λ_W1 := Real.sqrt (frobSq θ_1.W_out + vecNormSq θ_1.b_out) +
        Real.sqrt ((4 * L_1 / c_act + 1) * (4 * L_1))
      let G_hid_cap := bareMLPHidGradCap W k m G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W1
      (4 * L_1 / c_act + 1) * (η_hid_sc * G_hid_cap) ≤ η_out_II * B_hid2)
    (hη_hid_lin :
      let θ_1 := bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1
      let L_1 := bareMLPEmpCELoss W.σ θ_1 X y
      let c_U := ((C : ℝ) / ((N : ℝ) * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2
      let c_act := (1 - (1 / 2 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let Λ_W1 := Real.sqrt (frobSq θ_1.W_out + vecNormSq θ_1.b_out) +
        Real.sqrt ((4 * L_1 / c_act + 1) * (4 * L_1))
      let L_H_l2 := W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
        (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)
      let G_hid_cap := bareMLPHidGradCap W k m G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W1
      Real.sqrt 2 * (L_H_l2 * (Λ_W1 + 1) * G_hid_cap) * η_hid_sc ≤ (η_out_II / 8) * c_act)
    (hη_hid_quad :
      let θ_1 := bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1
      let L_1 := bareMLPEmpCELoss W.σ θ_1 X y
      let c_U := ((C : ℝ) / ((N : ℝ) * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2
      let c_act := (1 - (1 / 2 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let Λ_W1 := Real.sqrt (frobSq θ_1.W_out + vecNormSq θ_1.b_out) +
        Real.sqrt ((4 * L_1 / c_act + 1) * (4 * L_1))
      let L_H_l2 := W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
        (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)
      let G_hid_cap := bareMLPHidGradCap W k m G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W1
      2 * (L_H_l2 * (Λ_W1 + 1) * G_hid_cap) ^ 2 * η_hid_sc ^ 2 ≤ (η_out_II / 8) * c_act) :
    let θ_1 := bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1
    let traj := bareMLPTwoPhaseCESGDTraj W X y T_1
      η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I
      η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_out_II θ_0
    let c_U := ((C : ℝ) / ((N : ℝ) * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2
    let c_act := (1 - (1 / 2 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
    let L_1 := bareMLPEmpCELoss W.σ θ_1 X y
    let T_max2 := Nat.ceil (4 * L_1 / (η_out_II * c_act)) + 1
    (∀ t : ℕ,
      ((traj t).W_out)ᵀ *ᵥ (fun _ => 1) = θ_0.W_outᵀ *ᵥ (fun _ => 1) ∧
      ∑ c : Fin C, (traj t).b_out c = ∑ c : Fin C, θ_0.b_out c) ∧
    (∃ τ_star : ℕ, T_1 ≤ τ_star ∧ τ_star ≤ T_1 + T_max2 ∧
      bareMLPEmpCELoss W.σ (traj τ_star) X y ≤ ε_goal ∧
      Δ_1 / 2 ≤ Real.sqrt (frobSq ((traj τ_star).W₁ - θ_0.W₁)) ∧
      (Δ_1 / 2) ^ 2 ≤ frobSq ((traj τ_star).W₁ - θ_0.W₁) ∧
      (traj τ_star).W₁ ≠ θ_0.W₁) := by
  intro θ_1 traj c_U c_act L_1 T_max2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hC1_pos : (0 : ℝ) < (C : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (C : ℝ) by exact_mod_cast hC]
  have hexp_lt1 : Real.exp (-ε_goal) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hcU_pos : 0 < c_U := by dsimp [c_U]; exact mul_pos (by positivity) (sq_pos_of_pos (by linarith))
  have hLeakCap : ((0 : ℝ) + B_H2) ^ 2 * 2 ≤ (1 / 2 : ℝ) ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U) := by
    have hsq := pow_le_pow_left₀ hBH2 hBH2_leak 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hμ_act.le hcU_pos.le)] at hsq
    nlinarith [mul_pos hμ_act hcU_pos]
  have hSub : ∀ θ : BareMLPParam k m d C,
      bareMLPHidDist θ θ_1 ≤ B_hid2 →
      Real.sqrt (frobSq θ.W_out + vecNormSq θ.b_out) ≤
        Real.sqrt (frobSq θ_1.W_out + vecNormSq θ_1.b_out) +
          Real.sqrt ((4 * L_1 / c_act + 1) * (4 * L_1)) →
      ε_goal < bareMLPEmpCELoss W.σ θ X y →
      c_U ≤ frobSq ((1 : Matrix (Fin N) (Fin N) ℝ)ᵀ * Matrix.of fun s c =>
        Real.sqrt (N : ℝ) * baseResidual (logitProb fun i' c' => bareMLPLogit W.σ θ (X i') c') y s c) := by
    intro θ _ _ hlt
    rw [Matrix.transpose_one, Matrix.one_mul]
    rw [bareMLP_empCELoss_eq_empiricalCELoss] at hlt
    have hfl := (base_residual_frobenius_floor_of_loss_gt hN hC
      (logitProb fun i' c' => bareMLPLogit W.σ θ (X i') c') y
      (fun i c => logitProb_pos (by omega) _ i c)
      (fun i => logitProb_sum_one (by omega) _ i) hε_goal hlt.le).2.2.1
    have hfsq : frobSq (Matrix.of fun s c =>
        Real.sqrt (N : ℝ) * baseResidual (logitProb fun i' c' => bareMLPLogit W.σ θ (X i') c') y s c) =
        (N : ℝ) * Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses.baseNormSq
          (baseResidual (logitProb fun i' c' => bareMLPLogit W.σ θ (X i') c') y) := by
      unfold frobSq Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses.baseNormSq
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Matrix.of_apply, mul_pow, Real.sq_sqrt hN_pos.le]
    rw [hfsq]
    have hmul := mul_le_mul_of_nonneg_left hfl hN_pos.le
    refine le_trans ?_ hmul
    dsimp [c_U]; field_simp [hN_pos.ne', hC1_pos.ne']; exact le_rfl
  have h2ph := two_phase_nonlazy_full_trajectory_discharge W hN hC X y (1 : Matrix (Fin N) (Fin N) ℝ)
    T_1 hT1 η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I η₁_II η_b1_II η_hid_II η_bhid_II η_out_II θ_0
    (δ_0 := 0) (θ_leak := 1 / 2) (c_U := c_U)
    (by simp) hΔ1 hRX hG11 hBb11 hGst1 hBbst1 hμ_act le_rfl hΛ0 hBH2 hBhid2 hcU_pos
    (by norm_num) (by norm_num) hε_goal
    hX_l2 hPhase1_disp hW1_1 hb1_1 hWst_1 hWstT_1 hbst_1
    (fun v => by simpa only [Matrix.transpose_one, Matrix.one_mul] using hCoerc1 v)
    (fun Z => by simp [frobSq])
    hOp1 hLeakCap hSub hBH2_act hBH2_hid hBhid2_nonlazy
    hη_out_pos hη_out_1 hη_out_curv hη_out_W hη_hid_sc_nn
    hη1_II_nn hη1_II_le hηb1_II_nn hηb1_II_le hηhid_II_nn hηhid_II_le hηbhid_II_nn hηbhid_II_le
    hη_hid_drift hη_hid_lin hη_hid_quad
  obtain ⟨_, hLaw4, _, τ_star, hT1_le, hτ_le, hloss, _, _, _, hnorm, hsq, hne⟩ := h2ph
  exact ⟨hLaw4, τ_star, hT1_le, hτ_le, hloss, hnorm, hsq, hne⟩

/-- **High-Probability Arbitrary-Depth Spacetime Ignition & Non-Lazy Breakout on Raw `simMultiCESGDTraj`**:
unconditional `1 - δ ≤ unifProb` at `N, d, ε_goal`-free width `multihopCriticalWidth k ρ_out δ`
with **strict `0 < σ_1`** (ZERO implication guards inside `unifProb`!), certifying
`MultihopWaveletIgnitionProp`, exact vertical shift invariance, AND unconditional strict Step-1
Layer-1 breakout `0 < v_0 ⬝ᵥ (simMultiDz1 (traj 1) μ - simMultiDz1 θ_0 μ) ∧ 0 < frobSq ((traj 1).W₁ - θ_0.W₁)`. -/
theorem simMultiCESGDTraj_spacetime_closure_prob (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) {k m d : ℕ} (hd : 0 < d) (μ : Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out δ Z_0 ε_max η₁ η_out η_b : ℝ}
    (η_hid : Fin (k + 1) → ℝ)
    (hR_mu : 0 < R_mu) (hμ : vecNormSq μ = R_mu ^ 2) (hσ_1 : 0 < σ_1)
    (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hZ0 : 0 < Z_0) (hZ_tail : W.Z_tail ≤ Z_0)
    (hη₁ : 0 < η₁) (hm_crit : multihopCriticalWidth k ρ_out δ ≤ m)
    (C_mat : Fin (k + 2) → Matrix (Fin m) (Fin 1) ℝ) (hC : ∀ ℓ j b, |C_mat ℓ j b| ≤ 1)
    (hρ_rms : ∀ ℓ : Fin (k + 2),
      2 * (initLayerRMS W σ_1 σ_hid R_mu ℓ.val / (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ))) ^ 2 ≤ ρ_out)
    (hε_max : ∀ ℓ : Fin (k + 2),
      (W.L_σ / W.h) * (initLayerRMS W σ_1 σ_hid R_mu ℓ.val / Real.sqrt ρ_out) +
        W.L_σ * Real.sqrt (66 * subsetEntropy ρ_out) ≤ ε_max)
    (hdom : 4 * ((k : ℝ) + 2) * (4 * W.L_σ) ^ (k + 1) * ε_max ≤
      (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)) ^ (k + 2)) :
    let z_2 := m2ActiveCenter W hz_star
    1 - δ ≤ unifProb (fun ω : BareRandomEnsemble k m d 1 =>
      let θ_0 := simMultiBareInit σ_1 σ_hid σ_out ω
      let v_0 := multihopPullbackVec σ_hid σ_out ω 0 0
      let traj := simMultiCESGDTraj W z_2 μ η₁ η_hid η_out η_b θ_0
      MultihopWaveletIgnitionProp W hz_star μ R_mu σ_1 σ_hid σ_out ρ_out Z_0 C_mat ω ∧
      (∀ C_0 : ℝ, ∀ t : ℕ, ∀ x : Fin d → ℝ,
        simMultiLogit (fun z => W.σ z + C_0) z_2 (traj t) x = simMultiLogit W.σ z_2 (traj t) x) ∧
      0 < v_0 ⬝ᵥ (simMultiDz1 (traj 1) μ - simMultiDz1 θ_0 μ) ∧
      0 < frobSq ((traj 1).W₁ - θ_0.W₁)) := by
  have hm : 0 < m := lt_of_lt_of_le (Nat.succ_pos _) hm_crit
  obtain ⟨_, hw_pos, _, _, _, hs0_ge, _⟩ := m2ActiveCenter_spec W hz_star
  have hs0_pos : 0 < symSecant W.σ W.h (m2ActiveCenter W hz_star) := lt_of_lt_of_le hw_pos hs0_ge
  refine (multihopGoodEvent_prob hd μ hR_mu.le hσ_1.le hσ_hid hσ_out hρ0 hρ1 hδ0 hδ1 hμ.le hm_crit).trans
    (unifProb_mono fun ω hω => ?_)
  set z_2 := m2ActiveCenter W hz_star
  set θ_0 := simMultiBareInit σ_1 σ_hid σ_out ω
  set v_0 := multihopPullbackVec σ_hid σ_out ω 0 0
  set traj := simMultiCESGDTraj W z_2 μ η₁ η_hid η_out η_b θ_0
  have hign := multihopGoodEvent_imp_ignition W hz_star hm μ hR_mu.le hσ_1.le hσ_hid hσ_out
    hρ0 hρ1 hZ0 hZ_tail C_mat hC hρ_rms hε_max hdom hω
  have hv0_pos : 0 < vecNormSq v_0 := by
    have hl := (hω.2.2.2.1 0).1; simp only [Fin.val_zero, Nat.sub_zero] at hl
    exact lt_of_lt_of_le (by positivity) hl
  have hdot_pos : 0 < v_0 ⬝ᵥ (simMultiDz1 (traj 1) μ - simMultiDz1 θ_0 μ) := by
    have hstep : simMultiDz1 (traj 1) μ - simMultiDz1 θ_0 μ =
        ((η₁ * R_mu ^ 2) / 2) •
          (simMultiQPos W z_2 μ θ_0 • simMultiDeltaTrace W z_2 θ_0 μ 0 +
           simMultiQNeg W z_2 μ θ_0 • simMultiDeltaTrace W z_2 θ_0 (-μ) 0) := by
      change simMultiDz1 (simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b θ_0) μ - _ = _
      rw [simMultiDz1_succ W z_2 μ hμ]; abel
    rw [hstep, dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hfl_pos : 0 < (1 / 2 : ℝ) * (symSecant W.σ W.h z_2) ^ (k + 2) * vecNormSq v_0 := by positivity
    exact mul_pos (by positivity) (add_pos
      (mul_pos (simMultiQ_bounds W z_2 μ θ_0).1.1 (lt_of_lt_of_le hfl_pos hign.2.2.2.2.2.1))
      (mul_pos (simMultiQ_bounds W z_2 μ θ_0).2.1 (lt_of_lt_of_le hfl_pos hign.2.2.2.2.2.2)))
  have hfrob_pos : 0 < frobSq ((traj 1).W₁ - θ_0.W₁) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hv_vn : 0 < vecNorm v_0 := Real.sqrt_pos.mpr hv0_pos
    let δ1 : ℝ := v_0 ⬝ᵥ (simMultiDz1 (traj 1) μ - simMultiDz1 θ_0 μ)
    let c_p : ℝ := δ1 / (vecNorm v_0 * Real.sqrt (m : ℝ))
    have hproj : c_p * vecNorm v_0 * Real.sqrt (m : ℝ) ≤ |v_0 ⬝ᵥ meanZeroProj (((traj 1).W₁ - θ_0.W₁) *ᵥ μ)| := by
      rw [Matrix.sub_mulVec, meanZeroProj_sub,
        show c_p * vecNorm v_0 * Real.sqrt (m : ℝ) = δ1 by
          dsimp [c_p]; field_simp [hv_vn.ne', (Real.sqrt_pos.mpr hm_pos).ne']]
      exact le_abs_self _
    have hmb := temporal_macroscopic_frob_of_proj θ_0.W₁ (traj 1).W₁ μ v_0 hR_mu hμ.le hv0_pos
      (by dsimp [c_p, δ1]; positivity) hproj
    exact lt_of_lt_of_le (by dsimp [c_p, δ1]; positivity) hmb
  exact ⟨hign, fun C_0 t x => (simMultiLogit_shift_invariant W.σ C_0 z_2 (traj t) x).2.2,
    hdot_pos, hfrob_pos⟩

/-- **Integrated Sufficiency + Necessity Characterization**: unifies high-probability `$t = 0$`
spatial wavelet ignition, CE non-stagnation, and the 4-way necessity tetrad
(`wavelet_ratchet_necessity_tetrad`) for any `(M2)` wavelet `W`. -/
theorem wavelet_spacetime_sufficiency_and_necessity (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) {k m d : ℕ} (hd : 0 < d) (μ : Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out δ Z_0 ε_max : ℝ}
    (hR_mu : 0 ≤ R_mu) (hσ_1 : 0 ≤ σ_1) (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hZ0 : 0 < Z_0) (hZ_tail : W.Z_tail ≤ Z_0) (hμ : vecNormSq μ ≤ R_mu ^ 2)
    (hm_crit : multihopCriticalWidth k ρ_out δ ≤ m)
    (C_mat : Fin (k + 2) → Matrix (Fin m) (Fin 1) ℝ) (hC : ∀ ℓ j b, |C_mat ℓ j b| ≤ 1)
    (hρ_rms : ∀ ℓ : Fin (k + 2),
      2 * (initLayerRMS W σ_1 σ_hid R_mu ℓ.val / (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ))) ^ 2 ≤ ρ_out)
    (hε_max : ∀ ℓ : Fin (k + 2),
      (W.L_σ / W.h) * (initLayerRMS W σ_1 σ_hid R_mu ℓ.val / Real.sqrt ρ_out) +
        W.L_σ * Real.sqrt (66 * subsetEntropy ρ_out) ≤ ε_max)
    (hdom : 4 * ((k : ℝ) + 2) * (4 * W.L_σ) ^ (k + 1) * ε_max ≤
      (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)) ^ (k + 2)) :
    (1 - δ ≤ unifProb (fun ω : BareRandomEnsemble k m d 1 =>
      MultihopWaveletIgnitionProp W hz_star μ R_mu σ_1 σ_hid σ_out ρ_out Z_0 C_mat ω)) ∧
    (∀ {f_pos f_neg ε_goal : ℝ}, 0 < ε_goal → ε_goal < binaryLogisticLoss f_pos f_neg →
      min (1 / 2 : ℝ) (ε_goal / 2) < logisticResidual f_pos + logisticResidual (-f_neg)) ∧
    (∀ {k' m' d' : ℕ} (z_2 : ℝ) (μ' : Fin d' → ℝ) (θ : SimMultiParam k' m' d'),
      meanZeroProj (θ.W₁ *ᵥ μ') = 0 →
      simMultiLogit W.σ z_2 θ μ' = simMultiLogit W.σ z_2 θ (-μ') ∧
      Real.log 2 ≤ binaryLogisticLoss (simMultiLogit W.σ z_2 θ μ') (simMultiLogit W.σ z_2 θ (-μ'))) ∧
    (∀ {k' m' : ℕ} (a b z_2 : ℝ) (θ : SimMultiParam k' m' 2),
      (∑ s : Fin 4, paritySign s * simMultiLogit (affineAct a b) z_2 θ (parityInput s) = 0) ∧
      Real.log 2 ≤ parityLogisticRisk (fun x => simMultiLogit (affineAct a b) z_2 θ x)) ∧
    (∀ {r_task N : ℕ} {m_l : ℕ → ℕ} (L : ℕ)
      (W_0 Δ_res : ∀ ℓ, Matrix (Fin (m_l (ℓ + 1))) (Fin (m_l ℓ)) ℝ)
      (U_coh : ∀ ℓ, Matrix (Fin (m_l (ℓ + 1))) (Fin r_task) ℝ)
      (Q : ∀ ℓ, Matrix (Fin (m_l ℓ)) (Fin r_task) ℝ) (b_t : ∀ ℓ, Fin (m_l (ℓ + 1)) → ℝ)
      (π : Fin N ≃ Fin N) (h_samp : Fin N → Fin (m_l 0) → ℝ) (y_cols : Fin r_task → Fin N → ℝ),
      (∀ a s, y_cols a (π s) = -y_cols a s) → (∀ a s, |y_cols a s| ≤ 1) →
      (∀ s, h_samp (π s) = h_samp s) →
      let h_L := fun s => spatialChainEval W W_0 Δ_res U_coh Q b_t (h_samp s) L
      let C_L : Matrix (Fin (m_l L)) (Fin r_task) ℝ := Matrix.of fun i a => (∑ s, y_cols a s • h_L s) i
      C_L = 0 ∧ (1 ≤ r_task → ¬ (gram C_L).PosDef ∧
        ¬ ∃ S_L : RatchetState (m_l L) r_task, S_L.H_coh = C_L)) ∧
    (∀ {r N_out : ℕ} {B_monopoly : ℝ}, 0 < B_monopoly → ∀ (R_tail : ℝ), W.Z_tail ≤ R_tail →
      W.φ_tail R_tail ≤ B_monopoly / (2 * ((r : ℝ) * (N_out : ℝ) + 1)) →
      (r : ℝ) * (N_out : ℝ) * (W.φ_tail R_tail) ^ 2 < B_monopoly ^ 2 ∧
      (∀ z_val : ℝ, R_tail ≤ |z_val| → |jetK W.σ W.h W.k_star z_val| < B_monopoly)) := by
  have hnec := wavelet_ratchet_necessity_tetrad.{0, 0, 0} W
  exact ⟨multihop_wavelet_spatial_ignition_prob W hz_star hd μ hR_mu hσ_1 hσ_hid hσ_out
      hρ0 hρ1 hδ0 hδ1 hZ0 hZ_tail hμ hm_crit C_mat hC hρ_rms hε_max hdom,
    fun hε hl => (binaryLogisticLoss_gt_imp_residual_sum_gt hε hl).2,
    hnec.1, fun a b z_2 θ => ⟨(hnec.2.1 a b z_2 θ).2.1, (hnec.2.1 a b z_2 θ).2.2⟩,
    hnec.2.2.1, hnec.2.2.2.2.2⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure
