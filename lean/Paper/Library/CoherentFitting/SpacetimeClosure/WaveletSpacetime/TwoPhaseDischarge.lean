module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.StepOneIgnition

/-!
# `WaveletSpacetime.TwoPhaseDischarge`

General `(N, C)` bare-MLP two-phase non-lazy full trajectory discharge (`0 → T_1 → τ_*`)
(`two_phase_nonlazy_full_trajectory_discharge`).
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

/-- **General `(N, C)` Bare-MLP Two-Phase Non-Lazy Full Trajectory Discharge (`0 → T_1 → τ_*`)**:
- **ZERO `∀ t` / `traj t` premises** (ONLY concrete static entry conditions at `θ_0` and the exact
  deterministic Phase-I iterate `θ_1 = bareMLPCESGDTraj ... θ_0 T_1`);
- **ZERO `P_⊥` (`meanZeroProj`)** (100% standard bare multiclass MLP `BareMLPParam k m d C` with
  trainable biases `(b₁, b_hid, b_out)`);
- **ZERO black-box `(hPhase1_ball, hContrast_ig, hStep_hid)`** (hidden step drift is proved
  automatically via `bareMLPCESGDStep_hidDist_le_on_ball` with coupled Phase-II hidden step sizes
  `η₁_II, η_b1_II, η_hid_II, η_bhid_II ≤ η_hid_sc` and pure `L^2(μ)` data bound `R_X`);
- Couples Phase I (`0 → T_1`: macroscopic non-lazy Layer-1 displacement `Δ_1 > 0`) directly into
  Phase II (`T_1 → T_1 + τ_2`: `bregman_empirical_ce_trajectory_discharge`), certifying:
  1. Finite arrival `∃ τ_star, T_1 ≤ τ_star ≤ T_1 + T_max2`, `bareMLPEmpCELoss W.σ (traj τ_star) X y ≤ ε_goal`;
  2. Exact cumulative Phase-II Bregman energy budget `≤ 4 * L_1` and active-shell `PosDef` & `det` floor;
  3. Persistent macroscopic non-lazy Layer-1 movement `Δ_1 / 2 ≤ √(frobSq ((traj τ_star).W₁ - θ_0.W₁))`
     and `(traj τ_star).W₁ ≠ θ_0.W₁`;
  4. Exact Law-4 output common-mode conservation for ALL `t : ℕ`. -/
theorem two_phase_nonlazy_full_trajectory_discharge
    (W : OrderKJetMotherWavelet) {k m d C N r_task : ℕ} (hN : 1 ≤ N) (hC : 2 ≤ C)
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) (U : Matrix (Fin N) (Fin r_task) ℝ)
    (T_1 : ℕ) (hT1 : 1 ≤ T_1)
    (η₁_I η_b1_I : ℝ) (η_hid_I η_bhid_I : Fin (k + 1) → ℝ) (η_out_I η_bout_I : ℝ)
    (η₁_II η_b1_II : ℝ) (η_hid_II η_bhid_II : Fin (k + 1) → ℝ) (η_out_II : ℝ)
    (θ_0 : BareMLPParam k m d C)
    {Δ_1 R_X G_11 B_b11 G_st1 B_bst1 μ_act δ_0 Λ_0 B_H2 B_hid2 c_U θ_leak η_hid_sc ε_goal : ℝ}
    (hU : Uᵀ * U = 1)
    (hΔ1 : 0 < Δ_1) (hRX : 0 ≤ R_X)
    (hG11 : 0 ≤ G_11) (hBb11 : 0 ≤ B_b11) (hGst1 : 0 ≤ G_st1) (hBbst1 : 0 ≤ B_bst1)
    (hμ_act : 0 < μ_act) (hδ0 : 0 ≤ δ_0) (hΛ0 : 0 ≤ Λ_0)
    (hBH2 : 0 ≤ B_H2) (hBhid2 : 0 ≤ B_hid2)
    (hcU : 0 < c_U) (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1) (hε_goal : 0 < ε_goal)
    -- Pure `L^2(μ)` data bound (Design Law 2 — zero per-sample `ℓ_∞` cap)
    (hX_l2 : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ R_X ^ 2)
    -- Phase I: macroscopic non-lazy Layer-1 displacement at deterministic iterate `θ_1 = traj T_1`
    (hPhase1_disp : Δ_1 ≤ Real.sqrt (frobSq
      ((bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1).W₁ - θ_0.W₁)))
    -- Static Phase-II entry norms & active-shell geometry at `θ_1`
    (hW1_1 : ∀ v : Fin d → ℝ, vecNorm
      ((bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1).W₁ *ᵥ v) ≤ G_11 * vecNorm v)
    (hb1_1 : vecNorm (bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1).b₁ ≤ B_b11)
    (hWst_1 : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm
      ((bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1).W_hid ℓ *ᵥ v) ≤ G_st1 * vecNorm v)
    (hWstT_1 : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm
      (((bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1).W_hid ℓ)ᵀ *ᵥ v) ≤ G_st1 * vecNorm v)
    (hbst_1 : ∀ ℓ : Fin (k + 1), vecNorm
      ((bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1).b_hid ℓ) ≤ B_bst1)
    (hCoerc1 : ∀ v : Fin r_task → ℝ, μ_act * (v ⬝ᵥ v) ≤
      ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X
        (bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1)))ᵀ *ᵥ v) ⬝ᵥ
      ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X
        (bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1)))ᵀ *ᵥ v))
    (hLeak1 : ∀ Z : Matrix (Fin N) (Fin C) ℝ,
      frobSq ((((1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X
        (bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1)) -
        U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X
          (bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1))))ᵀ * Z) ≤
        δ_0 ^ 2 * frobSq Z)
    (hOp1 : ∀ G : Matrix (Fin (m + 1)) (Fin C) ℝ,
      frobSq (((1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X
        (bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1)) * G) ≤
        Λ_0 ^ 2 * frobSq G)
    (hLeakCap : (δ_0 + B_H2) ^ 2 * 2 ≤ θ_leak ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U))
    -- Static subspace residual floor on the `θ_1`-ball (NO `∀ t`, NO `traj t`)
    (hSub_floor :
      let θ_1 := bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1
      let L_1 := bareMLPEmpCELoss W.σ θ_1 X y
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let Λ_W1 := Real.sqrt (frobSq θ_1.W_out + vecNormSq θ_1.b_out) +
        Real.sqrt ((4 * L_1 / c_act + 1) * (4 * L_1))
      ∀ θ : BareMLPParam k m d C,
        bareMLPHidDist θ θ_1 ≤ B_hid2 →
        Real.sqrt (frobSq θ.W_out + vecNormSq θ.b_out) ≤ Λ_W1 →
        ε_goal < bareMLPEmpCELoss W.σ θ X y →
        c_U ≤ frobSq (Uᵀ * Matrix.of fun s c =>
          Real.sqrt (N : ℝ) * baseResidual (logitProb fun i' c' => bareMLPLogit W.σ θ (X i') c') y s c))
    -- Ball radius, `L^2(μ)` Lipschitz budget, and non-lazy persistence budget
    (hBH2_act : B_H2 ≤ (1 / 4 : ℝ) * Real.sqrt μ_act)
    (hBH2_hid :
      (W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
        (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)) * B_hid2 ≤ B_H2)
    (hBhid2_nonlazy : B_hid2 ≤ Δ_1 / 2)
    -- Coupled Phase-II readout & hidden step sizes (zero decoupled ghost scalar!)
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
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let Λ_W1 := Real.sqrt (frobSq θ_1.W_out + vecNormSq θ_1.b_out) +
        Real.sqrt ((4 * L_1 / c_act + 1) * (4 * L_1))
      let G_hid_cap := bareMLPHidGradCap W k m G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W1
      (4 * L_1 / c_act + 1) * (η_hid_sc * G_hid_cap) ≤ η_out_II * B_hid2)
    (hη_hid_lin :
      let θ_1 := bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1
      let L_1 := bareMLPEmpCELoss W.σ θ_1 X y
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let Λ_W1 := Real.sqrt (frobSq θ_1.W_out + vecNormSq θ_1.b_out) +
        Real.sqrt ((4 * L_1 / c_act + 1) * (4 * L_1))
      let L_H_l2 := W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
        (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)
      let G_hid_cap := bareMLPHidGradCap W k m G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W1
      Real.sqrt 2 * (L_H_l2 * (Λ_W1 + 1) * G_hid_cap) * η_hid_sc ≤ (η_out_II / 8) * c_act)
    (hη_hid_quad :
      let θ_1 := bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1
      let L_1 := bareMLPEmpCELoss W.σ θ_1 X y
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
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
    let H_emp := fun θ => (1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X θ
    let μ_eff := (9 / 16 : ℝ) * μ_act
    let c_act := (1 - θ_leak) ^ 2 * μ_eff * c_U
    let L_1 := bareMLPEmpCELoss W.σ θ_1 X y
    let T_max2 := Nat.ceil (4 * L_1 / (η_out_II * c_act)) + 1
    let g_out := fun t => (bareMLPAugFeatRaw W.σ X (traj t))ᵀ *
      Matrix.of fun s c => baseResidual (logitProb fun i' c' => bareMLPLogit W.σ (traj t) (X i') c') y s c
    -- (1) Phase I non-lazy displacement at `T_1`
    (1 ≤ T_1 ∧ traj T_1 = θ_1 ∧
      Δ_1 ≤ Real.sqrt (frobSq ((traj T_1).W₁ - θ_0.W₁)) ∧
      (traj T_1).W₁ ≠ θ_0.W₁) ∧
    -- (2) Exact Law-4 output common-mode conservation for ALL `t : ℕ`
    (∀ t : ℕ,
      ((traj t).W_out)ᵀ *ᵥ (fun _ => 1) = θ_0.W_outᵀ *ᵥ (fun _ => 1) ∧
      ∑ c : Fin C, (traj t).b_out c = ∑ c : Fin C, θ_0.b_out c) ∧
    -- (3) Phase II Bregman discharge + persistent non-lazy movement at arrival `τ_star`
    (0 < c_act ∧
      ∃ τ_star : ℕ, T_1 ≤ τ_star ∧ τ_star ≤ T_1 + T_max2 ∧
        bareMLPEmpCELoss W.σ (traj τ_star) X y ≤ ε_goal ∧
        (∀ s : ℕ, s < τ_star - T_1 → ε_goal < bareMLPEmpCELoss W.σ (traj (T_1 + s)) X y) ∧
        (∑ s ∈ Finset.range (τ_star - T_1), η_out_II * frobSq (g_out (T_1 + s)) ≤ 4 * L_1) ∧
        (∀ s : ℕ, s ≤ τ_star - T_1 →
          bareMLPHidDist (traj (T_1 + s)) θ_1 ≤ B_hid2 ∧
          (gram (Uᵀ * H_emp (traj (T_1 + s)))ᵀ).PosDef ∧
          μ_eff ^ r_task ≤ (gram (Uᵀ * H_emp (traj (T_1 + s)))ᵀ).det ∧
          (m + 1 < N → (H_emp (traj (T_1 + s)) * (H_emp (traj (T_1 + s)))ᵀ).det = 0)) ∧
        Δ_1 / 2 ≤ Real.sqrt (frobSq ((traj τ_star).W₁ - θ_0.W₁)) ∧
        (Δ_1 / 2) ^ 2 ≤ frobSq ((traj τ_star).W₁ - θ_0.W₁) ∧
        (traj τ_star).W₁ ≠ θ_0.W₁) := by
  intro θ_1 traj H_emp μ_eff c_act L_1 T_max2 g_out
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htraj_T1 : traj T_1 = θ_1 :=
    bareMLPTwoPhaseCESGDTraj_le W X y T_1 _ _ _ _ _ _ _ _ _ _ _ _ θ_0 le_rfl
  have hW1_ne_T1 : (traj T_1).W₁ ≠ θ_0.W₁ := fun heq => by
    rw [htraj_T1] at heq
    have h0 : Real.sqrt (frobSq (θ_1.W₁ - θ_0.W₁)) = 0 := by rw [heq, sub_self]; simp [frobSq]
    linarith [hΔ1, hPhase1_disp, h0]
  -- Pack hidden parameters `Θ_hid` and bias-augmented readout `Matrix (Fin (m + 1)) (Fin C) ℝ`
  let Θ_hid := Matrix (Fin m) (Fin d) ℝ × (Fin m → ℝ) ×
    (Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ) × (Fin (k + 1) → Fin m → ℝ)
  let packW : Matrix (Fin C) (Fin m) ℝ → (Fin C → ℝ) → Matrix (Fin (m + 1)) (Fin C) ℝ :=
    fun W_out b_out => Matrix.of fun j c => Fin.snoc (α := fun _ => ℝ) (fun j' => W_out c j') (b_out c) j
  let unpackWOut : Matrix (Fin (m + 1)) (Fin C) ℝ → Matrix (Fin C) (Fin m) ℝ :=
    fun W => Matrix.of fun c j => W j.castSucc c
  let unpackBOut : Matrix (Fin (m + 1)) (Fin C) ℝ → Fin C → ℝ :=
    fun W c => W (Fin.last m) c
  let packP : Θ_hid → Matrix (Fin (m + 1)) (Fin C) ℝ → BareMLPParam k m d C :=
    fun p W_aug => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, unpackWOut W_aug, unpackBOut W_aug⟩
  let unpackH : BareMLPParam k m d C → Θ_hid :=
    fun θ => (θ.W₁, θ.b₁, θ.W_hid, θ.b_hid)
  have hpackW_round : ∀ W_aug : Matrix (Fin (m + 1)) (Fin C) ℝ,
      packW (unpackWOut W_aug) (unpackBOut W_aug) = W_aug := fun W_aug => by
    ext j c; induction j using Fin.lastCases <;> simp [packW, unpackWOut, unpackBOut, Fin.snoc]
  have hpackW_frob : ∀ (W_out : Matrix (Fin C) (Fin m) ℝ) (b_out : Fin C → ℝ),
      frobSq (packW W_out b_out) = frobSq W_out + vecNormSq b_out := fun W_out b_out => by
    unfold frobSq vecNormSq packW
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ c : Fin C, (Matrix.of (fun j c =>
        Fin.snoc (α := fun _ => ℝ) (fun j' => W_out c j') (b_out c) j) (Fin.last m) c) ^ 2 =
        ∑ c : Fin C, (b_out c) ^ 2 :=
      Finset.sum_congr rfl fun c _ => by simp [Fin.snoc]
    have hcast : ∑ j : Fin m, ∑ c : Fin C, (Matrix.of (fun j c =>
        Fin.snoc (α := fun _ => ℝ) (fun j' => W_out c j') (b_out c) j) j.castSucc c) ^ 2 =
        ∑ c : Fin C, ∑ j : Fin m, (W_out c j) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by simp [Fin.snoc]
    rw [hlast, hcast]
  have hpack_frob_eq : ∀ W_aug : Matrix (Fin (m + 1)) (Fin C) ℝ,
      frobSq (unpackWOut W_aug) + vecNormSq (unpackBOut W_aug) = frobSq W_aug := fun W_aug => by
    rw [← hpackW_frob, hpackW_round]
  let H_raw : Θ_hid → Matrix (Fin N) (Fin (m + 1)) ℝ := fun p =>
    bareMLPAugFeatRaw W.σ X (packP p 0)
  let d_hid : Θ_hid → Θ_hid → ℝ := fun p₁ p₂ => bareMLPHidDist (packP p₁ 0) (packP p₂ 0)
  let step_hid : Θ_hid → Matrix (Fin (m + 1)) (Fin C) ℝ → Θ_hid := fun p W_aug =>
    unpackH (bareMLPCESGDStep W X y η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_out_II (packP p W_aug))
  have hH_raw_indep : ∀ θ : BareMLPParam k m d C,
      H_raw (unpackH θ) = bareMLPAugFeatRaw W.σ X θ := fun θ => by
    ext s j
    dsimp only [H_raw, bareMLPAugFeatRaw, Matrix.of_apply]
    have hh : bareMLPHTrace W.σ (packP (unpackH θ) 0) (X s) (Fin.last (k + 1)) =
        bareMLPHTrace W.σ θ (X s) (Fin.last (k + 1)) :=
      WaveletSpacetimeClosure.bareMLPHTrace_hid_indep W.σ _ _ rfl rfl rfl rfl (X s) (Fin.last (k + 1))
    rw [hh]
  have hlogit_eq : ∀ (p : Θ_hid) (W_aug : Matrix (Fin (m + 1)) (Fin C) ℝ) (s : Fin N) (c : Fin C),
      (H_raw p * W_aug) s c = bareMLPLogit W.σ (packP p W_aug) (X s) c := fun p W_aug s c => by
    have hh : bareMLPHTrace W.σ (packP p 0) (X s) (Fin.last (k + 1)) =
        bareMLPHTrace W.σ (packP p W_aug) (X s) (Fin.last (k + 1)) :=
      WaveletSpacetimeClosure.bareMLPHTrace_hid_indep W.σ _ _ rfl rfl rfl rfl (X s) (Fin.last (k + 1))
    simp only [H_raw, bareMLPAugFeatRaw, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_castSucc,
      Fin.snoc_last, Fin.snoc_castSucc, one_mul, bareMLPLogit, Pi.add_apply, Matrix.mulVec, dotProduct,
      packP, unpackWOut, unpackBOut]
    rw [hh]; congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let W_out_1 : Matrix (Fin (m + 1)) (Fin C) ℝ := packW θ_1.W_out θ_1.b_out
  have hpack_θ1 : packP (unpackH θ_1) W_out_1 = θ_1 := by
    apply bareMLPParam_ext <;> try rfl
    · ext c j; simp [packP, unpackWOut, W_out_1, packW, Fin.snoc]
    · ext c; simp [packP, unpackBOut, W_out_1, packW, Fin.snoc]
  have hL1_eq : empiricalCELoss (fun s c => (H_raw (unpackH θ_1) * W_out_1) s c) y = L_1 := by
    simp_rw [hlogit_eq, hpack_θ1]
    exact (bareMLP_empCELoss_eq_empiricalCELoss W.σ θ_1 X y).symm
  -- Lipschitz sensitivity on `θ_1`-ball via `bareMLP_hidden_lipschitz_l2_on_ball`
  let L_H_l2 := W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
    (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)
  have hLH_nn : 0 ≤ L_H_l2 :=
    mul_nonneg (mul_nonneg W.hL_pos.le (m2StageLipCoeff_nonneg W (fun _ => m)
      (add_nonneg hG11 hBhid2) (add_nonneg hBb11 hBhid2) (add_nonneg hGst1 hBhid2) (add_nonneg hBbst1 hBhid2)
      zero_le_one (k + 1))) (Real.sqrt_nonneg _)
  have hLip_H : ∀ p₁ p₂ : Θ_hid, d_hid p₁ (unpackH θ_1) ≤ B_hid2 → d_hid p₂ (unpackH θ_1) ≤ B_hid2 →
      Real.sqrt (frobSq ((1 / Real.sqrt (N : ℝ)) • (H_raw p₁ - H_raw p₂))) ≤ L_H_l2 * d_hid p₁ p₂ := by
    intro p₁ p₂ h1 h2
    have h1' : bareMLPHidDist (packP p₁ 0) θ_1 ≤ B_hid2 := h1
    have h2' : bareMLPHidDist (packP p₂ 0) θ_1 ≤ B_hid2 := h2
    have hlip := bareMLP_hidden_lipschitz_l2_on_ball W hN X θ_1 hG11 hBb11 hGst1 hBbst1 hBhid2
      hX_l2 hW1_1 hb1_1 hWst_1 hbst_1 (packP p₁ 0) (packP p₂ 0) h1' h2'
    have hfsq_eq : frobSq ((1 / Real.sqrt (N : ℝ)) • (H_raw p₁ - H_raw p₂)) =
        frobSq ((Matrix.of fun s j => (1 / Real.sqrt (N : ℝ)) * bareMLPHTrace W.σ (packP p₁ 0) (X s) (Fin.last (k + 1)) j) -
                (Matrix.of fun s j => (1 / Real.sqrt (N : ℝ)) * bareMLPHTrace W.σ (packP p₂ 0) (X s) (Fin.last (k + 1)) j)) := by
      unfold frobSq
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fin.sum_univ_castSucc]
      have hlast : (((1 / Real.sqrt (N : ℝ)) • (H_raw p₁ - H_raw p₂)) s (Fin.last m)) ^ 2 = 0 := by
        simp [H_raw, bareMLPAugFeatRaw, Fin.snoc]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [H_raw, bareMLPAugFeatRaw, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
        Fin.snoc_castSucc, smul_eq_mul]
      ring
    rw [hfsq_eq]; exact hlip
  -- Automatic `hStep_hid` via `bareMLPCESGDStep_hidDist_le_on_ball`
  let Λ_W1 := Real.sqrt (frobSq θ_1.W_out + vecNormSq θ_1.b_out) +
    Real.sqrt ((4 * L_1 / c_act + 1) * (4 * L_1))
  let G_hid_cap := bareMLPHidGradCap W k m G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W1
  have hΛW1_nn : 0 ≤ Λ_W1 := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hGhid_nn : 0 ≤ G_hid_cap :=
    bareMLPHidGradCap_nonneg W k m hG11 hBb11 hGst1 hBbst1 hRX hBhid2 hΛW1_nn
  have hStep_hid : ∀ p : Θ_hid, ∀ W_aug : Matrix (Fin (m + 1)) (Fin C) ℝ,
      d_hid p (unpackH θ_1) ≤ B_hid2 →
      Real.sqrt (frobSq W_aug) ≤ Real.sqrt (frobSq W_out_1) +
        Real.sqrt ((4 * empiricalCELoss (fun i c => (H_raw (unpackH θ_1) * W_out_1) i c) y /
          ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
          (4 * empiricalCELoss (fun i c => (H_raw (unpackH θ_1) * W_out_1) i c) y)) →
      d_hid (step_hid p W_aug) p ≤ η_hid_sc * G_hid_cap := by
    intro p W_aug hp hW
    rw [hL1_eq, hpackW_frob] at hW
    have hW' : Real.sqrt (frobSq (packP p W_aug).W_out + vecNormSq (packP p W_aug).b_out) ≤ Λ_W1 := by
      dsimp only [packP]; rw [hpack_frob_eq]; exact hW
    exact bareMLPCESGDStep_hidDist_le_on_ball W hN X y θ_1 η_hid_II η_bhid_II
      hG11 hBb11 hGst1 hBbst1 hRX hBhid2 hΛW1_nn hη_hid_sc_nn
      hη1_II_nn hη1_II_le hηb1_II_nn hηb1_II_le hηhid_II_nn hηhid_II_le hηbhid_II_nn hηbhid_II_le
      hη_out_pos.le hη_out_pos.le hX_l2 hW1_1 hb1_1 hWst_1 hWstT_1 hbst_1
      (packP p W_aug) hp hW'
  -- Subspace residual floor on `θ_1`-ball
  have hSub_floor' : ∀ p : Θ_hid, ∀ W_aug : Matrix (Fin (m + 1)) (Fin C) ℝ,
      d_hid p (unpackH θ_1) ≤ B_hid2 →
      Real.sqrt (frobSq W_aug) ≤ Real.sqrt (frobSq W_out_1) +
        Real.sqrt ((4 * empiricalCELoss (fun i c => (H_raw (unpackH θ_1) * W_out_1) i c) y /
          ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
          (4 * empiricalCELoss (fun i c => (H_raw (unpackH θ_1) * W_out_1) i c) y)) →
      ε_goal < empiricalCELoss (fun i c => (H_raw p * W_aug) i c) y →
      c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
        Real.sqrt (N : ℝ) * baseResidual (logitProb fun i' c' => (H_raw p * W_aug) i' c') y i c) := by
    intro p W_aug hp hW hlt
    rw [hL1_eq, hpackW_frob] at hW
    have hW' : Real.sqrt (frobSq (packP p W_aug).W_out + vecNormSq (packP p W_aug).b_out) ≤ Λ_W1 := by
      dsimp only [packP]; rw [hpack_frob_eq]; exact hW
    simp_rw [hlogit_eq] at hlt ⊢
    rw [← bareMLP_empCELoss_eq_empiricalCELoss] at hlt
    exact hSub_floor (packP p W_aug) hp hW' hlt
  -- Call `bregman_empirical_ce_trajectory_discharge` directly on `θ_1`!
  have hBreg2 := bregman_empirical_ce_trajectory_discharge hN hC y U H_raw d_hid
    (fun p₁ p₂ => WaveletSpacetimeClosure.bareMLPHidDist_nn _ _) (fun p => WaveletSpacetimeClosure.bareMLPHidDist_self _)
    (fun p₁ p₂ p₃ => WaveletSpacetimeClosure.bareMLPHidDist_tri _ _ _)
    step_hid (unpackH θ_1) W_out_1
    hU hμ_act hδ0 hΛ0 hBH2 hBH2_act hcU hθ0 hθ1 hε_goal hGhid_nn
    (by rw [hH_raw_indep]; exact hCoerc1)
    (by rw [hH_raw_indep]; exact hLeak1)
    (by rw [hH_raw_indep]; exact hOp1)
    hLeakCap hLH_nn hBhid2 hBH2_hid hLip_H hStep_hid hSub_floor'
    hη_out_pos hη_out_1 hη_out_curv hη_out_W hη_hid_sc_nn
    (by rw [hL1_eq]; exact hη_hid_drift)
    (by rw [hL1_eq, hpackW_frob]; exact hη_hid_lin)
    (by rw [hL1_eq, hpackW_frob]; exact hη_hid_quad)
  dsimp only at hBreg2
  obtain ⟨hc_act_pos, τ_2, hτ2_le, hτ2_spec, hτ2_min, hτ2_en, hτ2_hid, _, hτ2_all, _⟩ := hBreg2
  -- Show Phase-II trajectory in `bregman_empirical_ce_trajectory_discharge` equals `traj (T_1 + s)`!
  let step2 : Θ_hid × Matrix (Fin (m + 1)) (Fin C) ℝ → Θ_hid × Matrix (Fin (m + 1)) (Fin C) ℝ := fun p =>
    let R_raw : Matrix (Fin N) (Fin C) ℝ :=
      Matrix.of fun i c => baseResidual (logitProb fun i' c' => (H_raw p.1 * p.2) i' c') y i c
    (step_hid p.1 p.2, p.2 - η_out_II • ((H_raw p.1)ᵀ * R_raw))
  let traj2 : ℕ → Θ_hid × Matrix (Fin (m + 1)) (Fin C) ℝ :=
    fun s => Nat.rec (unpackH θ_1, W_out_1) (fun _ p => step2 p) s
  have htraj2_eq : ∀ s : ℕ,
      traj2 s = (unpackH (traj (T_1 + s)), packW (traj (T_1 + s)).W_out (traj (T_1 + s)).b_out) := fun s => by
    induction s with
    | zero =>
      simp only [traj2, Nat.add_zero, htraj_T1, W_out_1]; rfl
    | succ s ih =>
      change step2 (traj2 s) = _
      rw [ih]
      let φ := traj (T_1 + s)
      have hnext : traj (T_1 + (s + 1)) =
          bareMLPCESGDStep W X y η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_out_II φ := by
        rw [show T_1 + (s + 1) = (T_1 + s) + 1 by omega]
        have hst := bareMLPTwoPhaseCESGDTraj_step W X y T_1
          η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I
          η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_out_II θ_0 (T_1 + s)
        have hnot : ¬ (T_1 + s < T_1) := by omega
        simpa only [hnot, ↓reduceIte] using hst
      have hpack_φ : packP (unpackH φ) (packW φ.W_out φ.b_out) = φ := by
        apply bareMLPParam_ext <;> try rfl
        · ext c j; simp [packP, unpackWOut, packW, Fin.snoc]
        · ext c; simp [packP, unpackBOut, packW, Fin.snoc]
      rw [hnext]
      apply Prod.ext
      · change unpackH (bareMLPCESGDStep W X y η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_out_II
          (packP (unpackH φ) (packW φ.W_out φ.b_out))) = _
        rw [hpack_φ]
      · ext j c
        dsimp only [step2]
        rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
        have hR : ∀ i : Fin N,
            baseResidual (logitProb fun i' c' => (H_raw (unpackH φ) * packW φ.W_out φ.b_out) i' c') y i c =
              (1 / (N : ℝ)) * bareMLPLogitGrad W.σ φ (X i) (y i) c := fun i => by
          simp_rw [hlogit_eq, hpack_φ]
          exact (WaveletSpacetimeClosure.bareMLP_logitGrad_eq_N_mul_baseResidual W.σ φ X y i c).symm
        change packW φ.W_out φ.b_out j c - η_out_II *
            ∑ i : Fin N, (H_raw (unpackH φ))ᵀ j i *
              baseResidual (logitProb fun i' c' => (H_raw (unpackH φ) * packW φ.W_out φ.b_out) i' c') y i c = _
        simp_rw [hR, hH_raw_indep]
        induction j using Fin.lastCases with
        | last =>
          simp only [packW, bareMLPAugFeatRaw, Matrix.of_apply, Matrix.transpose_apply,
            Fin.snoc_last, one_mul, bareMLPCESGDStep, ← Finset.mul_sum]
        | cast j' =>
          simp only [packW, bareMLPAugFeatRaw, Matrix.of_apply, Matrix.transpose_apply,
            Fin.snoc_castSucc, bareMLPCESGDStep]
          congr 1; congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  let τ_star : ℕ := T_1 + τ_2
  have hloss_s : ∀ s : ℕ,
      empiricalCELoss (fun i c => (H_raw (traj2 s).1 * (traj2 s).2) i c) y =
        bareMLPEmpCELoss W.σ (traj (T_1 + s)) X y := fun s => by
    rw [htraj2_eq s]
    have hpack_s : packP (unpackH (traj (T_1 + s))) (packW (traj (T_1 + s)).W_out (traj (T_1 + s)).b_out) =
        traj (T_1 + s) := by
      apply bareMLPParam_ext <;> try rfl
      · ext c j; simp [packP, unpackWOut, packW, Fin.snoc]
      · ext c; simp [packP, unpackBOut, packW, Fin.snoc]
    simp_rw [hlogit_eq, hpack_s]
    exact (bareMLP_empCELoss_eq_empiricalCELoss W.σ (traj (T_1 + s)) X y).symm
  have hgout_s : ∀ s : ℕ,
      (H_raw (traj2 s).1)ᵀ *
        Matrix.of (fun i c => baseResidual (logitProb fun i' c' => (H_raw (traj2 s).1 * (traj2 s).2) i' c') y i c) =
      g_out (T_1 + s) := fun s => by
    rw [htraj2_eq s]
    have hpack_s : packP (unpackH (traj (T_1 + s))) (packW (traj (T_1 + s)).W_out (traj (T_1 + s)).b_out) =
        traj (T_1 + s) := by
      apply bareMLPParam_ext <;> try rfl
      · ext c j; simp [packP, unpackWOut, packW, Fin.snoc]
      · ext c; simp [packP, unpackBOut, packW, Fin.snoc]
    have hM_eq : Matrix.of (fun i c => baseResidual (logitProb fun i' c' =>
        (H_raw (unpackH (traj (T_1 + s))) * packW (traj (T_1 + s)).W_out (traj (T_1 + s)).b_out) i' c') y i c) =
        Matrix.of (fun i c => baseResidual (logitProb fun i' c' => bareMLPLogit W.σ (traj (T_1 + s)) (X i') c') y i c) := by
      ext i c; simp only [Matrix.of_apply]; simp_rw [hlogit_eq, hpack_s]
    dsimp only [g_out]
    rw [hM_eq, hH_raw_indep]
  -- Persistent macroscopic non-lazy Layer-1 movement via reverse triangle inequality
  have hW1_21 : Real.sqrt (frobSq ((traj τ_star).W₁ - θ_1.W₁)) ≤ B_hid2 := by
    have hd : bareMLPHidDist (traj τ_star) θ_1 ≤ B_hid2 := by
      have h1 := congrArg Prod.fst (htraj2_eq τ_2)
      dsimp only [τ_star]
      have h2 : d_hid (unpackH (traj (T_1 + τ_2))) (unpackH θ_1) ≤ B_hid2 := by rwa [h1] at hτ2_hid
      exact h2
    have hs_nn : 0 ≤ ∑ ℓ : Fin (k + 1),
        (frobSq ((traj τ_star).W_hid ℓ - θ_1.W_hid ℓ) + vecNormSq ((traj τ_star).b_hid ℓ - θ_1.b_hid ℓ)) :=
      Finset.sum_nonneg fun ℓ _ => add_nonneg (frobSq_nonneg _) (vecNormSq_nonneg _)
    exact (Real.sqrt_le_sqrt (by linarith [vecNormSq_nonneg ((traj τ_star).b₁ - θ_1.b₁), hs_nn])).trans hd
  have hW1_macro_norm : Δ_1 / 2 ≤ Real.sqrt (frobSq ((traj τ_star).W₁ - θ_0.W₁)) := by
    have hneg : frobSq (θ_1.W₁ - (traj τ_star).W₁) = frobSq ((traj τ_star).W₁ - θ_1.W₁) := by
      unfold frobSq; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.sub_apply]; ring
    have hsp : θ_1.W₁ - θ_0.W₁ = ((traj τ_star).W₁ - θ_0.W₁) + (θ_1.W₁ - (traj τ_star).W₁) := by abel
    have htri : Real.sqrt (frobSq (θ_1.W₁ - θ_0.W₁)) ≤
        Real.sqrt (frobSq ((traj τ_star).W₁ - θ_0.W₁)) + Real.sqrt (frobSq ((traj τ_star).W₁ - θ_1.W₁)) := by
      rw [hsp, ← hneg]; exact frob_add_le _ _
    linarith [hPhase1_disp, hW1_21, hBhid2_nonlazy, htri]
  have hW1_macro_sq : (Δ_1 / 2) ^ 2 ≤ frobSq ((traj τ_star).W₁ - θ_0.W₁) := by
    have hsq := pow_le_pow_left₀ (by linarith) hW1_macro_norm 2
    rwa [Real.sq_sqrt (frobSq_nonneg _)] at hsq
  have hW1_ne_τ : (traj τ_star).W₁ ≠ θ_0.W₁ := fun heq => by
    have h0 : Real.sqrt (frobSq ((traj τ_star).W₁ - θ_0.W₁)) = 0 := by rw [heq, sub_self]; simp [frobSq]
    linarith [hΔ1, hW1_macro_norm, h0]
  refine ⟨⟨hT1, htraj_T1, by rw [htraj_T1]; exact hPhase1_disp, hW1_ne_T1⟩,
    fun t => bareMLPTwoPhaseCESGDTraj_Wout_common_mode_conserved W X y T_1 _ _ _ _ _ _ _ _ _ _ _ _ θ_0 t,
    hc_act_pos, τ_star, Nat.le_add_right T_1 τ_2,
    Nat.add_le_add_left (by dsimp [T_max2]; rw [← hL1_eq]; exact hτ2_le) T_1,
    by rw [← hloss_s τ_2]; exact hτ2_spec,
    fun s hs => by rw [Nat.add_sub_cancel_left] at hs; rw [← hloss_s s]; exact hτ2_min s hs,
    ?_, fun s hs => ?_, hW1_macro_norm, hW1_macro_sq, hW1_ne_τ⟩
  · rw [Nat.add_sub_cancel_left]
    refine (Finset.sum_congr rfl fun s _ => by rw [← hgout_s s]).le.trans ?_
    rwa [hL1_eq] at hτ2_en
  · rw [Nat.add_sub_cancel_left] at hs
    have ha := hτ2_all s hs
    have h1 : (traj2 s).1 = unpackH (traj (T_1 + s)) := congrArg Prod.fst (htraj2_eq s)
    have hH_eq : (1 / Real.sqrt (N : ℝ)) • H_raw (traj2 s).1 = H_emp (traj (T_1 + s)) := by
      rw [h1, hH_raw_indep]
    refine ⟨by change d_hid (unpackH (traj (T_1 + s))) (unpackH θ_1) ≤ B_hid2; rw [← h1]; exact ha.1,
      by rw [← hH_eq]; exact ha.2.1,
      by rw [← hH_eq]; exact ha.2.2.1,
      fun hunder => by rw [← hH_eq]; exact ha.2.2.2 hunder⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure
