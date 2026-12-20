module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Definition.TrainingAxioms.T1_DataLaplacian
public import Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
public import Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.GramLoewner
public import Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
public import Paper.Library.CoherentFitting.SpacetimeClosure.TwoPhaseJetRatchetClosure
public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
public import Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
public import Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
public import Paper.Chapters.AppA_SupportingLemmas.BaseSimplicityMinibatch
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BalancedScaleRegime
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BregmanCELoewnerCone
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseDischargeLemmas
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseDischargeCore
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.IgnitedShellClosure
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.FlagshipWallTwoBridge

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.FlagshipRatchetCorollary`

Unified flagship deterministic core
(`end_to_end_general_nc_ratchet_enclosure_corollary`):
two-phase general `(N, C)` arrival, Wall 2 Stage 2a & 2b unseen-risk enclosure across all classes,
and direct trajectory wiring of all 5 Appendix A theorems + Ch. 13.
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix Classical RealInnerProductSpace
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (gram pairing quadForm)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobInner)
open Paper.Library.CoherentFitting.SpacetimeClosure.TwoPhaseJetRatchetClosure
  (InBilateralLoewnerCone ratchetDropSum)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (valleyFinset valleyCard valleyAvg sum_valley_sub_valleyAvg_eq_zero)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (logitProb_pos logitProb_sum_one)
open Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain (spatialChainEval)
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
  (prodWeight empMeasure pushCellDist InGoodCellCoverage)
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
  (stageHiddenEval stageNetworkEval padFinMat)
open Paper.Chapters.AppA_SupportingLemmas.BaseSimplicityMinibatch
  (minibatch_within_valley_variance_poincare_bound ce_polynomial_goal_perturbation_closure)

noncomputable section
set_option autoImplicit false

/-! ## Section 4 — Flagship Deterministic Core (`end_to_end_general_nc_ratchet_enclosure_corollary`) -/

/-- **Unified Flagship End-to-End Deterministic Core
(`end_to_end_general_nc_ratchet_enclosure_corollary`)**:
- **Lock 1**: ZERO time-`t` or trajectory premises!
- **No `t = 0` `hCoerc0` and no lazy ball around `t = 0`**: Two-phase general `(N, C)` arrival
  (`0 → T_1` macroscopic contrast elevation → `T_1 → τ_star` Bregman empirical-CE discharge),
  preserving exact Law 4 `W_outᵀ *ᵥ 1_C` conservation and persistent non-lazy displacement
  `(1/2) * c_macro ≤ multiStageFrobDist L (traj τ_star).1 A_0`.
- **Upgraded Wall 2 Stage 2a (All Classes `c : Fin C`)**: Pure `L^2(π_X c)` cell variance
  `δ_cell_sq c` (zero `L^∞` sample cap!) + **horizon-free** total displacement
  `B_disp := max (B_p1 + B_hid2) (B_out1 + B_out2_cap)` via
  `bregman_effective_lipschitz_intra_cell_enclosure_l2_cell`, summed across all classes with `π_cls c`!
- **Upgraded Wall 2 Stage 2b (Spatial Filtering + Derived Alignment Floor)**:
  Derives `halign` directly from rank-`r_task` readout factorization `W_stᵀ = B_C * V_outᵀ`
  via `readout_alignment_margin_floor_of_loewner_sandwich` (zero black-box `halign`!) and applies
  `ratchet_flow_spatial_filtering_anisotropic_enclosure_l2_cell` (pure `L^2(π_X)` transverse
  variance `δ_perp_sq`, zero `L^∞` cap!) + Ch. 16 Theorem 16.1(2)
  `stopped_predictor_end_to_end_population_and_test_risk_l2`.
- **Direct Trajectory Wiring**: Directly wires **ALL 5 Appendix A theorems**
  (A.6(2) on `traj t`, A.21(1) + Ch. 13 on ignited shell `H_raw (traj T_1).1`, A.22(1)(a) on
  actual stopped logits `f_st (X_tr s) c` with `lam_tr`, A.23(2) on `W, T_1, loss_t, Uᵀ * H_emp (traj t).1`,
  A.24(2) on `τ_2, reg.η_out, μ_eff, loss_t T_1, ε_goal, H_emp (traj (T_1 + ·)).1, loss_t (T_1 + ·)`)! -/
theorem end_to_end_general_nc_ratchet_enclosure_corollary
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    (reg : BalancedRatchetScaleRegime W)
    {X_val A_cell : Type*} [Fintype X_val] [Fintype A_cell] [DecidableEq A_cell]
    {m : ℕ → ℕ} {L N C r_task N_val N' : ℕ}
    (hL : 1 ≤ L) (hN : 2 ≤ N) (hC : 2 ≤ C) (hr_pos : 0 < r_task) (hN_val : 0 < N_val) (hN' : 0 < N')
    -- General `(N, C)` training data & Data-Laplacian subspace
    (X_tr : Fin N → Fin (m 0) → ℝ) (y_tr : Fin N → Fin C)
    (U : Matrix (Fin N) (Fin r_task) ℝ)
    -- Initial network parameters & hidden update rule (ZERO `hCoerc0` at `t = 0`!)
    (A_0 : MultiStageOps m) (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (W_out_0 : Matrix (Fin (m L)) (Fin C) ℝ)
    (g_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C) ℝ → MultiStageOps m)
    (φ_ig : MultiStageOps m → ℝ)
    {π_min lam_tr δ_ig C_ig B_p1 B_out1 G_p1_hid G_p1_out c_macro L_T1_cap
     μ_act δ_0 Λ_0 B_H2 L_H B_hid2 G_hid_cap c_U θ_leak ε_goal : ℝ}
    {G_0 : ℕ → ℝ} {G_out0 : ℝ}
    -- Intrinsic data hypotheses (`π_min`, `lam_tr`, `L^2(μ)` moment)
    (hπ : 0 < π_min) (hlam_tr : 0 < lam_tr)
    (hNc : ∀ c : Fin C, π_min * (N : ℝ) ≤ (valleyCard y_tr c : ℝ))
    (hX_mom2 : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X_tr s) ≤ reg.R_X ^ 2)
    -- Two-Phase arrival hypotheses (Phase I `0 → T_1` + Phase II `T_1 → τ_*`)
    (hU : Uᵀ * U = 1)
    (hδig : 0 < δ_ig) (hBp1 : 0 ≤ B_p1) (hBout1 : 0 ≤ B_out1)
    (hGp1h : 0 ≤ G_p1_hid) (hGp1o : 0 ≤ G_p1_out) (hcmacro : 0 < c_macro)
    (hμ : 0 < μ_act) (hδ0 : 0 ≤ δ_0) (hΛ0 : 0 ≤ Λ_0)
    (hBH2 : 0 ≤ B_H2) (hBH2_act : B_H2 ≤ (1 / 4 : ℝ) * Real.sqrt μ_act)
    (hcU : 0 < c_U) (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1)
    (hε_goal : 0 < ε_goal) (hεπ : ε_goal / π_min ≤ 1 / 2)
    (hGhid_nn : 0 ≤ G_hid_cap) (hLH_nn : 0 ≤ L_H) (hBhid2_nn : 0 ≤ B_hid2)
    (hBH2_hid : L_H * B_hid2 ≤ B_H2) (hBhid2_nonlazy : B_hid2 ≤ (1 / 2 : ℝ) * c_macro)
    (hG0 : ∀ ℓ, ℓ < L → 0 ≤ G_0 ℓ) (hGout0 : 0 ≤ G_out0)
    (hA0_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_0 ℓ *ᵥ u) ≤ G_0 ℓ * vecNorm u)
    (hWout0_op : ∀ u : Fin (m L) → ℝ, vecNorm (W_out_0ᵀ *ᵥ u) ≤ G_out0 * vecNorm u)
    (hT1_hid : ((Nat.ceil ((C_ig - φ_ig A_0) / δ_ig) + 1 : ℕ) : ℝ) * G_p1_hid ≤ B_p1)
    (hT1_out : ((Nat.ceil ((C_ig - φ_ig A_0) / δ_ig) + 1 : ℕ) : ℝ) * G_p1_out ≤ B_out1)
    (hPhase1_ball :
      let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
        fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
      ∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C) ℝ,
        multiStageFrobDist L A A_0 ≤ B_p1 →
        Real.sqrt (frobSq (W_m - W_out_0)) ≤ B_out1 →
        let R_raw : Matrix (Fin N) (Fin C) ℝ :=
          Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw A * W_m) i' c')) y_tr i c
        let A_next : MultiStageOps m := fun ℓ => A ℓ - reg.η_hid • g_hid A W_m ℓ
        let W_next : Matrix (Fin (m L)) (Fin C) ℝ := W_m - reg.η_out • ((H_raw A)ᵀ * R_raw)
        (φ_ig A < C_ig → C_ig ≤ φ_ig A_next ∨ δ_ig ≤ φ_ig A_next - φ_ig A) ∧
        (C_ig ≤ φ_ig A → C_ig ≤ φ_ig A_next) ∧
        multiStageFrobDist L A_next A ≤ G_p1_hid ∧
        Real.sqrt (frobSq (W_next - W_m)) ≤ G_p1_out)
    (hIgnite_P1 :
      let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
        fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
      ∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C) ℝ,
        multiStageFrobDist L A A_0 ≤ B_p1 →
        Real.sqrt (frobSq (W_m - W_out_0)) ≤ B_out1 →
        C_ig ≤ φ_ig A →
        c_macro ≤ multiStageFrobDist L A A_0 ∧
        empiricalCELoss (fun i c => (H_raw A * W_m) i c) y_tr ≤ L_T1_cap ∧
        (∀ v : Fin r_task → ℝ,
          μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw A))ᵀ *ᵥ v) ⬝ᵥ
            ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw A))ᵀ *ᵥ v)) ∧
        (∀ Z : Matrix (Fin N) (Fin C) ℝ,
          frobSq ((((1 / Real.sqrt (N : ℝ)) • H_raw A) -
            U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw A)))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z) ∧
        (∀ G : Matrix (Fin (m L)) (Fin C) ℝ,
          frobSq (((1 / Real.sqrt (N : ℝ)) • H_raw A) * G) ≤ Λ_0 ^ 2 * frobSq G))
    (hLeakCap : (δ_0 + B_H2) ^ 2 * 2 ≤ θ_leak ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U))
    (hLip_H :
      let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
        fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
      ∀ A₁ A₂ : MultiStageOps m,
        multiStageFrobDist L A₁ A_0 ≤ B_p1 + B_hid2 →
        multiStageFrobDist L A₂ A_0 ≤ B_p1 + B_hid2 →
        Real.sqrt (frobSq ((1 / Real.sqrt (N : ℝ)) • (H_raw A₁ - H_raw A₂))) ≤
          L_H * multiStageFrobDist L A₁ A₂)
    (hStep_hid_P2 :
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
      ∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C) ℝ,
        multiStageFrobDist L A A_0 ≤ B_p1 + B_hid2 →
        Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap →
        C_ig ≤ φ_ig A →
        ∑ ℓ ∈ Finset.range L, Real.sqrt (frobSq (g_hid A W_m ℓ)) ≤ G_hid_cap ∧
        C_ig ≤ φ_ig (fun ℓ => A ℓ - reg.η_hid • g_hid A W_m ℓ))
    (hSub_floor_P2 :
      let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
        fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
      ∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C) ℝ,
        multiStageFrobDist L A A_0 ≤ B_p1 + B_hid2 →
        Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap →
        ε_goal < empiricalCELoss (fun i c => (H_raw A * W_m) i c) y_tr →
        c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
          Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw A * W_m) i' c')) y_tr i c))
    (hη_out_curv : reg.η_out * 2 * (Λ_0 + B_H2) ^ 2 ≤ 1 / 2)
    (hη_out_W : reg.η_out * (Λ_0 + B_H2) * Real.sqrt 2 ≤ 1)
    (hη_hid_drift :
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      (4 * L_T1_cap / c_act + 1) * (reg.η_hid * G_hid_cap) ≤ reg.η_out * B_hid2)
    (hη_hid_lin :
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
      Real.sqrt 2 * (L_H * (Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap + 1) * G_hid_cap) * reg.η_hid ≤
        (reg.η_out / 8) * c_act)
    (hη_hid_quad :
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
      2 * (L_H * (Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap + 1) * G_hid_cap) ^ 2 * reg.η_hid ^ 2 ≤
        (reg.η_out / 8) * c_act)
    -- All-Class Valley & Cell Geometry (Pure `L^2(π_X c)` variance — ZERO `L^∞` sample cap!)
    (cellOf : X_val → A_cell) (π_cls : Fin C → ℝ) (π_X : Fin C → X_val → ℝ)
    (feat : X_val → Fin (m 0) → ℝ) (ω_val : Fin C → Fin N_val → X_val) (x_rep : A_cell → X_val)
    (hπcls_nn : ∀ c : Fin C, 0 ≤ π_cls c)
    (hπX_nn : ∀ c : Fin C, ∀ x : X_val, 0 ≤ π_X c x)
    (hπX_sum : ∀ c : Fin C, ∑ x : X_val, π_X c x = 1)
    (hπ_cell_pos : ∀ c : Fin C, ∀ a : A_cell, 0 < pushCellDist cellOf (π_X c) a)
    (K_ker : Fin C → A_cell → A_cell → ℝ)
    {κ_pop K_max lam_pop δ_cell_sq δ_cell_emp_sq : Fin C → ℝ}
    {γ_test Δ_cell : ℝ}
    (hK_nn : ∀ c : Fin C, ∀ a b : A_cell, 0 ≤ K_ker c a b)
    (hKmax_nn : ∀ c : Fin C, 0 ≤ K_max c)
    (hK_max : ∀ c : Fin C, ∀ a b : A_cell, K_ker c a b ≤ K_max c)
    (hκ : ∀ c : Fin C, 0 < κ_pop c) (hlam_pop : ∀ c : Fin C, 0 < lam_pop c)
    (hδ_emp_nn : ∀ c : Fin C, 0 ≤ δ_cell_emp_sq c)
    (hΔ : 0 < Δ_cell)
    (hrep_l2 : ∀ c : Fin C,
      ∑ x : X_val, π_X c x * vecNormSq (feat x - feat (x_rep (cellOf x))) ≤ δ_cell_sq c)
    (hrep_emp_l2 : ∀ c : Fin C,
      (1 / (N_val : ℝ)) * ∑ s : Fin N_val,
        vecNormSq (feat (ω_val c s) - feat (x_rep (cellOf (ω_val c s)))) ≤ δ_cell_emp_sq c)
    (hgood : ∀ c : Fin C, InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω_val c)))
    (hcov_pop : ∀ c : Fin C, ∀ b : A_cell, κ_pop c ≤ ∑ a : A_cell, pushCellDist cellOf (π_X c) a * K_ker c a b)
    (hPoinc_pop : ∀ c : Fin C, ∀ g : A_cell → Fin C → ℝ,
      let g_mean_π : Fin C → ℝ := fun c' => ∑ a : A_cell, pushCellDist cellOf (π_X c) a * g a c'
      lam_pop c * (∑ a : A_cell, pushCellDist cellOf (π_X c) a * vecSq (fun c' => g a c' - g_mean_π c')) ≤
        kernelSelfDirichlet (K_ker c) (pushCellDist cellOf (π_X c)) g)
    (hValSamples : ∀ (c : Fin C) (A : MultiStageOps m) (W_m : Matrix (Fin (m L)) (Fin C) ℝ) (c' : Fin C),
      (1 / (N_val : ℝ)) * ∑ s : Fin N_val,
        stageNetworkEval W L A b_lay W_mᵀ 0 (feat (ω_val c s)) c' =
      valleyAvg y_tr (fun s => stageNetworkEval W L A b_lay W_mᵀ 0 (X_tr s) c') c)
    (hγ_gap :
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
      let B_disp := max (B_p1 + B_hid2) (B_out1 + B_out2_cap)
      let L_eff := (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_0 ℓ + B_disp))
      ∀ c : Fin C,
        γ_test + Δ_cell < Real.log (π_min / (2 * ε_goal)) -
          Real.sqrt 2 * L_eff * Real.sqrt (δ_cell_emp_sq c)) :
    let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
      fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
    let H_emp : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
      fun A => (1 / Real.sqrt (N : ℝ)) • H_raw A
    let μ_eff := (9 / 16 : ℝ) * μ_act
    let c_act := (1 - θ_leak) ^ 2 * μ_eff * c_U
    let T_1 := Nat.ceil ((C_ig - φ_ig A_0) / δ_ig) + 1
    let T_max2 := Nat.ceil (4 * L_T1_cap / (reg.η_out * c_act)) + 1
    let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
    let B_disp := max (B_p1 + B_hid2) (B_out1 + B_out2_cap)
    let L_eff := (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_0 ℓ + B_disp))
    let step_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C) ℝ → MultiStageOps m :=
      fun A W_m ℓ => A ℓ - reg.η_hid • g_hid A W_m ℓ
    let step : MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ →
        MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ := fun p =>
      let R_raw : Matrix (Fin N) (Fin C) ℝ :=
        Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw p.1 * p.2) i' c')) y_tr i c
      (step_hid p.1 p.2, p.2 - reg.η_out • ((H_raw p.1)ᵀ * R_raw))
    let traj : ℕ → MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ :=
      fun t => Nat.rec (A_0, W_out_0) (fun _ p => step p) t
    let loss_t : ℕ → ℝ := fun t => empiricalCELoss (fun i c => (H_raw (traj t).1 * (traj t).2) i c) y_tr
    let g_out : ℕ → Matrix (Fin (m L)) (Fin C) ℝ := fun t =>
      (H_raw (traj t).1)ᵀ *
        Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw (traj t).1 * (traj t).2) i' c')) y_tr i c
    -- (A0) Law 1 active-window RMS pre-activation enclosure on `X_tr` & hidden gain contraction
    (reg.σ_1 * Real.sqrt ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X_tr s)) ≤
        (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) / 2 ∧
      W.L_σ * (4 * reg.σ_hid) ≤ 1 / 2) ∧
    -- (A) Law 4 exact readout common-mode conservation across `0 → T_1 → τ_*`
    (∀ t : ℕ, (traj t).2 *ᵥ (fun _ : Fin C => (1 : ℝ)) = W_out_0 *ᵥ (fun _ : Fin C => (1 : ℝ))) ∧
    -- (B) Two-phase finite-time arrival `τ_star ∈ [T_1, T_1 + T_max2]`
    ∃ τ_star : ℕ, T_1 ≤ τ_star ∧ τ_star ≤ T_1 + T_max2 ∧
      let A_st := (traj τ_star).1
      let W_st := (traj τ_star).2
      let f_st : X_val → Fin C → ℝ := fun x => stageNetworkEval W L A_st b_lay W_stᵀ 0 (feat x)
      let f_bar_cell : A_cell → Fin C → ℝ := fun a => f_st (x_rep a)
      let f_bar_tr : Fin C → Fin C → ℝ := fun c c' =>
        valleyAvg y_tr (fun s => stageNetworkEval W L A_st b_lay W_stᵀ 0 (X_tr s) c') c
      let γ_eff : Fin C → ℝ := fun c =>
        Real.log (π_min / (2 * ε_goal)) - Real.sqrt 2 * L_eff * Real.sqrt (δ_cell_emp_sq c)
      let R_lip : Fin C → ℝ := fun c =>
        (8 / (κ_pop c * (γ_eff c - Δ_cell - γ_test) ^ 2)) *
          ((4 + 6 * K_max c / lam_pop c) * kernelSelfDirichlet (K_ker c) (empMeasure (cellOf ∘ ω_val c)) f_bar_cell) +
        (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell_sq c)
      -- (1) Empirical CE arrival, Bregman cumulative energy, & non-lazy macroscopic separation
      loss_t τ_star ≤ ε_goal ∧
      (∑ s ∈ Finset.range (τ_star - T_1), reg.η_out * frobSq (g_out (T_1 + s)) ≤ 4 * loss_t T_1) ∧
      (1 / 2 : ℝ) * c_macro ≤ multiStageFrobDist L A_st A_0 ∧
      A_st ≠ A_0 ∧
      -- (2) All-class valley-average margin discharge `Real.log (π_min / (2 * ε_goal))`
      (∀ c : Fin C, HasClassMargin (f_bar_tr c) c (Real.log (π_min / (2 * ε_goal)))) ∧
      -- (3) Wall 2 Stage 2a (`bregman_effective_lipschitz_intra_cell_enclosure_l2_cell`) + Ch. 16 Thm 16.1(2)
      --     summed across ALL classes `c : Fin C` (pure `L^2` cell variance + horizon-free `L_eff`!)
      (∀ c : Fin C,
        ∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test ≤ R_lip c ∧
        ∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' *
          (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test) ≤ R_lip c) ∧
      (∑ c : Fin C, π_cls c * (∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test) ≤
        ∑ c : Fin C, π_cls c * R_lip c) ∧
      (∑ c : Fin C, π_cls c * (∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' *
          (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test)) ≤
        ∑ c : Fin C, π_cls c * R_lip c) ∧
      -- (4) Wall 2 Stage 2b (`ratchet_flow_spatial_filtering_anisotropic_enclosure_l2_cell` +
      --     `readout_alignment_margin_floor_of_loewner_sandwich` — DERIVED `halign`, ZERO black box!)
      (∀ (c : Fin C)
        (W_0 Δ_res : ∀ ℓ : Fin L, Matrix (Fin (m (ℓ.val + 1))) (Fin (m ℓ.val)) ℝ)
        (U_coh : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin r_task) ℝ)
        (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ)
        (B_C : Matrix (Fin C) (Fin r_task) ℝ) (V_out H_coh : Matrix (Fin (m L)) (Fin r_task) ℝ)
        {σ_hid_sp B_res B_coh : ℕ → ℝ}
        {δ_perp_sq ρ_align_VH κ_V κ_H μ_V Λ_V μ_H Λ_H c_B c_marg θ_split : ℝ},
        (∀ x : X_val, stageHiddenEval W A_st b_lay (feat x) L =
          spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_lay (feat x) L) →
        (∀ ℓ, ℓ < L → 0 ≤ σ_hid_sp ℓ) → (∀ ℓ, ℓ < L → 0 ≤ B_res ℓ) → (∀ ℓ, ℓ < L → 0 ≤ B_coh ℓ) →
        (Q 0)ᵀ * Q 0 = 1 →
        (∀ ℓ : Fin L, ∀ u : Fin (m ℓ.val) → ℝ, vecNorm (W_0 ℓ *ᵥ u) ≤ 4 * σ_hid_sp ℓ.val * vecNorm u) →
        (∀ ℓ : Fin L, frobSq (Δ_res ℓ) ≤ (B_res ℓ.val) ^ 2) →
        (∀ ℓ, ℓ < L → ∀ v : Fin r_task → ℝ, vecNorm (U_coh ℓ *ᵥ v) ≤ B_coh ℓ * vecNorm v) →
        (∑ x : X_val, π_X c x * vecNormSq ((feat x - feat (x_rep (cellOf x))) -
          (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x))))) ≤ δ_perp_sq) →
        -- Rank-`r_task` readout factorization `W_stᵀ = B_C * V_outᵀ` deriving `halign`!
        W_stᵀ = B_C * V_outᵀ →
        0 < frobSq B_C →
        0 < ρ_align_VH → 1 ≤ κ_V → 1 ≤ κ_H → 0 < c_B → 0 < c_marg →
        0 < μ_V → Λ_V ≤ κ_V * μ_V →
        (∀ u : Fin r_task → ℝ, μ_V * (u ⬝ᵥ u) ≤ quadForm (gram V_out) u) →
        (∀ u : Fin r_task → ℝ, quadForm (gram V_out) u ≤ Λ_V * (u ⬝ᵥ u)) →
        0 < μ_H → Λ_H ≤ κ_H * μ_H →
        (∀ u : Fin r_task → ℝ, μ_H * (u ⬝ᵥ u) ≤ quadForm (gram H_coh) u) →
        (∀ u : Fin r_task → ℝ, quadForm (gram H_coh) u ≤ Λ_H * (u ⬝ᵥ u)) →
        ρ_align_VH ≤ (pairing V_out H_coh).det ^ 2 / ((gram V_out).det * (gram H_coh).det) →
        (∀ u : Fin r_task → ℝ, c_B * frobSq B_C * (u ⬝ᵥ u) ≤ quadForm (gram B_C) u) →
        c_marg * frobSq (W_stᵀ * H_coh) ≤ (γ_eff c - γ_test) ^ 2 →
        0 < θ_split → θ_split < 1 →
        let c_trans : ℕ → ℝ := fun ℓ => W.L_σ * (4 * σ_hid_sp ℓ + B_res ℓ)
        let eval := spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_lay
        let h_bar : A_cell → Fin (m L) → ℝ := fun a => eval (feat (x_rep a)) L
        let Δ_par_x : X_val → ℝ := fun x =>
          (∏ ℓ ∈ Finset.range L, c_trans ℓ) * vecNorm ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x)))) +
          ∑ ℓ ∈ Finset.range L, (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j) * (W.L_σ * B_coh ℓ) *
            vecNorm ((Q ℓ)ᵀ *ᵥ (eval (feat x) ℓ - eval (feat (x_rep (cellOf x))) ℓ))
        let E_bound : ℝ := 2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * δ_perp_sq +
          2 * ∑ x : X_val, π_X c x * (Δ_par_x x) ^ 2
        let G_coh := frobSq H_coh
        let ρ_align := c_marg * c_B * ρ_align_VH / min κ_V κ_H
        let R_aniso := (8 / (κ_pop c * (1 - θ_split) ^ 2 * ρ_align)) *
            ((4 + 6 * K_max c / lam_pop c) *
              (kernelSelfDirichlet (K_ker c) (empMeasure (cellOf ∘ ω_val c)) h_bar / G_coh)) +
          (2 / (θ_split ^ 2 * ρ_align)) * (E_bound / G_coh)
        ∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test ≤ R_aniso ∧
        ∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' *
          (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test) ≤ R_aniso ∧
        (∀ c_0 : ℝ, 0 ≤ c_0 → (∀ ℓ, ℓ < L → c_trans ℓ ≤ c_0) →
          (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) ≤ c_0 ^ (2 * L))) ∧
      -- (5) Direct Wiring of ALL 5 Appendix A Theorems + Ch. 13 on ACTUAL `traj` & `f_st`:
      -- (5a) Lemma A.6(2) (`active_laplacian_shell_underparam_descent`) directly on `traj t`
      (∀ t : ℕ, T_1 ≤ t → t < τ_star →
        c_act ≤ frobSq (g_out t) ∧
        empiricalCELoss (fun i c => (H_raw (traj t).1 * ((traj t).2 - reg.η_out • g_out t)) i c) y_tr ≤
          loss_t t - (reg.η_out / 2) * c_act ∧
        (m L < N → (H_emp (traj t).1 * (H_emp (traj t).1)ᵀ).det = 0 ∧
          ∃ w : Fin N → ℝ, w ≠ 0 ∧ (H_emp (traj t).1 * (H_emp (traj t).1)ᵀ) *ᵥ w = 0)) ∧
      -- (5b) Lemma A.22(1)(a) (`minibatch_within_valley_variance_poincare_bound`) directly on `f_st` & `lam_tr`
      (∀ (B : ℕ), 1 ≤ B → B < N → ∀ {E_dir_tr : ℝ},
        let g_tr : Fin N → Fin C → ℝ := fun s c => stageNetworkEval W L A_st b_lay W_stᵀ 0 (X_tr s) c
        let gIntra_tr : Fin N → Fin C → ℝ := fun s c => g_tr s c - valleyAvg y_tr (fun s' => g_tr s' c) (y_tr s)
        let F_B := (Finset.univ : Finset (Fin N)).powersetCard B
        lam_tr * ((1 / (N : ℝ)) * ∑ s : Fin N, ∑ c : Fin C, (gIntra_tr s c) ^ 2) ≤ E_dir_tr →
        (∀ c : Fin C, (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B, ((1 / (B : ℝ)) * ∑ s ∈ S, g_tr s c) =
          (1 / (N : ℝ)) * ∑ s : Fin N, g_tr s c) ∧
        (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B, ∑ c : Fin C, ((1 / (B : ℝ)) * ∑ s ∈ S, gIntra_tr s c) ^ 2 ≤
          (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) * (E_dir_tr / lam_tr)) ∧
      -- (5c) Ch. 13 + Lemma A.21(1) directly on ignited active shell `H_raw (traj T_1).1`
      (∀ {c_sub : ℝ} (T_ro T_a21 : ℕ), 0 < Λ_0 → 0 < c_sub →
        δ_0 ^ 2 * 2 ≤ θ_leak ^ 2 * (μ_act * c_U) →
        δ_0 ^ 2 ≤ θ_leak ^ 2 * (μ_act * c_sub) →
        reg.η_out * (2 * Λ_0 ^ 2) ≤ 1 → reg.η_out * Λ_0 ^ 2 ≤ 1 / 8 →
        (∀ W_m : Matrix (Fin (m L)) (Fin C) ℝ,
          ε_goal < empiricalCELoss (fun i c => (H_raw (traj T_1).1 * W_m) i c) y_tr →
          c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
            Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw (traj T_1).1 * W_m) i' c')) y_tr i c) ∧
          c_sub * frobSq (Matrix.of fun i c =>
            Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw (traj T_1).1 * W_m) i' c')) y_tr i c) ≤
            frobSq (Uᵀ * Matrix.of fun i c =>
              Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw (traj T_1).1 * W_m) i' c')) y_tr i c)) →
        let step_ro : Matrix (Fin (m L)) (Fin C) ℝ → Matrix (Fin (m L)) (Fin C) ℝ := fun W_m =>
          W_m - reg.η_out • ((H_raw (traj T_1).1)ᵀ * Matrix.of fun i c =>
            baseResidual (logitProb (fun i' c' => (H_raw (traj T_1).1 * W_m) i' c')) y_tr i c)
        let W_ro : ℕ → Matrix (Fin (m L)) (Fin C) ℝ := fun s => Nat.rec (traj T_1).2 (fun _ W_m => step_ro W_m) s
        (loss_t T_1 - ε_goal ≤ (T_ro : ℝ) * ((reg.η_out / 8) * ((1 - θ_leak) ^ 2 * μ_act * c_U)) →
          ∃ s ≤ T_ro, empiricalCELoss (fun i c => (H_raw (traj T_1).1 * W_ro s) i c) y_tr ≤ ε_goal) ∧
        (∀ (V : Matrix (Fin (m L)) (Fin C) ℝ) (s : ℕ), s < T_ro →
          ε_goal < empiricalCELoss (fun i c => (H_raw (traj T_1).1 * W_ro s) i c) y_tr →
          H_raw (traj T_1).1 * V = 0 → frobInner V (W_ro (s + 1)) = frobInner V (W_ro s)) ∧
        (loss_t T_1 - ε_goal < (T_a21 : ℝ) *
            (((reg.η_out * ((1 - θ_leak) ^ 2 * μ_act * c_sub * (N : ℝ)) * (C : ℝ)) /
              (2 * (N : ℝ) ^ 2 * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2) →
          ∃ s ≤ T_a21, empiricalCELoss (fun i c => (H_raw (traj T_1).1 * W_ro s) i c) y_tr ≤ ε_goal)) ∧
      -- (5d) Lemma A.23(2) (`unified_two_phase_jet_ratchet_closure` via `unified_two_phase_loewner_cone_corollary`)
      --      UNCONDITIONAL on actual `traj` for `T_1 ≤ t ≤ τ_star` (active wavelet window, bilateral Loewner cone,
      --      `μ_eff ^ r_task * μ_eff ^ r_task` determinant floor on `G_t = (Uᵀ * H_emp (traj t).1)ᵀ`, & ratchet descent!)
      (let w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
       let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
       0 < w_min ∧ 0 < r_act ∧
       (∃ r_shift ≤ W.k_star - 2,
         let z_c := z_star + ((r_shift : ℝ) + 1) * W.h
         ∀ z : ℝ, |z - z_c| ≤ r_act → w_min ≤ symSecant W.σ W.h z) ∧
       (∀ t, T_1 ≤ t → t ≤ τ_star →
         let G_t := (Uᵀ * H_emp (traj t).1)ᵀ
         InBilateralLoewnerCone G_t G_t 1 (μ_eff ^ r_task) (μ_eff ^ r_task) ∧
         μ_eff ^ r_task * μ_eff ^ r_task ≤ (pairing G_t G_t).det ^ 2) ∧
       (∀ t, T_1 ≤ t → t < τ_star →
         loss_t (t + 1) ≤ loss_t t - ((reg.η_out / 4) * c_act) * (1 - Real.exp (-loss_t t)) ^ 2 ∧
         ((∃ s ≤ t - T_1 + 1, loss_t (T_1 + s) ≤ ε_goal) ∨
           ((∀ s ≤ t - T_1 + 1, ε_goal < loss_t (T_1 + s)) ∧
             ((reg.η_out / 4) * c_act) * (1 - Real.exp (-ε_goal)) ^ 2 < loss_t t - ε_goal))) ∧
       (loss_t T_1 - ε_goal ≤
           ratchetDropSum (τ_star - T_1) ((reg.η_out / 4) * c_act) 0 ε_goal →
         ∃ s ≤ τ_star - T_1, loss_t (T_1 + s) ≤ ε_goal)) ∧
      -- (5e) Lemma A.24(2) (`ce_polynomial_goal_perturbation_closure`) directly on Phase-II `traj (T_1 + ·)`,
      --      `reg.η_out`, `μ_eff`, `loss_t T_1`, `ε_goal`, `H_emp (traj (T_1 + t)).1`, `loss_t (T_1 + t)`
      (∀ (H_res : ℕ → Matrix (Fin (m L)) (Fin (m L)) ℝ)
        (Δ ξ : ℕ → (Fin (m L) → ℝ)) {C_H C_src e_0 : ℝ},
        reg.η_out * μ_eff ≤ 1 → 0 ≤ C_H → 0 ≤ C_src → 0 ≤ e_0 →
        ε_goal ≤ loss_t T_1 → Δ 0 = 0 →
        (∀ s < τ_star - T_1, loss_t (T_1 + s) ≤ loss_t T_1 / (1 + reg.η_out * μ_eff * (s : ℝ))) →
        1 + reg.η_out * μ_eff * ((τ_star - T_1 : ℕ) : ℝ) ≤ loss_t T_1 / ε_goal →
        (∀ s < τ_star - T_1, ∀ w : Fin N → ℝ,
          vecNormSq ((H_emp (traj (T_1 + s)).1)ᵀ *ᵥ w) ≤ (Λ_0 + B_H2) ^ 2 * vecNormSq w) →
        (∀ s < τ_star - T_1, ∀ v : Fin (m L) → ℝ,
          vecNorm (H_res s *ᵥ v) ≤ C_H * loss_t (T_1 + s) * vecNorm v) →
        (∀ s < τ_star - T_1, vecNorm (ξ s) ≤ reg.η_out * C_src * loss_t (T_1 + s) * e_0) →
        (∀ s < τ_star - T_1,
          Δ (s + 1) = (Δ s - reg.η_out • (((H_emp (traj (T_1 + s)).1)ᵀ * H_emp (traj (T_1 + s)).1) *ᵥ Δ s)) +
            reg.η_out • (H_res s *ᵥ Δ s) + ξ s) →
        vecNorm (Δ (τ_star - T_1)) ≤
          ((loss_t T_1 / ε_goal) ^ (2 * C_H * loss_t T_1 / μ_eff)) *
            ((2 * C_src * loss_t T_1 / μ_eff) * Real.log (loss_t T_1 / ε_goal) * e_0)) := by
  intro H_raw H_emp μ_eff c_act T_1 T_max2 B_out2_cap B_disp L_eff step_hid step traj loss_t g_out
  have hN1 : 1 ≤ N := by omega
  have hRMS_active :
      reg.σ_1 * Real.sqrt ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X_tr s)) ≤
        (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) / 2 := by
    have hsqrt_le : Real.sqrt ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X_tr s)) ≤ reg.R_X := by
      have hsq := Real.sqrt_le_sqrt hX_mom2
      rwa [Real.sqrt_sq reg.hRX_pos.le] at hsq
    exact (mul_le_mul_of_nonneg_left hsqrt_le reg.hσ1_pos.le).trans reg.h_active_window
  -- Step 1: Two-phase general `(N, C)` arrival (NO `hCoerc0` at `t = 0`, NO lazy ball around `t = 0`)
  have hArr := two_phase_general_nc_bregman_discharge W hL hN1 hC X_tr y_tr U A_0 b_lay W_out_0 g_hid φ_ig
    hU reg.hηhid_nn reg.hηout_pos reg.hηout_le1 hδig hBp1 hBout1 hGp1h hGp1o hcmacro
    hμ hδ0 hΛ0 hBH2 hBH2_act hcU hθ0 hθ1 hε_goal hGhid_nn hLH_nn hBhid2_nn hBH2_hid hBhid2_nonlazy
    hT1_hid hT1_out hPhase1_ball hIgnite_P1 hLeakCap hLip_H hStep_hid_P2 hSub_floor_P2
    hη_out_curv hη_out_W hη_hid_drift hη_hid_lin hη_hid_quad
  obtain ⟨hc_act_pos, hConserved, ⟨hA_T1, hW_T1, hL_T1_le, hCoerc_T1, hLeak_T1, hOp_T1⟩,
    τ_star, hT1_le_τ, hτ_le_max, hτ_loss, hτ_pre, hτ_en, hτ_hid2, hτ_hid0, _, hτ_out0,
    hτ_nonlazy, hτ_ne, hτ_gram_all, hτ_A6⟩ := hArr
  refine ⟨⟨hRMS_active, reg.h_hidden_gain⟩, hConserved, τ_star, hT1_le_τ, hτ_le_max, ?_⟩
  intro A_st W_st f_st f_bar_cell f_bar_tr γ_eff R_lip
  -- Step 2: Wall 2 Stage 2a + Stage 2b all-class unseen-risk enclosure via `FlagshipWallTwoBridge`
  have hBdisp_nn : 0 ≤ B_disp := by
    dsimp [B_disp]
    exact le_trans (by linarith only [hBp1, hBhid2_nn]) (le_max_left _ _)
  obtain ⟨hMargin_all, hWall2a_all, hWall2a_sum_pop, hWall2a_sum_test, hWall2b_all⟩ :=
    flagship_wall2_all_class_enclosure_bridge W hL hN1 hC hr_pos hN_val hN' X_tr y_tr
      A_0 A_st b_lay W_out_0 W_st hπ hNc hε_goal hεπ hBdisp_nn hG0 hGout0 hA0_op hWout0_op
      hτ_loss (hτ_hid0.trans (le_max_left _ _)) (hτ_out0.trans (le_max_right _ _))
      cellOf π_cls π_X feat ω_val x_rep hπcls_nn hπX_nn hπX_sum hπ_cell_pos K_ker
      hK_nn hKmax_nn hK_max hκ hlam_pop hδ_emp_nn hΔ hrep_l2 hrep_emp_l2 hgood hcov_pop
      hPoinc_pop hValSamples hγ_gap
  refine ⟨hτ_loss, hτ_en, hτ_nonlazy, hτ_ne, hMargin_all, hWall2a_all,
    hWall2a_sum_pop, hWall2a_sum_test, hWall2b_all,
    fun t ht1 ht2 => ⟨(hτ_A6 t ht1 ht2).1, (hτ_A6 t ht1 ht2).2.1, (hτ_A6 t ht1 ht2).2.2.2⟩,
    ?_, ?_, ?_, ?_⟩
  · -- Step 7: Clause (5b) — Lemma A.22(1)(a) directly on ACTUAL stopped predictor `f_st` & `lam_tr`
    intro B hB1 hBN E_dir_tr g_tr gIntra_tr F_B hPoinc_tr
    have hmean_tr : ∀ c' : Fin C, ∑ s : Fin N, gIntra_tr s c' = 0 := fun c' => by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
        (t := (Finset.univ : Finset (Fin C))) (g := y_tr)
        (fun s _ => Finset.mem_univ _) (fun s => gIntra_tr s c')
      rw [← hfib]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hcard_pos : 1 ≤ valleyCard y_tr c := by
        have hpos : (0 : ℝ) < (valleyCard y_tr c : ℝ) := lt_of_lt_of_le (by positivity) (hNc c)
        exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)
      have h1 : ∑ s ∈ Finset.univ.filter (fun s : Fin N => y_tr s = c), gIntra_tr s c' =
          ∑ s ∈ valleyFinset y_tr c, (g_tr s c' - valleyAvg y_tr (fun s' => g_tr s' c') c) :=
        Finset.sum_congr rfl fun s hs => by
          dsimp [gIntra_tr]
          rw [(Finset.mem_filter.mp hs).2]
      rw [h1]
      exact sum_valley_sub_valleyAvg_eq_zero y_tr (fun s => g_tr s c') c hcard_pos
    exact minibatch_within_valley_variance_poincare_bound hN hB1 hBN g_tr gIntra_tr hmean_tr hlam_tr hPoinc_tr
  · -- Step 8: Clause (5c) — Ch. 13 + Lemma A.21(1) directly on ACTUAL ignited shell `H_raw (traj T_1).1`
    intro c_sub T_ro T_a21 hΛ0_pos hcsub hLC_sub hLC_a21 hη_ro hη_a21 hSub_ro
    have hRo := ignited_shell_readout_bregman_and_simplicity_closure hN1 hC y_tr U
      (H_raw (traj T_1).1) (traj T_1).2 hU reg.hηout_pos hμ hδ0 hΛ0_pos hcU hθ0 hθ1
      hε_goal hcsub hCoerc_T1 hLeak_T1 hOp_T1 hLC_sub hLC_a21 hη_ro hη_a21 T_ro T_a21 hSub_ro
    exact ⟨hRo.1.1, hRo.1.2, hRo.2⟩
  · -- Step 9: Clause (5d) — UNCONDITIONAL Lemma A.23(2) (`unified_two_phase_loewner_cone_corollary`)
    --         directly on EVERY actual trajectory matrix `G_t = (Uᵀ * H_emp (traj t).1)ᵀ` & `loss_t` (ZERO discarded outputs!)
    have hμ_eff_pos : 0 < μ_eff := by dsimp [μ_eff]; positivity
    have hc_step_pos : 0 < (reg.η_out / 4) * c_act := by
      have hη := reg.hηout_pos
      positivity
    exact trajectory_loewner_cone_and_ratchet W hz_star hT1_le_τ
      (fun t => (Uᵀ * H_emp (traj t).1)ᵀ) loss_t hμ_eff_pos hc_step_pos hε_goal
      (fun t ht1 ht2 => ⟨(hτ_gram_all t ht1 ht2).1, (hτ_gram_all t ht1 ht2).2.1⟩)
      hτ_pre (fun t ht1 ht2 => (hτ_A6 t ht1 ht2).2.2.1)
  · -- Step 10: Clause (5e) — Lemma A.24(2) directly on Phase-II `traj (T_1 + ·)`, `H_emp`, & `loss_t`
    intro H_res Δ ξ C_H C_src e_0 hημ hCH hCsrc he0 hεL hΔ0 hr_harm hhit hJ_op hH_b hξ_b hrec
    have hloss_nn : ∀ s < τ_star - T_1, 0 ≤ loss_t (T_1 + s) := fun s _ => by
      have hC1 : 1 ≤ C := by omega
      let F_s : LogitSpace N C := fun i' c' => (H_raw (traj (T_1 + s)).1 * (traj (T_1 + s)).2) i' c'
      change 0 ≤ empiricalCELoss F_s y_tr
      unfold empiricalCELoss empiricalCELossFromProb
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
      have hp : 0 < logitProb F_s i (y_tr i) := logitProb_pos hC1 F_s i (y_tr i)
      have hle : logitProb F_s i (y_tr i) ≤ 1 :=
        (Finset.single_le_sum (fun c _ => (logitProb_pos hC1 F_s i c).le) (Finset.mem_univ (y_tr i))).trans_eq
          (logitProb_sum_one hC1 F_s i)
      exact neg_nonneg.mpr (Real.log_nonpos hp.le hle)
    exact ce_polynomial_goal_perturbation_closure
      (fun s => H_emp (traj (T_1 + s)).1) H_res Δ ξ
      (fun _ => (Λ_0 + B_H2) ^ 2) (fun s => loss_t (T_1 + s)) (τ_star - T_1)
      reg.hηout_pos (by dsimp [μ_eff]; positivity) hημ hCH hCsrc he0 hε_goal hεL hΔ0
      (fun _ _ => sq_nonneg _) hloss_nn hr_harm hhit hJ_op
      (fun _ _ => by linarith only [hη_out_curv]) hH_b hξ_b hrec


end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
