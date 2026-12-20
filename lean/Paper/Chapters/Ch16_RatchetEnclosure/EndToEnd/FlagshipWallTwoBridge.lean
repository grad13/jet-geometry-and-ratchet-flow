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
public import Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
public import Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.GramLoewner
public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
public import Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
public import Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
public import Paper.Chapters.Ch16_RatchetEnclosure.ValleyLaplacianEnclosure
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BregmanCELoewnerCone
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseDischargeLemmas

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.FlagshipWallTwoBridge`

Modular Wall 2 Stage 2a + Stage 2b all-class unseen-risk enclosure bridge
(`flagship_wall2_all_class_enclosure_bridge`) supporting `end_to_end_general_nc_ratchet_enclosure_corollary`.
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix Classical RealInnerProductSpace
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss (infoNCELoss)
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (gram pairing quadForm)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (valleyCard valleyAvg lse_valley_quotient_identity_and_margin_discharge)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (frobSq_transpose)
open Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain (spatialChainEval)
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
  (prodWeight empMeasure pushCellDist InGoodCellCoverage)
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
  (stageHiddenEval stageNetworkEval padFinMat opNorm_le_of_frobSq_le
    readout_alignment_margin_floor_of_loewner_sandwich
    bregman_effective_lipschitz_intra_cell_enclosure_l2_cell
    ratchet_flow_spatial_filtering_anisotropic_enclosure_l2_cell)
open Paper.Chapters.Ch16_RatchetEnclosure.ValleyLaplacianEnclosure
  (stopped_predictor_end_to_end_population_and_test_risk_l2)

noncomputable section
set_option autoImplicit false

/-- Wall 2 Stage 2a + Stage 2b all-class unseen-risk enclosure bridge for the stopped predictor
`(A_st, W_st)` within horizon-free operator ball `B_disp` around `(A_0, W_out_0)`. -/
lemma flagship_wall2_all_class_enclosure_bridge
    (W : OrderKJetMotherWavelet)
    {X_val A_cell : Type*} [Fintype X_val] [Fintype A_cell] [DecidableEq A_cell]
    {m : ℕ → ℕ} {L N C r_task N_val N' : ℕ}
    (_hL : 1 ≤ L) (hN1 : 1 ≤ N) (hC : 2 ≤ C) (hr_pos : 0 < r_task) (hN_val : 0 < N_val) (hN' : 0 < N')
    (X_tr : Fin N → Fin (m 0) → ℝ) (y_tr : Fin N → Fin C)
    (A_0 A_st : MultiStageOps m) (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (W_out_0 W_st : Matrix (Fin (m L)) (Fin C) ℝ)
    {π_min ε_goal B_disp γ_test Δ_cell : ℝ}
    {G_0 : ℕ → ℝ} {G_out0 : ℝ}
    (hπ : 0 < π_min) (hNc : ∀ c : Fin C, π_min * (N : ℝ) ≤ (valleyCard y_tr c : ℝ))
    (hε_goal : 0 < ε_goal) (hεπ : ε_goal / π_min ≤ 1 / 2) (hBdisp_nn : 0 ≤ B_disp)
    (hG0 : ∀ ℓ, ℓ < L → 0 ≤ G_0 ℓ) (hGout0 : 0 ≤ G_out0)
    (hA0_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_0 ℓ *ᵥ u) ≤ G_0 ℓ * vecNorm u)
    (hWout0_op : ∀ u : Fin (m L) → ℝ, vecNorm (W_out_0ᵀ *ᵥ u) ≤ G_out0 * vecNorm u)
    (hτ_loss : empiricalCELoss (fun i c => (Matrix.of (fun s j => stageHiddenEval W A_st b_lay (X_tr s) L j) * W_st) i c) y_tr ≤ ε_goal)
    (hτ_hid0 : multiStageFrobDist L A_st A_0 ≤ B_disp)
    (hτ_out0 : Real.sqrt (frobSq (W_st - W_out_0)) ≤ B_disp)
    (cellOf : X_val → A_cell) (π_cls : Fin C → ℝ) (π_X : Fin C → X_val → ℝ)
    (feat : X_val → Fin (m 0) → ℝ) (ω_val : Fin C → Fin N_val → X_val) (x_rep : A_cell → X_val)
    (hπcls_nn : ∀ c : Fin C, 0 ≤ π_cls c)
    (hπX_nn : ∀ c : Fin C, ∀ x : X_val, 0 ≤ π_X c x)
    (hπX_sum : ∀ c : Fin C, ∑ x : X_val, π_X c x = 1)
    (hπ_cell_pos : ∀ c : Fin C, ∀ a : A_cell, 0 < pushCellDist cellOf (π_X c) a)
    (K_ker : Fin C → A_cell → A_cell → ℝ)
    {κ_pop K_max lam_pop δ_cell_sq δ_cell_emp_sq : Fin C → ℝ}
    (hK_nn : ∀ c : Fin C, ∀ a b : A_cell, 0 ≤ K_ker c a b)
    (hKmax_nn : ∀ c : Fin C, 0 ≤ K_max c)
    (hK_max : ∀ c : Fin C, ∀ a b : A_cell, K_ker c a b ≤ K_max c)
    (hκ : ∀ c : Fin C, 0 < κ_pop c) (hlam_pop : ∀ c : Fin C, 0 < lam_pop c)
    (hδ_emp_nn : ∀ c : Fin C, 0 ≤ δ_cell_emp_sq c) (hΔ : 0 < Δ_cell)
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
      let L_eff := (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_0 ℓ + B_disp))
      ∀ c : Fin C,
        γ_test + Δ_cell < Real.log (π_min / (2 * ε_goal)) -
          Real.sqrt 2 * L_eff * Real.sqrt (δ_cell_emp_sq c)) :
    let L_eff := (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_0 ℓ + B_disp))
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
    (∀ c : Fin C, HasClassMargin (f_bar_tr c) c (Real.log (π_min / (2 * ε_goal)))) ∧
    (∀ c : Fin C,
      ∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test ≤ R_lip c ∧
      ∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' *
        (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test) ≤ R_lip c) ∧
    (∑ c : Fin C, π_cls c * (∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test) ≤
      ∑ c : Fin C, π_cls c * R_lip c) ∧
    (∑ c : Fin C, π_cls c * (∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' *
        (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test)) ≤
      ∑ c : Fin C, π_cls c * R_lip c) ∧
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
        (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) ≤ c_0 ^ (2 * L))) := by
  intro L_eff f_st f_bar_cell f_bar_tr γ_eff R_lip
  let H_st : Matrix (Fin N) (Fin (m L)) ℝ := Matrix.of fun s j => stageHiddenEval W A_st b_lay (X_tr s) L j
  have hf_eq : ∀ s c, stageNetworkEval W L A_st b_lay W_stᵀ 0 (X_tr s) c = (H_st * W_st) s c := fun s c => by
    unfold stageNetworkEval H_st
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Pi.zero_apply, add_zero]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hLoss_net : empiricalCELoss (fun s => stageNetworkEval W L A_st b_lay W_stᵀ 0 (X_tr s)) y_tr ≤ ε_goal := by
    have heq : (fun s => stageNetworkEval W L A_st b_lay W_stᵀ 0 (X_tr s)) = (fun i c => (H_st * W_st) i c) := by
      ext s c; exact hf_eq s c
    rw [heq]; exact hτ_loss
  have hLoss_info : (1 / (N : ℝ)) * ∑ s : Fin N,
      infoNCELoss 1 (y_tr s) (stageNetworkEval W L A_st b_lay W_stᵀ 0 (X_tr s)) ≤ ε_goal := by
    have heq_info : (1 / (N : ℝ)) * ∑ s : Fin N,
        infoNCELoss 1 (y_tr s) (stageNetworkEval W L A_st b_lay W_stᵀ 0 (X_tr s)) =
        empiricalCELoss (fun s => stageNetworkEval W L A_st b_lay W_stᵀ 0 (X_tr s)) y_tr := by
      unfold empiricalCELoss empiricalCELossFromProb infoNCELoss logitProb
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      have hden : 0 < ∑ c' : Fin C, Real.exp (stageNetworkEval W L A_st b_lay W_stᵀ 0 (X_tr s) c') :=
        Finset.sum_pos (fun c' _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      simp only [div_one]
      rw [Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp]; ring
    rw [heq_info]; exact hLoss_net
  have hMargin_all : ∀ c : Fin C, HasClassMargin (f_bar_tr c) c (Real.log (π_min / (2 * ε_goal))) := fun c =>
    ((lse_valley_quotient_identity_and_margin_discharge hN1 hC y_tr
      (fun s => stageNetworkEval W L A_st b_lay W_stᵀ 0 (X_tr s))).2
      hε_goal hπ hNc hLoss_info c).2.2 hεπ
  have hL_eff_nn : 0 ≤ L_eff := by
    dsimp [L_eff]
    refine mul_nonneg (by linarith only [hGout0, hBdisp_nn]) (Finset.prod_nonneg fun ℓ hℓ => ?_)
    exact mul_nonneg W.hL_pos.le (by linarith only [hG0 ℓ (Finset.mem_range.mp hℓ), hBdisp_nn])
  have hΔA_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm ((A_st ℓ - A_0 ℓ) *ᵥ u) ≤ B_disp * vecNorm u := by
    intro ℓ hℓ u
    have hfr : Real.sqrt (frobSq (A_st ℓ - A_0 ℓ)) ≤ B_disp :=
      (multiStageFrobDist_layer_le L A_st A_0 hℓ).trans hτ_hid0
    exact opNorm_le_of_frobSq_le (A_st ℓ - A_0 ℓ) hBdisp_nn (by
      have hnn : 0 ≤ frobSq (A_st ℓ - A_0 ℓ) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfr 2
      rwa [Real.sq_sqrt hnn] at hsq) u
  have hΔW_op : ∀ u : Fin (m L) → ℝ, vecNorm ((W_stᵀ - W_out_0ᵀ) *ᵥ u) ≤ B_disp * vecNorm u := by
    intro u
    have hfr : Real.sqrt (frobSq (W_stᵀ - W_out_0ᵀ)) ≤ B_disp := by
      have htr : frobSq (W_stᵀ - W_out_0ᵀ) = frobSq (W_st - W_out_0) := by
        rw [← Matrix.transpose_sub, frobSq_transpose]
      rw [htr]; exact hτ_out0
    exact opNorm_le_of_frobSq_le (W_stᵀ - W_out_0ᵀ) hBdisp_nn (by
      have hnn : 0 ≤ frobSq (W_stᵀ - W_out_0ᵀ) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfr 2
      rwa [Real.sq_sqrt hnn] at hsq) u
  have hLip_st : ∀ x x' : X_val, vecNorm (f_st x - f_st x') ≤ L_eff * vecNorm (feat x - feat x') := by
    intro x x'
    have h := Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure.skipStageNetwork_lipschitz_of_op
      W L 1 (fun _ => 0) (fun _ => 0)
      (fun ℓ t => if t = 0 then A_0 ℓ else A_st ℓ) b_lay
      (fun t => if t = 0 then W_out_0ᵀ else W_stᵀ) 0
      (S_op := fun _ => 0) (fun _ _ => le_rfl) hG0 (fun _ _ => hBdisp_nn) hGout0 hBdisp_nn
      (fun _ _ u => by simp [vecNorm, vecNormSq])
      (fun ℓ hℓ u => by simpa using hA0_op ℓ hℓ u)
      (fun ℓ hℓ u => by simpa using hΔA_op ℓ hℓ u)
      (fun u => by simpa using hWout0_op u)
      (fun u => by simpa using hΔW_op u) (feat x) (feat x')
    have heq : ∀ z, Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure.skipStageNetworkEval
        W L (fun _ => 0) (fun _ => 0) (fun ℓ => if (1 : ℕ) = 0 then A_0 ℓ else A_st ℓ) b_lay
        (if (1 : ℕ) = 0 then W_out_0ᵀ else W_stᵀ) 0 z =
        stageNetworkEval W L A_st b_lay W_stᵀ 0 z := fun z => by
      ext c
      simp [Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure.skipStageNetworkEval,
        stageNetworkEval,
        Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure.skipStageHiddenEval_zero_skip]
    simpa only [f_st, L_eff, heq, abs_zero, mul_zero, zero_add] using h
  have hMargin_cell : ∀ c : Fin C,
      let f_mean_μ : Fin C → ℝ := fun c' => ∑ a : A_cell, empMeasure (cellOf ∘ ω_val c) a * f_bar_cell a c'
      HasClassMargin f_mean_μ c (γ_eff c) := fun c =>
    valley_margin_from_cell_rep_l2 hN_val cellOf (ω_val c) x_rep feat f_st (f_bar_tr c) c
      hL_eff_nn (hδ_emp_nn c) hLip_st (hValSamples c A_st W_st) (hrep_emp_l2 c) (hMargin_all c)
  have hWall2a_all : ∀ c : Fin C,
      ∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test ≤ R_lip c ∧
      ∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' *
        (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test) ≤ R_lip c := fun c => by
    have hWall2a := bregman_effective_lipschitz_intra_cell_enclosure_l2_cell (L := L) (τ := 1) W
      cellOf (π_X c) feat (hπX_nn c) (hπX_sum c) (hπ_cell_pos c) hN_val hN' (ω_val c)
      (fun ℓ t => if t = 0 then A_0 ℓ else A_st ℓ) b_lay
      (fun t => if t = 0 then W_out_0ᵀ else W_stᵀ) 0
      hG0 hGout0 hBdisp_nn
      (fun ℓ hℓ u => by simpa using hA0_op ℓ hℓ u)
      (fun ℓ hℓ u => by simpa using hΔA_op ℓ hℓ u)
      (fun u => by simpa using hWout0_op u)
      (fun u => by simpa using hΔW_op u)
      x_rep (hrep_l2 c) (K_ker c) c (hK_nn c) (hKmax_nn c) (hK_max c) (hκ c) (hlam_pop c)
      hΔ (hγ_gap c) (hgood c) (hcov_pop c) (hPoinc_pop c f_bar_cell) (hMargin_cell c)
    have hCh16 := stopped_predictor_end_to_end_population_and_test_risk_l2 cellOf (π_X c)
      (hπX_nn c) (hπX_sum c) (hπ_cell_pos c) hN_val hN' (fun _ => f_st) (ω_val c)
      f_bar_cell (K_ker c) c (hK_nn c) (hKmax_nn c) (hK_max c) (hκ c) (hlam_pop c)
      hΔ (hγ_gap c) (hgood c) (hcov_pop c) (hPoinc_pop c f_bar_cell) (hMargin_cell c)
    have hIntra_le : ∑ x : X_val, π_X c x * vecSq (fun c' => f_st x c' - f_bar_cell (cellOf x) c') ≤
        L_eff ^ 2 * δ_cell_sq c := hWall2a.2.1
    have hdiv_le : (2 / Δ_cell ^ 2) *
        (∑ x : X_val, π_X c x * vecSq (fun c' => f_st x c' - f_bar_cell (cellOf x) c')) ≤
        (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell_sq c) :=
      mul_le_mul_of_nonneg_left hIntra_le (by positivity)
    have hpop : ∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test ≤ R_lip c := by
      dsimp [R_lip]; linarith only [hCh16.1, hdiv_le]
    have htest : ∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' *
        (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test) ≤ R_lip c := by
      dsimp [R_lip]; linarith only [hCh16.2, hdiv_le]
    exact ⟨hpop, htest⟩
  have hWall2a_sum_pop :
      ∑ c : Fin C, π_cls c * (∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test) ≤
        ∑ c : Fin C, π_cls c * R_lip c :=
    Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hWall2a_all c).1 (hπcls_nn c)
  have hWall2a_sum_test :
      ∑ c : Fin C, π_cls c * (∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' *
        (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test)) ≤
        ∑ c : Fin C, π_cls c * R_lip c :=
    Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hWall2a_all c).2 (hπcls_nn c)
  refine ⟨hMargin_all, hWall2a_all, hWall2a_sum_pop, hWall2a_sum_test, ?_⟩
  intro c W_0 Δ_res U_coh Q B_C V_out H_coh σ_hid_sp B_res B_coh δ_perp_sq ρ_align_VH
    κ_V κ_H μ_V Λ_V μ_H Λ_H c_B c_marg θ_split hSpEq hσl hBres hBcoh hQ0 hop_sp hres_sp hU_sp
    hδp_l2 hfact hB_pos hρVH_pos hκV hκH hcB hcmarg hμV_pos hΛV_le hV_lo hV_hi
    hμH_pos hΛH_le hH_lo hH_hi hρ_VH hB_coerc hmarg hθ0_s hθ1_s
  obtain ⟨hfrob_W_pos, hGcoh_pos, hρ_align_pos, _, _, halign_derived⟩ :=
    readout_alignment_margin_floor_of_loewner_sandwich hr_pos W_stᵀ B_C V_out H_coh
      hfact hB_pos hρVH_pos hκV hκH hcB hcmarg hμV_pos hΛV_le hV_lo hV_hi
      hμH_pos hΛH_le hH_lo hH_hi hρ_VH hB_coerc hmarg
  have hA_lin : ∀ x : X_val, ∀ c' : Fin C,
      f_st x c' = (W_stᵀ *ᵥ spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_lay (feat x) L) c' +
        (0 : Fin C → ℝ) c' := fun x c' => by
    dsimp [f_st, stageNetworkEval]; rw [hSpEq x]
  have hpt_sp : ∀ a c',
      (W_stᵀ *ᵥ spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_lay (feat (x_rep a)) L) c' +
        (0 : Fin C → ℝ) c' = f_bar_cell a c' := fun a c' => (hA_lin (x_rep a) c').symm
  have hf_bar_eq : (fun a c' =>
      (W_stᵀ *ᵥ spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_lay (feat (x_rep a)) L) c' +
        (0 : Fin C → ℝ) c') = f_bar_cell := by
    ext a c'; exact hpt_sp a c'
  have hγ_c : γ_test < γ_eff c := by
    have hg := hγ_gap c; dsimp [γ_eff]; linarith only [hg, hΔ]
  have hWall2b := ratchet_flow_spatial_filtering_anisotropic_enclosure_l2_cell W cellOf (π_X c) feat
    (hπX_nn c) (hπX_sum c) (hπ_cell_pos c) hN_val hN' (fun _ => f_st) (ω_val c) W_0 Δ_res U_coh Q b_lay
    W_stᵀ 0 hA_lin x_rep hσl hBres hBcoh hQ0 hop_sp hres_sp hU_sp hδp_l2 (K_ker c) c
    (hK_nn c) (hKmax_nn c) (hK_max c) (hκ c) (hlam_pop c) hfrob_W_pos hGcoh_pos hρ_align_pos
    hθ0_s hθ1_s hγ_c halign_derived (hgood c) (hcov_pop c)
    (by simpa only [hpt_sp, hf_bar_eq] using hPoinc_pop c f_bar_cell)
    (by simpa only [hpt_sp, hf_bar_eq] using hMargin_cell c)
  exact ⟨hWall2b.2.2.2.1, hWall2b.2.2.2.2.1, hWall2b.2.2.2.2.2⟩

end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
