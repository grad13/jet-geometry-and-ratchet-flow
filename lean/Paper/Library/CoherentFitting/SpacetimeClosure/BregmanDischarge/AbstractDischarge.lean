module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanDischarge.ActiveShellStability

/-!
# `BregmanDischarge.AbstractDischarge`

Phase II (`T_1 → τ_*`) general `(M1)+(M2)` multi-stage simultaneous CE-SGD
`[Full Trajectory Discharge]` (`bregman_full_trajectory_discharge`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner
  (gram pairing quadForm RelLower gram_isHermitian posDef_of_quad_pos relLower_posDef relLower_det_transfer)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
  (frobInner frobInner_self frobInner_comm frobInner_sub_right frobSq_nonneg
   frobInner_sq_le_mul_frobSq frobInner_mul_left active_laplacian_pythagorean_energy_floor
   active_shell_coercivity_gradient_floor underparam_full_ntk_det_zero)
open Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
  (lse_quad_upper_0p10 logistic_dpo_is_bregman_margin_loss_and_self_attenuates)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (empirical_ce_quad_descent_upper_0p10 baseResidual_normSq_le_two_div logitProb_pos logitProb_sum_one)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_zero vecNorm_smul vecNorm_add_le
   vecNorm_sub_le dotProduct_le_vecNorm_mul)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
  (meanZeroProj meanZeroProj_sub vecNorm_meanZeroProj_le)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze (logisticResidual_bounds)

noncomputable section
set_option autoImplicit false

/-! ## Section 2 — General `(M1)+(M2)` Multi-Stage Bregman Trajectory Discharge -/

/-- **Phase II (`T_1 → τ_*`) General `(M1)+(M2)` Multi-Stage Simultaneous CE-SGD `[Full Trajectory Discharge]`**:
the Phase II discharge engine to be coupled after Phase I (`0 → T_1`) feature ignition (see
`WaveletSpacetimeClosure.two_phase_nonlazy_full_trajectory_discharge`).
For ANY hidden parameter space `Θ_hid`, ANY hidden feature map `H_map`, ANY `(T2)` Bregman loss
`(loss, R_grad)`, and ANY isometric task subspace `U : Matrix (Fin N) (Fin r_task) ℝ` (`Uᵀ * U = 1`),
from **Phase-II entry (`t = T_1`, re-indexed to `0`) initial conditions ONLY** (zero `∀ t` trajectory premises):
1. Reaches `loss ≤ ε_goal` within `τ_star ≤ T_max` (`N`-free when `L_0, c_act` are `N`-free);
2. Certifies exact cumulative Bregman energy bound `∑ s ∈ range τ_star, η_out * frobSq (g_out s) ≤ 4 L_0`;
3. Preserves active-subspace coercivity `(9 / 16) μ_act`, `G_coh.PosDef`, `((9 / 16) μ_act)^r_task ≤ det G_coh`,
   and underparameterized NTK degeneracy `m < N → det(H_t H_tᵀ) = 0` up to `τ_star`;
4. Bounds parameter displacements `d_hid (θ_hid τ_star) θ_hid_0 ≤ B_hid` and
   `‖W_out τ_star - W_out_0‖_F ≤ B_out` with zero Grönwall exponentials. -/
theorem bregman_full_trajectory_discharge {N m r_task C : ℕ} {Θ_hid : Type*}
    (U : Matrix (Fin N) (Fin r_task) ℝ) (H_map : Θ_hid → Matrix (Fin N) (Fin m) ℝ)
    (d_hid : Θ_hid → Θ_hid → ℝ)
    (hd_nn : ∀ θ₁ θ₂ : Θ_hid, 0 ≤ d_hid θ₁ θ₂)
    (hd_self : ∀ θ : Θ_hid, d_hid θ θ = 0)
    (hd_tri : ∀ θ₁ θ₂ θ₃ : Θ_hid, d_hid θ₁ θ₃ ≤ d_hid θ₁ θ₂ + d_hid θ₂ θ₃)
    (loss : Matrix (Fin N) (Fin C) ℝ → ℝ)
    (R_grad : Matrix (Fin N) (Fin C) ℝ → Matrix (Fin N) (Fin C) ℝ)
    {L_breg : ℝ} (hL_breg : 0 ≤ L_breg)
    (hLoss_nn : ∀ F : Matrix (Fin N) (Fin C) ℝ, 0 ≤ loss F)
    (hBreg_loss : ∀ F Δ : Matrix (Fin N) (Fin C) ℝ,
      loss (F + Δ) ≤ loss F + frobInner (R_grad F) Δ + (L_breg / 2) * frobSq Δ)
    (step_hid : Θ_hid → Matrix (Fin m) (Fin C) ℝ → Θ_hid)
    (θ_hid_0 : Θ_hid) (W_out_0 : Matrix (Fin m) (Fin C) ℝ)
    {η_out η_hid μ_act δ_0 Λ_0 B_H L_H B_hid G_hid_cap c_U ε_tail θ_leak R_max ε_goal : ℝ}
    (hU : Uᵀ * U = 1) (hμ : 0 < μ_act) (hδ0 : 0 ≤ δ_0) (hΛ0 : 0 ≤ Λ_0)
    (hBH0 : 0 ≤ B_H) (hBH_act : B_H ≤ (1 / 4 : ℝ) * Real.sqrt μ_act)
    (hcU : 0 < c_U) (hε_tail_nn : 0 ≤ ε_tail)
    (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1)
    (hε_goal : 0 < ε_goal) (hR_nn : 0 ≤ R_max) (hGhid_nn : 0 ≤ G_hid_cap)
    (hCoerc0 : ∀ v : Fin r_task → ℝ,
      μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * H_map θ_hid_0)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H_map θ_hid_0)ᵀ *ᵥ v))
    (hLeak0 : ∀ Z : Matrix (Fin N) (Fin C) ℝ,
      frobSq ((H_map θ_hid_0 - U * (Uᵀ * H_map θ_hid_0))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z)
    (hOp0 : ∀ G : Matrix (Fin m) (Fin C) ℝ,
      frobSq (H_map θ_hid_0 * G) ≤ Λ_0 ^ 2 * frobSq G)
    (hLeakCap : (δ_0 + B_H) ^ 2 * ε_tail ≤ θ_leak ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U))
    (hLH_nn : 0 ≤ L_H) (hBhid_nn : 0 ≤ B_hid) (hBH_hid : L_H * B_hid ≤ B_H)
    (hLip_H : ∀ θ₁ θ₂ : Θ_hid, d_hid θ₁ θ_hid_0 ≤ B_hid → d_hid θ₂ θ_hid_0 ≤ B_hid →
      Real.sqrt (frobSq (H_map θ₁ - H_map θ₂)) ≤ L_H * d_hid θ₁ θ₂)
    (hStep_hid : ∀ θ : Θ_hid, ∀ W : Matrix (Fin m) (Fin C) ℝ,
      d_hid θ θ_hid_0 ≤ B_hid →
      Real.sqrt (frobSq W) ≤ Real.sqrt (frobSq W_out_0) +
        Real.sqrt ((4 * loss (H_map θ_hid_0 * W_out_0) /
          ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
          (4 * loss (H_map θ_hid_0 * W_out_0))) →
      d_hid (step_hid θ W) θ ≤ η_hid * G_hid_cap)
    (hRes_ball : ∀ θ : Θ_hid, ∀ W : Matrix (Fin m) (Fin C) ℝ,
      d_hid θ θ_hid_0 ≤ B_hid →
      Real.sqrt (frobSq W) ≤ Real.sqrt (frobSq W_out_0) +
        Real.sqrt ((4 * loss (H_map θ_hid_0 * W_out_0) /
          ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
          (4 * loss (H_map θ_hid_0 * W_out_0))) →
      ε_goal < loss (H_map θ * W) →
      c_U ≤ frobSq (Uᵀ * R_grad (H_map θ * W)) ∧
        frobSq (R_grad (H_map θ * W) - U * (Uᵀ * R_grad (H_map θ * W))) ≤ ε_tail ∧
        frobSq (R_grad (H_map θ * W)) ≤ R_max ^ 2)
    (hη_out_pos : 0 < η_out) (hη_out_1 : η_out ≤ 1)
    (hη_out_curv : η_out * L_breg * (Λ_0 + B_H) ^ 2 ≤ 1 / 2)
    (hη_out_W : η_out * (Λ_0 + B_H) * R_max ≤ 1)
    (hη_hid_nn : 0 ≤ η_hid)
    (hη_hid_drift :
      (4 * loss (H_map θ_hid_0 * W_out_0) /
        ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
        (η_hid * G_hid_cap) ≤ η_out * B_hid)
    (hη_hid_lin :
      R_max * (L_H * (Real.sqrt (frobSq W_out_0) +
        Real.sqrt ((4 * loss (H_map θ_hid_0 * W_out_0) /
          ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
          (4 * loss (H_map θ_hid_0 * W_out_0))) + 1) * G_hid_cap) * η_hid ≤
        (η_out / 8) * ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U))
    (hη_hid_quad :
      L_breg * (L_H * (Real.sqrt (frobSq W_out_0) +
        Real.sqrt ((4 * loss (H_map θ_hid_0 * W_out_0) /
          ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
          (4 * loss (H_map θ_hid_0 * W_out_0))) + 1) * G_hid_cap) ^ 2 * η_hid ^ 2 ≤
        (η_out / 8) * ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U)) :
    let μ_eff := (9 / 16 : ℝ) * μ_act
    let c_act := (1 - θ_leak) ^ 2 * μ_eff * c_U
    let L_0 := loss (H_map θ_hid_0 * W_out_0)
    let B_out := Real.sqrt ((4 * L_0 / c_act + 1) * (4 * L_0))
    let T_max := Nat.ceil (4 * L_0 / (η_out * c_act)) + 1
    let step : Θ_hid × Matrix (Fin m) (Fin C) ℝ → Θ_hid × Matrix (Fin m) (Fin C) ℝ :=
      fun p =>
        let g_out := (H_map p.1)ᵀ * R_grad (H_map p.1 * p.2)
        (step_hid p.1 p.2, p.2 - η_out • g_out)
    let traj : ℕ → Θ_hid × Matrix (Fin m) (Fin C) ℝ := fun t => Nat.rec (θ_hid_0, W_out_0) (fun _ p => step p) t
    let H_t := fun t => H_map (traj t).1
    let F_t := fun t => H_t t * (traj t).2
    let g_out := fun t => (H_t t)ᵀ * R_grad (F_t t)
    0 < c_act ∧
    ∃ τ_star : ℕ, τ_star ≤ T_max ∧
      loss (F_t τ_star) ≤ ε_goal ∧
      (∀ t : ℕ, t < τ_star → ε_goal < loss (F_t t)) ∧
      (∑ s ∈ Finset.range τ_star, η_out * frobSq (g_out s) ≤ 4 * L_0) ∧
      d_hid (traj τ_star).1 θ_hid_0 ≤ B_hid ∧
      Real.sqrt (frobSq ((traj τ_star).2 - W_out_0)) ≤ B_out ∧
      (∀ t : ℕ, t ≤ τ_star →
        d_hid (traj t).1 θ_hid_0 ≤ B_hid ∧
        Real.sqrt (frobSq ((traj t).2 - W_out_0)) ≤ B_out ∧
        (∀ v : Fin r_task → ℝ, μ_eff * (v ⬝ᵥ v) ≤ ((Uᵀ * H_t t)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H_t t)ᵀ *ᵥ v)) ∧
        (gram (Uᵀ * H_t t)ᵀ).PosDef ∧ μ_eff ^ r_task ≤ (gram (Uᵀ * H_t t)ᵀ).det ∧
        (m < N → (H_t t * (H_t t)ᵀ).det = 0)) ∧
      (∀ t : ℕ, t < τ_star →
        c_act ≤ frobSq (g_out t) ∧
        loss (F_t (t + 1)) ≤ loss (F_t t) - (η_out / 4) * frobSq (g_out t) ∧
        loss (F_t (t + 1)) ≤ loss (F_t t) - (η_out / 4) * c_act) ∧
      (∀ {δ_hid_step : ℝ} (φ_hid : Θ_hid → ℝ), 0 < δ_hid_step →
        (∀ θ : Θ_hid, ∀ W : Matrix (Fin m) (Fin C) ℝ,
          d_hid θ θ_hid_0 ≤ B_hid → Real.sqrt (frobSq (W - W_out_0)) ≤ B_out →
          η_hid * δ_hid_step ≤ φ_hid (step_hid θ W) - φ_hid θ) →
        0 < η_hid → 1 ≤ τ_star →
        (τ_star : ℝ) * (η_hid * δ_hid_step) ≤ φ_hid (traj τ_star).1 - φ_hid θ_hid_0 ∧
        η_hid * δ_hid_step ≤ φ_hid (traj τ_star).1 - φ_hid θ_hid_0 ∧
        (traj τ_star).1 ≠ θ_hid_0) := by
  intro μ_eff c_act L_0 B_out T_max step traj H_t F_t g_out
  have _ := hd_nn; have _ := hε_tail_nn
  have hc_pos : 0 < c_act := mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hθ1)) (by dsimp [μ_eff]; positivity)) hcU
  have hL0_nn : 0 ≤ L_0 := hLoss_nn _
  have hBout_nn : 0 ≤ B_out := Real.sqrt_nonneg _
  let Λ_W := Real.sqrt (frobSq W_out_0) + B_out
  let Λ_eff := Λ_0 + B_H
  let C_H := L_H * (Λ_W + 1) * G_hid_cap
  have hΛeff_nn : 0 ≤ Λ_eff := add_nonneg hΛ0 hBH0
  have hdiff_sum_all : ∀ k_step : ℕ, (traj k_step).2 - W_out_0 = ∑ s ∈ Finset.range k_step, (-η_out) • g_out s := by
    intro k_step; induction k_step with
    | zero => simp [traj]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hstep_n : (traj (n + 1)).2 - (traj n).2 = (-η_out) • g_out n := by
        ext i j; simp [traj, step, g_out, F_t, H_t]
      rw [← hstep_n]; abel
  have hball_props : ∀ θ : Θ_hid, d_hid θ θ_hid_0 ≤ B_hid →
      Real.sqrt (frobSq (H_map θ - H_map θ_hid_0)) ≤ B_H ∧
      (∀ v : Fin r_task → ℝ, μ_eff * (v ⬝ᵥ v) ≤ ((Uᵀ * H_map θ)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H_map θ)ᵀ *ᵥ v)) ∧
      (∀ Z : Matrix (Fin N) (Fin C) ℝ, frobSq ((H_map θ - U * (Uᵀ * H_map θ))ᵀ * Z) ≤ (δ_0 + B_H) ^ 2 * frobSq Z) ∧
      (∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (H_map θ * G) ≤ Λ_eff ^ 2 * frobSq G) := fun θ hθ => by
    have hDiff : Real.sqrt (frobSq (H_map θ - H_map θ_hid_0)) ≤ B_H :=
      (hLip_H θ θ_hid_0 hθ (by rw [hd_self]; exact hBhid_nn)).trans
        ((mul_le_mul_of_nonneg_left hθ hLH_nn).trans hBH_hid)
    exact ⟨hDiff, active_shell_coercivity_stable_on_ball U (H_map θ_hid_0) (H_map θ)
      hU hμ hδ0 hΛ0 hBH0 hBH_act hDiff hCoerc0 hLeak0 hOp0⟩
  let Inv : ℕ → Prop := fun t =>
    loss (F_t t) + (1 / 4 : ℝ) * (∑ s ∈ Finset.range t, η_out * frobSq (g_out s)) ≤ L_0 ∧
    loss (F_t t) ≤ L_0 - (t : ℝ) * ((η_out / 4) * c_act) ∧
    d_hid (traj t).1 θ_hid_0 ≤ (t : ℝ) * (η_hid * G_hid_cap) ∧
    d_hid (traj t).1 θ_hid_0 ≤ B_hid ∧
    Real.sqrt (frobSq ((traj t).2 - W_out_0)) ≤ B_out
  have hStepInv : ∀ t : ℕ, Inv t → ε_goal < loss (F_t t) →
      Inv (t + 1) ∧ c_act ≤ frobSq (g_out t) ∧
      loss (F_t (t + 1)) ≤ loss (F_t t) - (η_out / 4) * frobSq (g_out t) ∧
      loss (F_t (t + 1)) ≤ loss (F_t t) - (η_out / 4) * c_act := by
    intro t ⟨hEn_t, hLin_t, hHid_lin, hHid_ball, hOut_ball⟩ hlt_t
    have hloss_nn_t : 0 ≤ loss (F_t t) := hLoss_nn _
    have ht_η_le : (t : ℝ) * η_out ≤ 4 * L_0 / c_act := by
      have hmul : (t : ℝ) * ((η_out / 4) * c_act) ≤ L_0 := by linarith
      rw [le_div_iff₀ hc_pos]
      linarith [show ((t : ℝ) * η_out) * c_act = 4 * ((t : ℝ) * ((η_out / 4) * c_act)) by ring]
    have ht1_η_le : ((t + 1 : ℕ) : ℝ) * η_out ≤ 4 * L_0 / c_act + 1 := by
      push_cast; linarith
    have hW_norm_t : Real.sqrt (frobSq (traj t).2) ≤ Λ_W := by
      have hsplit : (traj t).2 = W_out_0 + ((traj t).2 - W_out_0) := by abel
      calc Real.sqrt (frobSq (traj t).2)
          = Real.sqrt (frobSq (W_out_0 + ((traj t).2 - W_out_0))) := by rw [← hsplit]
        _ ≤ Real.sqrt (frobSq W_out_0) + Real.sqrt (frobSq ((traj t).2 - W_out_0)) := frob_add_le _ _
        _ ≤ Λ_W := add_le_add le_rfl hOut_ball
    have hθ_next_step : d_hid (traj (t + 1)).1 (traj t).1 ≤ η_hid * G_hid_cap :=
      hStep_hid (traj t).1 (traj t).2 hHid_ball hW_norm_t
    have hHid_lin_next : d_hid (traj (t + 1)).1 θ_hid_0 ≤ ((t + 1 : ℕ) : ℝ) * (η_hid * G_hid_cap) := by
      have htri := hd_tri (traj (t + 1)).1 (traj t).1 θ_hid_0
      have h2 := add_le_add hθ_next_step hHid_lin
      push_cast; linarith
    have hHid_ball_next : d_hid (traj (t + 1)).1 θ_hid_0 ≤ B_hid := by
      have hmul1 : (((t + 1 : ℕ) : ℝ) * η_out) * (η_hid * G_hid_cap) ≤
          (4 * L_0 / c_act + 1) * (η_hid * G_hid_cap) :=
        mul_le_mul_of_nonneg_right ht1_η_le (mul_nonneg hη_hid_nn hGhid_nn)
      have hmul2 : η_out * (((t + 1 : ℕ) : ℝ) * (η_hid * G_hid_cap)) ≤ η_out * B_hid := by
        linarith [hη_hid_drift]
      exact hHid_lin_next.trans (le_of_mul_le_mul_left hmul2 hη_out_pos)
    obtain ⟨_, hCoerc_t, hLeak_t, hOp_t⟩ := hball_props (traj t).1 hHid_ball
    obtain ⟨hcU_t, hTail_t, hRmax_t⟩ := hRes_ball (traj t).1 (traj t).2 hHid_ball hW_norm_t hlt_t
    have hPyth := (active_laplacian_pythagorean_energy_floor U (R_grad (F_t t)) hU).1
    let ε_tail_cur : ℝ := frobSq (R_grad (F_t t) - U * (Uᵀ * R_grad (F_t t)))
    let ε_res_cur : ℝ := ε_tail_cur + c_U
    have hRes_cur : ε_res_cur ≤ frobSq (R_grad (F_t t)) := by dsimp [ε_res_cur, ε_tail_cur]; linarith
    have hLeakCap_cur : (δ_0 + B_H) ^ 2 * ε_tail_cur ≤ θ_leak ^ 2 * (μ_eff * (ε_res_cur - ε_tail_cur)) := by
      have hsub : ε_res_cur - ε_tail_cur = c_U := by dsimp [ε_res_cur]; ring
      rw [hsub]
      exact (mul_le_mul_of_nonneg_left hTail_t (sq_nonneg _)).trans hLeakCap
    have hShell := active_shell_coercivity_gradient_floor U (H_t t) (R_grad (F_t t))
      hU (by dsimp [μ_eff]; positivity) hCoerc_t hRes_cur (le_rfl : frobSq _ ≤ ε_tail_cur)
    have hc_le_g : c_act ≤ frobSq (g_out t) := by
      have hsh := hShell.2.2.2 hθ0 hθ1.le hLeak_t hLeakCap_cur
      have hsub : ε_res_cur - frobSq (R_grad (F_t t) - U * (Uᵀ * R_grad (F_t t))) = c_U := by
        dsimp [ε_res_cur, ε_tail_cur]; ring
      rw [hsub] at hsh
      exact hsh
    have hg_out_le : Real.sqrt (frobSq (g_out t)) ≤ Λ_eff * R_max := by
      have hsq : frobSq (g_out t) ≤ (Λ_eff * R_max) ^ 2 := by
        have hOpT : frobSq ((H_t t)ᵀ * R_grad (F_t t)) ≤ Λ_eff ^ 2 * frobSq (R_grad (F_t t)) := by
          have hid : frobSq ((H_t t)ᵀ * R_grad (F_t t)) =
              frobInner (R_grad (F_t t)) (H_t t * ((H_t t)ᵀ * R_grad (F_t t))) := by
            rw [frobInner_comm, frobInner_mul_left, frobInner_self]
          have hcs : frobInner (R_grad (F_t t)) (H_t t * ((H_t t)ᵀ * R_grad (F_t t))) ^ 2 ≤
              frobSq (R_grad (F_t t)) * frobSq (H_t t * ((H_t t)ᵀ * R_grad (F_t t))) :=
            frobInner_sq_le_mul_frobSq _ _
          have hprod : frobSq ((H_t t)ᵀ * R_grad (F_t t)) ^ 2 ≤
              (Λ_eff ^ 2 * frobSq (R_grad (F_t t))) * frobSq ((H_t t)ᵀ * R_grad (F_t t)) := by
            calc frobSq ((H_t t)ᵀ * R_grad (F_t t)) ^ 2
                = frobInner (R_grad (F_t t)) (H_t t * ((H_t t)ᵀ * R_grad (F_t t))) ^ 2 := by rw [hid]
              _ ≤ frobSq (R_grad (F_t t)) * frobSq (H_t t * ((H_t t)ᵀ * R_grad (F_t t))) := hcs
              _ ≤ frobSq (R_grad (F_t t)) * (Λ_eff ^ 2 * frobSq ((H_t t)ᵀ * R_grad (F_t t))) :=
                  mul_le_mul_of_nonneg_left (hOp_t _) (frobSq_nonneg _)
              _ = (Λ_eff ^ 2 * frobSq (R_grad (F_t t))) * frobSq ((H_t t)ᵀ * R_grad (F_t t)) := by ring
          by_cases hg0 : frobSq ((H_t t)ᵀ * R_grad (F_t t)) = 0
          · rw [hg0]; exact mul_nonneg (sq_nonneg _) (frobSq_nonneg _)
          · have hg_pos : 0 < frobSq ((H_t t)ᵀ * R_grad (F_t t)) :=
              lt_of_le_of_ne (frobSq_nonneg _) (Ne.symm hg0)
            rw [sq] at hprod; exact le_of_mul_le_mul_right hprod hg_pos
        exact hOpT.trans ((mul_le_mul_of_nonneg_left hRmax_t (sq_nonneg Λ_eff)).trans_eq (by ring))
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hΛeff_nn hR_nn))
    have hW_norm_next : Real.sqrt (frobSq (traj (t + 1)).2) ≤ Λ_W + 1 := by
      have hdiff : (traj (t + 1)).2 = (traj t).2 + (-η_out) • g_out t := by
        ext i j; simp [traj, step, g_out, F_t, H_t]; ring
      have hg_step : Real.sqrt (frobSq ((-η_out) • g_out t)) ≤ 1 := by
        rw [frob_smul, abs_neg, abs_of_pos hη_out_pos]
        exact (mul_le_mul_of_nonneg_left hg_out_le hη_out_pos.le).trans (by dsimp [Λ_eff]; linarith [hη_out_W])
      calc Real.sqrt (frobSq (traj (t + 1)).2)
          = Real.sqrt (frobSq ((traj t).2 + (-η_out) • g_out t)) := by rw [← hdiff]
        _ ≤ Real.sqrt (frobSq (traj t).2) + Real.sqrt (frobSq ((-η_out) • g_out t)) := frob_add_le _ _
        _ ≤ Λ_W + 1 := add_le_add hW_norm_t hg_step
    let Δ₁ : Matrix (Fin N) (Fin C) ℝ := (-η_out) • (H_t t * g_out t)
    let E_hid : Matrix (Fin N) (Fin C) ℝ := (H_t (t + 1) - H_t t) * (traj (t + 1)).2
    have hF_split : F_t (t + 1) = F_t t + (Δ₁ + E_hid) := by
      have hW_eq : (traj (t + 1)).2 - (traj t).2 = (-η_out) • g_out t := by
        ext i j; simp [traj, step, g_out, F_t, H_t]
      have hMat : H_t (t + 1) * (traj (t + 1)).2 - H_t t * (traj t).2 =
          H_t t * ((traj (t + 1)).2 - (traj t).2) + (H_t (t + 1) - H_t t) * (traj (t + 1)).2 := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [show F_t (t + 1) = F_t t + (F_t (t + 1) - F_t t) by abel]
      congr 1
      change H_t (t + 1) * (traj (t + 1)).2 - H_t t * (traj t).2 = Δ₁ + E_hid
      rw [hMat, hW_eq, Matrix.mul_smul]
    have hE_norm : Real.sqrt (frobSq E_hid) ≤ η_hid * C_H := by
      have hH_diff : Real.sqrt (frobSq (H_t (t + 1) - H_t t)) ≤ L_H * (η_hid * G_hid_cap) :=
        (hLip_H (traj (t + 1)).1 (traj t).1 hHid_ball_next hHid_ball).trans
          (mul_le_mul_of_nonneg_left hθ_next_step hLH_nn)
      exact (frob_mul_le _ _).trans ((mul_le_mul hH_diff hW_norm_next (Real.sqrt_nonneg _) (by positivity)).trans_eq
        (by dsimp [C_H]; ring))
    have hE_sq : frobSq E_hid ≤ (η_hid * C_H) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hE_norm 2
      rwa [Real.sq_sqrt (frobSq_nonneg _)] at hsq
    have hBreg := hBreg_loss (F_t t) (Δ₁ + E_hid)
    rw [← hF_split] at hBreg
    have hInner_Δ : frobInner (R_grad (F_t t)) Δ₁ = -η_out * frobSq (g_out t) := by
      dsimp [Δ₁]
      rw [BregmanTrajectoryDischarge.frobInner_smul_right, frobInner_comm, frobInner_mul_left]
      change (-η_out) * frobInner (g_out t) (g_out t) = _
      rw [frobInner_self]
    have hInner_E : frobInner (R_grad (F_t t)) E_hid ≤ R_max * C_H * η_hid := by
      have hcs : frobInner (R_grad (F_t t)) E_hid ^ 2 ≤ frobSq (R_grad (F_t t)) * frobSq E_hid :=
        frobInner_sq_le_mul_frobSq _ _
      have hR_rn : Real.sqrt (frobSq (R_grad (F_t t))) ≤ R_max :=
        (Real.sqrt_le_sqrt hRmax_t).trans_eq (Real.sqrt_sq hR_nn)
      have hab : frobInner (R_grad (F_t t)) E_hid ≤ Real.sqrt (frobSq (R_grad (F_t t))) * Real.sqrt (frobSq E_hid) := by
        rw [← Real.sqrt_mul (frobSq_nonneg _)]
        exact (le_abs_self _).trans (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hcs))
      exact hab.trans ((mul_le_mul hR_rn hE_norm (Real.sqrt_nonneg _) hR_nn).trans_eq (by ring))
    have hQuad_Δ : L_breg * frobSq Δ₁ ≤ (η_out / 2) * frobSq (g_out t) := by
      have hf : frobSq Δ₁ = η_out ^ 2 * frobSq (H_t t * g_out t) := by
        dsimp [Δ₁]; unfold frobSq
        simp only [Matrix.smul_apply, smul_eq_mul, neg_mul, mul_pow, neg_sq]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hf]
      have h1 : L_breg * (η_out ^ 2 * frobSq (H_t t * g_out t)) ≤
          (η_out * L_breg * Λ_eff ^ 2) * (η_out * frobSq (g_out t)) := by
        calc L_breg * (η_out ^ 2 * frobSq (H_t t * g_out t))
            ≤ L_breg * (η_out ^ 2 * (Λ_eff ^ 2 * frobSq (g_out t))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hOp_t (g_out t)) (sq_nonneg _)) hL_breg
          _ = (η_out * L_breg * Λ_eff ^ 2) * (η_out * frobSq (g_out t)) := by ring
      exact h1.trans ((mul_le_mul_of_nonneg_right hη_out_curv (mul_nonneg hη_out_pos.le (frobSq_nonneg _))).trans_eq (by ring))
    have hQuad_E : L_breg * frobSq E_hid ≤ L_breg * C_H ^ 2 * η_hid ^ 2 :=
      (mul_le_mul_of_nonneg_left hE_sq hL_breg).trans_eq (by ring)
    have hQuad_tot : (L_breg / 2) * frobSq (Δ₁ + E_hid) ≤
        (η_out / 2) * frobSq (g_out t) + L_breg * C_H ^ 2 * η_hid ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left (frobSq_add_le_two Δ₁ E_hid) (by linarith : 0 ≤ L_breg / 2)
      have h2eq : (L_breg / 2) * (2 * frobSq Δ₁ + 2 * frobSq E_hid) = L_breg * frobSq Δ₁ + L_breg * frobSq E_hid := by ring
      linarith
    have hErr_tot : R_max * C_H * η_hid + L_breg * C_H ^ 2 * η_hid ^ 2 ≤ (η_out / 4) * frobSq (g_out t) := by
      have hlin_c : R_max * C_H * η_hid ≤ (η_out / 8) * c_act := by
        dsimp [C_H, Λ_W, B_out, c_act, μ_eff, L_0] at hη_hid_lin ⊢
        simpa [mul_assoc] using hη_hid_lin
      have hquad_c : L_breg * C_H ^ 2 * η_hid ^ 2 ≤ (η_out / 8) * c_act := by
        dsimp [C_H, Λ_W, B_out, c_act, μ_eff, L_0] at hη_hid_quad ⊢
        exact hη_hid_quad
      have hle : R_max * C_H * η_hid + L_breg * C_H ^ 2 * η_hid ^ 2 ≤ (η_out / 4) * c_act := by linarith
      exact hle.trans (mul_le_mul_of_nonneg_left hc_le_g (by positivity))
    have hDrop_g : loss (F_t (t + 1)) ≤ loss (F_t t) - (η_out / 4) * frobSq (g_out t) := by
      rw [BregmanTrajectoryDischarge.frobInner_add_right, hInner_Δ] at hBreg; linarith
    have hDrop_c : loss (F_t (t + 1)) ≤ loss (F_t t) - (η_out / 4) * c_act :=
      hDrop_g.trans (by linarith [mul_le_mul_of_nonneg_left hc_le_g (by positivity : 0 ≤ η_out / 4)])
    have hEn_next : loss (F_t (t + 1)) + (1 / 4 : ℝ) * (∑ s ∈ Finset.range (t + 1), η_out * frobSq (g_out s)) ≤ L_0 := by
      rw [Finset.sum_range_succ]; linarith
    have hLin_next : loss (F_t (t + 1)) ≤ L_0 - ((t + 1 : ℕ) : ℝ) * ((η_out / 4) * c_act) := by
      push_cast; linarith
    have hSum_le_4L0 : ∑ s ∈ Finset.range (t + 1), η_out * frobSq (g_out s) ≤ 4 * L_0 := by
      have hnn := hLoss_nn (F_t (t + 1)); linarith
    have hOut_ball_next : Real.sqrt (frobSq ((traj (t + 1)).2 - W_out_0)) ≤ B_out := by
      have hdiff_sum : (traj (t + 1)).2 - W_out_0 = ∑ s ∈ Finset.range (t + 1), (-η_out) • g_out s :=
        hdiff_sum_all (t + 1)
      have htri : Real.sqrt (frobSq ((traj (t + 1)).2 - W_out_0)) ≤
          ∑ s ∈ Finset.range (t + 1), η_out * Real.sqrt (frobSq (g_out s)) := by
        rw [hdiff_sum]
        refine (BregmanTrajectoryDischarge.frob_sum_le (Finset.range (t + 1)) _).trans (Finset.sum_le_sum fun s _ => ?_)
        rw [frob_smul, abs_neg, abs_of_pos hη_out_pos]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (t + 1))
        (fun _ => Real.sqrt η_out) (fun s => Real.sqrt η_out * Real.sqrt (frobSq (g_out s)))
      have hL_eq : (∑ s ∈ Finset.range (t + 1), Real.sqrt η_out * (Real.sqrt η_out * Real.sqrt (frobSq (g_out s)))) =
          ∑ s ∈ Finset.range (t + 1), η_out * Real.sqrt (frobSq (g_out s)) :=
        Finset.sum_congr rfl fun s _ => by rw [← mul_assoc, ← sq, Real.sq_sqrt hη_out_pos.le]
      have hR1 : (∑ _s ∈ Finset.range (t + 1), Real.sqrt η_out ^ 2) = ((t + 1 : ℕ) : ℝ) * η_out := by
        simp [Real.sq_sqrt hη_out_pos.le, Finset.sum_const, nsmul_eq_mul]
      have hR2 : (∑ s ∈ Finset.range (t + 1), (Real.sqrt η_out * Real.sqrt (frobSq (g_out s))) ^ 2) =
          ∑ s ∈ Finset.range (t + 1), η_out * frobSq (g_out s) :=
        Finset.sum_congr rfl fun s _ => by
          rw [mul_pow, Real.sq_sqrt hη_out_pos.le, Real.sq_sqrt (frobSq_nonneg _)]
      rw [hL_eq, hR1, hR2] at hcs
      have hsq_le : (∑ s ∈ Finset.range (t + 1), η_out * Real.sqrt (frobSq (g_out s))) ^ 2 ≤
          (4 * L_0 / c_act + 1) * (4 * L_0) :=
        hcs.trans (mul_le_mul ht1_η_le hSum_le_4L0
          (Finset.sum_nonneg fun s _ => mul_nonneg hη_out_pos.le (frobSq_nonneg _)) (by positivity))
      exact htri.trans ((Real.sqrt_sq (Finset.sum_nonneg fun s _ =>
        mul_nonneg hη_out_pos.le (Real.sqrt_nonneg _))).symm.trans_le (Real.sqrt_le_sqrt hsq_le))
    exact ⟨⟨hEn_next, hLin_next, hHid_lin_next, hHid_ball_next, hOut_ball_next⟩, hc_le_g, hDrop_g, hDrop_c⟩
  have hInv_of_pre : ∀ t : ℕ, (∀ s < t, ε_goal < loss (F_t s)) → Inv t := fun t => by
    induction t with
    | zero =>
      intro _
      exact ⟨by simp [L_0, F_t, H_t, traj], by simp [L_0, F_t, H_t, traj],
        by simp [traj, hd_self], by simp [traj, hd_self, hBhid_nn],
        by simp [traj, frobSq, hBout_nn]⟩
    | succ t ih =>
      intro hall
      exact (hStepInv t (ih fun s hs => hall s (Nat.lt_succ_of_lt hs)) (hall t (Nat.lt_succ_self t))).1
  have hex_arr : ∃ t : ℕ, t ≤ T_max ∧ loss (F_t t) ≤ ε_goal := by
    by_contra hno; push Not at hno
    have hInvT := hInv_of_pre T_max fun s hs => hno s hs.le
    have hceil : 4 * L_0 / (η_out * c_act) < (T_max : ℝ) := by
      have h1 := Nat.le_ceil (4 * L_0 / (η_out * c_act))
      dsimp [T_max]; push_cast; linarith
    have hmul := mul_lt_mul_of_pos_right hceil (show 0 < (η_out / 4) * c_act by positivity)
    have hcancel : (4 * L_0 / (η_out * c_act)) * ((η_out / 4) * c_act) = L_0 := by
      field_simp [hη_out_pos.ne', hc_pos.ne']
    linarith [hLoss_nn (F_t T_max), hInvT.2.1]
  classical
  let P_arr : ℕ → Prop := fun t => loss (F_t t) ≤ ε_goal
  obtain ⟨t_arr, htT_arr, ht_arr⟩ := hex_arr
  have hexP : ∃ t : ℕ, P_arr t := ⟨t_arr, ht_arr⟩
  let τ_star : ℕ := Nat.find hexP
  have hτ_le : τ_star ≤ T_max := (Nat.find_min' hexP ht_arr).trans htT_arr
  have hτ_spec : loss (F_t τ_star) ≤ ε_goal := Nat.find_spec hexP
  have hτ_min : ∀ t < τ_star, ε_goal < loss (F_t t) := fun t ht => lt_of_not_ge (Nat.find_min hexP ht)
  have hInv_le : ∀ t ≤ τ_star, Inv t := fun t ht => hInv_of_pre t fun s hs => hτ_min s (lt_of_lt_of_le hs ht)
  have hInv_τ := hInv_le τ_star le_rfl
  refine ⟨hc_pos, τ_star, hτ_le, hτ_spec, hτ_min, ?_, hInv_τ.2.2.2.1, hInv_τ.2.2.2.2,
    fun t ht => ?_, fun t ht => ?_, fun {δ_hid_step} φ_hid hδ_s hStep_d hη_pos hτ1 => ?_⟩
  · have hnn := hLoss_nn (F_t τ_star); linarith only [hnn, hInv_τ.1]
  · have ht_inv := hInv_le t ht
    obtain ⟨_, hCoerc_t, _, _⟩ := hball_props (traj t).1 ht_inv.2.2.2.1
    obtain ⟨hPD_t, hdet_t⟩ := active_shell_gram_posDef_and_det U (H_t t) (by dsimp [μ_eff]; positivity) hCoerc_t
    exact ⟨ht_inv.2.2.2.1, ht_inv.2.2.2.2, hCoerc_t, hPD_t, hdet_t,
      fun hunder => (underparam_full_ntk_det_zero hunder (H_t t)).1⟩
  · exact (hStepInv t (hInv_le t ht.le) (hτ_min t ht)).2
  · have htele : ∀ t : ℕ, t ≤ τ_star → (t : ℝ) * (η_hid * δ_hid_step) ≤ φ_hid (traj t).1 - φ_hid θ_hid_0 := fun t => by
      induction t with
      | zero => intro _; simp [traj]
      | succ t ih =>
        intro ht
        have hbt := hInv_le t (Nat.le_of_succ_le ht)
        have h1 := hStep_d (traj t).1 (traj t).2 hbt.2.2.2.1 hbt.2.2.2.2
        have h2 := ih (Nat.le_of_succ_le ht)
        change η_hid * δ_hid_step ≤ φ_hid (traj (t + 1)).1 - φ_hid (traj t).1 at h1
        push_cast; linarith only [h1, h2]
    have hτ_r : (1 : ℝ) ≤ (τ_star : ℝ) := by exact_mod_cast hτ1
    have hfull := htele τ_star le_rfl
    have hηδ_pos : 0 < η_hid * δ_hid_step := mul_pos hη_pos hδ_s
    have h1 : η_hid * δ_hid_step ≤ φ_hid (traj τ_star).1 - φ_hid θ_hid_0 :=
      (le_mul_of_one_le_left hηδ_pos.le hτ_r).trans hfull
    refine ⟨hfull, h1, fun heq => ?_⟩
    rw [heq, sub_self] at h1; linarith only [h1, hηδ_pos]

end
end Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
