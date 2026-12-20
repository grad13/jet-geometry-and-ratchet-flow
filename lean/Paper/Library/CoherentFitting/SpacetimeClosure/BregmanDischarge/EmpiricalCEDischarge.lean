module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanDischarge.AbstractDischarge

/-!
# `BregmanDischarge.EmpiricalCEDischarge`

Phase II (`T_1 → τ_*`) general `(N, C)` empirical softmax cross-entropy
`[Full Trajectory Discharge]` (`bregman_empirical_ce_trajectory_discharge`).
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

/-- **Phase II (`T_1 → τ_*`) General `(N, C)` Empirical Softmax Cross-Entropy `[Full Trajectory Discharge]`**:
the general `(N, C)` Phase II discharge engine to be coupled after Phase I (`0 → T_1`) feature
ignition (`WaveletSpacetimeClosure.two_phase_nonlazy_full_trajectory_discharge`).
Specializes `bregman_full_trajectory_discharge` to `empiricalCELoss` in the `N`-free `L^2(μ)`
scaling `H_emp = (1 / √N) • H_raw` (`L_breg = 2`, `ε_tail = 2`, `R_max = √2` proved unconditionally
via `empirical_ce_quad_descent_upper_0p10` and `baseResidual_normSq_le_two_div`). -/
theorem bregman_empirical_ce_trajectory_discharge {N C m r_task : ℕ} (hN : 1 ≤ N) (hC : 2 ≤ C)
    (y : Fin N → Fin C) (U : Matrix (Fin N) (Fin r_task) ℝ) {Θ_hid : Type*}
    (H_raw : Θ_hid → Matrix (Fin N) (Fin m) ℝ)
    (d_hid : Θ_hid → Θ_hid → ℝ)
    (hd_nn : ∀ θ₁ θ₂ : Θ_hid, 0 ≤ d_hid θ₁ θ₂)
    (hd_self : ∀ θ : Θ_hid, d_hid θ θ = 0)
    (hd_tri : ∀ θ₁ θ₂ θ₃ : Θ_hid, d_hid θ₁ θ₃ ≤ d_hid θ₁ θ₂ + d_hid θ₂ θ₃)
    (step_hid : Θ_hid → Matrix (Fin m) (Fin C) ℝ → Θ_hid)
    (θ_hid_0 : Θ_hid) (W_out_0 : Matrix (Fin m) (Fin C) ℝ)
    {η_out η_hid μ_act δ_0 Λ_0 B_H L_H B_hid G_hid_cap c_U θ_leak ε_goal : ℝ}
    (hU : Uᵀ * U = 1) (hμ : 0 < μ_act) (hδ0 : 0 ≤ δ_0) (hΛ0 : 0 ≤ Λ_0)
    (hBH0 : 0 ≤ B_H) (hBH_act : B_H ≤ (1 / 4 : ℝ) * Real.sqrt μ_act)
    (hcU : 0 < c_U) (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1)
    (hε_goal : 0 < ε_goal) (hGhid_nn : 0 ≤ G_hid_cap)
    (hCoerc0 : ∀ v : Fin r_task → ℝ,
      μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw θ_hid_0))ᵀ *ᵥ v) ⬝ᵥ
        ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw θ_hid_0))ᵀ *ᵥ v))
    (hLeak0 : ∀ Z : Matrix (Fin N) (Fin C) ℝ,
      frobSq ((((1 / Real.sqrt (N : ℝ)) • H_raw θ_hid_0) -
        U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw θ_hid_0)))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z)
    (hOp0 : ∀ G : Matrix (Fin m) (Fin C) ℝ,
      frobSq (((1 / Real.sqrt (N : ℝ)) • H_raw θ_hid_0) * G) ≤ Λ_0 ^ 2 * frobSq G)
    (hLeakCap : (δ_0 + B_H) ^ 2 * 2 ≤ θ_leak ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U))
    (hLH_nn : 0 ≤ L_H) (hBhid_nn : 0 ≤ B_hid) (hBH_hid : L_H * B_hid ≤ B_H)
    (hLip_H : ∀ θ₁ θ₂ : Θ_hid, d_hid θ₁ θ_hid_0 ≤ B_hid → d_hid θ₂ θ_hid_0 ≤ B_hid →
      Real.sqrt (frobSq ((1 / Real.sqrt (N : ℝ)) • (H_raw θ₁ - H_raw θ₂))) ≤ L_H * d_hid θ₁ θ₂)
    (hStep_hid : ∀ θ : Θ_hid, ∀ W : Matrix (Fin m) (Fin C) ℝ,
      d_hid θ θ_hid_0 ≤ B_hid →
      Real.sqrt (frobSq W) ≤ Real.sqrt (frobSq W_out_0) +
        Real.sqrt ((4 * empiricalCELoss (fun i c => (H_raw θ_hid_0 * W_out_0) i c) y /
          ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
          (4 * empiricalCELoss (fun i c => (H_raw θ_hid_0 * W_out_0) i c) y)) →
      d_hid (step_hid θ W) θ ≤ η_hid * G_hid_cap)
    (hSub_floor : ∀ θ : Θ_hid, ∀ W : Matrix (Fin m) (Fin C) ℝ,
      d_hid θ θ_hid_0 ≤ B_hid →
      Real.sqrt (frobSq W) ≤ Real.sqrt (frobSq W_out_0) +
        Real.sqrt ((4 * empiricalCELoss (fun i c => (H_raw θ_hid_0 * W_out_0) i c) y /
          ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
          (4 * empiricalCELoss (fun i c => (H_raw θ_hid_0 * W_out_0) i c) y)) →
      ε_goal < empiricalCELoss (fun i c => (H_raw θ * W) i c) y →
      c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
        Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw θ * W) i' c')) y i c))
    (hη_out_pos : 0 < η_out) (hη_out_1 : η_out ≤ 1)
    (hη_out_curv : η_out * 2 * (Λ_0 + B_H) ^ 2 ≤ 1 / 2)
    (hη_out_W : η_out * (Λ_0 + B_H) * Real.sqrt 2 ≤ 1)
    (hη_hid_nn : 0 ≤ η_hid)
    (hη_hid_drift :
      (4 * empiricalCELoss (fun i c => (H_raw θ_hid_0 * W_out_0) i c) y /
        ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
        (η_hid * G_hid_cap) ≤ η_out * B_hid)
    (hη_hid_lin :
      Real.sqrt 2 * (L_H * (Real.sqrt (frobSq W_out_0) +
        Real.sqrt ((4 * empiricalCELoss (fun i c => (H_raw θ_hid_0 * W_out_0) i c) y /
          ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
          (4 * empiricalCELoss (fun i c => (H_raw θ_hid_0 * W_out_0) i c) y)) + 1) * G_hid_cap) * η_hid ≤
        (η_out / 8) * ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U))
    (hη_hid_quad :
      2 * (L_H * (Real.sqrt (frobSq W_out_0) +
        Real.sqrt ((4 * empiricalCELoss (fun i c => (H_raw θ_hid_0 * W_out_0) i c) y /
          ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
          (4 * empiricalCELoss (fun i c => (H_raw θ_hid_0 * W_out_0) i c) y)) + 1) * G_hid_cap) ^ 2 * η_hid ^ 2 ≤
        (η_out / 8) * ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U)) :
    let H_emp := fun θ => (1 / Real.sqrt (N : ℝ)) • H_raw θ
    let μ_eff := (9 / 16 : ℝ) * μ_act
    let c_act := (1 - θ_leak) ^ 2 * μ_eff * c_U
    let L_0 := empiricalCELoss (fun i c => (H_raw θ_hid_0 * W_out_0) i c) y
    let B_out := Real.sqrt ((4 * L_0 / c_act + 1) * (4 * L_0))
    let T_max := Nat.ceil (4 * L_0 / (η_out * c_act)) + 1
    let step : Θ_hid × Matrix (Fin m) (Fin C) ℝ → Θ_hid × Matrix (Fin m) (Fin C) ℝ := fun p =>
      let R_raw : Matrix (Fin N) (Fin C) ℝ :=
        Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw p.1 * p.2) i' c')) y i c
      (step_hid p.1 p.2, p.2 - η_out • ((H_raw p.1)ᵀ * R_raw))
    let traj : ℕ → Θ_hid × Matrix (Fin m) (Fin C) ℝ := fun t => Nat.rec (θ_hid_0, W_out_0) (fun _ p => step p) t
    let loss_t := fun t => empiricalCELoss (fun i c => (H_raw (traj t).1 * (traj t).2) i c) y
    let g_out := fun t => (H_raw (traj t).1)ᵀ *
      Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw (traj t).1 * (traj t).2) i' c')) y i c
    0 < c_act ∧
    ∃ τ_star : ℕ, τ_star ≤ T_max ∧
      loss_t τ_star ≤ ε_goal ∧
      (∀ t : ℕ, t < τ_star → ε_goal < loss_t t) ∧
      (∑ s ∈ Finset.range τ_star, η_out * frobSq (g_out s) ≤ 4 * L_0) ∧
      d_hid (traj τ_star).1 θ_hid_0 ≤ B_hid ∧
      Real.sqrt (frobSq ((traj τ_star).2 - W_out_0)) ≤ B_out ∧
      (∀ t : ℕ, t ≤ τ_star →
        d_hid (traj t).1 θ_hid_0 ≤ B_hid ∧
        (gram (Uᵀ * H_emp (traj t).1)ᵀ).PosDef ∧ μ_eff ^ r_task ≤ (gram (Uᵀ * H_emp (traj t).1)ᵀ).det ∧
        (m < N → (H_emp (traj t).1 * (H_emp (traj t).1)ᵀ).det = 0)) ∧
      (∀ {δ_hid_step : ℝ} (φ_hid : Θ_hid → ℝ), 0 < δ_hid_step →
        (∀ θ : Θ_hid, ∀ W : Matrix (Fin m) (Fin C) ℝ,
          d_hid θ θ_hid_0 ≤ B_hid → Real.sqrt (frobSq (W - W_out_0)) ≤ B_out →
          η_hid * δ_hid_step ≤ φ_hid (step_hid θ W) - φ_hid θ) →
        0 < η_hid → 1 ≤ τ_star →
        (τ_star : ℝ) * (η_hid * δ_hid_step) ≤ φ_hid (traj τ_star).1 - φ_hid θ_hid_0 ∧
        η_hid * δ_hid_step ≤ φ_hid (traj τ_star).1 - φ_hid θ_hid_0 ∧
        (traj τ_star).1 ≠ θ_hid_0) := by
  intro H_emp μ_eff c_act L_0 B_out T_max step traj loss_t g_out
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hC1 : 1 ≤ C := by omega
  let lossM : Matrix (Fin N) (Fin C) ℝ → ℝ := fun F =>
    empiricalCELoss (fun i c => Real.sqrt (N : ℝ) * F i c) y
  let R_gradM : Matrix (Fin N) (Fin C) ℝ → Matrix (Fin N) (Fin C) ℝ := fun F =>
    Matrix.of fun i c => Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => Real.sqrt (N : ℝ) * F i' c')) y i c
  have hscale_eq : ∀ (θ : Θ_hid) (W : Matrix (Fin m) (Fin C) ℝ) (i : Fin N) (c : Fin C),
      Real.sqrt (N : ℝ) * ((H_emp θ * W) i c) = (H_raw θ * W) i c := fun θ W i c => by
    change Real.sqrt (N : ℝ) * (((1 / Real.sqrt (N : ℝ)) • H_raw θ) * W) i c = _
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    field_simp [hsqN]
  have hLoss_eq : ∀ θ W, lossM (H_emp θ * W) = empiricalCELoss (fun i c => (H_raw θ * W) i c) y := fun θ W => by
    unfold lossM; simp_rw [hscale_eq]
  have hR_eq : ∀ θ W, R_gradM (H_emp θ * W) =
      Matrix.of fun i c => Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw θ * W) i' c')) y i c := by
    intro θ W; ext i c; simp only [R_gradM, Matrix.of_apply]; simp_rw [hscale_eq]
  have hg_id : ∀ θ W, (H_emp θ)ᵀ * R_gradM (H_emp θ * W) =
      (H_raw θ)ᵀ * Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw θ * W) i' c')) y i c := by
    intro θ W; rw [hR_eq]; ext j c
    simp only [H_emp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_; field_simp [hsqN]
  have hLoss_nn : ∀ F : Matrix (Fin N) (Fin C) ℝ, 0 ≤ lossM F := fun F => by
    unfold lossM empiricalCELoss empiricalCELossFromProb
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
    have hprob_nn : 0 ≤ logitProb (fun i c => Real.sqrt (N : ℝ) * F i c) i (y i) :=
      (logitProb_pos hC1 _ i (y i)).le
    have hprob_le : logitProb (fun i c => Real.sqrt (N : ℝ) * F i c) i (y i) ≤ 1 :=
      (Finset.single_le_sum (fun c _ => (logitProb_pos hC1 _ i c).le) (Finset.mem_univ (y i))).trans_eq
        (logitProb_sum_one hC1 _ i)
    exact neg_nonneg.mpr (Real.log_nonpos hprob_nn hprob_le)
  have hBreg_loss : ∀ F Δ : Matrix (Fin N) (Fin C) ℝ,
      lossM (F + Δ) ≤ lossM F + frobInner (R_gradM F) Δ + (2 / 2 : ℝ) * frobSq Δ := fun F Δ => by
    let f : LogitSpace N C := fun i c => Real.sqrt (N : ℝ) * F i c
    let f' : LogitSpace N C := fun i c => Real.sqrt (N : ℝ) * (F + Δ) i c
    have hq := (empirical_ce_quad_descent_upper_0p10 hN hC1 f f' y).2
    have hf_sub : ∀ i c, (f' - f) i c = Real.sqrt (N : ℝ) * Δ i c := fun i c => by
      change Real.sqrt (N : ℝ) * (F + Δ) i c - Real.sqrt (N : ℝ) * F i c = Real.sqrt (N : ℝ) * Δ i c
      simp only [Matrix.add_apply]; ring
    have hin : baseInner (baseResidual (logitProb f) y) (f' - f) = frobInner (R_gradM F) Δ := by
      unfold baseInner frobInner R_gradM
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hf_sub i c]; simp only [Matrix.of_apply]; ring
    have hns : (1 / (N : ℝ)) * baseNormSq (f' - f) = frobSq Δ := by
      unfold baseNormSq frobSq
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [hf_sub i c, mul_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
    rw [hin, hns] at hq
    have hq' : lossM (F + Δ) - lossM F ≤ frobInner (R_gradM F) Δ + frobSq Δ := by
      simpa only [lossM, f, f'] using hq
    linarith only [hq']
  have hRes_ball : ∀ θ : Θ_hid, ∀ W : Matrix (Fin m) (Fin C) ℝ,
      d_hid θ θ_hid_0 ≤ B_hid →
      Real.sqrt (frobSq W) ≤ Real.sqrt (frobSq W_out_0) +
        Real.sqrt ((4 * lossM (H_emp θ_hid_0 * W_out_0) /
          ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
          (4 * lossM (H_emp θ_hid_0 * W_out_0))) →
      ε_goal < lossM (H_emp θ * W) →
      c_U ≤ frobSq (Uᵀ * R_gradM (H_emp θ * W)) ∧
        frobSq (R_gradM (H_emp θ * W) - U * (Uᵀ * R_gradM (H_emp θ * W))) ≤ 2 ∧
        frobSq (R_gradM (H_emp θ * W)) ≤ (Real.sqrt 2) ^ 2 := by
    intro θ W h1 h2 hlt
    rw [hLoss_eq] at h2 hlt
    have hc := hSub_floor θ W h1 h2 hlt
    rw [hR_eq]
    have hbd := baseResidual_normSq_le_two_div hN hC (logitProb fun i' c' => (H_raw θ * W) i' c') y
      (fun i c => (logitProb_pos hC1 _ i c).le) (fun i => logitProb_sum_one hC1 _ i)
    have hR2 : frobSq (Matrix.of fun i c => Real.sqrt (N : ℝ) *
        baseResidual (logitProb fun i' c' => (H_raw θ * W) i' c') y i c) ≤ 2 := by
      have heq : frobSq (Matrix.of fun i c => Real.sqrt (N : ℝ) *
          baseResidual (logitProb fun i' c' => (H_raw θ * W) i' c') y i c) =
          (N : ℝ) * baseNormSq (baseResidual (logitProb fun i' c' => (H_raw θ * W) i' c') y) := by
        unfold frobSq baseNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Matrix.of_apply]; rw [mul_pow, Real.sq_sqrt hN_pos.le]
      rw [heq]; exact (mul_le_mul_of_nonneg_left hbd hN_pos.le).trans_eq (mul_div_cancel₀ 2 hN_pos.ne')
    let R_tgt : Matrix (Fin N) (Fin C) ℝ := Matrix.of fun i c => Real.sqrt (N : ℝ) *
      baseResidual (logitProb fun i' c' => (H_raw θ * W) i' c') y i c
    have hPyth := (active_laplacian_pythagorean_energy_floor U R_tgt hU).1
    have hTail2 : frobSq (R_tgt - U * (Uᵀ * R_tgt)) ≤ 2 := by
      linarith only [hPyth, hR2, frobSq_nonneg (Uᵀ * R_tgt)]
    exact ⟨hc, hTail2, hR2.trans_eq (Real.sq_sqrt zero_le_two).symm⟩
  have hFull := bregman_full_trajectory_discharge U H_emp d_hid hd_nn hd_self hd_tri
    lossM R_gradM zero_le_two hLoss_nn hBreg_loss step_hid θ_hid_0 W_out_0
    hU hμ hδ0 hΛ0 hBH0 hBH_act hcU zero_le_two hθ0 hθ1 hε_goal (Real.sqrt_nonneg _) hGhid_nn
    hCoerc0 hLeak0 hOp0 hLeakCap hLH_nn hBhid_nn hBH_hid
    (fun θ₁ θ₂ h1 h2 => by have h := hLip_H θ₁ θ₂ h1 h2; rwa [smul_sub] at h)
    (fun θ W h1 h2 => by rw [hLoss_eq] at h2; exact hStep_hid θ W h1 h2)
    hRes_ball hη_out_pos hη_out_1 hη_out_curv hη_out_W hη_hid_nn
    (by rw [hLoss_eq]; exact hη_hid_drift)
    (by rw [hLoss_eq]; exact hη_hid_lin)
    (by rw [hLoss_eq]; exact hη_hid_quad)
  dsimp only at hFull
  obtain ⟨hc_act, τ_star, hτ_le, hτ_spec, hτ_min, hEn, hHid_τ, hOut_τ, hAll, _, hNonLazy⟩ := hFull
  let trajA : ℕ → Θ_hid × Matrix (Fin m) (Fin C) ℝ := fun t => Nat.rec (θ_hid_0, W_out_0)
    (fun _ p => (step_hid p.1 p.2, p.2 - η_out • ((H_emp p.1)ᵀ * R_gradM (H_emp p.1 * p.2)))) t
  have hstep_eq : ∀ p : Θ_hid × Matrix (Fin m) (Fin C) ℝ,
      (step_hid p.1 p.2, p.2 - η_out • ((H_emp p.1)ᵀ * R_gradM (H_emp p.1 * p.2))) = step p := fun p => by
    dsimp [step]; rw [hg_id p.1 p.2]
  have htraj_eq : ∀ t : ℕ, trajA t = traj t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => change _ = step (traj t); rw [← ih]; exact hstep_eq _
  have hτ_le' : τ_star ≤ T_max := by
    dsimp [T_max, L_0, c_act, μ_eff]; rw [hLoss_eq] at hτ_le; exact hτ_le
  refine ⟨hc_act, τ_star, hτ_le', ?_, ?_, ?_, ?_, ?_, fun t ht => ?_, fun {δ_hid_step} φ_hid hδ_s hStep_d hη_pos hτ1 => ?_⟩
  · have hs : lossM (H_emp (trajA τ_star).1 * (trajA τ_star).2) ≤ ε_goal := hτ_spec
    rw [htraj_eq τ_star, hLoss_eq] at hs; exact hs
  · intro t ht
    have hm : ε_goal < lossM (H_emp (trajA t).1 * (trajA t).2) := hτ_min t ht
    rw [htraj_eq t, hLoss_eq] at hm; exact hm
  · have hgs : ∀ s, frobSq (g_out s) =
        frobSq ((H_emp (trajA s).1)ᵀ * R_gradM (H_emp (trajA s).1 * (trajA s).2)) := fun s => by
      rw [htraj_eq s, hg_id]
    refine (Finset.sum_congr rfl fun s _ => by rw [hgs s]).le.trans ?_
    rw [hLoss_eq] at hEn; exact hEn
  · have h1 := congrArg Prod.fst (htraj_eq τ_star); rw [← h1]; exact hHid_τ
  · have h2 := congrArg Prod.snd (htraj_eq τ_star)
    rw [← h2]; dsimp [B_out, L_0, c_act, μ_eff]; rw [hLoss_eq] at hOut_τ; exact hOut_τ
  · have ht := hAll t ht
    have h1 := congrArg Prod.fst (htraj_eq t)
    exact ⟨by rw [← h1]; exact ht.1, by rw [← h1]; exact ht.2.2.2.1,
      by rw [← h1]; exact ht.2.2.2.2.1, by rw [← h1]; exact ht.2.2.2.2.2⟩
  · have hnl := hNonLazy φ_hid hδ_s (fun θ W h1 h2 => hStep_d θ W h1 (by dsimp [B_out, L_0, c_act, μ_eff]; rw [← hLoss_eq]; exact h2)) hη_pos hτ1
    have h1 := congrArg Prod.fst (htraj_eq τ_star)
    rwa [h1] at hnl

end
end Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
