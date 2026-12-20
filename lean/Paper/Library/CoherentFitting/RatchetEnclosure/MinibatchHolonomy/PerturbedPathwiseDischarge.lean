module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.PerturbedDescentLemmas

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.PerturbedPathwiseDischarge`

Rock 5b (Phase II): Deterministic path-wise perturbed mini-batch Bregman CE-SGD arrival corollary
(`perturbed_minibatch_bregman_ce_trajectory_discharge`, Lock 1 `Nat.rec` formulation).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.Common.GramLoewner (gram)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
  (frobInner frobSq_nonneg active_laplacian_pythagorean_energy_floor
   active_shell_coercivity_gradient_floor underparam_full_ntk_det_zero)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (baseResidual_normSq_le_two_div logitProb_pos logitProb_sum_one)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring (valleyCard)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (frob_smul frob_add_le frob_mul_le active_shell_coercivity_stable_on_ball active_shell_gram_posDef_and_det)

noncomputable section
set_option autoImplicit false

/-- **Phase II (`T_1 → τ_*`) Post-Ignition Deterministic Path-Wise Perturbed Mini-Batch Bregman
CE-SGD Arrival Corollary (Pure `Nat.rec`, ZERO `∀ t` / `traj t` premises, Lock 1)**:
explicitly scoped as a **Phase II (`T_1 → τ_*`)** post-ignition discharge engine coupled after
Phase-I (`0 → T_1`) feature ignition (matching
`BregmanTrajectoryDischarge.bregman_empirical_ce_trajectory_discharge`, starting from ignited
entry state `(θ_hid_T1, W_out_T1)` with entry loss `L_T1` — ZERO `t = 0` coercivity or lazy ball
at `t = 0`).

Conditioned explicitly on the bounded-noise / Poincaré-typical batch event (`hBatch_typical`,
which certifies `‖ξ_t‖_F ≤ σ_mb` with single-step finite-population Markov probability
`≥ 1 - 1 / κ_mb^2` via `minibatch_readout_poincare_variance_bound`; see
`minibatch_one_step_expected_ce_descent` above for the unconditional one-step expectation theorem
matching Lemma A.22(2) without event conditioning!).
For arbitrary `N ≥ 2`, `C ≥ 2`, and without-replacement mini-batch size `1 ≤ B ≤ N` (strictly
covering `1 ≤ B < N` as well as full-batch `B = N`), invokes `minibatch_readout_poincare_variance_bound`
(and hence `within_valley_poincare_minibatch_bridge` / Lemma A.22(2)) directly inside the proof
term to bound the sample-space intra-valley (`I_N - Π_val`) perturbation by
`σ_mb = κ_mb * √(c_B * (E_W / λ_tr)) + σ_bal`, and discharges finite Phase-II arrival
`loss_t τ_star ≤ ε_goal` in `τ_star ≤ T_max` steps with horizon-free displacement
`B_out = √((4 L_T1 / c_act + 1) * (4 L_T1)) + (4 L_T1 / c_act + 1) * σ_mb`. -/
theorem perturbed_minibatch_bregman_ce_trajectory_discharge {N B C m r_task : ℕ}
    (hN : 2 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N) (hC : 2 ≤ C)
    (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c)
    (U : Matrix (Fin N) (Fin r_task) ℝ) {Θ_hid : Type*}
    (H_raw : Θ_hid → Matrix (Fin N) (Fin m) ℝ)
    (d_hid : Θ_hid → Θ_hid → ℝ)
    (hd_nn : ∀ θ₁ θ₂ : Θ_hid, 0 ≤ d_hid θ₁ θ₂)
    (hd_self : ∀ θ : Θ_hid, d_hid θ θ = 0)
    (hd_tri : ∀ θ₁ θ₂ θ₃ : Θ_hid, d_hid θ₁ θ₃ ≤ d_hid θ₁ θ₂ + d_hid θ₂ θ₃)
    (step_hid : Θ_hid → Matrix (Fin m) (Fin C) ℝ → Θ_hid)
    (S_seq : ℕ → Finset (Fin N))
    (hS_mem : ∀ n : ℕ, S_seq n ∈ (Finset.univ : Finset (Fin N)).powersetCard B)
    (θ_hid_T1 : Θ_hid) (W_out_T1 : Matrix (Fin m) (Fin C) ℝ)
    {η_out η_hid μ_act δ_0 Λ_0 B_H L_H B_hid G_hid_cap c_U θ_leak ε_goal
      lam_tr E_W κ_mb σ_bal : ℝ}
    (hU : Uᵀ * U = 1) (hμ : 0 < μ_act) (hδ0 : 0 ≤ δ_0) (hΛ0 : 0 ≤ Λ_0)
    (hBH0 : 0 ≤ B_H) (hBH_act : B_H ≤ (1 / 4 : ℝ) * Real.sqrt μ_act)
    (hcU : 0 < c_U) (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1)
    (hε_goal : 0 < ε_goal) (hGhid_nn : 0 ≤ G_hid_cap)
    (hlam_tr : 0 < lam_tr) (hEW_nn : 0 ≤ E_W) (hκ_mb : 1 ≤ κ_mb) (hσ_bal : 0 ≤ σ_bal)
    (hCoerc_T1 : ∀ v : Fin r_task → ℝ,
      μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw θ_hid_T1))ᵀ *ᵥ v) ⬝ᵥ
        ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw θ_hid_T1))ᵀ *ᵥ v))
    (hLeak_T1 : ∀ Z : Matrix (Fin N) (Fin C) ℝ,
      frobSq ((((1 / Real.sqrt (N : ℝ)) • H_raw θ_hid_T1) -
        U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw θ_hid_T1)))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z)
    (hOp_T1 : ∀ G : Matrix (Fin m) (Fin C) ℝ,
      frobSq (((1 / Real.sqrt (N : ℝ)) • H_raw θ_hid_T1) * G) ≤ Λ_0 ^ 2 * frobSq G)
    (hLeakCap : (δ_0 + B_H) ^ 2 * 2 ≤ θ_leak ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U))
    (hLH_nn : 0 ≤ L_H) (hBhid_nn : 0 ≤ B_hid) (hBH_hid : L_H * B_hid ≤ B_H)
    (hLip_H : ∀ θ₁ θ₂ : Θ_hid, d_hid θ₁ θ_hid_T1 ≤ B_hid → d_hid θ₂ θ_hid_T1 ≤ B_hid →
      Real.sqrt (frobSq ((1 / Real.sqrt (N : ℝ)) • (H_raw θ₁ - H_raw θ₂))) ≤ L_H * d_hid θ₁ θ₂)
    (hStep_hid : ∀ θ : Θ_hid, ∀ W : Matrix (Fin m) (Fin C) ℝ,
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let L_T1 := empiricalCELoss (fun i c => (H_raw θ_hid_T1 * W_out_T1) i c) y
      let σ_mb := κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal
      let B_out := Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb
      d_hid θ θ_hid_T1 ≤ B_hid →
      Real.sqrt (frobSq W) ≤ Real.sqrt (frobSq W_out_T1) + B_out →
      d_hid (step_hid θ W) θ ≤ η_hid * G_hid_cap)
    (hSub_floor : ∀ θ : Θ_hid, ∀ W : Matrix (Fin m) (Fin C) ℝ,
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let L_T1 := empiricalCELoss (fun i c => (H_raw θ_hid_T1 * W_out_T1) i c) y
      let σ_mb := κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal
      let B_out := Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb
      d_hid θ θ_hid_T1 ≤ B_hid →
      Real.sqrt (frobSq W) ≤ Real.sqrt (frobSq W_out_T1) + B_out →
      ε_goal < empiricalCELoss (fun i c => (H_raw θ * W) i c) y →
      c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
        Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw θ * W) i' c')) y i c))
    (hPoinc_grad : ∀ θ : Θ_hid, ∀ W : Matrix (Fin m) (Fin C) ℝ,
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let L_T1 := empiricalCELoss (fun i c => (H_raw θ_hid_T1 * W_out_T1) i c) y
      let σ_mb := κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal
      let B_out := Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb
      d_hid θ θ_hid_T1 ≤ B_hid →
      Real.sqrt (frobSq W) ≤ Real.sqrt (frobSq W_out_T1) + B_out →
      lam_tr * ((1 / (N : ℝ)) *
        ∑ s : Fin N, frobSq (sampleCEReadoutGradIntra (H_raw θ) W y s)) ≤ E_W)
    (hBatch_typical : ∀ n : ℕ, ∀ θ : Θ_hid, ∀ W : Matrix (Fin m) (Fin C) ℝ,
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let L_T1 := empiricalCELoss (fun i c => (H_raw θ_hid_T1 * W_out_T1) i c) y
      let σ_mb := κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal
      let B_out := Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb
      let F_B := (Finset.univ : Finset (Fin N)).powersetCard B
      d_hid θ θ_hid_T1 ≤ B_hid →
      Real.sqrt (frobSq W) ≤ Real.sqrt (frobSq W_out_T1) + B_out →
      frobSq ((1 / (B : ℝ)) • ∑ s ∈ S_seq n, sampleCEReadoutGradIntra (H_raw θ) W y s) ≤
        κ_mb ^ 2 * ((1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
          frobSq ((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra (H_raw θ) W y s)) ∧
      Real.sqrt (frobSq (((1 / (B : ℝ)) • ∑ s ∈ S_seq n, sampleCEReadoutGradCoh (H_raw θ) W y s) -
        ((1 / (N : ℝ)) • ∑ s : Fin N, sampleCEReadoutGradCoh (H_raw θ) W y s))) ≤ σ_bal)
    (hNoise_margin :
      9 * (κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal) ^ 2 ≤
        (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U)
    (hη_out_pos : 0 < η_out) (hη_out_1 : η_out ≤ 1)
    (hη_out_curv : η_out * 6 * (Λ_0 + B_H) ^ 2 ≤ 1 / 2)
    (hη_out_W : η_out * ((Λ_0 + B_H) * Real.sqrt 2 +
      (κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal)) ≤ 1)
    (hη_hid_nn : 0 ≤ η_hid)
    (hη_hid_drift :
      (4 * empiricalCELoss (fun i c => (H_raw θ_hid_T1 * W_out_T1) i c) y /
        ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
        (η_hid * G_hid_cap) ≤ η_out * B_hid)
    (hη_hid_lin :
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let L_T1 := empiricalCELoss (fun i c => (H_raw θ_hid_T1 * W_out_T1) i c) y
      let σ_mb := κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal
      let B_out := Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb
      Real.sqrt 2 * (L_H * (Real.sqrt (frobSq W_out_T1) + B_out + 1) * G_hid_cap) * η_hid ≤
        (η_out / 16) * c_act)
    (hη_hid_quad :
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let L_T1 := empiricalCELoss (fun i c => (H_raw θ_hid_T1 * W_out_T1) i c) y
      let σ_mb := κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal
      let B_out := Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb
      3 * (L_H * (Real.sqrt (frobSq W_out_T1) + B_out + 1) * G_hid_cap) ^ 2 * η_hid ^ 2 ≤
        (η_out / 16) * c_act) :
    let H_emp := fun θ => (1 / Real.sqrt (N : ℝ)) • H_raw θ
    let μ_eff := (9 / 16 : ℝ) * μ_act
    let c_act := (1 - θ_leak) ^ 2 * μ_eff * c_U
    let L_T1 := empiricalCELoss (fun i c => (H_raw θ_hid_T1 * W_out_T1) i c) y
    let c_B := minibatchSamplingFactor N B
    let σ_mb := κ_mb * Real.sqrt (c_B * (E_W / lam_tr)) + σ_bal
    let B_out := Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb
    let T_max := Nat.ceil (4 * L_T1 / (η_out * c_act)) + 1
    let step : ℕ → Θ_hid × Matrix (Fin m) (Fin C) ℝ → Θ_hid × Matrix (Fin m) (Fin C) ℝ :=
      fun t p => (step_hid p.1 p.2, p.2 - η_out • minibatchCEReadoutGrad (S_seq t) (H_raw p.1) p.2 y)
    let traj : ℕ → Θ_hid × Matrix (Fin m) (Fin C) ℝ := fun t => Nat.rec (θ_hid_T1, W_out_T1) step t
    let loss_t := fun t => empiricalCELoss (fun i c => (H_raw (traj t).1 * (traj t).2) i c) y
    let g_full := fun t => fullbatchCEReadoutGrad (H_raw (traj t).1) (traj t).2 y
    let g_mb := fun t => minibatchCEReadoutGrad (S_seq t) (H_raw (traj t).1) (traj t).2 y
    0 < c_act ∧
    ((B < N → 0 < c_B) ∧ (B = N → c_B = 0)) ∧
    (∀ t : ℕ, (traj t).2 *ᵥ (fun _ : Fin C => (1 : ℝ)) = W_out_T1 *ᵥ (fun _ : Fin C => (1 : ℝ))) ∧
    ∃ τ_star : ℕ, τ_star ≤ T_max ∧
      loss_t τ_star ≤ ε_goal ∧
      (∀ t : ℕ, t < τ_star → ε_goal < loss_t t) ∧
      (∑ s ∈ Finset.range τ_star, η_out * frobSq (g_full s) ≤ 4 * L_T1) ∧
      (∀ s < τ_star, Real.sqrt (frobSq (g_mb s - g_full s)) ≤ σ_mb) ∧
      d_hid (traj τ_star).1 θ_hid_T1 ≤ B_hid ∧
      Real.sqrt (frobSq ((traj τ_star).2 - W_out_T1)) ≤ B_out ∧
      (∀ t : ℕ, t ≤ τ_star →
        d_hid (traj t).1 θ_hid_T1 ≤ B_hid ∧
        Real.sqrt (frobSq ((traj t).2 - W_out_T1)) ≤ B_out ∧
        (gram (Uᵀ * H_emp (traj t).1)ᵀ).PosDef ∧ μ_eff ^ r_task ≤ (gram (Uᵀ * H_emp (traj t).1)ᵀ).det ∧
        (m < N → (H_emp (traj t).1 * (H_emp (traj t).1)ᵀ).det = 0)) := by
  intro H_emp μ_eff c_act L_T1 c_B σ_mb B_out T_max step traj loss_t g_full g_mb
  have _ := hd_nn; have _ := hEW_nn
  have hN1 : 1 ≤ N := by omega
  have hC1 : 1 ≤ C := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hc_pos : 0 < c_act :=
    mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hθ1)) (by dsimp [μ_eff]; positivity)) hcU
  have hcB_nn : 0 ≤ c_B := minibatchSamplingFactor_nonneg hN hB1 hBN
  have hσmb_nn : 0 ≤ σ_mb := by dsimp [σ_mb]; positivity
  let lossM : Matrix (Fin N) (Fin C) ℝ → ℝ := fun F =>
    empiricalCELoss (fun i c => Real.sqrt (N : ℝ) * F i c) y
  let R_gradM : Matrix (Fin N) (Fin C) ℝ → Matrix (Fin N) (Fin C) ℝ := fun F =>
    Matrix.of fun i c =>
      Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => Real.sqrt (N : ℝ) * F i' c')) y i c
  have hscale_eq : ∀ (θ : Θ_hid) (W : Matrix (Fin m) (Fin C) ℝ) (i : Fin N) (c : Fin C),
      Real.sqrt (N : ℝ) * ((H_emp θ * W) i c) = (H_raw θ * W) i c := fun θ W i c => by
    change Real.sqrt (N : ℝ) * (((1 / Real.sqrt (N : ℝ)) • H_raw θ) * W) i c = _
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    field_simp [hsqN]
  have hLoss_eq : ∀ θ W, lossM (H_emp θ * W) = empiricalCELoss (fun i c => (H_raw θ * W) i c) y :=
    fun θ W => by unfold lossM; simp_rw [hscale_eq]
  have hR_eq : ∀ θ W, R_gradM (H_emp θ * W) =
      Matrix.of fun i c =>
        Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw θ * W) i' c')) y i c := by
    intro θ W; ext i c; simp only [R_gradM, Matrix.of_apply]; simp_rw [hscale_eq]
  have hg_id : ∀ θ W, (H_emp θ)ᵀ * R_gradM (H_emp θ * W) = fullbatchCEReadoutGrad (H_raw θ) W y := by
    intro θ W; rw [hR_eq]; ext j c
    simp only [H_emp, fullbatchCEReadoutGrad, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_; field_simp [hsqN]
  have hLoss_nn : ∀ F : Matrix (Fin N) (Fin C) ℝ, 0 ≤ lossM F :=
    fun F => scaled_empiricalCELoss_nonneg hC1 y F
  have hBreg_loss : ∀ F Δ : Matrix (Fin N) (Fin C) ℝ,
      lossM (F + Δ) ≤ lossM F + frobInner (R_gradM F) Δ + frobSq Δ :=
    fun F Δ => scaled_empiricalCELoss_bregman_upper hN1 hC1 y F Δ
  have hLT1_nn : 0 ≤ L_T1 := by dsimp [L_T1]; rw [← hLoss_eq]; exact hLoss_nn _
  have hBout_nn : 0 ≤ B_out := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) hσmb_nn)
  let Λ_W : ℝ := Real.sqrt (frobSq W_out_T1) + B_out
  let Λ_eff : ℝ := Λ_0 + B_H
  let C_H : ℝ := L_H * (Λ_W + 1) * G_hid_cap
  have hΛeff_nn : 0 ≤ Λ_eff := add_nonneg hΛ0 hBH0
  have hdiff_sum_all : ∀ k_step : ℕ,
      (traj k_step).2 - W_out_T1 = ∑ s ∈ Finset.range k_step, (-η_out) • g_mb s := by
    intro k_step; induction k_step with
    | zero => simp [traj]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hstep_n : (traj (n + 1)).2 - (traj n).2 = (-η_out) • g_mb n := by
        ext i j; simp [traj, step, g_mb]
      rw [← hstep_n]; abel
  have hball_props : ∀ θ : Θ_hid, d_hid θ θ_hid_T1 ≤ B_hid →
      Real.sqrt (frobSq (H_emp θ - H_emp θ_hid_T1)) ≤ B_H ∧
      (∀ v : Fin r_task → ℝ, μ_eff * (v ⬝ᵥ v) ≤ ((Uᵀ * H_emp θ)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H_emp θ)ᵀ *ᵥ v)) ∧
      (∀ Z : Matrix (Fin N) (Fin C) ℝ, frobSq ((H_emp θ - U * (Uᵀ * H_emp θ))ᵀ * Z) ≤ (δ_0 + B_H) ^ 2 * frobSq Z) ∧
      (∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (H_emp θ * G) ≤ Λ_eff ^ 2 * frobSq G) := fun θ hθ => by
    have hDiff : Real.sqrt (frobSq (H_emp θ - H_emp θ_hid_T1)) ≤ B_H := by
      have h1 := hLip_H θ θ_hid_T1 hθ (by rw [hd_self]; exact hBhid_nn)
      rw [smul_sub] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hθ hLH_nn).trans hBH_hid)
    exact ⟨hDiff, active_shell_coercivity_stable_on_ball U (H_emp θ_hid_T1) (H_emp θ)
      hU hμ hδ0 hΛ0 hBH0 hBH_act hDiff hCoerc_T1 hLeak_T1 hOp_T1⟩
  have hNoise_ball : ∀ (n : ℕ) (θ : Θ_hid) (W : Matrix (Fin m) (Fin C) ℝ),
      d_hid θ θ_hid_T1 ≤ B_hid → Real.sqrt (frobSq W) ≤ Λ_W →
      Real.sqrt (frobSq (minibatchCEReadoutGrad (S_seq n) (H_raw θ) W y -
        fullbatchCEReadoutGrad (H_raw θ) W y)) ≤ σ_mb := fun n θ W hθ hW =>
    perturbed_minibatch_noise_ball_bound hN hB1 hBN (H_raw θ) W y hNc (S_seq n)
      (Finset.mem_powersetCard.mp (hS_mem n)).2 hlam_tr (by linarith)
      (hPoinc_grad θ W hθ hW) (hBatch_typical n θ W hθ hW).1 (hBatch_typical n θ W hθ hW).2
  let F_t : ℕ → Matrix (Fin N) (Fin C) ℝ := fun t => H_emp (traj t).1 * (traj t).2
  let Inv : ℕ → Prop := fun t =>
    lossM (F_t t) + (1 / 4 : ℝ) * (∑ s ∈ Finset.range t, η_out * frobSq (g_full s)) ≤ L_T1 ∧
    lossM (F_t t) ≤ L_T1 - (t : ℝ) * ((η_out / 4) * c_act) ∧
    d_hid (traj t).1 θ_hid_T1 ≤ (t : ℝ) * (η_hid * G_hid_cap) ∧
    d_hid (traj t).1 θ_hid_T1 ≤ B_hid ∧
    Real.sqrt (frobSq ((traj t).2 - W_out_T1)) ≤ B_out ∧
    (∀ s < t, Real.sqrt (frobSq (g_mb s - g_full s)) ≤ σ_mb)
  have hStepInv : ∀ t : ℕ, Inv t → ε_goal < lossM (F_t t) → Inv (t + 1) := by
    intro t ⟨hEn_t, hLin_t, hHid_lin, hHid_ball, hOut_ball, hNoise_prev⟩ hlt_t
    have hloss_nn_t : 0 ≤ lossM (F_t t) := hLoss_nn _
    have ht_η_le : (t : ℝ) * η_out ≤ 4 * L_T1 / c_act := by
      have hmul : (t : ℝ) * ((η_out / 4) * c_act) ≤ L_T1 := by linarith
      rw [le_div_iff₀ hc_pos]
      linarith [show ((t : ℝ) * η_out) * c_act = 4 * ((t : ℝ) * ((η_out / 4) * c_act)) by ring]
    have ht1_η_le : ((t + 1 : ℕ) : ℝ) * η_out ≤ 4 * L_T1 / c_act + 1 := by
      push_cast; linarith
    have hW_norm_t : Real.sqrt (frobSq (traj t).2) ≤ Λ_W := by
      have hsplit : (traj t).2 = W_out_T1 + ((traj t).2 - W_out_T1) := by abel
      calc Real.sqrt (frobSq (traj t).2)
          = Real.sqrt (frobSq (W_out_T1 + ((traj t).2 - W_out_T1))) := by rw [← hsplit]
        _ ≤ Real.sqrt (frobSq W_out_T1) + Real.sqrt (frobSq ((traj t).2 - W_out_T1)) := frob_add_le _ _
        _ ≤ Λ_W := add_le_add le_rfl hOut_ball
    have hθ_next_step : d_hid (traj (t + 1)).1 (traj t).1 ≤ η_hid * G_hid_cap :=
      hStep_hid (traj t).1 (traj t).2 hHid_ball hW_norm_t
    have hHid_lin_next : d_hid (traj (t + 1)).1 θ_hid_T1 ≤ ((t + 1 : ℕ) : ℝ) * (η_hid * G_hid_cap) := by
      have htri := hd_tri (traj (t + 1)).1 (traj t).1 θ_hid_T1
      have h2 := add_le_add hθ_next_step hHid_lin
      push_cast; linarith
    have hHid_ball_next : d_hid (traj (t + 1)).1 θ_hid_T1 ≤ B_hid := by
      have hmul1 : (((t + 1 : ℕ) : ℝ) * η_out) * (η_hid * G_hid_cap) ≤
          (4 * L_T1 / c_act + 1) * (η_hid * G_hid_cap) :=
        mul_le_mul_of_nonneg_right ht1_η_le (mul_nonneg hη_hid_nn hGhid_nn)
      have hmul2 : η_out * (((t + 1 : ℕ) : ℝ) * (η_hid * G_hid_cap)) ≤ η_out * B_hid := by
        linarith [hη_hid_drift]
      exact hHid_lin_next.trans (le_of_mul_le_mul_left hmul2 hη_out_pos)
    obtain ⟨_, hCoerc_t, hLeak_t, hOp_t⟩ := hball_props (traj t).1 hHid_ball
    have hlt_raw : ε_goal < empiricalCELoss (fun i c => (H_raw (traj t).1 * (traj t).2) i c) y := by
      rwa [← hLoss_eq]
    have hcU_t : c_U ≤ frobSq (Uᵀ * R_gradM (F_t t)) := by
      rw [hR_eq]; exact hSub_floor (traj t).1 (traj t).2 hHid_ball hW_norm_t hlt_raw
    have hR2_t : frobSq (R_gradM (F_t t)) ≤ 2 := by
      rw [hR_eq]
      have hbd := baseResidual_normSq_le_two_div hN1 hC
        (logitProb fun i' c' => (H_raw (traj t).1 * (traj t).2) i' c') y
        (fun i c => (logitProb_pos hC1 _ i c).le) (fun i => logitProb_sum_one hC1 _ i)
      have heq : frobSq (Matrix.of fun i c => Real.sqrt (N : ℝ) *
          baseResidual (logitProb fun i' c' => (H_raw (traj t).1 * (traj t).2) i' c') y i c) =
          (N : ℝ) * baseNormSq (baseResidual
            (logitProb fun i' c' => (H_raw (traj t).1 * (traj t).2) i' c') y) := by
        unfold frobSq baseNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Matrix.of_apply]; rw [mul_pow, Real.sq_sqrt hN_pos.le]
      rw [heq]; exact (mul_le_mul_of_nonneg_left hbd hN_pos.le).trans_eq (mul_div_cancel₀ 2 hN_pos.ne')
    have hPyth := (active_laplacian_pythagorean_energy_floor U (R_gradM (F_t t)) hU).1
    let ε_tail_cur : ℝ := frobSq (R_gradM (F_t t) - U * (Uᵀ * R_gradM (F_t t)))
    have hTail_le2 : ε_tail_cur ≤ 2 := by
      dsimp [ε_tail_cur]; linarith only [hPyth, hR2_t, frobSq_nonneg (Uᵀ * R_gradM (F_t t))]
    let ε_res_cur : ℝ := ε_tail_cur + c_U
    have hRes_cur : ε_res_cur ≤ frobSq (R_gradM (F_t t)) := by dsimp [ε_res_cur, ε_tail_cur]; linarith
    have hLeakCap_cur : (δ_0 + B_H) ^ 2 * ε_tail_cur ≤ θ_leak ^ 2 * (μ_eff * (ε_res_cur - ε_tail_cur)) := by
      have hsub : ε_res_cur - ε_tail_cur = c_U := by dsimp [ε_res_cur]; ring
      rw [hsub]
      exact (mul_le_mul_of_nonneg_left hTail_le2 (sq_nonneg _)).trans hLeakCap
    have hShell := active_shell_coercivity_gradient_floor U (H_emp (traj t).1) (R_gradM (F_t t))
      hU (by dsimp [μ_eff]; positivity) hCoerc_t hRes_cur (le_rfl : frobSq _ ≤ ε_tail_cur)
    have hc_le_g : c_act ≤ frobSq (g_full t) := by
      have hsh := hShell.2.2.2 hθ0 hθ1.le hLeak_t hLeakCap_cur
      have hsub : ε_res_cur - frobSq (R_gradM (F_t t) - U * (Uᵀ * R_gradM (F_t t))) = c_U := by
        dsimp [ε_res_cur, ε_tail_cur]; ring
      rw [hsub, hg_id] at hsh
      exact hsh
    have hg_full_le : Real.sqrt (frobSq (g_full t)) ≤ Λ_eff * Real.sqrt 2 := by
      dsimp [g_full]; rw [← hg_id]
      exact perturbed_fullbatch_grad_upper (H_emp (traj t).1) (R_gradM (F_t t)) hΛeff_nn hOp_t hR2_t
    let ξ_t : Matrix (Fin m) (Fin C) ℝ := g_mb t - g_full t
    have hξ_norm : Real.sqrt (frobSq ξ_t) ≤ σ_mb := hNoise_ball t (traj t).1 (traj t).2 hHid_ball hW_norm_t
    have hξ_sq : frobSq ξ_t ≤ σ_mb ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hξ_norm 2
      rwa [Real.sq_sqrt (frobSq_nonneg _)] at hsq
    have hW_norm_next : Real.sqrt (frobSq (traj (t + 1)).2) ≤ Λ_W + 1 := by
      have hdiff : (traj (t + 1)).2 = (traj t).2 + (-η_out) • g_mb t := by
        ext i j; simp [traj, step, g_mb]; ring
      have hgmb_le : Real.sqrt (frobSq (g_mb t)) ≤ Λ_eff * Real.sqrt 2 + σ_mb := by
        have hsp : g_mb t = g_full t + ξ_t := by dsimp [ξ_t]; abel
        rw [hsp]
        exact (frob_add_le _ _).trans (add_le_add hg_full_le hξ_norm)
      have hg_step : Real.sqrt (frobSq ((-η_out) • g_mb t)) ≤ 1 := by
        rw [frob_smul, abs_neg, abs_of_pos hη_out_pos]
        exact (mul_le_mul_of_nonneg_left hgmb_le hη_out_pos.le).trans hη_out_W
      calc Real.sqrt (frobSq (traj (t + 1)).2)
          = Real.sqrt (frobSq ((traj t).2 + (-η_out) • g_mb t)) := by rw [← hdiff]
        _ ≤ Real.sqrt (frobSq (traj t).2) + Real.sqrt (frobSq ((-η_out) • g_mb t)) := frob_add_le _ _
        _ ≤ Λ_W + 1 := add_le_add hW_norm_t hg_step
    have hW_eq : (traj (t + 1)).2 - (traj t).2 = (-η_out) • g_full t + (-η_out) • ξ_t := by
      have hsp : g_mb t = g_full t + ξ_t := by dsimp [ξ_t]; abel
      calc (traj (t + 1)).2 - (traj t).2 = (-η_out) • g_mb t := by ext i j; simp [traj, step, g_mb]
        _ = (-η_out) • (g_full t + ξ_t) := by rw [hsp]
        _ = (-η_out) • g_full t + (-η_out) • ξ_t := smul_add _ _ _
    have hE_norm : Real.sqrt (frobSq ((H_emp (traj (t + 1)).1 - H_emp (traj t).1) * (traj (t + 1)).2)) ≤
        η_hid * C_H := by
      have hH_diff : Real.sqrt (frobSq (H_emp (traj (t + 1)).1 - H_emp (traj t).1)) ≤
          L_H * (η_hid * G_hid_cap) := by
        have h1 := hLip_H (traj (t + 1)).1 (traj t).1 hHid_ball_next hHid_ball
        rw [smul_sub] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hθ_next_step hLH_nn)
      exact (frob_mul_le _ _).trans
        ((mul_le_mul hH_diff hW_norm_next (Real.sqrt_nonneg _) (by positivity)).trans_eq
          (by dsimp [C_H]; ring))
    have hBreg : lossM (F_t (t + 1)) ≤ lossM (F_t t) +
        frobInner (R_gradM (F_t t)) (H_emp (traj (t + 1)).1 * (traj (t + 1)).2 - H_emp (traj t).1 * (traj t).2) +
        frobSq (H_emp (traj (t + 1)).1 * (traj (t + 1)).2 - H_emp (traj t).1 * (traj t).2) := by
      have hsp : H_emp (traj (t + 1)).1 * (traj (t + 1)).2 =
          F_t t + (H_emp (traj (t + 1)).1 * (traj (t + 1)).2 - H_emp (traj t).1 * (traj t).2) := by
        dsimp [F_t]; abel
      simpa only [F_t, add_sub_cancel] using hBreg_loss (F_t t)
        (H_emp (traj (t + 1)).1 * (traj (t + 1)).2 - H_emp (traj t).1 * (traj t).2)
    have hDrop_g : lossM (F_t (t + 1)) ≤ lossM (F_t t) - (η_out / 4) * frobSq (g_full t) :=
      perturbed_step_bregman_drop (H_emp (traj t).1) (H_emp (traj (t + 1)).1) (traj t).2 (traj (t + 1)).2
        (g_full t) ξ_t (R_gradM (F_t t)) hη_out_pos hη_out_curv hR2_t (hg_id _ _) hOp_t hξ_norm
        hE_norm hW_eq hBreg (by dsimp [σ_mb, c_B, c_act, μ_eff] at hNoise_margin ⊢; linarith)
        (by dsimp [C_H, Λ_W, B_out, σ_mb, c_B, c_act, μ_eff, L_T1] at hη_hid_lin hη_hid_quad ⊢; linarith)
        hc_le_g
    have hDrop_c : lossM (F_t (t + 1)) ≤ lossM (F_t t) - (η_out / 4) * c_act :=
      hDrop_g.trans (by linarith [mul_le_mul_of_nonneg_left hc_le_g (by positivity : 0 ≤ η_out / 4)])
    have hEn_next : lossM (F_t (t + 1)) +
        (1 / 4 : ℝ) * (∑ s ∈ Finset.range (t + 1), η_out * frobSq (g_full s)) ≤ L_T1 := by
      rw [Finset.sum_range_succ]; linarith
    have hLin_next : lossM (F_t (t + 1)) ≤ L_T1 - ((t + 1 : ℕ) : ℝ) * ((η_out / 4) * c_act) := by
      push_cast; linarith
    have hSum_le_4LT1 : ∑ s ∈ Finset.range (t + 1), η_out * frobSq (g_full s) ≤ 4 * L_T1 := by
      have hnn := hLoss_nn (F_t (t + 1)); linarith
    have hNoise_next : ∀ s < t + 1, Real.sqrt (frobSq (g_mb s - g_full s)) ≤ σ_mb := by
      intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
      · exact hNoise_prev s hlt
      · exact hξ_norm
    have hOut_ball_next : Real.sqrt (frobSq ((traj (t + 1)).2 - W_out_T1)) ≤ B_out := by
      rw [hdiff_sum_all (t + 1)]
      exact perturbed_readout_ball_cs_bound t g_full g_mb hη_out_pos hc_pos hσmb_nn ht1_η_le
        hSum_le_4LT1 hNoise_next
    exact ⟨hEn_next, hLin_next, hHid_lin_next, hHid_ball_next, hOut_ball_next, hNoise_next⟩
  have hInv_of_pre : ∀ t : ℕ, (∀ s < t, ε_goal < lossM (F_t s)) → Inv t := fun t => by
    induction t with
    | zero =>
      intro _
      exact ⟨by simp [L_T1, F_t, hLoss_eq, traj], by simp [L_T1, F_t, hLoss_eq, traj],
        by simp [traj, hd_self], by simp [traj, hd_self, hBhid_nn],
        by simp [traj, frobSq, hBout_nn], fun _ hs => (Nat.not_lt_zero _ hs).elim⟩
    | succ t ih =>
      intro hall
      exact hStepInv t (ih fun s hs => hall s (Nat.lt_succ_of_lt hs)) (hall t (Nat.lt_succ_self t))
  have hex_arr : ∃ t : ℕ, t ≤ T_max ∧ lossM (F_t t) ≤ ε_goal := by
    by_contra hno; push Not at hno
    have hInvT := hInv_of_pre T_max fun s hs => hno s hs.le
    have hceil : 4 * L_T1 / (η_out * c_act) < (T_max : ℝ) := by
      have h1 := Nat.le_ceil (4 * L_T1 / (η_out * c_act))
      dsimp [T_max]; push_cast; linarith
    have hmul := mul_lt_mul_of_pos_right hceil (show 0 < (η_out / 4) * c_act by positivity)
    have hcancel : (4 * L_T1 / (η_out * c_act)) * ((η_out / 4) * c_act) = L_T1 := by
      field_simp [hη_out_pos.ne', hc_pos.ne']
    linarith [hLoss_nn (F_t T_max), hInvT.2.1]
  classical
  let P_arr : ℕ → Prop := fun t => lossM (F_t t) ≤ ε_goal
  obtain ⟨t_arr, htT_arr, ht_arr⟩ := hex_arr
  have hexP : ∃ t : ℕ, P_arr t := ⟨t_arr, ht_arr⟩
  let τ_star : ℕ := Nat.find hexP
  have hτ_le : τ_star ≤ T_max := (Nat.find_min' hexP ht_arr).trans htT_arr
  have hτ_spec : lossM (F_t τ_star) ≤ ε_goal := Nat.find_spec hexP
  have hτ_min : ∀ t < τ_star, ε_goal < lossM (F_t t) := fun t ht => lt_of_not_ge (Nat.find_min hexP ht)
  have hInv_le : ∀ t ≤ τ_star, Inv t := fun t ht =>
    hInv_of_pre t fun s hs => hτ_min s (lt_of_lt_of_le hs ht)
  have hInv_τ := hInv_le τ_star le_rfl
  refine ⟨hc_pos, ⟨fun hlt => minibatchSamplingFactor_pos hN hB1 hlt,
      fun hEq => by subst hEq; exact minibatchSamplingFactor_self B⟩,
    minibatch_ce_Wout_common_mode_conserved hC1 y H_raw step_hid S_seq θ_hid_T1 W_out_T1 η_out,
    τ_star, hτ_le, ?_, ?_, ?_, hInv_τ.2.2.2.2.2, hInv_τ.2.2.2.1, hInv_τ.2.2.2.2.1, fun t ht => ?_⟩
  · dsimp [loss_t]; rwa [← hLoss_eq]
  · intro t ht; have h := hτ_min t ht; rwa [hLoss_eq] at h
  · have hnn := hLoss_nn (F_t τ_star); linarith only [hnn, hInv_τ.1]
  · have ht_inv := hInv_le t ht
    obtain ⟨_, hCoerc_t, _, _⟩ := hball_props (traj t).1 ht_inv.2.2.2.1
    obtain ⟨hPD_t, hdet_t⟩ := active_shell_gram_posDef_and_det U (H_emp (traj t).1)
      (by dsimp [μ_eff]; positivity) hCoerc_t
    exact ⟨ht_inv.2.2.2.1, ht_inv.2.2.2.2.1, hPD_t, hdet_t,
      fun hunder => (underparam_full_ntk_det_zero hunder (H_emp (traj t).1)).1⟩


end
end Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
