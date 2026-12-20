module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanDischarge.ActiveShellStability

/-! # `MovingFrameUnfrozenDischarge` — Un-Frozen Moving-Frame Phase-II Discharge
Pure `(M2)` (`0 sorry`, zero limits/`sSup`/`HasDerivAt`, zero all-neuron `ℓ_∞` caps, zero `∀ t`/`traj t`
corridor premises): `A_ℓ = A_0 ℓ + U_{coh,ℓ} Q_ℓᵀ + Δ_{res,ℓ}` with ZERO bound on `‖U_{coh,ℓ}‖_F`. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.MovingFrameUnfrozenDischarge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.Common.GramLoewner (gram)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
open Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
  (logistic_dpo_is_bregman_margin_loss_and_self_attenuates)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Moving Coherent Frame & Un-Frozen Bregman Trajectory Discharge -/

/-- Moving coherent reference weight for layer `ℓ`: `A_ℓ^{ref} = A_0 ℓ + U_{coh,ℓ} * Q_ℓᵀ`. -/
def movingFrameRef {L : ℕ} {n_out n_in r_coh : Fin L → ℕ}
    (A_0 : ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (n_in ℓ)) ℝ)
    (Q : ∀ ℓ : Fin L, Matrix (Fin (n_in ℓ)) (Fin (r_coh ℓ)) ℝ)
    (U_coh : ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (r_coh ℓ)) ℝ) (ℓ : Fin L) :
    Matrix (Fin (n_out ℓ)) (Fin (n_in ℓ)) ℝ :=
  A_0 ℓ + U_coh ℓ * (Q ℓ)ᵀ

/-- Total layerwise Frobenius residual norm `∑_ℓ ‖Δ_{res,ℓ}‖_F` (bounds ONLY `Δ_res`, never `U_coh`). -/
def resNorm {L : ℕ} {n_out n_in : Fin L → ℕ}
    (Δ : ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (n_in ℓ)) ℝ) : ℝ :=
  ∑ ℓ : Fin L, Real.sqrt (frobSq (Δ ℓ))

def movingEffFloor (μ_act c_U θ_leak : ℝ) : ℝ := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
def movingOutBudget (L_0 c_act : ℝ) : ℝ := Real.sqrt ((4 * L_0 / c_act + 1) * (4 * L_0))

private lemma frobSq_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (c • A) = c ^ 2 * frobSq A := by
  have h := congrArg (· ^ 2) (frob_smul c A)
  rwa [Real.sq_sqrt (frobSq_nonneg _), mul_pow, sq_abs, Real.sq_sqrt (frobSq_nonneg _)] at h

private lemma frob_weighted_sum_le {m C : ℕ} {η T_b E_b : ℝ}
    (hη : 0 < η) (hT : 0 ≤ T_b) (k : ℕ) (g : ℕ → Matrix (Fin m) (Fin C) ℝ)
    (hkη : (k : ℝ) * η ≤ T_b) (hE : ∑ s ∈ Finset.range k, η * frobSq (g s) ≤ E_b) :
    Real.sqrt (frobSq (∑ s ∈ Finset.range k, (-η) • g s)) ≤ Real.sqrt (T_b * E_b) := by
  have htri : Real.sqrt (frobSq (∑ s ∈ Finset.range k, (-η) • g s)) ≤ ∑ s ∈ Finset.range k, η * Real.sqrt (frobSq (g s)) :=
    (BregmanTrajectoryDischarge.frob_sum_le (Finset.range k) _).trans
      (Finset.sum_le_sum fun s _ => by rw [frob_smul, abs_neg, abs_of_pos hη])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
    (fun _ => Real.sqrt η) (fun s => Real.sqrt η * Real.sqrt (frobSq (g s)))
  simp_rw [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt hη.le, Real.sq_sqrt (frobSq_nonneg _),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hcs
  exact htri.trans ((Real.sqrt_sq (Finset.sum_nonneg fun s _ => mul_nonneg hη.le (Real.sqrt_nonneg _))).symm.trans_le
    (Real.sqrt_le_sqrt (hcs.trans (mul_le_mul hkη hE
      (Finset.sum_nonneg fun s _ => mul_nonneg hη.le (frobSq_nonneg _)) hT))))

/-- **Moving-Frame Un-Frozen Bregman Trajectory Discharge (`Nat.rec`, zero `∀ t` corridor premises)**:
decomposes `A_ℓ = movingFrameRef A_0 Q U_coh ℓ + Δ_{res,ℓ}` with ZERO upper bound on `‖U_{coh,ℓ}‖_F`,
tracking active-shell coercivity `(9 / 16) μ_act` on `H_ref (U_coh θ)` while bounding only `resNorm (Δ_res θ)`. -/
theorem moving_frame_unfrozen_bregman_discharge {N m r_task C L : ℕ}
    {n_out n_in r_coh : Fin L → ℕ} {Θ_hid : Type*}
    (U : Matrix (Fin N) (Fin r_task) ℝ)
    (A_0 : ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (n_in ℓ)) ℝ)
    (Q : ∀ ℓ : Fin L, Matrix (Fin (n_in ℓ)) (Fin (r_coh ℓ)) ℝ)
    (U_coh : Θ_hid → ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (r_coh ℓ)) ℝ)
    (Δ_res : Θ_hid → ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (n_in ℓ)) ℝ)
    (H_ref : (∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (r_coh ℓ)) ℝ) → Matrix (Fin N) (Fin m) ℝ)
    (H_map : Θ_hid → Matrix (Fin N) (Fin m) ℝ)
    (loss : Matrix (Fin N) (Fin C) ℝ → ℝ) (R_grad : Matrix (Fin N) (Fin C) ℝ → Matrix (Fin N) (Fin C) ℝ)
    {L_breg : ℝ} (hL_breg : 0 ≤ L_breg) (hLoss_nn : ∀ F, 0 ≤ loss F)
    (hBreg_loss : ∀ F Δ, loss (F + Δ) ≤ loss F + frobInner (R_grad F) Δ + (L_breg / 2) * frobSq Δ)
    (step_hid : Θ_hid → Matrix (Fin m) (Fin C) ℝ → Θ_hid) (θ_hid_0 : Θ_hid) (W_out_0 : Matrix (Fin m) (Fin C) ℝ)
    (StateInv : Θ_hid → Matrix (Fin m) (Fin C) ℝ → Prop)
    (hState0 : StateInv θ_hid_0 W_out_0) (hRes0 : ∀ ℓ, Δ_res θ_hid_0 ℓ = 0)
    {η_out η_res μ_act δ_0 Λ_0 B_H L_res B_res G_res_cap c_U ε_tail θ_leak ε_goal : ℝ}
    (hU : Uᵀ * U = 1) (hμ : 0 < μ_act) (hδ0 : 0 ≤ δ_0) (hΛ0 : 0 ≤ Λ_0) (hBH0 : 0 ≤ B_H)
    (hBH_act : B_H ≤ (1 / 4 : ℝ) * Real.sqrt μ_act) (hcU : 0 < c_U) (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1)
    (hε_goal : 0 < ε_goal) (hGres_nn : 0 ≤ G_res_cap)
    (hRef_props : ∀ θ W, StateInv θ W →
      (∀ v, μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * H_ref (U_coh θ))ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H_ref (U_coh θ))ᵀ *ᵥ v)) ∧
      (∀ Z : Matrix (Fin N) (Fin C) ℝ,
        frobSq ((H_ref (U_coh θ) - U * (Uᵀ * H_ref (U_coh θ)))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z) ∧
      (∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (H_ref (U_coh θ) * G) ≤ Λ_0 ^ 2 * frobSq G))
    (hLeakCap : (δ_0 + B_H) ^ 2 * ε_tail ≤ θ_leak ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U))
    (hLres_nn : 0 ≤ L_res) (hBres_nn : 0 ≤ B_res) (hBH_res : L_res * B_res ≤ B_H)
    (hRes_H : ∀ θ W, StateInv θ W → resNorm (Δ_res θ) ≤ B_res →
      Real.sqrt (frobSq (H_map θ - H_ref (U_coh θ))) ≤ L_res * resNorm (Δ_res θ))
    (hStep_res : ∀ θ W, StateInv θ W → resNorm (Δ_res θ) ≤ B_res →
      Real.sqrt (frobSq W) ≤ Real.sqrt (frobSq W_out_0) +
        movingOutBudget (loss (H_map θ_hid_0 * W_out_0)) (movingEffFloor μ_act c_U θ_leak) →
      ε_goal < loss (H_map θ * W) →
      let W_next := W - η_out • ((H_map θ)ᵀ * R_grad (H_map θ * W))
      let θ_next := step_hid θ W
      StateInv θ_next W_next ∧ resNorm (fun ℓ => Δ_res θ_next ℓ - Δ_res θ ℓ) ≤ η_res * G_res_cap ∧
        frobInner (R_grad (H_map θ * W)) ((H_map θ_next - H_map θ) * W_next) ≤ (η_out / 8) * movingEffFloor μ_act c_U θ_leak ∧
        L_breg * frobSq ((H_map θ_next - H_map θ) * W_next) ≤ (η_out / 8) * movingEffFloor μ_act c_U θ_leak ∧
        c_U ≤ frobSq (Uᵀ * R_grad (H_map θ * W)) ∧
        frobSq (R_grad (H_map θ * W) - U * (Uᵀ * R_grad (H_map θ * W))) ≤ ε_tail)
    (hη_out_pos : 0 < η_out) (hη_out_1 : η_out ≤ 1)
    (hη_out_curv : η_out * L_breg * (Λ_0 + B_H) ^ 2 ≤ 1 / 2) (hη_res_nn : 0 ≤ η_res)
    (hη_res_drift : (4 * loss (H_map θ_hid_0 * W_out_0) / movingEffFloor μ_act c_U θ_leak + 1) *
        (η_res * G_res_cap) ≤ η_out * B_res) :
    let μ_eff := (9 / 16 : ℝ) * μ_act
    let c_act := movingEffFloor μ_act c_U θ_leak
    let L_0 := loss (H_map θ_hid_0 * W_out_0)
    let B_out := movingOutBudget L_0 c_act
    let T_max := Nat.ceil (4 * L_0 / (η_out * c_act)) + 1
    let A_layer := fun θ ℓ => movingFrameRef A_0 Q (U_coh θ) ℓ + Δ_res θ ℓ
    let step : Θ_hid × Matrix (Fin m) (Fin C) ℝ → Θ_hid × Matrix (Fin m) (Fin C) ℝ :=
      fun p => (step_hid p.1 p.2, p.2 - η_out • ((H_map p.1)ᵀ * R_grad (H_map p.1 * p.2)))
    let traj : ℕ → Θ_hid × Matrix (Fin m) (Fin C) ℝ := fun t => Nat.rec (θ_hid_0, W_out_0) (fun _ p => step p) t
    let H_t := fun t => H_map (traj t).1
    let F_t := fun t => H_t t * (traj t).2
    let g_out := fun t => (H_t t)ᵀ * R_grad (F_t t)
    0 < c_act ∧ ∃ τ_star ≤ T_max,
      loss (F_t τ_star) ≤ ε_goal ∧ (∀ t < τ_star, ε_goal < loss (F_t t)) ∧
      (∑ s ∈ Finset.range τ_star, η_out * frobSq (g_out s) ≤ 4 * L_0) ∧
      (∀ t ≤ τ_star, StateInv (traj t).1 (traj t).2 ∧ resNorm (Δ_res (traj t).1) ≤ B_res ∧
        Real.sqrt (frobSq ((traj t).2 - W_out_0)) ≤ B_out ∧
        (∀ ℓ, A_layer (traj t).1 ℓ = movingFrameRef A_0 Q (U_coh (traj t).1) ℓ + Δ_res (traj t).1 ℓ) ∧
        (∀ v, μ_eff * (v ⬝ᵥ v) ≤ ((Uᵀ * H_t t)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H_t t)ᵀ *ᵥ v)) ∧
        (gram (Uᵀ * H_t t)ᵀ).PosDef ∧ μ_eff ^ r_task ≤ (gram (Uᵀ * H_t t)ᵀ).det ∧
        (m < N → (H_t t * (H_t t)ᵀ).det = 0)) ∧
      (∀ t < τ_star, c_act ≤ frobSq (g_out t) ∧
        loss (F_t (t + 1)) ≤ loss (F_t t) - (η_out / 4) * frobSq (g_out t)) := by
  intro μ_eff c_act L_0 B_out T_max A_layer step traj H_t F_t g_out
  have hμ_eff : 0 < μ_eff := mul_pos (by norm_num : (0 : ℝ) < 9 / 16) hμ
  have hc_pos : 0 < c_act := mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hθ1)) hμ_eff) hcU
  have hdiff_sum : ∀ k, (traj k).2 - W_out_0 = ∑ s ∈ Finset.range k, (-η_out) • g_out s := fun k => by
    induction k with
    | zero => simp [traj]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, show (-η_out) • g_out n = (traj (n + 1)).2 - (traj n).2 by
        ext i j; simp [traj, step, g_out, F_t, H_t]]
      abel
  have hframe_props := fun θ W (hs : StateInv θ W) (hr : resNorm (Δ_res θ) ≤ B_res) =>
    active_shell_coercivity_stable_on_ball U (H_ref (U_coh θ)) (H_map θ) hU hμ hδ0 hΛ0 hBH0 hBH_act
      ((hRes_H θ W hs hr).trans ((mul_le_mul_of_nonneg_left hr hLres_nn).trans hBH_res))
      (hRef_props θ W hs).1 (hRef_props θ W hs).2.1 (hRef_props θ W hs).2.2
  let Inv : ℕ → Prop := fun t => StateInv (traj t).1 (traj t).2 ∧
    loss (F_t t) + (1 / 4 : ℝ) * (∑ s ∈ Finset.range t, η_out * frobSq (g_out s)) ≤ L_0 ∧
    loss (F_t t) ≤ L_0 - (t : ℝ) * ((η_out / 4) * c_act) ∧
    resNorm (Δ_res (traj t).1) ≤ (t : ℝ) * (η_res * G_res_cap) ∧
    resNorm (Δ_res (traj t).1) ≤ B_res ∧ Real.sqrt (frobSq ((traj t).2 - W_out_0)) ≤ B_out
  have hStepInv : ∀ t, Inv t → ε_goal < loss (F_t t) → Inv (t + 1) ∧ c_act ≤ frobSq (g_out t) ∧
      loss (F_t (t + 1)) ≤ loss (F_t t) - (η_out / 4) * frobSq (g_out t) := by
    intro t ⟨hS_t, hEn_t, hLin_t, hRes_lin, hRes_ball_t, hOut_ball⟩ hlt_t
    have ht1_η_le : ((t + 1 : ℕ) : ℝ) * η_out ≤ 4 * L_0 / c_act + 1 := by
      have ht_le : (t : ℝ) * η_out ≤ 4 * L_0 / c_act := (le_div_iff₀ hc_pos).2 (by
        linarith [hLoss_nn (F_t t), show ((t : ℝ) * η_out) * c_act = 4 * ((t : ℝ) * ((η_out / 4) * c_act)) by ring])
      push_cast; linarith
    have hW_norm_t : Real.sqrt (frobSq (traj t).2) ≤ Real.sqrt (frobSq W_out_0) + B_out := by
      rw [show (traj t).2 = W_out_0 + ((traj t).2 - W_out_0) by abel]
      exact (frob_add_le _ _).trans (add_le_add le_rfl hOut_ball)
    obtain ⟨hS_next, hRes_step, hInner_E, hQuad_E, hcU_t, hTail_t⟩ :=
      hStep_res (traj t).1 (traj t).2 hS_t hRes_ball_t hW_norm_t hlt_t
    have hRes_lin_next : resNorm (Δ_res (traj (t + 1)).1) ≤ ((t + 1 : ℕ) : ℝ) * (η_res * G_res_cap) := by
      have htri : resNorm (Δ_res (traj (t + 1)).1) ≤
          resNorm (fun ℓ => Δ_res (traj (t + 1)).1 ℓ - Δ_res (traj t).1 ℓ) + resNorm (Δ_res (traj t).1) := by
        rw [resNorm, resNorm, resNorm, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun ℓ _ => by
          simpa only [sub_add_cancel] using
            frob_add_le (Δ_res (traj (t + 1)).1 ℓ - Δ_res (traj t).1 ℓ) (Δ_res (traj t).1 ℓ)
      push_cast; linarith [add_le_add hRes_step hRes_lin]
    have hRes_ball_next : resNorm (Δ_res (traj (t + 1)).1) ≤ B_res := hRes_lin_next.trans (le_of_mul_le_mul_left
      (by linarith [mul_le_mul_of_nonneg_right ht1_η_le (mul_nonneg hη_res_nn hGres_nn), hη_res_drift]) hη_out_pos)
    obtain ⟨hCoerc_t, hLeak_t, hOp_t⟩ := hframe_props (traj t).1 (traj t).2 hS_t hRes_ball_t
    have hPyth := (active_laplacian_pythagorean_energy_floor U (R_grad (F_t t)) hU).1
    have hc_le_g : c_act ≤ frobSq (g_out t) := by
      set ε_cur := frobSq (R_grad (F_t t) - U * (Uᵀ * R_grad (F_t t)))
      have hShell := active_shell_coercivity_gradient_floor U (H_t t) (R_grad (F_t t))
        hU hμ_eff.le hCoerc_t (by linarith : ε_cur + c_U ≤ _) (le_rfl : _ ≤ ε_cur)
      have hsh := hShell.2.2.2 hθ0 hθ1.le hLeak_t (by
        rw [add_sub_cancel_left]
        exact (mul_le_mul_of_nonneg_left hTail_t (sq_nonneg _)).trans hLeakCap)
      rwa [add_sub_cancel_left] at hsh
    let Δ₁ := (-η_out) • (H_t t * g_out t)
    let E_hid := (H_t (t + 1) - H_t t) * (traj (t + 1)).2
    have hF_split : F_t (t + 1) = F_t t + (Δ₁ + E_hid) := sub_eq_iff_eq_add'.mp (by
      have hW_eq : (traj (t + 1)).2 - (traj t).2 = (-η_out) • g_out t := by
        ext i j; simp [traj, step, g_out, F_t, H_t]
      rw [(fun H₁ H₀ W₁ W₀ => by rw [Matrix.mul_sub, Matrix.sub_mul, add_comm, sub_add_sub_cancel] :
        ∀ (H₁ H₀ : Matrix (Fin N) (Fin m) ℝ) (W₁ W₀ : Matrix (Fin m) (Fin C) ℝ),
          H₁ * W₁ - H₀ * W₀ = H₀ * (W₁ - W₀) + (H₁ - H₀) * W₁) (H_t (t + 1)) (H_t t) (traj (t + 1)).2 (traj t).2,
        hW_eq, Matrix.mul_smul])
    have hInner_Δ : frobInner (R_grad (F_t t)) Δ₁ = -η_out * frobSq (g_out t) := by
      rw [BregmanTrajectoryDischarge.frobInner_smul_right, frobInner_comm, frobInner_mul_left]
      exact congrArg ((-η_out) * ·) (frobInner_self (g_out t))
    have hQuad_Δ : L_breg * frobSq Δ₁ ≤ (η_out / 2) * frobSq (g_out t) := by
      rw [show frobSq Δ₁ = η_out ^ 2 * frobSq (H_t t * g_out t) by rw [frobSq_smul, neg_sq]]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hOp_t (g_out t)) (sq_nonneg η_out)) hL_breg
      have h2 := mul_le_mul_of_nonneg_right hη_out_curv (mul_nonneg hη_out_pos.le (frobSq_nonneg (g_out t)))
      linarith [show L_breg * (η_out ^ 2 * ((Λ_0 + B_H) ^ 2 * frobSq (g_out t))) =
        (η_out * L_breg * (Λ_0 + B_H) ^ 2) * (η_out * frobSq (g_out t)) by ring]
    have hDrop_g : loss (F_t (t + 1)) ≤ loss (F_t t) - (η_out / 4) * frobSq (g_out t) := by
      have hBreg := hF_split ▸ hBreg_loss (F_t t) (Δ₁ + E_hid)
      rw [BregmanTrajectoryDischarge.frobInner_add_right, hInner_Δ] at hBreg
      have hq := mul_le_mul_of_nonneg_left (frobSq_add_le_two Δ₁ E_hid) (by linarith : 0 ≤ L_breg / 2)
      linarith [mul_le_mul_of_nonneg_left hc_le_g (by positivity : 0 ≤ η_out / 4)]
    have hEn_next : loss (F_t (t + 1)) + (1 / 4 : ℝ) * (∑ s ∈ Finset.range (t + 1), η_out * frobSq (g_out s)) ≤ L_0 := by
      rw [Finset.sum_range_succ]; linarith
    refine ⟨⟨hS_next, hEn_next, ?_, hRes_lin_next, hRes_ball_next, ?_⟩, hc_le_g, hDrop_g⟩
    · have := mul_le_mul_of_nonneg_left hc_le_g (by positivity : 0 ≤ η_out / 4)
      push_cast; linarith
    · rw [hdiff_sum (t + 1)]
      exact frob_weighted_sum_le hη_out_pos (add_nonneg (div_nonneg (mul_nonneg (by norm_num) (hLoss_nn _)) hc_pos.le)
        zero_le_one) (t + 1) g_out ht1_η_le (by linarith [hLoss_nn (F_t (t + 1))])
  have hInv_of_pre : ∀ t, (∀ s < t, ε_goal < loss (F_t s)) → Inv t := fun t => by
    induction t with
    | zero =>
      exact fun _ => have hr0 : resNorm (Δ_res (traj 0).1) = 0 := by simp [traj, resNorm, hRes0, frobSq]
        ⟨hState0, by simp [L_0, F_t, H_t, traj], by simp [L_0, F_t, H_t, traj], by simp [hr0],
          by rw [hr0]; exact hBres_nn, by simp [traj, frobSq, B_out, movingOutBudget, Real.sqrt_nonneg]⟩
    | succ t ih =>
      exact fun hall => (hStepInv t (ih fun s hs => hall s (Nat.lt_succ_of_lt hs)) (hall t (Nat.lt_succ_self t))).1
  have hex_arr : ∃ t ≤ T_max, loss (F_t t) ≤ ε_goal := by
    by_contra hno
    push Not at hno
    have hInvT := hInv_of_pre T_max fun s hs => hno s hs.le
    have hmul := (div_lt_iff₀ (mul_pos hη_out_pos hc_pos)).mp (show 4 * L_0 / (η_out * c_act) < (T_max : ℝ) by
      have := Nat.le_ceil (4 * L_0 / (η_out * c_act)); push_cast [T_max]; linarith)
    linarith [hLoss_nn (F_t T_max), hInvT.2.2.1,
      show 4 * ((T_max : ℝ) * ((η_out / 4) * c_act)) = (T_max : ℝ) * (η_out * c_act) by ring]
  classical
  obtain ⟨t_arr, htT_arr, ht_arr⟩ := hex_arr
  have hexP : ∃ t, loss (F_t t) ≤ ε_goal := ⟨t_arr, ht_arr⟩
  let τ_star := Nat.find hexP
  have hτ_min : ∀ t < τ_star, ε_goal < loss (F_t t) := fun t ht => lt_of_not_ge (Nat.find_min hexP ht)
  have hInv_le : ∀ t ≤ τ_star, Inv t := fun t ht => hInv_of_pre t fun s hs => hτ_min s (lt_of_lt_of_le hs ht)
  refine ⟨hc_pos, τ_star, (Nat.find_min' hexP ht_arr).trans htT_arr, Nat.find_spec hexP, hτ_min,
    by linarith only [hLoss_nn (F_t τ_star), (hInv_le τ_star le_rfl).2.1],
    fun t ht => ?_, fun t ht => (hStepInv t (hInv_le t ht.le) (hτ_min t ht)).2⟩
  have ⟨hCoerc_t, _, _⟩ := hframe_props (traj t).1 (traj t).2 (hInv_le t ht).1 (hInv_le t ht).2.2.2.2.1
  have ⟨hPD_t, hdet_t⟩ := active_shell_gram_posDef_and_det U (H_t t) hμ_eff hCoerc_t
  exact ⟨(hInv_le t ht).1, (hInv_le t ht).2.2.2.2.1, (hInv_le t ht).2.2.2.2.2, fun _ => rfl,
    hCoerc_t, hPD_t, hdet_t, fun hunder => (underparam_full_ntk_det_zero hunder (H_t t)).1⟩

/-! ## Section 2 — Concrete `L = 2` Macroscopic Un-Frozen Moving-Frame Witness -/

def d2Sign (s : Fin 4) : ℝ := if s.val < 2 then 1 else -1
def d2Data (s : Fin 4) : Fin 2 → ℝ := if s.val < 2 then ![1, 0] else ![0, 1]
def d2U : Matrix (Fin 4) (Fin 1) ℝ := (1 / 2 : ℝ) • Matrix.of fun s _ => d2Sign s
def d2CProj : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![1, -1; -1, 1]
def d2Dir : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]

/-- Centered `L^2(μ)` (`1 / √4 = 1 / 2`) feature matrix of the 2-hidden-layer MLP (`m = 2 < 4 = N`). -/
def d2FeatEmp (W : OrderKJetMotherWavelet) (z_2 : ℝ) (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • Matrix.of fun s i =>
    let raw : Fin 2 → ℝ := fun j => W.σ ((A₂ *ᵥ fun k => W.σ ((A₁ *ᵥ d2Data s) k + (z_2 - W.h))) j + z_2)
    raw i - (raw 0 + raw 1) / 2

def d2BinLoss (F : Matrix (Fin 4) (Fin 1) ℝ) : ℝ := (1 / 4 : ℝ) * ∑ s : Fin 4, dpoLoss 1 (d2Sign s * (2 * F s 0))
def d2BinGrad (F : Matrix (Fin 4) (Fin 1) ℝ) : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun s _ => (1 / 2 : ℝ) * d2Sign s * dpoGrad 1 (d2Sign s * (2 * F s 0))

private lemma d2Geom_props :
    d2Uᵀ * d2U = 1 ∧ frobSq d2U = 1 ∧ d2CProjᵀ = d2CProj ∧ d2CProj * d2CProj = d2CProj ∧
    frobSq d2CProj = 1 ∧ frobSq (d2U * d2Dir) = 2 ∧ d2Dir * d2Dirᵀ = (2 : ℝ) • 1 :=
  ⟨by ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]; norm_num [d2U, d2Sign, Matrix.mul_apply, Fin.sum_univ_four],
   by norm_num [frobSq, d2U, d2Sign, Fin.sum_univ_four],
   by ext i j; fin_cases i <;> fin_cases j <;> norm_num [d2CProj],
   by ext i j; fin_cases i <;> fin_cases j <;> norm_num [d2CProj, Matrix.mul_apply, Fin.sum_univ_two],
   by norm_num [frobSq, d2CProj, Fin.sum_univ_two],
   by norm_num [frobSq, d2U, d2Sign, d2Dir, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two],
   by ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]; norm_num [d2Dir, Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma d2BinLoss_bregman (F Δ : Matrix (Fin 4) (Fin 1) ℝ) :
    0 ≤ d2BinLoss F ∧ d2BinLoss (F + Δ) ≤ d2BinLoss F + frobInner (d2BinGrad F) Δ + (1 / 2 : ℝ) * frobSq Δ := by
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ =>
    Real.log_nonneg (by linarith [Real.exp_pos (-1 * (d2Sign s * (2 * F s 0)))])), ?_⟩
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => show
      (1 / 4 : ℝ) * dpoLoss 1 (d2Sign s * (2 * (F + Δ) s 0)) ≤ (1 / 4 : ℝ) * dpoLoss 1 (d2Sign s * (2 * F s 0)) +
        d2BinGrad F s 0 * Δ s 0 + (1 / 2 : ℝ) * (Δ s 0) ^ 2 from by
    have hs := ((logistic_dpo_is_bregman_margin_loss_and_self_attenuates zero_lt_one).2.2.1
      (d2Sign s * (2 * F s 0)) (d2Sign s * (2 * Δ s 0))).2
    rw [show d2Sign s * (2 * (F + Δ) s 0) = d2Sign s * (2 * F s 0) + d2Sign s * (2 * Δ s 0) by
      simp [Matrix.add_apply]; ring]
    have hquad : (d2Sign s * (2 * Δ s 0)) ^ 2 = 4 * (Δ s 0) ^ 2 := by fin_cases s <;> norm_num [d2Sign] <;> ring
    simp only [d2BinGrad, Matrix.of_apply]; linarith [hs, hquad]
  unfold d2BinLoss frobInner frobSq
  simp only [Fin.sum_univ_one, Finset.mul_sum, Finset.sum_add_distrib] at hsum ⊢; linarith

private lemma d2Loss_grad_sym (s_val w η : ℝ) :
    let H := s_val • (d2U * d2Dir)
    let W := w • d2Dirᵀ
    let r_val := logisticResidual (2 * s_val * w)
    0 < r_val ∧ d2BinLoss (H * W) = Real.log (1 + Real.exp (-2 * s_val * w)) ∧
    d2BinGrad (H * W) = (-r_val) • d2U ∧ W - η • (Hᵀ * d2BinGrad (H * W)) = (w + η * s_val * r_val) • d2Dirᵀ := by
  intro H W r_val
  have hHW : H * W = (2 * s_val * w) • d2U := by
    dsimp [H, W]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, d2Geom_props.2.2.2.2.2.2,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
    exact congrArg (· • d2U) (by ring)
  have hF : ∀ i : Fin 4, d2Sign i * (2 * (H * W) i 0) = 2 * s_val * w := fun i => by
    rw [hHW]; fin_cases i <;> simp [d2U, d2Sign] <;> ring
  have hG : d2BinGrad (H * W) = (-r_val) • d2U := by
    ext i j; rw [Fin.eq_zero j]
    simp only [d2BinGrad, Matrix.of_apply, hF i]
    fin_cases i <;> simp [dpoGrad, logisticResidual, d2Sign, d2U, r_val] <;> ring
  refine ⟨div_pos zero_lt_one (by positivity), ?_, hG, ?_⟩
  · unfold d2BinLoss dpoLoss; simp only [Fin.sum_univ_four, hF]; ring_nf
  · rw [hG]; dsimp [H, W]
    rw [Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, d2Geom_props.1,
      Matrix.mul_one, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul, ← add_smul]
    exact congrArg (· • d2Dirᵀ) (by ring)

private lemma d2FeatEmp_eval (W : OrderKJetMotherWavelet) (z_2 a₁ a₂ : ℝ) :
    let γ := (a₂ / 2) * (W.σ (a₁ + (z_2 - W.h)) - W.σ (z_2 - W.h))
    d2FeatEmp W z_2 (a₁ • 1) (a₂ • d2CProj) = ((W.σ (z_2 + γ) - W.σ (z_2 - γ)) / 2) • (d2U * d2Dir) := by
  intro γ
  have h1 : ∀ s : Fin 4, ∀ j : Fin 2, ((a₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ d2Data s) j + (z_2 - W.h) =
      if (s.val < 2) = (j = 0) then a₁ + (z_2 - W.h) else z_2 - W.h := fun s j => by
    fin_cases s <;> fin_cases j <;> simp [d2Data, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : ∀ s : Fin 4, ∀ j : Fin 2,
      ((a₂ • d2CProj) *ᵥ fun k => W.σ (((a₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ d2Data s) k + (z_2 - W.h))) j + z_2 =
        if (s.val < 2) = (j = 0) then z_2 + γ else z_2 - γ := fun s j => by
    simp_rw [h1 s]; fin_cases s <;> fin_cases j <;> simp [γ, d2CProj, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  ext i j; fin_cases i <;> fin_cases j <;> simp [d2FeatEmp, h2, d2U, d2Sign, d2Dir, Matrix.mul_apply] <;> ring

/-- **Concrete `L = 2` (2 Hidden Layers) Non-Vacuous Un-Frozen Macroscopic Witness**:
for ANY `W : OrderKJetMotherWavelet` (`z_star ∈ W.S_active`) and ANY `M_macro > 0`, instantiates
`moving_frame_unfrozen_bregman_discharge` on `L = 2, m = 2 < 4 = N`, proving `1 / 2 < L(0)`, arrival
`L(traj τ_star) ≤ 1 / 2`, and macroscopic movement `M_macro ≤ ‖A_ℓ(τ_star) - A_ℓ(0)‖_F` on BOTH layers. -/
theorem moving_frame_depth_two_macro_witness
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {M_macro : ℝ} (hM : 0 < M_macro) :
    let z_2 := m2ActiveCenter W hz_star
    let Δ_0 := (W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) / 2
    let Q : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := ![1, d2CProj]
    let A_0 : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := ![(2 * W.h) • 1, (W.h / Δ_0) • d2CProj]
    let U_coh : ℝ → ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℝ := fun u => ![u • 1, u • d2CProj]
    let A_layer := fun u ℓ => movingFrameRef A_0 Q (U_coh u) ℓ
    let H_map := fun u => d2FeatEmp W z_2 (A_layer u 0) (A_layer u 1)
    ∃ η_out : ℝ, 0 < η_out ∧ η_out ≤ 1 ∧
      let step : ℝ × Matrix (Fin 2) (Fin 1) ℝ → ℝ × Matrix (Fin 2) (Fin 1) ℝ :=
        fun p => (M_macro, p.2 - η_out • ((H_map p.1)ᵀ * d2BinGrad (H_map p.1 * p.2)))
      let traj : ℕ → ℝ × Matrix (Fin 2) (Fin 1) ℝ :=
        fun t => Nat.rec (0, (0 : Matrix (Fin 2) (Fin 1) ℝ)) (fun _ p => step p) t
      (1 / 2 : ℝ) < d2BinLoss (H_map (traj 0).1 * (traj 0).2) ∧
      ∃ τ_star : ℕ, 1 ≤ τ_star ∧
        d2BinLoss (H_map (traj τ_star).1 * (traj τ_star).2) ≤ 1 / 2 ∧
        M_macro ≤ Real.sqrt (frobSq (A_layer (traj τ_star).1 0 - A_0 0)) ∧
        M_macro ≤ Real.sqrt (frobSq (A_layer (traj τ_star).1 1 - A_0 1)) ∧
        (∀ t ≤ τ_star, (gram (d2Uᵀ * H_map (traj t).1)ᵀ).PosDef ∧
          (H_map (traj t).1 * (H_map (traj t).1)ᵀ).det = 0) := by
  intro z_2 Δ_0 Q A_0 U_coh A_layer H_map
  obtain ⟨hΔ_pos, _, _, _, hgap, _, _⟩ := m2ActiveCenter_spec W hz_star
  have hΔ0_pos : 0 < Δ_0 := lt_of_lt_of_le hΔ_pos hgap
  have hG := d2Geom_props
  let γ : ℝ → ℝ := fun u => (W.h / (2 * Δ_0) + u / 2) * (W.σ (z_2 + W.h + u) - W.σ (z_2 - W.h))
  let s_fn : ℝ → ℝ := fun u => (W.σ (z_2 + γ u) - W.σ (z_2 - γ u)) / 2
  have hA0 : ∀ u, A_layer u 0 = (2 * W.h + u) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun u => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A_layer, movingFrameRef, A_0, Q, U_coh]
  have hA1 : ∀ u, A_layer u 1 = (W.h / Δ_0 + u) • d2CProj := fun u => by
    change (W.h / Δ_0) • d2CProj + (u • d2CProj) * d2CProjᵀ = _; rw [hG.2.2.1, Matrix.smul_mul, hG.2.2.2.1, ← add_smul]
  have hH_eval : ∀ u : ℝ, H_map u = s_fn u • (d2U * d2Dir) := fun u => by
    dsimp only [H_map]; rw [hA0 u, hA1 u, d2FeatEmp_eval]
    have hγ : ((W.h / Δ_0 + u) / 2) * (W.σ (2 * W.h + u + (z_2 - W.h)) - W.σ (z_2 - W.h)) = γ u := by
      dsimp only [γ]; rw [show 2 * W.h + u + (z_2 - W.h) = z_2 + W.h + u by ring]; ring
    dsimp only [s_fn]; rw [hγ]
  have hs_0 : s_fn 0 = Δ_0 := by
    have hγ0 : γ 0 = W.h := by
      dsimp [γ]; rw [add_zero, show W.σ (z_2 + W.h) - W.σ (z_2 - W.h) = 2 * Δ_0 by dsimp [Δ_0]; ring]
      field_simp [hΔ0_pos.ne']; ring
    dsimp [s_fn, Δ_0]; rw [hγ0]
  have hs_M : Δ_0 ≤ s_fn M_macro := by
    have ha : 2 * Δ_0 ≤ W.σ (z_2 + W.h + M_macro) - W.σ (z_2 - W.h) := by
      have := W.hσ_mono (z_2 + W.h) (z_2 + W.h + M_macro) (by linarith)
      dsimp [Δ_0]; linarith
    have hγM : W.h ≤ γ M_macro := by
      have h1 := mul_le_mul (show W.h / (2 * Δ_0) ≤ W.h / (2 * Δ_0) + M_macro / 2 by linarith)
        ha (by linarith) (by have := W.hh_pos; positivity)
      rwa [div_mul_cancel₀ _ (by positivity : (2 * Δ_0) ≠ 0)] at h1
    dsimp [s_fn, Δ_0]
    linarith [W.hσ_mono (z_2 + W.h) (z_2 + γ M_macro) (by linarith),
      W.hσ_mono (z_2 - γ M_macro) (z_2 - W.h) (by linarith)]
  have hs_bds : ∀ u, u = 0 ∨ u = M_macro → Δ_0 ≤ s_fn u ∧ s_fn u ≤ s_fn M_macro := fun u hu =>
    hu.elim (fun h => by rw [h, hs_0]; exact ⟨le_rfl, hs_M⟩) (fun h => by rw [h]; exact ⟨hs_M, le_rfl⟩)
  have hLoss0_gt : (1 / 2 : ℝ) < d2BinLoss (H_map 0 * (0 : Matrix (Fin 2) (Fin 1) ℝ)) := by
    rw [hH_eval 0, show (0 : Matrix (Fin 2) (Fin 1) ℝ) = (0 : ℝ) • d2Dirᵀ by simp,
      (d2Loss_grad_sym (s_fn 0) 0 0).2.1, show (1 : ℝ) + Real.exp (-2 * s_fn 0 * 0) = 2 by norm_num]
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
        have := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0); linarith
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have h2 := mul_lt_mul_of_pos_right h1 hpos
      rw [inv_mul_cancel₀ hpos.ne'] at h2; linarith
    have := Real.log_lt_log (Real.exp_pos _) hexp_lt; rwa [Real.log_exp] at this
  let c_act : ℝ := movingEffFloor (2 * Δ_0 ^ 2) (1 / 9) 0
  have hc_act_pos : 0 < c_act := by dsimp [c_act, movingEffFloor]; positivity
  let Λ_0 : ℝ := Real.sqrt 2 * s_fn M_macro
  let K_jump : ℝ := ((s_fn M_macro - Δ_0) * Δ_0) ^ 2
  let η_out : ℝ := min 1 (min (1 / (2 * (Λ_0 ^ 2 + 1))) (c_act / (8 * (K_jump + 1))))
  have hη_pos : 0 < η_out := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  let StateInv : ℝ → Matrix (Fin 2) (Fin 1) ℝ → Prop := fun u W =>
    (u = 0 ∨ u = M_macro) ∧ ∃ w : ℝ, 0 ≤ w ∧ (u = 0 → w = 0) ∧ W = w • d2Dirᵀ
  let H_ref := fun v => d2FeatEmp W z_2 (movingFrameRef A_0 Q v 0) (movingFrameRef A_0 Q v 1)
  have hDis := moving_frame_unfrozen_bregman_discharge (L := 2) (n_out := fun _ => 2)
    (n_in := fun _ => 2) (r_coh := fun _ => 2) d2U A_0 Q U_coh (fun _ _ => 0) H_ref H_map
    d2BinLoss d2BinGrad zero_le_one (fun F => (d2BinLoss_bregman F 0).1)
    (fun F Δ => (d2BinLoss_bregman F Δ).2) (fun _ _ => M_macro) 0 (0 : Matrix (Fin 2) (Fin 1) ℝ)
    StateInv ⟨Or.inl rfl, 0, le_rfl, fun _ => rfl, by simp⟩ (fun _ => rfl)
    (η_out := η_out) (η_res := 0) (μ_act := 2 * Δ_0 ^ 2) (δ_0 := 0) (Λ_0 := Λ_0) (B_H := 0) (L_res := 0)
    (B_res := 0) (G_res_cap := 0) (c_U := 1 / 9) (ε_tail := 0) (θ_leak := 0) (ε_goal := 1 / 2)
    hG.1 (by positivity) le_rfl (mul_nonneg (Real.sqrt_nonneg _) (le_trans hΔ0_pos.le hs_M))
    le_rfl (by positivity) (by norm_num) le_rfl zero_lt_one (by norm_num) le_rfl
    (fun u W hS => by
      have hsb := hs_bds u hS.1
      have hHref : H_ref (U_coh u) = s_fn u • (d2U * d2Dir) := hH_eval u
      have hUH : d2Uᵀ * H_ref (U_coh u) = s_fn u • d2Dir := by
        rw [hHref, Matrix.mul_smul, ← Matrix.mul_assoc, hG.1, Matrix.one_mul]
      refine ⟨fun w_vec => ?_, fun Z => ?_, fun G => ?_⟩
      · rw [hUH, show ((s_fn u • d2Dir)ᵀ *ᵥ w_vec) ⬝ᵥ ((s_fn u • d2Dir)ᵀ *ᵥ w_vec) =
            2 * s_fn u ^ 2 * (w_vec 0) ^ 2 by simp [d2Dir, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring,
          show w_vec ⬝ᵥ w_vec = (w_vec 0) ^ 2 by simp [dotProduct, sq]]
        nlinarith [show Δ_0 ^ 2 ≤ s_fn u ^ 2 by nlinarith [hsb.1, hΔ0_pos], sq_nonneg (w_vec 0)]
      · rw [hUH, hHref, Matrix.mul_smul, sub_self]; simp [frobSq]
      · rw [hHref]
        refine (frobSq_mul_le _ G).trans (mul_le_mul_of_nonneg_right ?_ (frobSq_nonneg G))
        rw [frobSq_smul, hG.2.2.2.2.2.1,
          show Λ_0 ^ 2 = 2 * s_fn M_macro ^ 2 by dsimp [Λ_0]; rw [mul_pow, Real.sq_sqrt (by norm_num)]]
        nlinarith [hsb.1, hsb.2])
    (by simp) le_rfl le_rfl (by norm_num) (fun u _ _ _ => by simp [H_map, H_ref, A_layer, frobSq])
    (fun u W_cur hS _ _ hlt => by
      obtain ⟨hu_cases, w_val, hw_nn, hw0_fn, hW_eq⟩ := hS
      obtain ⟨hr_pos, hL_eq, hG_eq, hStepW⟩ := d2Loss_grad_sym (s_fn u) w_val η_out
      set r_cur := logisticResidual (2 * s_fn u * w_val)
      let W_next := W_cur - η_out • ((H_map u)ᵀ * d2BinGrad (H_map u * W_cur))
      have hW_next_eq : W_next = (w_val + η_out * s_fn u * r_cur) • d2Dirᵀ := by
        dsimp only [W_next]; rw [hW_eq, hH_eval u]; exact hStepW
      have hr_ge : 1 / 3 ≤ r_cur := by
        rw [hW_eq, hH_eval u, hL_eq] at hlt
        have hm := mul_lt_mul_of_pos_right (show (1 / 2 : ℝ) < Real.exp (-2 * s_fn u * w_val) by
          linarith [(Real.lt_log_iff_exp_lt (by positivity)).mp hlt, Real.add_one_le_exp (1 / 2 : ℝ)])
          (Real.exp_pos (2 * s_fn u * w_val))
        rw [← Real.exp_add, show -2 * s_fn u * w_val + 2 * s_fn u * w_val = 0 by ring, Real.exp_zero] at hm
        exact (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
      have hC_floor : (1 / 9 : ℝ) ≤ frobSq (d2Uᵀ * d2BinGrad (H_map u * W_cur)) := by
        rw [hW_eq, hH_eval u, hG_eq, Matrix.mul_smul, hG.1,
          show frobSq ((-r_cur) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = r_cur ^ 2 by simp [frobSq]]; nlinarith
      have hTail0 : frobSq (d2BinGrad (H_map u * W_cur) - d2U * (d2Uᵀ * d2BinGrad (H_map u * W_cur))) ≤ 0 := by
        rw [hW_eq, hH_eval u, hG_eq, Matrix.mul_smul, hG.1, Matrix.mul_smul, Matrix.mul_one, sub_self]; simp [frobSq]
      have hJump : frobInner (d2BinGrad (H_map u * W_cur)) ((H_map M_macro - H_map u) * W_next) ≤
            (η_out / 8) * c_act ∧ 1 * frobSq ((H_map M_macro - H_map u) * W_next) ≤ (η_out / 8) * c_act := by
        rcases hu_cases with hu0 | huM
        · subst hu0
          have hE : (H_map M_macro - H_map 0) * W_next = (η_out * (s_fn M_macro - Δ_0) * Δ_0) • d2U := by
            have hw0 : w_val = 0 := hw0_fn rfl
            have hr0 : r_cur = 1 / 2 := by dsimp [r_cur, logisticResidual]; rw [hw0]; norm_num
            rw [hW_next_eq, hH_eval M_macro, hH_eval 0, hs_0, hw0, hr0, ← sub_smul, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.mul_assoc, hG.2.2.2.2.2.2, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
            exact congrArg (· • d2U) (by ring)
          rw [hE]
          refine ⟨?_, ?_⟩
          · rw [hW_eq, hH_eval 0, hG_eq, BregmanTrajectoryDischarge.frobInner_smul_right,
              frobInner_comm, BregmanTrajectoryDischarge.frobInner_smul_right, frobInner_self, hG.2.1]
            linarith [mul_nonneg (mul_nonneg (mul_nonneg hη_pos.le (sub_nonneg.mpr hs_M)) hΔ0_pos.le) hr_pos.le,
              show 0 ≤ (η_out / 8) * c_act by positivity]
          · rw [one_mul, frobSq_smul, hG.2.1, mul_one,
              show (η_out * (s_fn M_macro - Δ_0) * Δ_0) ^ 2 = η_out ^ 2 * K_jump by dsimp [K_jump]; ring]
            have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (K_jump + 1))).mp
              (show η_out ≤ c_act / (8 * (K_jump + 1)) from (min_le_right _ _).trans (min_le_right _ _))
            nlinarith [show 0 ≤ K_jump by dsimp [K_jump]; positivity]
        · rw [huM, sub_self, Matrix.zero_mul]
          exact ⟨by simp [frobInner]; positivity, by simp [frobSq]; positivity⟩
      exact ⟨⟨Or.inr rfl, w_val + η_out * s_fn u * r_cur, add_nonneg hw_nn
          (mul_nonneg (mul_nonneg hη_pos.le (le_trans hΔ0_pos.le (hs_bds u hu_cases).1)) hr_pos.le),
          fun h => absurd h hM.ne', hW_next_eq⟩,
        by simp [resNorm, frobSq], hJump.1, hJump.2, hC_floor, hTail0⟩)
    hη_pos (min_le_left _ _)
    (by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Λ_0 ^ 2 + 1))).mp
        (show η_out ≤ 1 / (2 * (Λ_0 ^ 2 + 1)) from (min_le_right _ _).trans (min_le_left _ _))
      linarith [h1, hη_pos, show η_out * (2 * (Λ_0 ^ 2 + 1)) = 2 * (η_out * 1 * (Λ_0 + 0) ^ 2) + 2 * η_out by ring])
    le_rfl (by simp)
  rcases hDis with ⟨_, τ_star, _, hτ_arr, _, _, hAll, _⟩
  have hτ_ge1 : 1 ≤ τ_star := Nat.pos_of_ne_zero fun h0 => by subst h0; exact not_le_of_gt hLoss0_gt hτ_arr
  obtain ⟨k_τ, hk_τ⟩ : ∃ k : ℕ, τ_star = k + 1 := ⟨τ_star - 1, by omega⟩
  refine ⟨η_out, hη_pos, min_le_left _ _, hLoss0_gt, τ_star, hτ_ge1, hτ_arr, ?_, ?_,
    fun t ht => ⟨(hAll t ht).2.2.2.2.2.1, (hAll t ht).2.2.2.2.2.2.2 (by omega : 2 < 4)⟩⟩
  · rw [hk_τ]; change M_macro ≤ Real.sqrt (frobSq (A_layer M_macro 0 - A_0 0))
    rw [hA0 M_macro, show (2 * W.h + M_macro) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A_0 0 = M_macro • 1 by
        change (2 * W.h + M_macro) • 1 - (2 * W.h) • 1 = _; rw [← sub_smul, add_sub_cancel_left],
      frob_smul, show frobSq (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 by norm_num [frobSq, Fin.sum_univ_two], abs_of_pos hM]
    nlinarith [show (1 : ℝ) ≤ Real.sqrt 2 by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)]
  · rw [hk_τ]; change M_macro ≤ Real.sqrt (frobSq (A_layer M_macro 1 - A_0 1))
    rw [hA1 M_macro, show (W.h / Δ_0 + M_macro) • d2CProj - A_0 1 = M_macro • d2CProj by
        change (W.h / Δ_0 + M_macro) • d2CProj - (W.h / Δ_0) • d2CProj = _; rw [← sub_smul, add_sub_cancel_left],
      frob_smul, hG.2.2.2.2.1, Real.sqrt_one, mul_one, abs_of_pos hM]

end
end Paper.Library.CoherentFitting.SpacetimeClosure.MovingFrameUnfrozenDischarge
