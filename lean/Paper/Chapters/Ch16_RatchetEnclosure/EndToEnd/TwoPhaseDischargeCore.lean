module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.GramLoewner
public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BregmanCELoewnerCone
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseDischargeLemmas
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhasePhaseOneInduction

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseDischargeCore`

Two-Phase General `(N, C)` Arrival Theorem (`two_phase_general_nc_bregman_discharge`):
Phase-I macroscopic non-lazy contrast elevation (`0 → T_1`) feeding Phase-II Bregman empirical-CE
discharge (`T_1 → τ_*`), with horizon-free total displacement, exact Law 4 `W_outᵀ *ᵥ 1_C`
conservation, per-step active-shell coercivity + Gram determinant floor, and live Lemma A.6(2)
coupled descent on `traj t`.
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix Classical RealInnerProductSpace
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.Common.GramLoewner (gram)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (frob_add_le active_shell_coercivity_stable_on_ball)
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
  (stageHiddenEval)

noncomputable section
set_option autoImplicit false

/-- **Two-Phase General `(N, C)` Arrival Theorem (`two_phase_general_nc_bregman_discharge`)**:
ZERO `t = 0` `hCoerc0` and ZERO lazy ball around `t = 0`!
- **Phase I (`0 → T_1`)**: Macroscopic non-lazy contrast elevation along `φ_ig` on the Phase-I
  ball `(B_p1, B_out1)`, reaching `C_ig ≤ φ_ig (traj T_1).1` at exact `$t = 0$`-determined exit
  time `T_1 := Nat.ceil ((C_ig - φ_ig A_0) / δ_ig) + 1` (Lock 1), elevating active-shell
  coercivity `μ_act`, leakage `δ_0`, operator norm `Λ_0`, and macroscopic separation
  `c_macro ≤ multiStageFrobDist L (traj T_1).1 A_0`.
- **Phase II (`T_1 → τ_star = T_1 + τ_2`)**: Feeds `traj T_1` directly into
  `bregman_empirical_ce_trajectory_discharge`, discharging finite arrival `τ_star ≤ T_1 + T_max2`,
  `empiricalCELoss (traj τ_star) y_tr ≤ ε_goal`, Phase-II Bregman energy `≤ 4 * L(T_1)`,
  **horizon-free** total displacement `B_p1 + B_hid2` / `B_out1 + B_out2`, persistent non-lazy
  displacement `(1/2) * c_macro ≤ multiStageFrobDist L (traj τ_star).1 A_0`, Law 4 conservation,
  and live **Lemma A.6(2)** (`active_laplacian_shell_underparam_descent`) at every Phase-II step! -/
theorem two_phase_general_nc_bregman_discharge
    (W : OrderKJetMotherWavelet) {m : ℕ → ℕ} {L N C r_task : ℕ}
    (hL : 1 ≤ L) (hN : 1 ≤ N) (hC : 2 ≤ C)
    (X_tr : Fin N → Fin (m 0) → ℝ) (y_tr : Fin N → Fin C)
    (U : Matrix (Fin N) (Fin r_task) ℝ)
    (A_0 : MultiStageOps m) (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (W_out_0 : Matrix (Fin (m L)) (Fin C) ℝ)
    (g_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C) ℝ → MultiStageOps m)
    (φ_ig : MultiStageOps m → ℝ)
    {η_hid η_out δ_ig C_ig B_p1 B_out1 G_p1_hid G_p1_out c_macro L_T1_cap
     μ_act δ_0 Λ_0 B_H2 L_H B_hid2 G_hid_cap c_U θ_leak ε_goal : ℝ}
    (hU : Uᵀ * U = 1)
    (hη_hid_nn : 0 ≤ η_hid) (hη_out_pos : 0 < η_out) (hη_out_1 : η_out ≤ 1)
    (hδig : 0 < δ_ig) (_hBp1 : 0 ≤ B_p1) (_hBout1 : 0 ≤ B_out1)
    (hGp1h : 0 ≤ G_p1_hid) (hGp1o : 0 ≤ G_p1_out) (hcmacro : 0 < c_macro)
    (hμ : 0 < μ_act) (hδ0 : 0 ≤ δ_0) (hΛ0 : 0 ≤ Λ_0)
    (hBH2 : 0 ≤ B_H2) (hBH2_act : B_H2 ≤ (1 / 4 : ℝ) * Real.sqrt μ_act)
    (hcU : 0 < c_U) (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1)
    (hε_goal : 0 < ε_goal) (hGhid_nn : 0 ≤ G_hid_cap)
    (hLH_nn : 0 ≤ L_H) (hBhid2_nn : 0 ≤ B_hid2) (hBH2_hid : L_H * B_hid2 ≤ B_H2)
    (hBhid2_nonlazy : B_hid2 ≤ (1 / 2 : ℝ) * c_macro)
    -- Phase I (`0 → T_1`) budget & drift on macroscopic ball `(B_p1, B_out1)` (ZERO `hCoerc0` at `t = 0`!)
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
        let A_next : MultiStageOps m := fun ℓ => A ℓ - η_hid • g_hid A W_m ℓ
        let W_next : Matrix (Fin (m L)) (Fin C) ℝ := W_m - η_out • ((H_raw A)ᵀ * R_raw)
        (φ_ig A < C_ig → C_ig ≤ φ_ig A_next ∨ δ_ig ≤ φ_ig A_next - φ_ig A) ∧
        (C_ig ≤ φ_ig A → C_ig ≤ φ_ig A_next) ∧
        multiStageFrobDist L A_next A ≤ G_p1_hid ∧
        Real.sqrt (frobSq (W_next - W_m)) ≤ G_p1_out)
    -- Phase I ignition discharge at `C_ig ≤ φ_ig A` (elevates coercivity & macroscopic non-lazy shift!)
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
    -- Phase II (`T_1 → τ_*`) stability, step caps & active-subspace residual floor around ignited state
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
        C_ig ≤ φ_ig (fun ℓ => A ℓ - η_hid • g_hid A W_m ℓ))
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
    (hη_out_curv : η_out * 2 * (Λ_0 + B_H2) ^ 2 ≤ 1 / 2)
    (hη_out_W : η_out * (Λ_0 + B_H2) * Real.sqrt 2 ≤ 1)
    (hη_hid_drift :
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      (4 * L_T1_cap / c_act + 1) * (η_hid * G_hid_cap) ≤ η_out * B_hid2)
    (hη_hid_lin :
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
      Real.sqrt 2 * (L_H * (Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap + 1) * G_hid_cap) * η_hid ≤
        (η_out / 8) * c_act)
    (hη_hid_quad :
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
      2 * (L_H * (Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap + 1) * G_hid_cap) ^ 2 * η_hid ^ 2 ≤
        (η_out / 8) * c_act) :
    let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
      fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
    let H_emp : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
      fun A => (1 / Real.sqrt (N : ℝ)) • H_raw A
    let μ_eff := (9 / 16 : ℝ) * μ_act
    let c_act := (1 - θ_leak) ^ 2 * μ_eff * c_U
    let T_1 := Nat.ceil ((C_ig - φ_ig A_0) / δ_ig) + 1
    let T_max2 := Nat.ceil (4 * L_T1_cap / (η_out * c_act)) + 1
    let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
    let step_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C) ℝ → MultiStageOps m :=
      fun A W_m ℓ => A ℓ - η_hid • g_hid A W_m ℓ
    let step : MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ →
        MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ := fun p =>
      let R_raw : Matrix (Fin N) (Fin C) ℝ :=
        Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw p.1 * p.2) i' c')) y_tr i c
      (step_hid p.1 p.2, p.2 - η_out • ((H_raw p.1)ᵀ * R_raw))
    let traj : ℕ → MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ :=
      fun t => Nat.rec (A_0, W_out_0) (fun _ p => step p) t
    let loss_t : ℕ → ℝ := fun t => empiricalCELoss (fun i c => (H_raw (traj t).1 * (traj t).2) i c) y_tr
    let g_out : ℕ → Matrix (Fin (m L)) (Fin C) ℝ := fun t =>
      (H_raw (traj t).1)ᵀ *
        Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw (traj t).1 * (traj t).2) i' c')) y_tr i c
    0 < c_act ∧
    (∀ t : ℕ, (traj t).2 *ᵥ (fun _ : Fin C => (1 : ℝ)) = W_out_0 *ᵥ (fun _ : Fin C => (1 : ℝ))) ∧
    -- Ignited Phase-I state at `T_1`
    (multiStageFrobDist L (traj T_1).1 A_0 ≤ B_p1 ∧
      Real.sqrt (frobSq ((traj T_1).2 - W_out_0)) ≤ B_out1 ∧
      loss_t T_1 ≤ L_T1_cap ∧
      (∀ v : Fin r_task → ℝ,
        μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * H_emp (traj T_1).1)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H_emp (traj T_1).1)ᵀ *ᵥ v)) ∧
      (∀ Z : Matrix (Fin N) (Fin C) ℝ,
        frobSq ((H_emp (traj T_1).1 - U * (Uᵀ * H_emp (traj T_1).1))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z) ∧
      (∀ G : Matrix (Fin (m L)) (Fin C) ℝ,
        frobSq (H_emp (traj T_1).1 * G) ≤ Λ_0 ^ 2 * frobSq G)) ∧
    -- Phase-II finite-time arrival `τ_star = T_1 + τ_2`
    ∃ τ_star : ℕ, T_1 ≤ τ_star ∧ τ_star ≤ T_1 + T_max2 ∧
      loss_t τ_star ≤ ε_goal ∧
      (∀ t : ℕ, T_1 ≤ t → t < τ_star → ε_goal < loss_t t) ∧
      (∑ s ∈ Finset.range (τ_star - T_1), η_out * frobSq (g_out (T_1 + s)) ≤ 4 * loss_t T_1) ∧
      multiStageFrobDist L (traj τ_star).1 (traj T_1).1 ≤ B_hid2 ∧
      multiStageFrobDist L (traj τ_star).1 A_0 ≤ B_p1 + B_hid2 ∧
      Real.sqrt (frobSq ((traj τ_star).1 0 - A_0 0)) ≤ B_p1 + B_hid2 ∧
      Real.sqrt (frobSq ((traj τ_star).2 - W_out_0)) ≤ B_out1 + B_out2_cap ∧
      (1 / 2 : ℝ) * c_macro ≤ multiStageFrobDist L (traj τ_star).1 A_0 ∧
      (traj τ_star).1 ≠ A_0 ∧
      -- Live active-shell coercivity + Gram PosDef/det floor along Phase II `T_1 ≤ t ≤ τ_star`
      (∀ t : ℕ, T_1 ≤ t → t ≤ τ_star →
        (∀ v : Fin r_task → ℝ,
          μ_eff * (v ⬝ᵥ v) ≤ ((Uᵀ * H_emp (traj t).1)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H_emp (traj t).1)ᵀ *ᵥ v)) ∧
        (gram (Uᵀ * H_emp (traj t).1)ᵀ).PosDef ∧ μ_eff ^ r_task ≤ (gram (Uᵀ * H_emp (traj t).1)ᵀ).det) ∧
      (∀ t : ℕ, T_1 ≤ t → t < τ_star →
        c_act ≤ frobSq (g_out t) ∧
        empiricalCELoss (fun i c => (H_raw (traj t).1 * ((traj t).2 - η_out • g_out t)) i c) y_tr ≤
          loss_t t - (η_out / 2) * c_act ∧
        loss_t (t + 1) ≤ loss_t t - (η_out / 4) * c_act ∧
        (m L < N → (H_emp (traj t).1 * (H_emp (traj t).1)ᵀ).det = 0 ∧
          ∃ w : Fin N → ℝ, w ≠ 0 ∧ (H_emp (traj t).1 * (H_emp (traj t).1)ᵀ) *ᵥ w = 0)) := by
  intro H_raw H_emp μ_eff c_act T_1 T_max2 B_out2_cap step_hid step traj loss_t g_out
  have hConserved : ∀ t : ℕ, (traj t).2 *ᵥ (fun _ : Fin C => (1 : ℝ)) = W_out_0 *ᵥ (fun _ : Fin C => (1 : ℝ)) :=
    bregman_empirical_ce_Wout_common_mode_conserved hC y_tr H_raw step_hid A_0 W_out_0 η_out
  obtain ⟨hc_act_pos, hA_T1, hW_T1, hL_T1_le, hBout2_mono, hMacro_T1, hCoerc_T1, hLeak_T1, hOp_T1,
    hlin_p2, hquad_p2, τ_2, hτ2_le_cap, hτ2_loss, hτ2_pre, hτ2_en, hτ2_hid, hτ2_out,
    hτ2_all, hW_traj2_le, hStep_hid_p2, hSub_floor_p2⟩ :=
    two_phase_phase1_ignition_and_phase2_arrival hL hN hC y_tr U H_raw A_0 W_out_0 g_hid φ_ig
      hU hη_hid_nn hη_out_pos hη_out_1 hδig hGp1h hGp1o hμ hδ0 hΛ0 hBH2 hBH2_act hcU hθ0 hθ1
      hε_goal hGhid_nn hLH_nn hBhid2_nn hBH2_hid hT1_hid hT1_out hPhase1_ball hIgnite_P1
      hLeakCap hLip_H hStep_hid_P2 hSub_floor_P2 hη_out_curv hη_out_W hη_hid_drift hη_hid_lin hη_hid_quad
  have hsym_τ2 : multiStageFrobDist L (traj T_1).1 (traj (T_1 + τ_2)).1 =
      multiStageFrobDist L (traj (T_1 + τ_2)).1 (traj T_1).1 := by
    unfold multiStageFrobDist
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hneg : (traj T_1).1 ℓ - (traj (T_1 + τ_2)).1 ℓ = -((traj (T_1 + τ_2)).1 ℓ - (traj T_1).1 ℓ) := by abel
    rw [hneg]
    have hfneg : frobSq (-((traj (T_1 + τ_2)).1 ℓ - (traj T_1).1 ℓ)) =
        frobSq ((traj (T_1 + τ_2)).1 ℓ - (traj T_1).1 ℓ) := by
      unfold frobSq
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [Matrix.neg_apply, neg_sq]
    rw [hfneg]
  refine ⟨hc_act_pos, hConserved, ⟨hA_T1, hW_T1, hL_T1_le, hCoerc_T1, hLeak_T1, hOp_T1⟩,
    T_1 + τ_2, Nat.le_add_right T_1 τ_2, Nat.add_le_add_left hτ2_le_cap T_1,
    hτ2_loss, ?_, ?_, hτ2_hid, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht1 ht2
    have hts : t = T_1 + (t - T_1) := (Nat.add_sub_cancel' ht1).symm
    rw [hts]; exact hτ2_pre (t - T_1) (by omega)
  · rw [Nat.add_sub_cancel_left]; exact hτ2_en
  · exact (multiStageFrobDist_tri L (traj (T_1 + τ_2)).1 (traj T_1).1 A_0).trans (by linarith only [hτ2_hid, hA_T1])
  · exact (multiStageFrobDist_layer_le L (traj (T_1 + τ_2)).1 A_0 (by omega : 0 < L)).trans
      ((multiStageFrobDist_tri L (traj (T_1 + τ_2)).1 (traj T_1).1 A_0).trans (by linarith only [hτ2_hid, hA_T1]))
  · have hout_st : Real.sqrt (frobSq ((traj (T_1 + τ_2)).2 - (traj T_1).2)) ≤ B_out2_cap := hτ2_out.trans hBout2_mono
    have hsub : (traj (T_1 + τ_2)).2 - W_out_0 =
        ((traj (T_1 + τ_2)).2 - (traj T_1).2) + ((traj T_1).2 - W_out_0) := by abel
    have htri := frob_add_le ((traj (T_1 + τ_2)).2 - (traj T_1).2) ((traj T_1).2 - W_out_0)
    rw [← hsub] at htri
    linarith only [htri, hout_st, hW_T1]
  · have htri := multiStageFrobDist_tri L (traj T_1).1 (traj (T_1 + τ_2)).1 A_0
    linarith only [htri, hsym_τ2, hτ2_hid, hMacro_T1, hBhid2_nonlazy]
  · intro heq
    have htri := multiStageFrobDist_tri L (traj T_1).1 (traj (T_1 + τ_2)).1 A_0
    have hzero : multiStageFrobDist L (traj (T_1 + τ_2)).1 A_0 = 0 := by rw [heq, multiStageFrobDist_self]
    linarith only [htri, hzero, hsym_τ2, hτ2_hid, hMacro_T1, hBhid2_nonlazy, hcmacro]
  · intro t ht1 ht2
    have hts : t = T_1 + (t - T_1) := (Nat.add_sub_cancel' ht1).symm
    have hs_le : t - T_1 ≤ τ_2 := by omega
    have hball_t : multiStageFrobDist L (traj t).1 (traj T_1).1 ≤ B_hid2 := by rw [hts]; exact (hτ2_all (t - T_1) hs_le).1
    have hΔH_t : Real.sqrt (frobSq (H_emp (traj t).1 - H_emp (traj T_1).1)) ≤ B_H2 := by
      have heq : H_emp (traj t).1 - H_emp (traj T_1).1 =
          (1 / Real.sqrt (N : ℝ)) • (H_raw (traj t).1 - H_raw (traj T_1).1) := by dsimp [H_emp]; rw [smul_sub]
      rw [heq]
      have h1 : multiStageFrobDist L (traj t).1 A_0 ≤ B_p1 + B_hid2 :=
        (multiStageFrobDist_tri L (traj t).1 (traj T_1).1 A_0).trans (by linarith only [hball_t, hA_T1])
      have h2 : multiStageFrobDist L (traj T_1).1 A_0 ≤ B_p1 + B_hid2 := by linarith only [hA_T1, hBhid2_nn]
      exact (hLip_H (traj t).1 (traj T_1).1 h1 h2).trans ((mul_le_mul_of_nonneg_left hball_t hLH_nn).trans hBH2_hid)
    have hStab_t := active_shell_coercivity_stable_on_ball (C := C) U
      (H_emp (traj T_1).1) (H_emp (traj t).1) hU hμ hδ0 hΛ0 hBH2 hBH2_act hΔH_t hCoerc_T1 hLeak_T1 hOp_T1
    refine ⟨hStab_t.1, ?_, ?_⟩
    · rw [hts]; exact (hτ2_all (t - T_1) hs_le).2.1
    · rw [hts]; exact (hτ2_all (t - T_1) hs_le).2.2
  · intro t ht1 ht2
    have hts : t = T_1 + (t - T_1) := (Nat.add_sub_cancel' ht1).symm
    have hs_lt : t - T_1 < τ_2 := by omega
    have hball_t : multiStageFrobDist L (traj t).1 (traj T_1).1 ≤ B_hid2 := by rw [hts]; exact (hτ2_all (t - T_1) hs_lt.le).1
    have hball_next : multiStageFrobDist L (traj (t + 1)).1 (traj T_1).1 ≤ B_hid2 := by
      have hts1 : t + 1 = T_1 + (t - T_1 + 1) := by omega
      rw [hts1]; exact (hτ2_all (t - T_1 + 1) (by omega)).1
    have hΔH_t : Real.sqrt (frobSq (H_emp (traj t).1 - H_emp (traj T_1).1)) ≤ B_H2 := by
      have heq : H_emp (traj t).1 - H_emp (traj T_1).1 =
          (1 / Real.sqrt (N : ℝ)) • (H_raw (traj t).1 - H_raw (traj T_1).1) := by dsimp [H_emp]; rw [smul_sub]
      rw [heq]
      have h1 : multiStageFrobDist L (traj t).1 A_0 ≤ B_p1 + B_hid2 :=
        (multiStageFrobDist_tri L (traj t).1 (traj T_1).1 A_0).trans (by linarith only [hball_t, hA_T1])
      have h2 : multiStageFrobDist L (traj T_1).1 A_0 ≤ B_p1 + B_hid2 := by linarith only [hA_T1, hBhid2_nn]
      exact (hLip_H (traj t).1 (traj T_1).1 h1 h2).trans ((mul_le_mul_of_nonneg_left hball_t hLH_nn).trans hBH2_hid)
    have hStab := active_shell_coercivity_stable_on_ball (C := C) U
      (H_emp (traj T_1).1) (H_emp (traj t).1) hU hμ hδ0 hΛ0 hBH2 hBH2_act hΔH_t hCoerc_T1 hLeak_T1 hOp_T1
    have hW_t_le : Real.sqrt (frobSq (traj t).2) ≤ Real.sqrt (frobSq (traj T_1).2) +
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) := by
      rw [hts]; exact hW_traj2_le (t - T_1) hs_lt.le
    have hcU_t : c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
        Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw (traj t).1 * (traj t).2) i' c')) y_tr i c) := by
      rw [hts]; exact hSub_floor_p2 (t - T_1) hs_lt
    have hΔH_step : Real.sqrt (frobSq (H_emp (traj (t + 1)).1 - H_emp (traj t).1)) ≤ L_H * (η_hid * G_hid_cap) := by
      have heq_step : H_emp (traj (t + 1)).1 - H_emp (traj t).1 =
          (1 / Real.sqrt (N : ℝ)) • (H_raw (traj (t + 1)).1 - H_raw (traj t).1) := by dsimp [H_emp]; rw [smul_sub]
      rw [heq_step]
      have hA0_t : multiStageFrobDist L (traj t).1 A_0 ≤ B_p1 + B_hid2 :=
        (multiStageFrobDist_tri L (traj t).1 (traj T_1).1 A_0).trans (by linarith only [hball_t, hA_T1])
      have hA0_n : multiStageFrobDist L (traj (t + 1)).1 A_0 ≤ B_p1 + B_hid2 :=
        (multiStageFrobDist_tri L (traj (t + 1)).1 (traj T_1).1 A_0).trans (by linarith only [hball_next, hA_T1])
      have hstep_dist : multiStageFrobDist L (traj (t + 1)).1 (traj t).1 ≤ η_hid * G_hid_cap := by
        have hstep := hStep_hid_p2 (t - T_1) hs_lt
        rwa [show T_1 + (t - T_1 + 1) = t + 1 by omega, show T_1 + (t - T_1) = t by omega] at hstep
      exact (hLip_H (traj (t + 1)).1 (traj t).1 hA0_n hA0_t).trans (mul_le_mul_of_nonneg_left hstep_dist hLH_nn)
    exact two_phase_phase2_step_A6_and_coupled_descent hN hC y_tr U
      (H_raw (traj t).1) (H_raw (traj (t + 1)).1) (traj t).2
      hU hη_hid_nn hη_out_pos hμ hΛ0 hBH2 hcU hθ0 hθ1 hGhid_nn hLH_nn
      hLeakCap hη_out_curv hη_out_W hStab.1 hStab.2.1 hStab.2.2 hcU_t hW_t_le hΔH_step hlin_p2 hquad_p2

end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
