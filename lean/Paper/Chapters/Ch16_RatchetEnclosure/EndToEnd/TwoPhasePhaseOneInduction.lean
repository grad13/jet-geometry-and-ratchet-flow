module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.GramLoewner
public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BregmanCELoewnerCone
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseDischargeLemmas

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhasePhaseOneInduction`

Phase-I macroscopic ignition (`0 → T_1`) and shifted Phase-II Bregman arrival
(`T_1 → T_1 + τ_2`) helper lemma (`two_phase_phase1_ignition_and_phase2_arrival`)
supporting `two_phase_general_nc_bregman_discharge`.
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix Classical RealInnerProductSpace
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.Common.GramLoewner (gram)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (frob_smul frob_add_le bregman_empirical_ce_trajectory_discharge)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (logitProb_pos logitProb_sum_one)

noncomputable section
set_option autoImplicit false

/-- Phase-I ignition (`0 → T_1`) + shifted Phase-II Bregman arrival (`T_1 → T_1 + τ_2`)
on the actual unshifted trajectory `traj`. -/
lemma two_phase_phase1_ignition_and_phase2_arrival
    {m : ℕ → ℕ} {L N C r_task : ℕ}
    (_hL : 1 ≤ L) (hN : 1 ≤ N) (hC : 2 ≤ C)
    (y_tr : Fin N → Fin C) (U : Matrix (Fin N) (Fin r_task) ℝ)
    (H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ)
    (A_0 : MultiStageOps m) (W_out_0 : Matrix (Fin (m L)) (Fin C) ℝ)
    (g_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C) ℝ → MultiStageOps m)
    (φ_ig : MultiStageOps m → ℝ)
    {η_hid η_out δ_ig C_ig B_p1 B_out1 G_p1_hid G_p1_out c_macro L_T1_cap
     μ_act δ_0 Λ_0 B_H2 L_H B_hid2 G_hid_cap c_U θ_leak ε_goal : ℝ}
    (hU : Uᵀ * U = 1)
    (hη_hid_nn : 0 ≤ η_hid) (hη_out_pos : 0 < η_out) (hη_out_1 : η_out ≤ 1)
    (hδig : 0 < δ_ig) (hGp1h : 0 ≤ G_p1_hid) (hGp1o : 0 ≤ G_p1_out)
    (hμ : 0 < μ_act) (hδ0 : 0 ≤ δ_0) (hΛ0 : 0 ≤ Λ_0)
    (hBH2 : 0 ≤ B_H2) (hBH2_act : B_H2 ≤ (1 / 4 : ℝ) * Real.sqrt μ_act)
    (hcU : 0 < c_U) (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1)
    (hε_goal : 0 < ε_goal) (hGhid_nn : 0 ≤ G_hid_cap)
    (hLH_nn : 0 ≤ L_H) (hBhid2_nn : 0 ≤ B_hid2) (hBH2_hid : L_H * B_hid2 ≤ B_H2)
    (hT1_hid : ((Nat.ceil ((C_ig - φ_ig A_0) / δ_ig) + 1 : ℕ) : ℝ) * G_p1_hid ≤ B_p1)
    (hT1_out : ((Nat.ceil ((C_ig - φ_ig A_0) / δ_ig) + 1 : ℕ) : ℝ) * G_p1_out ≤ B_out1)
    (hPhase1_ball :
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
    (hIgnite_P1 :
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
    multiStageFrobDist L (traj T_1).1 A_0 ≤ B_p1 ∧
    Real.sqrt (frobSq ((traj T_1).2 - W_out_0)) ≤ B_out1 ∧
    loss_t T_1 ≤ L_T1_cap ∧
    Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) ≤ B_out2_cap ∧
    c_macro ≤ multiStageFrobDist L (traj T_1).1 A_0 ∧
    (∀ v : Fin r_task → ℝ,
      μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * H_emp (traj T_1).1)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H_emp (traj T_1).1)ᵀ *ᵥ v)) ∧
    (∀ Z : Matrix (Fin N) (Fin C) ℝ,
      frobSq ((H_emp (traj T_1).1 - U * (Uᵀ * H_emp (traj T_1).1))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z) ∧
    (∀ G : Matrix (Fin (m L)) (Fin C) ℝ,
      frobSq (H_emp (traj T_1).1 * G) ≤ Λ_0 ^ 2 * frobSq G) ∧
    (Real.sqrt 2 * (L_H * (Real.sqrt (frobSq (traj T_1).2) +
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) + 1) * G_hid_cap) * η_hid ≤
      (η_out / 8) * c_act) ∧
    (2 * (L_H * (Real.sqrt (frobSq (traj T_1).2) +
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) + 1) * G_hid_cap) ^ 2 * η_hid ^ 2 ≤
      (η_out / 8) * c_act) ∧
    ∃ τ_2 : ℕ, τ_2 ≤ T_max2 ∧
      loss_t (T_1 + τ_2) ≤ ε_goal ∧
      (∀ s < τ_2, ε_goal < loss_t (T_1 + s)) ∧
      (∑ s ∈ Finset.range τ_2, η_out * frobSq (g_out (T_1 + s)) ≤ 4 * loss_t T_1) ∧
      multiStageFrobDist L (traj (T_1 + τ_2)).1 (traj T_1).1 ≤ B_hid2 ∧
      Real.sqrt (frobSq ((traj (T_1 + τ_2)).2 - (traj T_1).2)) ≤
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) ∧
      (∀ s ≤ τ_2, multiStageFrobDist L (traj (T_1 + s)).1 (traj T_1).1 ≤ B_hid2 ∧
        (gram (Uᵀ * H_emp (traj (T_1 + s)).1)ᵀ).PosDef ∧
        μ_eff ^ r_task ≤ (gram (Uᵀ * H_emp (traj (T_1 + s)).1)ᵀ).det) ∧
      (∀ s ≤ τ_2, Real.sqrt (frobSq (traj (T_1 + s)).2) ≤ Real.sqrt (frobSq (traj T_1).2) +
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1))) ∧
      (∀ s < τ_2, multiStageFrobDist L (traj (T_1 + (s + 1))).1 (traj (T_1 + s)).1 ≤ η_hid * G_hid_cap) ∧
      (∀ s < τ_2, c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
        Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw (traj (T_1 + s)).1 * (traj (T_1 + s)).2) i' c')) y_tr i c)) := by
  intro H_emp μ_eff c_act T_1 T_max2 B_out2_cap step_hid step traj loss_t g_out
  have hc_act_pos : 0 < c_act := by
    have h1 : 0 < (1 - θ_leak) ^ 2 := sq_pos_of_pos (sub_pos.mpr hθ1)
    have h2 : 0 < μ_eff := by dsimp [μ_eff]; positivity
    dsimp [c_act]
    positivity
  obtain ⟨hA_T1, hW_T1, hφ_T1⟩ := two_phase_phase1_macroscopic_ignition y_tr H_raw A_0 W_out_0 g_hid φ_ig
    hδig hGp1h hGp1o hT1_hid hT1_out hPhase1_ball
  obtain ⟨hMacro_T1, hL_T1_le, hCoerc_T1, hLeak_T1, hOp_T1⟩ :=
    hIgnite_P1 (traj T_1).1 (traj T_1).2 hA_T1 hW_T1 hφ_T1
  have hL_T1_nn : 0 ≤ loss_t T_1 := by
    have hC1 : 1 ≤ C := by omega
    let F_T1 : LogitSpace N C := fun i' c' => (H_raw (traj T_1).1 * (traj T_1).2) i' c'
    change 0 ≤ empiricalCELoss F_T1 y_tr
    unfold empiricalCELoss empiricalCELossFromProb
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
    have hp : 0 < logitProb F_T1 i (y_tr i) := logitProb_pos hC1 F_T1 i (y_tr i)
    have hle : logitProb F_T1 i (y_tr i) ≤ 1 :=
      (Finset.single_le_sum (fun c _ => (logitProb_pos hC1 F_T1 i c).le) (Finset.mem_univ (y_tr i))).trans_eq
        (logitProb_sum_one hC1 F_T1 i)
    exact neg_nonneg.mpr (Real.log_nonpos hp.le hle)
  have hWT1_norm : Real.sqrt (frobSq (traj T_1).2) ≤ Real.sqrt (frobSq W_out_0) + B_out1 := by
    have hsub : (traj T_1).2 = ((traj T_1).2 - W_out_0) + W_out_0 := by abel
    have htri := frob_add_le ((traj T_1).2 - W_out_0) W_out_0
    rw [← hsub] at htri
    linarith only [htri, hW_T1]
  have hBout2_mono : Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) ≤ B_out2_cap := by
    refine Real.sqrt_le_sqrt ?_
    have hdiv : 4 * loss_t T_1 / c_act ≤ 4 * L_T1_cap / c_act :=
      div_le_div_of_nonneg_right (by linarith only [hL_T1_le]) hc_act_pos.le
    have h4nn : 0 ≤ 4 * loss_t T_1 := by linarith only [hL_T1_nn]
    have hfac_nn : 0 ≤ 4 * L_T1_cap / c_act + 1 := by
      have : 0 ≤ 4 * L_T1_cap / c_act := div_nonneg (by linarith only [hL_T1_nn, hL_T1_le]) hc_act_pos.le
      linarith only [this]
    nlinarith only [hdiv, hL_T1_le, h4nn, hfac_nn]
  let Θ_ig := { A : MultiStageOps m // C_ig ≤ φ_ig A }
  let d_ig : Θ_ig → Θ_ig → ℝ := fun A₁ A₂ => multiStageFrobDist L A₁.1 A₂.1
  let H_raw_ig : Θ_ig → Matrix (Fin N) (Fin (m L)) ℝ := fun A => H_raw A.1
  let step_hid_ig : Θ_ig → Matrix (Fin (m L)) (Fin C) ℝ → Θ_ig := fun A W_m =>
    if h : C_ig ≤ φ_ig (step_hid A.1 W_m) then ⟨step_hid A.1 W_m, h⟩ else A
  let A_T1_ig : Θ_ig := ⟨(traj T_1).1, hφ_T1⟩
  have hStep_hid_p2_loc : ∀ A : Θ_ig, ∀ W_m : Matrix (Fin (m L)) (Fin C) ℝ,
      d_ig A A_T1_ig ≤ B_hid2 →
      Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq (traj T_1).2) +
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) →
      d_ig (step_hid_ig A W_m) A ≤ η_hid * G_hid_cap := fun A W_m hA hW => by
    have hA0 : multiStageFrobDist L A.1 A_0 ≤ B_p1 + B_hid2 :=
      (multiStageFrobDist_tri L A.1 (traj T_1).1 A_0).trans (by linarith only [hA, hA_T1])
    have hW0 : Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap := by
      linarith only [hW, hWT1_norm, hBout2_mono]
    obtain ⟨hcap, hφ_next⟩ := hStep_hid_P2 A.1 W_m hA0 hW0 A.2
    have hstep_eq : (step_hid_ig A W_m).1 = step_hid A.1 W_m := by
      dsimp only [step_hid_ig]
      split_ifs with h
      · rfl
      · exact absurd hφ_next h
    change multiStageFrobDist L (step_hid_ig A W_m).1 A.1 ≤ η_hid * G_hid_cap
    rw [hstep_eq]
    unfold multiStageFrobDist
    have hpt : ∀ ℓ ∈ Finset.range L,
        Real.sqrt (frobSq (step_hid A.1 W_m ℓ - A.1 ℓ)) = η_hid * Real.sqrt (frobSq (g_hid A.1 W_m ℓ)) :=
      fun ℓ _ => by
        have hsub : step_hid A.1 W_m ℓ - A.1 ℓ = (-η_hid) • g_hid A.1 W_m ℓ := by
          dsimp [step_hid]; ext i j; simp
        rw [hsub, frob_smul, abs_neg, abs_of_nonneg hη_hid_nn]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hcap hη_hid_nn
  have hSub_floor_p2_loc : ∀ A : Θ_ig, ∀ W_m : Matrix (Fin (m L)) (Fin C) ℝ,
      d_ig A A_T1_ig ≤ B_hid2 →
      Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq (traj T_1).2) +
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) →
      ε_goal < empiricalCELoss (fun i c => (H_raw_ig A * W_m) i c) y_tr →
      c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
        Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw_ig A * W_m) i' c')) y_tr i c) :=
    fun A W_m hA hW hL =>
      hSub_floor_P2 A.1 W_m
        ((multiStageFrobDist_tri L A.1 (traj T_1).1 A_0).trans (by linarith only [hA, hA_T1]))
        (by linarith only [hW, hWT1_norm, hBout2_mono]) hL
  have hLip_p2 : ∀ A₁ A₂ : Θ_ig,
      d_ig A₁ A_T1_ig ≤ B_hid2 →
      d_ig A₂ A_T1_ig ≤ B_hid2 →
      Real.sqrt (frobSq ((1 / Real.sqrt (N : ℝ)) • (H_raw_ig A₁ - H_raw_ig A₂))) ≤
        L_H * d_ig A₁ A₂ := fun A₁ A₂ h1 h2 =>
    hLip_H A₁.1 A₂.1
      ((multiStageFrobDist_tri L A₁.1 (traj T_1).1 A_0).trans (by linarith only [h1, hA_T1]))
      ((multiStageFrobDist_tri L A₂.1 (traj T_1).1 A_0).trans (by linarith only [h2, hA_T1]))
  have hdrift_p2 : (4 * loss_t T_1 / c_act + 1) * (η_hid * G_hid_cap) ≤ η_out * B_hid2 := by
    have hdiv : 4 * loss_t T_1 / c_act ≤ 4 * L_T1_cap / c_act :=
      div_le_div_of_nonneg_right (by linarith only [hL_T1_le]) hc_act_pos.le
    exact (mul_le_mul_of_nonneg_right (by linarith only [hdiv]) (mul_nonneg hη_hid_nn hGhid_nn)).trans hη_hid_drift
  have hlin_p2 :
      Real.sqrt 2 * (L_H * (Real.sqrt (frobSq (traj T_1).2) +
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) + 1) * G_hid_cap) * η_hid ≤
      (η_out / 8) * c_act := by
    have hfac : Real.sqrt (frobSq (traj T_1).2) +
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) + 1 ≤
        Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap + 1 := by
      linarith only [hWT1_norm, hBout2_mono]
    have h1 : L_H * (Real.sqrt (frobSq (traj T_1).2) +
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) + 1) * G_hid_cap ≤
        L_H * (Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap + 1) * G_hid_cap :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hLH_nn) hGhid_nn
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)) hη_hid_nn).trans hη_hid_lin
  have hquad_p2 :
      2 * (L_H * (Real.sqrt (frobSq (traj T_1).2) +
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) + 1) * G_hid_cap) ^ 2 * η_hid ^ 2 ≤
      (η_out / 8) * c_act := by
    have hfac : Real.sqrt (frobSq (traj T_1).2) +
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) + 1 ≤
        Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap + 1 := by
      linarith only [hWT1_norm, hBout2_mono]
    have hnn1 : 0 ≤ L_H * (Real.sqrt (frobSq (traj T_1).2) +
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) + 1) * G_hid_cap := by
      have hs1 : 0 ≤ Real.sqrt (frobSq (traj T_1).2) := Real.sqrt_nonneg _
      have hs2 : 0 ≤ Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) := Real.sqrt_nonneg _
      exact mul_nonneg (mul_nonneg hLH_nn (by linarith only [hs1, hs2])) hGhid_nn
    have h1 : L_H * (Real.sqrt (frobSq (traj T_1).2) +
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) + 1) * G_hid_cap ≤
        L_H * (Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap + 1) * G_hid_cap :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hLH_nn) hGhid_nn
    have hsq := pow_le_pow_left₀ hnn1 h1 2
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (sq_nonneg η_hid)).trans hη_hid_quad
  have hDisch := bregman_empirical_ce_trajectory_discharge hN hC y_tr U H_raw_ig
    d_ig (fun A B => multiStageFrobDist_nn L A.1 B.1) (fun A => multiStageFrobDist_self L A.1)
    (fun A B C => multiStageFrobDist_tri L A.1 B.1 C.1) step_hid_ig A_T1_ig (traj T_1).2
    hU hμ hδ0 hΛ0 hBH2 hBH2_act hcU hθ0 hθ1 hε_goal hGhid_nn
    hCoerc_T1 hLeak_T1 hOp_T1 hLeakCap hLH_nn hBhid2_nn hBH2_hid
    hLip_p2 hStep_hid_p2_loc hSub_floor_p2_loc hη_out_pos hη_out_1 hη_out_curv hη_out_W
    hη_hid_nn hdrift_p2 hlin_p2 hquad_p2
  obtain ⟨_, τ_2, hτ2_le, hτ2_loss, hτ2_pre, hτ2_en, hτ2_hid, hτ2_out, hτ2_all, _⟩ := hDisch
  let step2_ig : Θ_ig × Matrix (Fin (m L)) (Fin C) ℝ → Θ_ig × Matrix (Fin (m L)) (Fin C) ℝ := fun p =>
    let R_raw : Matrix (Fin N) (Fin C) ℝ :=
      Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw p.1.1 * p.2) i' c')) y_tr i c
    (step_hid_ig p.1 p.2, p.2 - η_out • ((H_raw p.1.1)ᵀ * R_raw))
  let traj2 : ℕ → Θ_ig × Matrix (Fin (m L)) (Fin C) ℝ :=
    fun s => Nat.rec (A_T1_ig, (traj T_1).2) (fun _ p => step2_ig p) s
  let g_out2 : ℕ → Matrix (Fin (m L)) (Fin C) ℝ := fun s =>
    (H_raw (traj2 s).1.1)ᵀ *
      Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw (traj2 s).1.1 * (traj2 s).2) i' c')) y_tr i c
  have hW_traj2_le : ∀ s : ℕ, s ≤ τ_2 →
      Real.sqrt (frobSq (traj2 s).2) ≤ Real.sqrt (frobSq (traj T_1).2) +
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) := fun s hs => by
    have hsum_en_s : ∑ u ∈ Finset.range s, η_out * frobSq (g_out2 u) ≤ 4 * loss_t T_1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs) fun u _ _ =>
        mul_nonneg hη_out_pos.le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hτ2_en
    have hdisp_W : Real.sqrt (frobSq ((traj2 s).2 - (traj T_1).2)) ≤
        Real.sqrt ((4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1)) := by
      have htele : (traj2 s).2 - (traj T_1).2 = ∑ u ∈ Finset.range s, (-η_out) • g_out2 u := by
        clear hsum_en_s hs
        induction s with
        | zero => simp [traj2]
        | succ k ihk =>
          rw [Finset.sum_range_succ, ← ihk]
          have hstep_k : (traj2 (k + 1)).2 = (traj2 k).2 - η_out • g_out2 k := rfl
          rw [hstep_k]; ext j c; simp; ring
      have hfrob_sum : ∀ (S : Finset ℕ) (M : ℕ → Matrix (Fin (m L)) (Fin C) ℝ),
          Real.sqrt (frobSq (∑ u ∈ S, M u)) ≤ ∑ u ∈ S, Real.sqrt (frobSq (M u)) := fun S M => by
        induction S using Finset.induction_on with
        | empty =>
          have hz : frobSq (0 : Matrix (Fin (m L)) (Fin C) ℝ) = 0 := by unfold frobSq; simp
          simp [hz]
        | insert a S ha ihS =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (frob_add_le (M a) (∑ u ∈ S, M u)).trans (by linarith only [ihS])
      have h1 : Real.sqrt (frobSq ((traj2 s).2 - (traj T_1).2)) ≤
          ∑ u ∈ Finset.range s, η_out * Real.sqrt (frobSq (g_out2 u)) := by
        rw [htele]
        refine (hfrob_sum (Finset.range s) (fun u => (-η_out) • g_out2 u)).trans_eq ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [frob_smul, abs_neg, abs_of_nonneg hη_out_pos.le]
      have hcs : (∑ u ∈ Finset.range s, η_out * Real.sqrt (frobSq (g_out2 u))) ^ 2 ≤
          (s : ℝ) * ∑ u ∈ Finset.range s, (η_out * Real.sqrt (frobSq (g_out2 u))) ^ 2 := by
        simpa [Finset.card_range] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range s)
          (fun _ => (1 : ℝ)) (fun u => η_out * Real.sqrt (frobSq (g_out2 u)))
      have hsum_sq : ∑ u ∈ Finset.range s, (η_out * Real.sqrt (frobSq (g_out2 u))) ^ 2 =
          η_out * ∑ u ∈ Finset.range s, η_out * frobSq (g_out2 u) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hnn_u : 0 ≤ frobSq (g_out2 u) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [mul_pow, Real.sq_sqrt hnn_u]; ring
      rw [hsum_sq] at hcs
      by_cases hlt : s < τ_2
      · have hcard_lt : (s : ℝ) * η_out ≤ 4 * loss_t T_1 / c_act + 1 := by
          have hs_le_ceil : (s : ℝ) ≤ (Nat.ceil (4 * loss_t T_1 / (η_out * c_act)) : ℝ) := by
            have hlt_succ : s < Nat.ceil (4 * loss_t T_1 / (η_out * c_act)) + 1 := lt_of_lt_of_le hlt hτ2_le
            exact_mod_cast Nat.le_of_lt_succ hlt_succ
          have hceil_lt : (Nat.ceil (4 * loss_t T_1 / (η_out * c_act)) : ℝ) <
              4 * loss_t T_1 / (η_out * c_act) + 1 :=
            Nat.ceil_lt_add_one (div_nonneg (by linarith only [hL_T1_nn]) (mul_pos hη_out_pos hc_act_pos).le)
          have hmul : (s : ℝ) * η_out ≤ (4 * loss_t T_1 / (η_out * c_act) + 1) * η_out :=
            mul_le_mul_of_nonneg_right (hs_le_ceil.trans hceil_lt.le) hη_out_pos.le
          have hrw : (4 * loss_t T_1 / (η_out * c_act) + 1) * η_out = 4 * loss_t T_1 / c_act + η_out := by
            field_simp [hη_out_pos.ne', hc_act_pos.ne']
          linarith only [hmul, hrw, hη_out_1]
        have hsq_le : (∑ u ∈ Finset.range s, η_out * Real.sqrt (frobSq (g_out2 u))) ^ 2 ≤
            (4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1) := by
          calc (∑ u ∈ Finset.range s, η_out * Real.sqrt (frobSq (g_out2 u))) ^ 2
              ≤ ((s : ℝ) * η_out) * ∑ u ∈ Finset.range s, η_out * frobSq (g_out2 u) := by linarith only [hcs]
            _ ≤ (4 * loss_t T_1 / c_act + 1) * (4 * loss_t T_1) :=
                mul_le_mul hcard_lt hsum_en_s
                  (Finset.sum_nonneg fun u _ => mul_nonneg hη_out_pos.le
                    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
                  (by have : 0 ≤ 4 * loss_t T_1 / c_act := div_nonneg (by linarith only [hL_T1_nn]) hc_act_pos.le
                      linarith only [this])
        exact h1.trans (Real.le_sqrt_of_sq_le hsq_le)
      · have heq : s = τ_2 := by omega
        subst heq; exact hτ2_out
    have hsub : (traj2 s).2 = ((traj2 s).2 - (traj T_1).2) + (traj T_1).2 := by abel
    have htri := frob_add_le ((traj2 s).2 - (traj T_1).2) (traj T_1).2
    rw [← hsub] at htri
    linarith only [htri, hdisp_W]
  have htraj_shift : ∀ s : ℕ, s ≤ τ_2 →
      (traj (T_1 + s)).1 = (traj2 s).1.1 ∧ (traj (T_1 + s)).2 = (traj2 s).2 := by
    intro s
    induction s with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ s ih =>
      intro hs1
      obtain ⟨hA_eq, hW_eq⟩ := ih (Nat.le_of_succ_le hs1)
      have hball_s : d_ig (traj2 s).1 A_T1_ig ≤ B_hid2 := (hτ2_all s (Nat.le_of_succ_le hs1)).1
      have hA0_s : multiStageFrobDist L (traj2 s).1.1 A_0 ≤ B_p1 + B_hid2 :=
        (multiStageFrobDist_tri L (traj2 s).1.1 (traj T_1).1 A_0).trans (by linarith only [hball_s, hA_T1])
      have hW0_s : Real.sqrt (frobSq (traj2 s).2) ≤ Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap := by
        linarith only [hW_traj2_le s (Nat.le_of_succ_le hs1), hWT1_norm, hBout2_mono]
      have hφ_next : C_ig ≤ φ_ig (step_hid (traj2 s).1.1 (traj2 s).2) :=
        (hStep_hid_P2 (traj2 s).1.1 (traj2 s).2 hA0_s hW0_s (traj2 s).1.2).2
      constructor
      · change step_hid (traj (T_1 + s)).1 (traj (T_1 + s)).2 = (step_hid_ig (traj2 s).1 (traj2 s).2).1
        rw [hA_eq, hW_eq]; dsimp only [step_hid_ig]; split_ifs; rfl
      · change (traj (T_1 + s)).2 - η_out • ((H_raw (traj (T_1 + s)).1)ᵀ *
            Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw (traj (T_1 + s)).1 * (traj (T_1 + s)).2) i' c')) y_tr i c) =
          (traj2 s).2 - η_out • ((H_raw (traj2 s).1.1)ᵀ *
            Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw (traj2 s).1.1 * (traj2 s).2) i' c')) y_tr i c)
        rw [hA_eq, hW_eq]
  have hτ2_le_cap : τ_2 ≤ T_max2 := by
    have hceil_mono : Nat.ceil (4 * loss_t T_1 / (η_out * c_act)) ≤
        Nat.ceil (4 * L_T1_cap / (η_out * c_act)) :=
      Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith only [hL_T1_le]) (mul_pos hη_out_pos hc_act_pos).le)
    exact le_trans hτ2_le (Nat.add_le_add_right hceil_mono 1)
  refine ⟨hc_act_pos, hA_T1, hW_T1, hL_T1_le, hBout2_mono, hMacro_T1, hCoerc_T1, hLeak_T1, hOp_T1,
    hlin_p2, hquad_p2, τ_2, hτ2_le_cap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsh := htraj_shift τ_2 le_rfl; simpa only [loss_t, hsh.1, hsh.2] using hτ2_loss
  · intro s hs; have hsh := htraj_shift s hs.le; simpa only [loss_t, hsh.1, hsh.2] using hτ2_pre s hs
  · have hsum_eq : ∑ s ∈ Finset.range τ_2, η_out * frobSq (g_out (T_1 + s)) =
        ∑ s ∈ Finset.range τ_2, η_out * frobSq (g_out2 s) :=
      Finset.sum_congr rfl fun s hs => by
        have hsh := htraj_shift s (Finset.mem_range.mp hs).le
        simp only [g_out, g_out2, hsh.1, hsh.2]
    rw [hsum_eq]; exact hτ2_en
  · have hsh := htraj_shift τ_2 le_rfl; simpa only [d_ig, A_T1_ig, hsh.1] using hτ2_hid
  · have hsh := htraj_shift τ_2 le_rfl; simpa only [hsh.2] using hτ2_out
  · intro s hs; have hsh := htraj_shift s hs
    refine ⟨?_, ?_, ?_⟩
    · rw [hsh.1]; exact (hτ2_all s hs).1
    · rw [hsh.1]; exact (hτ2_all s hs).2.1
    · rw [hsh.1]; exact (hτ2_all s hs).2.2.1
  · intro s hs; have hsh := htraj_shift s hs; rw [hsh.2]; exact hW_traj2_le s hs
  · intro s hs
    have hsh := htraj_shift s hs.le
    have hsh_next := htraj_shift (s + 1) hs
    have h1 : d_ig (traj2 s).1 A_T1_ig ≤ B_hid2 := (hτ2_all s hs.le).1
    have h2 := hW_traj2_le s hs.le
    have hloc := hStep_hid_p2_loc (traj2 s).1 (traj2 s).2 h1 h2
    change multiStageFrobDist L (traj (T_1 + (s + 1))).1 (traj (T_1 + s)).1 ≤ η_hid * G_hid_cap
    rw [hsh.1, hsh_next.1]
    exact hloc
  · intro s hs
    have hsh := htraj_shift s hs.le
    have h1 : d_ig (traj2 s).1 A_T1_ig ≤ B_hid2 := (hτ2_all s hs.le).1
    have h2 := hW_traj2_le s hs.le
    have h3 : ε_goal < empiricalCELoss (fun i c => (H_raw_ig (traj2 s).1 * (traj2 s).2) i c) y_tr :=
      hτ2_pre s hs
    simpa only [H_raw_ig, hsh.1, hsh.2] using hSub_floor_p2_loc (traj2 s).1 (traj2 s).2 h1 h2 h3

end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
