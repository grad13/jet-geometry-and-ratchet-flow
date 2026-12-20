module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
public import Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
public import Paper.Chapters.AppA_SupportingLemmas.BlockBorelSchurCoercivity
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BregmanCELoewnerCone

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseDischargeLemmas`

Multi-stage Frobenius distance (`MultiStageOps`, `multiStageFrobDist`) and modular proof helpers
for `two_phase_general_nc_bregman_discharge`:
1. `two_phase_phase1_macroscopic_ignition`: Phase-I induction (`0 → T_1`) reaching `C_ig ≤ φ_ig`.
2. `two_phase_phase2_step_A6_and_coupled_descent`: Per-step live Lemma A.6(2)
   (`active_laplacian_shell_underparam_descent`) + coupled 1-step Phase-II Bregman descent.
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix Classical RealInnerProductSpace
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobInner)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (frob_smul frob_add_le active_shell_coercivity_stable_on_ball)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (logitProb_pos logitProb_sum_one baseResidual_normSq_le_two_div)
open Paper.Chapters.AppA_SupportingLemmas.BlockBorelSchurCoercivity
  (active_laplacian_shell_underparam_descent)

noncomputable section
set_option autoImplicit false

/-- Heterogeneous-width multi-stage affine operator family `A ℓ : ℝ^{m(ℓ+1) × m(ℓ)}`. -/
abbrev MultiStageOps (m : ℕ → ℕ) := ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ

/-- Sum of per-layer Frobenius distances across stages `0, …, L - 1`. -/
def multiStageFrobDist {m : ℕ → ℕ} (L : ℕ) (A B : MultiStageOps m) : ℝ :=
  ∑ ℓ ∈ Finset.range L, Real.sqrt (frobSq (A ℓ - B ℓ))

lemma multiStageFrobDist_nn {m : ℕ → ℕ} (L : ℕ) (A B : MultiStageOps m) :
    0 ≤ multiStageFrobDist L A B :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma multiStageFrobDist_self {m : ℕ → ℕ} (L : ℕ) (A : MultiStageOps m) :
    multiStageFrobDist L A A = 0 := by
  unfold multiStageFrobDist
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  rw [sub_self]
  have hz : frobSq (0 : Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ) = 0 := by
    unfold frobSq
    simp
  rw [hz, Real.sqrt_zero]

lemma multiStageFrobDist_tri {m : ℕ → ℕ} (L : ℕ) (A B C : MultiStageOps m) :
    multiStageFrobDist L A C ≤ multiStageFrobDist L A B + multiStageFrobDist L B C := by
  unfold multiStageFrobDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hsub : A ℓ - C ℓ = (A ℓ - B ℓ) + (B ℓ - C ℓ) := by abel
  rw [hsub]
  exact frob_add_le (A ℓ - B ℓ) (B ℓ - C ℓ)

lemma multiStageFrobDist_layer_le {m : ℕ → ℕ} (L : ℕ) (A B : MultiStageOps m)
    {ℓ : ℕ} (hℓ : ℓ < L) :
    Real.sqrt (frobSq (A ℓ - B ℓ)) ≤ multiStageFrobDist L A B := by
  unfold multiStageFrobDist
  exact Finset.single_le_sum (f := fun j => Real.sqrt (frobSq (A j - B j)))
    (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr hℓ)


/-- Phase-I macroscopic ignition induction (`0 → T_1`) on the ball `(B_p1, B_out1)`:
reaches `C_ig ≤ φ_ig (traj T_1).1` at `T_1 := Nat.ceil ((C_ig - φ_ig A_0) / δ_ig) + 1`. -/
lemma two_phase_phase1_macroscopic_ignition
    {m : ℕ → ℕ} {L N C : ℕ}
    (y_tr : Fin N → Fin C)
    (H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ)
    (A_0 : MultiStageOps m) (W_out_0 : Matrix (Fin (m L)) (Fin C) ℝ)
    (g_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C) ℝ → MultiStageOps m)
    (φ_ig : MultiStageOps m → ℝ)
    {η_hid η_out δ_ig C_ig B_p1 B_out1 G_p1_hid G_p1_out : ℝ}
    (hδig : 0 < δ_ig) (hGp1h : 0 ≤ G_p1_hid) (hGp1o : 0 ≤ G_p1_out)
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
        Real.sqrt (frobSq (W_next - W_m)) ≤ G_p1_out) :
    let T_1 := Nat.ceil ((C_ig - φ_ig A_0) / δ_ig) + 1
    let step_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C) ℝ → MultiStageOps m :=
      fun A W_m ℓ => A ℓ - η_hid • g_hid A W_m ℓ
    let step : MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ →
        MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ := fun p =>
      let R_raw : Matrix (Fin N) (Fin C) ℝ :=
        Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw p.1 * p.2) i' c')) y_tr i c
      (step_hid p.1 p.2, p.2 - η_out • ((H_raw p.1)ᵀ * R_raw))
    let traj : ℕ → MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ :=
      fun t => Nat.rec (A_0, W_out_0) (fun _ p => step p) t
    multiStageFrobDist L (traj T_1).1 A_0 ≤ B_p1 ∧
    Real.sqrt (frobSq ((traj T_1).2 - W_out_0)) ≤ B_out1 ∧
    C_ig ≤ φ_ig (traj T_1).1 := by
  intro T_1 step_hid step traj
  have hP1_ind : ∀ t : ℕ, t ≤ T_1 →
      multiStageFrobDist L (traj t).1 A_0 ≤ (t : ℝ) * G_p1_hid ∧
      Real.sqrt (frobSq ((traj t).2 - W_out_0)) ≤ (t : ℝ) * G_p1_out ∧
      min C_ig (φ_ig A_0 + (t : ℝ) * δ_ig) ≤ φ_ig (traj t).1 := by
    intro t
    induction t with
    | zero =>
      intro _
      have hzW : Real.sqrt (frobSq (W_out_0 - W_out_0)) = 0 := by
        rw [sub_self]
        have hz : frobSq (0 : Matrix (Fin (m L)) (Fin C) ℝ) = 0 := by unfold frobSq; simp
        rw [hz, Real.sqrt_zero]
      refine ⟨by simp [traj, multiStageFrobDist_self], ?_, by simp [traj]⟩
      simpa [traj] using hzW.le
    | succ t ih =>
      intro ht1
      obtain ⟨hAt, hWt, hφt⟩ := ih (Nat.le_of_succ_le ht1)
      have ht_le_T1 : (t : ℝ) ≤ (T_1 : ℝ) := by exact_mod_cast (Nat.le_of_succ_le ht1)
      have hA_in : multiStageFrobDist L (traj t).1 A_0 ≤ B_p1 :=
        hAt.trans ((mul_le_mul_of_nonneg_right ht_le_T1 hGp1h).trans hT1_hid)
      have hW_in : Real.sqrt (frobSq ((traj t).2 - W_out_0)) ≤ B_out1 :=
        hWt.trans ((mul_le_mul_of_nonneg_right ht_le_T1 hGp1o).trans hT1_out)
      obtain ⟨hstep_φ_lt, hstep_φ_ge, hstep_A, hstep_W⟩ := hPhase1_ball (traj t).1 (traj t).2 hA_in hW_in
      refine ⟨?_, ?_, ?_⟩
      · have htri := multiStageFrobDist_tri L (traj (t + 1)).1 (traj t).1 A_0
        have hstep_A' : multiStageFrobDist L (traj (t + 1)).1 (traj t).1 ≤ G_p1_hid := hstep_A
        push_cast
        linarith only [htri, hstep_A', hAt]
      · have hsub : (traj (t + 1)).2 - W_out_0 = ((traj (t + 1)).2 - (traj t).2) + ((traj t).2 - W_out_0) := by abel
        have htri := frob_add_le ((traj (t + 1)).2 - (traj t).2) ((traj t).2 - W_out_0)
        rw [← hsub] at htri
        have hstep_W' : Real.sqrt (frobSq ((traj (t + 1)).2 - (traj t).2)) ≤ G_p1_out := hstep_W
        push_cast
        linarith only [htri, hstep_W', hWt]
      · by_cases hlt : φ_ig (traj t).1 < C_ig
        · rcases hstep_φ_lt hlt with hge | hinc
          · exact (min_le_left _ _).trans hge
          · have hφ_lin : φ_ig A_0 + (t : ℝ) * δ_ig ≤ φ_ig (traj t).1 := by
              rcases le_total C_ig (φ_ig A_0 + (t : ℝ) * δ_ig) with hmin | hmin
              · rw [min_eq_left hmin] at hφt
                linarith only [hφt, hlt]
              · rwa [min_eq_right hmin] at hφt
            have hnext : φ_ig A_0 + ((t + 1 : ℕ) : ℝ) * δ_ig ≤ φ_ig (traj (t + 1)).1 := by
              push_cast
              linarith only [hφ_lin, hinc]
            exact (min_le_right _ _).trans hnext
        · push Not at hlt
          exact (min_le_left _ _).trans (hstep_φ_ge hlt)
  obtain ⟨hA_T1_raw, hW_T1_raw, hφ_T1_raw⟩ := hP1_ind T_1 le_rfl
  refine ⟨hA_T1_raw.trans hT1_hid, hW_T1_raw.trans hT1_out, ?_⟩
  have hceil : (C_ig - φ_ig A_0) / δ_ig ≤ (T_1 : ℝ) := by
    dsimp [T_1]
    have h1 : (C_ig - φ_ig A_0) / δ_ig ≤ (Nat.ceil ((C_ig - φ_ig A_0) / δ_ig) : ℝ) := Nat.le_ceil _
    push_cast
    linarith only [h1]
  have hmul : C_ig - φ_ig A_0 ≤ (T_1 : ℝ) * δ_ig := (div_le_iff₀ hδig).mp hceil
  have hmin_eq : min C_ig (φ_ig A_0 + (T_1 : ℝ) * δ_ig) = C_ig := min_eq_left (by linarith only [hmul])
  rwa [hmin_eq] at hφ_T1_raw

/-- Per-step live Lemma A.6(2) (`active_laplacian_shell_underparam_descent`) and coupled
1-step Phase-II Bregman descent for a single update `(H_raw_cur, W_cur) ↦ (H_raw_nxt, W_cur - η_out • g_cur)`. -/
lemma two_phase_phase2_step_A6_and_coupled_descent
    {N C m_L r_task : ℕ} (hN : 1 ≤ N) (hC : 2 ≤ C)
    (y_tr : Fin N → Fin C) (U : Matrix (Fin N) (Fin r_task) ℝ)
    (H_raw_cur H_raw_nxt : Matrix (Fin N) (Fin m_L) ℝ)
    (W_cur : Matrix (Fin m_L) (Fin C) ℝ)
    {η_hid η_out μ_act δ_0 Λ_0 B_H2 L_H G_hid_cap c_U θ_leak W_cap : ℝ}
    (hU : Uᵀ * U = 1) (hη_hid_nn : 0 ≤ η_hid) (hη_out_pos : 0 < η_out)
    (hμ : 0 < μ_act) (hΛ0 : 0 ≤ Λ_0) (hBH2 : 0 ≤ B_H2)
    (hcU : 0 < c_U) (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1)
    (hGhid_nn : 0 ≤ G_hid_cap) (hLH_nn : 0 ≤ L_H)
    (hLeakCap : (δ_0 + B_H2) ^ 2 * 2 ≤ θ_leak ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U))
    (hη_out_curv : η_out * 2 * (Λ_0 + B_H2) ^ 2 ≤ 1 / 2)
    (hη_out_W : η_out * (Λ_0 + B_H2) * Real.sqrt 2 ≤ 1)
    (hStab_coerc : ∀ v : Fin r_task → ℝ,
      ((9 / 16 : ℝ) * μ_act) * (v ⬝ᵥ v) ≤
        ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw_cur))ᵀ *ᵥ v) ⬝ᵥ
          ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw_cur))ᵀ *ᵥ v))
    (hStab_leak : ∀ Z : Matrix (Fin N) (Fin C) ℝ,
      frobSq ((((1 / Real.sqrt (N : ℝ)) • H_raw_cur) -
        U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw_cur)))ᵀ * Z) ≤ (δ_0 + B_H2) ^ 2 * frobSq Z)
    (hStab_op : ∀ G : Matrix (Fin m_L) (Fin C) ℝ,
      frobSq (((1 / Real.sqrt (N : ℝ)) • H_raw_cur) * G) ≤ (Λ_0 + B_H2) ^ 2 * frobSq G)
    (hcU_cur : c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
      Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw_cur * W_cur) i' c')) y_tr i c))
    (hW_cur_le : Real.sqrt (frobSq W_cur) ≤ W_cap)
    (hΔH_step : Real.sqrt (frobSq ((1 / Real.sqrt (N : ℝ)) • H_raw_nxt - (1 / Real.sqrt (N : ℝ)) • H_raw_cur)) ≤
      L_H * (η_hid * G_hid_cap))
    (hlin_p2 :
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      Real.sqrt 2 * (L_H * (W_cap + 1) * G_hid_cap) * η_hid ≤ (η_out / 8) * c_act)
    (hquad_p2 :
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      2 * (L_H * (W_cap + 1) * G_hid_cap) ^ 2 * η_hid ^ 2 ≤ (η_out / 8) * c_act) :
    let H_emp_cur : Matrix (Fin N) (Fin m_L) ℝ := (1 / Real.sqrt (N : ℝ)) • H_raw_cur
    let μ_eff := (9 / 16 : ℝ) * μ_act
    let c_act := (1 - θ_leak) ^ 2 * μ_eff * c_U
    let g_cur : Matrix (Fin m_L) (Fin C) ℝ :=
      H_raw_curᵀ * Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw_cur * W_cur) i' c')) y_tr i c
    let W_next : Matrix (Fin m_L) (Fin C) ℝ := W_cur - η_out • g_cur
    let loss_cur : ℝ := empiricalCELoss (fun i c => (H_raw_cur * W_cur) i c) y_tr
    c_act ≤ frobSq g_cur ∧
    empiricalCELoss (fun i c => (H_raw_cur * W_next) i c) y_tr ≤ loss_cur - (η_out / 2) * c_act ∧
    empiricalCELoss (fun i c => (H_raw_nxt * W_next) i c) y_tr ≤ loss_cur - (η_out / 4) * c_act ∧
    (m_L < N → (H_emp_cur * H_emp_curᵀ).det = 0 ∧
      ∃ w : Fin N → ℝ, w ≠ 0 ∧ (H_emp_cur * H_emp_curᵀ) *ᵥ w = 0) := by
  intro H_emp_cur μ_eff c_act g_cur W_next loss_cur
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hμ_eff_pos : 0 < μ_eff := by dsimp [μ_eff]; positivity
  let R_emp_cur : Matrix (Fin N) (Fin C) ℝ :=
    Matrix.of fun i c => Real.sqrt (N : ℝ) *
      baseResidual (logitProb (fun i' c' => (H_raw_cur * W_cur) i' c')) y_tr i c
  have hHT_R : H_emp_curᵀ * R_emp_cur = g_cur := by
    ext j c
    simp only [H_emp_cur, R_emp_cur, g_cur, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hsqN]
  have hPyth := Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity.active_laplacian_pythagorean_energy_floor
    U R_emp_cur hU
  have hRes_le2 : frobSq R_emp_cur ≤ 2 := by
    have hC1 : 1 ≤ C := by omega
    have h2 := baseResidual_normSq_le_two_div hN hC
      (logitProb (fun i' c' => (H_raw_cur * W_cur) i' c')) y_tr
      (fun i c => (logitProb_pos hC1 _ i c).le) (logitProb_sum_one hC1 _)
    have hnorm_eq : frobSq R_emp_cur = (N : ℝ) * baseNormSq
        (baseResidual (logitProb (fun i' c' => (H_raw_cur * W_cur) i' c')) y_tr) := by
      unfold frobSq baseNormSq R_emp_cur
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Matrix.of_apply, mul_pow, Real.sq_sqrt hN_pos.le]
    rw [hnorm_eq]
    exact (mul_le_mul_of_nonneg_left h2 hN_pos.le).trans_eq (by field_simp [hN_pos.ne'])
  have hTail_le2 : frobSq (R_emp_cur - U * (Uᵀ * R_emp_cur)) ≤ 2 := by
    have hnn : 0 ≤ frobSq (Uᵀ * R_emp_cur) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hPyth.1, hRes_le2, hnn]
  have hGap_t : frobSq (R_emp_cur - U * (Uᵀ * R_emp_cur)) < frobSq R_emp_cur := by
    linarith only [hPyth.1, hcU_cur, hcU]
  have hLeakCap_t : (δ_0 + B_H2) ^ 2 * frobSq (R_emp_cur - U * (Uᵀ * R_emp_cur)) ≤
      θ_leak ^ 2 * (μ_eff * (frobSq R_emp_cur - frobSq (R_emp_cur - U * (Uᵀ * R_emp_cur)))) := by
    have h1 : (δ_0 + B_H2) ^ 2 * frobSq (R_emp_cur - U * (Uᵀ * R_emp_cur)) ≤ (δ_0 + B_H2) ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hTail_le2 (sq_nonneg _)
    have h2 : θ_leak ^ 2 * (μ_eff * c_U) ≤
        θ_leak ^ 2 * (μ_eff * (frobSq R_emp_cur - frobSq (R_emp_cur - U * (Uᵀ * R_emp_cur)))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hμ_eff_pos.le) (sq_nonneg _)
      linarith only [hPyth.1, hcU_cur]
    exact h1.trans (hLeakCap.trans h2)
  have hBreg_step :
      empiricalCELoss (fun i c => (H_raw_cur * W_next) i c) y_tr ≤
        loss_cur - η_out * frobInner R_emp_cur (H_emp_cur * (H_emp_curᵀ * R_emp_cur)) +
          (2 / 2 : ℝ) * η_out ^ 2 * frobSq (H_emp_cur * (H_emp_curᵀ * R_emp_cur)) := by
    let B_ce := empiricalCEBregmanLoss hN hC y_tr
    let F_cur : Fin N × Fin C → ℝ := fun ic => (H_emp_cur * W_cur) ic.1 ic.2
    let U_del : Fin N × Fin C → ℝ := fun ic => ((-η_out) • (H_emp_cur * (H_emp_curᵀ * R_emp_cur))) ic.1 ic.2
    have hq := B_ce.bregman_quad_upper F_cur U_del
    have hcur : B_ce.loss F_cur = loss_cur := by
      dsimp [B_ce, empiricalCEBregmanLoss, F_cur, loss_cur, H_emp_cur]
      congr 1; ext i c
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; field_simp [hsqN]
    have hnxt : B_ce.loss (F_cur + U_del) = empiricalCELoss (fun i c => (H_raw_cur * W_next) i c) y_tr := by
      dsimp [B_ce, empiricalCEBregmanLoss]
      congr 1; ext i c
      change Real.sqrt (N : ℝ) * ((H_emp_cur * W_cur) i c +
        ((-η_out) • (H_emp_cur * (H_emp_curᵀ * R_emp_cur))) i c) = _
      rw [hHT_R]
      have hlin : (H_emp_cur * W_next) i c = (H_emp_cur * W_cur) i c + ((-η_out) • (H_emp_cur * g_cur)) i c := by
        simp only [W_next, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [← hlin]; dsimp [H_emp_cur]
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; field_simp [hsqN]
    have hlin_in : dotProduct (B_ce.grad F_cur) U_del =
        -η_out * frobInner R_emp_cur (H_emp_cur * (H_emp_curᵀ * R_emp_cur)) := by
      dsimp [B_ce, empiricalCEBregmanLoss, F_cur, U_del]
      unfold dotProduct frobInner
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hsc : ∀ i' c', Real.sqrt (N : ℝ) * (H_emp_cur * W_cur) i' c' = (H_raw_cur * W_cur) i' c' := fun i' c' => by
        dsimp [H_emp_cur]; rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; field_simp [hsqN]
      simp_rw [hsc]; simp only [R_emp_cur, Matrix.of_apply]; ring
    have hquad_in : dotProduct U_del U_del = η_out ^ 2 * frobSq (H_emp_cur * (H_emp_curᵀ * R_emp_cur)) := by
      dsimp [U_del]; unfold dotProduct frobSq
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hcur, hnxt, hlin_in, hquad_in] at hq
    have hLs : B_ce.L_smooth = 2 := rfl
    rw [hLs] at hq
    linarith only [hq]
  obtain ⟨_, hA6_g, hA6_drop, hA6_ntk⟩ := active_laplacian_shell_underparam_descent U
    H_emp_cur R_emp_cur hU hμ_eff_pos hGap_t hθ0 hθ1
    hStab_coerc hStab_leak hLeakCap_t hStab_op (by norm_num) hη_out_pos
    (by linarith only [hη_out_curv]) le_rfl le_rfl hBreg_step
  have hc_le : c_act ≤ (1 - θ_leak) ^ 2 * μ_eff * (frobSq R_emp_cur - frobSq (R_emp_cur - U * (Uᵀ * R_emp_cur))) := by
    change (1 - θ_leak) ^ 2 * μ_eff * c_U ≤ _
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hμ_eff_pos.le)
    linarith only [hPyth.1, hcU_cur]
  have hdrop_le : (η_out / 2) * c_act ≤
      (η_out / 2) * ((1 - θ_leak) ^ 2 * μ_eff * (frobSq R_emp_cur - frobSq (R_emp_cur - U * (Uᵀ * R_emp_cur)))) :=
    mul_le_mul_of_nonneg_left hc_le (by positivity)
  rw [hHT_R] at hA6_g
  have hCoupled_drop : empiricalCELoss (fun i c => (H_raw_nxt * W_next) i c) y_tr ≤ loss_cur - (η_out / 4) * c_act := by
    let B_ce := empiricalCEBregmanLoss hN hC y_tr
    let H_emp_nxt : Matrix (Fin N) (Fin m_L) ℝ := (1 / Real.sqrt (N : ℝ)) • H_raw_nxt
    let F_mid : Fin N × Fin C → ℝ := fun ic => (H_emp_cur * W_next) ic.1 ic.2
    let ΔH_step : Matrix (Fin N) (Fin m_L) ℝ := H_emp_nxt - H_emp_cur
    let ΔF : Fin N × Fin C → ℝ := fun ic => (ΔH_step * W_next) ic.1 ic.2
    have hq := B_ce.bregman_quad_upper F_mid ΔF
    have hLs : B_ce.L_smooth = 2 := rfl
    rw [hLs] at hq
    have hmid_loss : B_ce.loss F_mid = empiricalCELoss (fun i c => (H_raw_cur * W_next) i c) y_tr := by
      dsimp [B_ce, empiricalCEBregmanLoss, F_mid, H_emp_cur]
      congr 1; ext i c
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; field_simp [hsqN]
    have hnxt_loss : B_ce.loss (F_mid + ΔF) = empiricalCELoss (fun i c => (H_raw_nxt * W_next) i c) y_tr := by
      dsimp [B_ce, empiricalCEBregmanLoss]
      congr 1; ext i c
      change Real.sqrt (N : ℝ) * ((H_emp_cur * W_next) i c + ((H_emp_nxt - H_emp_cur) * W_next) i c) = _
      have hadd : (H_emp_cur * W_next) i c + ((H_emp_nxt - H_emp_cur) * W_next) i c = (H_emp_nxt * W_next) i c := by
        rw [Matrix.sub_mul, Matrix.sub_apply]; ring
      rw [hadd]; dsimp [H_emp_nxt]
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; field_simp [hsqN]
    have hgrad_sq : dotProduct (B_ce.grad F_mid) (B_ce.grad F_mid) ≤ 2 := by
      have hC1 : 1 ≤ C := by omega
      have h2 := baseResidual_normSq_le_two_div hN hC
        (logitProb (fun i' c' => Real.sqrt (N : ℝ) * F_mid (i', c'))) y_tr
        (fun i c => (logitProb_pos hC1 _ i c).le) (logitProb_sum_one hC1 _)
      have hnorm_eq : dotProduct (B_ce.grad F_mid) (B_ce.grad F_mid) =
          (N : ℝ) * baseNormSq (baseResidual (logitProb (fun i' c' => Real.sqrt (N : ℝ) * F_mid (i', c'))) y_tr) := by
        dsimp [B_ce, empiricalCEBregmanLoss]; unfold dotProduct baseNormSq
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hN_pos.le]; ring
      rw [hnorm_eq]
      exact (mul_le_mul_of_nonneg_left h2 hN_pos.le).trans_eq (by field_simp [hN_pos.ne'])
    have hΔF_sq_eq : dotProduct ΔF ΔF = frobSq (ΔH_step * W_next) := by
      unfold dotProduct frobSq ΔF
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
    have hcs_lin : dotProduct (B_ce.grad F_mid) ΔF ≤ Real.sqrt 2 * Real.sqrt (frobSq (ΔH_step * W_next)) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin C)) (B_ce.grad F_mid) ΔF
      have hsq_le : (dotProduct (B_ce.grad F_mid) ΔF) ^ 2 ≤ 2 * frobSq (ΔH_step * W_next) := by
        have h1 : (dotProduct (B_ce.grad F_mid) ΔF) ^ 2 ≤
            dotProduct (B_ce.grad F_mid) (B_ce.grad F_mid) * dotProduct ΔF ΔF := by
          simpa only [dotProduct, sq] using hcs
        rw [hΔF_sq_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hgrad_sq
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hle_abs : dotProduct (B_ce.grad F_mid) ΔF ≤ Real.sqrt (2 * frobSq (ΔH_step * W_next)) :=
        (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le)
      rwa [Real.sqrt_mul (by norm_num)] at hle_abs
    have hg_out_norm : η_out * Real.sqrt (frobSq g_cur) ≤ 1 := by
      have hfg_le : frobSq g_cur ≤ (Λ_0 + B_H2) * Real.sqrt (frobSq g_cur) * Real.sqrt 2 := by
        have hid : frobSq g_cur = frobInner (H_emp_cur * g_cur) R_emp_cur := by
          unfold frobSq frobInner
          have h1 : ∀ j : Fin m_L, ∀ c : Fin C, (g_cur j c) ^ 2 =
              (∑ i : Fin N, H_emp_cur i j * R_emp_cur i c) * g_cur j c := fun j c => by
            rw [sq]; congr 1
            have hgc := congrFun (congrFun hHT_R.symm j) c
            simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hgc
          simp_rw [h1, Finset.sum_mul]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
          simp only [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin C))
          (fun ic => (H_emp_cur * g_cur) ic.1 ic.2) (fun ic => R_emp_cur ic.1 ic.2)
        have hprod : (frobInner (H_emp_cur * g_cur) R_emp_cur) ^ 2 ≤
            frobSq (H_emp_cur * g_cur) * frobSq R_emp_cur := by
          have hf1 : frobInner (H_emp_cur * g_cur) R_emp_cur =
              ∑ ic : Fin N × Fin C, (H_emp_cur * g_cur) ic.1 ic.2 * R_emp_cur ic.1 ic.2 := by
            unfold frobInner
            exact (Fintype.sum_prod_type (fun ic : Fin N × Fin C =>
              (H_emp_cur * g_cur) ic.1 ic.2 * R_emp_cur ic.1 ic.2)).symm
          have hf2 : frobSq (H_emp_cur * g_cur) = ∑ ic : Fin N × Fin C, ((H_emp_cur * g_cur) ic.1 ic.2) ^ 2 := by
            unfold frobSq
            exact (Fintype.sum_prod_type (fun ic : Fin N × Fin C => ((H_emp_cur * g_cur) ic.1 ic.2) ^ 2)).symm
          have hf3 : frobSq R_emp_cur = ∑ ic : Fin N × Fin C, (R_emp_cur ic.1 ic.2) ^ 2 := by
            unfold frobSq
            exact (Fintype.sum_prod_type (fun ic : Fin N × Fin C => (R_emp_cur ic.1 ic.2) ^ 2)).symm
          rw [hf1, hf2, hf3]; exact hcs
        have hop_g := hStab_op g_cur
        have hfg_nn : 0 ≤ frobSq g_cur := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hR_nn : 0 ≤ frobSq R_emp_cur := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hprod2 : (frobInner (H_emp_cur * g_cur) R_emp_cur) ^ 2 ≤ ((Λ_0 + B_H2) ^ 2 * frobSq g_cur) * 2 :=
          hprod.trans (mul_le_mul hop_g hRes_le2 hR_nn (mul_nonneg (sq_nonneg _) hfg_nn))
        have hsq := Real.sqrt_le_sqrt hprod2
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (mul_nonneg (sq_nonneg _) hfg_nn),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith only [hΛ0, hBH2])] at hsq
        conv_lhs => rw [hid]
        exact (le_abs_self _).trans hsq
      have hsqrt_le : Real.sqrt (frobSq g_cur) ≤ (Λ_0 + B_H2) * Real.sqrt 2 := by
        by_cases h0 : Real.sqrt (frobSq g_cur) = 0
        · rw [h0]; exact mul_nonneg (by linarith only [hΛ0, hBH2]) (Real.sqrt_nonneg 2)
        · have hpos : 0 < Real.sqrt (frobSq g_cur) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
          have hnn : 0 ≤ frobSq g_cur := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hmul : Real.sqrt (frobSq g_cur) * Real.sqrt (frobSq g_cur) ≤
              Real.sqrt (frobSq g_cur) * ((Λ_0 + B_H2) * Real.sqrt 2) := by
            rw [Real.mul_self_sqrt hnn]; linarith only [hfg_le]
          exact le_of_mul_le_mul_left hmul hpos
      exact (mul_le_mul_of_nonneg_left hsqrt_le hη_out_pos.le).trans (by linarith only [hη_out_W])
    have hW_next_norm : Real.sqrt (frobSq W_next) ≤ W_cap + 1 := by
      have hsub : W_next = W_cur + ((-η_out) • g_cur) := by dsimp [W_next]; ext j c; simp; ring
      have htri := frob_add_le W_cur ((-η_out) • g_cur)
      rw [← hsub, frob_smul, abs_neg, abs_of_nonneg hη_out_pos.le] at htri
      linarith only [htri, hW_cur_le, hg_out_norm]
    have hΔF_norm : Real.sqrt (frobSq (ΔH_step * W_next)) ≤ L_H * (W_cap + 1) * G_hid_cap * η_hid := by
      have hmul_le : Real.sqrt (frobSq (ΔH_step * W_next)) ≤ Real.sqrt (frobSq ΔH_step) * Real.sqrt (frobSq W_next) := by
        have hΔH_nn : 0 ≤ frobSq ΔH_step := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [← Real.sqrt_mul hΔH_nn]
        exact Real.sqrt_le_sqrt
          (Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge.frobSq_mul_le ΔH_step W_next)
      have hstep1 := mul_le_mul hΔH_step hW_next_norm (Real.sqrt_nonneg _)
        (mul_nonneg hLH_nn (mul_nonneg hη_hid_nn hGhid_nn))
      exact hmul_le.trans (by linarith only [hstep1])
    have hlin_bd : dotProduct (B_ce.grad F_mid) ΔF ≤ (η_out / 8) * c_act :=
      hcs_lin.trans ((mul_le_mul_of_nonneg_left hΔF_norm (Real.sqrt_nonneg 2)).trans (by
        dsimp only [c_act, μ_eff] at hlin_p2 ⊢; linarith only [hlin_p2]))
    have hquad_bd : dotProduct ΔF ΔF ≤ (η_out / 8) * c_act := by
      rw [hΔF_sq_eq]
      have hnn : 0 ≤ frobSq (ΔH_step * W_next) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hΔF_norm 2
      rw [Real.sq_sqrt hnn] at hsq
      have h2le : frobSq (ΔH_step * W_next) ≤ 2 * (L_H * (W_cap + 1) * G_hid_cap) ^ 2 * η_hid ^ 2 := by
        have : (L_H * (W_cap + 1) * G_hid_cap * η_hid) ^ 2 = (L_H * (W_cap + 1) * G_hid_cap) ^ 2 * η_hid ^ 2 := by ring
        nlinarith only [hsq, this, sq_nonneg (L_H * (W_cap + 1) * G_hid_cap * η_hid)]
      exact h2le.trans (by dsimp only [c_act, μ_eff] at hquad_p2 ⊢; exact hquad_p2)
    rw [hmid_loss, hnxt_loss] at hq
    have hdrop_mid : empiricalCELoss (fun i c => (H_raw_cur * W_next) i c) y_tr ≤ loss_cur - (η_out / 2) * c_act :=
      hA6_drop.trans (sub_le_sub_left hdrop_le loss_cur)
    linarith only [hq, hdrop_mid, hlin_bd, hquad_bd]
  exact ⟨hc_le.trans hA6_g, hA6_drop.trans (sub_le_sub_left hdrop_le loss_cur), hCoupled_drop, hA6_ntk⟩

end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
