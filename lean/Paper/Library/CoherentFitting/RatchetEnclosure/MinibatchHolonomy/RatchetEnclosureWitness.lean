module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.WitnessWallTwoGeometry

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.RatchetEnclosureWitness`

Universal `(M2)` non-trivial strict sub-batch (`N = 4, B = 2, C = 2, L = 1, m = ![1, 2]`)
witnesses for Rock 5a (`minibatch_one_step_expected_ce_descent_strict_subbatch_witness`) and
Rock 5b (`minibatch_cesgd_strict_subbatch_witness`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobSq_nonneg)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring (valleyCard)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (frobSq_mul_le frobSq_transpose)
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
  (prodWeight empMeasure pushCellDist)
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
  (stageHiddenEval stageNetworkEval)

noncomputable section
set_option autoImplicit false


/-- **Universal Non-Trivial Phase-I → Phase-II Ratchet Enclosure Rock 5b Witness
(`minibatch_cesgd_strict_subbatch_witness`)**:
directly instantiates the upgraded `minibatch_cesgd_valley_poincare_ratchet_enclosure` for **every**
`W : OrderKJetMotherWavelet` with `z_star ∈ W.S_active`, using:
- `L = 1` (`1 ≤ L`), `m = ![1, 2]` (2 hidden neurons, genuine `W.σ` evaluation via `stageHiddenEval`),
- `N = 4, B = 2, C = 2, r_task = 2, T_1 = 1` (`1 ≤ B < N`, `c_B = 1 / 3 > 0`),
- strictly positive hidden learning rate `0 < η_hid` with a genuinely moving hidden update
  (`∀ A W_m, step_hid A W_m ≠ A`),
- macroscopic Phase-I non-lazy displacement `0 < c_macro = 1 ≤ multiStageFrobDist 1 A_T1 A_0`
  persisting at Phase-II arrival `(1 / 2) * c_macro ≤ multiStageFrobDist 1 (traj τ_star).1 A_0`
  and `(traj τ_star).1 ≠ A_0`,
- non-duplicated intra-valley inputs `X_tr 0 ≠ X_tr 1` and `X_tr 2 ≠ X_tr 3` with strictly non-zero
  intra-valley gradient variance `0 < ∑ s, frobSq (sampleCEReadoutGradIntra (H_raw A_T1) W_out_T1 y_tr s)`
  and genuine mini-batch noise `g_mb (S_seq T_1) ≠ g_full` at Phase-II entry,
- strictly un-converged Phase-II entry loss `ε_goal = 1 / 6 < Real.log 2 = L_T1` forcing `1 ≤ τ_star`,
- non-trivial **2-cell Wall 2 (`A_cell = Fin 2`, `X_val = Fin 4`)** with `0 < δ_cell_sq`, exact
  2-cell Poincaré spectral gap `lam_pop = 1`, and strictly non-vacuous population & unseen `N' = 1`
  test risk `< 1 / 2`! -/
theorem minibatch_cesgd_strict_subbatch_witness
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active) :
    let m : ℕ → ℕ := fun | 0 => 1 | _ + 1 => 2
    let y_tr : Fin 4 → Fin 2 := fun s => if s.val < 2 then 0 else 1
    let S_seq : ℕ → Finset (Fin 4) := fun n =>
      if n % 2 = 1 then {(0 : Fin 4), (2 : Fin 4)} else {(1 : Fin 4), (3 : Fin 4)}
    let c_B : ℝ := minibatchSamplingFactor 4 2
    let cellOf : Fin 4 → Fin 2 := fun x => if x.val < 2 then 0 else 1
    let π_X : Fin 4 → ℝ := fun _ => 1 / 4
    ∃ (X_tr : Fin 4 → Fin 1 → ℝ) (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
      (A_0 A_T1 : MultiStageWeights m) (W_out_T1 : Matrix (Fin 2) (Fin 2) ℝ)
      (step_hid : MultiStageWeights m → Matrix (Fin 2) (Fin 2) ℝ → MultiStageWeights m)
      (feat : Fin 4 → Fin 1 → ℝ)
      (c_macro η_out η_hid δ_cell_sq : ℝ),
      let H_raw := fun (A : MultiStageWeights m) =>
        Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) 1 j
      let L_T1 : ℝ := empiricalCELoss (fun i c => (H_raw A_T1 * W_out_T1) i c) y_tr
      let step : ℕ → MultiStageWeights m × Matrix (Fin 2) (Fin 2) ℝ →
          MultiStageWeights m × Matrix (Fin 2) (Fin 2) ℝ :=
        fun t p => (step_hid p.1 p.2,
          p.2 - η_out • minibatchCEReadoutGrad (S_seq (1 + t)) (H_raw p.1) p.2 y_tr)
      let traj : ℕ → MultiStageWeights m × Matrix (Fin 2) (Fin 2) ℝ :=
        fun t => Nat.rec (A_T1, W_out_T1) step t
      0 < c_B ∧ c_B = 1 / 3 ∧
      0 < η_out ∧ 0 < η_hid ∧ (∀ A W_m, step_hid A W_m ≠ A) ∧
      0 < c_macro ∧ c_macro ≤ multiStageFrobDist 1 A_T1 A_0 ∧
      X_tr 0 ≠ X_tr 1 ∧ X_tr 2 ≠ X_tr 3 ∧
      0 < ∑ s : Fin 4, frobSq (sampleCEReadoutGradIntra (H_raw A_T1) W_out_T1 y_tr s) ∧
      minibatchCEReadoutGrad (S_seq 1) (H_raw A_T1) W_out_T1 y_tr ≠
        fullbatchCEReadoutGrad (H_raw A_T1) W_out_T1 y_tr ∧
      (1 / 6 : ℝ) < L_T1 ∧
      0 < δ_cell_sq ∧
      (∑ x : Fin 4, π_X x * vecNormSq (feat x - feat (if cellOf x = 0 then 0 else 2)) = δ_cell_sq) ∧
      ∃ τ_star : ℕ, 1 ≤ τ_star ∧
        let A_st := (traj τ_star).1
        let W_st := (traj τ_star).2
        let f_st : Fin 4 → Fin 2 → ℝ := fun x =>
          stageNetworkEval W 1 A_st b_lay W_stᵀ (fun _ => 0) (feat x)
        (1 / 2 : ℝ) * c_macro ≤ multiStageFrobDist 1 A_st A_0 ∧
        A_st ≠ A_0 ∧
        empiricalCELoss (fun i c => (H_raw A_st * W_st) i c) y_tr ≤ 1 / 6 ∧
        (∑ x : Fin 4, π_X x * marginErrInd (f_st x) 0 0 < 1 / 2) ∧
        (∑ ω' : Fin 1 → Fin 4,
          prodWeight π_X ω' * (∑ x' : Fin 4, empMeasure ω' x' * marginErrInd (f_st x') 0 0) < 1 / 2) := by
  intro m y_tr S_seq c_B cellOf π_X
  have hLσ_pos : 0 < W.L_σ := W.hL_pos
  have hcB_eq : c_B = 1 / 3 := by unfold c_B minibatchSamplingFactor; norm_num
  have hcB_pos : 0 < c_B := by rw [hcB_eq]; norm_num
  have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2_le2 : Real.sqrt 2 ≤ 2 := by
    have h := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  -- Opaque K-independent constants (prevents whnf blowup across 20-layer definitions!)
  obtain ⟨D, hD_eq⟩ : ∃ x : ℝ, x = (W.k_star : ℝ) * W.h := ⟨_, rfl⟩
  have hD_pos : 0 < D := by
    rw [hD_eq]; exact mul_pos (by exact_mod_cast (by have := W.hk_ge_two; omega : 0 < W.k_star)) W.hh_pos
  obtain ⟨v_lo, hvlo_eq⟩ : ∃ x : ℝ, x = W.σ z_star := ⟨_, rfl⟩
  obtain ⟨v_hi, hvhi_eq⟩ : ∃ x : ℝ, x = W.σ (z_star + D) := ⟨_, rfl⟩
  obtain ⟨δ_σ, hδ_eq⟩ : ∃ x : ℝ, x = v_hi - v_lo := ⟨_, rfl⟩
  have hδ_pos : 0 < δ_σ := by rw [hδ_eq, hvhi_eq, hvlo_eq, hD_eq]; exact active_span_pos W hz_star
  let z_ref : ℝ := if |v_lo| ≤ |v_hi| then z_star + D else z_star
  obtain ⟨v_ref, hvref_eq⟩ : ∃ x : ℝ, x = W.σ z_ref := ⟨_, rfl⟩
  have hvref_abs_ge : δ_σ / 2 ≤ |v_ref| := by
    have htri : δ_σ ≤ |v_hi| + |v_lo| := by
      have h1 := abs_sub v_hi v_lo; rw [← hδ_eq, abs_of_pos hδ_pos] at h1; exact h1
    rw [hvref_eq]; dsimp [z_ref]
    split_ifs with hle
    · rw [← hvhi_eq]; linarith only [htri, hle]
    · rw [← hvlo_eq]; linarith only [htri, hle]
  have hvref_ne : v_ref ≠ 0 := fun h0 => by rw [h0, abs_zero] at hvref_abs_ge; linarith only [hvref_abs_ge, hδ_pos]
  obtain ⟨X_max, hXmax_eq⟩ : ∃ x : ℝ, x = |z_star| + 2 * D + 1 := ⟨_, rfl⟩
  obtain ⟨v_max, hvmax_eq⟩ : ∃ x : ℝ, x = |v_lo| + |v_hi| + W.L_σ * D + 1 := ⟨_, rfl⟩
  have hXmax_pos : 0 < X_max := by rw [hXmax_eq]; linarith only [abs_nonneg z_star, hD_pos]
  have hvmax_pos : 0 < v_max := by
    rw [hvmax_eq]; have hLD := mul_nonneg hLσ_pos.le hD_pos.le
    linarith only [abs_nonneg v_lo, abs_nonneg v_hi, hLD]
  obtain ⟨β_min, hβmin_eq⟩ : ∃ x : ℝ, x = δ_σ / 6 := ⟨_, rfl⟩
  have hβmin_pos : 0 < β_min := by rw [hβmin_eq]; linarith only [hδ_pos]
  obtain ⟨μ_act, hμ_eq⟩ : ∃ x : ℝ, x = β_min ^ 2 * v_ref ^ 2 / (v_max ^ 2 + β_min ^ 2 + v_ref ^ 2) := ⟨_, rfl⟩
  have hμ_pos : 0 < μ_act := by
    rw [hμ_eq]
    exact div_pos (mul_pos (sq_pos_of_pos hβmin_pos) (sq_pos_of_ne_zero hvref_ne)) (by positivity)
  obtain ⟨Λ_0, hΛ0_eq⟩ : ∃ x : ℝ, x = Real.sqrt 2 * v_max := ⟨_, rfl⟩
  have hΛ0_nn : 0 ≤ Λ_0 := by rw [hΛ0_eq]; exact mul_nonneg (Real.sqrt_nonneg _) hvmax_pos.le
  obtain ⟨c_act, hcact_eq⟩ : ∃ x : ℝ, x = (1 - (1 / 2 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * (1 / 196 : ℝ) := ⟨_, rfl⟩
  have hcact_pos : 0 < c_act := by rw [hcact_eq]; positivity
  obtain ⟨R_leak, hRleak_eq⟩ : ∃ x : ℝ, x = (1 / 4 : ℝ) * Real.sqrt ((9 / 16 : ℝ) * μ_act * (1 / 196 : ℝ)) := ⟨_, rfl⟩
  have hRleak_pos : 0 < R_leak := by rw [hRleak_eq]; positivity
  obtain ⟨δ_0, hδ0_eq⟩ : ∃ x : ℝ, x = R_leak / 2 := ⟨_, rfl⟩
  obtain ⟨B_H, hBH_eq⟩ : ∃ x : ℝ, x = R_leak / 2 := ⟨_, rfl⟩
  have hδ0_pos : 0 < δ_0 := by rw [hδ0_eq]; linarith only [hRleak_pos]
  have hBH_pos : 0 < B_H := by rw [hBH_eq]; linarith only [hRleak_pos]
  obtain ⟨L_H, hLH_eq⟩ : ∃ x : ℝ, x = W.L_σ * X_max := ⟨_, rfl⟩
  have hLH_pos : 0 < L_H := by rw [hLH_eq]; exact mul_pos hLσ_pos hXmax_pos
  obtain ⟨B_hid, hBhid_eq⟩ : ∃ x : ℝ, x = min (1 / 2 : ℝ) (B_H / L_H) := ⟨_, rfl⟩
  have hBhid_pos : 0 < B_hid := by rw [hBhid_eq]; exact lt_min (by norm_num) (div_pos hBH_pos hLH_pos)
  have hBhid_half : B_hid ≤ (1 / 2 : ℝ) * 1 := by rw [hBhid_eq, mul_one]; exact min_le_left _ _
  have hBH_hid : L_H * B_hid ≤ B_H := by
    have hle : B_hid ≤ B_H / L_H := by rw [hBhid_eq]; exact min_le_right _ _
    exact (mul_le_mul_of_nonneg_left hle hLH_pos.le).trans_eq (mul_div_cancel₀ _ hLH_pos.ne')
  have hBH_act : B_H ≤ (1 / 4 : ℝ) * Real.sqrt μ_act := by
    have hle : (9 / 16 : ℝ) * μ_act * (1 / 196 : ℝ) ≤ μ_act := by linarith only [hμ_pos]
    have hrt := Real.sqrt_le_sqrt hle
    rw [hBH_eq, hRleak_eq]
    linarith only [hrt, Real.sqrt_nonneg ((9 / 16 : ℝ) * μ_act * (1 / 196 : ℝ))]
  have hLeakCap : (δ_0 + B_H) ^ 2 * 2 ≤ (1 / 2 : ℝ) ^ 2 * (((9 / 16 : ℝ) * μ_act) * (1 / 196 : ℝ)) := by
    have hsum : δ_0 + B_H = R_leak := by rw [hδ0_eq, hBH_eq]; ring
    rw [hsum, hRleak_eq, mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hμ_pos]
  -- Noise parameters
  obtain ⟨E_W, hEW_eq⟩ : ∃ x : ℝ, x = c_act / 27 := ⟨_, rfl⟩
  have hEW_pos : 0 < E_W := by rw [hEW_eq]; linarith only [hcact_pos]
  obtain ⟨σ_mb, hσmb_eq⟩ : ∃ x : ℝ, x = (3 : ℝ) * Real.sqrt (minibatchSamplingFactor 4 2 * (E_W / 1)) + 0 := ⟨_, rfl⟩
  have hσmb_nn : 0 ≤ σ_mb := by rw [hσmb_eq, add_zero]; positivity
  have hσmb_sq : σ_mb ^ 2 = c_act / 9 := by
    have harg : minibatchSamplingFactor 4 2 * (E_W / 1) = c_act / 81 := by
      change c_B * (E_W / 1) = _; rw [hcB_eq, hEW_eq]; ring
    rw [hσmb_eq, add_zero, harg, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hNoise_margin :
      9 * ((3 : ℝ) * Real.sqrt (minibatchSamplingFactor 4 2 * (E_W / 1)) + 0) ^ 2 ≤
        (1 - (1 / 2 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * (1 / 196 : ℝ) := by
    rw [← hσmb_eq, ← hcact_eq, hσmb_sq]; linarith only [hcact_pos]
  -- Step sizes
  obtain ⟨η_out, hηout_eq⟩ : ∃ x : ℝ, x = 1 / (12 * (Λ_0 + B_H + σ_mb + 1) ^ 2) := ⟨_, rfl⟩
  have hS_ge1 : 1 ≤ Λ_0 + B_H + σ_mb + 1 := by linarith only [hΛ0_nn, hBH_pos, hσmb_nn]
  have hηout_pos : 0 < η_out := by rw [hηout_eq]; positivity
  have hηout_1 : η_out ≤ 1 := by
    rw [hηout_eq, div_le_one (by positivity)]; nlinarith only [hS_ge1]
  have hηout_curv : η_out * 6 * (Λ_0 + B_H) ^ 2 ≤ 1 / 2 := by
    have hle : (Λ_0 + B_H) ^ 2 ≤ (Λ_0 + B_H + σ_mb + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hΛ0_nn, hBH_pos]) (by linarith only [hσmb_nn]) 2
    rw [hηout_eq]
    have hden : 0 < 12 * (Λ_0 + B_H + σ_mb + 1) ^ 2 := by positivity
    rw [show 1 / (12 * (Λ_0 + B_H + σ_mb + 1) ^ 2) * 6 * (Λ_0 + B_H) ^ 2 =
      (6 * (Λ_0 + B_H) ^ 2) / (12 * (Λ_0 + B_H + σ_mb + 1) ^ 2) by ring,
      div_le_div_iff₀ hden zero_lt_two]
    linarith only [hle]
  have hηout_W : η_out * ((Λ_0 + B_H) * Real.sqrt 2 +
      ((3 : ℝ) * Real.sqrt (minibatchSamplingFactor 4 2 * (E_W / 1)) + 0)) ≤ 1 := by
    rw [← hσmb_eq, hηout_eq, one_div_mul_eq_div, div_le_one (by positivity)]
    have h1 : (Λ_0 + B_H) * Real.sqrt 2 + σ_mb ≤ 2 * (Λ_0 + B_H + σ_mb + 1) := by
      have hm := mul_le_mul_of_nonneg_left hsq2_le2 (add_nonneg hΛ0_nn hBH_pos.le)
      linarith only [hm, hσmb_nn]
    nlinarith only [h1, hS_ge1]
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 7 / 4 := by
      have h := exp_sub_one_sub_le_sq (δ := (1 / 2 : ℝ)) (by norm_num); linarith only [h]
    have hlog := Real.log_lt_log (Real.exp_pos _) (show Real.exp (1 / 2 : ℝ) < 2 by linarith only [hexp_le])
    rwa [Real.log_exp] at hlog
  have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2_gt]
  obtain ⟨B_out, hBout_eq⟩ : ∃ x : ℝ,
      x = Real.sqrt ((4 * Real.log 2 / c_act + 1) * (4 * Real.log 2)) + (4 * Real.log 2 / c_act + 1) * σ_mb := ⟨_, rfl⟩
  have hBout_nn : 0 ≤ B_out := by
    rw [hBout_eq]; exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) hσmb_nn)
  obtain ⟨D_hid, hDhid_eq⟩ : ∃ x : ℝ, x = 4 * Real.log 2 / c_act + 1 := ⟨_, rfl⟩
  obtain ⟨M_hid, hMhid_eq⟩ : ∃ x : ℝ, x = L_H * (B_out + 1) + 1 := ⟨_, rfl⟩
  have hDhid_pos : 0 < D_hid := by rw [hDhid_eq]; positivity
  have hMhid_pos : 0 < M_hid := by rw [hMhid_eq]; positivity
  obtain ⟨η_hid, hηhid_eq⟩ : ∃ x : ℝ,
      x = min (η_out * B_hid / D_hid) (min 1 ((η_out / 16) * c_act / (3 * M_hid ^ 2 + 2 * M_hid))) := ⟨_, rfl⟩
  have hηhid_pos : 0 < η_hid := by
    rw [hηhid_eq]
    exact lt_min (div_pos (mul_pos hηout_pos hBhid_pos) hDhid_pos)
      (lt_min zero_lt_one (div_pos (mul_pos (by positivity) hcact_pos) (by positivity)))
  have hηhid_le1 : η_hid ≤ 1 := by rw [hηhid_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hηhid_drift : D_hid * (η_hid * 1) ≤ η_out * B_hid := by
    rw [mul_one]
    have h1 : η_hid ≤ η_out * B_hid / D_hid := by rw [hηhid_eq]; exact min_le_left _ _
    exact (mul_le_mul_of_nonneg_left h1 hDhid_pos.le).trans_eq (mul_div_cancel₀ _ hDhid_pos.ne')
  have hηhid_poly : (3 * M_hid ^ 2 + 2 * M_hid) * η_hid ≤ (η_out / 16) * c_act := by
    have h1 : η_hid ≤ (η_out / 16) * c_act / (3 * M_hid ^ 2 + 2 * M_hid) := by
      rw [hηhid_eq]; exact (min_le_right _ _).trans (min_le_right _ _)
    have hden_pos : 0 < 3 * M_hid ^ 2 + 2 * M_hid := by positivity
    exact (mul_le_mul_of_nonneg_left h1 hden_pos.le).trans_eq (mul_div_cancel₀ _ hden_pos.ne')
  -- Ball & Wall-2 constants
  obtain ⟨B_disp, hBdisp_eq⟩ : ∃ x : ℝ, x = max B_hid B_out := ⟨_, rfl⟩
  obtain ⟨L_eff, hLeff_eq⟩ : ∃ x : ℝ, x = (0 + B_disp) * (W.L_σ * (1 + B_disp)) := ⟨_, rfl⟩
  have hBdisp_nn : 0 ≤ B_disp := by rw [hBdisp_eq]; exact le_trans hBhid_pos.le (le_max_left _ _)
  have hLeff_nn : 0 ≤ L_eff := by rw [hLeff_eq]; positivity
  obtain ⟨H_max, hHmax_eq⟩ : ∃ x : ℝ, x = v_max + W.L_σ * B_hid * X_max := ⟨_, rfl⟩
  obtain ⟨C_grad, hCgrad_eq⟩ : ∃ x : ℝ, x = (1 / 2 : ℝ) * (1 + 4 * H_max * B_out) * W.L_σ * (1 + B_hid) * D := ⟨_, rfl⟩
  have hHmax_pos : 0 < H_max := by rw [hHmax_eq]; positivity
  have hCgrad_pos : 0 < C_grad := by rw [hCgrad_eq]; positivity
  -- Choose K large enough for all 4 bounds simultaneously
  obtain ⟨K_req, hKreq_eq⟩ : ∃ x : ℝ, x = max (3 * (2 : ℝ) ^ (W.k_star - 1) * W.L_σ * D / W.κ_wave)
      (max (W.L_σ * D / (2 * δ_0)) (max (2 * C_grad / Real.sqrt E_W) (60 * L_eff * D))) := ⟨_, rfl⟩
  obtain ⟨K, hK_eq⟩ : ∃ k : ℕ, k = Nat.ceil K_req + 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK_eq]; exact Nat.succ_le_succ (Nat.zero_le _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_gt : K_req < (K : ℝ) := by
    have h1 := Nat.le_ceil K_req
    rw [hK_eq]; push_cast; linarith only [h1]
  obtain ⟨step_z, hstep_eq⟩ : ∃ x : ℝ, x = D / (K : ℝ) := ⟨_, rfl⟩
  have hstep_pos : 0 < step_z := by rw [hstep_eq]; exact div_pos hD_pos hK_pos
  have hK_gap : W.L_σ * ((W.k_star : ℝ) * W.h / (K : ℝ)) ≤
      W.κ_wave / (3 * (2 : ℝ) ^ (W.k_star - 1)) := by
    rw [← hD_eq]
    have h1 : 3 * (2 : ℝ) ^ (W.k_star - 1) * W.L_σ * D / W.κ_wave ≤ (K : ℝ) := by
      rw [hKreq_eq] at hK_gt; exact (le_max_left _ _).trans hK_gt.le
    have hmul := mul_le_mul_of_nonneg_right h1 W.hκ_pos.le
    rw [div_mul_cancel₀ _ W.hκ_pos.ne'] at hmul
    rw [mul_div_assoc', div_le_div_iff₀ hK_pos (by positivity)]
    linarith only [hmul]
  have hK_leak : (1 / 4 : ℝ) * (W.L_σ * step_z) ^ 2 ≤ δ_0 ^ 2 := by
    have h1 : W.L_σ * D / (2 * δ_0) ≤ (K : ℝ) := by
      rw [hKreq_eq] at hK_gt; exact ((le_max_left _ _).trans (le_max_right _ _)).trans hK_gt.le
    have h2 : W.L_σ * step_z ≤ 2 * δ_0 := by
      rw [hstep_eq]
      have hmul := mul_le_mul_of_nonneg_right h1 (by linarith only [hδ0_pos] : 0 ≤ 2 * δ_0)
      rw [div_mul_cancel₀ _ (by linarith only [hδ0_pos] : (2 * δ_0) ≠ 0)] at hmul
      rw [mul_div_assoc', div_le_iff₀ hK_pos]
      linarith only [hmul]
    have hsq := pow_le_pow_left₀ (mul_nonneg hLσ_pos.le hstep_pos.le) h2 2
    linarith only [hsq, show (2 * δ_0) ^ 2 = 4 * δ_0 ^ 2 by ring]
  have hK_grad : 4 * ((1 / 2 : ℝ) * (1 + 4 * H_max * B_out) * W.L_σ * (1 + B_hid) * step_z) ^ 2 ≤ E_W := by
    have h1 : 2 * C_grad / Real.sqrt E_W ≤ (K : ℝ) := by
      rw [hKreq_eq] at hK_gt
      exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hK_gt.le
    have hrt_pos : 0 < Real.sqrt E_W := Real.sqrt_pos.mpr hEW_pos
    have h2 : 2 * C_grad / (K : ℝ) ≤ Real.sqrt E_W := by
      have hmul := mul_le_mul_of_nonneg_right h1 hrt_pos.le
      rw [div_mul_cancel₀ _ hrt_pos.ne'] at hmul
      rw [div_le_iff₀ hK_pos]
      linarith only [hmul]
    have hsq := pow_le_pow_left₀ (by positivity) h2 2
    rw [Real.sq_sqrt hEW_pos.le] at hsq
    have hrew : (1 / 2 : ℝ) * (1 + 4 * H_max * B_out) * W.L_σ * (1 + B_hid) * step_z = C_grad / (K : ℝ) := by
      rw [hstep_eq, hCgrad_eq]; ring
    rw [hrew]
    linarith only [hsq, show (2 * C_grad / (K : ℝ)) ^ 2 = 4 * (C_grad / (K : ℝ)) ^ 2 by ring]
  have hK_dir : 720 * L_eff ^ 2 * step_z ^ 2 < 1 / 4 := by
    have h1 : 60 * L_eff * D < (K : ℝ) := by
      rw [hKreq_eq] at hK_gt
      exact lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hK_gt
    have h2 : 60 * L_eff * step_z < 1 := by
      rw [hstep_eq, mul_div_assoc', div_lt_one hK_pos]; linarith only [h1]
    have hsq : (60 * L_eff * step_z) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
    linarith only [hsq, show (60 * L_eff * step_z) ^ 2 = 3600 * (L_eff ^ 2 * step_z ^ 2) by ring,
      show 720 * L_eff ^ 2 * step_z ^ 2 = 720 * (L_eff ^ 2 * step_z ^ 2) by ring]
  -- Instantiate the 4-sample active (M2) setup at K
  obtain ⟨X_tr, hne01, hne23, hd01, hd23, hXmax, hHmax_T1, hCoerc_T1_raw, hLeak_raw, hOp_T1_raw,
      _, hEintra_pos, hgmb_ne⟩ := witness_four_sample_setup W hz_star hK1 hK_gap
  let b_lay : ∀ ℓ : ℕ, Fin (witnessM (ℓ + 1)) → ℝ := fun _ i => if i = 0 then 0 else z_ref
  let A_0 : MultiStageWeights witnessM := fun _ => 0
  let A_T1 : MultiStageWeights witnessM := fun ℓ => match ℓ with
    | 0 => Matrix.of fun i _ => if i = 0 then (1 : ℝ) else 0
    | _ + 1 => 0
  let W_out_T1 : Matrix (Fin 2) (Fin 2) ℝ := 0
  let step_hid : MultiStageWeights witnessM → Matrix (Fin 2) (Fin 2) ℝ → MultiStageWeights witnessM :=
    fun A _ ℓ => match ℓ with
      | 0 => A 0 + (η_hid / 2) • Matrix.of fun _ _ => (1 : ℝ)
      | ℓ' + 1 => A (ℓ' + 1)
  let H_raw := fun (A : MultiStageWeights witnessM) =>
    Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) 1 j
  have hb_eq : b_lay = fun _ i => if i = 0 then 0 else
      (if |W.σ z_star| ≤ |W.σ (z_star + (W.k_star : ℝ) * W.h)| then z_star + (W.k_star : ℝ) * W.h else z_star) := by
    ext ℓ i; dsimp [b_lay, z_ref]; rw [hvlo_eq, hvhi_eq, hD_eq]
  have hCoerc_T1 : ∀ v : Fin 2 → ℝ,
      μ_act * (v ⬝ᵥ v) ≤ ((witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw A_T1))ᵀ *ᵥ v) ⬝ᵥ
        ((witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw A_T1))ᵀ *ᵥ v) := by
    have hμ_id : μ_act = ((W.σ (z_star + (W.k_star : ℝ) * W.h) - W.σ z_star) / 6) ^ 2 *
        (W.σ (if |W.σ z_star| ≤ |W.σ (z_star + (W.k_star : ℝ) * W.h)| then z_star + (W.k_star : ℝ) * W.h else z_star)) ^ 2 /
        ((|W.σ z_star| + |W.σ (z_star + (W.k_star : ℝ) * W.h)| + W.L_σ * ((W.k_star : ℝ) * W.h) + 1) ^ 2 +
          ((W.σ (z_star + (W.k_star : ℝ) * W.h) - W.σ z_star) / 6) ^ 2 +
          (W.σ (if |W.σ z_star| ≤ |W.σ (z_star + (W.k_star : ℝ) * W.h)| then z_star + (W.k_star : ℝ) * W.h else z_star)) ^ 2) := by
      rw [hμ_eq, hβmin_eq, hvref_eq, hvmax_eq, hδ_eq]; dsimp [z_ref]; rw [hvlo_eq, hvhi_eq, hD_eq]
    rw [hμ_id]; dsimp only [H_raw]; rw [hb_eq]; exact hCoerc_T1_raw
  have hOp_T1 : ∀ G : Matrix (Fin 2) (Fin 2) ℝ,
      frobSq (((1 / Real.sqrt (4 : ℝ)) • H_raw A_T1) * G) ≤ Λ_0 ^ 2 * frobSq G := by
    have hΛ_id : Λ_0 = Real.sqrt 2 *
        (|W.σ z_star| + |W.σ (z_star + (W.k_star : ℝ) * W.h)| + W.L_σ * ((W.k_star : ℝ) * W.h) + 1) := by
      rw [hΛ0_eq, hvmax_eq, hvlo_eq, hvhi_eq, hD_eq]
    rw [hΛ_id]; dsimp only [H_raw]; rw [hb_eq]; exact hOp_T1_raw
  have hLeak_T1 : ∀ Z : Matrix (Fin 4) (Fin 2) ℝ,
      frobSq ((((1 / Real.sqrt (4 : ℝ)) • H_raw A_T1) -
        witnessU * (witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw A_T1)))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z := fun Z => by
    have hraw' : frobSq (((1 / Real.sqrt (4 : ℝ)) • H_raw A_T1) -
        witnessU * (witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw A_T1))) ≤ (1 / 4 : ℝ) * (W.L_σ * step_z) ^ 2 := by
      rw [hstep_eq, hD_eq]; dsimp only [H_raw]; rw [hb_eq]; exact hLeak_raw
    have hmul := frobSq_mul_le ((((1 / Real.sqrt (4 : ℝ)) • H_raw A_T1) -
      witnessU * (witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw A_T1)))ᵀ) Z
    rw [frobSq_transpose] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right (hraw'.trans hK_leak) (frobSq_nonneg Z))
  have hStep_ne : ∀ A W_m, step_hid A W_m ≠ A := fun A W_m hEq => by
    have h0 := congrArg (fun f => f 0 0 0) hEq
    simp only [step_hid, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one] at h0; linarith only [h0, hηhid_pos]
  have hPhase1_disp : (1 : ℝ) ≤ multiStageFrobDist 1 A_T1 A_0 := by
    have heq : multiStageFrobDist 1 A_T1 A_0 = 1 := by simp [multiStageFrobDist, frobSq, A_T1, A_0, Fin.sum_univ_two]
    linarith only [heq]
  have hLT1_eq : empiricalCELoss (fun i c => (H_raw A_T1 * W_out_T1) i c) witnessY = Real.log 2 := by
    dsimp [empiricalCELoss, empiricalCELossFromProb, logitProb, W_out_T1]; simp
  have hε_lt_LT1 : (1 / 6 : ℝ) < empiricalCELoss (fun i c => (H_raw A_T1 * W_out_T1) i c) witnessY := by
    rw [hLT1_eq]; linarith only [hlog2_gt]
  have hNc_pi : ∀ c : Fin 2, (1 / 2 : ℝ) * (4 : ℝ) ≤ (valleyCard witnessY c : ℝ) := fun c => by rw [witnessY_valleyCard c]; norm_num
  have hLip_H : ∀ A₁ A₂ : MultiStageWeights witnessM,
      multiStageFrobDist 1 A₁ A_T1 ≤ B_hid → multiStageFrobDist 1 A₂ A_T1 ≤ B_hid →
      Real.sqrt (frobSq ((1 / Real.sqrt (4 : ℝ)) • (H_raw A₁ - H_raw A₂))) ≤
        L_H * multiStageFrobDist 1 A₁ A₂ := fun A₁ A₂ _ _ =>
    witness2_stageHiddenEval_lip W X_tr b_lay hLH_pos hLH_eq
      (fun s => by rw [hXmax_eq, hD_eq]; exact hXmax s) A₁ A₂
  have hStep_hid : ∀ A : MultiStageWeights witnessM, ∀ W_m : Matrix (Fin 2) (Fin 2) ℝ,
      multiStageFrobDist 1 A A_T1 ≤ B_hid → Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq W_out_T1) + B_out →
      multiStageFrobDist 1 (step_hid A W_m) A ≤ η_hid * 1 := fun A _ _ _ => by
    rw [mul_one]
    have heq : multiStageFrobDist 1 (step_hid A W_out_T1) A = Real.sqrt ((1 / 2 : ℝ) * η_hid ^ 2) := by
      simp only [multiStageFrobDist, Finset.range_one, Finset.sum_singleton, frobSq, step_hid, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, Fin.sum_univ_two, Fin.sum_univ_one]
      congr 1; ring
    change multiStageFrobDist 1 (step_hid A W_out_T1) A ≤ η_hid; rw [heq]
    exact (Real.sqrt_le_sqrt (by linarith only [sq_nonneg η_hid] : (1 / 2 : ℝ) * η_hid ^ 2 ≤ η_hid ^ 2)).trans_eq
      (Real.sqrt_sq hηhid_pos.le)
  have hBatch_typical : ∀ n : ℕ, ∀ A : MultiStageWeights witnessM, ∀ W_m : Matrix (Fin 2) (Fin 2) ℝ,
      let F_B := (Finset.univ : Finset (Fin 4)).powersetCard 2
      multiStageFrobDist 1 A A_T1 ≤ B_hid →
      Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq W_out_T1) + B_out →
      frobSq ((1 / (2 : ℝ)) • ∑ s ∈ witnessS (1 + n), sampleCEReadoutGradIntra (H_raw A) W_m witnessY s) ≤
        (3 : ℝ) ^ 2 * ((1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
          frobSq ((1 / (2 : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra (H_raw A) W_m witnessY s)) ∧
      Real.sqrt (frobSq (((1 / (2 : ℝ)) • ∑ s ∈ witnessS (1 + n), sampleCEReadoutGradCoh (H_raw A) W_m witnessY s) -
        ((1 / (4 : ℝ)) • ∑ s : Fin 4, sampleCEReadoutGradCoh (H_raw A) W_m witnessY s))) ≤ 0 :=
    fun n A W_m _ _ => witness2_batch_typical (H_raw A) W_m n
  -- Non-trivial 2-cell Wall 2 geometry (X_val = Fin 4, A_cell = Fin 2)
  obtain ⟨ρ_cell, hρcell_eq⟩ : ∃ x : ℝ, x = 1 / (15 * (L_eff + 1)) := ⟨_, rfl⟩
  have hρcell_pos : 0 < ρ_cell := by rw [hρcell_eq]; positivity
  obtain ⟨δ_cell_sq, hδcell_eq⟩ : ∃ x : ℝ, x = (1 / 2 : ℝ) * ρ_cell ^ 2 := ⟨_, rfl⟩
  have hδcell_pos : 0 < δ_cell_sq := by rw [hδcell_eq]; positivity
  let feat : Fin 4 → Fin 1 → ℝ := fun x _ =>
    match x with
    | ⟨0, _⟩ => X_tr 0 0
    | ⟨1, _⟩ => X_tr 0 0 + ρ_cell
    | ⟨2, _⟩ => X_tr 1 0
    | ⟨3, _⟩ => X_tr 1 0 + ρ_cell
  let ω : Fin 2 → Fin 4 := fun k => if k = 0 then 0 else 2
  let x_rep : Fin 2 → Fin 4 := fun a => if a = 0 then 0 else 2
  let K_cell : Fin 2 → Fin 2 → ℝ := fun _ _ => 1
  obtain ⟨hπ_sum, hpush_half, hemp_half, hrep_l2_eq, hvalley_embed, hγ_gap_val⟩ := witness2_two_cell_geometry X_tr hδcell_eq
  change ∀ a : Fin 2, pushCellDist cellOf π_X a = 1 / 2 at hpush_half; change ∀ a : Fin 2, empMeasure (cellOf ∘ ω) a = 1 / 2 at hemp_half
  have hW0_zero : Real.sqrt (frobSq W_out_T1) = 0 := by simp [W_out_T1, frobSq]
  have hLT1_raw : empiricalCELoss
      (fun i c => ((Matrix.of fun s j => stageHiddenEval W A_T1 b_lay (X_tr s) 1 j) * W_out_T1) i c) witnessY =
      Real.log 2 := hLT1_eq
  let L0 := empiricalCELoss
    (fun i c => ((Matrix.of fun s j => stageHiddenEval W A_T1 b_lay (X_tr s) 1 j) * W_out_T1) i c) witnessY
  have hBout_id : Real.sqrt ((4 * L0 / ((1 - (1 / 2 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * (1 / 196 : ℝ)) + 1) *
        (4 * L0)) +
      (4 * L0 / ((1 - (1 / 2 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * (1 / 196 : ℝ)) + 1) *
        ((3 : ℝ) * Real.sqrt (minibatchSamplingFactor 4 2 * (E_W / 1)) + 0) = B_out := by
    dsimp only [L0]; rw [hLT1_raw, ← hcact_eq, ← hσmb_eq, ← hBout_eq]
  have hEncl := minibatch_cesgd_valley_poincare_ratchet_enclosure
    (X_val := Fin 4) (A_cell := Fin 2) (m := witnessM) (N := 4) (N_val := 2) (N' := 1)
    (B := 2) (C := 2) (r_task := 2) 1 le_rfl W
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    X_tr witnessY b_lay 1 A_0 A_T1 W_out_T1 step_hid witnessS witnessS_mem witnessU
    (G_T1 := fun _ => 1) (G_outT1 := 0) (c_macro := 1) (η_out := η_out) (η_hid := η_hid)
    (μ_act := μ_act) (δ_0 := δ_0) (Λ_0 := Λ_0) (B_H := B_H) (L_H := L_H) (B_hid := B_hid)
    (G_hid_cap := 1) (c_U := 1 / 196) (θ_leak := 1 / 2) (ε_goal := 1 / 6) (π_min := 1 / 2)
    (lam_tr := 1) (E_W := E_W) (κ_mb := 3) (σ_bal := 0)
    zero_lt_one hPhase1_disp hBhid_half
    (fun _ _ => zero_le_one) le_rfl
    (fun ℓ hℓ u => by
      have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      unfold vecNorm vecNormSq
      simp [A_T1, Matrix.mulVec, dotProduct])
    (fun u => by simp [W_out_T1, vecNorm, vecNormSq])
    witnessU_ortho hμ_pos hδ0_pos.le hΛ0_nn hBH_pos.le hBH_act (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hNc_pi
    zero_le_one zero_lt_one hEW_pos.le (by norm_num) le_rfl
    hCoerc_T1 hLeak_T1 hOp_T1 hLeakCap hLH_pos.le hBhid_pos.le hBH_hid hLip_H
    (fun A W_m hA hW => hStep_hid A W_m hA (by dsimp only at hW; rw [hBout_id] at hW; exact hW))
    (fun A W_m _ _ hlt => witness2_sub_floor (H_raw A) W_m hlt)
    (fun A W_m hA hW => by
      have hW' : Real.sqrt (frobSq W_m) ≤ B_out := by
        dsimp only at hW; rw [hBout_id, hW0_zero, zero_add] at hW; exact hW
      exact witness2_poinc_grad W X_tr b_lay A_T1 A W_m
        (step_z := step_z) (X_max := X_max) (v_max := v_max) (B_hid := B_hid) (B_out := B_out)
        (H_max := H_max) (E_W := E_W) hstep_pos.le hBhid_pos.le hBout_nn hHmax_pos.le
        (fun j => by fin_cases j <;> simp [A_T1])
        (by rw [hstep_eq, hD_eq]; exact hd01) (by rw [hstep_eq, hD_eq]; exact hd23)
        (fun s => by rw [hXmax_eq, hD_eq]; exact hXmax s)
        (fun s j => by rw [hvmax_eq, hvlo_eq, hvhi_eq, hD_eq, hb_eq]; exact hHmax_T1 s j)
        (by rw [hHmax_eq]) hA hW' hK_grad)
    (fun n A W_m hA hW => hBatch_typical n A W_m hA (by dsimp only at hW; rw [hBout_id] at hW; exact hW))
    hNoise_margin hηout_pos hηout_1 hηout_curv hηout_W hηhid_pos.le
    (by dsimp only; rw [hLT1_raw, ← hcact_eq, ← hDhid_eq]; exact hηhid_drift)
    (by
      dsimp only
      rw [hBout_id, hW0_zero, zero_add, ← hcact_eq]
      have hle_M : L_H * (B_out + 1) * 1 ≤ M_hid := by rw [hMhid_eq]; linarith only []
      have hpos_L : 0 ≤ L_H * (B_out + 1) * 1 :=
        mul_nonneg (mul_nonneg hLH_pos.le (by linarith only [hBout_nn])) zero_le_one
      have h1 : Real.sqrt 2 * (L_H * (B_out + 1) * 1) * η_hid ≤ 2 * M_hid * η_hid :=
        mul_le_mul_of_nonneg_right (mul_le_mul hsq2_le2 hle_M hpos_L (by norm_num)) hηhid_pos.le
      have h2 : 2 * M_hid * η_hid ≤ (3 * M_hid ^ 2 + 2 * M_hid) * η_hid :=
        mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg M_hid]) hηhid_pos.le
      exact (h1.trans h2).trans hηhid_poly)
    (by
      dsimp only
      rw [hBout_id, hW0_zero, zero_add, ← hcact_eq]
      have hle_M : L_H * (B_out + 1) * 1 ≤ M_hid := by rw [hMhid_eq]; linarith only []
      have hsq_M : (L_H * (B_out + 1) * 1) ^ 2 ≤ M_hid ^ 2 := pow_le_pow_left₀ (by positivity) hle_M 2
      have hηsq : η_hid ^ 2 ≤ η_hid := by nlinarith only [hηhid_pos, hηhid_le1]
      have h1 : 3 * (L_H * (B_out + 1) * 1) ^ 2 * η_hid ^ 2 ≤ 3 * M_hid ^ 2 * η_hid :=
        mul_le_mul (by linarith only [hsq_M]) hηsq (sq_nonneg η_hid) (by positivity)
      have h2 : 3 * M_hid ^ 2 * η_hid ≤ (3 * M_hid ^ 2 + 2 * M_hid) * η_hid :=
        mul_le_mul_of_nonneg_right (by linarith only [hMhid_pos]) hηhid_pos.le
      exact (h1.trans h2).trans hηhid_poly)
    cellOf π_X feat (fun _ => by norm_num [π_X]) hπ_sum (fun a => by rw [hpush_half a]; norm_num)
    ω x_rep K_cell 0 hvalley_embed (δ_cell_sq := δ_cell_sq)
    (δ_tr_rep := 0) (κ_pop := 1) (K_max := 1) (lam_pop := 1) (γ_test := 0) (Δ_cell := 1 / 6)
    le_rfl hrep_l2_eq.le
    (by simp [ω, x_rep, cellOf, vecNormSq])
    (fun _ _ => by norm_num [K_cell]) zero_le_one (fun _ _ => by norm_num [K_cell])
    zero_lt_one zero_lt_one (by norm_num)
    (fun a => by rw [hpush_half a, hemp_half a]; constructor <;> norm_num)
    (fun b => by simp [hpush_half, K_cell])
    (fun f_bar => by
      simp only [one_mul, kernelSelfDirichlet, kernelCrossDirichlet, vecSq, Fin.sum_univ_two,
        hpush_half, K_cell]
      ring_nf; exact le_rfl)
    (by dsimp only; rw [mul_zero, sub_zero]; exact hγ_gap_val)
  dsimp only at hEncl
  obtain ⟨_, _, _, τ_star, _, hPersist, hNeA0, hloss_τ, _, _, hLip_τ, _, _, hpop_τ, htest_τ⟩ := hEncl
  have hτ_ge1 : 1 ≤ τ_star := by
    by_contra hlt; push Not at hlt
    have h0 : τ_star = 0 := by omega
    rw [h0] at hloss_τ
    have : empiricalCELoss (fun i c => (H_raw A_T1 * W_out_T1) i c) witnessY ≤ 1 / 6 := by simpa using hloss_τ
    linarith only [this, hε_lt_LT1]
  let B_out_raw := Real.sqrt ((4 * L0 / ((1 - (1 / 2 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * (1 / 196 : ℝ)) + 1) *
        (4 * L0)) +
      (4 * L0 / ((1 - (1 / 2 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * (1 / 196 : ℝ)) + 1) *
        ((3 : ℝ) * Real.sqrt (minibatchSamplingFactor 4 2 * (E_W / 1)) + 0)
  have hLeff_id : (0 + max B_hid B_out_raw) * ∏ ℓ ∈ Finset.range 1, (W.L_σ * ((fun _ => (1 : ℝ)) ℓ + max B_hid B_out_raw)) = L_eff := by
    dsimp only [B_out_raw, L0]; rw [hBout_id, Finset.prod_range_one, ← hBdisp_eq, ← hLeff_eq]
  rw [hLeff_id] at hLip_τ hpop_τ htest_τ
  let step_w : ℕ → MultiStageWeights witnessM × Matrix (Fin 2) (Fin 2) ℝ →
      MultiStageWeights witnessM × Matrix (Fin 2) (Fin 2) ℝ :=
    fun t p => (step_hid p.1 p.2,
      p.2 - η_out • minibatchCEReadoutGrad (witnessS (1 + t)) (H_raw p.1) p.2 witnessY)
  let traj_w : ℕ → MultiStageWeights witnessM × Matrix (Fin 2) (Fin 2) ℝ :=
    fun t => Nat.rec (A_T1, W_out_T1) step_w t
  let A_st := (traj_w τ_star).1
  let W_st := (traj_w τ_star).2
  let f_st : Fin 4 → Fin 2 → ℝ := fun x =>
    stageNetworkEval W 1 A_st b_lay W_stᵀ (fun _ => 0) (feat x)
  have hfeat02 : vecNorm (feat 0 - feat 2) = step_z := by
    unfold vecNorm vecNormSq; simp only [feat, Fin.sum_univ_one, Pi.sub_apply, Real.sqrt_sq_eq_abs]; rw [hstep_eq, hD_eq]; exact hd01
  obtain ⟨hdir_nn, hDir_le⟩ := witness2_two_cell_dirichlet_le f_st feat hemp_half (hLip_τ 0 2) hfeat02
  have hρ_bound : L_eff * ρ_cell < 1 / 15 := by
    rw [hρcell_eq, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 15)]; linarith only [hLeff_nn]
  have hRlip_lt := witness2_Rlip_lt_half hLeff_nn hρcell_pos hdir_nn hDir_le hK_dir hρ_bound
  rw [← hδcell_eq] at hRlip_lt
  refine ⟨X_tr, b_lay, A_0, A_T1, W_out_T1, step_hid, feat, 1, η_out, η_hid, δ_cell_sq,
    hcB_pos, hcB_eq, hηout_pos, hηhid_pos, hStep_ne, zero_lt_one, hPhase1_disp,
    hne01, hne23, ?_, ?_, hε_lt_LT1, hδcell_pos, hrep_l2_eq,
    τ_star, hτ_ge1, hPersist, hNeA0, hloss_τ, lt_of_le_of_lt hpop_τ hRlip_lt, lt_of_le_of_lt htest_τ hRlip_lt⟩
  · dsimp only [H_raw, A_T1, W_out_T1, y_tr]; rw [hb_eq]; exact hEintra_pos
  · dsimp only [H_raw, A_T1, W_out_T1, y_tr, S_seq]
    rw [hb_eq, show (if 1 % 2 = 1 then ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4))
        else {(1 : Fin 4), (3 : Fin 4)}) = {(0 : Fin 4), (2 : Fin 4)} by decide]; exact hgmb_ne

end
end Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
