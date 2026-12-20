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
public import Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BregmanCELoewnerCone
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseDischargeLemmas
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseDischargeCore
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.ArbitraryDiameterWitness
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseNonvacuousData

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseNonvacuousWitness`

Concrete non-vacuity instantiation of `two_phase_general_nc_bregman_discharge`
(`two_phase_general_nc_bregman_discharge_nonvacuous_witness`) for any `(M2)` mother wavelet,
any `C ≥ 2`, any `K ≥ 1` (`N = K * C`), and any transverse diameter `D_perp > 0`.
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix Classical RealInnerProductSpace
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring (valleyCard)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (frob_smul frob_add_le frobSq_transpose)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (logitProb_pos logitProb_sum_one baseResidual_normSq_le_two_div)
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure (stageHiddenEval)

noncomputable section
set_option autoImplicit false

/-- **Concrete Non-Vacuity Instantiation of `two_phase_general_nc_bregman_discharge`
(`two_phase_general_nc_bregman_discharge_nonvacuous_witness`)**:
For ANY `W : OrderKJetMotherWavelet` with `z_star ∈ W.S_active`, ANY `C ≥ 2`, ANY `K ≥ 1`
(`N = K * C`), and ANY arbitrary transverse diameter `D_perp > 0`, constructs an explicit
`L = 1` (`1 ≤ L`) multi-class network on the arbitrary-diameter dataset `X` of
`general_nc_arbitrary_diameter_witness` with `ε_goal = Real.log C / 2 < Real.log C = loss_t 0`
and LITERALLY INSTANTIATES `two_phase_general_nc_bregman_discharge`, discharging finite-time
arrival `2 ≤ τ_star`, `loss_t τ_star ≤ ε_goal`, and macroscopic non-lazy hidden separation
`(traj τ_star).1 ≠ A_0`! -/
theorem two_phase_general_nc_bregman_discharge_nonvacuous_witness
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {C K : ℕ} (hC : 2 ≤ C) (hK : 1 ≤ K) {D_perp : ℝ} (hD : 0 < D_perp) :
    let N : ℕ := K * C
    let L : ℕ := 1
    let m : ℕ → ℕ := fun ℓ => if ℓ = 0 then C + K else C + 1
    let y : Fin N → Fin C := fun s => ⟨s.val % C, Nat.mod_lt s.val (by omega)⟩
    let j_of : Fin N → Fin K := fun s =>
      ⟨s.val / C, Nat.div_lt_of_lt_mul (by
        have hs := s.isLt
        dsimp [N] at hs
        linarith [mul_comm K C])⟩
    let ξ : Fin C → Fin K → Fin K → ℝ := fun _ j i =>
      if 2 ≤ K then (D_perp / Real.sqrt (((K : ℝ) - 1) / (K : ℝ))) * ((if i = j then (1 : ℝ) else 0) - 1 / (K : ℝ))
      else 0
    let X : Fin N → Fin (m 0) → ℝ := fun s idx =>
      if h : idx.val < C then (if y s = ⟨idx.val, h⟩ then (1 : ℝ) else 0)
      else ξ (y s) (j_of s) ⟨idx.val - C, by have := idx.isLt; dsimp [m] at this; omega⟩
    let ε_goal : ℝ := Real.log (C : ℝ) / 2
    ∃ (A_0 : MultiStageOps m) (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
      (W_out_0 : Matrix (Fin (m L)) (Fin C) ℝ)
      (g_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C) ℝ → MultiStageOps m)
      (η_hid η_out : ℝ),
      0 ≤ η_hid ∧ 0 < η_out ∧ η_out ≤ 1 ∧
      let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
        fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X s) L j
      let step : MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ →
          MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ := fun p =>
        let R_raw : Matrix (Fin N) (Fin C) ℝ :=
          Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw p.1 * p.2) i' c')) y i c
        (fun ℓ => p.1 ℓ - η_hid • g_hid p.1 p.2 ℓ, p.2 - η_out • ((H_raw p.1)ᵀ * R_raw))
      let traj : ℕ → MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ :=
        fun t => Nat.rec (A_0, W_out_0) (fun _ p => step p) t
      let loss_t : ℕ → ℝ := fun t => empiricalCELoss (fun i c => (H_raw (traj t).1 * (traj t).2) i c) y
      0 < ε_goal ∧ ε_goal < loss_t 0 ∧
      ∃ τ_star : ℕ, 2 ≤ τ_star ∧ loss_t τ_star ≤ ε_goal ∧ (traj τ_star).1 ≠ A_0 := by
  intro N L m y j_of ξ X ε_goal
  have hC_pos : 0 < C := by omega
  have hN1 : 1 ≤ N := by dsimp [N]; nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hC_rpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
  have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hWit := general_nc_arbitrary_diameter_witness W hC hK hD
  have hCard : ∀ c : Fin C, valleyCard y c = K := fun c => (hWit.1 c).1
  have hMom2_X : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ 1 + D_perp ^ 2 := hWit.2.2.2.1
  -- Active-window secant jump from `(M2)`
  obtain ⟨hw_pos, hr_pos, r_shift, _, _, _, hball⟩ := W.derived_active_ball_secant_floor hz_star
  let z_c : ℝ := z_star + ((r_shift : ℝ) + 1) * W.h
  let a_0 : ℝ := W.σ (z_c - W.h)
  let a_1 : ℝ := W.σ (z_c + W.h)
  let Δ_σ : ℝ := a_1 - a_0
  have hΔσ_pos : 0 < Δ_σ := by
    have hsec : W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h) ≤ symSecant W.σ W.h z_c :=
      hball z_c (by rw [sub_self, abs_zero]; exact hr_pos.le)
    have hsec_pos : 0 < symSecant W.σ W.h z_c := lt_of_lt_of_le hw_pos hsec
    have hdef : symSecant W.σ W.h z_c = Δ_σ / (2 * W.h) := rfl
    rw [hdef] at hsec_pos
    have h2h : 0 < 2 * W.h := by linarith only [W.hh_pos]
    exact (div_pos_iff_of_pos_right h2h).mp hsec_pos
  -- Orthonormal valley-indicator basis `U : Fin N × Fin C` (`Uᵀ * U = 1`)
  -- Ignited target hidden matrix `A_ign0` and network parameters
  let A_ign0 : Matrix (Fin (m 1)) (Fin (m 0)) ℝ := Matrix.of fun j idx =>
    if j.val < C ∧ idx.val = j.val then 2 * W.h else 0
  have hfrob_Aign_pos : 0 < frobSq A_ign0 := by
    have hnn : ∀ j : Fin (m 1), ∀ idx : Fin (m 0), 0 ≤ (A_ign0 j idx) ^ 2 := fun _ _ => sq_nonneg _
    have h00 : (A_ign0 ⟨0, by dsimp [m]; omega⟩ ⟨0, by dsimp [m]; omega⟩) ^ 2 ≤ frobSq A_ign0 := by
      unfold frobSq
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun idx _ => hnn j idx)
        (Finset.mem_univ (⟨0, by dsimp [m]; omega⟩ : Fin (m 1))))
      exact Finset.single_le_sum (fun idx _ => hnn _ idx) (Finset.mem_univ (⟨0, by dsimp [m]; omega⟩ : Fin (m 0)))
    have hval : A_ign0 ⟨0, by dsimp [m]; omega⟩ ⟨0, by dsimp [m]; omega⟩ = 2 * W.h := by
      dsimp [A_ign0]
      simp [hC_pos]
    rw [hval] at h00
    have hpos : 0 < (2 * W.h) ^ 2 := by have := W.hh_pos; positivity
    linarith only [hpos, h00]
  let c_macro : ℝ := Real.sqrt (frobSq A_ign0)
  have hcmacro : 0 < c_macro := Real.sqrt_pos.mpr hfrob_Aign_pos
  let A_0 : MultiStageOps m := fun _ => 0
  let b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ := fun _ _ => z_c - W.h
  let W_out_0 : Matrix (Fin (m L)) (Fin C) ℝ := 0
  let g_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C) ℝ → MultiStageOps m := fun A _ ℓ =>
    match ℓ with
    | 0 =>
      let dA := Real.sqrt (frobSq (A 0 - A_ign0))
      if dA ≤ c_macro then A 0 - A_ign0 else (c_macro / dA) • (A 0 - A_ign0)
    | _ + 1 => 0
  let φ_ig : MultiStageOps m → ℝ := fun A => -Real.sqrt (frobSq (A 0 - A_ign0))
  let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
    fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X s) L j
  let A_ign : MultiStageOps m := fun ℓ => match ℓ with | 0 => A_ign0 | _ + 1 => 0
  -- Exact evaluation of `H_raw A_ign`
  have hH_ign_eval : ∀ s : Fin N, ∀ j : Fin (m 1),
      H_raw A_ign s j = if hj : j.val < C then (if y s = ⟨j.val, hj⟩ then a_1 else a_0) else a_0 := fun s j => by
    unfold H_raw
    simp only [L, stageHiddenEval, Matrix.of_apply, b_lay]
    have hmv : (A_ign 0 *ᵥ X s) j = if hj : j.val < C then (if y s = ⟨j.val, hj⟩ then 2 * W.h else 0) else 0 := by
      change ∑ idx : Fin (m 0), A_ign0 j idx * X s idx = _
      by_cases hj : j.val < C
      · simp only [hj, ↓reduceDIte]
        have hj0 : j.val < m 0 := by dsimp [m]; omega
        rw [Finset.sum_eq_single ⟨j.val, hj0⟩]
        · dsimp [A_ign0, X]
          simp only [hj, true_and, ↓reduceIte, ↓reduceDIte]
          by_cases hy : y s = ⟨j.val, hj⟩
          · simp [hy]
          · simp [hy]
        · intro idx _ hne
          have hv : idx.val ≠ j.val := fun h => hne (Fin.ext h)
          dsimp [A_ign0]
          simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun idx _ => ?_
        dsimp [A_ign0]
        simp [hj]
    rw [hmv]
    by_cases hj : j.val < C
    · simp only [hj, ↓reduceDIte]
      by_cases hy : y s = ⟨j.val, hj⟩
      · simp only [hy, ↓reduceIte, a_1]
        congr 1; ring
      · simp only [hy, ↓reduceIte, zero_add, a_0]
    · simp only [hj, ↓reduceDIte, zero_add, a_0]
  -- Exact zero leakage (`U * (Uᵀ * H_emp A_ign) = H_emp A_ign`)
  -- Orthonormal valley-indicator basis `U`, zero leakage, and coercivity `μ_act = Δ_σ^2 / (2 * C^2)`
  let U : Matrix (Fin N) (Fin C) ℝ := Matrix.of fun s c =>
    if y s = c then 1 / Real.sqrt (K : ℝ) else 0
  obtain ⟨hU, hH_ign_in_U, hCoerc_ign⟩ :=
    nonvacuous_witness_valley_coercivity hC hK y hCard (H_raw A_ign) a_0 a_1 hH_ign_eval
  let μ_act : ℝ := Δ_σ ^ 2 / (2 * (C : ℝ) ^ 2)
  have hμ : 0 < μ_act := by positivity
  -- Global Lipschitz `L_H = W.L_σ * √(1 + D_perp^2)` of `A ↦ (1 / √N) • H_raw A`
  let L_H : ℝ := W.L_σ * Real.sqrt (1 + D_perp ^ 2)
  have hLH_nn : 0 ≤ L_H := mul_nonneg W.hL_pos.le (Real.sqrt_nonneg _)
  have hLip_all : ∀ A₁ A₂ : MultiStageOps m,
      Real.sqrt (frobSq ((1 / Real.sqrt (N : ℝ)) • (H_raw A₁ - H_raw A₂))) ≤
        L_H * multiStageFrobDist L A₁ A₂ := fun A₁ A₂ =>
    nonvacuous_witness_hidden_lipschitz W hN1 X b_lay hMom2_X A₁ A₂
  -- Spectral, step-size, and loss-cap constants
  let Λ_0 : ℝ := Real.sqrt (frobSq ((1 / Real.sqrt (N : ℝ)) • H_raw A_ign))
  have hΛ0 : 0 ≤ Λ_0 := Real.sqrt_nonneg _
  let Λ_P1 : ℝ := Real.sqrt (frobSq ((1 / Real.sqrt (N : ℝ)) • H_raw A_0)) + L_H * (2 * c_macro)
  have hΛP1_nn : 0 ≤ Λ_P1 := by positivity
  let η_out : ℝ := min 1 (min (1 / (4 * Λ_0 ^ 2 + 1)) (1 / (2 * Λ_0 + 1)))
  have hη_out_pos : 0 < η_out := by
    refine lt_min zero_lt_one (lt_min ?_ ?_)
    · positivity
    · positivity
  have hη_out_1 : η_out ≤ 1 := min_le_left _ _
  have hη_out_curv : η_out * 2 * (Λ_0 + 0) ^ 2 ≤ 1 / 2 := by
    have hle : η_out ≤ 1 / (4 * Λ_0 ^ 2 + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have hden : 0 < 4 * Λ_0 ^ 2 + 1 := by positivity
    have h1 : η_out * (4 * Λ_0 ^ 2 + 1) ≤ 1 := (le_div_iff₀ hden).mp hle
    nlinarith only [h1, hη_out_pos]
  have hη_out_W : η_out * (Λ_0 + 0) * Real.sqrt 2 ≤ 1 := by
    have hle : η_out ≤ 1 / (2 * Λ_0 + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hden : 0 < 2 * Λ_0 + 1 := by positivity
    have h1 : η_out * (2 * Λ_0 + 1) ≤ 1 := (le_div_iff₀ hden).mp hle
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    have h2 : η_out * Λ_0 * Real.sqrt 2 ≤ η_out * Λ_0 * 2 :=
      mul_le_mul_of_nonneg_left hsq2 (mul_nonneg hη_out_pos.le hΛ0)
    linarith only [h1, h2, hη_out_pos]
  have hε_pos : 0 < ε_goal := by
    dsimp [ε_goal]
    have hCgt1 : (1 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 1 < C)
    linarith [Real.log_pos hCgt1]
  let c_U : ℝ := ((1 - Real.exp (-ε_goal)) / (N : ℝ)) ^ 2
  have hcU : 0 < c_U := by
    have hexp : Real.exp (-ε_goal) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hε_pos])
    have hnum : 0 < 1 - Real.exp (-ε_goal) := by linarith only [hexp]
    positivity
  let G_p1_out : ℝ := η_out * Λ_P1 * Real.sqrt 2
  let B_out1 : ℝ := 2 * G_p1_out
  let L_T1_cap : ℝ := Real.log (C : ℝ) + Real.sqrt 2 * Λ_0 * B_out1 + (Λ_0 * B_out1) ^ 2
  -- Universal active-subspace residual floor `hSub_floor_P2` for `U`
  have hSub_all : ∀ F : LogitSpace N C, ε_goal < empiricalCELoss F y →
      c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
        Real.sqrt (N : ℝ) * baseResidual (logitProb F) y i c) := fun F hF =>
    nonvacuous_witness_active_subspace_residual_floor hC hK y hε_pos F hF
  -- Check `T_1 = 2`
  have hT1_val : Nat.ceil (((0 : ℝ) - φ_ig A_0) / c_macro) + 1 = 2 := by
    have hφ0 : φ_ig A_0 = -c_macro := by
      dsimp [φ_ig, A_0, c_macro]
      have hneg : frobSq (0 - A_ign0) = frobSq A_ign0 := by
        unfold frobSq
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp
      rw [hneg]
    rw [hφ0, sub_neg_eq_add, zero_add, div_self hcmacro.ne']
    norm_num
  -- Invoke `two_phase_general_nc_bregman_discharge`!
  have hDisch := two_phase_general_nc_bregman_discharge W (le_rfl : 1 ≤ L) hN1 hC X y U A_0 b_lay W_out_0 g_hid φ_ig
    (η_hid := 1) (η_out := η_out) (δ_ig := c_macro) (C_ig := 0) (B_p1 := 2 * c_macro) (B_out1 := B_out1)
    (G_p1_hid := c_macro) (G_p1_out := G_p1_out) (c_macro := c_macro) (L_T1_cap := L_T1_cap)
    (μ_act := μ_act) (δ_0 := 0) (Λ_0 := Λ_0) (B_H2 := 0) (L_H := L_H) (B_hid2 := 0)
    (G_hid_cap := 0) (c_U := c_U) (θ_leak := 1 / 2) (ε_goal := ε_goal)
    hU zero_le_one hη_out_pos hη_out_1 hcmacro (by linarith only [hcmacro]) (by dsimp [B_out1, G_p1_out]; positivity)
    hcmacro.le (by dsimp [G_p1_out]; positivity) hcmacro hμ le_rfl hΛ0 le_rfl (by positivity)
    hcU (by norm_num) (by norm_num) hε_pos le_rfl hLH_nn le_rfl (by simp) (by linarith only [hcmacro])
    (by rw [hT1_val]; norm_num)
    (by rw [hT1_val]; dsimp [B_out1]; norm_num)
    (by
      intro _ A W_m hA_in _
      let dA := Real.sqrt (frobSq (A 0 - A_ign0))
      have hdA_nn : 0 ≤ dA := Real.sqrt_nonneg _
      let A_next : MultiStageOps m := fun ℓ => A ℓ - (1 : ℝ) • g_hid A W_m ℓ
      have hAnext0 : A_next 0 = if dA ≤ c_macro then A_ign0 else A 0 - (c_macro / dA) • (A 0 - A_ign0) := by
        dsimp [A_next, g_hid, dA]
        split_ifs
        · ext i j; simp
        · ext i j; simp
      have hstep_dist : multiStageFrobDist L A_next A ≤ c_macro := by
        unfold multiStageFrobDist
        simp only [L, Finset.range_one, Finset.sum_singleton]
        rw [hAnext0]
        split_ifs with hle
        · have hneg : frobSq (A_ign0 - A 0) = frobSq (A 0 - A_ign0) := by
            unfold frobSq; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              simp only [Matrix.sub_apply]; ring
          rw [hneg]; exact hle
        · push Not at hle
          have hdA_pos : 0 < dA := lt_trans hcmacro hle
          have hsub : A 0 - (c_macro / dA) • (A 0 - A_ign0) - A 0 = -(c_macro / dA) • (A 0 - A_ign0) := by
            ext i j; simp
          rw [hsub, frob_smul, abs_neg, abs_of_nonneg (div_nonneg hcmacro.le hdA_pos.le)]
          change (c_macro / dA) * dA ≤ c_macro
          rw [div_mul_cancel₀ _ hdA_pos.ne']
      have hstep_W : Real.sqrt (frobSq (W_m - η_out • ((H_raw A)ᵀ *
          Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw A * W_m) i' c')) y i c) - W_m)) ≤
          G_p1_out := by
        let R_raw : Matrix (Fin N) (Fin C) ℝ :=
          Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw A * W_m) i' c')) y i c
        let R_emp : Matrix (Fin N) (Fin C) ℝ :=
          Matrix.of fun i c => Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw A * W_m) i' c')) y i c
        have hsub : W_m - η_out • ((H_raw A)ᵀ * R_raw) - W_m = (-η_out) • (((1 / Real.sqrt (N : ℝ)) • H_raw A)ᵀ * R_emp) := by
          ext j c
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
            R_raw, R_emp, Matrix.of_apply, smul_eq_mul]
          have hsum : ∀ f : Fin N → ℝ, ∑ i : Fin N, H_raw A i j * f i =
              ∑ i : Fin N, 1 / Real.sqrt (N : ℝ) * H_raw A i j * (Real.sqrt (N : ℝ) * f i) := fun f =>
            Finset.sum_congr rfl fun i _ => by field_simp [hsqN]
          rw [hsum]; ring
        rw [hsub, frob_smul, abs_neg, abs_of_nonneg hη_out_pos.le]
        have hR2 : frobSq R_emp ≤ 2 := by
          have hC1 : 1 ≤ C := by omega
          have h2 := baseResidual_normSq_le_two_div hN1 hC
            (logitProb (fun i' c' => (H_raw A * W_m) i' c')) y
            (fun i c => (logitProb_pos hC1 _ i c).le) (logitProb_sum_one hC1 _)
          have heq : frobSq R_emp = (N : ℝ) * baseNormSq (baseResidual (logitProb (fun i' c' => (H_raw A * W_m) i' c')) y) := by
            unfold frobSq baseNormSq R_emp
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
            simp only [Matrix.of_apply, mul_pow, Real.sq_sqrt hN_pos.le]
          rw [heq]; exact (mul_le_mul_of_nonneg_left h2 hN_pos.le).trans_eq (by field_simp [hN_pos.ne'])
        have hH_le : Real.sqrt (frobSq ((1 / Real.sqrt (N : ℝ)) • H_raw A)) ≤ Λ_P1 := by
          have hdiff := (hLip_all A A_0).trans (mul_le_mul_of_nonneg_left hA_in hLH_nn)
          have htri := frob_add_le ((1 / Real.sqrt (N : ℝ)) • (H_raw A - H_raw A_0)) ((1 / Real.sqrt (N : ℝ)) • H_raw A_0)
          have hadd : (1 / Real.sqrt (N : ℝ)) • (H_raw A - H_raw A_0) + (1 / Real.sqrt (N : ℝ)) • H_raw A_0 =
              (1 / Real.sqrt (N : ℝ)) • H_raw A := by ext s j; simp; ring
          rw [hadd] at htri
          dsimp [Λ_P1]; linarith only [htri, hdiff]
        have hmul_le : Real.sqrt (frobSq (((1 / Real.sqrt (N : ℝ)) • H_raw A)ᵀ * R_emp)) ≤ Λ_P1 * Real.sqrt 2 := by
          have h1 : frobSq (((1 / Real.sqrt (N : ℝ)) • H_raw A)ᵀ * R_emp) ≤
              frobSq ((1 / Real.sqrt (N : ℝ)) • H_raw A) * 2 := by
            have hfm := Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge.frobSq_mul_le
              (((1 / Real.sqrt (N : ℝ)) • H_raw A)ᵀ) R_emp
            rw [frobSq_transpose] at hfm
            exact hfm.trans (mul_le_mul_of_nonneg_left hR2 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
          have hH_nn : 0 ≤ frobSq ((1 / Real.sqrt (N : ℝ)) • H_raw A) :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h2 := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_mul hH_nn] at h2
          exact h2.trans (mul_le_mul_of_nonneg_right hH_le (Real.sqrt_nonneg 2))
        simpa only [G_p1_out, mul_assoc] using mul_le_mul_of_nonneg_left hmul_le hη_out_pos.le
      refine ⟨?_, ?_, hstep_dist, hstep_W⟩
      · intro _
        by_cases hle : dA ≤ c_macro
        · left
          change 0 ≤ -Real.sqrt (frobSq (A_next 0 - A_ign0))
          rw [hAnext0]
          simp only [hle, ↓reduceIte, sub_self]
          have hz : frobSq (0 : Matrix (Fin (m 1)) (Fin (m 0)) ℝ) = 0 := by unfold frobSq; simp
          rw [hz, Real.sqrt_zero, neg_zero]
        · right
          push Not at hle
          have hdA_pos : 0 < dA := lt_trans hcmacro hle
          change c_macro ≤ -Real.sqrt (frobSq (A_next 0 - A_ign0)) - (-Real.sqrt (frobSq (A 0 - A_ign0)))
          rw [hAnext0]
          simp only [not_le.mpr hle, ↓reduceIte]
          have hsub : A 0 - (c_macro / dA) • (A 0 - A_ign0) - A_ign0 = (1 - c_macro / dA) • (A 0 - A_ign0) := by
            ext i j; simp; ring
          rw [hsub, frob_smul, abs_of_nonneg (by
            have : c_macro / dA ≤ 1 := (div_le_one hdA_pos).mpr hle.le
            linarith only [this])]
          change c_macro ≤ -((1 - c_macro / dA) * dA) - (-dA)
          have hsimp : (1 - c_macro / dA) * dA = dA - c_macro := by
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hdA_pos.ne']
          linarith only [hsimp]
      · intro hge
        have hd0 : dA = 0 := le_antisymm (by dsimp [φ_ig, dA] at hge ⊢; linarith only [hge]) hdA_nn
        change 0 ≤ -Real.sqrt (frobSq (A_next 0 - A_ign0))
        rw [hAnext0]
        have hle0 : dA ≤ c_macro := by linarith only [hd0, hcmacro]
        simp only [hle0, ↓reduceIte, sub_self]
        have hz : frobSq (0 : Matrix (Fin (m 1)) (Fin (m 0)) ℝ) = 0 := by unfold frobSq; simp
        rw [hz, Real.sqrt_zero, neg_zero])
    (by
      intro H_raw_loc A W_m _ hW_in hφ_ge
      have hd0 : Real.sqrt (frobSq (A 0 - A_ign0)) = 0 :=
        le_antisymm (by dsimp [φ_ig] at hφ_ge; linarith only [hφ_ge]) (Real.sqrt_nonneg _)
      have hA_eq : A 0 = A_ign0 := by
        have hfsq0 : frobSq (A 0 - A_ign0) = 0 := by
          have hnn_f : 0 ≤ frobSq (A 0 - A_ign0) :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have := congrArg (fun x => x ^ 2) hd0
          rw [Real.sq_sqrt hnn_f, zero_pow two_ne_zero] at this
          exact this
        ext j idx
        have h1 : ((A 0 - A_ign0) j idx) ^ 2 = 0 := by
          have hle : ((A 0 - A_ign0) j idx) ^ 2 ≤ frobSq (A 0 - A_ign0) := by
            unfold frobSq
            refine le_trans ?_ (Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun idx' _ => sq_nonneg _) (Finset.mem_univ j))
            exact Finset.single_le_sum (fun idx' _ => sq_nonneg _) (Finset.mem_univ idx)
          exact le_antisymm (hle.trans_eq hfsq0) (sq_nonneg _)
        have h2 : (A 0 - A_ign0) j idx = 0 := sq_eq_zero_iff.mp h1
        simpa [Matrix.sub_apply, sub_eq_zero] using h2
      have hH_eq : H_raw_loc A = H_raw A_ign := by
        ext s j
        unfold H_raw
        simp only [H_raw_loc, L, stageHiddenEval, Matrix.of_apply, hA_eq]
        rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold multiStageFrobDist
        simp only [Finset.range_one, Finset.sum_singleton, hA_eq, A_0, sub_zero]
        exact le_rfl
      · -- Bound `empiricalCELoss (H_raw A_ign * W_m) y ≤ L_T1_cap` via `empiricalCEBregmanLoss` at `0`
        rw [hH_eq]
        let B_ce := empiricalCEBregmanLoss hN1 hC y
        let F_m : Fin N × Fin C → ℝ := fun ic => (((1 / Real.sqrt (N : ℝ)) • H_raw A_ign) * W_m) ic.1 ic.2
        have hq := B_ce.bregman_quad_upper 0 F_m
        have hLs : B_ce.L_smooth = 2 := rfl
        rw [hLs] at hq
        have hloss0 : B_ce.loss 0 = Real.log (C : ℝ) := by
          dsimp [B_ce, empiricalCEBregmanLoss]
          unfold empiricalCELoss empiricalCELossFromProb logitProb
          simp only [mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Real.log_div one_ne_zero hC_rpos.ne', Real.log_one, zero_sub, neg_neg]
          field_simp [hN_pos.ne']
        have hlossF : B_ce.loss (0 + F_m) = empiricalCELoss (fun i c => (H_raw A_ign * W_m) i c) y := by
          rw [zero_add]
          dsimp [B_ce, empiricalCEBregmanLoss, F_m]
          congr 1; ext i c
          rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
          field_simp [hsqN]
        have hgrad0_sq : dotProduct (B_ce.grad 0) (B_ce.grad 0) ≤ 2 := by
          have hC1 : 1 ≤ C := by omega
          have h2 := baseResidual_normSq_le_two_div hN1 hC
            (logitProb (fun _ _ => (0 : ℝ))) y
            (fun i c => (logitProb_pos hC1 _ i c).le) (logitProb_sum_one hC1 _)
          have heq : dotProduct (B_ce.grad 0) (B_ce.grad 0) =
              (N : ℝ) * baseNormSq (baseResidual (logitProb (fun _ _ => (0 : ℝ))) y) := by
            dsimp [B_ce, empiricalCEBregmanLoss]
            unfold dotProduct baseNormSq
            rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
            simp only [mul_zero]
            rw [mul_mul_mul_comm, Real.mul_self_sqrt hN_pos.le]; ring
          rw [heq]; exact (mul_le_mul_of_nonneg_left h2 hN_pos.le).trans_eq (by field_simp [hN_pos.ne'])
        have hF_sq : dotProduct F_m F_m ≤ (Λ_0 * B_out1) ^ 2 := by
          have heq : dotProduct F_m F_m = frobSq (((1 / Real.sqrt (N : ℝ)) • H_raw A_ign) * W_m) := by
            unfold dotProduct frobSq F_m; rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
          rw [heq]
          have hW_sq : frobSq W_m ≤ B_out1 ^ 2 := by
            have hW' : Real.sqrt (frobSq W_m) ≤ B_out1 := by simpa [W_out_0] using hW_in
            have hW_nn : 0 ≤ frobSq W_m :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hW' 2
            rwa [Real.sq_sqrt hW_nn] at hsq
          have hfm := Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge.frobSq_mul_le
            ((1 / Real.sqrt (N : ℝ)) • H_raw A_ign) W_m
          have hΛ_sq : frobSq ((1 / Real.sqrt (N : ℝ)) • H_raw A_ign) = Λ_0 ^ 2 :=
            (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
          rw [hΛ_sq] at hfm
          exact hfm.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hW_sq (sq_nonneg _))
        have hlin : dotProduct (B_ce.grad 0) F_m ≤ Real.sqrt 2 * Λ_0 * B_out1 := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin C)) (B_ce.grad 0) F_m
          have hsq : (dotProduct (B_ce.grad 0) F_m) ^ 2 ≤ 2 * (Λ_0 * B_out1) ^ 2 := by
            have h1 : (dotProduct (B_ce.grad 0) F_m) ^ 2 ≤ dotProduct (B_ce.grad 0) (B_ce.grad 0) * dotProduct F_m F_m := by
              simpa only [dotProduct, sq] using hcs
            exact h1.trans (mul_le_mul hgrad0_sq hF_sq (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num))
          have habs : dotProduct (B_ce.grad 0) F_m ≤ Real.sqrt (2 * (Λ_0 * B_out1) ^ 2) :=
            (le_abs_self (dotProduct (B_ce.grad 0) F_m)).trans (by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_nonneg hΛ0 (by dsimp [B_out1, G_p1_out]; positivity))] at habs
          linarith only [habs]
        rw [hloss0, hlossF] at hq
        dsimp [L_T1_cap]
        linarith only [hq, hlin, hF_sq]
      · rw [hH_eq]; exact hCoerc_ign
      · intro Z; rw [hH_eq, hH_ign_in_U, sub_self, Matrix.transpose_zero, Matrix.zero_mul]
        have hz : frobSq (0 : Matrix (Fin (m L)) (Fin C) ℝ) = 0 := by unfold frobSq; simp
        simp [hz]
      · intro G; rw [hH_eq]
        have hΛ_sq : frobSq ((1 / Real.sqrt (N : ℝ)) • H_raw A_ign) = Λ_0 ^ 2 :=
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
        rw [← hΛ_sq]
        exact Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge.frobSq_mul_le _ G)
    (by simp; positivity)
    (fun A₁ A₂ _ _ => hLip_all A₁ A₂)
    (by
      intro _ _ A W_m _ _ hφ_ge
      have hd0 : Real.sqrt (frobSq (A 0 - A_ign0)) = 0 :=
        le_antisymm (by dsimp [φ_ig] at hφ_ge; linarith only [hφ_ge]) (Real.sqrt_nonneg _)
      have hA_eq : A 0 = A_ign0 := by
        have hfsq0 : frobSq (A 0 - A_ign0) = 0 := by
          have hnn_f : 0 ≤ frobSq (A 0 - A_ign0) :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have := congrArg (fun x => x ^ 2) hd0
          rw [Real.sq_sqrt hnn_f, zero_pow two_ne_zero] at this
          exact this
        ext j idx
        have h1 : ((A 0 - A_ign0) j idx) ^ 2 = 0 := by
          have hle : ((A 0 - A_ign0) j idx) ^ 2 ≤ frobSq (A 0 - A_ign0) := by
            unfold frobSq
            refine le_trans ?_ (Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun idx' _ => sq_nonneg _) (Finset.mem_univ j))
            exact Finset.single_le_sum (fun idx' _ => sq_nonneg _) (Finset.mem_univ idx)
          exact le_antisymm (hle.trans_eq hfsq0) (sq_nonneg _)
        simpa [Matrix.sub_apply, sub_eq_zero] using sq_eq_zero_iff.mp h1
      have hg0 : g_hid A W_m 0 = 0 := by
        dsimp [g_hid]
        rw [hA_eq, sub_self]
        have hz : frobSq (0 : Matrix (Fin (m 1)) (Fin (m 0)) ℝ) = 0 := by unfold frobSq; simp
        rw [hz, Real.sqrt_zero]
        simp only [hcmacro.le, ↓reduceIte]
      constructor
      · simp only [Finset.range_one, Finset.sum_singleton, hg0]
        have hz : frobSq (0 : Matrix (Fin (m 1)) (Fin (m 0)) ℝ) = 0 := by unfold frobSq; simp
        rw [hz, Real.sqrt_zero]
      · dsimp [φ_ig]
        rw [hg0, smul_zero, sub_zero, hA_eq, sub_self]
        have hz : frobSq (0 : Matrix (Fin (m 1)) (Fin (m 0)) ℝ) = 0 := by unfold frobSq; simp
        rw [hz, Real.sqrt_zero, neg_zero])
    (fun A W_m _ _ hlt => hSub_all (fun i c => (H_raw A * W_m) i c) hlt)
    hη_out_curv hη_out_W
    (by simp) (by simp; positivity) (by simp; positivity)
  obtain ⟨_, _, _, τ_star, hT1_le, _, hτ_loss, _, _, _, _, _, _, _, hτ_ne, _, _⟩ := hDisch
  rw [hT1_val] at hT1_le
  refine ⟨A_0, b_lay, W_out_0, g_hid, 1, η_out, zero_le_one, hη_out_pos, hη_out_1, hε_pos, ?_,
    τ_star, hT1_le, hτ_loss, hτ_ne⟩
  -- `loss_t 0 = Real.log C > Real.log C / 2 = ε_goal`
  have hL0_eq : empiricalCELoss (fun i c => (H_raw A_0 * W_out_0) i c) y = Real.log (C : ℝ) := by
    unfold empiricalCELoss empiricalCELossFromProb logitProb
    simp only [W_out_0, Matrix.mul_zero, Matrix.zero_apply, Real.exp_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Real.log_div one_ne_zero hC_rpos.ne',
      Real.log_one, zero_sub, neg_neg]
    field_simp [hN_pos.ne']
  change ε_goal < empiricalCELoss (fun i c => (H_raw A_0 * W_out_0) i c) y
  rw [hL0_eq]
  have hlog_pos : 0 < Real.log (C : ℝ) := by
    dsimp [ε_goal] at hε_pos
    linarith only [hε_pos]
  dsimp [ε_goal]
  linarith only [hlog_pos]


end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
