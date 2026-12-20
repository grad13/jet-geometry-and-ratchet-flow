module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCWiring.OrthogonalThreeSplit

/-!
# `GeneralNCWiring.ActiveBulkMarkov`

Step 2: `N`-free sample-averaged `ℓ_2`-Markov active bulk across heterogeneous widths
(`generalStageRmsBound`, `general_stage_sample_avg_energy_and_centroid_bound`,
`general_stage_sample_avg_markov_active_bulk`, `bareMLP_sample_avg_markov_active_bulk`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_zero vecNorm_smul
    vecNorm_add_le vecNorm_sub_le dotProduct_le_vecNorm_mul)
open Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
  (weightedLSE lse_bregman_nonneg_0p10 lse_quad_upper_0p10)
open Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
  (HasClassMargin)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
  (m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.MiniBatchLaplacianVariance
  (powersetCard_linear_avg powersetCard_centered_sq_avg)
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel

noncomputable section
set_option autoImplicit false

/-! ## Section 2 — Step 2: `N`-Free Sample-Averaged `ℓ_2`-Markov Active Bulk Across Heterogeneous Widths -/

/-- Heterogeneous-width `N`-free sample-averaged stage pre-activation RMS recursion across
arbitrary linear stage operators (`m : ℕ → ℕ`, operator gains `G_stage`, bias-centering bounds `B_dc`). -/
def generalStageRmsBound (L_σ : ℝ) (m : ℕ → ℕ) (G_stage B_dc : ℕ → ℝ) (B_0 : ℝ) : ℕ → ℝ
  | 0 => B_0
  | ℓ + 1 =>
      L_σ * G_stage ℓ * Real.sqrt ((m ℓ : ℝ) / (m (ℓ + 1) : ℝ)) *
        generalStageRmsBound L_σ m G_stage B_dc B_0 ℓ + B_dc ℓ

lemma generalStageRmsBound_nonneg {L_σ : ℝ} (m : ℕ → ℕ) (G_stage B_dc : ℕ → ℝ) {B_0 : ℝ}
    (hL : 0 ≤ L_σ) (hB0 : 0 ≤ B_0) :
    ∀ ℓ : ℕ, (∀ q < ℓ, 0 ≤ G_stage q) → (∀ q < ℓ, 0 ≤ B_dc q) →
      0 ≤ generalStageRmsBound L_σ m G_stage B_dc B_0 ℓ
  | 0, _, _ => hB0
  | ℓ + 1, hG, hB =>
      add_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg hL (hG ℓ (Nat.lt_succ_self ℓ))) (Real.sqrt_nonneg _))
          (generalStageRmsBound_nonneg m G_stage B_dc hL hB0 ℓ
            (fun q hq => hG q (lt_trans hq (Nat.lt_succ_self ℓ)))
            (fun q hq => hB q (lt_trans hq (Nat.lt_succ_self ℓ)))))
        (hB ℓ (Nat.lt_succ_self ℓ))

lemma generalStageRmsBound_const_width (L_σ G_hid B_dc B_0 : ℝ) {m : ℕ} (hm : 0 < m) :
    ∀ ℓ : ℕ, generalStageRmsBound L_σ (fun _ => m) (fun _ => G_hid) (fun _ => B_dc) B_0 ℓ =
      bareMLPZTraceRmsBound L_σ G_hid B_dc B_0 ℓ
  | 0 => rfl
  | ℓ + 1 => by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [generalStageRmsBound, bareMLPZTraceRmsBound, div_self hm_ne, Real.sqrt_one, mul_one]
    rw [generalStageRmsBound_const_width L_σ G_hid B_dc B_0 hm ℓ]

private lemma avg_add_sq_le_of_avg_sq {N : ℕ} (hN : 1 ≤ N) (x a : Fin N → ℝ) {A b : ℝ}
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hx_nn : ∀ s : Fin N, 0 ≤ x s) (ha_nn : ∀ s : Fin N, 0 ≤ a s)
    (hx_le : ∀ s : Fin N, x s ≤ a s + b)
    (ha_sq : (1 / (N : ℝ)) * ∑ s : Fin N, (a s) ^ 2 ≤ A ^ 2) :
    (1 / (N : ℝ)) * ∑ s : Fin N, (x s) ^ 2 ≤ (A + b) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun _ => (1 : ℝ)) a
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hcs
  have hmean_sq : ((1 / (N : ℝ)) * ∑ s : Fin N, a s) ^ 2 ≤ A ^ 2 := by
    have hdiv : ((∑ s : Fin N, a s) / (N : ℝ)) ^ 2 ≤ (1 / (N : ℝ)) * ∑ s : Fin N, (a s) ^ 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hN_pos)]
      calc (∑ s : Fin N, a s) ^ 2 ≤ (N : ℝ) * ∑ s : Fin N, (a s) ^ 2 := hcs
        _ = (1 / (N : ℝ)) * (∑ s : Fin N, (a s) ^ 2) * (N : ℝ) ^ 2 := by field_simp [hN_pos.ne']
    have hdiv' : ((1 / (N : ℝ)) * ∑ s : Fin N, a s) ^ 2 ≤ (1 / (N : ℝ)) * ∑ s : Fin N, (a s) ^ 2 := by
      simpa [one_div, inv_mul_eq_div] using hdiv
    exact hdiv'.trans ha_sq
  have hmean_le : (1 / (N : ℝ)) * ∑ s : Fin N, a s ≤ A := by
    have hnn : 0 ≤ (1 / (N : ℝ)) * ∑ s : Fin N, a s :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => ha_nn s)
    exact (Real.sqrt_sq hnn).symm.trans_le ((Real.sqrt_le_sqrt hmean_sq).trans_eq (Real.sqrt_sq hA))
  have hpt : ∀ s : Fin N, (x s) ^ 2 ≤ (a s) ^ 2 + 2 * b * a s + b ^ 2 := fun s =>
    (pow_le_pow_left₀ (hx_nn s) (hx_le s) 2).trans_eq (by ring)
  calc (1 / (N : ℝ)) * ∑ s : Fin N, (x s) ^ 2
      ≤ (1 / (N : ℝ)) * ∑ s : Fin N, ((a s) ^ 2 + 2 * b * a s + b ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hpt s) (by positivity)
    _ = (1 / (N : ℝ)) * ∑ s : Fin N, (a s) ^ 2 + 2 * b * ((1 / (N : ℝ)) * ∑ s : Fin N, a s) + b ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']
    _ ≤ A ^ 2 + 2 * b * A + b ^ 2 := by nlinarith
    _ = (A + b) ^ 2 := by ring

/-- Arbitrary-center `N`-free sample-averaged `L^2(μ)` pre-activation energy recursion and
valley-centroid closeness bound across heterogeneous widths `m : ℕ → ℕ` and arbitrary `(M1)` linear
stage operators `(A_in, A_stage)` with trainable biases `(b_in, b_stage)`. -/
theorem general_stage_sample_avg_energy_and_centroid_bound
    (W : OrderKJetMotherWavelet) (z_2 : ℝ) {d C N : ℕ} (hN : 1 ≤ N)
    {m : ℕ → ℕ} (A_in : (Fin d → ℝ) →ₗ[ℝ] (Fin (m 0) → ℝ)) (b_in : Fin (m 0) → ℝ)
    (A_stage : ∀ ℓ : ℕ, (Fin (m ℓ) → ℝ) →ₗ[ℝ] (Fin (m (ℓ + 1)) → ℝ))
    (b_stage : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) (ℓ : ℕ)
    {R_X G_in B_dc0 π_min r_cut ρ_out : ℝ} (G_stage B_dc : ℕ → ℝ)
    (hRX : 0 ≤ R_X) (hGin : 0 ≤ G_in) (hBdc0 : 0 ≤ B_dc0)
    (hG : ∀ q < ℓ, 0 ≤ G_stage q) (hBdc : ∀ q < ℓ, 0 ≤ B_dc q)
    (hπ : 0 < π_min) (hrcut : 0 < r_cut)
    (hNc : ∀ c : Fin C, π_min * (N : ℝ) ≤ (valleyCard y c : ℝ))
    (hX : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ R_X ^ 2)
    (hAin_op : ∀ v : Fin d → ℝ, vecNorm (A_in v) ≤ G_in * vecNorm v)
    (hA_op : ∀ q < ℓ, ∀ v : Fin (m q) → ℝ, vecNorm (A_stage q v) ≤ G_stage q * vecNorm v)
    (hb_in : vecNorm (fun j => b_in j - z_2) ≤ B_dc0 * Real.sqrt (m 0 : ℝ))
    (hb_stage : ∀ q < ℓ,
      vecNorm (fun i => b_stage q i - (z_2 - A_stage q (fun _ => W.σ z_2) i)) ≤
        B_dc q * Real.sqrt (m (q + 1) : ℝ)) :
    let E_bar : Fin (m ℓ) → ℝ := fun j =>
      (1 / (N : ℝ)) * ∑ s : Fin N,
        (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) ℓ j - z_2) ^ 2
    let B_rms := generalStageRmsBound W.L_σ m G_stage B_dc (G_in * R_X / Real.sqrt (m 0 : ℝ) + B_dc0) ℓ
    let S_avg : Finset (Fin (m ℓ)) := Finset.univ.filter (fun j => r_cut ^ 2 < E_bar j)
    let z_bar_c : Fin C → Fin (m ℓ) → ℝ := fun c j =>
      valleyAvg y (fun s => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) ℓ j) c
    ∑ j : Fin (m ℓ), E_bar j ≤ (m ℓ : ℝ) * B_rms ^ 2 ∧
    ((B_rms / r_cut) ^ 2 ≤ ρ_out →
      (S_avg.card : ℝ) ≤ ρ_out * (m ℓ : ℝ) ∧
      (1 - ρ_out) * (m ℓ : ℝ) ≤ ((Finset.univ \ S_avg).card : ℝ)) ∧
    (∀ j : Fin (m ℓ), j ∉ S_avg → ∀ c : Fin C, |z_bar_c c j - z_2| ≤ r_cut / Real.sqrt π_min) := by
  intro E_bar B_rms S_avg z_bar_c
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hrec : ∀ q : ℕ, q ≤ ℓ →
      ∑ j : Fin (m q), ((1 / (N : ℝ)) * ∑ s : Fin N,
        (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) q j - z_2) ^ 2) ≤
      (m q : ℝ) * (generalStageRmsBound W.L_σ m G_stage B_dc
        (G_in * R_X / Real.sqrt (m 0 : ℝ) + B_dc0) q) ^ 2 := by
    intro q hq
    induction q with
    | zero =>
      by_cases hm0 : m 0 = 0
      · simp [hm0]
      · have hm0_pos : (0 : ℝ) < (m 0 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hsq_m0 : Real.sqrt (m 0 : ℝ) ^ 2 = (m 0 : ℝ) := Real.sq_sqrt hm0_pos.le
        have hsum_eq : ∑ j : Fin (m 0), ((1 / (N : ℝ)) * ∑ s : Fin N,
              (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) 0 j - z_2) ^ 2) =
            (1 / (N : ℝ)) * ∑ s : Fin N,
              (vecNorm (fun j => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) 0 j - z_2)) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          refine congrArg ((1 / (N : ℝ)) * ·) (Finset.sum_congr rfl fun s _ => ?_)
          exact (sq_vecNorm _).symm
        rw [hsum_eq]
        have havg := avg_add_sq_le_of_avg_sq hN
          (fun s => vecNorm (fun j => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) 0 j - z_2))
          (fun s => G_in * vecNorm (X s)) (A := G_in * R_X) (b := B_dc0 * Real.sqrt (m 0 : ℝ))
          (mul_nonneg hGin hRX) (mul_nonneg hBdc0 (Real.sqrt_nonneg _))
          (fun _ => vecNorm_nonneg _) (fun s => mul_nonneg hGin (vecNorm_nonneg _))
          (fun s => by
            have hsplit : (fun j => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) 0 j - z_2) =
                A_in (X s) + (fun j => b_in j - z_2) := by
              ext j; simp [generalStageZTrace]; ring
            rw [hsplit]
            exact (vecNorm_add_le _ _).trans (add_le_add (hAin_op (X s)) hb_in))
          (by
            simp_rw [mul_pow, sq_vecNorm, ← Finset.mul_sum]
            rw [show (1 / (N : ℝ)) * (G_in ^ 2 * ∑ s : Fin N, vecNormSq (X s)) =
              G_in ^ 2 * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s)) by ring]
            exact (mul_le_mul_of_nonneg_left hX (sq_nonneg G_in)).trans_eq (by ring))
        refine havg.trans_eq ?_
        dsimp [generalStageRmsBound]
        rw [show G_in * R_X + B_dc0 * Real.sqrt (m 0 : ℝ) =
          Real.sqrt (m 0 : ℝ) * (G_in * R_X / Real.sqrt (m 0 : ℝ) + B_dc0) by
            field_simp [Real.sqrt_ne_zero'.mpr hm0_pos], mul_pow, hsq_m0]
    | succ q ih =>
      have hq_lt : q < ℓ := Nat.lt_of_succ_le hq
      have ih_q := ih (Nat.le_of_succ_le hq)
      by_cases hmq : m (q + 1) = 0
      · simp [hmq]
      · have hmq_pos : (0 : ℝ) < (m (q + 1) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmq)
        have hsq_mq : Real.sqrt (m (q + 1) : ℝ) ^ 2 = (m (q + 1) : ℝ) := Real.sq_sqrt hmq_pos.le
        have hB_q_nn : 0 ≤ generalStageRmsBound W.L_σ m G_stage B_dc
            (G_in * R_X / Real.sqrt (m 0 : ℝ) + B_dc0) q :=
          generalStageRmsBound_nonneg m G_stage B_dc W.hL_pos.le (by positivity) q
            (fun r hr => hG r (lt_trans hr hq_lt)) (fun r hr => hBdc r (lt_trans hr hq_lt))
        have hsum_eq : ∑ j : Fin (m (q + 1)), ((1 / (N : ℝ)) * ∑ s : Fin N,
              (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) (q + 1) j - z_2) ^ 2) =
            (1 / (N : ℝ)) * ∑ s : Fin N,
              (vecNorm (fun j => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) (q + 1) j - z_2)) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          exact congrArg ((1 / (N : ℝ)) * ·) (Finset.sum_congr rfl fun s _ => (sq_vecNorm _).symm)
        have hih_eq : (1 / (N : ℝ)) * ∑ s : Fin N,
              (G_stage q * W.L_σ * vecNorm (fun j => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) q j - z_2)) ^ 2 ≤
            (G_stage q * W.L_σ * (Real.sqrt (m q : ℝ) *
              generalStageRmsBound W.L_σ m G_stage B_dc (G_in * R_X / Real.sqrt (m 0 : ℝ) + B_dc0) q)) ^ 2 := by
          have hsq : ∑ s : Fin N, (G_stage q * W.L_σ *
                vecNorm (fun j => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) q j - z_2)) ^ 2 =
              (G_stage q * W.L_σ) ^ 2 * ∑ s : Fin N,
                vecNormSq (fun j => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) q j - z_2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by rw [mul_pow, sq_vecNorm]
          rw [hsq]
          have hswap : (1 / (N : ℝ)) * ((G_stage q * W.L_σ) ^ 2 * ∑ s : Fin N,
                vecNormSq (fun j => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) q j - z_2)) =
              (G_stage q * W.L_σ) ^ 2 * ∑ j : Fin (m q), ((1 / (N : ℝ)) * ∑ s : Fin N,
                (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) q j - z_2) ^ 2) := by
            unfold vecNormSq
            rw [Finset.sum_comm, mul_left_comm, Finset.mul_sum]
          rw [hswap]
          refine (mul_le_mul_of_nonneg_left ih_q (sq_nonneg _)).trans_eq ?_
          simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        rw [hsum_eq]
        have havg := avg_add_sq_le_of_avg_sq hN
          (fun s => vecNorm (fun j => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) (q + 1) j - z_2))
          (fun s => G_stage q * W.L_σ *
            vecNorm (fun j => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) q j - z_2))
          (A := G_stage q * W.L_σ * (Real.sqrt (m q : ℝ) *
            generalStageRmsBound W.L_σ m G_stage B_dc (G_in * R_X / Real.sqrt (m 0 : ℝ) + B_dc0) q))
          (b := B_dc q * Real.sqrt (m (q + 1) : ℝ))
          (mul_nonneg (mul_nonneg (hG q hq_lt) W.hL_pos.le) (mul_nonneg (Real.sqrt_nonneg _) hB_q_nn))
          (mul_nonneg (hBdc q hq_lt) (Real.sqrt_nonneg _))
          (fun _ => vecNorm_nonneg _)
          (fun s => mul_nonneg (mul_nonneg (hG q hq_lt) W.hL_pos.le) (vecNorm_nonneg _))
          (fun s => by
            let δh : Fin (m q) → ℝ := fun j =>
              W.σ (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) q j) - W.σ z_2
            let dc : Fin (m (q + 1)) → ℝ := fun i =>
              b_stage q i - (z_2 - A_stage q (fun _ => W.σ z_2) i)
            have hsplit : (fun i => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) (q + 1) i - z_2) =
                A_stage q δh + dc := by
              ext i
              have hmap : A_stage q δh = A_stage q (fun j => W.σ (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) q j)) -
                  A_stage q (fun _ => W.σ z_2) := by
                change A_stage q ((fun j => W.σ (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) q j)) - fun _ => W.σ z_2) = _
                exact map_sub (A_stage q) _ _
              simp only [generalStageZTrace, Pi.add_apply, hmap, Pi.sub_apply, dc]; ring
            have hδh_vn : vecNorm δh ≤ W.L_σ *
                vecNorm (fun j => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) q j - z_2) := by
              have hsq : vecNormSq δh ≤ W.L_σ ^ 2 *
                  vecNormSq (fun j => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) q j - z_2) := by
                unfold vecNormSq δh; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
                have hl := W.hσ_lip (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) q j) z_2
                rw [← sq_abs (W.σ _ - W.σ z_2), ← sq_abs (_ - z_2), ← mul_pow]
                exact pow_le_pow_left₀ (abs_nonneg _) hl 2
              exact (Real.sqrt_le_sqrt hsq).trans_eq
                (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq W.hL_pos.le]; rfl)
            have hA := (hA_op q hq_lt δh).trans (mul_le_mul_of_nonneg_left hδh_vn (hG q hq_lt))
            rw [hsplit]
            exact (vecNorm_add_le _ _).trans (add_le_add (hA.trans_eq (by ring)) (hb_stage q hq_lt)))
          hih_eq
        refine havg.trans_eq ?_
        dsimp [generalStageRmsBound]
        have hsqrt_div : Real.sqrt (m (q + 1) : ℝ) * Real.sqrt ((m q : ℝ) / (m (q + 1) : ℝ)) =
            Real.sqrt (m q : ℝ) := by
          rw [Real.sqrt_div (Nat.cast_nonneg _), mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hmq_pos)]
        rw [show G_stage q * W.L_σ * (Real.sqrt (m q : ℝ) *
              generalStageRmsBound W.L_σ m G_stage B_dc (G_in * R_X / Real.sqrt (m 0 : ℝ) + B_dc0) q) +
            B_dc q * Real.sqrt (m (q + 1) : ℝ) =
          Real.sqrt (m (q + 1) : ℝ) * (W.L_σ * G_stage q * Real.sqrt ((m q : ℝ) / (m (q + 1) : ℝ)) *
            generalStageRmsBound W.L_σ m G_stage B_dc (G_in * R_X / Real.sqrt (m 0 : ℝ) + B_dc0) q + B_dc q) by
            rw [← hsqrt_div]; ring, mul_pow, hsq_mq]
  have hE_le := hrec ℓ le_rfl
  have hcard : (B_rms / r_cut) ^ 2 ≤ ρ_out →
      (S_avg.card : ℝ) ≤ ρ_out * (m ℓ : ℝ) ∧
      (1 - ρ_out) * (m ℓ : ℝ) ≤ ((Finset.univ \ S_avg).card : ℝ) := by
    intro hρ
    have hmul : (S_avg.card : ℝ) * r_cut ^ 2 ≤ (m ℓ : ℝ) * B_rms ^ 2 := by
      calc (S_avg.card : ℝ) * r_cut ^ 2 = ∑ _j ∈ S_avg, r_cut ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S_avg, E_bar j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le
        _ ≤ ∑ j : Fin (m ℓ), E_bar j := Finset.sum_le_univ_sum_of_nonneg fun j =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ (m ℓ : ℝ) * B_rms ^ 2 := hE_le
    have hS_le : (S_avg.card : ℝ) ≤ ρ_out * (m ℓ : ℝ) := by
      have hdiv : (S_avg.card : ℝ) ≤ (B_rms / r_cut) ^ 2 * (m ℓ : ℝ) := by
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hrcut)]
        exact hmul.trans_eq (mul_comm _ _)
      exact hdiv.trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _))
    have hcomp : ((Finset.univ \ S_avg).card : ℝ) + (S_avg.card : ℝ) = (m ℓ : ℝ) := by
      exact_mod_cast (by simpa [Finset.compl_eq_univ_sdiff, Fintype.card_fin, add_comm] using
        Finset.card_add_card_compl S_avg : (Finset.univ \ S_avg).card + S_avg.card = m ℓ)
    exact ⟨hS_le, by linarith⟩
  refine ⟨hE_le, hcard, fun j hj c => ?_⟩
  have hj_le : E_bar j ≤ r_cut ^ 2 := not_lt.mp fun hlt => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
  have hNc_pos : (0 : ℝ) < (valleyCard y c : ℝ) := lt_of_lt_of_le (mul_pos hπ hN_pos) (hNc c)
  have hdiff_eq : z_bar_c c j - z_2 = (1 / (valleyCard y c : ℝ)) * ∑ s ∈ valleyFinset y c,
      (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) ℓ j - z_2) := by
    dsimp [z_bar_c, valleyAvg]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      show (valleyFinset y c).card = valleyCard y c from rfl, mul_sub]
    field_simp [hNc_pos.ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (valleyFinset y c) (fun _ => (1 : ℝ))
    (fun s => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) ℓ j - z_2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsub_sum : ∑ s ∈ valleyFinset y c,
        (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) ℓ j - z_2) ^ 2 ≤
      (N : ℝ) * E_bar j := by
    have h1 := Finset.sum_le_univ_sum_of_nonneg (s := valleyFinset y c)
      (f := fun s => (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) ℓ j - z_2) ^ 2)
      (fun _ => sq_nonneg _)
    refine h1.trans_eq ?_
    dsimp [E_bar]; field_simp [hN_pos.ne']
  have hsq : (z_bar_c c j - z_2) ^ 2 ≤ (r_cut / Real.sqrt π_min) ^ 2 := by
    rw [hdiff_eq, mul_pow, one_div, inv_pow]
    have h1 : (∑ s ∈ valleyFinset y c,
          (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) ℓ j - z_2)) ^ 2 /
          (valleyCard y c : ℝ) ^ 2 ≤ ((N : ℝ) / (valleyCard y c : ℝ)) * E_bar j := by
      rw [div_le_iff₀ (sq_pos_of_pos hNc_pos)]
      calc (∑ s ∈ valleyFinset y c,
              (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) ℓ j - z_2)) ^ 2
          ≤ (valleyCard y c : ℝ) * ((N : ℝ) * E_bar j) :=
            hcs.trans (mul_le_mul_of_nonneg_left hsub_sum (Nat.cast_nonneg _))
        _ = (N : ℝ) / (valleyCard y c : ℝ) * E_bar j * (valleyCard y c : ℝ) ^ 2 := by
            field_simp [hNc_pos.ne']
    have hrat : (N : ℝ) / (valleyCard y c : ℝ) ≤ 1 / π_min := by
      rw [div_le_div_iff₀ hNc_pos hπ, one_mul]; linarith [hNc c]
    have hE_nn : 0 ≤ E_bar j := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc ((valleyCard y c : ℝ) ^ 2)⁻¹ * (∑ s ∈ valleyFinset y c,
            (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) ℓ j - z_2)) ^ 2
        = (∑ s ∈ valleyFinset y c,
            (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) ℓ j - z_2)) ^ 2 /
          (valleyCard y c : ℝ) ^ 2 := by ring
      _ ≤ ((N : ℝ) / (valleyCard y c : ℝ)) * E_bar j := h1
      _ ≤ (1 / π_min) * r_cut ^ 2 := mul_le_mul hrat hj_le hE_nn (by positivity)
      _ = (r_cut / Real.sqrt π_min) ^ 2 := by rw [div_pow, Real.sq_sqrt hπ.le]; ring
  rw [← Real.sqrt_sq (div_nonneg hrcut.le (Real.sqrt_nonneg _))]
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

/-- **Step 2 (`general_stage_sample_avg_markov_active_bulk`)**: General `(M1)+(M2)` `N`-free
sample-averaged `ℓ_2`-Markov active-bulk theorem across heterogeneous widths `m : ℕ → ℕ` and
arbitrary linear stage operators (`0` Euclidean small-ball assumption, arbitrary valley diameter).
Simultaneously guarantees `w_min ≤ symSecant W.σ W.h (z_bar_c c j)` across all `C` class valley
centroids and `(1 - ρ_out) m_ℓ` good neurons when `r_cut / √π_min ≤ r_act`. -/
theorem general_stage_sample_avg_markov_active_bulk
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {d C N : ℕ} (hN : 1 ≤ N)
    {m : ℕ → ℕ} (A_in : (Fin d → ℝ) →ₗ[ℝ] (Fin (m 0) → ℝ)) (b_in : Fin (m 0) → ℝ)
    (A_stage : ∀ ℓ : ℕ, (Fin (m ℓ) → ℝ) →ₗ[ℝ] (Fin (m (ℓ + 1)) → ℝ))
    (b_stage : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) (ℓ : ℕ)
    {R_X G_in B_dc0 π_min r_cut ρ_out : ℝ} (G_stage B_dc : ℕ → ℝ)
    (hRX : 0 ≤ R_X) (hGin : 0 ≤ G_in) (hBdc0 : 0 ≤ B_dc0)
    (hG : ∀ q < ℓ, 0 ≤ G_stage q) (hBdc : ∀ q < ℓ, 0 ≤ B_dc q)
    (hπ : 0 < π_min) (hrcut : 0 < r_cut)
    (hNc : ∀ c : Fin C, π_min * (N : ℝ) ≤ (valleyCard y c : ℝ))
    (hX : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ R_X ^ 2)
    (hAin_op : ∀ v : Fin d → ℝ, vecNorm (A_in v) ≤ G_in * vecNorm v)
    (hA_op : ∀ q < ℓ, ∀ v : Fin (m q) → ℝ, vecNorm (A_stage q v) ≤ G_stage q * vecNorm v)
    (hb_in : vecNorm (fun j => b_in j - m2ActiveCenter W hz_star) ≤ B_dc0 * Real.sqrt (m 0 : ℝ))
    (hb_stage : ∀ q < ℓ,
      vecNorm (fun i => b_stage q i -
          (m2ActiveCenter W hz_star - A_stage q (fun _ => W.σ (m2ActiveCenter W hz_star)) i)) ≤
        B_dc q * Real.sqrt (m (q + 1) : ℝ)) :
    let z_2 := m2ActiveCenter W hz_star
    let w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    let E_bar : Fin (m ℓ) → ℝ := fun j =>
      (1 / (N : ℝ)) * ∑ s : Fin N,
        (generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) ℓ j - z_2) ^ 2
    let B_rms := generalStageRmsBound W.L_σ m G_stage B_dc (G_in * R_X / Real.sqrt (m 0 : ℝ) + B_dc0) ℓ
    let S_avg : Finset (Fin (m ℓ)) := Finset.univ.filter (fun j => r_cut ^ 2 < E_bar j)
    let z_bar_c : Fin C → Fin (m ℓ) → ℝ := fun c j =>
      valleyAvg y (fun s => generalStageZTrace W.σ A_in b_in A_stage b_stage (X s) ℓ j) c
    ∑ j : Fin (m ℓ), E_bar j ≤ (m ℓ : ℝ) * B_rms ^ 2 ∧
    ((B_rms / r_cut) ^ 2 ≤ ρ_out →
      (S_avg.card : ℝ) ≤ ρ_out * (m ℓ : ℝ) ∧
      (1 - ρ_out) * (m ℓ : ℝ) ≤ ((Finset.univ \ S_avg).card : ℝ)) ∧
    (∀ j : Fin (m ℓ), j ∉ S_avg → ∀ c : Fin C, |z_bar_c c j - z_2| ≤ r_cut / Real.sqrt π_min) ∧
    (r_cut / Real.sqrt π_min ≤ r_act →
      ∀ j : Fin (m ℓ), j ∉ S_avg → ∀ c : Fin C, w_min ≤ symSecant W.σ W.h (z_bar_c c j)) := by
  intro z_2 w_min r_act E_bar B_rms S_avg z_bar_c
  obtain ⟨_, _, _, _, _, _, hball⟩ := m2ActiveCenter_spec W hz_star
  have hbase := general_stage_sample_avg_energy_and_centroid_bound W z_2 hN A_in b_in A_stage b_stage
    X y ℓ (ρ_out := ρ_out) G_stage B_dc hRX hGin hBdc0 hG hBdc hπ hrcut hNc hX hAin_op hA_op
    hb_in hb_stage
  refine ⟨hbase.1, hbase.2.1, hbase.2.2, fun hr_act j hj c => ?_⟩
  exact hball (z_bar_c c j) ((hbase.2.2 j hj c).trans hr_act)

/-- Concrete dense-MLP specialization of `general_stage_sample_avg_markov_active_bulk` for
`BareMLPParam k m d C`. -/
theorem bareMLP_sample_avg_markov_active_bulk
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {k m d C N : ℕ} (hm : 0 < m) (hN : 1 ≤ N)
    (θ : BareMLPParam k m d C) (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C)
    {R_X G_1 G_hid B_dc0 B_dc π_min r_cut ρ_out : ℝ}
    (hRX : 0 ≤ R_X) (hG1 : 0 ≤ G_1) (hGhid : 0 ≤ G_hid) (hBdc0 : 0 ≤ B_dc0) (hBdc : 0 ≤ B_dc)
    (hπ : 0 < π_min) (hrcut : 0 < r_cut)
    (hNc : ∀ c : Fin C, π_min * (N : ℝ) ≤ (valleyCard y c : ℝ))
    (hX : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ R_X ^ 2)
    (hW1 : ∀ v : Fin d → ℝ, vecNorm (θ.W₁ *ᵥ v) ≤ G_1 * vecNorm v)
    (hWhid : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm (θ.W_hid ℓ *ᵥ v) ≤ G_hid * vecNorm v)
    (hb1 : vecNorm (fun j => θ.b₁ j - m2ActiveCenter W hz_star) ≤ B_dc0 * Real.sqrt (m : ℝ))
    (hbhid : ∀ ℓ : Fin (k + 1),
      vecNorm (fun i => θ.b_hid ℓ i -
          (m2ActiveCenter W hz_star - (θ.W_hid ℓ *ᵥ (fun _ => W.σ (m2ActiveCenter W hz_star))) i)) ≤
        B_dc * Real.sqrt (m : ℝ))
    (ℓ : Fin (k + 2)) :
    let z_2 := m2ActiveCenter W hz_star
    let w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    let E_bar : Fin m → ℝ := fun j =>
      (1 / (N : ℝ)) * ∑ s : Fin N, (bareMLPZTrace W.σ θ (X s) ℓ j - z_2) ^ 2
    let B_rms := bareMLPZTraceRmsBound W.L_σ G_hid B_dc (G_1 * R_X / Real.sqrt (m : ℝ) + B_dc0) ℓ.val
    let S_avg : Finset (Fin m) := Finset.univ.filter (fun j => r_cut ^ 2 < E_bar j)
    let z_bar_c : Fin C → Fin m → ℝ := fun c j =>
      valleyAvg y (fun s => bareMLPZTrace W.σ θ (X s) ℓ j) c
    ∑ j : Fin m, E_bar j ≤ (m : ℝ) * B_rms ^ 2 ∧
    ((B_rms / r_cut) ^ 2 ≤ ρ_out →
      (S_avg.card : ℝ) ≤ ρ_out * (m : ℝ) ∧
      (1 - ρ_out) * (m : ℝ) ≤ ((Finset.univ \ S_avg).card : ℝ)) ∧
    (∀ j : Fin m, j ∉ S_avg → ∀ c : Fin C, |z_bar_c c j - z_2| ≤ r_cut / Real.sqrt π_min) ∧
    (r_cut / Real.sqrt π_min ≤ r_act →
      ∀ j : Fin m, j ∉ S_avg → ∀ c : Fin C, w_min ≤ symSecant W.σ W.h (z_bar_c c j)) := by
  intro z_2 w_min r_act E_bar B_rms S_avg z_bar_c
  have hgen := general_stage_sample_avg_markov_active_bulk W hz_star hN (m := fun _ => m)
    θ.W₁.mulVecLin θ.b₁ (bareMLPStageOp θ) (bareMLPStageBias θ) X y ℓ.val
    (R_X := R_X) (G_in := G_1) (B_dc0 := B_dc0) (π_min := π_min) (r_cut := r_cut) (ρ_out := ρ_out)
    (fun _ => G_hid) (fun _ => B_dc) hRX hG1 hBdc0 (fun _ _ => hGhid) (fun _ _ => hBdc)
    hπ hrcut hNc hX (fun v => by simpa using hW1 v)
    (fun q hq v => by
      have hqk : q < k + 1 := lt_of_lt_of_le hq (Nat.le_of_lt_succ ℓ.isLt)
      simp only [bareMLPStageOp, hqk, ↓reduceDIte, Matrix.mulVecLin_apply]
      exact hWhid ⟨q, hqk⟩ v)
    hb1 (fun q hq => by
      have hqk : q < k + 1 := lt_of_lt_of_le hq (Nat.le_of_lt_succ ℓ.isLt)
      simp only [bareMLPStageOp, bareMLPStageBias, hqk, ↓reduceDIte, Matrix.mulVecLin_apply]
      exact hbhid ⟨q, hqk⟩)
  have hE_pt : ∀ j : Fin m, (1 / (N : ℝ)) * ∑ s : Fin N,
        (generalStageZTrace W.σ θ.W₁.mulVecLin θ.b₁ (bareMLPStageOp θ) (bareMLPStageBias θ)
          (X s) ℓ.val j - m2ActiveCenter W hz_star) ^ 2 = E_bar j := fun j => by
    dsimp [E_bar, z_2]
    refine congrArg ((1 / (N : ℝ)) * ·) (Finset.sum_congr rfl fun s _ => ?_)
    rw [(bareMLPTrace_eq_generalStageTrace W.σ θ (X s) ℓ).1]
  have hB_eq : generalStageRmsBound W.L_σ (fun _ => m) (fun _ => G_hid) (fun _ => B_dc)
      (G_1 * R_X / Real.sqrt (m : ℝ) + B_dc0) ℓ.val = B_rms :=
    generalStageRmsBound_const_width W.L_σ G_hid B_dc _ hm ℓ.val
  have hz_eq : (fun c j => valleyAvg y (fun s => generalStageZTrace W.σ θ.W₁.mulVecLin θ.b₁
        (bareMLPStageOp θ) (bareMLPStageBias θ) (X s) ℓ.val j) c) = z_bar_c := by
    ext c j; dsimp [z_bar_c, valleyAvg]
    refine congrArg ((1 / (valleyCard y c : ℝ)) * ·) (Finset.sum_congr rfl fun s _ => ?_)
    rw [(bareMLPTrace_eq_generalStageTrace W.σ θ (X s) ℓ).1]
  let S_gen : Finset (Fin m) := Finset.univ.filter (fun j : Fin m =>
      r_cut ^ 2 < (1 / (N : ℝ)) * ∑ s : Fin N,
        (generalStageZTrace W.σ θ.W₁.mulVecLin θ.b₁ (bareMLPStageOp θ) (bareMLPStageBias θ)
          (X s) ℓ.val j - m2ActiveCenter W hz_star) ^ 2)
  have hS_eq : S_gen = S_avg := by
    ext j; simp only [S_gen, S_avg, Finset.mem_filter, Finset.mem_univ, true_and, hE_pt j]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc ∑ j : Fin m, E_bar j
        = ∑ j : Fin m, (1 / (N : ℝ)) * ∑ s : Fin N,
            (generalStageZTrace W.σ θ.W₁.mulVecLin θ.b₁ (bareMLPStageOp θ) (bareMLPStageBias θ)
              (X s) ℓ.val j - m2ActiveCenter W hz_star) ^ 2 :=
            Finset.sum_congr rfl fun j _ => (hE_pt j).symm
      _ ≤ (m : ℝ) * B_rms ^ 2 := hB_eq ▸ hgen.1
  · intro hρ
    rw [← hS_eq]
    exact hgen.2.1 (hB_eq.symm ▸ hρ)
  · intro j hj c
    rw [← hS_eq] at hj
    simpa only [congrFun (congrFun hz_eq c) j] using hgen.2.2.1 j hj c
  · intro hr_act j hj c
    rw [← hS_eq] at hj
    simpa only [congrFun (congrFun hz_eq c) j] using hgen.2.2.2 hr_act j hj c


end
end Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
