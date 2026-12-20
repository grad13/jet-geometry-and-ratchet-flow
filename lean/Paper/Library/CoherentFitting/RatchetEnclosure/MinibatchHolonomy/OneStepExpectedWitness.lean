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
# `Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.OneStepExpectedWitness`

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


/-- **Universal Non-Trivial Unconditional Rock 5a Witness
(`minibatch_one_step_expected_ce_descent_strict_subbatch_witness`)**:
instantiates `minibatch_one_step_expected_ce_descent` directly for **every**
`W : OrderKJetMotherWavelet` with `z_star ∈ W.S_active` using:
- `L = 1` (`1 ≤ L`), `m = ![1, 2]` (2 hidden neurons, genuine `W.σ` evaluation via `stageHiddenEval`),
- `N = 4, B = 2, C = 2` (`1 ≤ B < N`, `c_B = minibatchSamplingFactor 4 2 = 1 / 3 > 0`),
- non-duplicated intra-valley inputs `X_tr 0 ≠ X_tr 1` and `X_tr 2 ≠ X_tr 3`,
- strictly positive intra-valley sample-space gradient variance `0 < E_W` and genuine
  mini-batch gradient noise `∃ S ∈ F_B, minibatchCEReadoutGrad S ... ≠ fullbatchCEReadoutGrad ...`,
- **strict unconditional 1-step expected CE descent**
  `(1 / |F_B|) ∑_{S ∈ F_B} L(W_out - η g_S) < L(W_out)` averaged over all `6 = C(4, 2)`
  without-replacement size-2 mini-batches! -/
theorem minibatch_one_step_expected_ce_descent_strict_subbatch_witness
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active) :
    let m : ℕ → ℕ := fun | 0 => 1 | _ + 1 => 2
    let y_tr : Fin 4 → Fin 2 := fun s => if s.val < 2 then 0 else 1
    let F_B := (Finset.univ : Finset (Fin 4)).powersetCard 2
    let c_B : ℝ := minibatchSamplingFactor 4 2
    ∃ (X_tr : Fin 4 → Fin 1 → ℝ) (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
      (A_T1 : MultiStageWeights m) (W_out : Matrix (Fin 2) (Fin 2) ℝ)
      (η_out E_W : ℝ),
      let H_raw : Matrix (Fin 4) (Fin 2) ℝ :=
        Matrix.of fun s j => stageHiddenEval W A_T1 b_lay (X_tr s) 1 j
      0 < c_B ∧ c_B = 1 / 3 ∧
      0 < η_out ∧ 0 < E_W ∧
      X_tr 0 ≠ X_tr 1 ∧ X_tr 2 ≠ X_tr 3 ∧
      E_W = (1 / (4 : ℝ)) * ∑ s : Fin 4, frobSq (sampleCEReadoutGradIntra H_raw W_out y_tr s) ∧
      (∃ S ∈ F_B, minibatchCEReadoutGrad S H_raw W_out y_tr ≠ fullbatchCEReadoutGrad H_raw W_out y_tr) ∧
      (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
        empiricalCELoss (fun i c => (H_raw * (W_out - η_out • minibatchCEReadoutGrad S H_raw W_out y_tr)) i c) y_tr <
        empiricalCELoss (fun i c => (H_raw * W_out) i c) y_tr := by
  intro m y_tr F_B c_B
  have hcB_eq : c_B = 1 / 3 := by unfold c_B minibatchSamplingFactor; norm_num
  have hcB_pos : 0 < c_B := by rw [hcB_eq]; norm_num
  obtain ⟨D, hD_eq⟩ : ∃ x : ℝ, x = (W.k_star : ℝ) * W.h := ⟨_, rfl⟩
  have hD_pos : 0 < D := by
    rw [hD_eq]; exact mul_pos (by exact_mod_cast (by have := W.hk_ge_two; omega : 0 < W.k_star)) W.hh_pos
  obtain ⟨δ_σ, hδ_eq⟩ : ∃ x : ℝ, x = W.σ (z_star + D) - W.σ z_star := ⟨_, rfl⟩
  have hδ_pos : 0 < δ_σ := by rw [hδ_eq, hD_eq]; exact active_span_pos W hz_star
  obtain ⟨K, hK_eq⟩ : ∃ k : ℕ, k = Nat.ceil (3 * (2 : ℝ) ^ (W.k_star - 1) * W.L_σ * D / W.κ_wave) + 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK_eq]; exact Nat.succ_le_succ (Nat.zero_le _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_gap : W.L_σ * ((W.k_star : ℝ) * W.h / (K : ℝ)) ≤
      W.κ_wave / (3 * (2 : ℝ) ^ (W.k_star - 1)) := by
    rw [← hD_eq]
    have hceil : 3 * (2 : ℝ) ^ (W.k_star - 1) * W.L_σ * D / W.κ_wave ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by rw [hK_eq]; push_cast; linarith)
    have hmul := mul_le_mul_of_nonneg_right hceil W.hκ_pos.le
    rw [div_mul_cancel₀ _ W.hκ_pos.ne'] at hmul
    rw [mul_div_assoc', div_le_div_iff₀ hK_pos (by positivity)]
    linarith only [hmul]
  obtain ⟨X_tr, hne01, hne23, _, _, _, _, _, _, hOp, hgfull_pos, hEintra_pos, hgmb_ne⟩ :=
    witness_four_sample_setup W hz_star hK1 hK_gap
  let z_ref : ℝ := if |W.σ z_star| ≤ |W.σ (z_star + (W.k_star : ℝ) * W.h)| then
    z_star + (W.k_star : ℝ) * W.h else z_star
  let b_lay : ∀ ℓ : ℕ, Fin (witnessM (ℓ + 1)) → ℝ := fun _ i => if i = 0 then 0 else z_ref
  let A_T1 : MultiStageWeights witnessM := fun ℓ => match ℓ with
    | 0 => Matrix.of fun i _ => if i = 0 then (1 : ℝ) else 0
    | _ + 1 => 0
  let W_out : Matrix (Fin 2) (Fin 2) ℝ := 0
  let H_raw : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun s j => stageHiddenEval W A_T1 b_lay (X_tr s) 1 j
  obtain ⟨Λ_eff, hΛ_eq⟩ : ∃ x : ℝ,
      x = Real.sqrt 2 * (|W.σ z_star| + |W.σ (z_star + (W.k_star : ℝ) * W.h)| + W.L_σ * ((W.k_star : ℝ) * W.h) + 1) :=
    ⟨_, rfl⟩
  have hΛ_nn : 0 ≤ Λ_eff := by
    rw [hΛ_eq, ← hD_eq]
    have hLD := mul_nonneg W.hL_pos.le hD_pos.le
    exact mul_nonneg (Real.sqrt_nonneg _) (by linarith only [abs_nonneg (W.σ z_star), abs_nonneg (W.σ (z_star + D)), hLD])
  obtain ⟨E_W, hEW_eq⟩ : ∃ x : ℝ,
      x = (1 / (4 : ℝ)) * ∑ s : Fin 4, frobSq (sampleCEReadoutGradIntra H_raw W_out witnessY s) := ⟨_, rfl⟩
  have hEW_pos : 0 < E_W := by rw [hEW_eq]; exact mul_pos (by norm_num) hEintra_pos
  obtain ⟨g_full, hg_eq⟩ : ∃ M, M = fullbatchCEReadoutGrad H_raw W_out witnessY := ⟨_, rfl⟩
  have hg_pos : 0 < frobSq g_full := by rw [hg_eq]; exact hgfull_pos
  obtain ⟨V_coh, hV_eq⟩ : ∃ x : ℝ,
      x = (1 / (((Finset.univ : Finset (Fin 4)).powersetCard 2).card : ℝ)) *
        ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, frobSq
          (((1 / ((2 : ℕ) : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradCoh H_raw W_out witnessY s) -
            ((1 / ((4 : ℕ) : ℝ)) • ∑ s : Fin 4, sampleCEReadoutGradCoh H_raw W_out witnessY s)) := ⟨_, rfl⟩
  have hVcoh_nn : 0 ≤ V_coh := by
    rw [hV_eq]
    exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
  obtain ⟨Q_var, hQ_eq⟩ : ∃ x : ℝ, x = Λ_eff ^ 2 * (frobSq g_full + 2 * (c_B * (E_W / 1)) + 2 * V_coh) + 1 := ⟨_, rfl⟩
  have hQ_pos : 0 < Q_var := by
    rw [hQ_eq]
    have h1 : 0 ≤ frobSq g_full + 2 * (c_B * (E_W / 1)) + 2 * V_coh :=
      add_nonneg (add_nonneg (frobSq_nonneg g_full) (by positivity)) (by positivity)
    have h2 : 0 ≤ Λ_eff ^ 2 * (frobSq g_full + 2 * (c_B * (E_W / 1)) + 2 * V_coh) :=
      mul_nonneg (sq_nonneg Λ_eff) h1
    linarith only [h2]
  obtain ⟨η_out, hη_eq⟩ : ∃ x : ℝ, x = frobSq g_full / (2 * Q_var) := ⟨_, rfl⟩
  have hη_pos : 0 < η_out := by rw [hη_eq]; exact div_pos hg_pos (by linarith only [hQ_pos])
  have hNc : ∀ c : Fin 2, 1 ≤ valleyCard witnessY c := fun c => by rw [witnessY_valleyCard c]; omega
  have hOp' : ∀ G : Matrix (Fin 2) (Fin 2) ℝ,
      frobSq (((1 / Real.sqrt (4 : ℝ)) • H_raw) * G) ≤ Λ_eff ^ 2 * frobSq G := by
    rw [hΛ_eq]; exact hOp
  have hPoinc_eq : (1 : ℝ) * ((1 / (4 : ℝ)) *
      ∑ s : Fin 4, frobSq (sampleCEReadoutGradIntra H_raw W_out witnessY s)) ≤ E_W := by
    rw [one_mul, ← hEW_eq]
  have hDesc := (minibatch_one_step_expected_ce_descent (N := 4) (B := 2) (C := 2) (m := 2)
    (by omega) (by omega) (by omega) (by omega) H_raw W_out witnessY hNc
    (η_out := η_out) (Λ_eff := Λ_eff) (lam_tr := 1) (E_W := E_W)
    hη_pos.le hΛ_nn zero_lt_one hOp' hPoinc_eq).1
  dsimp only at hDesc
  rw [← hg_eq, ← hV_eq] at hDesc
  have hstrict :
      empiricalCELoss (fun i c => (H_raw * W_out) i c) witnessY -
        η_out * (1 - η_out * Λ_eff ^ 2) * frobSq g_full +
        η_out ^ 2 * Λ_eff ^ 2 * (2 * (minibatchSamplingFactor 4 2 * (E_W / 1)) + 2 * V_coh) <
      empiricalCELoss (fun i c => (H_raw * W_out) i c) witnessY := by
    have hrew : -η_out * (1 - η_out * Λ_eff ^ 2) * frobSq g_full +
        η_out ^ 2 * Λ_eff ^ 2 * (2 * (minibatchSamplingFactor 4 2 * (E_W / 1)) + 2 * V_coh) =
        η_out * (-frobSq g_full + η_out * (Λ_eff ^ 2 *
          (frobSq g_full + 2 * (c_B * (E_W / 1)) + 2 * V_coh))) := by
      dsimp [c_B]; ring
    have hlt_Q : Λ_eff ^ 2 * (frobSq g_full + 2 * (c_B * (E_W / 1)) + 2 * V_coh) < Q_var := by
      linarith only [hQ_eq]
    have hmul_lt : η_out * (Λ_eff ^ 2 * (frobSq g_full + 2 * (c_B * (E_W / 1)) + 2 * V_coh)) <
        η_out * Q_var := mul_lt_mul_of_pos_left hlt_Q hη_pos
    have hηQ : η_out * Q_var = frobSq g_full / 2 := by
      rw [hη_eq]; field_simp [hQ_pos.ne']
    have hneg : η_out * (-frobSq g_full + η_out * (Λ_eff ^ 2 *
        (frobSq g_full + 2 * (c_B * (E_W / 1)) + 2 * V_coh))) < 0 :=
      mul_neg_of_pos_of_neg hη_pos (by linarith only [hg_pos, hmul_lt, hηQ])
    linarith only [hrew, hneg]
  refine ⟨X_tr, b_lay, A_T1, W_out, η_out, E_W,
    hcB_pos, hcB_eq, hη_pos, hEW_pos, hne01, hne23, hEW_eq, ?_, lt_of_le_of_lt hDesc hstrict⟩
  exact ⟨{(0 : Fin 4), (2 : Fin 4)}, by decide, hgmb_ne⟩


end
end Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
