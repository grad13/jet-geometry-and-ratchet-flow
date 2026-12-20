module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.WitnessFourSampleAlgebra

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.WitnessWallTwoGeometry`

Universal `(M2)` witness setup, subspace floor, intra-valley Poincaré gradient bound,
and 2-cell Wall-2 enclosure geometry helpers.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
  (kernelSelfDirichlet kernelCrossDirichlet vecSq)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobSq_nonneg)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (logitProb_pos logitProb_sum_one)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_add_le)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (valleyFinset valleyCard valleyAvg valleyAvgProj)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (frobSq_mul_le frobSq_transpose)
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
  (prodWeight empMeasure pushCellDist)
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure (stageHiddenEval)

noncomputable section
set_option autoImplicit false


/-- Unconditional valley-indicator subspace residual floor for `N = 4, C = 2, witnessY, witnessU`
(holds for arbitrary feature matrix `H` and readout matrix `W_m`, with zero symmetry assumptions). -/
lemma witness2_sub_floor (H : Matrix (Fin 4) (Fin 2) ℝ) (W_m : Matrix (Fin 2) (Fin 2) ℝ)
    (hlt : (1 / 6 : ℝ) < empiricalCELoss (fun i c => (H * W_m) i c) witnessY) :
    (1 / 196 : ℝ) ≤ frobSq (witnessUᵀ * Matrix.of fun i c =>
      Real.sqrt (4 : ℝ) * baseResidual (logitProb (fun i' c' => (H * W_m) i' c')) witnessY i c) := by
  have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  let F : LogitSpace 4 2 := fun i c => (H * W_m) i c
  have hp_sum : ∀ s : Fin 4, logitProb F s 0 + logitProb F s 1 = 1 := fun s => by
    simpa [Fin.sum_univ_two] using logitProb_sum_one (by omega : 1 ≤ 2) F s
  have hp_pos : ∀ s : Fin 4, ∀ c : Fin 2, 0 < logitProb F s c := fun s c =>
    logitProb_pos (by omega : 1 ≤ 2) F s c
  have hex : ∃ s₀ : Fin 4, (1 / 6 : ℝ) < -Real.log (logitProb F s₀ (witnessY s₀)) := by
    by_contra hall; push Not at hall
    have havg : empiricalCELoss F witnessY ≤ 1 / 6 := by
      unfold empiricalCELoss empiricalCELossFromProb
      have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hall s
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith only [hsum]
    exact not_lt_of_ge havg hlt
  obtain ⟨s₀, hs₀⟩ := hex
  have hp_lt_exp : logitProb F s₀ (witnessY s₀) < Real.exp (-(1 / 6 : ℝ)) := by
    have hlog : Real.log (logitProb F s₀ (witnessY s₀)) < -(1 / 6 : ℝ) := by linarith only [hs₀]
    have hexp := Real.exp_lt_exp.mpr hlog
    rwa [Real.exp_log (hp_pos s₀ (witnessY s₀))] at hexp
  have hexp_le : Real.exp (-(1 / 6 : ℝ)) ≤ 6 / 7 := by
    have h1 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6 : ℝ) := by linarith only [Real.add_one_le_exp (1 / 6 : ℝ)]
    have hprod : Real.exp (-(1 / 6 : ℝ)) * Real.exp (1 / 6 : ℝ) = 1 := by rw [← Real.exp_add]; simp
    nlinarith only [h1, hprod, Real.exp_pos (-(1 / 6 : ℝ))]
  have hq_ge : (1 / 7 : ℝ) ≤ 1 - logitProb F s₀ (witnessY s₀) := by linarith only [hp_lt_exp, hexp_le]
  have hq_nn : ∀ s : Fin 4, 0 ≤ 1 - logitProb F s (witnessY s) := fun s => by
    fin_cases s
    · change 0 ≤ 1 - logitProb F 0 0; linarith only [hp_pos 0 1, hp_sum 0]
    · change 0 ≤ 1 - logitProb F 1 0; linarith only [hp_pos 1 1, hp_sum 1]
    · change 0 ≤ 1 - logitProb F 2 1; linarith only [hp_pos 2 0, hp_sum 2]
    · change 0 ≤ 1 - logitProb F 3 1; linarith only [hp_pos 3 0, hp_sum 3]
  let R_mat : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i c =>
    Real.sqrt (4 : ℝ) * baseResidual (logitProb F) witnessY i c
  have hE00 : (witnessUᵀ * R_mat) 0 0 =
      -(1 / (2 * Real.sqrt 2)) * ((1 - logitProb F 0 0) + (1 - logitProb F 1 0)) := by
    simp [witnessU, R_mat, Matrix.mul_apply, Fin.sum_univ_four, baseResidual, witnessY, hsq4]; ring
  have hE01 : (witnessUᵀ * R_mat) 0 1 =
      (1 / (2 * Real.sqrt 2)) * ((1 - logitProb F 0 0) + (1 - logitProb F 1 0)) := by
    simp [witnessU, R_mat, Matrix.mul_apply, Fin.sum_univ_four, baseResidual, witnessY, hsq4]
    have h0 : logitProb F 0 1 = 1 - logitProb F 0 0 := by linarith only [hp_sum 0]
    have h1 : logitProb F 1 1 = 1 - logitProb F 1 0 := by linarith only [hp_sum 1]
    rw [h0, h1]; ring
  have hE10 : (witnessUᵀ * R_mat) 1 0 =
      (1 / (2 * Real.sqrt 2)) * ((1 - logitProb F 2 1) + (1 - logitProb F 3 1)) := by
    simp [witnessU, R_mat, Matrix.mul_apply, Fin.sum_univ_four, baseResidual, witnessY, hsq4]
    have h2 : logitProb F 2 0 = 1 - logitProb F 2 1 := by linarith only [hp_sum 2]
    have h3 : logitProb F 3 0 = 1 - logitProb F 3 1 := by linarith only [hp_sum 3]
    rw [h2, h3]; ring
  have hE11 : (witnessUᵀ * R_mat) 1 1 =
      -(1 / (2 * Real.sqrt 2)) * ((1 - logitProb F 2 1) + (1 - logitProb F 3 1)) := by
    simp [witnessU, R_mat, Matrix.mul_apply, Fin.sum_univ_four, baseResidual, witnessY, hsq4]; ring
  have hinv8 : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / 8 := by
    rw [div_pow, one_pow, mul_pow, hsq2_sq]; norm_num
  have hfrob_eq : frobSq (witnessUᵀ * R_mat) =
      (1 / 4 : ℝ) * ((1 - logitProb F 0 0) + (1 - logitProb F 1 0)) ^ 2 +
      (1 / 4 : ℝ) * ((1 - logitProb F 2 1) + (1 - logitProb F 3 1)) ^ 2 := by
    unfold frobSq
    simp only [Fin.sum_univ_two, hE00, hE01, hE10, hE11]
    have heq : (-(1 / (2 * Real.sqrt 2)) * ((1 - logitProb F 0 0) + (1 - logitProb F 1 0))) ^ 2 +
        ((1 / (2 * Real.sqrt 2)) * ((1 - logitProb F 0 0) + (1 - logitProb F 1 0))) ^ 2 +
        (((1 / (2 * Real.sqrt 2)) * ((1 - logitProb F 2 1) + (1 - logitProb F 3 1))) ^ 2 +
        (-(1 / (2 * Real.sqrt 2)) * ((1 - logitProb F 2 1) + (1 - logitProb F 3 1))) ^ 2) =
        2 * (1 / (2 * Real.sqrt 2)) ^ 2 * ((1 - logitProb F 0 0) + (1 - logitProb F 1 0)) ^ 2 +
        2 * (1 / (2 * Real.sqrt 2)) ^ 2 * ((1 - logitProb F 2 1) + (1 - logitProb F 3 1)) ^ 2 := by ring
    rw [heq, hinv8]; ring
  change (1 / 196 : ℝ) ≤ frobSq (witnessUᵀ * R_mat)
  rw [hfrob_eq]
  have hq0 : 0 ≤ 1 - logitProb F 0 0 := hq_nn 0
  have hq1 : 0 ≤ 1 - logitProb F 1 0 := hq_nn 1
  have hq2 : 0 ≤ 1 - logitProb F 2 1 := hq_nn 2
  have hq3 : 0 ≤ 1 - logitProb F 3 1 := hq_nn 3
  fin_cases s₀
  · change (1 / 7 : ℝ) ≤ 1 - logitProb F 0 0 at hq_ge
    nlinarith only [hq_ge, hq1, sq_nonneg ((1 - logitProb F 2 1) + (1 - logitProb F 3 1))]
  · change (1 / 7 : ℝ) ≤ 1 - logitProb F 1 0 at hq_ge
    nlinarith only [hq_ge, hq0, sq_nonneg ((1 - logitProb F 2 1) + (1 - logitProb F 3 1))]
  · change (1 / 7 : ℝ) ≤ 1 - logitProb F 2 1 at hq_ge
    nlinarith only [hq_ge, hq3, sq_nonneg ((1 - logitProb F 0 0) + (1 - logitProb F 1 0))]
  · change (1 / 7 : ℝ) ≤ 1 - logitProb F 3 1 at hq_ge
    nlinarith only [hq_ge, hq2, sq_nonneg ((1 - logitProb F 0 0) + (1 - logitProb F 1 0))]

/-- Intra-valley sample-space gradient variance bound across the Phase-II ball `(B_hid, B_out)`. -/
lemma witness2_poinc_grad (W : OrderKJetMotherWavelet)
    (X_tr : Fin 4 → Fin 1 → ℝ) (b_lay : ∀ ℓ : ℕ, Fin (witnessM (ℓ + 1)) → ℝ)
    (A_T1 A : MultiStageWeights witnessM) (W_m : Matrix (Fin 2) (Fin 2) ℝ)
    {step_z X_max v_max B_hid B_out H_max E_W : ℝ}
    (hstep_nn : 0 ≤ step_z) (hBhid_nn : 0 ≤ B_hid) (_hBout_nn : 0 ≤ B_out) (hHmax_nn : 0 ≤ H_max)
    (hAT1_le1 : ∀ j : Fin 2, |A_T1 0 j 0| ≤ 1)
    (hd01 : |X_tr 0 0 - X_tr 1 0| = step_z) (hd23 : |X_tr 2 0 - X_tr 3 0| = step_z)
    (hXmax : ∀ s : Fin 4, |X_tr s 0| ≤ X_max)
    (hHmax_T1 : ∀ s : Fin 4, ∀ j : Fin 2,
      |stageHiddenEval W A_T1 b_lay (X_tr s) 1 j| ≤ v_max)
    (hHmax_ge : v_max + W.L_σ * B_hid * X_max ≤ H_max)
    (hA_ball : multiStageFrobDist 1 A A_T1 ≤ B_hid)
    (hW_ball : Real.sqrt (frobSq W_m) ≤ B_out)
    (hbound : 4 * ((1 / 2 : ℝ) * (1 + 4 * H_max * B_out) * W.L_σ * (1 + B_hid) * step_z) ^ 2 ≤ E_W) :
    let H_raw := fun (A' : MultiStageWeights witnessM) =>
      Matrix.of fun s j => stageHiddenEval W A' b_lay (X_tr s) 1 j
    (1 : ℝ) * ((1 / (4 : ℝ)) *
      ∑ s : Fin 4, frobSq (sampleCEReadoutGradIntra (H_raw A) W_m witnessY s)) ≤ E_W := by
  intro H_raw
  have hLσ_nn : 0 ≤ W.L_σ := W.hL_pos.le
  let g_cap : ℝ := (1 / 2 : ℝ) * (1 + 4 * H_max * B_out) * W.L_σ * (1 + B_hid) * step_z
  have hAdiff_le : ∀ j : Fin 2, |A 0 j 0 - A_T1 0 j 0| ≤ B_hid := fun j => by
    have hsq : (A 0 j 0 - A_T1 0 j 0) ^ 2 ≤ frobSq (A 0 - A_T1 0) := by
      unfold frobSq; simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply]
      fin_cases j
      · change (A 0 0 0 - A_T1 0 0 0) ^ 2 ≤ _; linarith only [sq_nonneg (A 0 1 0 - A_T1 0 1 0)]
      · change (A 0 1 0 - A_T1 0 1 0) ^ 2 ≤ _; linarith only [sq_nonneg (A 0 0 0 - A_T1 0 0 0)]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at hrt
    have hA_ball0 : Real.sqrt (frobSq (A 0 - A_T1 0)) ≤ B_hid := by
      simpa [multiStageFrobDist] using hA_ball
    exact hrt.trans hA_ball0
  have hA_abs : ∀ j : Fin 2, |A 0 j 0| ≤ 1 + B_hid := fun j => by
    have htri := abs_sub_abs_le_abs_sub (A 0 j 0) (A_T1 0 j 0)
    linarith only [htri, hAdiff_le j, hAT1_le1 j]
  have hW_abs : ∀ j c : Fin 2, |W_m j c| ≤ B_out := fun j c => by
    have hsq : (W_m j c) ^ 2 ≤ frobSq W_m := by
      unfold frobSq; simp only [Fin.sum_univ_two]
      fin_cases j <;> fin_cases c <;>
        simp only [Fin.zero_eta, Fin.mk_one] <;>
        linarith only [sq_nonneg (W_m 0 0), sq_nonneg (W_m 0 1), sq_nonneg (W_m 1 0), sq_nonneg (W_m 1 1)]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at hrt
    exact hrt.trans hW_ball
  have hH_abs : ∀ s : Fin 4, ∀ j : Fin 2, |H_raw A s j| ≤ H_max := fun s j => by
    have hlip := W.hσ_lip (A 0 j 0 * X_tr s 0 + b_lay 0 j) (A_T1 0 j 0 * X_tr s 0 + b_lay 0 j)
    rw [show (A 0 j 0 * X_tr s 0 + b_lay 0 j) - (A_T1 0 j 0 * X_tr s 0 + b_lay 0 j) =
      (A 0 j 0 - A_T1 0 j 0) * X_tr s 0 by ring, abs_mul] at hlip
    have hdiff : |H_raw A s j - H_raw A_T1 s j| ≤ W.L_σ * B_hid * X_max := by
      have h1 : |H_raw A s j - H_raw A_T1 s j| ≤ W.L_σ * (|A 0 j 0 - A_T1 0 j 0| * |X_tr s 0|) := by
        simpa [H_raw, stageHiddenEval, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using hlip
      have h2 : |A 0 j 0 - A_T1 0 j 0| * |X_tr s 0| ≤ B_hid * X_max :=
        mul_le_mul (hAdiff_le j) (hXmax s) (abs_nonneg _) hBhid_nn
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hLσ_nn).trans_eq (by ring))
    have htri := abs_sub_abs_le_abs_sub (H_raw A s j) (H_raw A_T1 s j)
    have hT1 : |H_raw A_T1 s j| ≤ v_max := hHmax_T1 s j
    linarith only [htri, hdiff, hT1, hHmax_ge]
  have hH_pair : ∀ s₁ s₂ : Fin 4, |X_tr s₁ 0 - X_tr s₂ 0| = step_z →
      ∀ j : Fin 2, |H_raw A s₁ j - H_raw A s₂ j| ≤ W.L_σ * (1 + B_hid) * step_z := by
    intro s₁ s₂ hdist j
    have hlip := W.hσ_lip (A 0 j 0 * X_tr s₁ 0 + b_lay 0 j) (A 0 j 0 * X_tr s₂ 0 + b_lay 0 j)
    rw [show (A 0 j 0 * X_tr s₁ 0 + b_lay 0 j) - (A 0 j 0 * X_tr s₂ 0 + b_lay 0 j) =
      A 0 j 0 * (X_tr s₁ 0 - X_tr s₂ 0) by ring, abs_mul, hdist] at hlip
    have h1 : |H_raw A s₁ j - H_raw A s₂ j| ≤ W.L_σ * (|A 0 j 0| * step_z) := by
      simpa [H_raw, stageHiddenEval, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using hlip
    have h2 : |A 0 j 0| * step_z ≤ (1 + B_hid) * step_z := mul_le_mul_of_nonneg_right (hA_abs j) hstep_nn
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hLσ_nn).trans_eq (by ring))
  have hRes_abs : ∀ s : Fin 4, ∀ c : Fin 2, |sampleCEResidual (H_raw A * W_m) witnessY s c| ≤ 1 := fun s c => by
    let F : LogitSpace 4 2 := fun i c' => (H_raw A * W_m) i c'
    have hp_pos : 0 < logitProb F s c := logitProb_pos (by omega : 1 ≤ 2) F s c
    have hp_le : logitProb F s c ≤ 1 :=
      (Finset.single_le_sum (fun c' _ => (logitProb_pos (by omega : 1 ≤ 2) F s c').le)
        (Finset.mem_univ c)).trans_eq (logitProb_sum_one (by omega : 1 ≤ 2) F s)
    change |logitProb F s c - if c = witnessY s then (1 : ℝ) else 0| ≤ 1
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [hp_pos, hp_le]
  have hPair_entry : ∀ s₁ s₂ : Fin 4, witnessY s₁ = witnessY s₂ → |X_tr s₁ 0 - X_tr s₂ 0| = step_z →
      ∀ j c : Fin 2,
        |(1 / 2 : ℝ) * (sampleCEReadoutGrad (H_raw A) W_m witnessY s₁ j c -
          sampleCEReadoutGrad (H_raw A) W_m witnessY s₂ j c)| ≤ g_cap := by
    intro s₁ s₂ hy hdist j c
    have hbase_nn : 0 ≤ W.L_σ * (1 + B_hid) * step_z := mul_nonneg (mul_nonneg hLσ_nn (by linarith only [hBhid_nn])) hstep_nn
    have hres_diff : |sampleCEResidual (H_raw A * W_m) witnessY s₁ c -
        sampleCEResidual (H_raw A * W_m) witnessY s₂ c| ≤
        4 * B_out * (W.L_σ * (1 + B_hid) * step_z) := by
      have hsub_eq : sampleCEResidual (H_raw A * W_m) witnessY s₁ c -
          sampleCEResidual (H_raw A * W_m) witnessY s₂ c =
          logitProb (fun i c' => (H_raw A * W_m) i c') s₁ c -
          logitProb (fun i c' => (H_raw A * W_m) i c') s₂ c := by
        unfold sampleCEResidual; rw [hy]; ring
      rw [hsub_eq]
      have h1 := logitProb_two_class_sub_le (fun i c' => (H_raw A * W_m) i c') s₁ s₂ c
      have hlin : ((H_raw A * W_m) s₁ 0 - (H_raw A * W_m) s₁ 1) -
          ((H_raw A * W_m) s₂ 0 - (H_raw A * W_m) s₂ 1) =
          (H_raw A s₁ 0 - H_raw A s₂ 0) * (W_m 0 0 - W_m 0 1) +
          (H_raw A s₁ 1 - H_raw A s₂ 1) * (W_m 1 0 - W_m 1 1) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [hlin] at h1
      have hW0 : |W_m 0 0 - W_m 0 1| ≤ 2 * B_out :=
        (abs_sub _ _).trans (by linarith only [hW_abs 0 0, hW_abs 0 1])
      have hW1 : |W_m 1 0 - W_m 1 1| ≤ 2 * B_out :=
        (abs_sub _ _).trans (by linarith only [hW_abs 1 0, hW_abs 1 1])
      have ht0 : |(H_raw A s₁ 0 - H_raw A s₂ 0) * (W_m 0 0 - W_m 0 1)| ≤
          2 * B_out * (W.L_σ * (1 + B_hid) * step_z) := by
        rw [abs_mul]
        exact (mul_le_mul (hH_pair s₁ s₂ hdist 0) hW0 (abs_nonneg _) hbase_nn).trans_eq (by ring)
      have ht1 : |(H_raw A s₁ 1 - H_raw A s₂ 1) * (W_m 1 0 - W_m 1 1)| ≤
          2 * B_out * (W.L_σ * (1 + B_hid) * step_z) := by
        rw [abs_mul]
        exact (mul_le_mul (hH_pair s₁ s₂ hdist 1) hW1 (abs_nonneg _) hbase_nn).trans_eq (by ring)
      exact h1.trans ((abs_add_le _ _).trans (by linarith only [ht0, ht1]))
    have hdecomp : sampleCEReadoutGrad (H_raw A) W_m witnessY s₁ j c -
        sampleCEReadoutGrad (H_raw A) W_m witnessY s₂ j c =
        (H_raw A s₁ j - H_raw A s₂ j) * sampleCEResidual (H_raw A * W_m) witnessY s₁ c +
        H_raw A s₂ j * (sampleCEResidual (H_raw A * W_m) witnessY s₁ c -
          sampleCEResidual (H_raw A * W_m) witnessY s₂ c) := by
      simp only [sampleCEReadoutGrad, Matrix.of_apply]; ring
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hdecomp]
    have hterm1 : |(H_raw A s₁ j - H_raw A s₂ j) * sampleCEResidual (H_raw A * W_m) witnessY s₁ c| ≤
        W.L_σ * (1 + B_hid) * step_z := by
      rw [abs_mul]
      exact (mul_le_mul (hH_pair s₁ s₂ hdist j) (hRes_abs s₁ c) (abs_nonneg _) hbase_nn).trans_eq (mul_one _)
    have hterm2 : |H_raw A s₂ j * (sampleCEResidual (H_raw A * W_m) witnessY s₁ c -
        sampleCEResidual (H_raw A * W_m) witnessY s₂ c)| ≤
        4 * H_max * B_out * (W.L_σ * (1 + B_hid) * step_z) := by
      rw [abs_mul]
      exact (mul_le_mul (hH_abs s₂ j) hres_diff (abs_nonneg _) hHmax_nn).trans_eq (by ring)
    have hsum_le : |(H_raw A s₁ j - H_raw A s₂ j) * sampleCEResidual (H_raw A * W_m) witnessY s₁ c +
        H_raw A s₂ j * (sampleCEResidual (H_raw A * W_m) witnessY s₁ c -
          sampleCEResidual (H_raw A * W_m) witnessY s₂ c)| ≤
        (1 + 4 * H_max * B_out) * (W.L_σ * (1 + B_hid) * step_z) :=
      (abs_add_le _ _).trans (by linarith only [hterm1, hterm2])
    have hCeq : (1 / 2 : ℝ) * ((1 + 4 * H_max * B_out) * (W.L_σ * (1 + B_hid) * step_z)) = g_cap := by
      dsimp [g_cap]; ring
    linarith only [hsum_le, hCeq]
  have hintra_entry : ∀ s : Fin 4, ∀ j c : Fin 2,
      |sampleCEReadoutGradIntra (H_raw A) W_m witnessY s j c| ≤ g_cap := by
    intro s j c
    fin_cases s
    · have heq : sampleCEReadoutGradIntra (H_raw A) W_m witnessY 0 j c =
          (1 / 2 : ℝ) * (sampleCEReadoutGrad (H_raw A) W_m witnessY 0 j c -
            sampleCEReadoutGrad (H_raw A) W_m witnessY 1 j c) := by
        simp only [sampleCEReadoutGradIntra, sampleCEReadoutGradCoh, Matrix.sub_apply,
          Matrix.of_apply, valleyAvgProj, valleyAvg, valleyFinset, valleyCard]
        rw [witnessY_filter_0]; simp; ring
      change |sampleCEReadoutGradIntra (H_raw A) W_m witnessY 0 j c| ≤ g_cap
      rw [heq]; exact hPair_entry 0 1 rfl hd01 j c
    · have heq : sampleCEReadoutGradIntra (H_raw A) W_m witnessY 1 j c =
          (1 / 2 : ℝ) * (sampleCEReadoutGrad (H_raw A) W_m witnessY 1 j c -
            sampleCEReadoutGrad (H_raw A) W_m witnessY 0 j c) := by
        simp only [sampleCEReadoutGradIntra, sampleCEReadoutGradCoh, Matrix.sub_apply,
          Matrix.of_apply, valleyAvgProj, valleyAvg, valleyFinset, valleyCard]
        rw [witnessY_filter_1]; simp; ring
      change |sampleCEReadoutGradIntra (H_raw A) W_m witnessY 1 j c| ≤ g_cap
      rw [heq]; exact hPair_entry 1 0 rfl (by rw [abs_sub_comm]; exact hd01) j c
    · have heq : sampleCEReadoutGradIntra (H_raw A) W_m witnessY 2 j c =
          (1 / 2 : ℝ) * (sampleCEReadoutGrad (H_raw A) W_m witnessY 2 j c -
            sampleCEReadoutGrad (H_raw A) W_m witnessY 3 j c) := by
        simp only [sampleCEReadoutGradIntra, sampleCEReadoutGradCoh, Matrix.sub_apply,
          Matrix.of_apply, valleyAvgProj, valleyAvg, valleyFinset, valleyCard]
        rw [witnessY_filter_2]; simp; ring
      change |sampleCEReadoutGradIntra (H_raw A) W_m witnessY 2 j c| ≤ g_cap
      rw [heq]; exact hPair_entry 2 3 rfl hd23 j c
    · have heq : sampleCEReadoutGradIntra (H_raw A) W_m witnessY 3 j c =
          (1 / 2 : ℝ) * (sampleCEReadoutGrad (H_raw A) W_m witnessY 3 j c -
            sampleCEReadoutGrad (H_raw A) W_m witnessY 2 j c) := by
        simp only [sampleCEReadoutGradIntra, sampleCEReadoutGradCoh, Matrix.sub_apply,
          Matrix.of_apply, valleyAvgProj, valleyAvg, valleyFinset, valleyCard]
        rw [witnessY_filter_3]; simp; ring
      change |sampleCEReadoutGradIntra (H_raw A) W_m witnessY 3 j c| ≤ g_cap
      rw [heq]; exact hPair_entry 3 2 rfl (by rw [abs_sub_comm]; exact hd23) j c
  have hfrob_s : ∀ s : Fin 4,
      frobSq (sampleCEReadoutGradIntra (H_raw A) W_m witnessY s) ≤ 4 * g_cap ^ 2 := fun s => by
    unfold frobSq
    have hpt : ∀ j c : Fin 2, (sampleCEReadoutGradIntra (H_raw A) W_m witnessY s j c) ^ 2 ≤ g_cap ^ 2 := fun j c => by
      have hp := pow_le_pow_left₀ (abs_nonneg _) (hintra_entry s j c) 2
      rwa [sq_abs] at hp
    calc ∑ j : Fin 2, ∑ c : Fin 2, (sampleCEReadoutGradIntra (H_raw A) W_m witnessY s j c) ^ 2
        ≤ ∑ _j : Fin 2, ∑ _c : Fin 2, g_cap ^ 2 :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun c _ => hpt j c
      _ = 4 * g_cap ^ 2 := by simp; ring
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hfrob_s s
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  have hbound' : 4 * g_cap ^ 2 ≤ E_W := hbound
  rw [one_mul]
  linarith only [hsum, hbound']

/-- 2-cell Wall 2 `R_lip < 1 / 2` numeric ceiling helper. -/
lemma witness2_Rlip_lt_half {L_eff step_z ρ_cell dir_val : ℝ}
    (hLeff_nn : 0 ≤ L_eff) (hρ_pos : 0 < ρ_cell) (hdir_nn : 0 ≤ dir_val)
    (hdir_le : dir_val ≤ (1 / 4 : ℝ) * L_eff ^ 2 * step_z ^ 2)
    (hK_dir : 720 * L_eff ^ 2 * step_z ^ 2 < 1 / 4)
    (hρ_bound : L_eff * ρ_cell < 1 / 15) :
    (8 / (1 * (Real.log ((1 / 2 : ℝ) / (2 * (1 / 6 : ℝ))) -
        Real.sqrt 2 * L_eff * 0 - 1 / 6 - 0) ^ 2)) * ((4 + 6 * 1 / 1) * dir_val) +
      (2 / (1 / 6 : ℝ) ^ 2) * (L_eff ^ 2 * ((1 / 2 : ℝ) * ρ_cell ^ 2)) < 1 / 2 := by
  have hlog32_gt : (1 / 3 : ℝ) < Real.log (3 / 2 : ℝ) := by
    have hexp_le : Real.exp (1 / 3 : ℝ) ≤ 1 + 1 / 3 + (1 / 3 : ℝ) ^ 2 := by
      have h := exp_sub_one_sub_le_sq (δ := (1 / 3 : ℝ)) (by norm_num); linarith only [h]
    have hlt : Real.exp (1 / 3 : ℝ) < 3 / 2 := by linarith only [hexp_le]
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rwa [Real.log_exp] at hlog
  have hratio : (1 / 2 : ℝ) / (2 * (1 / 6 : ℝ)) = 3 / 2 := by norm_num
  rw [hratio, mul_zero, sub_zero, sub_zero, one_mul]
  have hgap_gt : (1 / 6 : ℝ) < Real.log (3 / 2 : ℝ) - 1 / 6 := by linarith only [hlog32_gt]
  have hsq_gt : (1 / 36 : ℝ) < (Real.log (3 / 2 : ℝ) - 1 / 6) ^ 2 := by nlinarith only [hgap_gt]
  have hdiv_lt : 8 / (Real.log (3 / 2 : ℝ) - 1 / 6) ^ 2 < 288 := by
    rw [div_lt_iff₀ (by linarith only [hsq_gt])]
    linarith only [hsq_gt]
  have hterm1 : (8 / (Real.log (3 / 2 : ℝ) - 1 / 6) ^ 2) * ((4 + 6 * 1 / 1) * dir_val) < 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hdiv_lt.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 + 6 * 1 / 1) hdir_nn)
    have h2 : (4 + 6 * 1 / 1 : ℝ) * dir_val ≤ 10 * ((1 / 4 : ℝ) * L_eff ^ 2 * step_z ^ 2) := by
      linarith only [hdir_le]
    have h3 : 288 * ((4 + 6 * 1 / 1 : ℝ) * dir_val) ≤ 288 * (10 * ((1 / 4 : ℝ) * L_eff ^ 2 * step_z ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    linarith only [h1, h3, hK_dir]
  have hterm2 : (2 / (1 / 6 : ℝ) ^ 2) * (L_eff ^ 2 * ((1 / 2 : ℝ) * ρ_cell ^ 2)) < 1 / 4 := by
    have hsq : (L_eff * ρ_cell) ^ 2 < (1 / 15 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hρ_bound (mul_nonneg hLeff_nn hρ_pos.le) (by norm_num)
    have hrew : (2 / (1 / 6 : ℝ) ^ 2) * (L_eff ^ 2 * ((1 / 2 : ℝ) * ρ_cell ^ 2)) =
        36 * (L_eff * ρ_cell) ^ 2 := by ring
    rw [hrew]
    linarith only [hsq]
  linarith only [hterm1, hterm2]


/-- Hidden-layer ball Lipschitz bound for the `N = 4, L = 1, m = ![1, 2]` active witness. -/
lemma witness2_stageHiddenEval_lip (W : OrderKJetMotherWavelet)
    (X_tr : Fin 4 → Fin 1 → ℝ) (b_lay : ∀ ℓ : ℕ, Fin (witnessM (ℓ + 1)) → ℝ)
    {X_max L_H : ℝ} (hLH_pos : 0 < L_H) (hLH_eq : L_H = W.L_σ * X_max)
    (hXmax : ∀ s : Fin 4, |X_tr s 0| ≤ X_max)
    (A₁ A₂ : MultiStageWeights witnessM) :
    Real.sqrt (frobSq ((1 / Real.sqrt (4 : ℝ)) •
      (Matrix.of (fun s j => stageHiddenEval W A₁ b_lay (X_tr s) 1 j) -
       Matrix.of (fun s j => stageHiddenEval W A₂ b_lay (X_tr s) 1 j)))) ≤
      L_H * multiStageFrobDist 1 A₁ A₂ := by
  have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdist : multiStageFrobDist 1 A₁ A₂ = Real.sqrt (frobSq (A₁ 0 - A₂ 0)) := by
    simp [multiStageFrobDist]
  rw [hdist]
  have hsq : frobSq ((1 / Real.sqrt (4 : ℝ)) •
      (Matrix.of (fun s j => stageHiddenEval W A₁ b_lay (X_tr s) 1 j) -
       Matrix.of (fun s j => stageHiddenEval W A₂ b_lay (X_tr s) 1 j))) ≤
      L_H ^ 2 * frobSq (A₁ 0 - A₂ 0) := by
    unfold frobSq
    have hpt : ∀ s : Fin 4, ∀ j : Fin 2,
        (((1 / Real.sqrt (4 : ℝ)) •
          (Matrix.of (fun s j => stageHiddenEval W A₁ b_lay (X_tr s) 1 j) -
           Matrix.of (fun s j => stageHiddenEval W A₂ b_lay (X_tr s) 1 j))) s j) ^ 2 ≤
          (1 / 4 : ℝ) * L_H ^ 2 * (A₁ 0 j 0 - A₂ 0 j 0) ^ 2 := fun s j => by
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hsq4, Matrix.of_apply,
        stageHiddenEval, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      have hlip := W.hσ_lip (A₁ 0 j 0 * X_tr s 0 + b_lay 0 j) (A₂ 0 j 0 * X_tr s 0 + b_lay 0 j)
      rw [show (A₁ 0 j 0 * X_tr s 0 + b_lay 0 j) - (A₂ 0 j 0 * X_tr s 0 + b_lay 0 j) =
        (A₁ 0 j 0 - A₂ 0 j 0) * X_tr s 0 by ring, abs_mul] at hlip
      have hbd : |W.σ (A₁ 0 j 0 * X_tr s 0 + b_lay 0 j) - W.σ (A₂ 0 j 0 * X_tr s 0 + b_lay 0 j)| ≤
          L_H * |A₁ 0 j 0 - A₂ 0 j 0| := by
        calc _ ≤ W.L_σ * (|A₁ 0 j 0 - A₂ 0 j 0| * |X_tr s 0|) := hlip
          _ ≤ W.L_σ * (|A₁ 0 j 0 - A₂ 0 j 0| * X_max) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hXmax s) (abs_nonneg _)) W.hL_pos.le
          _ = L_H * |A₁ 0 j 0 - A₂ 0 j 0| := by rw [hLH_eq]; ring
      have hp := pow_le_pow_left₀ (abs_nonneg _) hbd 2
      rw [sq_abs, mul_pow, sq_abs] at hp
      rw [mul_pow]
      linarith only [hp]
    calc ∑ s : Fin 4, ∑ j : Fin 2,
          (((1 / Real.sqrt (4 : ℝ)) •
            (Matrix.of (fun s j => stageHiddenEval W A₁ b_lay (X_tr s) 1 j) -
             Matrix.of (fun s j => stageHiddenEval W A₂ b_lay (X_tr s) 1 j))) s j) ^ 2
        ≤ ∑ _s : Fin 4, ∑ j : Fin 2, ((1 / 4 : ℝ) * L_H ^ 2 * (A₁ 0 j 0 - A₂ 0 j 0) ^ 2) :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun j _ => hpt s j
      _ = L_H ^ 2 * ∑ j : Fin 2, ∑ _k : Fin 1, ((A₁ 0 - A₂ 0) j _k) ^ 2 := by
          simp only [Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply]
          ring
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg L_H), Real.sqrt_sq hLH_pos.le])

/-- Typical mini-batch variance & zero coherent imbalance bound for `witnessS (1 + n)`. -/
lemma witness2_batch_typical (H_raw_A : Matrix (Fin 4) (Fin 2) ℝ) (W_m : Matrix (Fin 2) (Fin 2) ℝ)
    (n : ℕ) :
    let F_B := (Finset.univ : Finset (Fin 4)).powersetCard 2
    frobSq ((1 / (2 : ℝ)) • ∑ s ∈ witnessS (1 + n), sampleCEReadoutGradIntra H_raw_A W_m witnessY s) ≤
      (3 : ℝ) ^ 2 * ((1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
        frobSq ((1 / (2 : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra H_raw_A W_m witnessY s)) ∧
    Real.sqrt (frobSq (((1 / (2 : ℝ)) • ∑ s ∈ witnessS (1 + n), sampleCEReadoutGradCoh H_raw_A W_m witnessY s) -
      ((1 / (4 : ℝ)) • ∑ s : Fin 4, sampleCEReadoutGradCoh H_raw_A W_m witnessY s))) ≤ 0 := by
  intro F_B
  constructor
  · have hcard6 : (F_B.card : ℝ) = 6 := by
      have h : F_B.card = 6 := by decide
      exact_mod_cast h
    have hsingle := Finset.single_le_sum
      (f := fun S => frobSq ((1 / (2 : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra H_raw_A W_m witnessY s))
      (fun S _ => frobSq_nonneg _) (witnessS_mem (1 + n))
    have hsum_nn : 0 ≤ ∑ S ∈ F_B,
        frobSq ((1 / (2 : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra H_raw_A W_m witnessY s) :=
      Finset.sum_nonneg fun S _ => frobSq_nonneg _
    rw [hcard6]; linarith only [hsingle, hsum_nn]
  · have hstrat' : ∀ c : Fin 2,
        (((witnessS (1 + n)).filter fun s => witnessY s = c).card : ℝ) / ((2 : ℕ) : ℝ) =
          (valleyCard witnessY c : ℝ) / ((4 : ℕ) : ℝ) := fun c => by
      simpa only [Nat.cast_ofNat] using witnessS_strat (1 + n) c
    have h0 := minibatch_stratified_coherent_imbalance_zero (witnessS (1 + n)) H_raw_A W_m witnessY hstrat'
    simp only [Nat.cast_ofNat] at h0
    rw [h0]; simp [frobSq]

/-- Non-trivial 2-cell Wall 2 geometry & log-margin gap helper for `minibatch_cesgd_strict_subbatch_witness`. -/
lemma witness2_two_cell_geometry (X_tr : Fin 4 → Fin 1 → ℝ) {ρ_cell δ_cell_sq : ℝ}
    (hδcell_eq : δ_cell_sq = (1 / 2 : ℝ) * ρ_cell ^ 2) :
    let cellOf : Fin 4 → Fin 2 := fun x => if x.val < 2 then 0 else 1
    let π_X : Fin 4 → ℝ := fun _ => 1 / 4
    let feat : Fin 4 → Fin 1 → ℝ := fun x _ => match x with
      | ⟨0, _⟩ => X_tr 0 0 | ⟨1, _⟩ => X_tr 0 0 + ρ_cell | ⟨2, _⟩ => X_tr 1 0 | ⟨3, _⟩ => X_tr 1 0 + ρ_cell
    let ω : Fin 2 → Fin 4 := fun k => if k = 0 then 0 else 2
    let x_rep : Fin 2 → Fin 4 := fun a => if a = 0 then 0 else 2
    (∑ x : Fin 4, π_X x = 1) ∧ (∀ a : Fin 2, pushCellDist cellOf π_X a = 1 / 2) ∧
    (∀ a : Fin 2, empMeasure (cellOf ∘ ω) a = 1 / 2) ∧
    (∑ x : Fin 4, π_X x * vecNormSq (feat x - feat (x_rep (cellOf x))) = δ_cell_sq) ∧
    (∃ e_val : Fin 2 ≃ {s : Fin 4 // witnessY s = 0}, ∀ k : Fin 2, feat (ω k) = X_tr (e_val k).1) ∧
    ((0 : ℝ) + (1 / 6 : ℝ) < Real.log ((1 / 2 : ℝ) / (2 * (1 / 6 : ℝ)))) := by
  intro cellOf π_X feat ω x_rep
  refine ⟨by simp [π_X], ?_, ?_, ?_, ?_, ?_⟩
  · intro a; unfold pushCellDist; fin_cases a
    · change ∑ x ∈ Finset.univ.filter (fun x : Fin 4 => cellOf x = 0), π_X x = 1 / 2
      rw [show (Finset.univ.filter fun x : Fin 4 => cellOf x = 0) = {0, 1} by decide]; simp [π_X]; norm_num
    · change ∑ x ∈ Finset.univ.filter (fun x : Fin 4 => cellOf x = 1), π_X x = 1 / 2
      rw [show (Finset.univ.filter fun x : Fin 4 => cellOf x = 1) = {2, 3} by decide]; simp [π_X]; norm_num
  · intro a; unfold empMeasure; fin_cases a
    · simp only [Fin.zero_eta]; rw [show (Finset.univ.filter fun k : Fin 2 => (cellOf ∘ ω) k = 0) = {0} by decide]; norm_num
    · simp only [Fin.mk_one]; rw [show (Finset.univ.filter fun k : Fin 2 => (cellOf ∘ ω) k = 1) = {1} by decide]; norm_num
  · rw [hδcell_eq]; simp only [Fin.sum_univ_four, π_X, cellOf, x_rep, feat, vecNormSq, Fin.sum_univ_one, Pi.sub_apply]; norm_num; ring
  · refine ⟨{
      toFun := fun k => if k = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
      invFun := fun s => if s.1 = 0 then 0 else 1
      left_inv := fun k => by fin_cases k <;> decide
      right_inv := fun s => by rcases s with ⟨v, hv⟩; fin_cases v <;> first | rfl | exact absurd hv (by decide)
    }, fun k => by fin_cases k <;> (ext j; fin_cases j; simp [feat, ω])⟩
  · rw [zero_add, show (1 / 2 : ℝ) / (2 * (1 / 6 : ℝ)) = 3 / 2 by norm_num]
    have hexp_le : Real.exp (1 / 3 : ℝ) ≤ 1 + 1 / 3 + (1 / 3 : ℝ) ^ 2 := by
      have h := exp_sub_one_sub_le_sq (δ := (1 / 3 : ℝ)) (by norm_num); linarith only [h]
    have hlog := Real.log_lt_log (Real.exp_pos _) (show Real.exp (1 / 3 : ℝ) < 3 / 2 by linarith only [hexp_le])
    rw [Real.log_exp] at hlog; linarith only [hlog]

/-- 2-cell Dirichlet energy non-negativity & Lipschitz ceiling for `f_st` at `x_rep`. -/
lemma witness2_two_cell_dirichlet_le (f_st : Fin 4 → Fin 2 → ℝ) (feat : Fin 4 → Fin 1 → ℝ) {L_eff step_z : ℝ}
    (hemp_half : ∀ a : Fin 2, empMeasure ((fun x : Fin 4 => if x.val < 2 then (0 : Fin 2) else 1) ∘
      (fun k : Fin 2 => if k = 0 then (0 : Fin 4) else 2)) a = 1 / 2)
    (hLip : vecNorm (f_st 0 - f_st 2) ≤ L_eff * vecNorm (feat 0 - feat 2))
    (hfeat02 : vecNorm (feat 0 - feat 2) = step_z) :
    let K_cell : Fin 2 → Fin 2 → ℝ := fun _ _ => 1
    let cellOf : Fin 4 → Fin 2 := fun x => if x.val < 2 then 0 else 1
    let ω : Fin 2 → Fin 4 := fun k => if k = 0 then 0 else 2
    let x_rep : Fin 2 → Fin 4 := fun a => if a = 0 then 0 else 2
    0 ≤ kernelSelfDirichlet K_cell (empMeasure (cellOf ∘ ω)) (fun a => f_st (x_rep a)) ∧
    kernelSelfDirichlet K_cell (empMeasure (cellOf ∘ ω)) (fun a => f_st (x_rep a)) ≤ (1 / 4 : ℝ) * L_eff ^ 2 * step_z ^ 2 := by
  intro K_cell cellOf ω x_rep
  have h0 : empMeasure (cellOf ∘ ω) 0 = 1 / 2 := hemp_half 0
  have h1 : empMeasure (cellOf ∘ ω) 1 = 1 / 2 := hemp_half 1
  refine ⟨?_, ?_⟩
  · unfold kernelSelfDirichlet kernelCrossDirichlet
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (by rw [hemp_half a]; norm_num)
        (by rw [hemp_half b]; norm_num)) (by norm_num [K_cell])) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have hdir_eq : kernelSelfDirichlet K_cell (empMeasure (cellOf ∘ ω)) (fun a => f_st (x_rep a)) =
        (1 / 4 : ℝ) * vecNormSq (f_st 0 - f_st 2) := by
      simp [kernelSelfDirichlet, kernelCrossDirichlet, vecSq, vecNormSq, Fin.sum_univ_two, h0, h1, K_cell, x_rep]
      ring
    rw [hdir_eq]; rw [hfeat02] at hLip
    have hsq := pow_le_pow_left₀ (vecNorm_nonneg _) hLip 2
    rw [sq_vecNorm, mul_pow] at hsq; linarith only [hsq]

end
end Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
