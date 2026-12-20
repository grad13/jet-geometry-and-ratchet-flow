module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.WitnessStepSelection

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.WitnessFourSampleAlgebra`

Universal `(M2)` `N = 4, C = 2, L = 1, m = ![1, 2]` algebraic verification (`witness_four_sample_check`
and `witness_four_sample_setup`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobSq_nonneg)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure (logitProb_sum_one)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (valleyCard valleyFinset valleyAvg valleyAvgProj)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge (frobSq_mul_le)
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure (stageHiddenEval)

noncomputable section
set_option autoImplicit false

private lemma witness_four_sample_check (W : OrderKJetMotherWavelet)
    (X_tr : Fin 4 → Fin 1 → ℝ) (z_ref step_z X_max v_max δ_σ : ℝ)
    (hstep_pos : 0 < step_z) (hδ_pos : 0 < δ_σ)
    (hvref_ne : W.σ z_ref ≠ 0) (hvref_le : |W.σ z_ref| ≤ v_max)
    (hd01 : |X_tr 0 0 - X_tr 1 0| = step_z) (hd23 : |X_tr 2 0 - X_tr 3 0| = step_z)
    (hXmax : ∀ s : Fin 4, |X_tr s 0| ≤ X_max)
    (hσmax : ∀ s : Fin 4, |W.σ (X_tr s 0)| ≤ v_max)
    (hgap : δ_σ / 3 ≤ (W.σ (X_tr 0 0) + W.σ (X_tr 1 0)) / 2 - (W.σ (X_tr 2 0) + W.σ (X_tr 3 0)) / 2)
    (hsign : (0 ≤ W.σ (X_tr 0 0) - W.σ (X_tr 1 0) ∧ 0 < W.σ (X_tr 3 0) - W.σ (X_tr 2 0)) ∨
             (0 < W.σ (X_tr 1 0) - W.σ (X_tr 0 0) ∧ 0 ≤ W.σ (X_tr 2 0) - W.σ (X_tr 3 0))) :
    let v_ref : ℝ := W.σ z_ref
    let β_min : ℝ := δ_σ / 6
    let μ_act : ℝ := β_min ^ 2 * v_ref ^ 2 / (v_max ^ 2 + β_min ^ 2 + v_ref ^ 2)
    let Λ_0 : ℝ := Real.sqrt 2 * v_max
    let b_lay : ∀ ℓ : ℕ, Fin (witnessM (ℓ + 1)) → ℝ := fun _ i => if i = 0 then 0 else z_ref
    let A_T1 : MultiStageWeights witnessM := fun ℓ => match ℓ with
      | 0 => Matrix.of fun i _ => if i = 0 then (1 : ℝ) else 0
      | _ + 1 => 0
    let H_raw_T1 : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun s j => stageHiddenEval W A_T1 b_lay (X_tr s) 1 j
    let W_0 : Matrix (Fin 2) (Fin 2) ℝ := 0
    X_tr 0 ≠ X_tr 1 ∧ X_tr 2 ≠ X_tr 3 ∧
    |X_tr 0 0 - X_tr 1 0| = step_z ∧ |X_tr 2 0 - X_tr 3 0| = step_z ∧
    (∀ s : Fin 4, |X_tr s 0| ≤ X_max) ∧
    (∀ s : Fin 4, ∀ j : Fin 2, |H_raw_T1 s j| ≤ v_max) ∧
    (∀ v : Fin 2 → ℝ,
      μ_act * (v ⬝ᵥ v) ≤ ((witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))ᵀ *ᵥ v) ⬝ᵥ
        ((witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))ᵀ *ᵥ v)) ∧
    frobSq (((1 / Real.sqrt (4 : ℝ)) • H_raw_T1) -
      witnessU * (witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))) ≤ (1 / 4 : ℝ) * (W.L_σ * step_z) ^ 2 ∧
    (∀ G : Matrix (Fin 2) (Fin 2) ℝ,
      frobSq (((1 / Real.sqrt (4 : ℝ)) • H_raw_T1) * G) ≤ Λ_0 ^ 2 * frobSq G) ∧
    0 < frobSq (fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY) ∧
    0 < ∑ s : Fin 4, frobSq (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY s) ∧
    minibatchCEReadoutGrad ({(0 : Fin 4), (2 : Fin 4)}) H_raw_T1 W_0 witnessY ≠
      fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY := by
  intro v_ref β_min μ_act Λ_0 b_lay A_T1 H_raw_T1 W_0
  have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hβmin_pos : 0 < β_min := by dsimp [β_min]; linarith only [hδ_pos]
  have hH0 : ∀ s : Fin 4, H_raw_T1 s 0 = W.σ (X_tr s 0) := fun s => by
    simp [H_raw_T1, stageHiddenEval, A_T1, b_lay, Matrix.mulVec, dotProduct]
  have hH1 : ∀ s : Fin 4, H_raw_T1 s 1 = v_ref := fun s => by
    simp [H_raw_T1, stageHiddenEval, A_T1, b_lay, v_ref, Matrix.mulVec, dotProduct]
  have hne01 : X_tr 0 ≠ X_tr 1 := by
    intro h; rw [h, sub_self, abs_zero] at hd01; linarith only [hd01, hstep_pos]
  have hne23 : X_tr 2 ≠ X_tr 3 := by
    intro h; rw [h, sub_self, abs_zero] at hd23; linarith only [hd23, hstep_pos]
  have hHmax : ∀ s : Fin 4, ∀ j : Fin 2, |H_raw_T1 s j| ≤ v_max := fun s j => by
    fin_cases j
    · change |H_raw_T1 s 0| ≤ v_max; rw [hH0 s]; exact hσmax s
    · change |H_raw_T1 s 1| ≤ v_max; rw [hH1 s]; exact hvref_le
  let μ_0 : ℝ := (W.σ (X_tr 0 0) + W.σ (X_tr 1 0)) / 2
  let μ_1 : ℝ := (W.σ (X_tr 2 0) + W.σ (X_tr 3 0)) / 2
  have hCoerc : ∀ v : Fin 2 → ℝ,
      μ_act * (v ⬝ᵥ v) ≤ ((witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))ᵀ *ᵥ v) ⬝ᵥ
        ((witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))ᵀ *ᵥ v) := fun v => by
    have hquad : ((witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))ᵀ *ᵥ v) ⬝ᵥ
          ((witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))ᵀ *ᵥ v) =
        (1 / 2 : ℝ) * ((μ_0 * v 0 + μ_1 * v 1) ^ 2 + (v_ref * (v 0 + v 1)) ^ 2) := by
      have hM00 : (witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1)) 0 0 = (1 / Real.sqrt 2) * μ_0 := by
        simp [witnessU, Matrix.mul_apply, Fin.sum_univ_four, hsq4, hH0, μ_0]; ring
      have hM01 : (witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1)) 0 1 = (1 / Real.sqrt 2) * v_ref := by
        simp [witnessU, Matrix.mul_apply, Fin.sum_univ_four, hsq4, hH1]; ring
      have hM10 : (witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1)) 1 0 = (1 / Real.sqrt 2) * μ_1 := by
        simp [witnessU, Matrix.mul_apply, Fin.sum_univ_four, hsq4, hH0, μ_1]; ring
      have hM11 : (witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1)) 1 1 = (1 / Real.sqrt 2) * v_ref := by
        simp [witnessU, Matrix.mul_apply, Fin.sum_univ_four, hsq4, hH1]; ring
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_two,
        hM00, hM01, hM10, hM11]
      have hinv : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsq2_sq]
      calc ((1 / Real.sqrt 2) * μ_0 * v 0 + (1 / Real.sqrt 2) * μ_1 * v 1) *
            ((1 / Real.sqrt 2) * μ_0 * v 0 + (1 / Real.sqrt 2) * μ_1 * v 1) +
            ((1 / Real.sqrt 2) * v_ref * v 0 + (1 / Real.sqrt 2) * v_ref * v 1) *
            ((1 / Real.sqrt 2) * v_ref * v 0 + (1 / Real.sqrt 2) * v_ref * v 1)
          = (1 / Real.sqrt 2) ^ 2 * ((μ_0 * v 0 + μ_1 * v 1) ^ 2 + (v_ref * (v 0 + v 1)) ^ 2) := by ring
        _ = (1 / 2 : ℝ) * ((μ_0 * v 0 + μ_1 * v 1) ^ 2 + (v_ref * (v 0 + v 1)) ^ 2) := by rw [hinv]
    rw [hquad]
    let α : ℝ := (μ_0 + μ_1) / 2
    let β : ℝ := (μ_0 - μ_1) / 2
    have hα_abs : |α| ≤ v_max := by
      have h0 := hσmax 0; have h1 := hσmax 1; have h2 := hσmax 2; have h3 := hσmax 3
      rw [abs_le] at h0 h1 h2 h3 ⊢
      dsimp [α, μ_0, μ_1]
      constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    have hβ_ge : β_min ≤ β := by dsimp [β, β_min, μ_0, μ_1]; linarith only [hgap]
    have hsub := two_by_two_coercivity_lower hα_abs hβmin_pos hβ_ge hvref_ne v
    simpa [α, β, show α + β = μ_0 by dsimp [α, β]; ring, show α - β = μ_1 by dsimp [α, β]; ring] using hsub
  have hLeak : frobSq (((1 / Real.sqrt (4 : ℝ)) • H_raw_T1) -
      witnessU * (witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))) ≤ (1 / 4 : ℝ) * (W.L_σ * step_z) ^ 2 := by
    have hU2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, hsq2_sq]; norm_num
    have hcol1 : ∀ s : Fin 4, (((1 / Real.sqrt (4 : ℝ)) • H_raw_T1) -
        witnessU * (witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))) s 1 = 0 := fun s => by
      fin_cases s <;>
        (simp [witnessU, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, hsq4, hH1];
         ring_nf; rw [hU2]; ring)
    have hrow0 : (((1 / Real.sqrt (4 : ℝ)) • H_raw_T1) -
        witnessU * (witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))) 0 0 =
        (1 / 4 : ℝ) * (W.σ (X_tr 0 0) - W.σ (X_tr 1 0)) := by
      simp [witnessU, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, hsq4, hH0]
      ring_nf; rw [hU2]; ring
    have hrow1 : (((1 / Real.sqrt (4 : ℝ)) • H_raw_T1) -
        witnessU * (witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))) 1 0 =
        (1 / 4 : ℝ) * (W.σ (X_tr 1 0) - W.σ (X_tr 0 0)) := by
      simp [witnessU, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, hsq4, hH0]
      ring_nf; rw [hU2]; ring
    have hrow2 : (((1 / Real.sqrt (4 : ℝ)) • H_raw_T1) -
        witnessU * (witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))) 2 0 =
        (1 / 4 : ℝ) * (W.σ (X_tr 2 0) - W.σ (X_tr 3 0)) := by
      simp [witnessU, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, hsq4, hH0]
      ring_nf; rw [hU2]; ring
    have hrow3 : (((1 / Real.sqrt (4 : ℝ)) • H_raw_T1) -
        witnessU * (witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))) 3 0 =
        (1 / 4 : ℝ) * (W.σ (X_tr 3 0) - W.σ (X_tr 2 0)) := by
      simp [witnessU, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, hsq4, hH0]
      ring_nf; rw [hU2]; ring
    have hlip01 : (W.σ (X_tr 0 0) - W.σ (X_tr 1 0)) ^ 2 ≤ (W.L_σ * step_z) ^ 2 := by
      have h := W.hσ_lip (X_tr 0 0) (X_tr 1 0)
      rw [hd01] at h
      have hp := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs] at hp
    have hlip23 : (W.σ (X_tr 2 0) - W.σ (X_tr 3 0)) ^ 2 ≤ (W.L_σ * step_z) ^ 2 := by
      have h := W.hσ_lip (X_tr 2 0) (X_tr 3 0)
      rw [hd23] at h
      have hp := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs] at hp
    unfold frobSq
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, hcol1, hrow0, hrow1, hrow2, hrow3]
    have hsum_eq : ((1 / 4 : ℝ) * (W.σ (X_tr 0 0) - W.σ (X_tr 1 0))) ^ 2 + 0 ^ 2 +
        (((1 / 4 : ℝ) * (W.σ (X_tr 1 0) - W.σ (X_tr 0 0))) ^ 2 + 0 ^ 2) +
        (((1 / 4 : ℝ) * (W.σ (X_tr 2 0) - W.σ (X_tr 3 0))) ^ 2 + 0 ^ 2) +
        (((1 / 4 : ℝ) * (W.σ (X_tr 3 0) - W.σ (X_tr 2 0))) ^ 2 + 0 ^ 2) =
        (1 / 8 : ℝ) * (W.σ (X_tr 0 0) - W.σ (X_tr 1 0)) ^ 2 +
        (1 / 8 : ℝ) * (W.σ (X_tr 2 0) - W.σ (X_tr 3 0)) ^ 2 := by ring
    rw [hsum_eq]
    linarith only [hlip01, hlip23]
  have hOp : ∀ G : Matrix (Fin 2) (Fin 2) ℝ,
      frobSq (((1 / Real.sqrt (4 : ℝ)) • H_raw_T1) * G) ≤ Λ_0 ^ 2 * frobSq G := fun G => by
    have hH_frob : frobSq ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1) ≤ Λ_0 ^ 2 := by
      have hΛsq : Λ_0 ^ 2 = 2 * v_max ^ 2 := by dsimp [Λ_0]; rw [mul_pow, hsq2_sq]
      rw [hΛsq]
      unfold frobSq
      have hpt : ∀ s : Fin 4, ∀ j : Fin 2, (((1 / Real.sqrt (4 : ℝ)) • H_raw_T1) s j) ^ 2 ≤
          (1 / 4 : ℝ) * v_max ^ 2 := fun s j => by
        simp only [Matrix.smul_apply, smul_eq_mul, hsq4]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hHmax s j) 2
        rw [sq_abs] at h1
        rw [mul_pow]
        linarith only [h1]
      calc ∑ s : Fin 4, ∑ j : Fin 2, (((1 / Real.sqrt (4 : ℝ)) • H_raw_T1) s j) ^ 2
          ≤ ∑ _s : Fin 4, ∑ _j : Fin 2, ((1 / 4 : ℝ) * v_max ^ 2) :=
            Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun j _ => hpt s j
        _ = 2 * v_max ^ 2 := by simp; ring
    exact (frobSq_mul_le _ G).trans (mul_le_mul_of_nonneg_right hH_frob (frobSq_nonneg G))
  have hprob0 : ∀ s : Fin 4, ∀ c : Fin 2,
      logitProb (fun i' c' => (H_raw_T1 * W_0) i' c') s c = 1 / 2 := fun s c => by
    simp [logitProb, W_0]
  have hres0 : ∀ s : Fin 4, sampleCEResidual (H_raw_T1 * W_0) witnessY s 0 =
      if s.val < 2 then -(1 / 2 : ℝ) else 1 / 2 := fun s => by
    unfold sampleCEResidual
    rw [hprob0 s 0]
    fin_cases s <;> simp [witnessY] <;> norm_num
  have hgfull_pos : 0 < frobSq (fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY) := by
    have hentry : fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY 0 0 = -(1 / 4 : ℝ) * (μ_0 - μ_1) := by
      simp [fullbatchCEReadoutGrad, Matrix.mul_apply, baseResidual, logitProb, W_0, Fin.sum_univ_four,
        hH0, witnessY, μ_0, μ_1]
      ring
    have hne0 : fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY 0 0 ≠ 0 := by
      rw [hentry]; dsimp [μ_0, μ_1]; linarith only [hgap, hδ_pos]
    have hsq_pos : 0 < (fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY 0 0) ^ 2 := sq_pos_of_ne_zero hne0
    have hle : (fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY 0 0) ^ 2 ≤
        frobSq (fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY) := by
      unfold frobSq
      simp only [Fin.sum_univ_two]
      linarith only [sq_nonneg (fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY 0 1),
        sq_nonneg (fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY 1 0),
        sq_nonneg (fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY 1 1)]
    linarith only [hsq_pos, hle]
  have hintra0 : sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY 0 0 0 =
      -(1 / 4 : ℝ) * (W.σ (X_tr 0 0) - W.σ (X_tr 1 0)) := by
    simp only [sampleCEReadoutGradIntra, sampleCEReadoutGradCoh, sampleCEReadoutGrad,
      Matrix.sub_apply, Matrix.of_apply, valleyAvgProj, valleyAvg, valleyFinset, valleyCard]
    rw [witnessY_filter_0]
    simp [hH0, hres0]; ring
  have hintra2 : sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY 2 0 0 =
      (1 / 4 : ℝ) * (W.σ (X_tr 2 0) - W.σ (X_tr 3 0)) := by
    simp only [sampleCEReadoutGradIntra, sampleCEReadoutGradCoh, sampleCEReadoutGrad,
      Matrix.sub_apply, Matrix.of_apply, valleyAvgProj, valleyAvg, valleyFinset, valleyCard]
    rw [witnessY_filter_2]
    simp [hH0, hres0]; ring
  have hEintra_pos : 0 < ∑ s : Fin 4, frobSq (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY s) := by
    have hterm_ge : ∀ s : Fin 4, (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY s 0 0) ^ 2 ≤
        frobSq (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY s) := fun s => by
      unfold frobSq; simp only [Fin.sum_univ_two]
      linarith only [sq_nonneg (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY s 0 1),
        sq_nonneg (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY s 1 0),
        sq_nonneg (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY s 1 1)]
    have hsum_ge : (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY 0 0 0) ^ 2 +
        (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY 2 0 0) ^ 2 ≤
        ∑ s : Fin 4, frobSq (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY s) := by
      simp only [Fin.sum_univ_four]
      linarith only [hterm_ge 0, hterm_ge 2, frobSq_nonneg (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY 1),
        frobSq_nonneg (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY 3)]
    rcases hsign with ⟨_, h23⟩ | ⟨h01, _⟩
    · have hpos2 : 0 < (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY 2 0 0) ^ 2 :=
        sq_pos_of_ne_zero (by rw [hintra2]; linarith only [h23])
      linarith only [hsum_ge, hpos2, sq_nonneg (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY 0 0 0)]
    · have hpos0 : 0 < (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY 0 0 0) ^ 2 :=
        sq_pos_of_ne_zero (by rw [hintra0]; linarith only [h01])
      linarith only [hsum_ge, hpos0, sq_nonneg (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY 2 0 0)]
  have hgmb_ne : minibatchCEReadoutGrad ({(0 : Fin 4), (2 : Fin 4)}) H_raw_T1 W_0 witnessY ≠
      fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY := by
    have hcard : ({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)).card = 2 := by decide
    have hNc : ∀ c : Fin 2, 1 ≤ valleyCard witnessY c := fun c => by rw [witnessY_valleyCard c]; omega
    have hstrat02 : ∀ c : Fin 2,
        ((({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)).filter fun s => witnessY s = c).card : ℝ) / ((2 : ℕ) : ℝ) =
        (valleyCard witnessY c : ℝ) / ((4 : ℕ) : ℝ) := fun c => by
      simpa [witnessS] using witnessS_strat 1 c
    have hcoh0 := minibatch_stratified_coherent_imbalance_zero
      ({(0 : Fin 4), (2 : Fin 4)}) H_raw_T1 W_0 witnessY hstrat02
    have hdiff := minibatchCEReadoutGrad_sub_fullbatch_decomp
      ({(0 : Fin 4), (2 : Fin 4)}) hcard H_raw_T1 W_0 witnessY hNc
    rw [hcoh0, add_zero] at hdiff
    have hentry : (minibatchCEReadoutGrad ({(0 : Fin 4), (2 : Fin 4)}) H_raw_T1 W_0 witnessY -
        fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY) 0 0 =
        (1 / 2 : ℝ) * (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY 0 0 0 +
          sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY 2 0 0) := by
      rw [hdiff]
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Nat.cast_ofNat,
        Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)]
    intro hEq
    have h0 : (minibatchCEReadoutGrad ({(0 : Fin 4), (2 : Fin 4)}) H_raw_T1 W_0 witnessY -
        fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY) 0 0 = 0 := by rw [hEq]; simp
    rw [hentry, hintra0, hintra2] at h0
    rcases hsign with ⟨h01, h23⟩ | ⟨h01, h23⟩ <;> linarith only [h0, h01, h23]
  exact ⟨hne01, hne23, hd01, hd23, hXmax, hHmax, hCoerc, hLeak, hOp, hgfull_pos, hEintra_pos, hgmb_ne⟩


/-- Reusable universal `(M2)` 4-sample, 2-hidden-neuron (`L = 1, m = ![1, 2], N = 4, C = 2`)
active feature geometry parameterized by `K ≥ 1`: builds `X_tr`, `b_lay`, `A_T1` with `K`-independent
coercivity `μ_act > 0`, `K`-independent operator norm `Λ_0`, `O(1/K)` intra-valley separation
(`X_tr 0 ≠ X_tr 1`, `X_tr 2 ≠ X_tr 3`), strictly positive full-batch gradient, strictly positive
intra-valley gradient energy, and genuine `g_mb({0, 2}) ≠ g_full` at `W_out_T1 = 0`. -/
lemma witness_four_sample_setup (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) {K : ℕ} (hK1 : 1 ≤ K)
    (hK_gap_κ : W.L_σ * ((W.k_star : ℝ) * W.h / (K : ℝ)) ≤
      W.κ_wave / (3 * (2 : ℝ) ^ (W.k_star - 1))) :
    let D : ℝ := (W.k_star : ℝ) * W.h
    let step_z : ℝ := D / (K : ℝ)
    let v_lo : ℝ := W.σ z_star
    let v_hi : ℝ := W.σ (z_star + D)
    let δ_σ : ℝ := v_hi - v_lo
    let z_ref : ℝ := if |v_lo| ≤ |v_hi| then z_star + D else z_star
    let v_ref : ℝ := W.σ z_ref
    let X_max : ℝ := |z_star| + 2 * D + 1
    let v_max : ℝ := |v_lo| + |v_hi| + W.L_σ * D + 1
    let β_min : ℝ := δ_σ / 6
    let μ_act : ℝ := β_min ^ 2 * v_ref ^ 2 / (v_max ^ 2 + β_min ^ 2 + v_ref ^ 2)
    let Λ_0 : ℝ := Real.sqrt 2 * v_max
    let b_lay : ∀ ℓ : ℕ, Fin (witnessM (ℓ + 1)) → ℝ := fun _ i => if i = 0 then 0 else z_ref
    let A_T1 : MultiStageWeights witnessM := fun ℓ => match ℓ with
      | 0 => Matrix.of fun i _ => if i = 0 then (1 : ℝ) else 0
      | _ + 1 => 0
    ∃ X_tr : Fin 4 → Fin 1 → ℝ,
      let H_raw_T1 : Matrix (Fin 4) (Fin 2) ℝ :=
        Matrix.of fun s j => stageHiddenEval W A_T1 b_lay (X_tr s) 1 j
      let W_0 : Matrix (Fin 2) (Fin 2) ℝ := 0
      X_tr 0 ≠ X_tr 1 ∧ X_tr 2 ≠ X_tr 3 ∧
      |X_tr 0 0 - X_tr 1 0| = step_z ∧ |X_tr 2 0 - X_tr 3 0| = step_z ∧
      (∀ s : Fin 4, |X_tr s 0| ≤ X_max) ∧
      (∀ s : Fin 4, ∀ j : Fin 2, |H_raw_T1 s j| ≤ v_max) ∧
      (∀ v : Fin 2 → ℝ,
        μ_act * (v ⬝ᵥ v) ≤ ((witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))ᵀ *ᵥ v) ⬝ᵥ
          ((witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))ᵀ *ᵥ v)) ∧
      frobSq (((1 / Real.sqrt (4 : ℝ)) • H_raw_T1) -
        witnessU * (witnessUᵀ * ((1 / Real.sqrt (4 : ℝ)) • H_raw_T1))) ≤ (1 / 4 : ℝ) * (W.L_σ * step_z) ^ 2 ∧
      (∀ G : Matrix (Fin 2) (Fin 2) ℝ,
        frobSq (((1 / Real.sqrt (4 : ℝ)) • H_raw_T1) * G) ≤ Λ_0 ^ 2 * frobSq G) ∧
      0 < frobSq (fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY) ∧
      0 < ∑ s : Fin 4, frobSq (sampleCEReadoutGradIntra H_raw_T1 W_0 witnessY s) ∧
      minibatchCEReadoutGrad ({(0 : Fin 4), (2 : Fin 4)}) H_raw_T1 W_0 witnessY ≠
        fullbatchCEReadoutGrad H_raw_T1 W_0 witnessY := by
  intro D step_z v_lo v_hi δ_σ z_ref v_ref X_max v_max β_min μ_act Λ_0 b_lay A_T1
  have hK_gap : W.L_σ * ((W.k_star : ℝ) * W.h / (K : ℝ)) ≤
      (W.σ (z_star + (W.k_star : ℝ) * W.h) - W.σ z_star) / 3 := by
    have hsp := active_span_ge_kappa W hz_star
    have hrew : W.κ_wave / (3 * (2 : ℝ) ^ (W.k_star - 1)) =
        (W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)) / 3 := by ring
    linarith only [hK_gap_κ, hsp, hrew]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hD_pos : 0 < D := mul_pos (by exact_mod_cast (by have := W.hk_ge_two; omega : 0 < W.k_star)) W.hh_pos
  have hstep_pos : 0 < step_z := div_pos hD_pos hK_pos
  have hstep_le_D : step_z ≤ D := div_le_self hD_pos.le hK_ge1
  have hδ_pos : 0 < δ_σ := active_span_pos W hz_star
  have hvref_abs_ge : δ_σ / 2 ≤ |v_ref| := by
    have htri : δ_σ ≤ |v_hi| + |v_lo| := by
      have h1 := abs_sub v_hi v_lo; rwa [abs_of_pos hδ_pos] at h1
    dsimp [v_ref, z_ref]
    split_ifs with hle
    · change δ_σ / 2 ≤ |v_hi|; linarith only [htri, hle]
    · change δ_σ / 2 ≤ |v_lo|; linarith only [htri, hle]
  have hvref_ne : W.σ z_ref ≠ 0 := by
    intro h0; change |W.σ z_ref| ≥ _ at hvref_abs_ge; rw [h0, abs_zero] at hvref_abs_ge
    linarith only [hvref_abs_ge, hδ_pos]
  have hLD_nn : 0 ≤ W.L_σ * D := mul_nonneg W.hL_pos.le hD_pos.le
  have hvref_le_vmax : |W.σ z_ref| ≤ v_max := by
    dsimp [z_ref, v_max]
    split_ifs <;> linarith only [abs_nonneg v_lo, abs_nonneg v_hi, hLD_nn]
  obtain ⟨z_a, hza_lo, hzb_hi, hΔ_pos, hΔ_le⟩ := exists_small_positive_step W hz_star hK1
  let z_b : ℝ := z_a + step_z
  let v_a : ℝ := W.σ z_a
  let v_b : ℝ := W.σ z_b
  have hLstep_le : W.L_σ * step_z ≤ W.L_σ * D := mul_le_mul_of_nonneg_left hstep_le_D W.hL_pos.le
  by_cases hcase : v_a - v_lo < δ_σ / 2
  · let X_tr : Fin 4 → Fin 1 → ℝ := fun s _ =>
      match s with
      | ⟨0, _⟩ => z_star + D + step_z
      | ⟨1, _⟩ => z_star + D
      | ⟨2, _⟩ => z_a
      | ⟨3, _⟩ => z_b
    refine ⟨X_tr, witness_four_sample_check W X_tr z_ref step_z X_max v_max δ_σ
      hstep_pos hδ_pos hvref_ne hvref_le_vmax ?_ ?_ ?_ ?_ ?_ (Or.inl ⟨?_, ?_⟩)⟩
    · simp [X_tr, abs_of_pos hstep_pos]
    · simp only [X_tr, z_b, show z_a - (z_a + step_z) = -step_z by ring, abs_neg, abs_of_pos hstep_pos]
    · intro s
      fin_cases s <;>
        ( simp only [X_tr, z_b]
          rw [abs_le]
          constructor <;>
            linarith only [le_abs_self z_star, neg_le_abs z_star, hD_pos, hstep_pos, hstep_le_D, hza_lo, hzb_hi])
    · intro s
      have hhi_step : W.σ (z_star + D + step_z) - v_hi ≤ W.L_σ * step_z := by
        have h := W.hσ_lip (z_star + D + step_z) (z_star + D)
        rw [show (z_star + D + step_z) - (z_star + D) = step_z by ring, abs_of_pos hstep_pos] at h
        exact (le_abs_self _).trans h
      have hhi_mono : v_hi ≤ W.σ (z_star + D + step_z) := W.hσ_mono _ _ (by linarith only [hstep_pos])
      have hva_lo : v_lo ≤ v_a := W.hσ_mono _ _ hza_lo
      have hvb_hi : v_b ≤ v_hi := W.hσ_mono _ _ hzb_hi
      fin_cases s <;>
        ( simp only [X_tr]
          rw [abs_le]
          constructor <;>
            linarith only [le_abs_self v_hi, neg_le_abs v_hi, le_abs_self v_lo, neg_le_abs v_lo,
              abs_nonneg v_lo, abs_nonneg v_hi, hLD_nn, hLstep_le, hhi_step, hhi_mono, hva_lo, hvb_hi, hΔ_pos])
    · simp only [X_tr]
      have hhi_mono : v_hi ≤ W.σ (z_star + D + step_z) := W.hσ_mono _ _ (by linarith only [hstep_pos])
      linarith only [hcase, hΔ_le, hK_gap, hhi_mono]
    · simp only [X_tr]; exact sub_nonneg.mpr (W.hσ_mono _ _ (by linarith only [hstep_pos]))
    · simp only [X_tr]; exact hΔ_pos
  · push Not at hcase
    let X_tr : Fin 4 → Fin 1 → ℝ := fun s _ =>
      match s with
      | ⟨0, _⟩ => z_a
      | ⟨1, _⟩ => z_b
      | ⟨2, _⟩ => z_star
      | ⟨3, _⟩ => z_star - step_z
    refine ⟨X_tr, witness_four_sample_check W X_tr z_ref step_z X_max v_max δ_σ
      hstep_pos hδ_pos hvref_ne hvref_le_vmax ?_ ?_ ?_ ?_ ?_ (Or.inr ⟨?_, ?_⟩)⟩
    · simp only [X_tr, z_b, show z_a - (z_a + step_z) = -step_z by ring, abs_neg, abs_of_pos hstep_pos]
    · simp only [X_tr, show z_star - (z_star - step_z) = step_z by ring, abs_of_pos hstep_pos]
    · intro s
      fin_cases s <;>
        ( simp only [X_tr, z_b]
          rw [abs_le]
          constructor <;>
            linarith only [le_abs_self z_star, neg_le_abs z_star, hD_pos, hstep_pos, hstep_le_D, hza_lo, hzb_hi])
    · intro s
      have hlo_step : v_lo - W.σ (z_star - step_z) ≤ W.L_σ * step_z := by
        have h := W.hσ_lip z_star (z_star - step_z)
        rw [show z_star - (z_star - step_z) = step_z by ring, abs_of_pos hstep_pos] at h
        exact (le_abs_self _).trans h
      have hlo_mono : W.σ (z_star - step_z) ≤ v_lo := W.hσ_mono _ _ (by linarith only [hstep_pos])
      have hva_lo : v_lo ≤ v_a := W.hσ_mono _ _ hza_lo
      have hvb_hi : v_b ≤ v_hi := W.hσ_mono _ _ hzb_hi
      fin_cases s <;>
        ( simp only [X_tr]
          rw [abs_le]
          constructor <;>
            linarith only [le_abs_self v_hi, neg_le_abs v_hi, le_abs_self v_lo, neg_le_abs v_lo,
              abs_nonneg v_lo, abs_nonneg v_hi, hLD_nn, hLstep_le, hlo_step, hlo_mono, hva_lo, hvb_hi, hΔ_pos])
    · simp only [X_tr]
      have hlo_mono : W.σ (z_star - step_z) ≤ v_lo := W.hσ_mono _ _ (by linarith only [hstep_pos])
      dsimp only [v_a, v_lo, z_b] at hcase hlo_mono ⊢
      linarith only [hcase, hΔ_pos, hlo_mono, hδ_pos]
    · simp only [X_tr]; exact hΔ_pos
    · simp only [X_tr]; exact sub_nonneg.mpr (W.hσ_mono _ _ (by linarith only [hstep_pos]))


end
end Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
