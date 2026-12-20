module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.MinibatchPoincareVariance

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.OneStepExpectedDescent`

Rock 5a: True without-replacement mini-batch sampling (`1 ≤ B ≤ N`), valley-stratified zero
coherent imbalance, Poincaré variance damping, unconditional 1-step expected CE descent, and Law 4 conservation.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
  (frobInner frobInner_self frobInner_comm frobInner_mul_left frobSq_nonneg)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (empirical_ce_quad_descent_upper_0p10 baseResidual_normSq_le_two_div logitProb_sum_one)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (valleyFinset valleyCard valleyAvg valleyAvgProj sum_valley_sub_valleyAvg_eq_zero
   valleyIntra_row_sum_eq_zero within_valley_poincare_minibatch_bridge)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (frobSq_add_le_two frobSq_mul_le)
noncomputable section
set_option autoImplicit false


lemma frobInner_smul_right_mb {m n : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

/-- **Unconditional One-Step Expected CE Descent + Expected Within-Valley Variance Bound
(`minibatch_one_step_expected_ce_descent`, Lemma A.22(2) Exact Expectation Formulation)**:
averages the exact 1-step Bregman cross-entropy upper bound uniformly over ALL without-replacement
size-`B` mini-batches `S ∈ F_B = (Finset.univ : Finset (Fin N)).powersetCard B` (`1 ≤ B ≤ N`,
`2 ≤ N`, `2 ≤ C`), **with zero pathwise event conditioning**.

Explicit space separation:
- `sampleCEReadoutGradIntra` uses the **sample-space** intra-valley orthogonal projection
  `(I_N - Π_val)` (`valleyAvgProj y` on `Fin N`), strictly distinct from feature-space
  orthogonality `Q_{ℓ-1}^⊥`.
- Exact unbiasedness `(1 / |F_B|) ∑_{S ∈ F_B} g_mb(S) = g_full` cancels the linear expectation
  noise AND yields the exact Pythagorean quadratic split
  `E_B[‖H_emp * g_mb(S)‖_F^2] = ‖H_emp * g_full‖_F^2 + E_B[‖H_emp * (g_mb(S) - g_full)‖_F^2]`,
  bounding the expected loss drop directly by Lemma A.22(2)'s sample-space Poincaré variance
  `minibatchSamplingFactor N B * (E_W / lam_tr)` plus inter-valley coherent sampling variance `V_coh`
  (which vanishes identically when `V_coh = 0`, giving the sharper factor-`1` bound). -/
theorem minibatch_one_step_expected_ce_descent {N B C m : ℕ}
    (hN : 2 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N) (hC : 2 ≤ C)
    (H_raw : Matrix (Fin N) (Fin m) ℝ) (W_out : Matrix (Fin m) (Fin C) ℝ)
    (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c)
    {η_out Λ_eff lam_tr E_W : ℝ} (_hη : 0 ≤ η_out) (_hΛ : 0 ≤ Λ_eff) (hlam : 0 < lam_tr)
    (hOp : ∀ G : Matrix (Fin m) (Fin C) ℝ,
      frobSq (((1 / Real.sqrt (N : ℝ)) • H_raw) * G) ≤ Λ_eff ^ 2 * frobSq G)
    (hpoinc : lam_tr * ((1 / (N : ℝ)) *
      ∑ s : Fin N, frobSq (sampleCEReadoutGradIntra H_raw W_out y s)) ≤ E_W) :
    let F_B := (Finset.univ : Finset (Fin N)).powersetCard B
    let g_full := fullbatchCEReadoutGrad H_raw W_out y
    let ξ_coh : Finset (Fin N) → Matrix (Fin m) (Fin C) ℝ := fun S =>
      ((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradCoh H_raw W_out y s) -
        ((1 / (N : ℝ)) • ∑ s : Fin N, sampleCEReadoutGradCoh H_raw W_out y s)
    let V_coh : ℝ := (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B, frobSq (ξ_coh S)
    let L_curr := empiricalCELoss (fun i c => (H_raw * W_out) i c) y
    let L_next := fun S =>
      empiricalCELoss (fun i c => (H_raw * (W_out - η_out • minibatchCEReadoutGrad S H_raw W_out y)) i c) y
    (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B, L_next S ≤
      L_curr - η_out * (1 - η_out * Λ_eff ^ 2) * frobSq g_full +
        η_out ^ 2 * Λ_eff ^ 2 * (2 * (minibatchSamplingFactor N B * (E_W / lam_tr)) + 2 * V_coh) ∧
    ((∀ S ∈ F_B, ξ_coh S = 0) →
      (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B, L_next S ≤
        L_curr - η_out * (1 - η_out * Λ_eff ^ 2) * frobSq g_full +
          η_out ^ 2 * Λ_eff ^ 2 * (minibatchSamplingFactor N B * (E_W / lam_tr))) := by
  intro F_B g_full ξ_coh V_coh L_curr L_next
  have hN1 : 1 ≤ N := by omega
  have hC1 : 1 ≤ C := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hFB_pos : 0 < F_B.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hBN
  have hFB_posR : (0 : ℝ) < (F_B.card : ℝ) := by exact_mod_cast hFB_pos
  have hPoinc_mb := minibatch_readout_poincare_variance_bound hN hB1 hBN H_raw W_out y hNc hlam hpoinc
  let H_emp : Matrix (Fin N) (Fin m) ℝ := (1 / Real.sqrt (N : ℝ)) • H_raw
  let F_0 : Matrix (Fin N) (Fin C) ℝ := H_emp * W_out
  let R_0 : Matrix (Fin N) (Fin C) ℝ := Matrix.of fun i c =>
    Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw * W_out) i' c')) y i c
  have hHR_eq : H_empᵀ * R_0 = g_full := by
    ext j c
    simp only [H_emp, R_0, g_full, fullbatchCEReadoutGrad, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_; field_simp [hsqN]
  have hstep_breg : ∀ S : Finset (Fin N),
      L_next S ≤ L_curr - η_out * frobInner g_full (minibatchCEReadoutGrad S H_raw W_out y) +
        η_out ^ 2 * frobSq (H_emp * minibatchCEReadoutGrad S H_raw W_out y) := fun S => by
    let g_S := minibatchCEReadoutGrad S H_raw W_out y
    let f : LogitSpace N C := fun i c => (H_raw * W_out) i c
    let f' : LogitSpace N C := fun i c => (H_raw * (W_out - η_out • g_S)) i c
    have hq := (empirical_ce_quad_descent_upper_0p10 hN1 hC1 f f' y).2
    have hdiff : ∀ i c, (f' - f) i c = Real.sqrt (N : ℝ) * (((-η_out) • (H_emp * g_S)) i c) := fun i c => by
      change (H_raw * (W_out - η_out • g_S)) i c - (H_raw * W_out) i c = _
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, sub_sub_cancel_left]
      simp only [H_emp, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      field_simp [hsqN]
    have hin : baseInner (baseResidual (logitProb f) y) (f' - f) =
        -η_out * frobInner g_full g_S := by
      have h1 : baseInner (baseResidual (logitProb f) y) (f' - f) =
          frobInner R_0 ((-η_out) • (H_emp * g_S)) := by
        unfold baseInner frobInner R_0
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
        rw [hdiff i c]; simp only [Matrix.of_apply]; ring
      rw [h1, frobInner_smul_right_mb, frobInner_comm, frobInner_mul_left, hHR_eq, frobInner_comm]
    have hns : (1 / (N : ℝ)) * baseNormSq (f' - f) = η_out ^ 2 * frobSq (H_emp * g_S) := by
      unfold baseNormSq frobSq
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hdiff i c, Matrix.smul_apply, smul_eq_mul, mul_pow, mul_pow, neg_sq,
        Real.sq_sqrt hN_pos.le]
      field_simp [hN_pos.ne']
    rw [hin, hns] at hq
    change empiricalCELoss f' y ≤ empiricalCELoss f y - η_out * frobInner g_full g_S +
      η_out ^ 2 * frobSq (H_emp * g_S)
    linarith
  have havg_sum : (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B, L_next S ≤
      L_curr - η_out * ((1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
        frobInner g_full (minibatchCEReadoutGrad S H_raw W_out y)) +
      η_out ^ 2 * ((1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
        frobSq (H_emp * minibatchCEReadoutGrad S H_raw W_out y)) := by
    have hsum := Finset.sum_le_sum fun S (_ : S ∈ F_B) => hstep_breg S
    have hmul := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hFB_posR.le)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum] at hmul
    have hconst : (1 / (F_B.card : ℝ)) * ((F_B.card : ℝ) * L_curr) = L_curr := by
      field_simp [hFB_posR.ne']
    linarith [hmul, hconst]
  have havg_unbiased : (1 / (F_B.card : ℝ)) • ∑ S ∈ F_B, minibatchCEReadoutGrad S H_raw W_out y = g_full := by
    ext j c
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact hPoinc_mb.1 j c
  have hlin_exact : (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
      frobInner g_full (minibatchCEReadoutGrad S H_raw W_out y) = frobSq g_full := by
    have hpull : (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
        frobInner g_full (minibatchCEReadoutGrad S H_raw W_out y) =
        frobInner g_full ((1 / (F_B.card : ℝ)) • ∑ S ∈ F_B, minibatchCEReadoutGrad S H_raw W_out y) := by
      rw [frobInner_smul_right_mb]; congr 1
      unfold frobInner
      simp only [Matrix.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    rw [hpull, havg_unbiased, frobInner_self]
  have hquad_pyth : (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
      frobSq (H_emp * minibatchCEReadoutGrad S H_raw W_out y) =
      frobSq (H_emp * g_full) + (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
        frobSq (H_emp * (minibatchCEReadoutGrad S H_raw W_out y - g_full)) := by
    have hpt : ∀ S ∈ F_B,
        frobSq (H_emp * minibatchCEReadoutGrad S H_raw W_out y) =
          frobSq (H_emp * g_full) +
          2 * frobInner (H_emp * g_full) (H_emp * (minibatchCEReadoutGrad S H_raw W_out y - g_full)) +
          frobSq (H_emp * (minibatchCEReadoutGrad S H_raw W_out y - g_full)) := fun S _ => by
      have hsp : H_emp * minibatchCEReadoutGrad S H_raw W_out y =
          H_emp * g_full + H_emp * (minibatchCEReadoutGrad S H_raw W_out y - g_full) := by
        rw [← Matrix.mul_add, add_sub_cancel]
      rw [hsp]
      unfold frobSq frobInner
      simp only [Matrix.add_apply]
      have hcell : ∀ i c, ((H_emp * g_full) i c +
            (H_emp * (minibatchCEReadoutGrad S H_raw W_out y - g_full)) i c) ^ 2 =
          (H_emp * g_full) i c ^ 2 +
          2 * ((H_emp * g_full) i c *
            (H_emp * (minibatchCEReadoutGrad S H_raw W_out y - g_full)) i c) +
          (H_emp * (minibatchCEReadoutGrad S H_raw W_out y - g_full)) i c ^ 2 := fun i c => by ring
      simp_rw [hcell, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hzero_cross : ∑ S ∈ F_B,
        frobInner (H_emp * g_full) (H_emp * (minibatchCEReadoutGrad S H_raw W_out y - g_full)) = 0 := by
      have hsum_diff : ∑ S ∈ F_B, (minibatchCEReadoutGrad S H_raw W_out y - g_full) = 0 := by
        ext j c
        simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.zero_apply, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]
        have h1 := hPoinc_mb.1 j c
        have h2 : ∑ S ∈ F_B, minibatchCEReadoutGrad S H_raw W_out y j c = (F_B.card : ℝ) * g_full j c := by
          have hm : (F_B.card : ℝ) * ((1 / (F_B.card : ℝ)) *
              ∑ S ∈ F_B, minibatchCEReadoutGrad S H_raw W_out y j c) =
              (F_B.card : ℝ) * g_full j c := congrArg (fun x => (F_B.card : ℝ) * x) h1
          rw [← mul_assoc, mul_one_div_cancel hFB_posR.ne', one_mul] at hm
          exact hm
        linarith
      have hsum_H : ∑ S ∈ F_B, H_emp * (minibatchCEReadoutGrad S H_raw W_out y - g_full) = 0 := by
        have hdist : ∑ S ∈ F_B, H_emp * (minibatchCEReadoutGrad S H_raw W_out y - g_full) =
            H_emp * ∑ S ∈ F_B, (minibatchCEReadoutGrad S H_raw W_out y - g_full) := by
          ext i c
          simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hdist, hsum_diff, Matrix.mul_zero]
      have hpull : ∑ S ∈ F_B,
          frobInner (H_emp * g_full) (H_emp * (minibatchCEReadoutGrad S H_raw W_out y - g_full)) =
          frobInner (H_emp * g_full) (∑ S ∈ F_B, H_emp * (minibatchCEReadoutGrad S H_raw W_out y - g_full)) := by
        unfold frobInner
        simp only [Matrix.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      rw [hpull, hsum_H]
      simp [frobInner]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hzero_cross, mul_zero, add_zero, mul_add]
    have hconst : (1 / (F_B.card : ℝ)) * ((F_B.card : ℝ) * frobSq (H_emp * g_full)) =
        frobSq (H_emp * g_full) := by field_simp [hFB_posR.ne']
    rw [hconst]
  have hvar_op : (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
      frobSq (H_emp * (minibatchCEReadoutGrad S H_raw W_out y - g_full)) ≤
      Λ_eff ^ 2 * ((1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
        frobSq (minibatchCEReadoutGrad S H_raw W_out y - g_full)) := by
    have hsum := Finset.sum_le_sum fun S (_ : S ∈ F_B) =>
      hOp (minibatchCEReadoutGrad S H_raw W_out y - g_full)
    rw [← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hFB_posR.le)
    linarith [show (1 / (F_B.card : ℝ)) * (Λ_eff ^ 2 * ∑ S ∈ F_B,
      frobSq (minibatchCEReadoutGrad S H_raw W_out y - g_full)) =
      Λ_eff ^ 2 * ((1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
        frobSq (minibatchCEReadoutGrad S H_raw W_out y - g_full)) by ring]
  have hcore_bound : (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B, L_next S ≤
      L_curr - η_out * (1 - η_out * Λ_eff ^ 2) * frobSq g_full +
        η_out ^ 2 * Λ_eff ^ 2 * ((1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
          frobSq (minibatchCEReadoutGrad S H_raw W_out y - g_full)) := by
    rw [hlin_exact, hquad_pyth] at havg_sum
    have hOp_g := hOp g_full
    have hη2 : 0 ≤ η_out ^ 2 := sq_nonneg η_out
    nlinarith [havg_sum, hOp_g, hvar_op]
  refine ⟨?_, fun hcoh0 => ?_⟩
  · have hsplit_var : (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
        frobSq (minibatchCEReadoutGrad S H_raw W_out y - g_full) ≤
        2 * (minibatchSamplingFactor N B * (E_W / lam_tr)) + 2 * V_coh := by
      have hpt : ∀ S ∈ F_B, frobSq (minibatchCEReadoutGrad S H_raw W_out y - g_full) ≤
          2 * frobSq ((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra H_raw W_out y s) +
          2 * frobSq (ξ_coh S) := fun S hS => by
        have hcard : S.card = B := (Finset.mem_powersetCard.mp hS).2
        rw [minibatchCEReadoutGrad_sub_fullbatch_decomp S hcard H_raw W_out y hNc]
        exact frobSq_add_le_two _ _
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hFB_posR.le)
      linarith [hPoinc_mb.2.1, show (1 / (F_B.card : ℝ)) *
        (2 * ∑ S ∈ F_B, frobSq ((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra H_raw W_out y s) +
         2 * ∑ S ∈ F_B, frobSq (ξ_coh S)) =
        2 * ((1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
          frobSq ((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra H_raw W_out y s)) + 2 * V_coh by
        dsimp [V_coh]; ring]
    exact hcore_bound.trans (by
      have hfac : 0 ≤ η_out ^ 2 * Λ_eff ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      nlinarith)
  · have hsplit_exact : (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
        frobSq (minibatchCEReadoutGrad S H_raw W_out y - g_full) ≤
        minibatchSamplingFactor N B * (E_W / lam_tr) := by
      have hcon : ∑ S ∈ F_B, frobSq (minibatchCEReadoutGrad S H_raw W_out y - g_full) =
          ∑ S ∈ F_B, frobSq ((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra H_raw W_out y s) :=
        Finset.sum_congr rfl fun S hS => by
          have hcard : S.card = B := (Finset.mem_powersetCard.mp hS).2
          have h0 : ((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradCoh H_raw W_out y s) -
              ((1 / (N : ℝ)) • ∑ s : Fin N, sampleCEReadoutGradCoh H_raw W_out y s) = 0 := hcoh0 S hS
          rw [minibatchCEReadoutGrad_sub_fullbatch_decomp S hcard H_raw W_out y hNc,
            h0, add_zero]
      rw [hcon]
      exact hPoinc_mb.2.1
    exact hcore_bound.trans (by
      have hfac : 0 ≤ η_out ^ 2 * Λ_eff ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      nlinarith)

/-- **Law 4 Exact Readout Common-Mode Conservation Under Mini-Batch CE-SGD**:
for any without-replacement mini-batch sequence `S_seq : ℕ → Finset (Fin N)`, every per-sample
softmax residual sums to `0` across classes, so `W_out(t) *ᵥ 1_C = W_out(0) *ᵥ 1_C` identically. -/
theorem minibatch_ce_Wout_common_mode_conserved {N C m : ℕ} (hC : 1 ≤ C)
    (y : Fin N → Fin C) {Θ_hid : Type*}
    (H_raw : Θ_hid → Matrix (Fin N) (Fin m) ℝ)
    (step_hid : Θ_hid → Matrix (Fin m) (Fin C) ℝ → Θ_hid)
    (S_seq : ℕ → Finset (Fin N)) (θ_hid_0 : Θ_hid) (W_out_0 : Matrix (Fin m) (Fin C) ℝ)
    (η_out : ℝ) :
    let step : ℕ → Θ_hid × Matrix (Fin m) (Fin C) ℝ → Θ_hid × Matrix (Fin m) (Fin C) ℝ :=
      fun t p => (step_hid p.1 p.2, p.2 - η_out • minibatchCEReadoutGrad (S_seq t) (H_raw p.1) p.2 y)
    let traj : ℕ → Θ_hid × Matrix (Fin m) (Fin C) ℝ :=
      fun t => Nat.rec (θ_hid_0, W_out_0) step t
    ∀ t : ℕ, (traj t).2 *ᵥ (fun _ : Fin C => (1 : ℝ)) = W_out_0 *ᵥ (fun _ : Fin C => (1 : ℝ)) := by
  intro step traj t
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((step t (traj t)).2) *ᵥ (fun _ : Fin C => (1 : ℝ)) = W_out_0 *ᵥ (fun _ : Fin C => (1 : ℝ))
    have hgrad0 : minibatchCEReadoutGrad (S_seq t) (H_raw (traj t).1) (traj t).2 y *ᵥ
        (fun _ : Fin C => (1 : ℝ)) = 0 := by
      ext j
      simp only [minibatchCEReadoutGrad, sampleCEReadoutGrad, sampleCEResidual, Matrix.mulVec,
        dotProduct, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, mul_one,
        Pi.zero_apply]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hzero_s : ∀ s ∈ S_seq t,
          ∑ c : Fin C, H_raw (traj t).1 s j *
            (logitProb (fun i' c' => (H_raw (traj t).1 * (traj t).2) i' c') s c -
              if c = y s then (1 : ℝ) else 0) = 0 := fun s _ => by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, logitProb_sum_one hC]
        simp
      rw [Finset.sum_eq_zero hzero_s, mul_zero]
    dsimp [step]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hgrad0, smul_zero, sub_zero, ih]


end
end Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
