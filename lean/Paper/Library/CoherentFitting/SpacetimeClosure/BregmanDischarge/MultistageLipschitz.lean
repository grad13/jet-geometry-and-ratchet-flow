module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanDischarge.ActiveShellStability

/-!
# `BregmanDischarge.MultistageLipschitz`

Deterministic `(M2)` multi-stage affine and `L^2(μ)` bare-MLP hidden-map Lipschitz
sensitivity on Frobenius balls (`m2_multistage_hidden_lipschitz_on_ball`,
`bareMLP_hidden_lipschitz_l2_on_ball`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner
  (gram pairing quadForm RelLower gram_isHermitian posDef_of_quad_pos relLower_posDef relLower_det_transfer)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
  (frobInner frobInner_self frobInner_comm frobInner_sub_right frobSq_nonneg
   frobInner_sq_le_mul_frobSq frobInner_mul_left active_laplacian_pythagorean_energy_floor
   active_shell_coercivity_gradient_floor underparam_full_ntk_det_zero)
open Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
  (lse_quad_upper_0p10 logistic_dpo_is_bregman_margin_loss_and_self_attenuates)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (empirical_ce_quad_descent_upper_0p10 baseResidual_normSq_le_two_div logitProb_pos logitProb_sum_one)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_zero vecNorm_smul vecNorm_add_le
   vecNorm_sub_le dotProduct_le_vecNorm_mul)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
  (meanZeroProj meanZeroProj_sub vecNorm_meanZeroProj_le)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze (logisticResidual_bounds)

noncomputable section
set_option autoImplicit false

/-! ## Section 3 — Concrete `(M2)` Multi-Stage Affine & Dense-MLP Lipschitz Sensitivity -/

private lemma vecNorm_sigma_diff_le (W : OrderKJetMotherWavelet) {m : ℕ} (u v : Fin m → ℝ) :
    vecNorm (fun i => W.σ (u i) - W.σ (v i)) ≤ W.L_σ * vecNorm (u - v) := by
  have hsq : vecNormSq (fun i => W.σ (u i) - W.σ (v i)) ≤ W.L_σ ^ 2 * vecNormSq (u - v) := by
    unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    have hl := W.hσ_lip (u i) (v i)
    rw [← sq_abs (W.σ (u i) - W.σ (v i)), Pi.sub_apply, ← sq_abs (u i - v i), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hl 2
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq W.hL_pos.le] at hrt

private lemma vecNorm_sigma_le (W : OrderKJetMotherWavelet) {m : ℕ} (u : Fin m → ℝ) :
    vecNorm (fun i => W.σ (u i)) ≤ |W.σ 0| * Real.sqrt (m : ℝ) + W.L_σ * vecNorm u := by
  have hsplit : (fun i => W.σ (u i)) = (fun _ => W.σ 0) + (fun i => W.σ (u i) - W.σ 0) := by
    ext i; simp
  have h0 : vecNorm (fun _ : Fin m => W.σ 0) = |W.σ 0| * Real.sqrt (m : ℝ) := by
    unfold vecNorm vecNormSq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq_eq_abs, mul_comm]
  have h1 := vecNorm_sigma_diff_le W u 0
  rw [sub_zero] at h1
  exact (hsplit ▸ vecNorm_add_le _ _).trans (add_le_add h0.le h1)

/-- Recursive layerwise envelope `Z_cap, H_cap, L_z` for general `(M1)+(M2)` multi-stage affine operators. -/
def m2StageZCap (W : OrderKJetMotherWavelet) (m : ℕ → ℕ) (G_in B_b0 G_st B_bst R_x : ℝ) : ℕ → ℝ
  | 0 => G_in * R_x + B_b0
  | ℓ + 1 => G_st * (|W.σ 0| * Real.sqrt (m ℓ) + W.L_σ * m2StageZCap W m G_in B_b0 G_st B_bst R_x ℓ) + B_bst

def m2StageHCap (W : OrderKJetMotherWavelet) (m : ℕ → ℕ) (G_in B_b0 G_st B_bst R_x : ℝ) (ℓ : ℕ) : ℝ :=
  |W.σ 0| * Real.sqrt (m ℓ) + W.L_σ * m2StageZCap W m G_in B_b0 G_st B_bst R_x ℓ

def m2StageLipCoeff (W : OrderKJetMotherWavelet) (m : ℕ → ℕ) (G_in B_b0 G_st B_bst R_x : ℝ) : ℕ → ℝ
  | 0 => R_x + 1
  | ℓ + 1 => W.L_σ * G_st * m2StageLipCoeff W m G_in B_b0 G_st B_bst R_x ℓ +
      m2StageHCap W m G_in B_b0 G_st B_bst R_x ℓ + 1

lemma m2StageZCap_nonneg (W : OrderKJetMotherWavelet) (m : ℕ → ℕ) {G_in B_b0 G_st B_bst R_x : ℝ}
    (hGin : 0 ≤ G_in) (hBb0 : 0 ≤ B_b0) (hGst : 0 ≤ G_st) (hBbst : 0 ≤ B_bst) (hRx : 0 ≤ R_x) :
    ∀ ℓ : ℕ, 0 ≤ m2StageZCap W m G_in B_b0 G_st B_bst R_x ℓ
  | 0 => add_nonneg (mul_nonneg hGin hRx) hBb0
  | ℓ + 1 =>
      add_nonneg (mul_nonneg hGst (add_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg W.hL_pos.le (m2StageZCap_nonneg W m hGin hBb0 hGst hBbst hRx ℓ)))) hBbst

lemma m2StageLipCoeff_nonneg (W : OrderKJetMotherWavelet) (m : ℕ → ℕ) {G_in B_b0 G_st B_bst R_x : ℝ}
    (hGin : 0 ≤ G_in) (hBb0 : 0 ≤ B_b0) (hGst : 0 ≤ G_st) (hBbst : 0 ≤ B_bst) (hRx : 0 ≤ R_x) :
    ∀ ℓ : ℕ, 0 ≤ m2StageLipCoeff W m G_in B_b0 G_st B_bst R_x ℓ
  | 0 => by dsimp [m2StageLipCoeff]; linarith
  | ℓ + 1 => by
      dsimp [m2StageLipCoeff, m2StageHCap]
      have hz := m2StageZCap_nonneg W m hGin hBb0 hGst hBbst hRx ℓ
      have hl := m2StageLipCoeff_nonneg W m hGin hBb0 hGst hBbst hRx ℓ
      have hL := W.hL_pos.le
      positivity

/-- General `(M1)` redundant multi-stage affine operator across heterogeneous widths `m : ℕ → ℕ`. -/
structure MultiStageAffineOp (d : ℕ) (m : ℕ → ℕ) where
  A_in : (Fin d → ℝ) →ₗ[ℝ] (Fin (m 0) → ℝ)
  b_in : Fin (m 0) → ℝ
  A_stage : ∀ ℓ : ℕ, (Fin (m ℓ) → ℝ) →ₗ[ℝ] (Fin (m (ℓ + 1)) → ℝ)
  b_stage : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ

/-- Zero witness for `MultiStageAffineOp d m`. -/
def witnessMultiStageAffineOp (d : ℕ) (m : ℕ → ℕ) : MultiStageAffineOp d m where
  A_in := 0
  b_in := 0
  A_stage := fun _ => 0
  b_stage := fun _ => 0

/-- **Deterministic `(M2)` Multi-Stage Affine Hidden-Map Lipschitz Sensitivity on the Ball**:
for ANY `(M1)+(M2)` redundant multi-stage affine operators `Φ₁, Φ₂ : MultiStageAffineOp d m` on
arbitrary heterogeneous widths `m : ℕ → ℕ` (MLP, CNN, ResNet, Attention projections),
`generalStageHTrace` is Lipschitz with explicit depth-indexed constant `W.L_σ * m2StageLipCoeff`. -/
theorem m2_multistage_hidden_lipschitz_on_ball (W : OrderKJetMotherWavelet) {d : ℕ} (m : ℕ → ℕ)
    (L_hid : ℕ) (Φ₁ Φ₂ : MultiStageAffineOp d m)
    (x : Fin d → ℝ) {G_in B_b0 G_st B_bst R_x d_in d_b0 d_st d_bst : ℝ}
    (hGin : 0 ≤ G_in) (hBb0 : 0 ≤ B_b0) (hGst : 0 ≤ G_st) (hBbst : 0 ≤ B_bst) (hRx : 0 ≤ R_x)
    (hAin' : vecNorm (Φ₂.A_in x) ≤ G_in * R_x) (hbin' : vecNorm Φ₂.b_in ≤ B_b0)
    (hAst : ∀ ℓ < L_hid, ∀ v : Fin (m ℓ) → ℝ, vecNorm (Φ₁.A_stage ℓ v) ≤ G_st * vecNorm v)
    (hAst' : ∀ ℓ < L_hid, ∀ v : Fin (m ℓ) → ℝ, vecNorm (Φ₂.A_stage ℓ v) ≤ G_st * vecNorm v)
    (hbst' : ∀ ℓ < L_hid, vecNorm (Φ₂.b_stage ℓ) ≤ B_bst)
    (hDin : vecNorm (Φ₁.A_in x - Φ₂.A_in x) ≤ d_in * R_x) (hDb0 : vecNorm (Φ₁.b_in - Φ₂.b_in) ≤ d_b0)
    (hDst : ∀ ℓ < L_hid, ∀ v : Fin (m ℓ) → ℝ, vecNorm (Φ₁.A_stage ℓ v - Φ₂.A_stage ℓ v) ≤ d_st * vecNorm v)
    (hDbst : ∀ ℓ < L_hid, vecNorm (Φ₁.b_stage ℓ - Φ₂.b_stage ℓ) ≤ d_bst)
    (δ : ℝ) (hd1 : d_in ≤ δ) (hd2 : d_b0 ≤ δ) (hd3 : d_st ≤ δ) (hd4 : d_bst ≤ δ) (hδ_nn : 0 ≤ δ) :
    ∀ ℓ : ℕ, ℓ ≤ L_hid →
      vecNorm (generalStageZTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x ℓ) ≤
        m2StageZCap W m G_in B_b0 G_st B_bst R_x ℓ ∧
      vecNorm (generalStageHTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x ℓ) ≤
        m2StageHCap W m G_in B_b0 G_st B_bst R_x ℓ ∧
      vecNorm (generalStageZTrace W.σ Φ₁.A_in Φ₁.b_in Φ₁.A_stage Φ₁.b_stage x ℓ -
          generalStageZTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x ℓ) ≤
        m2StageLipCoeff W m G_in B_b0 G_st B_bst R_x ℓ * δ ∧
      vecNorm (generalStageHTrace W.σ Φ₁.A_in Φ₁.b_in Φ₁.A_stage Φ₁.b_stage x ℓ -
          generalStageHTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x ℓ) ≤
        W.L_σ * m2StageLipCoeff W m G_in B_b0 G_st B_bst R_x ℓ * δ := by
  have _ := hGin; have _ := hBb0; have _ := hBbst
  intro ℓ
  induction ℓ with
  | zero =>
    intro _
    have hz0 : vecNorm (generalStageZTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x 0) ≤
        m2StageZCap W m G_in B_b0 G_st B_bst R_x 0 :=
      (vecNorm_add_le (Φ₂.A_in x) Φ₂.b_in).trans (add_le_add hAin' hbin')
    have hh0 : vecNorm (generalStageHTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x 0) ≤
        m2StageHCap W m G_in B_b0 G_st B_bst R_x 0 :=
      (vecNorm_sigma_le W _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz0 W.hL_pos.le))
    have hdz0 : vecNorm (generalStageZTrace W.σ Φ₁.A_in Φ₁.b_in Φ₁.A_stage Φ₁.b_stage x 0 -
        generalStageZTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x 0) ≤
        m2StageLipCoeff W m G_in B_b0 G_st B_bst R_x 0 * δ := by
      have hsplit : generalStageZTrace W.σ Φ₁.A_in Φ₁.b_in Φ₁.A_stage Φ₁.b_stage x 0 -
          generalStageZTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x 0 =
          (Φ₁.A_in x - Φ₂.A_in x) + (Φ₁.b_in - Φ₂.b_in) := by
        simp [generalStageZTrace]; abel
      rw [hsplit]
      have htri := (vecNorm_add_le (Φ₁.A_in x - Φ₂.A_in x) (Φ₁.b_in - Φ₂.b_in)).trans (add_le_add hDin hDb0)
      have hlin : d_in * R_x + d_b0 ≤ (R_x + 1) * δ := by nlinarith
      exact htri.trans hlin
    have hdh0 : vecNorm (generalStageHTrace W.σ Φ₁.A_in Φ₁.b_in Φ₁.A_stage Φ₁.b_stage x 0 -
        generalStageHTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x 0) ≤
        W.L_σ * m2StageLipCoeff W m G_in B_b0 G_st B_bst R_x 0 * δ :=
      ((vecNorm_sigma_diff_le W _ _).trans (mul_le_mul_of_nonneg_left hdz0 W.hL_pos.le)).trans_eq (by ring)
    exact ⟨hz0, hh0, hdz0, hdh0⟩
  | succ ℓ ih =>
    intro hℓ
    obtain ⟨_, hh_ih, _, hdh_ih⟩ := ih (Nat.le_of_succ_le hℓ)
    have hlt : ℓ < L_hid := Nat.lt_of_succ_le hℓ
    have hz_succ : vecNorm (generalStageZTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x (ℓ + 1)) ≤
        m2StageZCap W m G_in B_b0 G_st B_bst R_x (ℓ + 1) := by
      change vecNorm (Φ₂.A_stage ℓ (generalStageHTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x ℓ) + Φ₂.b_stage ℓ) ≤ _
      exact (vecNorm_add_le _ _).trans (add_le_add
        ((hAst' ℓ hlt _).trans (mul_le_mul_of_nonneg_left hh_ih hGst)) (hbst' ℓ hlt))
    have hh_succ : vecNorm (generalStageHTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x (ℓ + 1)) ≤
        m2StageHCap W m G_in B_b0 G_st B_bst R_x (ℓ + 1) :=
      (vecNorm_sigma_le W _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz_succ W.hL_pos.le))
    have hdz_succ : vecNorm (generalStageZTrace W.σ Φ₁.A_in Φ₁.b_in Φ₁.A_stage Φ₁.b_stage x (ℓ + 1) -
        generalStageZTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x (ℓ + 1)) ≤
        m2StageLipCoeff W m G_in B_b0 G_st B_bst R_x (ℓ + 1) * δ := by
      let h_l := generalStageHTrace W.σ Φ₁.A_in Φ₁.b_in Φ₁.A_stage Φ₁.b_stage x ℓ
      let h'_l := generalStageHTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x ℓ
      have hsplit : generalStageZTrace W.σ Φ₁.A_in Φ₁.b_in Φ₁.A_stage Φ₁.b_stage x (ℓ + 1) -
          generalStageZTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x (ℓ + 1) =
          Φ₁.A_stage ℓ (h_l - h'_l) + (Φ₁.A_stage ℓ h'_l - Φ₂.A_stage ℓ h'_l) + (Φ₁.b_stage ℓ - Φ₂.b_stage ℓ) := by
        change (Φ₁.A_stage ℓ h_l + Φ₁.b_stage ℓ) - (Φ₂.A_stage ℓ h'_l + Φ₂.b_stage ℓ) = _
        rw [map_sub]; abel
      rw [hsplit]
      have h1 := (vecNorm_add_le _ _).trans (add_le_add ((vecNorm_add_le _ _).trans
        (add_le_add (hAst ℓ hlt (h_l - h'_l)) (hDst ℓ hlt h'_l))) (hDbst ℓ hlt))
      have hH_nn : 0 ≤ m2StageHCap W m G_in B_b0 G_st B_bst R_x ℓ := (vecNorm_nonneg _).trans hh_ih
      have hd_st_eff : d_st * vecNorm h'_l ≤ δ * m2StageHCap W m G_in B_b0 G_st B_bst R_x ℓ := by
        rcases le_or_gt 0 d_st with hd0 | hdneg
        · exact mul_le_mul hd3 hh_ih (vecNorm_nonneg _) hδ_nn
        · have h_nonpos : d_st * vecNorm h'_l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hdneg.le (vecNorm_nonneg _)
          exact h_nonpos.trans (mul_nonneg hδ_nn hH_nn)
      have h2 : G_st * vecNorm (h_l - h'_l) + d_st * vecNorm h'_l + d_bst ≤
          G_st * (W.L_σ * m2StageLipCoeff W m G_in B_b0 G_st B_bst R_x ℓ * δ) +
          δ * m2StageHCap W m G_in B_b0 G_st B_bst R_x ℓ + δ := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hdh_ih hGst) hd_st_eff) hd4
      have h3 : G_st * (W.L_σ * m2StageLipCoeff W m G_in B_b0 G_st B_bst R_x ℓ * δ) +
          δ * m2StageHCap W m G_in B_b0 G_st B_bst R_x ℓ + δ =
          m2StageLipCoeff W m G_in B_b0 G_st B_bst R_x (ℓ + 1) * δ := by
        dsimp [m2StageLipCoeff]; ring
      exact h1.trans (h2.trans_eq h3)
    have hdh_succ : vecNorm (generalStageHTrace W.σ Φ₁.A_in Φ₁.b_in Φ₁.A_stage Φ₁.b_stage x (ℓ + 1) -
        generalStageHTrace W.σ Φ₂.A_in Φ₂.b_in Φ₂.A_stage Φ₂.b_stage x (ℓ + 1)) ≤
        W.L_σ * m2StageLipCoeff W m G_in B_b0 G_st B_bst R_x (ℓ + 1) * δ :=
      ((vecNorm_sigma_diff_le W _ _).trans (mul_le_mul_of_nonneg_left hdz_succ W.hL_pos.le)).trans_eq (by ring)
    exact ⟨hz_succ, hh_succ, hdz_succ, hdh_succ⟩

/-- Combined hidden parameter Frobenius distance for `BareMLPParam` (`W₁, b₁, W_hid, b_hid`). -/
def bareMLPHidDist {k m d C : ℕ} (θ₁ θ₂ : BareMLPParam k m d C) : ℝ :=
  Real.sqrt (frobSq (θ₁.W₁ - θ₂.W₁) + vecNormSq (θ₁.b₁ - θ₂.b₁) +
    ∑ ℓ : Fin (k + 1), (frobSq (θ₁.W_hid ℓ - θ₂.W_hid ℓ) + vecNormSq (θ₁.b_hid ℓ - θ₂.b_hid ℓ)))

private lemma m2Stage_affine_in_rx (W : OrderKJetMotherWavelet) (m : ℕ → ℕ)
    {G_in B_b0 G_st B_bst : ℝ} (hGin : 0 ≤ G_in) (hBb0 : 0 ≤ B_b0)
    (hGst : 0 ≤ G_st) (hBbst : 0 ≤ B_bst) :
    ∀ ℓ : ℕ,
      (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ r : ℝ, m2StageZCap W m G_in B_b0 G_st B_bst r ℓ = a * r + b) ∧
      (∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∀ r : ℝ, m2StageLipCoeff W m G_in B_b0 G_st B_bst r ℓ = c * r + d)
  | 0 => ⟨⟨G_in, B_b0, hGin, hBb0, fun _ => rfl⟩, ⟨1, 1, zero_le_one, zero_le_one, fun r => by simp [m2StageLipCoeff]⟩⟩
  | ℓ + 1 => by
      obtain ⟨⟨a, b, ha, hb, hZ⟩, ⟨c, d, hc, hd, hL⟩⟩ := m2Stage_affine_in_rx W m hGin hBb0 hGst hBbst ℓ
      have hLσ : 0 ≤ W.L_σ := W.hL_pos.le
      refine ⟨⟨G_st * W.L_σ * a, G_st * (|W.σ 0| * Real.sqrt (m ℓ) + W.L_σ * b) + B_bst,
          by positivity, by positivity, fun r => by dsimp [m2StageZCap]; rw [hZ r]; ring⟩,
        ⟨W.L_σ * G_st * c + W.L_σ * a, W.L_σ * G_st * d + |W.σ 0| * Real.sqrt (m ℓ) + W.L_σ * b + 1,
          by positivity, by positivity, fun r => by dsimp [m2StageLipCoeff, m2StageHCap]; rw [hL r, hZ r]; ring⟩⟩

private lemma m2StageLipCoeff_sq_le_one (W : OrderKJetMotherWavelet) (m : ℕ → ℕ)
    {G_in B_b0 G_st B_bst r : ℝ} (hGin : 0 ≤ G_in) (hBb0 : 0 ≤ B_b0)
    (hGst : 0 ≤ G_st) (hBbst : 0 ≤ B_bst) (ℓ : ℕ) :
    m2StageLipCoeff W m G_in B_b0 G_st B_bst r ℓ ^ 2 ≤
      m2StageLipCoeff W m G_in B_b0 G_st B_bst 1 ℓ ^ 2 * (r ^ 2 + 1) := by
  obtain ⟨c, d, hc, hd, hL⟩ := (m2Stage_affine_in_rx W m hGin hBb0 hGst hBbst ℓ).2
  rw [hL r, hL 1]
  nlinarith [sq_nonneg (c - d * r), mul_nonneg hc hd, sq_nonneg r]

/-- **Pure `L^2(μ)` Bare-MLP Hidden-Map Lipschitz Sensitivity on the Ball (Law 2 — Zero Per-Sample `ℓ_∞` Cap)**:
requires ONLY the empirical `L^2(μ)` average `(1 / N) ∑ s, vecNormSq (X s) ≤ R_X^2` (NO `∀ s, vecNorm (X s) ≤ R_x`
sample cap), proving `‖H_emp θ₁ - H_emp θ₂‖_F ≤ L_H_l2 * bareMLPHidDist θ₁ θ₂`. -/
theorem bareMLP_hidden_lipschitz_l2_on_ball (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (hN : 1 ≤ N) (X : Fin N → Fin d → ℝ) (θ_0 : BareMLPParam k m d C)
    {G_10 B_b10 G_st0 B_bst0 R_X B_hid : ℝ}
    (hG10 : 0 ≤ G_10) (hBb10 : 0 ≤ B_b10) (hGst0 : 0 ≤ G_st0) (hBbst0 : 0 ≤ B_bst0)
    (hBhid : 0 ≤ B_hid)
    (hX_l2 : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ R_X ^ 2)
    (hW1_0 : ∀ v : Fin d → ℝ, vecNorm (θ_0.W₁ *ᵥ v) ≤ G_10 * vecNorm v)
    (hb1_0 : vecNorm θ_0.b₁ ≤ B_b10)
    (hWst_0 : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm (θ_0.W_hid ℓ *ᵥ v) ≤ G_st0 * vecNorm v)
    (hbst_0 : ∀ ℓ : Fin (k + 1), vecNorm (θ_0.b_hid ℓ) ≤ B_bst0)
    (θ₁ θ₂ : BareMLPParam k m d C)
    (hθ₁ : bareMLPHidDist θ₁ θ_0 ≤ B_hid) (hθ₂ : bareMLPHidDist θ₂ θ_0 ≤ B_hid) :
    let L_H_l2 := W.L_σ * m2StageLipCoeff W (fun _ => m) (G_10 + B_hid) (B_b10 + B_hid)
      (G_st0 + B_hid) (B_bst0 + B_hid) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)
    let H_emp : BareMLPParam k m d C → Matrix (Fin N) (Fin m) ℝ := fun θ =>
      Matrix.of fun s j => (1 / Real.sqrt (N : ℝ)) * bareMLPHTrace W.σ θ (X s) (Fin.last (k + 1)) j
    Real.sqrt (frobSq (H_emp θ₁ - H_emp θ₂)) ≤ L_H_l2 * bareMLPHidDist θ₁ θ₂ := by
  intro L_H_l2 H_emp
  let δ := bareMLPHidDist θ₁ θ₂
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
  have hterm_le : ∀ (φ₁ φ₂ : BareMLPParam k m d C) {R : ℝ}, bareMLPHidDist φ₁ φ₂ ≤ R →
      Real.sqrt (frobSq (φ₁.W₁ - φ₂.W₁)) ≤ R ∧
      vecNorm (φ₁.b₁ - φ₂.b₁) ≤ R ∧
      (∀ ℓ : Fin (k + 1), Real.sqrt (frobSq (φ₁.W_hid ℓ - φ₂.W_hid ℓ)) ≤ R) ∧
      (∀ ℓ : Fin (k + 1), vecNorm (φ₁.b_hid ℓ - φ₂.b_hid ℓ) ≤ R) := by
    intro φ₁ φ₂ R hR
    have hs_nn : 0 ≤ ∑ ℓ : Fin (k + 1), (frobSq (φ₁.W_hid ℓ - φ₂.W_hid ℓ) + vecNormSq (φ₁.b_hid ℓ - φ₂.b_hid ℓ)) :=
      Finset.sum_nonneg fun ℓ _ => add_nonneg (frobSq_nonneg _) (vecNormSq_nonneg _)
    refine ⟨(Real.sqrt_le_sqrt (by linarith [frobSq_nonneg (φ₁.W₁ - φ₂.W₁), vecNormSq_nonneg (φ₁.b₁ - φ₂.b₁), hs_nn])).trans hR,
      (Real.sqrt_le_sqrt (by linarith [frobSq_nonneg (φ₁.W₁ - φ₂.W₁), vecNormSq_nonneg (φ₁.b₁ - φ₂.b₁), hs_nn])).trans hR,
      fun ℓ => ?_, fun ℓ => ?_⟩
    · have h1 := Finset.single_le_sum (f := fun r : Fin (k + 1) => frobSq (φ₁.W_hid r - φ₂.W_hid r) + vecNormSq (φ₁.b_hid r - φ₂.b_hid r))
        (fun r _ => add_nonneg (frobSq_nonneg _) (vecNormSq_nonneg _)) (Finset.mem_univ ℓ)
      exact (Real.sqrt_le_sqrt (by linarith [frobSq_nonneg (φ₁.W₁ - φ₂.W₁), vecNormSq_nonneg (φ₁.b₁ - φ₂.b₁), vecNormSq_nonneg (φ₁.b_hid ℓ - φ₂.b_hid ℓ)])).trans hR
    · have h1 := Finset.single_le_sum (f := fun r : Fin (k + 1) => frobSq (φ₁.W_hid r - φ₂.W_hid r) + vecNormSq (φ₁.b_hid r - φ₂.b_hid r))
        (fun r _ => add_nonneg (frobSq_nonneg _) (vecNormSq_nonneg _)) (Finset.mem_univ ℓ)
      exact (Real.sqrt_le_sqrt (by linarith [frobSq_nonneg (φ₁.W₁ - φ₂.W₁), vecNormSq_nonneg (φ₁.b₁ - φ₂.b₁), frobSq_nonneg (φ₁.W_hid ℓ - φ₂.W_hid ℓ)])).trans hR
  obtain ⟨_, _, hWst_10, _⟩ := hterm_le θ₁ θ_0 hθ₁
  obtain ⟨hW1_20, hb1_20, hWst_20, hbst_20⟩ := hterm_le θ₂ θ_0 hθ₂
  obtain ⟨hW1_12, hb1_12, hWst_12, hbst_12⟩ := hterm_le θ₁ θ₂ (le_rfl : δ ≤ δ)
  have hop_st : ∀ φ : BareMLPParam k m d C,
      (∀ ℓ : Fin (k + 1), Real.sqrt (frobSq (φ.W_hid ℓ - θ_0.W_hid ℓ)) ≤ B_hid) →
      ∀ ℓ < k + 1, ∀ v : Fin m → ℝ, vecNorm (bareMLPStageOp φ ℓ v) ≤ (G_st0 + B_hid) * vecNorm v := by
    intro φ hφ ℓ hℓ v
    simp only [bareMLPStageOp, hℓ, ↓reduceDIte, Matrix.mulVecLin_apply]
    have hsplit : φ.W_hid ⟨ℓ, hℓ⟩ *ᵥ v = θ_0.W_hid ⟨ℓ, hℓ⟩ *ᵥ v + (φ.W_hid ⟨ℓ, hℓ⟩ - θ_0.W_hid ⟨ℓ, hℓ⟩) *ᵥ v := by
      rw [Matrix.sub_mulVec]; simp
    rw [hsplit]
    exact (vecNorm_add_le _ _).trans ((add_le_add (hWst_0 ⟨ℓ, hℓ⟩ v)
      ((mat_mulVec_norm_le_frob _ v).trans (mul_le_mul_of_nonneg_right (hφ ⟨ℓ, hℓ⟩) (vecNorm_nonneg v)))).trans_eq (by ring))
  let L_1 := m2StageLipCoeff W (fun _ => m) (G_10 + B_hid) (B_b10 + B_hid) (G_st0 + B_hid) (B_bst0 + B_hid) 1 (k + 1)
  have hL1_nn : 0 ≤ L_1 := m2StageLipCoeff_nonneg W _ (by linarith) (by linarith) (by linarith) (by linarith) zero_le_one (k + 1)
  have hpt_sq : ∀ s : Fin N,
      vecNormSq (bareMLPHTrace W.σ θ₁ (X s) (Fin.last (k + 1)) -
        bareMLPHTrace W.σ θ₂ (X s) (Fin.last (k + 1))) ≤
      (W.L_σ * L_1 * δ) ^ 2 * (vecNormSq (X s) + 1) := fun s => by
    have hpt : vecNorm (bareMLPHTrace W.σ θ₁ (X s) (Fin.last (k + 1)) -
        bareMLPHTrace W.σ θ₂ (X s) (Fin.last (k + 1))) ≤
        W.L_σ * m2StageLipCoeff W (fun _ => m) (G_10 + B_hid) (B_b10 + B_hid)
          (G_st0 + B_hid) (B_bst0 + B_hid) (vecNorm (X s)) (k + 1) * δ := by
      rw [(bareMLPTrace_eq_generalStageTrace W.σ θ₁ (X s) (Fin.last (k + 1))).2,
        (bareMLPTrace_eq_generalStageTrace W.σ θ₂ (X s) (Fin.last (k + 1))).2, Fin.val_last]
      refine (m2_multistage_hidden_lipschitz_on_ball W (fun _ => m) (k + 1)
        ⟨θ₁.W₁.mulVecLin, θ₁.b₁, bareMLPStageOp θ₁, bareMLPStageBias θ₁⟩
        ⟨θ₂.W₁.mulVecLin, θ₂.b₁, bareMLPStageOp θ₂, bareMLPStageBias θ₂⟩ (X s)
        (by linarith) (by linarith) (by linarith) (by linarith) (vecNorm_nonneg (X s))
        ?_ ?_ (hop_st θ₁ hWst_10) (hop_st θ₂ hWst_20) ?_ ?_ hb1_12 ?_ ?_
        δ le_rfl le_rfl le_rfl le_rfl hδ_nn (k + 1) le_rfl).2.2.2
      · have hsp : θ₂.W₁ *ᵥ X s = θ_0.W₁ *ᵥ X s + (θ₂.W₁ - θ_0.W₁) *ᵥ X s := by rw [Matrix.sub_mulVec]; simp
        simp only [Matrix.mulVecLin_apply]; rw [hsp]
        exact (vecNorm_add_le _ _).trans ((add_le_add (hW1_0 (X s))
          ((mat_mulVec_norm_le_frob _ _).trans (mul_le_mul_of_nonneg_right hW1_20 (vecNorm_nonneg _)))).trans_eq (by ring))
      · have hsp : θ₂.b₁ = θ_0.b₁ + (θ₂.b₁ - θ_0.b₁) := by abel
        exact (hsp ▸ vecNorm_add_le _ _).trans (add_le_add hb1_0 hb1_20)
      · intro ℓ hℓ; simp only [bareMLPStageBias, hℓ, ↓reduceDIte]
        have hsp : θ₂.b_hid ⟨ℓ, hℓ⟩ = θ_0.b_hid ⟨ℓ, hℓ⟩ + (θ₂.b_hid ⟨ℓ, hℓ⟩ - θ_0.b_hid ⟨ℓ, hℓ⟩) := by abel
        exact (hsp ▸ vecNorm_add_le _ _).trans (add_le_add (hbst_0 ⟨ℓ, hℓ⟩) (hbst_20 ⟨ℓ, hℓ⟩))
      · simp only [Matrix.mulVecLin_apply, ← Matrix.sub_mulVec]
        exact (mat_mulVec_norm_le_frob _ _).trans (mul_le_mul_of_nonneg_right hW1_12 (vecNorm_nonneg _))
      · intro ℓ hℓ v
        simp only [bareMLPStageOp, hℓ, ↓reduceDIte, Matrix.mulVecLin_apply, ← Matrix.sub_mulVec]
        exact (mat_mulVec_norm_le_frob _ v).trans (mul_le_mul_of_nonneg_right (hWst_12 ⟨ℓ, hℓ⟩) (vecNorm_nonneg v))
      · intro ℓ hℓ; simp only [bareMLPStageBias, hℓ, ↓reduceDIte]; exact hbst_12 ⟨ℓ, hℓ⟩
    have hsq1 := pow_le_pow_left₀ (vecNorm_nonneg _) hpt 2
    rw [sq_vecNorm] at hsq1
    have hlip_sq := m2StageLipCoeff_sq_le_one W (fun _ => m)
      (G_in := G_10 + B_hid) (B_b0 := B_b10 + B_hid) (G_st := G_st0 + B_hid) (B_bst := B_bst0 + B_hid)
      (r := vecNorm (X s)) (add_nonneg hG10 hBhid) (add_nonneg hBb10 hBhid)
      (add_nonneg hGst0 hBhid) (add_nonneg hBbst0 hBhid) (k + 1)
    rw [sq_vecNorm] at hlip_sq
    calc vecNormSq (bareMLPHTrace W.σ θ₁ (X s) (Fin.last (k + 1)) -
            bareMLPHTrace W.σ θ₂ (X s) (Fin.last (k + 1)))
        ≤ (W.L_σ * m2StageLipCoeff W (fun _ => m) (G_10 + B_hid) (B_b10 + B_hid)
            (G_st0 + B_hid) (B_bst0 + B_hid) (vecNorm (X s)) (k + 1) * δ) ^ 2 := hsq1
      _ = (W.L_σ * δ) ^ 2 * m2StageLipCoeff W (fun _ => m) (G_10 + B_hid) (B_b10 + B_hid)
            (G_st0 + B_hid) (B_bst0 + B_hid) (vecNorm (X s)) (k + 1) ^ 2 := by ring
      _ ≤ (W.L_σ * δ) ^ 2 * (L_1 ^ 2 * (vecNormSq (X s) + 1)) :=
            mul_le_mul_of_nonneg_left hlip_sq (sq_nonneg _)
      _ = (W.L_σ * L_1 * δ) ^ 2 * (vecNormSq (X s) + 1) := by ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hLH_nn : 0 ≤ L_H_l2 := mul_nonneg (mul_nonneg W.hL_pos.le hL1_nn) (Real.sqrt_nonneg _)
  have hsq : frobSq (H_emp θ₁ - H_emp θ₂) ≤ (L_H_l2 * δ) ^ 2 := by
    have hrow : ∀ s : Fin N, ∑ j : Fin m, ((H_emp θ₁ - H_emp θ₂) s j) ^ 2 =
        (1 / (N : ℝ)) * vecNormSq (bareMLPHTrace W.σ θ₁ (X s) (Fin.last (k + 1)) -
          bareMLPHTrace W.σ θ₂ (X s) (Fin.last (k + 1))) := fun s => by
      unfold vecNormSq H_emp; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.sub_apply, Matrix.of_apply, Pi.sub_apply]
      rw [show (1 / Real.sqrt (N : ℝ)) * bareMLPHTrace W.σ θ₁ (X s) (Fin.last (k + 1)) j -
          (1 / Real.sqrt (N : ℝ)) * bareMLPHTrace W.σ θ₂ (X s) (Fin.last (k + 1)) j =
          (1 / Real.sqrt (N : ℝ)) * (bareMLPHTrace W.σ θ₁ (X s) (Fin.last (k + 1)) j -
            bareMLPHTrace W.σ θ₂ (X s) (Fin.last (k + 1)) j) by ring, mul_pow, _root_.one_div_pow,
        Real.sq_sqrt hN_pos.le, one_div]
    unfold frobSq
    simp_rw [hrow]
    rw [← Finset.mul_sum]
    have hsum1 : ∑ s : Fin N, vecNormSq (bareMLPHTrace W.σ θ₁ (X s) (Fin.last (k + 1)) -
        bareMLPHTrace W.σ θ₂ (X s) (Fin.last (k + 1))) ≤
        (W.L_σ * L_1 * δ) ^ 2 * ((∑ s : Fin N, vecNormSq (X s)) + (N : ℝ)) := by
      calc ∑ s : Fin N, vecNormSq (bareMLPHTrace W.σ θ₁ (X s) (Fin.last (k + 1)) -
              bareMLPHTrace W.σ θ₂ (X s) (Fin.last (k + 1)))
          ≤ ∑ s : Fin N, (W.L_σ * L_1 * δ) ^ 2 * (vecNormSq (X s) + 1) :=
              Finset.sum_le_sum fun s _ => hpt_sq s
        _ = (W.L_σ * L_1 * δ) ^ 2 * ∑ s : Fin N, (vecNormSq (X s) + 1) := (Finset.mul_sum ..).symm
        _ = (W.L_σ * L_1 * δ) ^ 2 * ((∑ s : Fin N, vecNormSq (X s)) + (N : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have havg : (1 / (N : ℝ)) * ((∑ s : Fin N, vecNormSq (X s)) + (N : ℝ)) ≤ R_X ^ 2 + 1 := by
      rw [mul_add, show (1 / (N : ℝ)) * (N : ℝ) = 1 by field_simp [hN_pos.ne']]; linarith
    calc (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (bareMLPHTrace W.σ θ₁ (X s) (Fin.last (k + 1)) -
            bareMLPHTrace W.σ θ₂ (X s) (Fin.last (k + 1)))
        ≤ (1 / (N : ℝ)) * ((W.L_σ * L_1 * δ) ^ 2 * ((∑ s : Fin N, vecNormSq (X s)) + (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = (W.L_σ * L_1 * δ) ^ 2 * ((1 / (N : ℝ)) * ((∑ s : Fin N, vecNormSq (X s)) + (N : ℝ))) := by ring
      _ ≤ (W.L_σ * L_1 * δ) ^ 2 * (R_X ^ 2 + 1) := mul_le_mul_of_nonneg_left havg (sq_nonneg _)
      _ = (L_H_l2 * δ) ^ 2 := by
            dsimp [L_H_l2, L_1]
            simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ R_X ^ 2 + 1)]; ring
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hLH_nn hδ_nn))


end
end Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
