module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.TwoPhaseDischarge
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BregmanCELoewnerCone
public import Paper.Library.Common.SchurLDLTAlgebra

/-!
# `DirectTrajectoryWallTwoBridge`

Direct trajectory-to-Wall-2 closure eliminating exogenous `τ_*`, `σ_out = 1`, and `hfact`:
1. `readout_movement_lower_bound_of_margin_arrival` (`σ_out = c_out / √m_L` non-lazy readout floor),
2. `direct_baremlp_two_phase_to_wall2_enclosure` (`BareMLPParam` two-phase → Wall-2 + non-lazy readout + `c_trans`),
3. `derived_readout_factorization_of_bregman_nullspace` (CE-SGD span induction → `V_out = H_coh`, `ρ_align_VH = 1`).
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix Classical RealInnerProductSpace
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss (infoNCELoss)
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (logitProb baseResidual)
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (gram pairing quadForm)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobSq_nonneg)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg vecNorm_sub_le)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (valleyFinset valleyCard valleyAvg lse_valley_quotient_identity_and_margin_discharge)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (bareMLPHidDist bareMLP_hidden_lipschitz_l2_on_ball m2StageLipCoeff m2StageLipCoeff_nonneg frob_add_le)
open Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure
  (bareMLPAugFeatRaw bareMLPTwoPhaseCESGDTraj bareMLPTwoPhaseCESGDTraj_step bareMLPHidGradCap
   bareMLP_logitGrad_eq_N_mul_baseResidual bareMLPHidDist_self two_phase_nonlazy_full_trajectory_discharge)
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
  (prodWeight empMeasure pushCellDist InGoodCellCoverage)
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
  (stageHiddenEval stageNetworkEval gd_frob_disp_le skipStageNetworkEval skipStageHiddenEval_zero_skip
   skipStageNetwork_lipschitz_of_op readout_alignment_margin_floor_of_loewner_sandwich
   bregman_effective_lipschitz_intra_cell_enclosure_l2_cell)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Non-Lazy Readout Displacement Lower Bound (`σ_out = c_out / √m_L`) -/

private lemma coord_sub_le_sqrt_two_vecNorm {C : ℕ} (v : Fin C → ℝ) {c₀ c₁ : Fin C} (hne : c₀ ≠ c₁) :
    v c₀ - v c₁ ≤ Real.sqrt 2 * vecNorm v := by
  have hpair : (v c₀) ^ 2 + (v c₁) ^ 2 ≤ vecNormSq v := by
    unfold vecNormSq; rw [← Finset.sum_pair hne (f := fun c => (v c) ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg fun c => sq_nonneg (v c)
  have hrt := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v c₀ + v c₁), hpair] : (v c₀ - v c₁) ^ 2 ≤ 2 * vecNormSq v)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hrt; exact (le_abs_self _).trans hrt

private lemma valleyAvg_vecNorm_le {N C m_L : ℕ} (y : Fin N → Fin C) (h_s : Fin N → Fin m_L → ℝ)
    (c : Fin C) {Λ_feat : ℝ} (hΛ : 0 ≤ Λ_feat) (hNc_pos : (0 : ℝ) < (valleyCard y c : ℝ))
    (hL2 : (1 / (valleyCard y c : ℝ)) * ∑ s ∈ valleyFinset y c, vecNormSq (h_s s) ≤ Λ_feat ^ 2 * (m_L : ℝ)) :
    vecNorm (fun j => valleyAvg y (fun s => h_s s j) c) ≤ Λ_feat * Real.sqrt (m_L : ℝ) := by
  have hsq : vecNormSq (fun j => valleyAvg y (fun s => h_s s j) c) ≤ Λ_feat ^ 2 * (m_L : ℝ) := by
    unfold vecNormSq valleyAvg
    have hcoord : ∀ j : Fin m_L, ((1 / (valleyCard y c : ℝ)) * ∑ s ∈ valleyFinset y c, h_s s j) ^ 2 ≤
        (1 / (valleyCard y c : ℝ)) * ∑ s ∈ valleyFinset y c, (h_s s j) ^ 2 := fun j => by
      have hcs : (∑ s ∈ valleyFinset y c, h_s s j) ^ 2 ≤ (valleyCard y c : ℝ) * ∑ s ∈ valleyFinset y c, (h_s s j) ^ 2 := by
        simpa [valleyCard] using Finset.sum_mul_sq_le_sq_mul_sq (valleyFinset y c) (fun _ => (1 : ℝ)) (fun s => h_s s j)
      rw [mul_pow, _root_.one_div_pow]
      exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by field_simp [hNc_pos.ne'])
    have hsw : ∑ j : Fin m_L, (1 / (valleyCard y c : ℝ)) * ∑ s ∈ valleyFinset y c, (h_s s j) ^ 2 =
        (1 / (valleyCard y c : ℝ)) * ∑ s ∈ valleyFinset y c, vecNormSq (h_s s) := by rw [← Finset.mul_sum, Finset.sum_comm]; rfl
    exact (Finset.sum_le_sum fun j _ => hcoord j).trans (hsw.le.trans hL2)
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg Λ_feat), Real.sqrt_sq hΛ])

/-- **Non-Lazy Readout Movement Lower Bound (`readout_movement_lower_bound_of_margin_arrival`)**:
Under initial readout spectral scaling `‖W_out_0‖_op ≤ c_out / √m_L`, pure `L²` valley feature
energy `≤ Λ_feat² m_L`, and empirical CE arrival `≤ ε_goal` (`ε_goal / π_min ≤ 1/2`), arbitrary
bias `b_out_st` cancels across two distinct classes and forces
`log(π_min / (2 ε_goal)) - 2 c_out Λ_feat ≤ √2 Λ_feat √m_L ‖W_out_st - W_out_0‖_F`. -/
theorem readout_movement_lower_bound_of_margin_arrival
    {N C m_L : ℕ} (hN : 1 ≤ N) (hC : 2 ≤ C) (hmL : 1 ≤ m_L)
    (y : Fin N → Fin C) (h_s : Fin N → Fin m_L → ℝ) (W_out_0 W_out_st : Matrix (Fin C) (Fin m_L) ℝ) (b_out_st : Fin C → ℝ)
    {π_min ε_goal c_out Λ_feat : ℝ} (hπ : 0 < π_min) (hNc : ∀ c : Fin C, π_min * (N : ℝ) ≤ (valleyCard y c : ℝ))
    (hε : 0 < ε_goal) (hεπ : ε_goal / π_min ≤ 1 / 2) (hcout : 0 ≤ c_out) (hΛ : 0 ≤ Λ_feat)
    (hW0_op : ∀ u : Fin m_L → ℝ, vecNorm (W_out_0 *ᵥ u) ≤ (c_out / Real.sqrt (m_L : ℝ)) * vecNorm u)
    (hH_l2 : ∀ c : Fin C, (1 / (valleyCard y c : ℝ)) * ∑ s ∈ valleyFinset y c, vecNormSq (h_s s) ≤ Λ_feat ^ 2 * (m_L : ℝ))
    (hloss : (1 / (N : ℝ)) * ∑ s : Fin N, infoNCELoss 1 (y s) (W_out_st *ᵥ h_s s + b_out_st) ≤ ε_goal) :
    let M_goal : ℝ := Real.log (π_min / (2 * ε_goal))
    (∀ c : Fin C, HasClassMargin (fun c' => valleyAvg y (fun s => (W_out_st *ᵥ h_s s + b_out_st) c') c) c M_goal) ∧
    M_goal - Real.sqrt 2 * c_out * Λ_feat ≤ Real.sqrt 2 * Λ_feat * Real.sqrt (m_L : ℝ) * Real.sqrt (frobSq (W_out_st - W_out_0)) ∧
    M_goal - 2 * c_out * Λ_feat ≤ Real.sqrt 2 * Λ_feat * Real.sqrt (m_L : ℝ) * Real.sqrt (frobSq (W_out_st - W_out_0)) ∧
    (2 * c_out * Λ_feat < M_goal → 0 < Real.sqrt (m_L : ℝ) * Real.sqrt (frobSq (W_out_st - W_out_0)) ∧ W_out_st ≠ W_out_0) := by
  intro M_goal
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsq_mL : Real.sqrt (m_L : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m_L))).ne'
  have hMargin : ∀ c : Fin C, HasClassMargin (fun c' => valleyAvg y (fun s => (W_out_st *ᵥ h_s s + b_out_st) c') c) c M_goal :=
    fun c => ((lse_valley_quotient_identity_and_margin_discharge hN hC y (fun s => W_out_st *ᵥ h_s s + b_out_st)).2 hε hπ hNc hloss c).2.2 hεπ
  let c₀ : Fin C := ⟨0, by omega⟩; let c₁ : Fin C := ⟨1, by omega⟩
  have hc_ne : c₀ ≠ c₁ := fun h => absurd (congrArg Fin.val h) (by norm_num)
  let h_bar : Fin C → Fin m_L → ℝ := fun c j => valleyAvg y (fun s => h_s s j) c
  have hlin : ∀ c c' : Fin C,
      valleyAvg y (fun s => (W_out_st *ᵥ h_s s + b_out_st) c') c = (W_out_st *ᵥ h_bar c) c' + b_out_st c' := fun c c' => by
    have hNc_pos : (0 : ℝ) < (valleyCard y c : ℝ) := lt_of_lt_of_le (mul_pos hπ hN_pos) (hNc c)
    simp only [valleyAvg, h_bar, Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
    congr 1
    · rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]; ring
    · change (1 / (valleyCard y c : ℝ)) * ((valleyCard y c : ℝ) * b_out_st c') = b_out_st c'; field_simp [hNc_pos.ne']
  let δh : Fin m_L → ℝ := h_bar c₀ - h_bar c₁
  have h2M : 2 * M_goal ≤ (W_out_st *ᵥ δh) c₀ - (W_out_st *ᵥ δh) c₁ := by
    have hm0 := hMargin c₀ c₁ hc_ne.symm; have hm1 := hMargin c₁ c₀ hc_ne
    dsimp only at hm0 hm1; rw [hlin c₀ c₀, hlin c₀ c₁] at hm0; rw [hlin c₁ c₁, hlin c₁ c₀] at hm1
    have hsub : ∀ c', (W_out_st *ᵥ δh) c' = (W_out_st *ᵥ h_bar c₀) c' - (W_out_st *ᵥ h_bar c₁) c' :=
      fun c' => by dsimp [δh]; rw [Matrix.mulVec_sub, Pi.sub_apply]
    rw [hsub c₀, hsub c₁]; linarith
  have hδh_norm : vecNorm δh ≤ 2 * Λ_feat * Real.sqrt (m_L : ℝ) := (vecNorm_sub_le (h_bar c₀) (h_bar c₁)).trans (by
    linarith [valleyAvg_vecNorm_le y h_s c₀ hΛ (lt_of_lt_of_le (mul_pos hπ hN_pos) (hNc c₀)) (hH_l2 c₀),
      valleyAvg_vecNorm_le y h_s c₁ hΛ (lt_of_lt_of_le (mul_pos hπ hN_pos) (hNc c₁)) (hH_l2 c₁)])
  have hsplit : (W_out_st *ᵥ δh) c₀ - (W_out_st *ᵥ δh) c₁ = ((W_out_0 *ᵥ δh) c₀ - (W_out_0 *ᵥ δh) c₁) +
      (((W_out_st - W_out_0) *ᵥ δh) c₀ - ((W_out_st - W_out_0) *ᵥ δh) c₁) := by
    rw [show W_out_st *ᵥ δh = W_out_0 *ᵥ δh + (W_out_st - W_out_0) *ᵥ δh by rw [← Matrix.add_mulVec, add_sub_cancel]]
    simp only [Pi.add_apply]; ring
  have h0_bd : (W_out_0 *ᵥ δh) c₀ - (W_out_0 *ᵥ δh) c₁ ≤ 2 * (Real.sqrt 2 * c_out * Λ_feat) := by
    have h2 : vecNorm (W_out_0 *ᵥ δh) ≤ 2 * c_out * Λ_feat :=
      ((hW0_op δh).trans (mul_le_mul_of_nonneg_left hδh_norm (div_nonneg hcout (Real.sqrt_nonneg _)))).trans_eq (by field_simp [hsq_mL])
    exact (coord_sub_le_sqrt_two_vecNorm (W_out_0 *ᵥ δh) hc_ne).trans ((mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 2)).trans_eq (by ring))
  have hΔ_bd : ((W_out_st - W_out_0) *ᵥ δh) c₀ - ((W_out_st - W_out_0) *ᵥ δh) c₁ ≤
      2 * (Real.sqrt 2 * Λ_feat * Real.sqrt (m_L : ℝ) * Real.sqrt (frobSq (W_out_st - W_out_0))) :=
    (coord_sub_le_sqrt_two_vecNorm ((W_out_st - W_out_0) *ᵥ δh) hc_ne).trans ((mul_le_mul_of_nonneg_left
      ((mat_mulVec_norm_le_frob _ δh).trans (mul_le_mul_of_nonneg_left hδh_norm (Real.sqrt_nonneg _))) (Real.sqrt_nonneg 2)).trans_eq (by ring))
  have hsharp : M_goal - Real.sqrt 2 * c_out * Λ_feat ≤ Real.sqrt 2 * Λ_feat * Real.sqrt (m_L : ℝ) * Real.sqrt (frobSq (W_out_st - W_out_0)) := by linarith
  have hmain : M_goal - 2 * c_out * Λ_feat ≤ Real.sqrt 2 * Λ_feat * Real.sqrt (m_L : ℝ) * Real.sqrt (frobSq (W_out_st - W_out_0)) := by
    have hsq2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have := mul_le_mul_of_nonneg_right hsq2 (mul_nonneg hcout hΛ); linarith
  refine ⟨hMargin, hsharp, hmain, fun hgt => ?_⟩
  have hdisp_pos : 0 < Real.sqrt (m_L : ℝ) * Real.sqrt (frobSq (W_out_st - W_out_0)) := by
    by_contra hle; push Not at hle; have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.sqrt_nonneg 2) hΛ) hle; linarith
  refine ⟨hdisp_pos, fun heq => ?_⟩
  rw [heq, sub_self, show frobSq (0 : Matrix (Fin C) (Fin m_L) ℝ) = 0 by unfold frobSq; simp, Real.sqrt_zero, mul_zero] at hdisp_pos
  exact lt_irrefl 0 hdisp_pos

/-! ## Section 2 — `BareMLPParam` Stage Embedding & Automatic Valley Feature `L²` Bound -/

/-- Heterogeneous width profile `0 ↦ d`, `ℓ + 1 ↦ m` of `BareMLPParam k m d C`. -/
def bareMLPWidth (d m : ℕ) : ℕ → ℕ | 0 => d | _ + 1 => m
/-- Stage weight matrices of `BareMLPParam k m d C` padded for `stageNetworkEval`. -/
def bareMLPToStageA {k m d C : ℕ} (θ : BareMLPParam k m d C) :
    ∀ ℓ : ℕ, Matrix (Fin (bareMLPWidth d m (ℓ + 1))) (Fin (bareMLPWidth d m ℓ)) ℝ
  | 0 => θ.W₁ | r + 1 => if h : r < k + 1 then θ.W_hid ⟨r, h⟩ else 0
/-- Stage biases of `BareMLPParam k m d C` padded for `stageNetworkEval`. -/
def bareMLPToStageB {k m d C : ℕ} (θ : BareMLPParam k m d C) :
    ∀ ℓ : ℕ, Fin (bareMLPWidth d m (ℓ + 1)) → ℝ
  | 0 => θ.b₁ | r + 1 => if h : r < k + 1 then θ.b_hid ⟨r, h⟩ else 0

private lemma bareMLPToStage_eval_eq (W : OrderKJetMotherWavelet) {k m d C : ℕ} (θ : BareMLPParam k m d C) (x : Fin d → ℝ) :
    stageNetworkEval (m := bareMLPWidth d m) W (k + 2) (bareMLPToStageA θ) (bareMLPToStageB θ) θ.W_out θ.b_out x = bareMLPLogit W.σ θ x := by
  have hhid : ∀ r : Fin (k + 2), stageHiddenEval (m := bareMLPWidth d m) W (bareMLPToStageA θ) (bareMLPToStageB θ) x (r.val + 1) =
      bareMLPHTrace W.σ θ x r := fun r => by
    induction r using Fin.induction with
    | zero => ext i; simp only [Fin.val_zero, stageHiddenEval, bareMLPToStageA, bareMLPToStageB, bareMLPHTrace, bareMLPZTrace_zero]; rfl
    | succ r ih =>
      ext i
      have ih' : stageHiddenEval (m := bareMLPWidth d m) W (bareMLPToStageA θ) (bareMLPToStageB θ) x (r.val + 1) =
          bareMLPHTrace W.σ θ x r.castSucc := ih
      change W.σ ((bareMLPToStageA θ (r.val + 1) *ᵥ stageHiddenEval (m := bareMLPWidth d m) W (bareMLPToStageA θ)
        (bareMLPToStageB θ) x (r.val + 1)) i + bareMLPToStageB θ (r.val + 1) i) = bareMLPHTrace W.σ θ x r.succ i
      rw [ih']; simp only [bareMLPToStageA, bareMLPToStageB, r.isLt, ↓reduceDIte, bareMLPHTrace, bareMLPZTrace_succ]; rfl
  ext c; have hlast := hhid (Fin.last (k + 1)); simp only [Fin.val_last] at hlast
  simp only [stageNetworkEval, bareMLPLogit, Pi.add_apply, hlast]; rfl

private lemma bareMLP_valley_feat_l2_of_op1 (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (hN : 1 ≤ N) (hC : 2 ≤ C) (hm : 1 ≤ m) (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C)
    (θ_1 θ_st : BareMLPParam k m d C) {R_X G_11 B_b11 G_st1 B_bst1 Λ_0 B_H2 B_hid2 π_min : ℝ}
    (hG11 : 0 ≤ G_11) (hBb11 : 0 ≤ B_b11) (hGst1 : 0 ≤ G_st1) (hBbst1 : 0 ≤ B_bst1)
    (hΛ0 : 0 ≤ Λ_0) (hBH2 : 0 ≤ B_H2) (hBhid2 : 0 ≤ B_hid2) (hπ : 0 < π_min)
    (hNc : ∀ c : Fin C, π_min * (N : ℝ) ≤ (valleyCard y c : ℝ)) (hX_l2 : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ R_X ^ 2)
    (hW1_1 : ∀ v : Fin d → ℝ, vecNorm (θ_1.W₁ *ᵥ v) ≤ G_11 * vecNorm v) (hb1_1 : vecNorm θ_1.b₁ ≤ B_b11)
    (hWst_1 : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm (θ_1.W_hid ℓ *ᵥ v) ≤ G_st1 * vecNorm v)
    (hbst_1 : ∀ ℓ : Fin (k + 1), vecNorm (θ_1.b_hid ℓ) ≤ B_bst1)
    (hOp1 : ∀ G : Matrix (Fin (m + 1)) (Fin C) ℝ, frobSq (((1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1) * G) ≤ Λ_0 ^ 2 * frobSq G)
    (hBH2_hid : (W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
      (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)) * B_hid2 ≤ B_H2)
    (hdist : bareMLPHidDist θ_st θ_1 ≤ B_hid2) :
    ∀ c : Fin C, (1 / (valleyCard y c : ℝ)) * ∑ s ∈ valleyFinset y c,
      vecNormSq (bareMLPHTrace W.σ θ_st (X s) (Fin.last (k + 1))) ≤ ((Λ_0 + B_H2) / Real.sqrt π_min) ^ 2 * (m : ℝ) := by
  intro c; have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let H₁ : Matrix (Fin N) (Fin m) ℝ := Matrix.of fun s j => (1 / Real.sqrt (N : ℝ)) * bareMLPHTrace W.σ θ_1 (X s) (Fin.last (k + 1)) j
  let H₂ : Matrix (Fin N) (Fin m) ℝ := Matrix.of fun s j => (1 / Real.sqrt (N : ℝ)) * bareMLPHTrace W.σ θ_st (X s) (Fin.last (k + 1)) j
  have hH1_frob : frobSq H₁ ≤ (m : ℝ) * Λ_0 ^ 2 := by
    have hcol : ∀ j : Fin m, ∑ s : Fin N, (H₁ s j) ^ 2 ≤ Λ_0 ^ 2 := fun j => by
      let c0 : Fin C := ⟨0, by omega⟩
      let G : Matrix (Fin (m + 1)) (Fin C) ℝ := Matrix.of fun i c' => if i = j.castSucc ∧ c' = c0 then 1 else 0
      have hGf : frobSq G = 1 := by
        unfold frobSq G; rw [Finset.sum_eq_single j.castSucc]
        · rw [Finset.sum_eq_single c0] <;> simp_all
        · intro i _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ j.castSucc) h
      have hHG : frobSq (((1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1) * G) = ∑ s : Fin N, (H₁ s j) ^ 2 := by
        unfold frobSq; refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.sum_eq_single c0]
        · congr 1; simp only [Matrix.mul_apply, Matrix.smul_apply, bareMLPAugFeatRaw, Matrix.of_apply, smul_eq_mul, G, H₁]
          rw [Finset.sum_eq_single j.castSucc] <;> simp_all
        · intro c' _ hne; simp [Matrix.mul_apply, G, hne]
        · intro h; exact absurd (Finset.mem_univ c0) h
      have h := hOp1 G; rw [hGf, mul_one, hHG] at h; exact h
    unfold frobSq; rw [Finset.sum_comm]; exact (Finset.sum_le_sum fun j _ => hcol j).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hH1_rt : Real.sqrt (frobSq H₁) ≤ Λ_0 * Real.sqrt (m : ℝ) :=
    (Real.sqrt_le_sqrt hH1_frob).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hΛ0, mul_comm])
  have hdiff_rt : Real.sqrt (frobSq (H₂ - H₁)) ≤ B_H2 :=
    (bareMLP_hidden_lipschitz_l2_on_ball W hN X θ_1 hG11 hBb11 hGst1 hBbst1 hBhid2 hX_l2 hW1_1 hb1_1 hWst_1 hbst_1
      θ_st θ_1 hdist (by rw [bareMLPHidDist_self]; exact hBhid2)).trans ((mul_le_mul_of_nonneg_left hdist
      (mul_nonneg (mul_nonneg W.hL_pos.le (m2StageLipCoeff_nonneg W _ (by linarith) (by linarith)
        (by linarith) (by linarith) zero_le_one (k + 1))) (Real.sqrt_nonneg _))).trans hBH2_hid)
  have hH2_sq : frobSq H₂ ≤ (Λ_0 + B_H2) ^ 2 * (m : ℝ) := by
    have htri := frob_add_le H₁ (H₂ - H₁); rw [add_sub_cancel] at htri
    have h1m : 1 ≤ Real.sqrt (m : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (show Real.sqrt (frobSq H₂) ≤ (Λ_0 + B_H2) * Real.sqrt (m : ℝ) by
      nlinarith [htri, hH1_rt, hdiff_rt, mul_le_mul_of_nonneg_left h1m hBH2]) 2
    rwa [Real.sq_sqrt (frobSq_nonneg H₂), mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at hsq
  have hH2_eq : frobSq H₂ = (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (bareMLPHTrace W.σ θ_st (X s) (Fin.last (k + 1))) := by
    unfold frobSq vecNormSq H₂; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.of_apply, mul_pow, _root_.one_div_pow, Real.sq_sqrt hN_pos.le]
  have hinv : 1 / (valleyCard y c : ℝ) ≤ (1 / π_min) * (1 / (N : ℝ)) := by
    rw [one_div_mul_one_div]; exact one_div_le_one_div_of_le (mul_pos hπ hN_pos) (hNc c)
  calc (1 / (valleyCard y c : ℝ)) * ∑ s ∈ valleyFinset y c, vecNormSq (bareMLPHTrace W.σ θ_st (X s) (Fin.last (k + 1)))
      ≤ ((1 / π_min) * (1 / (N : ℝ))) * ∑ s : Fin N, vecNormSq (bareMLPHTrace W.σ θ_st (X s) (Fin.last (k + 1))) :=
        mul_le_mul hinv (Finset.sum_le_univ_sum_of_nonneg fun _ => vecNormSq_nonneg _) (Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _) (by positivity)
    _ = (1 / π_min) * frobSq H₂ := by rw [hH2_eq, mul_assoc]
    _ ≤ (1 / π_min) * ((Λ_0 + B_H2) ^ 2 * (m : ℝ)) := mul_le_mul_of_nonneg_left hH2_sq (by positivity)
    _ = ((Λ_0 + B_H2) / Real.sqrt π_min) ^ 2 * (m : ℝ) := by rw [div_pow, Real.sq_sqrt hπ.le]; ring

/-! ## Section 3 — Direct `BareMLPParam` Two-Phase Discharge to Wall 2 Enclosure -/

/-- **Direct Concrete `BareMLPParam` Two-Phase Discharge to Wall 2 & Non-Lazy Readout Enclosure**:
Couples `two_phase_nonlazy_full_trajectory_discharge` (zero abstract `g_hid`/`φ_ig`/`∀ t`/`τ_*`) into
Layer-1 & `σ_out = c_out/√m` readout movement, Wall-2 `L²(π)` risk (`bregman_effective_lipschitz_intra_cell_enclosure_l2_cell`), and `c_trans < lam_coh`. -/
theorem direct_baremlp_two_phase_to_wall2_enclosure
    (W : OrderKJetMotherWavelet) {X_val A_cell : Type*} [Fintype X_val] [Fintype A_cell] [DecidableEq A_cell]
    {k m d C N r_task N_val N' : ℕ} (hN : 1 ≤ N) (hC : 2 ≤ C) (hm : 1 ≤ m) (hN_val : 0 < N_val) (hN' : 0 < N')
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) (U : Matrix (Fin N) (Fin r_task) ℝ) (T_1 : ℕ) (hT1 : 1 ≤ T_1)
    (η₁_I η_b1_I : ℝ) (η_hid_I η_bhid_I : Fin (k + 1) → ℝ) (η_out_I η_bout_I : ℝ)
    (η₁_II η_b1_II : ℝ) (η_hid_II η_bhid_II : Fin (k + 1) → ℝ) (η_out_II : ℝ)
    (θ_0 θ_1 : BareMLPParam k m d C)
    (hθ1_def : θ_1 = bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1)
    {Δ_1 R_X G_11 B_b11 G_st1 B_bst1 μ_act δ_0 Λ_0 B_H2 B_hid2 c_U θ_leak η_hid_sc ε_goal π_min c_out γ_test Δ_cell : ℝ}
    (hU : Uᵀ * U = 1) (hΔ1 : 0 < Δ_1) (hRX : 0 ≤ R_X) (hG11 : 0 ≤ G_11) (hBb11 : 0 ≤ B_b11) (hGst1 : 0 ≤ G_st1)
    (hBbst1 : 0 ≤ B_bst1) (hμ_act : 0 < μ_act) (hδ0 : 0 ≤ δ_0) (hΛ0 : 0 ≤ Λ_0) (hBH2 : 0 ≤ B_H2) (hBhid2 : 0 ≤ B_hid2)
    (hcU : 0 < c_U) (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1) (hε_goal : 0 < ε_goal) (hπ : 0 < π_min)
    (hNc : ∀ c : Fin C, π_min * (N : ℝ) ≤ (valleyCard y c : ℝ)) (hεπ : ε_goal / π_min ≤ 1 / 2) (hcout : 0 ≤ c_out)
    (hWout0_scaled : ∀ u : Fin m → ℝ, vecNorm (θ_0.W_out *ᵥ u) ≤ (c_out / Real.sqrt (m : ℝ)) * vecNorm u)
    (hX_l2 : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ R_X ^ 2)
    (hPhase1_disp : Δ_1 ≤ Real.sqrt (frobSq (θ_1.W₁ - θ_0.W₁)))
    (hW1_1 : ∀ v : Fin d → ℝ, vecNorm (θ_1.W₁ *ᵥ v) ≤ G_11 * vecNorm v) (hb1_1 : vecNorm θ_1.b₁ ≤ B_b11)
    (hWst_1 : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm (θ_1.W_hid ℓ *ᵥ v) ≤ G_st1 * vecNorm v)
    (hWstT_1 : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm ((θ_1.W_hid ℓ)ᵀ *ᵥ v) ≤ G_st1 * vecNorm v)
    (hbst_1 : ∀ ℓ : Fin (k + 1), vecNorm (θ_1.b_hid ℓ) ≤ B_bst1)
    (hCoerc1 : ∀ v : Fin r_task → ℝ, μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1))ᵀ *ᵥ v) ⬝ᵥ
      ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1))ᵀ *ᵥ v))
    (hLeak1 : ∀ Z : Matrix (Fin N) (Fin C) ℝ, frobSq ((((1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1) -
      U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1)))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z)
    (hOp1 : ∀ G : Matrix (Fin (m + 1)) (Fin C) ℝ, frobSq (((1 / Real.sqrt (N : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1) * G) ≤ Λ_0 ^ 2 * frobSq G)
    (hLeakCap : (δ_0 + B_H2) ^ 2 * 2 ≤ θ_leak ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U))
    (hBH2_act : B_H2 ≤ (1 / 4 : ℝ) * Real.sqrt μ_act) (hBhid2_nonlazy : B_hid2 ≤ Δ_1 / 2)
    (hBH2_hid : (W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
      (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)) * B_hid2 ≤ B_H2)
    (hη_out_pos : 0 < η_out_II) (hη_out_1 : η_out_II ≤ 1) (hη_out_curv : η_out_II * 2 * (Λ_0 + B_H2) ^ 2 ≤ 1 / 2)
    (hη_out_W : η_out_II * (Λ_0 + B_H2) * Real.sqrt 2 ≤ 1) (hη_hid_sc_nn : 0 ≤ η_hid_sc)
    (hη1_II_nn : 0 ≤ η₁_II) (hη1_II_le : η₁_II ≤ η_hid_sc) (hηb1_II_nn : 0 ≤ η_b1_II) (hηb1_II_le : η_b1_II ≤ η_hid_sc)
    (hηhid_II_nn : ∀ ℓ, 0 ≤ η_hid_II ℓ) (hηhid_II_le : ∀ ℓ, η_hid_II ℓ ≤ η_hid_sc)
    (hηbhid_II_nn : ∀ ℓ, 0 ≤ η_bhid_II ℓ) (hηbhid_II_le : ∀ ℓ, η_bhid_II ℓ ≤ η_hid_sc)
    (cellOf : X_val → A_cell) (π_cls : Fin C → ℝ) (π_X : Fin C → X_val → ℝ) (feat : X_val → Fin d → ℝ)
    (ω_val : Fin C → Fin N_val → X_val) (x_rep : A_cell → X_val) (K_ker : Fin C → A_cell → A_cell → ℝ)
    {κ_pop K_max lam_pop δ_cell_sq δ_cell_emp_sq : Fin C → ℝ} (hπcls_nn : ∀ c : Fin C, 0 ≤ π_cls c) (hΔ : 0 < Δ_cell)
    (hWall2_geom : ∀ c : Fin C, (∀ x : X_val, 0 ≤ π_X c x) ∧ (∑ x : X_val, π_X c x = 1) ∧
      (∀ a : A_cell, 0 < pushCellDist cellOf (π_X c) a) ∧ (∀ a b : A_cell, 0 ≤ K_ker c a b) ∧ 0 ≤ K_max c ∧
      (∀ a b : A_cell, K_ker c a b ≤ K_max c) ∧ 0 < κ_pop c ∧ 0 < lam_pop c ∧ 0 ≤ δ_cell_emp_sq c ∧
      (∑ x : X_val, π_X c x * vecNormSq (feat x - feat (x_rep (cellOf x))) ≤ δ_cell_sq c) ∧
      ((1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (feat (ω_val c s) - feat (x_rep (cellOf (ω_val c s)))) ≤ δ_cell_emp_sq c) ∧
      InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω_val c)) ∧
      (∀ b : A_cell, κ_pop c ≤ ∑ a : A_cell, pushCellDist cellOf (π_X c) a * K_ker c a b) ∧
      (∀ g : A_cell → Fin C → ℝ, lam_pop c * (∑ a : A_cell, pushCellDist cellOf (π_X c) a *
        vecSq (fun c' => g a c' - ∑ a' : A_cell, pushCellDist cellOf (π_X c) a' * g a' c')) ≤
          kernelSelfDirichlet (K_ker c) (pushCellDist cellOf (π_X c)) g))
    (hValSamples : ∀ (c : Fin C) (θ : BareMLPParam k m d C) (c' : Fin C),
      (1 / (N_val : ℝ)) * ∑ s : Fin N_val, bareMLPLogit W.σ θ (feat (ω_val c s)) c' = valleyAvg y (fun s => bareMLPLogit W.σ θ (X s) c') c)
    (hPhase2_gate :
      let L_1 := bareMLPEmpCELoss W.σ θ_1 X y; let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let Λ_W1 := Real.sqrt (frobSq θ_1.W_out + vecNormSq θ_1.b_out) + Real.sqrt ((4 * L_1 / c_act + 1) * (4 * L_1))
      let L_H_l2 := W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
        (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)
      let G_hid_cap := bareMLPHidGradCap W k m G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W1
      let B_disp := max B_hid2 (Real.sqrt ((4 * L_1 / c_act + 2) * (4 * L_1)))
      let L_eff := (Real.sqrt (frobSq θ_1.W_out) + B_disp) * ∏ ℓ ∈ Finset.range (k + 2), (W.L_σ * ((if ℓ = 0 then G_11 else G_st1) + B_disp))
      (∀ θ : BareMLPParam k m d C, bareMLPHidDist θ θ_1 ≤ B_hid2 → Real.sqrt (frobSq θ.W_out + vecNormSq θ.b_out) ≤ Λ_W1 →
        ε_goal < bareMLPEmpCELoss W.σ θ X y → c_U ≤ frobSq (Uᵀ * Matrix.of fun s c =>
          Real.sqrt (N : ℝ) * baseResidual (logitProb fun i' c' => bareMLPLogit W.σ θ (X i') c') y s c)) ∧
      (4 * L_1 / c_act + 1) * (η_hid_sc * G_hid_cap) ≤ η_out_II * B_hid2 ∧
      Real.sqrt 2 * (L_H_l2 * (Λ_W1 + 1) * G_hid_cap) * η_hid_sc ≤ (η_out_II / 8) * c_act ∧
      2 * (L_H_l2 * (Λ_W1 + 1) * G_hid_cap) ^ 2 * η_hid_sc ^ 2 ≤ (η_out_II / 8) * c_act ∧
      ∀ c : Fin C, γ_test + Δ_cell < Real.log (π_min / (2 * ε_goal)) - Real.sqrt 2 * L_eff * Real.sqrt (δ_cell_emp_sq c)) :
    let traj := bareMLPTwoPhaseCESGDTraj W X y T_1 η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_out_II θ_0
    let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U; let L_1 := bareMLPEmpCELoss W.σ θ_1 X y
    let T_max2 := Nat.ceil (4 * L_1 / (η_out_II * c_act)) + 1
    let B_disp := max B_hid2 (Real.sqrt ((4 * L_1 / c_act + 2) * (4 * L_1)))
    let L_eff := (Real.sqrt (frobSq θ_1.W_out) + B_disp) * ∏ ℓ ∈ Finset.range (k + 2), (W.L_σ * ((if ℓ = 0 then G_11 else G_st1) + B_disp))
    let Λ_feat := (Λ_0 + B_H2) / Real.sqrt π_min
    let γ_eff : Fin C → ℝ := fun c => Real.log (π_min / (2 * ε_goal)) - Real.sqrt 2 * L_eff * Real.sqrt (δ_cell_emp_sq c)
    ∃ τ_star : ℕ, T_1 ≤ τ_star ∧ τ_star ≤ T_1 + T_max2 ∧ bareMLPEmpCELoss W.σ (traj τ_star) X y ≤ ε_goal ∧
      (Δ_1 / 2 ≤ Real.sqrt (frobSq ((traj τ_star).W₁ - θ_0.W₁)) ∧ 0 < Real.sqrt (frobSq ((traj τ_star).W₁ - θ_0.W₁)) ∧ (traj τ_star).W₁ ≠ θ_0.W₁) ∧
      (Real.log (π_min / (2 * ε_goal)) - 2 * c_out * Λ_feat ≤ Real.sqrt 2 * Λ_feat * Real.sqrt (m : ℝ) * Real.sqrt (frobSq ((traj τ_star).W_out - θ_0.W_out)) ∧
        (2 * c_out * Λ_feat < Real.log (π_min / (2 * ε_goal)) → (traj τ_star).W_out ≠ θ_0.W_out)) ∧
      (let f_st : X_val → Fin C → ℝ := fun x => bareMLPLogit W.σ (traj τ_star) (feat x)
       let R_lip : Fin C → ℝ := fun c => (8 / (κ_pop c * (γ_eff c - Δ_cell - γ_test) ^ 2)) *
           ((4 + 6 * K_max c / lam_pop c) * kernelSelfDirichlet (K_ker c) (empMeasure (cellOf ∘ ω_val c)) (fun a => f_st (x_rep a))) +
         (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell_sq c)
       (∀ c : Fin C, ∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test ≤ R_lip c ∧
         ∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' * (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test) ≤ R_lip c) ∧
       ∑ c : Fin C, π_cls c * (∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test) ≤ ∑ c : Fin C, π_cls c * R_lip c ∧
       ∑ c : Fin C, π_cls c * (∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' *
         (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test)) ≤ ∑ c : Fin C, π_cls c * R_lip c) ∧
      ((∀ ℓ : Fin (k + 1), frobSq ((traj τ_star).W_hid ℓ - θ_1.W_hid ℓ) ≤ B_hid2 ^ 2) ∧
        ∀ σ_hid lam_coh : ℝ, 0 ≤ σ_hid → W.L_σ * (4 * σ_hid + B_hid2) < lam_coh →
          (W.L_σ * (4 * σ_hid + B_hid2)) ^ (2 * (k + 1)) ≤ lam_coh ^ (2 * (k + 1))) := by
  subst hθ1_def; set θ_1 := bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1
  obtain ⟨hSub_floor, hη_hid_drift, hη_hid_lin, hη_hid_quad, hγ_gap⟩ := hPhase2_gate
  intro traj c_act L_1 T_max2 B_disp L_eff Λ_feat γ_eff
  have hTP := two_phase_nonlazy_full_trajectory_discharge W hN hC X y U T_1 hT1 η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I
    η₁_II η_b1_II η_hid_II η_bhid_II η_out_II θ_0 hU hΔ1 hRX hG11 hBb11 hGst1 hBbst1 hμ_act hδ0 hΛ0 hBH2 hBhid2 hcU hθ0 hθ1 hε_goal hX_l2
    hPhase1_disp hW1_1 hb1_1 hWst_1 hWstT_1 hbst_1 hCoerc1 hLeak1 hOp1 hLeakCap hSub_floor hBH2_act hBH2_hid hBhid2_nonlazy
    hη_out_pos hη_out_1 hη_out_curv hη_out_W hη_hid_sc_nn hη1_II_nn hη1_II_le hηb1_II_nn hηb1_II_le hηhid_II_nn hηhid_II_le
    hηbhid_II_nn hηbhid_II_le hη_hid_drift hη_hid_lin hη_hid_quad
  obtain ⟨⟨_, htraj_T1, _, _⟩, _, hc_act_pos, τ_star, hτ_ge, hτ_le, hτ_loss, _, hτ_en, hτ_all, hW1_norm, _, hW1_ne⟩ := hTP
  let τ_2 : ℕ := τ_star - T_1; have hτ_eq : T_1 + τ_2 = τ_star := Nat.add_sub_of_le hτ_ge
  have hhid_st : bareMLPHidDist (traj τ_star) θ_1 ≤ B_hid2 := by simpa [hτ_eq] using (hτ_all τ_2 le_rfl).1
  have hWout_disp : Real.sqrt (frobSq ((traj τ_star).W_out - θ_1.W_out)) ≤ B_disp := by
    let W_seq : ℕ → Matrix (Fin C) (Fin m) ℝ := fun s => (traj (T_1 + s)).W_out
    let g_seq : ℕ → Matrix (Fin C) (Fin m) ℝ := fun s => Matrix.of fun c j => (1 / (N : ℝ)) *
      ∑ i : Fin N, bareMLPLogitGrad W.σ (traj (T_1 + s)) (X i) (y i) c * bareMLPHTrace W.σ (traj (T_1 + s)) (X i) (Fin.last (k + 1)) j
    have hstep_W : ∀ s, s < τ_2 → W_seq (s + 1) = W_seq s - η_out_II • g_seq s := fun s _ => by
      have hst := bareMLPTwoPhaseCESGDTraj_step W X y T_1 η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I
        η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_out_II θ_0 (T_1 + s)
      have hnot : ¬ (T_1 + s < T_1) := by omega
      simp only [hnot, ↓reduceIte] at hst
      change (bareMLPTwoPhaseCESGDTraj W X y T_1 η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I
        η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_out_II θ_0 (T_1 + (s + 1))).W_out = _
      rw [show T_1 + (s + 1) = (T_1 + s) + 1 by omega, hst]
      ext c j; simp [bareMLPCESGDStep, W_seq, g_seq, traj]
    have hg_le : ∀ s : ℕ, frobSq (g_seq s) ≤ frobSq ((bareMLPAugFeatRaw W.σ X (traj (T_1 + s)))ᵀ *
        Matrix.of fun i c => baseResidual (logitProb fun i' c' => bareMLPLogit W.σ (traj (T_1 + s)) (X i') c') y i c) := fun s => by
      unfold frobSq; conv_lhs => rw [Finset.sum_comm]
      rw [Fin.sum_univ_castSucc]
      have hlast_nn : 0 ≤ ∑ c : Fin C, (((bareMLPAugFeatRaw W.σ X (traj (T_1 + s)))ᵀ *
          Matrix.of fun i c => baseResidual (logitProb fun i' c' => bareMLPLogit W.σ (traj (T_1 + s)) (X i') c') y i c) (Fin.last m) c) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have heq_main : ∑ j : Fin m, ∑ c : Fin C, (g_seq s c j) ^ 2 = ∑ j : Fin m, ∑ c : Fin C,
          (((bareMLPAugFeatRaw W.σ X (traj (T_1 + s)))ᵀ * Matrix.of fun i c =>
            baseResidual (logitProb fun i' c' => bareMLPLogit W.σ (traj (T_1 + s)) (X i') c') y i c) j.castSucc c) ^ 2 :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => congrArg (· ^ 2) (by
          simp only [g_seq, bareMLPAugFeatRaw, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.snoc_castSucc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [← bareMLP_logitGrad_eq_N_mul_baseResidual]; ring)
      linarith
    have hgd := gd_frob_disp_le W_seq g_seq hη_out_pos.le τ_2 hstep_W
      ((Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hg_le s) hη_out_pos.le).trans hτ_en)
    have hL1_nn : 0 ≤ L_1 := bareMLPEmpCELoss_nonneg W.σ θ_1 X y
    have hTmax_bd : η_out_II * (T_max2 : ℝ) ≤ 4 * L_1 / c_act + 2 := by
      have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * L_1 / (η_out_II * c_act))
      have hm1 := mul_le_mul_of_nonneg_left (show (T_max2 : ℝ) ≤ 4 * L_1 / (η_out_II * c_act) + 2 by dsimp [T_max2]; push_cast; linarith) hη_out_pos.le
      have hid : η_out_II * (4 * L_1 / (η_out_II * c_act) + 2) = 4 * L_1 / c_act + 2 * η_out_II := by field_simp [hη_out_pos.ne', hc_act_pos.ne']
      linarith
    rw [show W_seq τ_2 - W_seq 0 = (traj τ_star).W_out - θ_1.W_out by
      dsimp only [W_seq, traj]; rw [hτ_eq, Nat.add_zero, htraj_T1]] at hgd
    have hτ2_le_nat : τ_2 ≤ T_max2 := by dsimp only [τ_2, T_max2, L_1, c_act, θ_1] at hτ_le ⊢; omega
    exact hgd.trans ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hτ2_le_nat) hη_out_pos.le).trans hTmax_bd) (by positivity))).trans (le_max_right _ _))
  have hRead := readout_movement_lower_bound_of_margin_arrival hN hC hm y
    (fun s => bareMLPHTrace W.σ (traj τ_star) (X s) (Fin.last (k + 1))) θ_0.W_out (traj τ_star).W_out (traj τ_star).b_out
    hπ hNc hε_goal hεπ hcout (div_nonneg (add_nonneg hΛ0 hBH2) (Real.sqrt_nonneg _)) hWout0_scaled
    (bareMLP_valley_feat_l2_of_op1 W hN hC hm X y θ_1 (traj τ_star) hG11 hBb11 hGst1 hBbst1 hΛ0 hBH2 hBhid2 hπ hNc
      hX_l2 hW1_1 hb1_1 hWst_1 hbst_1 hOp1 hBH2_hid hhid_st) hτ_loss
  have hBdisp_nn : 0 ≤ B_disp := hBhid2.trans (le_max_left _ _)
  have hW1_diff : Real.sqrt (frobSq ((traj τ_star).W₁ - θ_1.W₁)) ≤ B_hid2 := by
    have hs_nn : 0 ≤ ∑ ℓ : Fin (k + 1), (frobSq ((traj τ_star).W_hid ℓ - θ_1.W_hid ℓ) + vecNormSq ((traj τ_star).b_hid ℓ - θ_1.b_hid ℓ)) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (frobSq_nonneg _) (vecNormSq_nonneg _)
    have hle : frobSq ((traj τ_star).W₁ - θ_1.W₁) ≤ frobSq ((traj τ_star).W₁ - θ_1.W₁) + vecNormSq ((traj τ_star).b₁ - θ_1.b₁) +
        ∑ ℓ : Fin (k + 1), (frobSq ((traj τ_star).W_hid ℓ - θ_1.W_hid ℓ) + vecNormSq ((traj τ_star).b_hid ℓ - θ_1.b_hid ℓ)) := by
      linarith [vecNormSq_nonneg ((traj τ_star).b₁ - θ_1.b₁), hs_nn]
    exact (Real.sqrt_le_sqrt hle).trans hhid_st
  have hWhid_diff : ∀ ℓ : Fin (k + 1), Real.sqrt (frobSq ((traj τ_star).W_hid ℓ - θ_1.W_hid ℓ)) ≤ B_hid2 := fun ℓ => by
    have h1 := Finset.single_le_sum (f := fun r : Fin (k + 1) => frobSq ((traj τ_star).W_hid r - θ_1.W_hid r) +
        vecNormSq ((traj τ_star).b_hid r - θ_1.b_hid r)) (fun _ _ => add_nonneg (frobSq_nonneg _) (vecNormSq_nonneg _)) (Finset.mem_univ ℓ)
    have hle : frobSq ((traj τ_star).W_hid ℓ - θ_1.W_hid ℓ) ≤ frobSq ((traj τ_star).W₁ - θ_1.W₁) + vecNormSq ((traj τ_star).b₁ - θ_1.b₁) +
        ∑ r : Fin (k + 1), (frobSq ((traj τ_star).W_hid r - θ_1.W_hid r) + vecNormSq ((traj τ_star).b_hid r - θ_1.b_hid r)) := by
      linarith [frobSq_nonneg ((traj τ_star).W₁ - θ_1.W₁), vecNormSq_nonneg ((traj τ_star).b₁ - θ_1.b₁),
        vecNormSq_nonneg ((traj τ_star).b_hid ℓ - θ_1.b_hid ℓ), h1]
    exact (Real.sqrt_le_sqrt hle).trans hhid_st
  have hA0_op : ∀ ℓ, ℓ < k + 2 → ∀ u : Fin (bareMLPWidth d m ℓ) → ℝ, vecNorm (bareMLPToStageA θ_1 ℓ *ᵥ u) ≤ (if ℓ = 0 then G_11 else G_st1) * vecNorm u := by
    intro ℓ hℓ u; cases ℓ with
    | zero => exact hW1_1 u
    | succ r =>
      have hr : r < k + 1 := by omega
      simp only [bareMLPToStageA, hr, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; exact hWst_1 ⟨r, hr⟩ u
  have hΔA_op : ∀ ℓ, ℓ < k + 2 → ∀ u : Fin (bareMLPWidth d m ℓ) → ℝ, vecNorm ((bareMLPToStageA (traj τ_star) ℓ - bareMLPToStageA θ_1 ℓ) *ᵥ u) ≤ B_disp * vecNorm u := by
    intro ℓ hℓ u; cases ℓ with
    | zero => exact (mat_mulVec_norm_le_frob _ u).trans (mul_le_mul_of_nonneg_right (hW1_diff.trans (le_max_left _ _)) (vecNorm_nonneg u))
    | succ r =>
      have hr : r < k + 1 := by omega
      simp only [bareMLPToStageA, hr, ↓reduceDIte]; exact (mat_mulVec_norm_le_frob _ u).trans (mul_le_mul_of_nonneg_right ((hWhid_diff ⟨r, hr⟩).trans (le_max_left _ _)) (vecNorm_nonneg u))
  have hΔW_op : ∀ u : Fin m → ℝ, vecNorm (((traj τ_star).W_out - θ_1.W_out) *ᵥ u) ≤ B_disp * vecNorm u :=
    fun u => (mat_mulVec_norm_le_frob _ u).trans (mul_le_mul_of_nonneg_right hWout_disp (vecNorm_nonneg u))
  have hf_eq : ∀ x : X_val, stageNetworkEval (m := bareMLPWidth d m) W (k + 2) (bareMLPToStageA (traj τ_star))
      (bareMLPToStageB (traj τ_star)) (traj τ_star).W_out (traj τ_star).b_out (feat x) = bareMLPLogit W.σ (traj τ_star) (feat x) :=
    fun x => bareMLPToStage_eval_eq W (traj τ_star) (feat x)
  have hLip_st : ∀ x x' : X_val, vecNorm (bareMLPLogit W.σ (traj τ_star) (feat x) - bareMLPLogit W.σ (traj τ_star) (feat x')) ≤ L_eff * vecNorm (feat x - feat x') := fun x x' => by
    have h := skipStageNetwork_lipschitz_of_op (m := bareMLPWidth d m) W (k + 2) 1 (fun _ => 0) (fun _ => 0)
      (fun ℓ t => if t = 0 then bareMLPToStageA θ_1 ℓ else bareMLPToStageA (traj τ_star) ℓ) (bareMLPToStageB (traj τ_star))
      (fun t => if t = 0 then θ_1.W_out else (traj τ_star).W_out) (traj τ_star).b_out (S_op := fun _ => 0) (G_0 := fun ℓ => if ℓ = 0 then G_11 else G_st1)
      (fun _ _ => le_rfl) (fun ℓ _ => by split_ifs <;> assumption) (fun _ _ => hBdisp_nn) (Real.sqrt_nonneg _) hBdisp_nn (fun _ _ u => by simp [vecNorm, vecNormSq])
      (fun ℓ hℓ u => by simp only [↓reduceIte]; exact hA0_op ℓ hℓ u) (fun ℓ hℓ u => by simp only [one_ne_zero, ↓reduceIte]; exact hΔA_op ℓ hℓ u)
      (fun u => by simp only [↓reduceIte]; exact mat_mulVec_norm_le_frob θ_1.W_out u) (fun u => by simp only [one_ne_zero, ↓reduceIte]; exact hΔW_op u) (feat x) (feat x')
    have hzero : ∀ z : Fin d → ℝ, skipStageNetworkEval (m := bareMLPWidth d m) W (k + 2) (fun _ => 0) (fun _ => 0)
        (fun ℓ => if (1 : ℕ) = 0 then bareMLPToStageA θ_1 ℓ else bareMLPToStageA (traj τ_star) ℓ) (bareMLPToStageB (traj τ_star))
        (if (1 : ℕ) = 0 then θ_1.W_out else (traj τ_star).W_out) (traj τ_star).b_out z = bareMLPLogit W.σ (traj τ_star) z := fun z => by
      ext c; rw [← bareMLPToStage_eval_eq W (traj τ_star) z]; simp only [one_ne_zero, ↓reduceIte, skipStageNetworkEval, stageNetworkEval]
      exact congrArg (fun u => ((traj τ_star).W_out *ᵥ u) c + (traj τ_star).b_out c)
        (skipStageHiddenEval_zero_skip (m := bareMLPWidth d m) W (fun _ => 0) (bareMLPToStageA (traj τ_star)) (bareMLPToStageB (traj τ_star)) z (k + 2))
    simp only [mul_zero, zero_add] at h; rw [hzero (feat x), hzero (feat x')] at h; exact h
  have hLeff_nn : 0 ≤ L_eff := mul_nonneg (add_nonneg (Real.sqrt_nonneg _) hBdisp_nn) (Finset.prod_nonneg fun _ _ => mul_nonneg W.hL_pos.le (by split_ifs <;> linarith))
  have hWall2_all : ∀ c : Fin C,
      let f_st : X_val → Fin C → ℝ := fun x => bareMLPLogit W.σ (traj τ_star) (feat x)
      let R_lip_c := (8 / (κ_pop c * (γ_eff c - Δ_cell - γ_test) ^ 2)) *
          ((4 + 6 * K_max c / lam_pop c) * kernelSelfDirichlet (K_ker c) (empMeasure (cellOf ∘ ω_val c)) (fun a => f_st (x_rep a))) + (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell_sq c)
      ∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test ≤ R_lip_c ∧
      ∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' * (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test) ≤ R_lip_c := fun c => by
    obtain ⟨hπX_nn, hπX_sum, hπ_cp, hK_nn, hKmax_nn, hK_max, hκ, hlam, hδ_emp, hrep_l2, hrep_emp, hgood, hcov, hPoinc⟩ := hWall2_geom c
    have hMargin_cell := valley_margin_from_cell_rep_l2 hN_val cellOf (ω_val c) x_rep feat (fun x => bareMLPLogit W.σ (traj τ_star) (feat x))
      (fun c' => valleyAvg y (fun s => bareMLPLogit W.σ (traj τ_star) (X s) c') c) c hLeff_nn hδ_emp hLip_st (hValSamples c (traj τ_star)) hrep_emp (hRead.1 c)
    have hW2 := bregman_effective_lipschitz_intra_cell_enclosure_l2_cell (m := bareMLPWidth d m) (L := k + 2) (τ := 1) W cellOf (π_X c) feat
      hπX_nn hπX_sum hπ_cp hN_val hN' (ω_val c) (fun ℓ t => if t = 0 then bareMLPToStageA θ_1 ℓ else bareMLPToStageA (traj τ_star) ℓ)
      (bareMLPToStageB (traj τ_star)) (fun t => if t = 0 then θ_1.W_out else (traj τ_star).W_out) (traj τ_star).b_out
      (G_0 := fun ℓ => if ℓ = 0 then G_11 else G_st1) (fun ℓ _ => by split_ifs <;> assumption) (Real.sqrt_nonneg _) hBdisp_nn
      (fun ℓ hℓ u => by simp only [↓reduceIte]; exact hA0_op ℓ hℓ u) (fun ℓ hℓ u => by simp only [one_ne_zero, ↓reduceIte]; exact hΔA_op ℓ hℓ u)
      (fun u => by simp only [↓reduceIte]; exact mat_mulVec_norm_le_frob θ_1.W_out u) (fun u => by simp only [one_ne_zero, ↓reduceIte]; exact hΔW_op u)
      x_rep hrep_l2 (K_ker c) c hK_nn hKmax_nn hK_max hκ hlam hΔ (hγ_gap c) hgood hcov
      (by simpa only [one_ne_zero, ↓reduceIte, hf_eq] using hPoinc (fun a => bareMLPLogit W.σ (traj τ_star) (feat (x_rep a))))
      (by simpa only [one_ne_zero, ↓reduceIte, hf_eq] using hMargin_cell)
    have h1 := hW2.2.2.2.1; have h2 := hW2.2.2.2.2
    simp only [one_ne_zero, ↓reduceIte, hf_eq] at h1 h2; exact ⟨h1, h2⟩
  refine ⟨τ_star, hτ_ge, hτ_le, hτ_loss, ⟨hW1_norm, lt_of_lt_of_le (by linarith) hW1_norm, hW1_ne⟩,
    ⟨hRead.2.2.1, fun hgt => (hRead.2.2.2 hgt).2⟩,
    ⟨hWall2_all, Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hWall2_all c).1 (hπcls_nn c),
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hWall2_all c).2 (hπcls_nn c)⟩,
    fun ℓ => by have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hWhid_diff ℓ) 2; rwa [Real.sq_sqrt (frobSq_nonneg _)] at hsq,
    fun σ_hid lam_coh hσ hlt => pow_le_pow_left₀ (mul_nonneg W.hL_pos.le (by linarith)) hlt.le (2 * (k + 1))⟩

/-! ## Section 4 — Automatic Readout Factorization & Alignment from CE-SGD Nullspace Invariance -/

/-- **Derived Readout Factorization & Alignment of Bregman Nullspace**:
From `W_out_0ᵀ = B_0 * H_cohᵀ` (e.g. `W_out_0 = 0`, `B_0 = 0`) and `H_raw t = Z_coh t * H_cohᵀ`, induction
derives `(W_traj t)ᵀ = B_traj t * H_cohᵀ`, nullspace annihilation, `V_out = H_coh`, `ρ_align_VH = 1`,
and discharges `readout_alignment_margin_floor_of_loewner_sandwich` with zero exogenous `hfact`. -/
theorem derived_readout_factorization_of_bregman_nullspace
    {N C m r : ℕ} (hr : 0 < r) (τ_star : ℕ) (y : Fin N → Fin C) (H_coh : Matrix (Fin m) (Fin r) ℝ)
    (H_raw : ℕ → Matrix (Fin N) (Fin m) ℝ) (Z_coh : ℕ → Matrix (Fin N) (Fin r) ℝ)
    (η_out : ℕ → ℝ) (W_out_0 : Matrix (Fin m) (Fin C) ℝ) (B_0 : Matrix (Fin C) (Fin r) ℝ)
    (hW0_span : W_out_0ᵀ = B_0 * H_cohᵀ) (hH_span : ∀ t < τ_star, H_raw t = Z_coh t * H_cohᵀ) (hH_pd : (gram H_coh).PosDef) :
    let stepW : ℕ → Matrix (Fin m) (Fin C) ℝ → Matrix (Fin m) (Fin C) ℝ := fun t W =>
      W - η_out t • ((H_raw t)ᵀ * Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw t * W) i' c')) y i c)
    let W_traj : ℕ → Matrix (Fin m) (Fin C) ℝ := fun t => Nat.rec W_out_0 stepW t
    let stepB : ℕ → Matrix (Fin C) (Fin r) ℝ → Matrix (Fin C) (Fin r) ℝ := fun t B =>
      B - η_out t • ((Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw t * W_traj t) i' c')) y i c)ᵀ * Z_coh t)
    let B_traj : ℕ → Matrix (Fin C) (Fin r) ℝ := fun t => Nat.rec B_0 stepB t
    (∀ t ≤ τ_star, (W_traj t)ᵀ = B_traj t * H_cohᵀ) ∧ (∀ t ≤ τ_star, ∀ v : Fin m → ℝ, H_cohᵀ *ᵥ v = 0 → (W_traj t)ᵀ *ᵥ v = 0) ∧
    (1 : ℝ) = (pairing H_coh H_coh).det ^ 2 / ((gram H_coh).det * (gram H_coh).det) ∧
    (∀ {κ_H μ_H Λ_H c_B c_marg γ_tr γ_test : ℝ}, 0 < frobSq (B_traj τ_star) → 0 < c_B → 0 < c_marg →
      0 < μ_H → Λ_H ≤ κ_H * μ_H →
      (∀ u : Fin r → ℝ, μ_H * (u ⬝ᵥ u) ≤ quadForm (gram H_coh) u) →
      (∀ u : Fin r → ℝ, quadForm (gram H_coh) u ≤ Λ_H * (u ⬝ᵥ u)) →
      (∀ u : Fin r → ℝ, c_B * frobSq (B_traj τ_star) * (u ⬝ᵥ u) ≤ quadForm (gram (B_traj τ_star)) u) →
      c_marg * frobSq ((W_traj τ_star)ᵀ * H_coh) ≤ (γ_tr - γ_test) ^ 2 →
      let G_coh : ℝ := frobSq H_coh; let ρ_align : ℝ := c_marg * c_B * 1 / κ_H
      0 < frobSq (W_traj τ_star)ᵀ ∧ 0 < G_coh ∧ 0 < ρ_align ∧
      (1 / ((r : ℝ) * κ_H)) * G_coh * G_coh ≤ frobSq (pairing H_coh H_coh) ∧
      c_B * (1 / κ_H) * frobSq (W_traj τ_star)ᵀ * G_coh ≤ frobSq ((W_traj τ_star)ᵀ * H_coh) ∧
      ρ_align * frobSq (W_traj τ_star)ᵀ * G_coh ≤ (γ_tr - γ_test) ^ 2) := by
  intro stepW W_traj stepB B_traj
  have hfact_all : ∀ t ≤ τ_star, (W_traj t)ᵀ = B_traj t * H_cohᵀ := fun t => by
    induction t with
    | zero => intro _; exact hW0_span
    | succ t ih =>
      intro ht
      let R_raw : Matrix (Fin N) (Fin C) ℝ := Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw t * W_traj t) i' c')) y i c
      change (W_traj t - η_out t • ((H_raw t)ᵀ * R_raw))ᵀ = (B_traj t - η_out t • (R_rawᵀ * Z_coh t)) * H_cohᵀ
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
        ih (Nat.le_of_succ_le ht), hH_span t (Nat.lt_of_succ_le ht), Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have hnull : ∀ t ≤ τ_star, ∀ v : Fin m → ℝ, H_cohᵀ *ᵥ v = 0 → (W_traj t)ᵀ *ᵥ v = 0 := fun t ht v hv => by
    rw [hfact_all t ht, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have halign_one : (1 : ℝ) = (pairing H_coh H_coh).det ^ 2 / ((gram H_coh).det * (gram H_coh).det) := by
    have hdet_ne : (gram H_coh).det ≠ 0 := (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hH_pd).ne'
    have hp : pairing H_coh H_coh = gram H_coh := rfl; rw [hp, sq]; exact (div_self (mul_ne_zero hdet_ne hdet_ne)).symm
  refine ⟨hfact_all, hnull, halign_one,
    fun {κ_H μ_H Λ_H c_B c_marg γ_tr γ_test} hB_pos hcB hcmarg hμH_pos hΛH_le hH_lo hH_hi hB_coerc hmarg => ?_⟩
  have hκH : 1 ≤ κ_H := by
    let e₀ : Fin r → ℝ := fun i => if i = ⟨0, hr⟩ then 1 else 0
    have hd1 : e₀ ⬝ᵥ e₀ = 1 := by
      unfold dotProduct
      rw [Finset.sum_eq_single ⟨0, hr⟩]
      · simp [e₀]
      · intro i _ hi
        simp [e₀, hi]
      · intro h
        exact absurd (Finset.mem_univ (⟨0, hr⟩ : Fin r)) h
    have hlo0 := hH_lo e₀
    have hhi0 := hH_hi e₀
    rw [hd1, mul_one] at hlo0 hhi0
    exact le_of_mul_le_mul_right (by linarith : 1 * μ_H ≤ κ_H * μ_H) hμH_pos
  simpa only [min_self] using readout_alignment_margin_floor_of_loewner_sandwich
    hr (W_traj τ_star)ᵀ (B_traj τ_star) H_coh H_coh (hfact_all τ_star le_rfl)
    hB_pos zero_lt_one hκH hκH hcB hcmarg
    hμH_pos hΛH_le hH_lo hH_hi hμH_pos hΛH_le hH_lo hH_hi halign_one.le hB_coerc hmarg

end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
