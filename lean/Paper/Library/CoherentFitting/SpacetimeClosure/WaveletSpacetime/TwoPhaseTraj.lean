module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.MultihopWaveletIgnition
public import Paper.Library.CoherentFitting.PillarNecessity.WaveletNecessityBarriers
public import Paper.Library.CoherentFitting.SpacetimeClosure.TemporalRatchetChain
public import Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
public import Paper.Library.Common.SchurLDLTAlgebra


/-!
# `WaveletSpacetime.TwoPhaseTraj`

Irreversible ratchet anti-collapse, CE residual non-stagnation floor, and the
two-phase unmodified simultaneous bare-MLP CE-SGD trajectory (`bareMLPTwoPhaseCESGDTraj`)
with Law-4 output common-mode conservation.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
  (logisticResidual binaryLogisticLoss logitProb baseResidual empiricalCELoss empiricalCELossFromProb)
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss (infoNCELoss infoNCEProb infoNCEGrad)
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (gram)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_add_le vecNorm_sub_le vecNorm_smul)
open Paper.Library.CoherentFitting.PillarNecessity.WaveletAbsorbedRatchetClosure
  (waveletDual tailOutliers waveletOutlierPairing)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (pairing)
open Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle (RatchetState RatchetFlowCocycle)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame (unifProb unifProb_mono radMatrix radRow)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopMGFPrimitives (unifProb_eq_zero_of_false)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
  (meanZeroProj meanZeroProj_zero meanZeroProj_sub vecNormSq_meanZeroProj_le abs_dot_le_vecNorm_mul)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
  (BareRandomEnsemble m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration
  Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
  Paper.Library.CoherentFitting.SpacetimeClosure.WaveletRatchetClosure
  Paper.Library.CoherentFitting.PillarNecessity.WaveletNecessityBarriers
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
  Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra
  Paper.Library.CoherentFitting.SpacetimeClosure.TemporalRatchetChain
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (bareMLPStageOp bareMLPStageBias bareMLPTrace_eq_generalStageTrace)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (base_residual_frobenius_floor_of_loss_gt logitProb_pos logitProb_sum_one)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobSq_nonneg)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (bareMLPHidDist bareMLP_hidden_lipschitz_l2_on_ball m2_multistage_hidden_lipschitz_on_ball
   m2StageZCap m2StageHCap m2StageLipCoeff m2StageZCap_nonneg m2StageLipCoeff_nonneg
   bregman_empirical_ce_trajectory_discharge frob_add_le frob_smul frobSq_transpose frobSq_mul_le)
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze
  (logisticResidual_bounds log_one_add_exp_neg_le_exp)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Irreversible Ratchet Anti-Collapse & CE Non-Stagnation -/

/-- **Unconditional Cross-Entropy Residual Non-Stagnation Floor**: whenever
`ε_goal < binaryLogisticLoss f_pos f_neg`, the logistic residual sum stays strictly above
`min (1 / 2) (ε_goal / 2) > 0` (zero saturation cap). -/
theorem binaryLogisticLoss_gt_imp_residual_sum_gt {f_pos f_neg ε_goal : ℝ}
    (hε : 0 < ε_goal) (hloss : ε_goal < binaryLogisticLoss f_pos f_neg) :
    0 < min (1 / 2 : ℝ) (ε_goal / 2) ∧
    min (1 / 2 : ℝ) (ε_goal / 2) < logisticResidual f_pos + logisticResidual (-f_neg) := by
  have hsingle : ∀ u : ℝ, min (1 / 2 : ℝ) ((1 / 2 : ℝ) * Real.log (1 + Real.exp (-u))) ≤
      logisticResidual u := fun u => by
    unfold logisticResidual
    rcases le_or_gt u 0 with hu | hu
    · exact (min_le_left _ _).trans ((le_div_iff₀ (by linarith [Real.exp_pos u])).mpr
        (by linarith [Real.exp_le_one_iff.mpr hu]))
    · refine (min_le_right _ _).trans ?_
      have hexp_lt1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hlog : Real.log (1 + Real.exp (-u)) ≤ Real.exp (-u) := log_one_add_exp_neg_le_exp u
      have hrew : 1 / (1 + Real.exp u) = Real.exp (-u) / (1 + Real.exp (-u)) := by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos u).ne']; ring
      rw [hrew]
      calc (1 / 2 : ℝ) * Real.log (1 + Real.exp (-u))
          ≤ Real.exp (-u) / 2 := by linarith
        _ ≤ Real.exp (-u) / (1 + Real.exp (-u)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith [Real.exp_pos (-u)]) (by linarith)
  have hp_pos := (logisticResidual_bounds f_pos).1; have hm_pos := (logisticResidual_bounds (-f_neg)).1
  refine ⟨lt_min (by norm_num) (by linarith), ?_⟩
  unfold binaryLogisticLoss at hloss
  rcases le_or_gt ε_goal (Real.log (1 + Real.exp (-f_pos))) with h1 | h1
  · linarith [(min_le_min_left (1 / 2 : ℝ) (by linarith : ε_goal / 2 ≤ (1 / 2 : ℝ) * Real.log (1 + Real.exp (-f_pos)))).trans (hsingle f_pos)]
  · have hs := hsingle (-f_neg); rw [neg_neg] at hs
    linarith [(min_le_min_left (1 / 2 : ℝ) (by linarith : ε_goal / 2 ≤ (1 / 2 : ℝ) * Real.log (1 + Real.exp f_neg))).trans hs]

/-- Pre-arrival strict positive Layer-1 coherent drift on raw `simMultiCESGDStep`, forbidding
dead-zone stagnation or regression to the frozen Layer-1 saddle. -/
theorem simMultiCESGDStep_pre_arrival_drift (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (μ : Fin d → ℝ) (v_0 : Fin m → ℝ) {R_mu η₁ c_grad ε_goal : ℝ}
    (η_hid : Fin (k + 1) → ℝ) (η_out η_b : ℝ) (θ : SimMultiParam k m d)
    (hR_mu : 0 < R_mu) (hμ : vecNormSq μ = R_mu ^ 2) (hη₁ : 0 < η₁) (hc : 0 < c_grad)
    (hε : 0 < ε_goal)
    (hloss : ε_goal < binaryLogisticLoss (simMultiLogit W.σ z_2 θ μ) (simMultiLogit W.σ z_2 θ (-μ)))
    (hgp : c_grad ≤ v_0 ⬝ᵥ simMultiDeltaTrace W z_2 θ μ 0)
    (hgm : c_grad ≤ v_0 ⬝ᵥ simMultiDeltaTrace W z_2 θ (-μ) 0) :
    let θ' := simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b θ
    let γ_step := ((η₁ * R_mu ^ 2) / 2) * min (1 / 2 : ℝ) (ε_goal / 2) * c_grad
    0 < γ_step ∧
    γ_step < v_0 ⬝ᵥ simMultiDz1 θ' μ - v_0 ⬝ᵥ simMultiDz1 θ μ ∧
    (0 ≤ v_0 ⬝ᵥ simMultiDz1 θ μ → 0 < v_0 ⬝ᵥ simMultiDz1 θ' μ ∧ simMultiDz1 θ' μ ≠ 0) := by
  intro θ' γ_step
  have hq := binaryLogisticLoss_gt_imp_residual_sum_gt hε hloss
  have hγ_pos : 0 < γ_step := by dsimp [γ_step]; exact mul_pos (mul_pos (by positivity) hq.1) hc
  have hstep : v_0 ⬝ᵥ simMultiDz1 θ' μ - v_0 ⬝ᵥ simMultiDz1 θ μ = ((η₁ * R_mu ^ 2) / 2) *
      (simMultiQPos W z_2 μ θ * (v_0 ⬝ᵥ simMultiDeltaTrace W z_2 θ μ 0) +
       simMultiQNeg W z_2 μ θ * (v_0 ⬝ᵥ simMultiDeltaTrace W z_2 θ (-μ) 0)) := by
    dsimp [θ']; rw [simMultiDz1_succ W z_2 μ hμ, dotProduct_add, dotProduct_smul, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  have hcomb : min (1 / 2 : ℝ) (ε_goal / 2) * c_grad <
      simMultiQPos W z_2 μ θ * (v_0 ⬝ᵥ simMultiDeltaTrace W z_2 θ μ 0) +
      simMultiQNeg W z_2 μ θ * (v_0 ⬝ᵥ simMultiDeltaTrace W z_2 θ (-μ) 0) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hq.2 hc) (by
      rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hgp (simMultiQ_bounds W z_2 μ θ).1.1.le)
        (mul_le_mul_of_nonneg_left hgm (simMultiQ_bounds W z_2 μ θ).2.1.le))
  have hdrift : γ_step < v_0 ⬝ᵥ simMultiDz1 θ' μ - v_0 ⬝ᵥ simMultiDz1 θ μ := by
    rw [hstep, show γ_step = ((η₁ * R_mu ^ 2) / 2) * (min (1 / 2 : ℝ) (ε_goal / 2) * c_grad) by dsimp [γ_step]; ring]
    exact mul_lt_mul_of_pos_left hcomb (by positivity)
  refine ⟨hγ_pos, hdrift, fun hnn => ⟨by linarith, fun h0 => by
    have hp : 0 < v_0 ⬝ᵥ simMultiDz1 θ' μ := by linarith
    rw [h0, dotProduct_zero] at hp; exact lt_irrefl 0 hp⟩⟩

/-- **Abstract `RatchetFlowCocycle` Irreversible Anti-Collapse Algebra Helper**:
from abstract `RatchetFlowCocycle` transition steps (`∀ t < τ`) with `1 < ρ_amp` (`ρ_amp^2 ≤ ρ_tm t`),
`1 ≤ r`, and `β_tm t ≤ β_max`, proves strict geometric determinant elevation
(`det G_coh(t) ≥ ρ_amp^(2t) det G_coh(0) > 0`), strict monotonicity (`t₁ < t₂ → det(t₁) < det(t₂)`),
strict dispersion-to-volume contraction `(β_max / ρ_amp^(2r))^t`, and pure-`(M2)` active-core pairing
non-degeneracy. -/
theorem ratchet_irreversible_anti_collapse (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) {m r : ℕ} (hr : 1 ≤ r) (τ : ℕ)
    (S : ℕ → RatchetState m r) (ρ_tm β_tm : ℕ → ℝ)
    (F : ∀ t, t < τ → RatchetFlowCocycle (S t) (S (t + 1)) (ρ_tm t) (β_tm t))
    {ρ_amp β_max : ℝ} (hρ_amp : 1 < ρ_amp) (hρ_lb : ∀ t, t < τ → ρ_amp ^ 2 ≤ ρ_tm t)
    (hβ_nn : 0 ≤ β_max) (hβ_ub : ∀ t, t < τ → β_tm t ≤ β_max) :
    (∀ t, t ≤ τ →
      0 < (gram (S t).H_coh).det ∧ (S t).H_coh ≠ 0 ∧
      ρ_amp ^ (2 * r * t) * (gram (S 0).H_coh).det ≤ (gram (S t).H_coh).det ∧
      ρ_amp ^ (2 * t) * (gram (S 0).H_coh).det ≤ (gram (S t).H_coh).det ∧
      (S t).norm_perp / (gram (S t).H_coh).det ≤
        (β_max / ρ_amp ^ (2 * r)) ^ t * ((S 0).norm_perp / (gram (S 0).H_coh).det) ∧
      frobSq (S t).H_perp / (gram (S t).H_coh).det ≤
        (β_max / ρ_amp ^ (2 * r)) ^ t * ((S 0).norm_perp / (gram (S 0).H_coh).det)) ∧
    (∀ t₁ t₂, t₁ < t₂ → t₂ ≤ τ → (gram (S t₁).H_coh).det < (gram (S t₂).H_coh).det) ∧
    (β_max < ρ_amp ^ (2 * r) → 0 ≤ β_max / ρ_amp ^ (2 * r) ∧ β_max / ρ_amp ^ (2 * r) < 1) ∧
    (∀ (z_plus z_minus : Fin m → ℝ) (V_mat C_mat : Matrix (Fin m) (Fin r) ℝ)
      {B_z ρ_out Z_0 θ_out μ_F : ℝ},
      WaveletActiveCoreTailProp W hz_star z_plus z_minus V_mat C_mat B_z ρ_out Z_0 →
      0 ≤ θ_out → θ_out < 1 →
      ∀ z, (z = z_plus ∨ z = z_minus) →
        let S_out := tailOutliers z Z_0
        let F_tilde := pairing (waveletDual W V_mat z) C_mat
        let F_out := waveletOutlierPairing W V_mat C_mat z S_out
        (r : ℝ) * (S_out.card : ℝ) * (W.φ_tail Z_0) ^ 2 * frobSq V_mat ≤ θ_out ^ 2 * μ_F ^ 2 →
        (∀ u : Fin r → ℝ, μ_F ^ 2 * ∑ i, (u i) ^ 2 ≤ ∑ i, (F_tilde.mulVec u i) ^ 2) →
        0 < |F_tilde.det| →
        0 < (1 - θ_out) ^ r * |F_tilde.det| ∧ (1 - θ_out) ^ r * |F_tilde.det| ≤ |(F_tilde - F_out).det|) := by
  have hρ_pos : 0 < ρ_amp := by linarith
  have hstep_det : ∀ t, t < τ → ρ_amp ^ (2 * r) * (gram (S t).H_coh).det ≤ (gram (S (t + 1)).H_coh).det :=
    fun t ht => (mul_le_mul_of_nonneg_right (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (hρ_lb t ht) r)
      (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (S t).coh_posDef).le).trans (F t ht).det_coh_growth
  have hall : ∀ t, t ≤ τ →
      0 < (gram (S t).H_coh).det ∧ (S t).H_coh ≠ 0 ∧
      ρ_amp ^ (2 * r * t) * (gram (S 0).H_coh).det ≤ (gram (S t).H_coh).det ∧
      ρ_amp ^ (2 * t) * (gram (S 0).H_coh).det ≤ (gram (S t).H_coh).det ∧
      (S t).norm_perp / (gram (S t).H_coh).det ≤
        (β_max / ρ_amp ^ (2 * r)) ^ t * ((S 0).norm_perp / (gram (S 0).H_coh).det) ∧
      frobSq (S t).H_perp / (gram (S t).H_coh).det ≤
        (β_max / ρ_amp ^ (2 * r)) ^ t * ((S 0).norm_perp / (gram (S 0).H_coh).det) := fun t ht => by
    have hcl := RatchetFlowCocycle.chain_closure S ρ_tm β_tm t (fun j hj => F j (lt_of_lt_of_le hj ht))
    have hprod_ρ : ρ_amp ^ (2 * t) ≤ ∏ j ∈ Finset.range t, ρ_tm j := by
      clear hcl; induction t with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
        have hih := ih (Nat.le_of_succ_le ht)
        exact mul_le_mul hih (hρ_lb n (Nat.lt_of_succ_le ht)) (by positivity) (le_trans (by positivity) hih)
    have hdet_2rt : ρ_amp ^ (2 * r * t) * (gram (S 0).H_coh).det ≤ (gram (S t).H_coh).det :=
      (mul_le_mul_of_nonneg_right (by rw [show 2 * r * t = 2 * t * r by ring, pow_mul]; exact pow_le_pow_left₀ (by positivity) hprod_ρ r)
        (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (S 0).coh_posDef).le).trans hcl.1
    have hdet_2t : ρ_amp ^ (2 * t) * (gram (S 0).H_coh).det ≤ (gram (S t).H_coh).det :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ_amp.le (by nlinarith)) (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (S 0).coh_posDef).le).trans hdet_2rt
    have hprod_ratio : (∏ j ∈ Finset.range t, β_tm j / (ρ_tm j) ^ r) ≤ (β_max / ρ_amp ^ (2 * r)) ^ t := by
      clear hcl hprod_ρ hdet_2rt hdet_2t; induction t with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, pow_succ]
        have hstep_r : β_tm n / (ρ_tm n) ^ r ≤ β_max / ρ_amp ^ (2 * r) :=
          div_le_div₀ hβ_nn (hβ_ub n (Nat.lt_of_succ_le ht)) (by positivity)
            (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (hρ_lb n (Nat.lt_of_succ_le ht)) r)
        exact mul_le_mul (ih (Nat.le_of_succ_le ht)) hstep_r
          (div_nonneg (F n (Nat.lt_of_succ_le ht)).beta_nonneg (pow_nonneg (F n (Nat.lt_of_succ_le ht)).rho_pos.le r))
          (by positivity)
    have hne : (S t).H_coh ≠ 0 := fun h0 => by
      have hpd := (S t).coh_posDef; rw [h0] at hpd
      have hpos := hpd.dotProduct_mulVec_pos (show (fun _ : Fin r => (1 : ℝ)) ≠ 0 from fun h => one_ne_zero (congrFun h ⟨0, hr⟩))
      rw [show gram (0 : Matrix (Fin m) (Fin r) ℝ) *ᵥ (fun _ => 1) = 0 by simp [gram], dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
    exact ⟨(Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (S t).coh_posDef), hne, hdet_2rt, hdet_2t,
      hcl.2.1.trans (mul_le_mul_of_nonneg_right hprod_ratio (S 0).ratio_nonneg),
      hcl.2.2.trans (mul_le_mul_of_nonneg_right hprod_ratio (S 0).ratio_nonneg)⟩
  have hmono : ∀ t₁ t₂, t₁ < t₂ → t₂ ≤ τ → (gram (S t₁).H_coh).det < (gram (S t₂).H_coh).det := by
    intro t₁ t₂ hlt ht₂
    obtain ⟨d, rfl⟩ : ∃ d, t₂ = t₁ + (d + 1) := ⟨t₂ - t₁ - 1, by omega⟩
    induction d with
    | zero =>
      have h1 := hstep_det t₁ (by omega); have hgt : 1 < ρ_amp ^ (2 * r) := one_lt_pow₀ hρ_amp (by omega)
      nlinarith [(Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (S t₁).coh_posDef)]
    | succ d ih =>
      have hlt_prev := ih (by omega) (by omega); have hnext := hstep_det (t₁ + (d + 1)) (by omega)
      have hge1 : 1 ≤ ρ_amp ^ (2 * r) := one_le_pow₀ hρ_amp.le
      rw [show t₁ + (d + 1 + 1) = (t₁ + (d + 1)) + 1 by omega]
      nlinarith [(Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (S (t₁ + (d + 1))).coh_posDef)]
  refine ⟨hall, hmono, fun hβlt => ⟨div_nonneg hβ_nn (by positivity), (div_lt_one (by positivity)).mpr hβlt⟩,
    fun z_plus z_minus V_mat C_mat {_Bz _ρ _Z0 θ_out _μF} hwave hθ0 hθ1 z hz htail hcoerc hdet_pos => ?_⟩
  exact ⟨mul_pos (pow_pos (by linarith) r) hdet_pos, ((hwave.2.2 z hz).2.2.2.2 hθ0 hθ1.le htail hcoerc).2⟩

/-! ## Section 2 — General `(N, C)` Bare-MLP Two-Phase Non-Lazy Full Trajectory Discharge (`0 → T_1 → τ_*`) -/

/-- Two-phase unmodified simultaneous all-layer `N`-sample CE-SGD trajectory on `BareMLPParam`:
- **Phase I** (`0 ≤ t < T_1`, feature ignition): steps with `(η₁_I, η_b1_I, η_hid_I, η_bhid_I, η_out_I, η_bout_I)`;
- **Phase II** (`t ≥ T_1`, Bregman readout-and-hidden discharge): steps with
  `(η₁_II, η_b1_II, η_hid_II, η_bhid_II, η_out_II, η_bout_II)`.
Zero `P_⊥` (`meanZeroProj`), arbitrary `(N, C, k, m, d)`, fully trainable biases `(b₁, b_hid, b_out)`. -/
def bareMLPTwoPhaseCESGDTraj (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) (T_1 : ℕ)
    (η₁_I η_b1_I : ℝ) (η_hid_I η_bhid_I : Fin (k + 1) → ℝ) (η_out_I η_bout_I : ℝ)
    (η₁_II η_b1_II : ℝ) (η_hid_II η_bhid_II : Fin (k + 1) → ℝ) (η_out_II η_bout_II : ℝ)
    (θ_0 : BareMLPParam k m d C) (t : ℕ) : BareMLPParam k m d C :=
  if t ≤ T_1 then
    bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 t
  else
    bareMLPCESGDTraj W X y η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_bout_II
      (bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1)
      (t - T_1)

lemma bareMLPTwoPhaseCESGDTraj_le (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) (T_1 : ℕ)
    (η₁_I η_b1_I : ℝ) (η_hid_I η_bhid_I : Fin (k + 1) → ℝ) (η_out_I η_bout_I : ℝ)
    (η₁_II η_b1_II : ℝ) (η_hid_II η_bhid_II : Fin (k + 1) → ℝ) (η_out_II η_bout_II : ℝ)
    (θ_0 : BareMLPParam k m d C) {t : ℕ} (ht : t ≤ T_1) :
    bareMLPTwoPhaseCESGDTraj W X y T_1
      η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I
      η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_bout_II θ_0 t =
    bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 t := by
  simp [bareMLPTwoPhaseCESGDTraj, ht]

lemma bareMLPTwoPhaseCESGDTraj_add (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) (T_1 : ℕ)
    (η₁_I η_b1_I : ℝ) (η_hid_I η_bhid_I : Fin (k + 1) → ℝ) (η_out_I η_bout_I : ℝ)
    (η₁_II η_b1_II : ℝ) (η_hid_II η_bhid_II : Fin (k + 1) → ℝ) (η_out_II η_bout_II : ℝ)
    (θ_0 : BareMLPParam k m d C) (s : ℕ) :
    bareMLPTwoPhaseCESGDTraj W X y T_1
      η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I
      η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_bout_II θ_0 (T_1 + s) =
    bareMLPCESGDTraj W X y η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_bout_II
      (bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1) s := by
  cases s with
  | zero => simp [bareMLPTwoPhaseCESGDTraj, bareMLPCESGDTraj]
  | succ s =>
    have hnot : ¬ (T_1 + (s + 1) ≤ T_1) := by omega
    simp [bareMLPTwoPhaseCESGDTraj, hnot]

lemma bareMLPTwoPhaseCESGDTraj_step (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) (T_1 : ℕ)
    (η₁_I η_b1_I : ℝ) (η_hid_I η_bhid_I : Fin (k + 1) → ℝ) (η_out_I η_bout_I : ℝ)
    (η₁_II η_b1_II : ℝ) (η_hid_II η_bhid_II : Fin (k + 1) → ℝ) (η_out_II η_bout_II : ℝ)
    (θ_0 : BareMLPParam k m d C) (t : ℕ) :
    let traj := bareMLPTwoPhaseCESGDTraj W X y T_1
      η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I
      η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_bout_II θ_0
    traj (t + 1) =
      if t < T_1 then
        bareMLPCESGDStep W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I (traj t)
      else
        bareMLPCESGDStep W X y η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_bout_II (traj t) := by
  intro traj
  by_cases hlt : t < T_1
  · simp only [hlt, ↓reduceIte, traj]
    rw [bareMLPTwoPhaseCESGDTraj_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.succ_le_of_lt hlt),
      bareMLPTwoPhaseCESGDTraj_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt.le]
    rfl
  · simp only [hlt, ↓reduceIte, traj]
    obtain ⟨s, rfl⟩ : ∃ s, t = T_1 + s := ⟨t - T_1, by omega⟩
    rw [show T_1 + s + 1 = T_1 + (s + 1) by omega,
      bareMLPTwoPhaseCESGDTraj_add, bareMLPTwoPhaseCESGDTraj_add]
    rfl

/-- **Law 4 (Exact Output Common-Mode Conservation across Both Phases)**:
`bareMLPTwoPhaseCESGDTraj` preserves `W_outᵀ *ᵥ 1_C` and `∑ c, b_out c` identically at every `t : ℕ`. -/
theorem bareMLPTwoPhaseCESGDTraj_Wout_common_mode_conserved (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) (T_1 : ℕ)
    (η₁_I η_b1_I : ℝ) (η_hid_I η_bhid_I : Fin (k + 1) → ℝ) (η_out_I η_bout_I : ℝ)
    (η₁_II η_b1_II : ℝ) (η_hid_II η_bhid_II : Fin (k + 1) → ℝ) (η_out_II η_bout_II : ℝ)
    (θ_0 : BareMLPParam k m d C) (t : ℕ) :
    let traj := bareMLPTwoPhaseCESGDTraj W X y T_1
      η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I
      η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_bout_II θ_0
    ((traj t).W_out)ᵀ *ᵥ (fun _ => 1) = θ_0.W_outᵀ *ᵥ (fun _ => 1) ∧
    ∑ c : Fin C, (traj t).b_out c = ∑ c : Fin C, θ_0.b_out c := by
  intro traj
  by_cases hle : t ≤ T_1
  · dsimp [traj]; rw [bareMLPTwoPhaseCESGDTraj_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hle]
    exact bareMLPCESGDTraj_Wout_common_mode_conserved W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 t
  · obtain ⟨s, hs⟩ : ∃ s, t = T_1 + s := ⟨t - T_1, by omega⟩
    dsimp [traj]; rw [hs, bareMLPTwoPhaseCESGDTraj_add]
    have h1 := bareMLPCESGDTraj_Wout_common_mode_conserved W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1
    have h2 := bareMLPCESGDTraj_Wout_common_mode_conserved W X y η₁_II η_b1_II η_hid_II η_bhid_II η_out_II η_bout_II
      (bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 T_1) s
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- Bias-augmented empirical penultimate feature matrix `(1 / √N) [h_{k+1}(θ, X s), 1]` for `BareMLPParam`. -/
def bareMLPAugFeatRaw {k m d C N : ℕ} (σ : ℝ → ℝ) (X : Fin N → Fin d → ℝ)
    (θ : BareMLPParam k m d C) : Matrix (Fin N) (Fin (m + 1)) ℝ :=
  Matrix.of fun s => Fin.snoc (bareMLPHTrace σ θ (X s) (Fin.last (k + 1))) (1 : ℝ)

/-- Deterministic depth-indexed hidden gradient envelope on the `bareMLPHidDist`-ball of radius
`B_hid2` around `θ_1` and readout ball `√(frobSq W_out + vecNormSq b_out) ≤ Λ_W`, using pure `L^2(μ)`
data bound `(1 / N) ∑ s, vecNormSq (X s) ≤ R_X^2` (Design Law 2 — zero per-sample `ℓ_∞` cap). -/
def bareMLPHidGradCap (W : OrderKJetMotherWavelet) (k m : ℕ)
    (G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W : ℝ) : ℝ :=
  let G_st := G_st1 + B_hid2
  let M_δ := (max 1 (W.L_σ * G_st)) ^ (k + 1) * (W.L_σ * Λ_W * Real.sqrt 2)
  let H_sum := ∑ ℓ : Fin (k + 1),
    m2StageHCap W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2) (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 ℓ.val
  M_δ * ((R_X + 1) * (1 + H_sum) + ((k + 1 : ℕ) : ℝ))

lemma bareMLP_empCELoss_eq_empiricalCELoss {k m d C N : ℕ} (σ : ℝ → ℝ)
    (θ : BareMLPParam k m d C) (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) :
    bareMLPEmpCELoss σ θ X y = empiricalCELoss (fun s c => bareMLPLogit σ θ (X s) c) y := by
  unfold bareMLPEmpCELoss bareMLPSampleCELoss infoNCELoss empiricalCELoss empiricalCELossFromProb logitProb
  congr 1; refine Finset.sum_congr rfl fun s _ => ?_
  have hS : 0 < ∑ k : Fin C, Real.exp (bareMLPLogit σ θ (X s) k) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨y s, Finset.mem_univ _⟩
  simp only [div_one]
  rw [Real.log_div (Real.exp_pos _).ne' hS.ne', Real.log_exp]; ring


end
end Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure
