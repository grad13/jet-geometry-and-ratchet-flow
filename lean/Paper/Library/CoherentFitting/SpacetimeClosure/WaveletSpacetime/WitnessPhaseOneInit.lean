module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.WitnessBinaryCoercivity

/-!
# `WaveletSpacetime.WitnessPhaseOneInit`

Explicit Phase-I witness initialization (`witnessBareMLPInit_phase1`) for general `(M2)`
anti-vacuity discharge.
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

lemma witnessBareMLPInit_phase1 (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) (k : ℕ) :
    let X : Fin 2 → Fin 1 → ℝ := fun s _ => if s = 0 then 1 else -1
    let y : Fin 2 → Fin 2 := fun s => s
    ∃ θ_0 : BareMLPParam k 2 1 2,
      let θ_1 := bareMLPCESGDTraj W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0 1
      0 < frobSq θ_0.W₁ ∧
      (1 / 4 : ℝ) < bareMLPEmpCELoss W.σ θ_0 X y ∧
      (∃ Δ_1 : ℝ, 0 < Δ_1 ∧ Δ_1 ≤ Real.sqrt (frobSq (θ_1.W₁ - θ_0.W₁))) ∧
      (∃ μ_act : ℝ, 0 < μ_act ∧ ∀ v : Fin 2 → ℝ, μ_act * (v ⬝ᵥ v) ≤
        (((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
          ((1 / Real.sqrt (2 : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1))ᵀ *ᵥ v) ⬝ᵥ
        (((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
          ((1 / Real.sqrt (2 : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1))ᵀ *ᵥ v)) := by
  intro X y
  obtain ⟨hΔ_pos, hw_pos, hr_act_pos, _, hgap, _, hball⟩ := m2ActiveCenter_spec W hz_star
  set z_2 := m2ActiveCenter W hz_star
  set w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
  set r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
  set s_0 := (W.σ (z_2 + W.h) + W.σ (z_2 - W.h)) / 2
  set Δ_0 := (W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) / 2
  have hΔ0_pos : 0 < Δ_0 := lt_of_lt_of_le hΔ_pos hgap
  set w_small := 1 / (2 * W.L_σ)
  have hws_pos : 0 < w_small := by dsimp [w_small]; have := W.hL_pos; positivity
  set δ_out := 1 / (4 * (|W.σ z_2| + W.L_σ * r_act + 1))
  have hδout_pos : 0 < δ_out := by dsimp [δ_out]; have := W.hL_pos; positivity
  let θ_0 : BareMLPParam k 2 1 2 :=
    { W₁ := Matrix.of fun i _ => if i = 0 then W.h else r_act
      b₁ := fun _ => z_2
      W_hid := fun _ => Matrix.of fun i j =>
        if i = 0 ∧ j = 0 then W.h / Δ_0 else if i = 1 ∧ j = 1 then w_small else 0
      b_hid := fun _ i => if i = 0 then z_2 - (W.h / Δ_0) * s_0 else z_2 - w_small * W.σ z_2
      W_out := Matrix.of fun c j => if j = 1 then (if c = 0 then δ_out else -δ_out) else 0
      b_out := 0 }
  let θ_1 := bareMLPCESGDTraj W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0 1
  -- (A) Explicit strictly positive `W₁` (`0 < frobSq θ_0.W₁`)
  have hW1_pos : 0 < frobSq θ_0.W₁ := by
    unfold frobSq; rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, θ_0, Matrix.of_apply, ↓reduceIte, one_ne_zero]
    have := W.hh_pos; positivity
  -- (B) Exact forward trace of `θ_0`: Neuron 0 sits at `z_2 ± W.h`; Neuron 1 stays in `[z_2 - r_act, z_2 + r_act]`
  have hfwd0 : ∀ ℓ : Fin (k + 2),
      bareMLPZTrace W.σ θ_0 (X 0) ℓ 0 = z_2 + W.h ∧
      bareMLPZTrace W.σ θ_0 (X 1) ℓ 0 = z_2 - W.h ∧
      |bareMLPZTrace W.σ θ_0 (X 0) ℓ 1 - z_2| ≤ r_act ∧
      |bareMLPZTrace W.σ θ_0 (X 1) ℓ 1 - z_2| ≤ r_act := by
    refine Fin.induction ?_ fun j ih => ?_
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [bareMLPZTrace_zero, Matrix.mulVec, dotProduct, θ_0, X]; ring
      · simp [bareMLPZTrace_zero, Matrix.mulVec, dotProduct, θ_0, X]; ring
      · simp [bareMLPZTrace_zero, Matrix.mulVec, dotProduct, θ_0, X, abs_of_pos hr_act_pos]
      · simp [bareMLPZTrace_zero, Matrix.mulVec, dotProduct, θ_0, X, abs_of_pos hr_act_pos]
    · obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      have hh0 : bareMLPHTrace W.σ θ_0 (X 0) j.castSucc 0 = s_0 + Δ_0 := by
        unfold bareMLPHTrace; rw [ih0]; dsimp [s_0, Δ_0]; ring
      have hh1 : bareMLPHTrace W.σ θ_0 (X 1) j.castSucc 0 = s_0 - Δ_0 := by
        unfold bareMLPHTrace; rw [ih1]; dsimp [s_0, Δ_0]; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [bareMLPZTrace_succ]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, θ_0, Matrix.of_apply,
          ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one, and_self, and_false, false_and, zero_mul, add_zero]
        rw [hh0]; field_simp [hΔ0_pos.ne']; ring
      · rw [bareMLPZTrace_succ]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, θ_0, Matrix.of_apply,
          ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one, and_self, and_false, false_and, zero_mul, add_zero]
        rw [hh1]; field_simp [hΔ0_pos.ne']; ring
      · rw [bareMLPZTrace_succ]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, θ_0, Matrix.of_apply,
          Fin.isValue, one_ne_zero, zero_ne_one, false_and, and_false, ↓reduceIte, zero_mul, zero_add, and_self]
        rw [show w_small * bareMLPHTrace W.σ θ_0 (X 0) j.castSucc 1 + (z_2 - w_small * W.σ z_2) - z_2 =
          w_small * (W.σ (bareMLPZTrace W.σ θ_0 (X 0) j.castSucc 1) - W.σ z_2) by unfold bareMLPHTrace; ring]
        rw [abs_mul, abs_of_pos hws_pos]
        have hlip := W.hσ_lip (bareMLPZTrace W.σ θ_0 (X 0) j.castSucc 1) z_2
        have h1 : w_small * (W.L_σ * r_act) = r_act / 2 := by
          dsimp [w_small]; field_simp [W.hL_pos.ne']
        nlinarith [mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left ih2 W.hL_pos.le)) hws_pos.le]
      · rw [bareMLPZTrace_succ]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, θ_0, Matrix.of_apply,
          Fin.isValue, one_ne_zero, zero_ne_one, false_and, and_false, ↓reduceIte, zero_mul, zero_add, and_self]
        rw [show w_small * bareMLPHTrace W.σ θ_0 (X 1) j.castSucc 1 + (z_2 - w_small * W.σ z_2) - z_2 =
          w_small * (W.σ (bareMLPZTrace W.σ θ_0 (X 1) j.castSucc 1) - W.σ z_2) by unfold bareMLPHTrace; ring]
        rw [abs_mul, abs_of_pos hws_pos]
        have hlip := W.hσ_lip (bareMLPZTrace W.σ θ_0 (X 1) j.castSucc 1) z_2
        have h1 : w_small * (W.L_σ * r_act) = r_act / 2 := by
          dsimp [w_small]; field_simp [W.hL_pos.ne']
        nlinarith [mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left ih3 W.hL_pos.le)) hws_pos.le]
  -- (C) Initial logits `± u_s` with `|u_s| ≤ 1 / 4`, hence strictly un-converged loss `1 / 4 < L(θ_0)`
  have hlogit0 : ∀ s : Fin 2,
      let u := δ_out * bareMLPHTrace W.σ θ_0 (X s) (Fin.last (k + 1)) 1
      bareMLPLogit W.σ θ_0 (X s) 0 = u ∧
      bareMLPLogit W.σ θ_0 (X s) 1 = -u ∧
      |u| ≤ 1 / 4 := fun s => by
    dsimp only
    have h0 : bareMLPLogit W.σ θ_0 (X s) 0 = δ_out * bareMLPHTrace W.σ θ_0 (X s) (Fin.last (k + 1)) 1 := by
      simp [bareMLPLogit, Matrix.mulVec, dotProduct, θ_0]
    have h1 : bareMLPLogit W.σ θ_0 (X s) 1 = -(δ_out * bareMLPHTrace W.σ θ_0 (X s) (Fin.last (k + 1)) 1) := by
      simp [bareMLPLogit, Matrix.mulVec, dotProduct, θ_0]
    have hz_bd : |bareMLPZTrace W.σ θ_0 (X s) (Fin.last (k + 1)) 1 - z_2| ≤ r_act := by
      fin_cases s
      · exact (hfwd0 (Fin.last (k + 1))).2.2.1
      · exact (hfwd0 (Fin.last (k + 1))).2.2.2
    have hh_bd : |bareMLPHTrace W.σ θ_0 (X s) (Fin.last (k + 1)) 1| ≤ |W.σ z_2| + W.L_σ * r_act := by
      unfold bareMLPHTrace
      have hlip := W.hσ_lip (bareMLPZTrace W.σ θ_0 (X s) (Fin.last (k + 1)) 1) z_2
      have htri := abs_add_le (W.σ (bareMLPZTrace W.σ θ_0 (X s) (Fin.last (k + 1)) 1) - W.σ z_2) (W.σ z_2)
      rw [sub_add_cancel] at htri
      nlinarith [mul_le_mul_of_nonneg_left hz_bd W.hL_pos.le]
    have hu_bd : |δ_out * bareMLPHTrace W.σ θ_0 (X s) (Fin.last (k + 1)) 1| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hδout_pos]
      have hden : (0 : ℝ) < 4 * (|W.σ z_2| + W.L_σ * r_act + 1) := by have := W.hL_pos; positivity
      dsimp only [δ_out]
      rw [one_div, inv_mul_le_iff₀ hden]
      linarith
    exact ⟨h0, h1, hu_bd⟩
  have hloss0_gt : (1 / 4 : ℝ) < bareMLPEmpCELoss W.σ θ_0 X y := by
    have hsample_gt : ∀ s : Fin 2, (1 / 4 : ℝ) < bareMLPSampleCELoss W.σ θ_0 (X s) (y s) := fun s => by
      fin_cases s
      · change (1 / 4 : ℝ) < bareMLPSampleCELoss W.σ θ_0 (X 0) (y 0)
        obtain ⟨hl0, hl1, hu⟩ := hlogit0 0
        set u := δ_out * bareMLPHTrace W.σ θ_0 (X 0) (Fin.last (k + 1)) 1
        have h2u : |2 * u| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith
        unfold bareMLPSampleCELoss infoNCELoss
        rw [Fin.sum_univ_two]; simp only [div_one, y]; rw [hl0, hl1]
        have hrew : Real.log (Real.exp u + Real.exp (-u)) - u = Real.log (1 + Real.exp (-2 * u)) := by
          have hfac : Real.exp u + Real.exp (-u) = Real.exp u * (1 + Real.exp (-2 * u)) := by
            rw [mul_add, mul_one, ← Real.exp_add, show u + -2 * u = -u by ring]
          rw [hfac, Real.log_mul (Real.exp_pos _).ne' (by linarith [Real.exp_pos (-2 * u)]), Real.log_exp]; ring
        rw [hrew]
        have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-2 * u) := by
          have hle := (abs_le.mp h2u).2
          linarith [Real.add_one_le_exp (-2 * u)]
        exact WaveletSpacetimeClosure.quarter_lt_log_three_halves.trans_le (Real.log_le_log (by norm_num) (by linarith))
      · change (1 / 4 : ℝ) < bareMLPSampleCELoss W.σ θ_0 (X 1) (y 1)
        obtain ⟨hl0, hl1, hu⟩ := hlogit0 1
        set u := δ_out * bareMLPHTrace W.σ θ_0 (X 1) (Fin.last (k + 1)) 1
        have h2u : |2 * u| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith
        unfold bareMLPSampleCELoss infoNCELoss
        rw [Fin.sum_univ_two]; simp only [div_one, y]; rw [hl0, hl1]
        have hrew : Real.log (Real.exp u + Real.exp (-u)) - -u = Real.log (1 + Real.exp (2 * u)) := by
          have hfac : Real.exp u + Real.exp (-u) = Real.exp (-u) * (1 + Real.exp (2 * u)) := by
            rw [mul_add, mul_one, ← Real.exp_add, show -u + 2 * u = u by ring, add_comm]
          rw [hfac, Real.log_mul (Real.exp_pos _).ne' (by linarith [Real.exp_pos (2 * u)]), Real.log_exp]; ring
        rw [hrew]
        have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (2 * u) := by
          have hle := (abs_le.mp h2u).1
          linarith [Real.add_one_le_exp (2 * u)]
        exact WaveletSpacetimeClosure.quarter_lt_log_three_halves.trans_le (Real.log_le_log (by norm_num) (by linarith))
    unfold bareMLPEmpCELoss; rw [Fin.sum_univ_two]
    have h0 := hsample_gt 0; have h1 := hsample_gt 1
    norm_num at *; linarith
  -- (D) Exact backward trace of `θ_0`: Neuron 0 has `δ = 0`; Neuron 1 has strictly signed `δ`!
  have hback0 : ∀ r : Fin (k + 2),
      bareMLPDeltaTrace W θ_0 (X 0) (y 0) r.rev 0 = 0 ∧
      bareMLPDeltaTrace W θ_0 (X 1) (y 1) r.rev 0 = 0 ∧
      bareMLPDeltaTrace W θ_0 (X 0) (y 0) r.rev 1 ≤ -((1 / 2 : ℝ) * δ_out * w_small ^ r.val * w_min ^ (r.val + 1)) ∧
      (1 / 2 : ℝ) * δ_out * w_small ^ r.val * w_min ^ (r.val + 1) ≤ bareMLPDeltaTrace W θ_0 (X 1) (y 1) r.rev 1 := by
    refine Fin.induction ?_ fun r ih => ?_
    · rw [Fin.rev_zero, Fin.val_zero, pow_zero, mul_one, zero_add, pow_one,
        bareMLPDeltaTrace_last, bareMLPDeltaTrace_last]
      have hsec0 : w_min ≤ symSecant W.σ W.h (bareMLPZTrace W.σ θ_0 (X 0) (Fin.last (k + 1)) 1) :=
        hball _ (hfwd0 (Fin.last (k + 1))).2.2.1
      have hsec1 : w_min ≤ symSecant W.σ W.h (bareMLPZTrace W.σ θ_0 (X 1) (Fin.last (k + 1)) 1) :=
        hball _ (hfwd0 (Fin.last (k + 1))).2.2.2
      obtain ⟨hl00, hl01, hu0⟩ := hlogit0 0
      obtain ⟨hl10, hl11, hu1⟩ := hlogit0 1
      set u0 := δ_out * bareMLPHTrace W.σ θ_0 (X 0) (Fin.last (k + 1)) 1
      set u1 := δ_out * bareMLPHTrace W.σ θ_0 (X 1) (Fin.last (k + 1)) 1
      have hprob0 : 1 - infoNCEProb 1 (bareMLPLogit W.σ θ_0 (X 0)) 0 = logisticResidual (2 * u0) := by
        unfold infoNCEProb logisticResidual; rw [Fin.sum_univ_two]; simp only [div_one, hl00, hl01]
        have hpos : 0 < Real.exp u0 + Real.exp (-u0) := by positivity
        have hpos2 : 0 < 1 + Real.exp (2 * u0) := by positivity
        rw [one_sub_div hpos.ne', eq_div_iff hpos2.ne', div_mul_eq_mul_div, div_eq_iff hpos.ne']
        have heq : Real.exp (-u0) * Real.exp (2 * u0) = Real.exp u0 := by rw [← Real.exp_add]; congr 1; ring
        linarith
      have hprob1 : 1 - infoNCEProb 1 (bareMLPLogit W.σ θ_0 (X 1)) 1 = logisticResidual (-2 * u1) := by
        unfold infoNCEProb logisticResidual; rw [Fin.sum_univ_two]; simp only [div_one, hl10, hl11]
        have hpos : 0 < Real.exp u1 + Real.exp (-u1) := by positivity
        have hpos2 : 0 < 1 + Real.exp (-2 * u1) := by positivity
        rw [one_sub_div hpos.ne', eq_div_iff hpos2.ne', div_mul_eq_mul_div, div_eq_iff hpos.ne']
        have heq : Real.exp u1 * Real.exp (-2 * u1) = Real.exp (-u1) := by rw [← Real.exp_add]; congr 1; ring
        linarith
      have hq0_ge : (1 / 4 : ℝ) ≤ 1 - infoNCEProb 1 (bareMLPLogit W.σ θ_0 (X 0)) 0 := by
        rw [hprob0]; exact abs_le_one_imp_logisticResidual_ge_quarter (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith)
      have hq1_ge : (1 / 4 : ℝ) ≤ 1 - infoNCEProb 1 (bareMLPLogit W.σ θ_0 (X 1)) 1 := by
        rw [hprob1]
        exact abs_le_one_imp_logisticResidual_ge_quarter (by rw [abs_mul, abs_neg, abs_of_pos zero_lt_two]; linarith)
      have hW0_0 : ((θ_0.W_out)ᵀ *ᵥ bareMLPLogitGrad W.σ θ_0 (X 0) (y 0)) 0 = 0 := by
        simp [Matrix.mulVec, dotProduct, θ_0]
      have hW1_0 : ((θ_0.W_out)ᵀ *ᵥ bareMLPLogitGrad W.σ θ_0 (X 1) (y 1)) 0 = 0 := by
        simp [Matrix.mulVec, dotProduct, θ_0]
      have hWt0 : (θ_0.W_out)ᵀ 1 0 = δ_out := by simp [θ_0]
      have hWt1 : (θ_0.W_out)ᵀ 1 1 = -δ_out := by simp [θ_0]
      have hW0_1 : ((θ_0.W_out)ᵀ *ᵥ bareMLPLogitGrad W.σ θ_0 (X 0) (y 0)) 1 =
          -2 * δ_out * (1 - infoNCEProb 1 (bareMLPLogit W.σ θ_0 (X 0)) 0) := by
        have hsum := (infoNCEProb_bounds_unit (bareMLPLogit W.σ θ_0 (X 0)) 0).2.1
        rw [Fin.sum_univ_two] at hsum
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hWt0, hWt1]
        simp only [bareMLPLogitGrad, infoNCEGrad, y, ↓reduceIte, one_ne_zero, one_div, inv_one, one_mul]
        have hp1 : infoNCEProb 1 (bareMLPLogit W.σ θ_0 (X 0)) 1 =
            1 - infoNCEProb 1 (bareMLPLogit W.σ θ_0 (X 0)) 0 := by linarith
        rw [hp1]; ring
      have hW1_1 : ((θ_0.W_out)ᵀ *ᵥ bareMLPLogitGrad W.σ θ_0 (X 1) (y 1)) 1 =
          2 * δ_out * (1 - infoNCEProb 1 (bareMLPLogit W.σ θ_0 (X 1)) 1) := by
        have hsum := (infoNCEProb_bounds_unit (bareMLPLogit W.σ θ_0 (X 1)) 1).2.1
        rw [Fin.sum_univ_two] at hsum
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hWt0, hWt1]
        simp only [bareMLPLogitGrad, infoNCEGrad, y, ↓reduceIte, zero_ne_one, one_div, inv_one, one_mul]
        have hp0 : infoNCEProb 1 (bareMLPLogit W.σ θ_0 (X 1)) 0 =
            1 - infoNCEProb 1 (bareMLPLogit W.σ θ_0 (X 1)) 1 := by linarith
        rw [hp0]; ring
      refine ⟨by dsimp only; rw [hW0_0, mul_zero], by dsimp only; rw [hW1_0, mul_zero], ?_, ?_⟩
      · dsimp only; rw [hW0_1]
        have h1 : (1 / 2 : ℝ) * δ_out ≤ 2 * δ_out * (1 - infoNCEProb 1 (bareMLPLogit W.σ θ_0 (X 0)) 0) := by
          nlinarith [hq0_ge, hδout_pos]
        have h2 : w_min * ((1 / 2 : ℝ) * δ_out) ≤
            symSecant W.σ W.h (bareMLPZTrace W.σ θ_0 (X 0) (Fin.last (k + 1)) 1) *
              (2 * δ_out * (1 - infoNCEProb 1 (bareMLPLogit W.σ θ_0 (X 0)) 0)) :=
          mul_le_mul hsec0 h1 (by positivity) (W.symSecant_regularity _ 0).1.1
        linarith
      · dsimp only; rw [hW1_1]
        have h1 : (1 / 2 : ℝ) * δ_out ≤ 2 * δ_out * (1 - infoNCEProb 1 (bareMLPLogit W.σ θ_0 (X 1)) 1) := by
          nlinarith [hq1_ge, hδout_pos]
        have h2 : w_min * ((1 / 2 : ℝ) * δ_out) ≤
            symSecant W.σ W.h (bareMLPZTrace W.σ θ_0 (X 1) (Fin.last (k + 1)) 1) *
              (2 * δ_out * (1 - infoNCEProb 1 (bareMLPLogit W.σ θ_0 (X 1)) 1)) :=
          mul_le_mul hsec1 h1 (by positivity) (W.symSecant_regularity _ 0).1.1
        linarith
    · obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      rw [Fin.rev_castSucc] at ih0 ih1 ih2 ih3
      rw [Fin.val_castSucc] at ih2 ih3
      rw [Fin.rev_succ, Fin.val_succ, bareMLPDeltaTrace_castSucc, bareMLPDeltaTrace_castSucc]
      have hsec0 : w_min ≤ symSecant W.σ W.h (bareMLPZTrace W.σ θ_0 (X 0) r.rev.castSucc 1) :=
        hball _ (hfwd0 r.rev.castSucc).2.2.1
      have hsec1 : w_min ≤ symSecant W.σ W.h (bareMLPZTrace W.σ θ_0 (X 1) r.rev.castSucc 1) :=
        hball _ (hfwd0 r.rev.castSucc).2.2.2
      have hM0_0 : ((θ_0.W_hid r.rev)ᵀ *ᵥ bareMLPDeltaTrace W θ_0 (X 0) (y 0) r.rev.succ) 0 = 0 := by
        simp [Matrix.mulVec, dotProduct, θ_0, ih0]
      have hM1_0 : ((θ_0.W_hid r.rev)ᵀ *ᵥ bareMLPDeltaTrace W θ_0 (X 1) (y 1) r.rev.succ) 0 = 0 := by
        simp [Matrix.mulVec, dotProduct, θ_0, ih1]
      have hM0_1 : ((θ_0.W_hid r.rev)ᵀ *ᵥ bareMLPDeltaTrace W θ_0 (X 0) (y 0) r.rev.succ) 1 =
          w_small * bareMLPDeltaTrace W θ_0 (X 0) (y 0) r.rev.succ 1 := by
        simp [Matrix.mulVec, dotProduct, θ_0]
      have hM1_1 : ((θ_0.W_hid r.rev)ᵀ *ᵥ bareMLPDeltaTrace W θ_0 (X 1) (y 1) r.rev.succ) 1 =
          w_small * bareMLPDeltaTrace W θ_0 (X 1) (y 1) r.rev.succ 1 := by
        simp [Matrix.mulVec, dotProduct, θ_0]
      refine ⟨by dsimp only; rw [hM0_0, mul_zero], by dsimp only; rw [hM1_0, mul_zero], ?_, ?_⟩
      · dsimp only; rw [hM0_1]
        have hle1 : w_small * bareMLPDeltaTrace W θ_0 (X 0) (y 0) r.rev.succ 1 ≤
            -((1 / 2 : ℝ) * δ_out * w_small ^ (r.val + 1) * w_min ^ (r.val + 1)) := by
          have hm := mul_le_mul_of_nonneg_left ih2 hws_pos.le
          exact hm.trans_eq (by rw [pow_succ]; ring)
        have hpos_m : 0 ≤ (1 / 2 : ℝ) * δ_out * w_small ^ (r.val + 1) * w_min ^ (r.val + 1) := by positivity
        calc symSecant W.σ W.h (bareMLPZTrace W.σ θ_0 (X 0) r.rev.castSucc 1) *
              (w_small * bareMLPDeltaTrace W θ_0 (X 0) (y 0) r.rev.succ 1)
            ≤ symSecant W.σ W.h (bareMLPZTrace W.σ θ_0 (X 0) r.rev.castSucc 1) *
                (-((1 / 2 : ℝ) * δ_out * w_small ^ (r.val + 1) * w_min ^ (r.val + 1))) :=
              mul_le_mul_of_nonneg_left hle1 (W.symSecant_regularity _ 0).1.1
          _ ≤ w_min * (-((1 / 2 : ℝ) * δ_out * w_small ^ (r.val + 1) * w_min ^ (r.val + 1))) := by nlinarith
          _ = -((1 / 2 : ℝ) * δ_out * w_small ^ (r.val + 1) * w_min ^ (r.val + 1 + 1)) := by rw [pow_succ]; ring
      · dsimp only; rw [hM1_1]
        have hle1 : (1 / 2 : ℝ) * δ_out * w_small ^ (r.val + 1) * w_min ^ (r.val + 1) ≤
            w_small * bareMLPDeltaTrace W θ_0 (X 1) (y 1) r.rev.succ 1 := by
          have hm := mul_le_mul_of_nonneg_left ih3 hws_pos.le
          exact (by rw [pow_succ]; ring : _ = _).trans_le hm
        have hpos_m : 0 ≤ (1 / 2 : ℝ) * δ_out * w_small ^ (r.val + 1) * w_min ^ (r.val + 1) := by positivity
        calc (1 / 2 : ℝ) * δ_out * w_small ^ (r.val + 1) * w_min ^ (r.val + 1 + 1)
            = w_min * ((1 / 2 : ℝ) * δ_out * w_small ^ (r.val + 1) * w_min ^ (r.val + 1)) := by rw [pow_succ]; ring
          _ ≤ symSecant W.σ W.h (bareMLPZTrace W.σ θ_0 (X 1) r.rev.castSucc 1) *
                (w_small * bareMLPDeltaTrace W θ_0 (X 1) (y 1) r.rev.succ 1) :=
              mul_le_mul hsec1 hle1 hpos_m (W.symSecant_regularity _ 0).1.1
  have hδ0_zero : ∀ ℓ : Fin (k + 2), ∀ s : Fin 2, bareMLPDeltaTrace W θ_0 (X s) (y s) ℓ 0 = 0 := fun ℓ s => by
    have hb := hback0 ℓ.rev
    rw [Fin.rev_rev] at hb
    fin_cases s
    · exact hb.1
    · exact hb.2.1
  let Δ_1 : ℝ := (1 / 2 : ℝ) * δ_out * w_small ^ (k + 1) * w_min ^ (k + 2)
  have hΔ1_pos : 0 < Δ_1 := by dsimp [Δ_1]; positivity
  have hPhase1_disp : Δ_1 ≤ Real.sqrt (frobSq (θ_1.W₁ - θ_0.W₁)) := by
    have hb_last := hback0 (Fin.last (k + 1))
    rw [Fin.rev_last, Fin.val_last] at hb_last
    have hdiff10 : Δ_1 ≤ (θ_1.W₁ - θ_0.W₁) 1 0 := by
      change Δ_1 ≤ (bareMLPCESGDStep W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0).W₁ 1 0 - θ_0.W₁ 1 0
      simp only [bareMLPCESGDStep, Matrix.of_apply, Fin.sum_univ_two]
      have hX0 : X 0 0 = 1 := rfl
      have hX1 : X 1 0 = -1 := rfl
      rw [hX0, hX1]
      have hb0 : bareMLPDeltaTrace W θ_0 (X 0) (y 0) 0 1 ≤ -Δ_1 := hb_last.2.2.1
      have hb1 : Δ_1 ≤ bareMLPDeltaTrace W θ_0 (X 1) (y 1) 0 1 := hb_last.2.2.2
      norm_num; linarith
    have hsq : Δ_1 ^ 2 ≤ frobSq (θ_1.W₁ - θ_0.W₁) := by
      unfold frobSq; rw [Fin.sum_univ_two]; simp only [Fin.sum_univ_one]
      have h1 := pow_le_pow_left₀ hΔ1_pos.le hdiff10 2
      linarith [sq_nonneg ((θ_1.W₁ - θ_0.W₁) 0 0)]
    exact (Real.sqrt_sq hΔ1_pos.le).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hθ1_n0 : θ_1.W₁ 0 0 = W.h ∧ θ_1.b₁ 0 = z_2 ∧
      (∀ ℓ : Fin (k + 1), θ_1.W_hid ℓ 0 0 = W.h / Δ_0 ∧ θ_1.W_hid ℓ 0 1 = 0 ∧
        θ_1.b_hid ℓ 0 = z_2 - (W.h / Δ_0) * s_0) := by
    refine ⟨?_, ?_, fun ℓ => ⟨?_, ?_, ?_⟩⟩
    · change (bareMLPCESGDStep W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0).W₁ 0 0 = W.h
      simp [bareMLPCESGDStep, Fin.sum_univ_two, hδ0_zero, θ_0]
    · change (bareMLPCESGDStep W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0).b₁ 0 = z_2
      simp [bareMLPCESGDStep, Fin.sum_univ_two, hδ0_zero, θ_0]
    · change (bareMLPCESGDStep W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0).W_hid ℓ 0 0 = W.h / Δ_0
      simp [bareMLPCESGDStep, Fin.sum_univ_two, hδ0_zero, θ_0]
    · change (bareMLPCESGDStep W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0).W_hid ℓ 0 1 = 0
      simp [bareMLPCESGDStep, Fin.sum_univ_two, hδ0_zero, θ_0]
    · change (bareMLPCESGDStep W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0).b_hid ℓ 0 = z_2 - (W.h / Δ_0) * s_0
      simp [bareMLPCESGDStep, Fin.sum_univ_two, hδ0_zero, θ_0]
  have hfwd1_n0 : ∀ ℓ : Fin (k + 2),
      bareMLPZTrace W.σ θ_1 (X 0) ℓ 0 = z_2 + W.h ∧
      bareMLPZTrace W.σ θ_1 (X 1) ℓ 0 = z_2 - W.h := by
    refine Fin.induction ?_ fun j ih => ?_
    · refine ⟨?_, ?_⟩
      · simp [bareMLPZTrace_zero, Matrix.mulVec, dotProduct, hθ1_n0.1, hθ1_n0.2.1, X]; ring
      · simp [bareMLPZTrace_zero, Matrix.mulVec, dotProduct, hθ1_n0.1, hθ1_n0.2.1, X]; ring
    · obtain ⟨ih0, ih1⟩ := ih
      obtain ⟨hW00, hW01, hb0⟩ := hθ1_n0.2.2 j
      have hh0 : bareMLPHTrace W.σ θ_1 (X 0) j.castSucc 0 = s_0 + Δ_0 := by
        unfold bareMLPHTrace; rw [ih0]; dsimp [s_0, Δ_0]; ring
      have hh1 : bareMLPHTrace W.σ θ_1 (X 1) j.castSucc 0 = s_0 - Δ_0 := by
        unfold bareMLPHTrace; rw [ih1]; dsimp [s_0, Δ_0]; ring
      refine ⟨?_, ?_⟩
      · rw [bareMLPZTrace_succ]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hW00, hW01, hb0, zero_mul, add_zero]
        rw [hh0]; field_simp [hΔ0_pos.ne']; ring
      · rw [bareMLPZTrace_succ]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hW00, hW01, hb0, zero_mul, add_zero]
        rw [hh1]; field_simp [hΔ0_pos.ne']; ring
  let h_p := bareMLPHTrace W.σ θ_1 (X 0) (Fin.last (k + 1))
  let h_n := bareMLPHTrace W.σ θ_1 (X 1) (Fin.last (k + 1))
  have hcon1_pos : 0 < vecNormSq (h_p - h_n) := by
    unfold vecNormSq; rw [Fin.sum_univ_two]
    have h0 : (h_p - h_n) 0 = 2 * Δ_0 := by
      simp only [Pi.sub_apply, h_p, h_n, bareMLPHTrace, (hfwd1_n0 (Fin.last (k + 1))).1,
        (hfwd1_n0 (Fin.last (k + 1))).2]
      dsimp [Δ_0]; ring
    rw [h0]
    have hsq_pos : 0 < (2 * Δ_0) ^ 2 := by positivity
    linarith [sq_nonneg ((h_p - h_n) 1)]
  let μ_raw : ℝ := min (vecNormSq (h_p - h_n) / (2 * (2 + vecNormSq (h_p + h_n)))) (3 / 2 : ℝ)
  let μ_act : ℝ := μ_raw / 2
  have hμ_raw_pos : 0 < μ_raw :=
    lt_min (div_pos hcon1_pos (by linarith [vecNormSq_nonneg (h_p + h_n)])) (by norm_num)
  have hμ_act_pos : 0 < μ_act := by dsimp [μ_act]; linarith
  have hCoerc1 : ∀ v : Fin 2 → ℝ, μ_act * (v ⬝ᵥ v) ≤
      (((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        ((1 / Real.sqrt (2 : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1))ᵀ *ᵥ v) ⬝ᵥ
      (((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        ((1 / Real.sqrt (2 : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1))ᵀ *ᵥ v) := fun v => by
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.transpose_smul, Matrix.smul_mulVec,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hsq2 : (1 / Real.sqrt (2 : ℝ)) * (1 / Real.sqrt (2 : ℝ)) = 1 / 2 := by
      rw [one_div, ← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
    rw [← mul_assoc, hsq2]
    have hH_eq : bareMLPAugFeatRaw W.σ X θ_1 = Matrix.of fun i : Fin 2 => Fin.snoc (if i = 0 then h_p else h_n) (1 : ℝ) := by
      ext i j; fin_cases i <;> simp [bareMLPAugFeatRaw, h_p, h_n]
    rw [hH_eq]
    have hbc := WaveletSpacetimeClosure.bareMLP_aug_binary_coercivity h_p h_n v
    dsimp only [μ_act]
    linarith [mul_le_mul_of_nonneg_left hbc (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact ⟨θ_0, hW1_pos, hloss0_gt, ⟨Δ_1, hΔ1_pos, hPhase1_disp⟩, ⟨μ_act, hμ_act_pos, hCoerc1⟩⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure
