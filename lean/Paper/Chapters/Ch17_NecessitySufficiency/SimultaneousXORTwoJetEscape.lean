module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.PillarNecessity.SimultaneousXORTwoJetEscape
public import Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity
public import Paper.Chapters.AppA_SupportingLemmas.BaseSimplicityMinibatch

/-!
# Chapter 14 (Part 2): Simultaneous Two-Layer `(M2)` XOR Two-Jet Escape

Monograph theorem establishing simultaneous two-layer `(M2)` CE-SGD escape from the
lazy NTK parity barrier on XOR.
-/

@[expose] public section

namespace Paper.Chapters.Ch17_NecessitySufficiency.SimultaneousXORTwoJetEscape
open Paper.Definition.VanillaModels.TwoLayerM2Model
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze
open Paper.Library.CoherentFitting.PillarNecessity.OverlappingTwoLayerArrival
open Paper.Library.CoherentFitting.PillarNecessity.XORSimultaneousStep
open Paper.Library.CoherentFitting.PillarNecessity.SimultaneousXORTwoJetEscape

noncomputable section
set_option autoImplicit false

private lemma xor_escape_step_invariant (W : OrderKJetMotherWavelet)
    {z_2 δ_0 κ_2 w_min V_goal V_slope V_cap c_lr η : ℝ}
    (hδ_pos : 0 < δ_0) (hκ2_pos : 0 < κ_2) (hjet2 : κ_2 ≤ |jet2 W.σ W.h z_2|)
    (hr_eq : xorActRadius W = κ_2 / (4 * W.L_σ)) (hr_pos : 0 < xorActRadius W)
    (hr_le_half : xorActRadius W ≤ W.h / 2)
    (hw_eq : w_min = κ_2 / (4 * W.h)) (hw_pos : 0 < w_min)
    (hVg_pos : 0 < V_goal) (hVs_eq : V_slope = W.L_σ * W.h / (2 * δ_0 * w_min)) (hVs_pos : 0 < V_slope)
    (hVc_eq : V_cap = max δ_0 (2 * V_goal) + V_slope * (W.h / 2)) (hVc_pos : 0 < V_cap)
    (hclr_eq : c_lr = (κ_2 * xorActRadius W) / (32 * W.L_σ * V_cap ^ 2)) (hclr_pos : 0 < c_lr)
    (hη0 : 0 < η) (hη1 : η ≤ xorActRadius W / (8 * V_cap * W.L_σ))
    (hη2 : η ≤ xorActRadius W / (8 * c_lr * V_cap * W.L_σ))
    (hη3 : η ≤ V_goal / (W.L_σ * W.h)) :
    let r_act := xorActRadius W
    let seq := xorSeqUVB W z_2 δ_0 c_lr η
    let u_s : ℕ → ℝ := fun t => (seq t).1
    let v_s : ℕ → ℝ := fun t => (seq t).2.1
    let Goal : ℕ → Prop := fun t => W.h - r_act ≤ 2 * u_s t ∧ 2 * u_s t ≤ W.h ∧ V_goal ≤ v_s t
    let Inv : ℕ → Prop := fun t =>
      0 ≤ u_s t ∧ 2 * u_s t ≤ W.h ∧ δ_0 ≤ v_s t ∧
        v_s t - V_slope * u_s t ≤ max δ_0 (2 * V_goal) ∧
        2 * u_s t ≤ (W.h - r_act / 4) + (r_act / (4 * V_cap)) * v_s t
    let q1_min := logisticResidual (V_cap * W.L_σ * W.h)
    let q2_min := logisticResidual (V_goal * W.L_σ * W.h)
    let δ_psi := min (4 * η * q1_min * δ_0 * w_min) ((η / 4) * q2_min * (κ_2 / 2))
    let Psi : ℕ → ℝ := fun t => 2 * u_s t + (1 + r_act / (4 * V_cap)) * v_s t
    ∀ t : ℕ, Inv t → ¬ Goal t →
      Inv (t + 1) ∧ Psi t ≤ W.h + (1 + r_act / (4 * V_cap)) * V_cap ∧ Psi t + δ_psi ≤ Psi (t + 1) := by
  intro r_act seq u_s v_s Goal Inv q1_min q2_min δ_psi Psi t ⟨hu0, huh, hv0, hv_sl, hu_lin⟩ hng
  have hh := W.hh_pos; have hL := W.hL_pos
  set s := xorJetSign W z_2
  have hs_abs : |s| = 1 := by dsimp [s]; unfold xorJetSign; split_ifs <;> norm_num
  have hseq_succ : ∀ k : ℕ, seq (k + 1) = xorStepUVB W z_2 c_lr η (seq k) := fun _ => rfl
  have hq1_pos : 0 < q1_min := (logisticResidual_bounds _).1
  have hq2_pos : 0 < q2_min := (logisticResidual_bounds _).1
  have hv_cap : v_s t ≤ V_cap := by
    have : V_slope * u_s t ≤ V_slope * (W.h / 2) := mul_le_mul_of_nonneg_left (by linarith) hVs_pos.le
    rw [hVc_eq]; linarith
  have hpsi_ub : Psi t ≤ W.h + (1 + r_act / (4 * V_cap)) * V_cap := by
    dsimp [Psi]; linarith [mul_le_mul_of_nonneg_left hv_cap (by positivity : 0 ≤ 1 + r_act / (4 * V_cap))]
  by_cases hbr : (2 * u_s t) ^ 2 < (W.h - r_act / 2) ^ 2
  · have hu_lt : 2 * u_s t < W.h - r_act / 2 := by
      have hpos : 0 < W.h - r_act / 2 := by linarith
      have hsq := sq_lt_sq.mp hbr
      rwa [abs_of_nonneg (by linarith : 0 ≤ 2 * u_s t), abs_of_pos hpos] at hsq
    set qA := logisticResidual (s * v_s t * (W.σ (z_2 + 2 * s * u_s t) - W.σ z_2))
    have hqA_b := logisticResidual_bounds (s * v_s t * (W.σ (z_2 + 2 * s * u_s t) - W.σ z_2))
    have hs_diff_nn : 0 ≤ s * (W.σ (z_2 + 2 * s * u_s t) - W.σ z_2) := by
      dsimp [s]; unfold xorJetSign; split_ifs
      · simp only [one_mul, mul_one]
        exact sub_nonneg.mpr (W.hσ_mono z_2 (z_2 + 2 * u_s t) (by linarith))
      · have hle := W.hσ_mono (z_2 + 2 * (-1) * u_s t) z_2 (by linarith); linarith
    have hs_diff_ub : s * (W.σ (z_2 + 2 * s * u_s t) - W.σ z_2) ≤ W.L_σ * W.h := by
      have hl := W.hσ_lip (z_2 + 2 * s * u_s t) z_2
      rw [add_sub_cancel_left, abs_mul, abs_mul, Nat.abs_ofNat, hs_abs, mul_one, abs_of_nonneg hu0] at hl
      have h1 : |s * (W.σ (z_2 + 2 * s * u_s t) - W.σ z_2)| ≤ W.L_σ * (2 * u_s t) := by
        rw [abs_mul, hs_abs, one_mul]; exact hl.trans_eq (by ring)
      exact ((le_abs_self _).trans h1).trans (mul_le_mul_of_nonneg_left huh hL.le)
    have hqA_lb : q1_min ≤ qA := by
      refine logisticResidual_anti ?_
      have hrew : s * v_s t * (W.σ (z_2 + 2 * s * u_s t) - W.σ z_2) =
          v_s t * (s * (W.σ (z_2 + 2 * s * u_s t) - W.σ z_2)) := by ring
      rw [hrew, show V_cap * W.L_σ * W.h = V_cap * (W.L_σ * W.h) by ring]
      exact mul_le_mul hv_cap hs_diff_ub hs_diff_nn hVc_pos.le
    have hsec_fl : 2 * w_min ≤ symSecant W.σ W.h (z_2 + s * (2 * u_s t)) := by
      have hfl := hjet2.trans (signed_secant_floor_on_h W (by linarith) huh)
      rw [hw_eq, show 2 * (κ_2 / (4 * W.h)) = κ_2 / (2 * W.h) by ring, div_le_iff₀ (by positivity : 0 < 2 * W.h)]
      linarith
    have hsec_ub : symSecant W.σ W.h (z_2 + 2 * s * u_s t) ≤ W.L_σ := (W.symSecant_regularity _ 0).1.2
    have hqA_nn : 0 ≤ qA := hqA_b.1.le
    have hv_nn : 0 ≤ v_s t := hδ_pos.le.trans hv0
    have hu_succ : u_s (t + 1) = u_s t + η * qA * v_s t * symSecant W.σ W.h (z_2 + 2 * s * u_s t) := by
      have hbr' : (2 * (seq t).1) ^ 2 < (W.h - xorActRadius W / 2) ^ 2 := hbr
      simp only [u_s, hseq_succ, xorStepUVB, hbr', ↓reduceIte]; rfl
    have hv_succ : v_s (t + 1) = v_s t + η * qA * s * (W.σ (z_2 + 2 * s * u_s t) - W.σ z_2) := by
      have hbr' : (2 * (seq t).1) ^ 2 < (W.h - xorActRadius W / 2) ^ 2 := hbr
      simp only [v_s, hseq_succ, xorStepUVB, hbr', ↓reduceIte]; rfl
    have hdu_lb : 2 * η * qA * v_s t * w_min ≤ u_s (t + 1) - u_s t := by
      rw [hu_succ, show z_2 + 2 * s * u_s t = z_2 + s * (2 * u_s t) by ring]
      linarith [mul_le_mul_of_nonneg_left hsec_fl (by positivity : 0 ≤ η * qA * v_s t)]
    have hdu_ub : 2 * (u_s (t + 1) - u_s t) ≤ r_act / 4 := by
      rw [hu_succ]
      have h1 : 2 * (η * qA * v_s t * symSecant W.σ W.h (z_2 + 2 * s * u_s t)) ≤ 2 * η * V_cap * W.L_σ := by
        have hm1 := mul_le_mul hv_cap hsec_ub (W.symSecant_regularity _ 0).1.1 hVc_pos.le
        have hm2 := mul_le_mul (mul_le_of_le_one_right hη0.le hqA_b.2.le) hm1
          (mul_nonneg hv_nn (W.symSecant_regularity _ 0).1.1) hη0.le
        linarith
      have h2 := (le_div_iff₀ (by positivity : 0 < 8 * V_cap * W.L_σ)).mp hη1
      linarith
    have hdv_nn : 0 ≤ v_s (t + 1) - v_s t := by
      rw [hv_succ, add_sub_cancel_left, mul_assoc (η * qA)]
      exact mul_nonneg (mul_nonneg hη0.le hqA_nn) hs_diff_nn
    have hdv_sl : v_s (t + 1) - v_s t ≤ V_slope * (u_s (t + 1) - u_s t) := by
      have h1 : v_s (t + 1) - v_s t ≤ η * qA * (W.L_σ * W.h) := by
        rw [hv_succ, add_sub_cancel_left, mul_assoc (η * qA)]
        exact mul_le_mul_of_nonneg_left hs_diff_ub (mul_nonneg hη0.le hqA_nn)
      have h2 : η * qA * (2 * δ_0 * w_min) ≤ u_s (t + 1) - u_s t := by
        have := mul_le_mul_of_nonneg_right hv0 (by positivity : 0 ≤ 2 * η * qA * w_min)
        linarith
      rw [hVs_eq, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * δ_0 * w_min)]
      have hm1 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * δ_0 * w_min)
      have hm2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hL.le hh.le)
      linarith
    have hu1_ub : 2 * u_s (t + 1) ≤ W.h - r_act / 4 := by linarith
    have hv1_nn : 0 ≤ v_s (t + 1) := by linarith [hδ_pos]
    refine ⟨⟨by linarith [(by positivity : 0 ≤ 2 * η * qA * v_s t * w_min)],
      by linarith, by linarith, by linarith,
      by linarith [mul_nonneg (by positivity : 0 ≤ r_act / (4 * V_cap)) hv1_nn]⟩, hpsi_ub, ?_⟩
    have h2u_lb : 4 * η * q1_min * δ_0 * w_min ≤ 2 * (u_s (t + 1) - u_s t) := by
      have hm := mul_le_mul hqA_lb hv0 hδ_pos.le hqA_b.1.le
      linarith [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 4 * η * w_min)]
    dsimp [Psi]
    have hpos_c : 0 ≤ (1 + r_act / (4 * V_cap)) * (v_s (t + 1) - v_s t) :=
      mul_nonneg (by positivity) hdv_nn
    linarith [min_le_left (4 * η * q1_min * δ_0 * w_min) ((η / 4) * q2_min * (κ_2 / 2))]
  · have hu_ge : W.h - r_act / 2 ≤ 2 * u_s t := by
      by_contra hlt; push Not at hlt
      exact hbr (sq_lt_sq' (by linarith) hlt)
    have hv_lt : v_s t < V_goal := by
      by_contra hge; exact hng ⟨by linarith, huh, le_of_not_gt hge⟩
    have hball : |2 * u_s t - W.h| ≤ κ_2 / (4 * W.L_σ) := by
      rw [← hr_eq, abs_le]; constructor <;> linarith
    have hj_fl : κ_2 / 2 ≤ s * jet2 W.σ (2 * u_s t) z_2 := by
      have hm := mul_le_mul_of_nonneg_left hball (by linarith [W.hL_pos] : 0 ≤ 2 * W.L_σ)
      have heq : 2 * W.L_σ * (κ_2 / (4 * W.L_σ)) = κ_2 / 2 := by field_simp [W.hL_pos.ne']; ring
      have hlip := signed_jet2_ball_floor W z_2 (2 * u_s t)
      dsimp [s]; linarith
    have hj_ub : s * jet2 W.σ (2 * u_s t) z_2 ≤ 2 * W.L_σ * W.h := by
      have h1 := W.hσ_lip (z_2 + 2 * u_s t) z_2; rw [add_sub_cancel_left, abs_of_nonneg (by linarith : 0 ≤ 2 * u_s t)] at h1
      have h2 := W.hσ_lip z_2 (z_2 - 2 * u_s t); rw [sub_sub_cancel, abs_of_nonneg (by linarith : 0 ≤ 2 * u_s t)] at h2
      have habs_j : |jet2 W.σ (2 * u_s t) z_2| ≤ 2 * W.L_σ * (2 * u_s t) := by
        rw [show jet2 W.σ (2 * u_s t) z_2 = (W.σ (z_2 + 2 * u_s t) - W.σ z_2) -
          (W.σ z_2 - W.σ (z_2 - 2 * u_s t)) by unfold jet2; ring]
        linarith [(abs_sub _ _).trans (add_le_add h1 h2)]
      have h3 : |s * jet2 W.σ (2 * u_s t) z_2| ≤ 2 * W.L_σ * W.h := by
        rw [abs_mul, hs_abs, one_mul]; exact habs_j.trans (mul_le_mul_of_nonneg_left huh (by positivity))
      exact (le_abs_self _).trans h3
    set qM := logisticResidual ((v_s t / 2) * (s * jet2 W.σ (2 * u_s t) z_2))
    have hqM_b := logisticResidual_bounds ((v_s t / 2) * (s * jet2 W.σ (2 * u_s t) z_2))
    have hqM_nn : 0 ≤ qM := hqM_b.1.le
    have hqM_lb : q2_min ≤ qM := by
      refine logisticResidual_anti ?_
      have hv_nn : 0 ≤ v_s t / 2 := by linarith [hδ_pos]
      have hm := mul_le_mul (by linarith : v_s t / 2 ≤ V_goal / 2) hj_ub
        (by linarith : 0 ≤ s * jet2 W.σ (2 * u_s t) z_2) (by positivity)
      linarith
    have hu_succ : u_s (t + 1) = u_s t + ((c_lr * η) / 4) * qM * v_s t *
        (symSecant W.σ W.h (z_2 + 2 * s * u_s t) - symSecant W.σ W.h (z_2 - 2 * s * u_s t)) := by
      have hbr' : ¬(2 * (seq t).1) ^ 2 < (W.h - xorActRadius W / 2) ^ 2 := hbr
      simp only [u_s, hseq_succ, xorStepUVB, hbr', ↓reduceIte]; rfl
    have hv_succ : v_s (t + 1) = v_s t + (η / 4) * qM * (s * jet2 W.σ (2 * u_s t) z_2) := by
      have hbr' : ¬(2 * (seq t).1) ^ 2 < (W.h - xorActRadius W / 2) ^ 2 := hbr
      simp only [v_s, hseq_succ, xorStepUVB, hbr', ↓reduceIte]; rfl
    have hsec_diff : |symSecant W.σ W.h (z_2 + 2 * s * u_s t) -
        symSecant W.σ W.h (z_2 - 2 * s * u_s t)| ≤ W.L_σ := by
      rw [abs_le]
      have ha := (W.symSecant_regularity (z_2 + 2 * s * u_s t) z_2).1
      have hb := (W.symSecant_regularity (z_2 - 2 * s * u_s t) z_2).1
      constructor <;> linarith
    have hdv_lb : (η / 4) * qM * (κ_2 / 2) ≤ v_s (t + 1) - v_s t := by
      rw [hv_succ, add_sub_cancel_left]
      linarith [mul_le_mul_of_nonneg_left hj_fl (by positivity : 0 ≤ (η / 4) * qM)]
    have hdv_ub : v_s (t + 1) - v_s t ≤ V_goal := by
      rw [hv_succ]
      have hqM_le1 : qM ≤ 1 := hqM_b.2.le
      have h1 : (η / 4) * qM * (s * jet2 W.σ (2 * u_s t) z_2) ≤ η * W.L_σ * W.h := by
        have h4 : (0 : ℝ) ≤ 4 := by norm_num
        have hm := mul_le_mul (mul_le_of_le_one_right (div_nonneg hη0.le h4) hqM_le1)
          hj_ub (by linarith : 0 ≤ s * jet2 W.σ (2 * u_s t) z_2) (div_nonneg hη0.le h4)
        exact hm.trans (by linarith [mul_nonneg (mul_nonneg hη0.le hL.le) hh.le])
      have h2 := (le_div_iff₀ (by positivity : 0 < W.L_σ * W.h)).mp hη3
      linarith
    have hdu_abs : |2 * u_s (t + 1) - 2 * u_s t| ≤ (c_lr * η) * qM * v_s t * W.L_σ := by
      have heq : 2 * u_s (t + 1) - 2 * u_s t =
          (((c_lr * η) / 2) * qM * v_s t) * (symSecant W.σ W.h (z_2 + 2 * s * u_s t) -
            symSecant W.σ W.h (z_2 - 2 * s * u_s t)) := by rw [hu_succ]; ring
      have hv_nn : 0 ≤ v_s t := hδ_pos.le.trans hv0
      have hc_nn : 0 ≤ ((c_lr * η) / 2) * qM * v_s t :=
        mul_nonneg (mul_nonneg (by positivity : 0 ≤ (c_lr * η) / 2) hqM_nn) hv_nn
      have h1 : |2 * u_s (t + 1) - 2 * u_s t| ≤ ((c_lr * η) / 2) * qM * v_s t * W.L_σ := by
        rw [heq, abs_mul, abs_of_nonneg hc_nn]
        exact mul_le_mul_of_nonneg_left hsec_diff hc_nn
      have h2 : ((c_lr * η) / 2) * qM * v_s t * W.L_σ ≤ (c_lr * η) * qM * v_s t * W.L_σ := by
        linarith [mul_nonneg hc_nn hL.le]
      exact h1.trans h2
    have hdu_step_cap : |2 * u_s (t + 1) - 2 * u_s t| ≤ r_act / 4 := by
      have h1 : (c_lr * η) * qM * v_s t * W.L_σ ≤ c_lr * η * V_cap * W.L_σ := by
        have hm1 := mul_le_mul (mul_le_of_le_one_right (mul_nonneg hclr_pos.le hη0.le) hqM_b.2.le)
          hv_cap (hδ_pos.le.trans hv0) (mul_nonneg hclr_pos.le hη0.le)
        exact mul_le_mul_of_nonneg_right hm1 hL.le
      have h2 := (le_div_iff₀ (by positivity : 0 < 8 * c_lr * V_cap * W.L_σ)).mp hη2
      linarith [hdu_abs.trans h1]
    have hdu_vs_dv : |2 * u_s (t + 1) - 2 * u_s t| ≤ (r_act / (4 * V_cap)) * (v_s (t + 1) - v_s t) := by
      have h1 : (c_lr * η) * qM * v_s t * W.L_σ ≤ (c_lr * W.L_σ * V_cap) * (η * qM) := by
        have hm := mul_le_mul_of_nonneg_left hv_cap (mul_nonneg (mul_nonneg (mul_nonneg hclr_pos.le hη0.le) hqM_nn) hL.le)
        linarith
      have h2 : η * qM ≤ (8 / κ_2) * (v_s (t + 1) - v_s t) := by
        rw [show (8 / κ_2) * (v_s (t + 1) - v_s t) = (8 * (v_s (t + 1) - v_s t)) / κ_2 by ring,
          le_div_iff₀ hκ2_pos]
        linarith
      have h3 : (c_lr * W.L_σ * V_cap) * ((8 / κ_2) * (v_s (t + 1) - v_s t)) =
          (r_act / (4 * V_cap)) * (v_s (t + 1) - v_s t) := by
        rw [hclr_eq]; field_simp [hκ2_pos.ne', hL.ne', hVc_pos.ne']; ring
      exact (hdu_abs.trans h1).trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hclr_pos.le hL.le) hVc_pos.le)).trans_eq h3)
    have hu1_pos : 0 ≤ u_s (t + 1) := by
      have := (abs_le.mp hdu_step_cap).1; linarith [hr_le_half]
    have hv1_ub2 : v_s (t + 1) ≤ 2 * V_goal := by linarith
    have hu1_lin : 2 * u_s (t + 1) ≤ (W.h - r_act / 4) + (r_act / (4 * V_cap)) * v_s (t + 1) := by
      linarith [(abs_le.mp hdu_vs_dv).2]
    have hu1_h : 2 * u_s (t + 1) ≤ W.h := by
      have hv1_cap : v_s (t + 1) ≤ V_cap := by
        rw [hVc_eq]; linarith [le_max_right δ_0 (2 * V_goal), mul_pos hVs_pos hh]
      have h4 : (0 : ℝ) ≤ 4 := by norm_num
      have hmul := mul_le_mul_of_nonneg_left hv1_cap (div_nonneg hr_pos.le (mul_nonneg h4 hVc_pos.le))
      have heq : (r_act / (4 * V_cap)) * V_cap = r_act / 4 := by field_simp [hVc_pos.ne']
      linarith
    have h4 : (0 : ℝ) ≤ 4 := by norm_num
    have hdv_nn_m : 0 ≤ (η / 4) * qM * (κ_2 / 2) :=
      mul_nonneg (mul_nonneg (div_nonneg hη0.le h4) hqM_nn) (div_nonneg hκ2_pos.le zero_le_two)
    refine ⟨⟨hu1_pos, hu1_h, by linarith,
      by linarith [le_max_right δ_0 (2 * V_goal), mul_nonneg hVs_pos.le hu1_pos], hu1_lin⟩, hpsi_ub, ?_⟩
    have hdv_q2 : (η / 4) * q2_min * (κ_2 / 2) ≤ v_s (t + 1) - v_s t :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqM_lb (div_nonneg hη0.le h4))
        (div_nonneg hκ2_pos.le zero_le_two)).trans hdv_lb
    dsimp [Psi]
    linarith [(abs_le.mp hdu_vs_dv).1,
      min_le_right (4 * η * q1_min * δ_0 * w_min) ((η / 4) * q2_min * (κ_2 / 2))]


/-- **Theorem 3 (`simultaneous_two_layer_m2_xor_two_jet_escape`)**:
Starting from exact hidden-zero initialization `θ_0 = xorSymInit W z_2 δ_0` (`θ_0.W₁ = 0`), the
first-order linearized NTK tangent model around `θ_0` is locked at `{±1}²` parity logistic risk
`≥ log 2` for all parameters `(W₁, b₁, w₂, b₂)`, whereas for every step size `0 < η ≤ η_max`
the simultaneous Layer-1 + Layer-2 `(M2)` CE-SGD trajectory `xorSimultaneousTraj` moves `W₁`
macroscopically (`frobSq (θ_τ.W₁ - θ_0.W₁) ≥ (W.h / 2)²`) and reaches `< ε_goal < log 2`. -/
theorem simultaneous_two_layer_m2_xor_two_jet_escape (W : OrderKJetMotherWavelet)
    {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {δ_0 ε_goal : ℝ} (hδ_pos : 0 < δ_0)
    (hε_pos : 0 < ε_goal) (hε_lt : ε_goal < Real.log 2) :
    ∃ (r : ℕ) (η_max c_lr : ℝ),
      r ≤ W.k_star - 2 ∧ 0 < η_max ∧ 0 < c_lr ∧
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      let θ_0 : TwoLayerFullParam 2 2 := xorSymInit W z_2 δ_0
      θ_0.W₁ = 0 ∧
      (∀ (W₁ : Matrix (Fin 2) (Fin 2) ℝ) (b₁ w₂ : Fin 2 → ℝ) (b₂ : ℝ),
        Real.log 2 ≤ parityLogisticRisk (ntkTangent2Layer W z_2 θ_0.w₂ θ_0.b₂ W₁ b₁ w₂ b₂)) ∧
      (∀ η : ℝ, 0 < η → η ≤ η_max →
        ∃ τ : ℕ,
          let θ_τ := xorSimultaneousTraj W z_2 c_lr η θ_0 τ
          parityLogisticRisk (twoLayerLogit W (fun _ => z_2) θ_τ) < ε_goal ∧
          (W.h / 2) ^ 2 ≤ frobSq (θ_τ.W₁ - θ_0.W₁) ∧
          θ_τ.W₁ ≠ θ_0.W₁) := by
  have hh := W.hh_pos; have hL := W.hL_pos; have _ := hε_lt
  obtain ⟨r, hr_le, hjet2⟩ := (W.automatic_twoJet_and_arbitrary_depth_escape hz_star).1
  set z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
  set κ_2 : ℝ := W.κ_wave / (2 : ℝ) ^ (W.k_star - 2)
  have hκ2_pos : 0 < κ_2 := by dsimp [κ_2]; have := W.hκ_pos; positivity
  set r_act : ℝ := xorActRadius W
  have hr_eq : r_act = κ_2 / (4 * W.L_σ) := by
    have hpow : (2 : ℝ) ^ W.k_star = 4 * (2 : ℝ) ^ (W.k_star - 2) := by
      have hk : W.k_star = (W.k_star - 2) + 2 := (Nat.sub_add_cancel W.hk_ge_two).symm
      nth_rw 1 [hk]; rw [pow_add]; ring
    dsimp [r_act, xorActRadius, κ_2]; rw [hpow]; ring
  have hr_pos : 0 < r_act := by rw [hr_eq]; positivity
  have hr_le_half : r_act ≤ W.h / 2 := by
    have hj_ub : |jet2 W.σ W.h z_2| ≤ 2 * W.L_σ * W.h := by
      rw [show jet2 W.σ W.h z_2 = (W.σ (z_2 + W.h) - W.σ z_2) - (W.σ z_2 - W.σ (z_2 - W.h)) by unfold jet2; ring]
      have h1 := W.hσ_lip (z_2 + W.h) z_2; rw [add_sub_cancel_left, abs_of_pos hh] at h1
      have h2 := W.hσ_lip z_2 (z_2 - W.h); rw [sub_sub_cancel, abs_of_pos hh] at h2
      linarith [(abs_sub _ _).trans (add_le_add h1 h2)]
    have hκ_ub : κ_2 ≤ 2 * W.L_σ * W.h := hjet2.trans hj_ub
    rw [hr_eq, div_le_iff₀ (by positivity : 0 < 4 * W.L_σ)]; linarith
  set w_min : ℝ := κ_2 / (4 * W.h)
  have hw_pos : 0 < w_min := by dsimp [w_min]; positivity
  set V_goal : ℝ := 8 / (κ_2 * ε_goal)
  have hVg_pos : 0 < V_goal := by dsimp [V_goal]; positivity
  set V_slope : ℝ := W.L_σ * W.h / (2 * δ_0 * w_min)
  have hVs_pos : 0 < V_slope := by dsimp [V_slope]; positivity
  set V_cap : ℝ := max δ_0 (2 * V_goal) + V_slope * (W.h / 2)
  have hVc_pos : 0 < V_cap := by positivity
  set c_lr : ℝ := (κ_2 * r_act) / (32 * W.L_σ * V_cap ^ 2)
  have hclr_pos : 0 < c_lr := by dsimp [c_lr]; positivity
  set η_max : ℝ := min (r_act / (8 * V_cap * W.L_σ))
    (min (r_act / (8 * c_lr * V_cap * W.L_σ)) (V_goal / (W.L_σ * W.h)))
  have hηm_pos : 0 < η_max := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨r, η_max, c_lr, hr_le, hηm_pos, hclr_pos, rfl,
    fun W₁ b₁ w₂ b₂ => lazy_ntk_linearization_xor_risk_ge_log_two W z_2 _ _ W₁ b₁ w₂ b₂, ?_⟩
  intro η hη0 hηm
  set θ_0 := xorSymInit W z_2 δ_0
  set s := xorJetSign W z_2
  have hs_abs : |s| = 1 := by dsimp [s]; unfold xorJetSign; split_ifs <;> norm_num
  have hinit_eq : θ_0 = xorDiagState W z_2 0 δ_0 0 := by
    dsimp [θ_0, xorSymInit, xorDiagState]; congr 1; ext j l; fin_cases j <;> simp
  let seq := xorSeqUVB W z_2 δ_0 c_lr η
  let u_s : ℕ → ℝ := fun t => (seq t).1
  let v_s : ℕ → ℝ := fun t => (seq t).2.1
  let b_s : ℕ → ℝ := fun t => (seq t).2.2
  have hseq_succ : ∀ t : ℕ, seq (t + 1) = xorStepUVB W z_2 c_lr η (seq t) := fun _ => rfl
  have hb_bias : ∀ t : ℕ, (2 * u_s t) ^ 2 < (W.h - r_act / 2) ^ 2 ∨
      b_s t = xorMeanBias W z_2 (xorDiagState W z_2 (u_s t) (v_s t) (b_s t)).W₁
        (xorDiagState W z_2 (u_s t) (v_s t) (b_s t)).w₂ := by
    intro t; cases t with
    | zero =>
      left
      have : 0 < W.h - r_act / 2 := by linarith
      simp [u_s, seq, xorSeqUVB]; positivity
    | succ t =>
      right; simp only [u_s, v_s, b_s, hseq_succ, xorStepUVB]
      split_ifs <;> rfl
  have htraj_eq : ∀ t : ℕ, xorSimultaneousTraj W z_2 c_lr η θ_0 t =
      xorDiagState W z_2 (u_s t) (v_s t) (b_s t) := by
    intro t; induction t with
    | zero => exact hinit_eq
    | succ t ih =>
      simp only [xorSimultaneousTraj, ih]
      have hfs := xorDiagState_frob_and_step W z_2 c_lr η (u_s t) (v_s t) (b_s t)
      by_cases hlt : (2 * u_s t) ^ 2 < (W.h - r_act / 2) ^ 2
      · have hlt' : frobSq (xorDiagState W z_2 (u_s t) (v_s t) (b_s t)).W₁ < (W.h - r_act / 2) ^ 2 := by
          rwa [hfs.1]
        obtain ⟨b₂', hst, hb'⟩ := hfs.2.2.1 hlt'
        have hlt_seq : (2 * (seq t).1) ^ 2 < (W.h - xorActRadius W / 2) ^ 2 := hlt
        simp only [u_s, v_s, b_s, hseq_succ, xorStepUVB, hlt_seq, ↓reduceIte]
        rw [hst, hb']; rfl
      · have hge' : ¬ frobSq (xorDiagState W z_2 (u_s t) (v_s t) (b_s t)).W₁ < (W.h - r_act / 2) ^ 2 := by
          rwa [hfs.1]
        have hb_t := (hb_bias t).resolve_left hlt
        obtain ⟨b₂', hst, hb'⟩ := hfs.2.2.2 hge' hb_t
        have hge_seq : ¬(2 * (seq t).1) ^ 2 < (W.h - xorActRadius W / 2) ^ 2 := hlt
        simp only [u_s, v_s, b_s, hseq_succ, xorStepUVB, hge_seq, ↓reduceIte]
        rw [hst, hb']; rfl
  let Goal : ℕ → Prop := fun t => W.h - r_act ≤ 2 * u_s t ∧ 2 * u_s t ≤ W.h ∧ V_goal ≤ v_s t
  let Inv : ℕ → Prop := fun t =>
    0 ≤ u_s t ∧ 2 * u_s t ≤ W.h ∧ δ_0 ≤ v_s t ∧
      v_s t - V_slope * u_s t ≤ max δ_0 (2 * V_goal) ∧
      2 * u_s t ≤ (W.h - r_act / 4) + (r_act / (4 * V_cap)) * v_s t
  set q1_min : ℝ := logisticResidual (V_cap * W.L_σ * W.h)
  have hq1_pos : 0 < q1_min := (logisticResidual_bounds _).1
  set q2_min : ℝ := logisticResidual (V_goal * W.L_σ * W.h)
  have hq2_pos : 0 < q2_min := (logisticResidual_bounds _).1
  set δ_psi : ℝ := min (4 * η * q1_min * δ_0 * w_min) ((η / 4) * q2_min * (κ_2 / 2))
  have hδ_psi : 0 < δ_psi := lt_min (by positivity) (by positivity)
  let Psi : ℕ → ℝ := fun t => 2 * u_s t + (1 + r_act / (4 * V_cap)) * v_s t
  have hη1 : η ≤ r_act / (8 * V_cap * W.L_σ) := hηm.trans (min_le_left _ _)
  have hη2 : η ≤ r_act / (8 * c_lr * V_cap * W.L_σ) := hηm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη3 : η ≤ V_goal / (W.L_σ * W.h) := hηm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hstep_inv := xor_escape_step_invariant W hδ_pos hκ2_pos hjet2 hr_eq hr_pos hr_le_half
    rfl hw_pos hVg_pos rfl hVs_pos rfl hVc_pos rfl hclr_pos hη0 hη1 hη2 hη3
  have hinv0 : Inv 0 := by
    dsimp [Inv, u_s, v_s, seq, xorSeqUVB]
    refine ⟨le_rfl, by norm_num; exact hh.le, le_rfl, by simp, ?_⟩
    have : 0 ≤ W.h - r_act / 4 := by linarith
    have h4 : (0 : ℝ) ≤ 4 := by norm_num
    linarith [mul_nonneg (div_nonneg hr_pos.le (mul_nonneg h4 hVc_pos.le)) hδ_pos.le]
  obtain ⟨τ, hτ_hit, hτ_before⟩ := first_hit_of_bounded_step (fun t => Inv t ∧ ¬ Goal t) Psi
    (B := W.h + (1 + r_act / (4 * V_cap)) * V_cap) (δ := δ_psi)
    (by
      dsimp [Psi, u_s, v_s, seq, xorSeqUVB]
      have h4 : (0 : ℝ) ≤ 4 := by norm_num
      have h0 : 0 ≤ (1 + r_act / (4 * V_cap)) * δ_0 :=
        mul_nonneg (add_nonneg zero_le_one (div_nonneg hr_pos.le (mul_nonneg h4 hVc_pos.le))) hδ_pos.le
      linarith)
    hδ_psi
    (fun t ⟨hi, hng⟩ => ⟨(hstep_inv t hi hng).2.1, (hstep_inv t hi hng).2.2⟩)
  have hinv_τ : Inv τ := by
    induction τ with
    | zero => exact hinv0
    | succ k ih =>
      have hk := hτ_before k (Nat.lt_succ_self k)
      exact (hstep_inv k hk.1 hk.2).1
  have hgoal_τ : Goal τ := not_not.mp fun hng => hτ_hit ⟨hinv_τ, hng⟩
  obtain ⟨hu_lo, hu_hi, hv_go⟩ := hgoal_τ
  refine ⟨τ, ?_, ?_, ?_⟩
  · have hτ_pos : 0 < τ := by
      by_contra h0; have rfl' : τ = 0 := Nat.eq_zero_of_not_pos h0
      subst rfl'; dsimp [u_s, seq, xorSeqUVB] at hu_lo; linarith
    have hb_τ : b_s τ = xorMeanBias W z_2 (xorDiagState W z_2 (u_s τ) (v_s τ) (b_s τ)).W₁
        (xorDiagState W z_2 (u_s τ) (v_s τ) (b_s τ)).w₂ := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hτ_pos.ne'
      simp only [u_s, v_s, b_s, hseq_succ, xorStepUVB]; split_ifs <;> rfl
    have hfs := xorDiagState_frob_and_step W z_2 c_lr η (u_s τ) (v_s τ) (b_s τ)
    have hball : |2 * u_s τ - W.h| ≤ κ_2 / (4 * W.L_σ) := by
      rw [← hr_eq, abs_le]; constructor <;> linarith
    have hj_fl : κ_2 / 2 ≤ s * jet2 W.σ (2 * u_s τ) z_2 := by
      have hm := mul_le_mul_of_nonneg_left hball (by linarith [W.hL_pos] : 0 ≤ 2 * W.L_σ)
      have heq : 2 * W.L_σ * (κ_2 / (4 * W.L_σ)) = κ_2 / 2 := by field_simp [W.hL_pos.ne']; ring
      have hlip := signed_jet2_ball_floor W z_2 (2 * u_s τ)
      dsimp [s]; linarith
    have hM_lb : 2 / ε_goal ≤ (v_s τ / 2) * (s * jet2 W.σ (2 * u_s τ) z_2) := by
      have hv_nn_τ : 0 ≤ v_s τ / 2 := by linarith [hv_go, hVg_pos]
      have hm := mul_le_mul (by linarith : V_goal / 2 ≤ v_s τ / 2) hj_fl
        (div_nonneg hκ2_pos.le zero_le_two) hv_nn_τ
      have heq : (V_goal / 2) * (κ_2 / 2) = 2 / ε_goal := by
        dsimp [V_goal]; field_simp [hκ2_pos.ne', hε_pos.ne']; ring
      linarith
    rw [htraj_eq τ]; unfold parityLogisticRisk
    have hpt : ∀ k : Fin 4, Real.log (1 + Real.exp (-paritySign k *
        twoLayerLogit W (fun _ => z_2) (xorDiagState W z_2 (u_s τ) (v_s τ) (b_s τ)) (parityInput k))) < ε_goal := by
      intro k
      have hm_k : paritySign k * twoLayerLogit W (fun _ => z_2)
          (xorDiagState W z_2 (u_s τ) (v_s τ) (b_s τ)) (parityInput k) =
          (v_s τ / 2) * (s * jet2 W.σ (2 * u_s τ) z_2) := hfs.2.1 hb_τ k
      rw [show -paritySign k * twoLayerLogit W (fun _ => z_2)
          (xorDiagState W z_2 (u_s τ) (v_s τ) (b_s τ)) (parityInput k) =
          -(paritySign k * twoLayerLogit W (fun _ => z_2)
            (xorDiagState W z_2 (u_s τ) (v_s τ) (b_s τ)) (parityInput k)) by ring, hm_k]
      have hexp_gt : 1 / ε_goal < Real.exp ((v_s τ / 2) * (s * jet2 W.σ (2 * u_s τ) z_2)) := by
        have h1 : 1 / ε_goal < 1 + 2 / ε_goal := by
          have : 0 < 1 / ε_goal := by positivity
          rw [show 2 / ε_goal = 2 * (1 / ε_goal) by ring]; linarith
        have h2 : 1 + 2 / ε_goal ≤ 1 + (v_s τ / 2) * (s * jet2 W.σ (2 * u_s τ) z_2) := by linarith
        exact h1.trans_le (h2.trans (by linarith [Real.add_one_le_exp ((v_s τ / 2) * (s * jet2 W.σ (2 * u_s τ) z_2))]))
      have hexp_lt : Real.exp (-((v_s τ / 2) * (s * jet2 W.σ (2 * u_s τ) z_2))) < ε_goal := by
        rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ hε_pos (by simpa [one_div] using hexp_gt)
      exact (log_one_add_exp_neg_le_exp _).trans_lt hexp_lt
    have hsum : ∑ k : Fin 4, Real.log (1 + Real.exp (-paritySign k *
        twoLayerLogit W (fun _ => z_2) (xorDiagState W z_2 (u_s τ) (v_s τ) (b_s τ)) (parityInput k))) <
        ∑ _k : Fin 4, ε_goal :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hpt k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact (mul_lt_mul_of_pos_left hsum (by norm_num : (0 : ℝ) < 1 / 4)).trans_eq (by norm_num; ring)
  · have h0W : θ_0.W₁ = 0 := rfl
    rw [h0W, sub_zero, htraj_eq τ, (xorDiagState_frob_and_step W z_2 c_lr η (u_s τ) (v_s τ) (b_s τ)).1]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · intro heq
    have h0W : θ_0.W₁ = 0 := rfl
    rw [h0W, htraj_eq τ] at heq
    have hf0 : frobSq (xorDiagState W z_2 (u_s τ) (v_s τ) (b_s τ)).W₁ = 0 := by rw [heq]; simp [frobSq]
    rw [(xorDiagState_frob_and_step W z_2 c_lr η (u_s τ) (v_s τ) (b_s τ)).1] at hf0
    have hpos : (0 : ℝ) < (W.h / 2) ^ 2 := by positivity
    have hle : (W.h / 2) ^ 2 ≤ (2 * u_s τ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith

end
end Paper.Chapters.Ch17_NecessitySufficiency.SimultaneousXORTwoJetEscape
