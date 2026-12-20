module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.PillarNecessity.OverlappingTwoLayerArrival
public import Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
public import Paper.Library.CoherentFitting.PillarNecessity.SimultaneousXORTwoJetEscape
public import Paper.Chapters.Ch17_NecessitySufficiency.SimultaneousXORTwoJetEscape

/-!
# `Paper.Chapters.Ch17_NecessitySufficiency.OverlappingArrival.TwoLayerArrivalTheorem`

Monograph theorem `overlapping_init_two_layer_m2_cesgd_arrival` under pure `(M2)` hypotheses.
-/

@[expose] public section

namespace Paper.Chapters.Ch17_NecessitySufficiency.OverlappingTwoLayerArrival
open Paper.Definition.VanillaModels.TwoLayerM2Model
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq)
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze
open Paper.Library.CoherentFitting.PillarNecessity.OverlappingTwoLayerArrival
open Paper.Library.CoherentFitting.PillarNecessity.XORSimultaneousStep
open Paper.Library.CoherentFitting.PillarNecessity.SimultaneousXORTwoJetEscape
open Paper.Chapters.Ch17_NecessitySufficiency.SimultaneousXORTwoJetEscape

noncomputable section
set_option autoImplicit false

/-- **Theorem 2 (`overlapping_init_two_layer_m2_cesgd_arrival`)**:
For every `OrderKJetMotherWavelet` and `z_star ∈ W.S_active`, in any width-`m` (`j_pos ≠ j_neg`)
2-layer network with arbitrary overlapping transverse rows `W_perp` (`W_perp *ᵥ μ_val = 0`) and
background biases `b_bg`, simultaneous Layer-1 + Layer-2 `(M2)` CE-SGD with appropriate step size
`0 < η ≤ η_max` converges monotonically below `ε_goal` and moves `W₁` macroscopically. -/
theorem overlapping_init_two_layer_m2_cesgd_arrival (W : OrderKJetMotherWavelet)
    {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {m d : ℕ} (j_pos j_neg : Fin m) (hne : j_pos ≠ j_neg)
    (μ_val : Fin d → ℝ) (hμ_pos : 0 < vecNormSq μ_val)
    (W_perp : Matrix (Fin m) (Fin d) ℝ) (hperp : ∀ j : Fin m, (W_perp *ᵥ μ_val) j = 0)
    (b_bg : Fin m → ℝ)
    {δ_0 ε_goal : ℝ} (hδ_pos : 0 < δ_0)
    (hε_pos : 0 < ε_goal) (hε_lt : ε_goal < Real.log 2) :
    ∃ (r : ℕ) (η_max Δ_macro : ℝ),
      r ≤ W.k_star - 2 ∧ 0 < η_max ∧ 0 < Δ_macro ∧
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      let b₁ : Fin m → ℝ := overlappingBias b_bg j_pos j_neg z_2
      let θ_0 : TwoLayerFullParam m d := overlappingTwoLayerInit W_perp μ_val j_pos j_neg δ_0
      (δ_0 ≤ Δ_macro / 2 →
        ∀ η : ℝ, 0 < η → η ≤ η_max →
          ∃ τ : ℕ,
            let θ_τ := twoLayerValleyTraj W b₁ μ_val η θ_0 τ
            twoValleyCELoss W b₁ μ_val θ_τ ≤ ε_goal ∧
            2 * (Δ_macro / 2) ^ 2 * vecNormSq μ_val ≤ frobSq (θ_τ.W₁ - θ_0.W₁) ∧
            θ_τ.W₁ ≠ θ_0.W₁) ∧
      (∀ η : ℝ, 0 < η → η ≤ η_max →
        ∃ T_star : ℕ, ∀ t : ℕ, T_star ≤ t →
          twoValleyCELoss W b₁ μ_val (twoLayerValleyTraj W b₁ μ_val η θ_0 t) ≤ ε_goal) := by
  have hh := W.hh_pos; have hL := W.hL_pos
  obtain ⟨hw_min, _, r, hr_le, hgap, _, _⟩ := W.derived_active_ball_secant_floor hz_star
  set w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
  set z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
  set Δ_1 : ℝ := W.κ_wave / (2 : ℝ) ^ (W.k_star - 2)
  have hΔ1_pos : 0 < Δ_1 := by dsimp [Δ_1]; have := W.hκ_pos; positivity
  have hw_eq : Δ_1 / (2 * W.h) = 2 * w_min := by
    have hpow : (2 : ℝ) ^ W.k_star = 4 * (2 : ℝ) ^ (W.k_star - 2) := by
      have hk : W.k_star = (W.k_star - 2) + 2 := (Nat.sub_add_cancel W.hk_ge_two).symm
      nth_rw 1 [hk]; rw [pow_add]; ring
    dsimp [Δ_1, w_min]; rw [hpow]; field_simp [hh.ne']; ring
  set γ_bal : ℝ := min 1 (w_min / (2 * W.L_σ * vecNormSq μ_val))
  have hγ_pos : 0 < γ_bal := lt_min zero_lt_one (by positivity)
  set η_max : ℝ := 1 / (2 * W.L_σ * vecNormSq μ_val)
  set Δ_macro : ℝ := min (W.h / vecNormSq μ_val)
    (Real.sqrt (γ_bal * (Real.log 2 - ε_goal) / (W.L_σ * vecNormSq μ_val)))
  have hΔm_pos : 0 < Δ_macro := lt_min (div_pos hh hμ_pos)
    (Real.sqrt_pos.mpr (div_pos (mul_pos hγ_pos (sub_pos.mpr hε_lt)) (mul_pos hL hμ_pos)))
  refine ⟨r, η_max, Δ_macro, hr_le, by positivity, hΔm_pos, ?_⟩
  set b₁ := overlappingBias b_bg j_pos j_neg z_2
  set θ_0 := overlappingTwoLayerInit W_perp μ_val j_pos j_neg δ_0
  have hcore : ∀ (η : ℝ), 0 < η → η ≤ η_max →
      ∃ (τ : ℕ) (α_seq v_seq : ℕ → ℝ),
        (∀ t : ℕ, twoLayerValleyTraj W b₁ μ_val η θ_0 t =
            antipodalTwoLayerState W_perp μ_val j_pos j_neg (α_seq t) (v_seq t) ∧
          twoValleyCELoss W b₁ μ_val (twoLayerValleyTraj W b₁ μ_val η θ_0 (t + 1)) ≤
            twoValleyCELoss W b₁ μ_val (twoLayerValleyTraj W b₁ μ_val η θ_0 t)) ∧
        twoValleyCELoss W b₁ μ_val (twoLayerValleyTraj W b₁ μ_val η θ_0 τ) ≤ ε_goal ∧
        Δ_macro ≤ α_seq τ := by
    intro η hη0 hηm
    let stepPair : ℝ × ℝ → ℝ × ℝ := fun p =>
      let u := p.1 * vecNormSq μ_val
      let q := logisticResidual (p.2 * (W.σ (z_2 + u) - W.σ (z_2 - u)))
      (p.1 + (η / 2) * q * p.2 * (symSecant W.σ W.h (z_2 + u) + symSecant W.σ W.h (z_2 - u)),
       p.2 + (η / 2) * q * (W.σ (z_2 + u) - W.σ (z_2 - u)))
    let seq : ℕ → ℝ × ℝ := fun t => Nat.rec (δ_0, δ_0) (fun _ p => stepPair p) t
    let α_seq : ℕ → ℝ := fun t => (seq t).1
    let v_seq : ℕ → ℝ := fun t => (seq t).2
    have hpos_inv : ∀ t : ℕ, δ_0 ≤ α_seq t ∧ α_seq t ≤ α_seq (t + 1) ∧
        δ_0 ≤ v_seq t ∧ v_seq t ≤ v_seq (t + 1) := by
      intro t; induction t with
      | zero =>
        have hu0 : 0 ≤ δ_0 * vecNormSq μ_val := mul_nonneg hδ_pos.le hμ_pos.le
        have hσ0 : 0 ≤ W.σ (z_2 + δ_0 * vecNormSq μ_val) - W.σ (z_2 - δ_0 * vecNormSq μ_val) :=
          sub_nonneg.mpr (W.hσ_mono _ _ (by linarith))
        have hs0 : 0 ≤ symSecant W.σ W.h (z_2 + δ_0 * vecNormSq μ_val) +
            symSecant W.σ W.h (z_2 - δ_0 * vecNormSq μ_val) :=
          add_nonneg (W.symSecant_regularity _ 0).1.1 (W.symSecant_regularity _ 0).1.1
        have hq0 := (logisticResidual_bounds (δ_0 *
          (W.σ (z_2 + δ_0 * vecNormSq μ_val) - W.σ (z_2 - δ_0 * vecNormSq μ_val)))).1
        exact ⟨le_rfl, le_add_of_nonneg_right (by positivity), le_rfl, le_add_of_nonneg_right (by positivity)⟩
      | succ t ih =>
        have hα1 : δ_0 ≤ α_seq (t + 1) := ih.1.trans ih.2.1
        have hv1 : δ_0 ≤ v_seq (t + 1) := ih.2.2.1.trans ih.2.2.2
        have hu1 : 0 ≤ α_seq (t + 1) * vecNormSq μ_val := mul_nonneg (hδ_pos.le.trans hα1) hμ_pos.le
        have hσ1 : 0 ≤ W.σ (z_2 + α_seq (t + 1) * vecNormSq μ_val) - W.σ (z_2 - α_seq (t + 1) * vecNormSq μ_val) :=
          sub_nonneg.mpr (W.hσ_mono _ _ (by linarith))
        have hs1 : 0 ≤ symSecant W.σ W.h (z_2 + α_seq (t + 1) * vecNormSq μ_val) +
            symSecant W.σ W.h (z_2 - α_seq (t + 1) * vecNormSq μ_val) :=
          add_nonneg (W.symSecant_regularity _ 0).1.1 (W.symSecant_regularity _ 0).1.1
        have hq1 := (logisticResidual_bounds (v_seq (t + 1) *
          (W.σ (z_2 + α_seq (t + 1) * vecNormSq μ_val) - W.σ (z_2 - α_seq (t + 1) * vecNormSq μ_val)))).1
        have hv1_nn : 0 ≤ v_seq (t + 1) := hδ_pos.le.trans hv1
        exact ⟨hα1, le_add_of_nonneg_right (by positivity), hv1, le_add_of_nonneg_right (by positivity)⟩
    have hstate : ∀ t : ℕ, twoLayerValleyTraj W b₁ μ_val η θ_0 t =
        antipodalTwoLayerState W_perp μ_val j_pos j_neg (α_seq t) (v_seq t) := by
      intro t; induction t with
      | zero => rfl
      | succ t ih =>
        simp only [twoLayerValleyTraj, ih]
        exact (antipodal_logits_and_step W b_bg j_pos j_neg hne μ_val W_perp hperp z_2 η (α_seq t) (v_seq t)).2.2
    have hmono_loss : ∀ t : ℕ, twoValleyCELoss W b₁ μ_val (twoLayerValleyTraj W b₁ μ_val η θ_0 (t + 1)) ≤
        twoValleyCELoss W b₁ μ_val (twoLayerValleyTraj W b₁ μ_val η θ_0 t) := fun t => by
      obtain ⟨hα0, hα_inc, hv0, hv_inc⟩ := hpos_inv t
      have hu_nn : 0 ≤ α_seq t * vecNormSq μ_val := mul_nonneg (hδ_pos.le.trans hα0) hμ_pos.le
      have hu_inc : α_seq t * vecNormSq μ_val ≤ α_seq (t + 1) * vecNormSq μ_val :=
        mul_le_mul_of_nonneg_right hα_inc hμ_pos.le
      have hlt := antipodal_logits_and_step W b_bg j_pos j_neg hne μ_val W_perp hperp z_2 η (α_seq t) (v_seq t)
      have hlt1 := antipodal_logits_and_step W b_bg j_pos j_neg hne μ_val W_perp hperp z_2 η (α_seq (t + 1)) (v_seq (t + 1))
      unfold twoValleyCELoss
      rw [hstate t, hstate (t + 1), hlt.1, hlt.2.1, hlt1.1, hlt1.2.1]
      apply binaryLogisticLoss_sym_anti
      refine mul_le_mul hv_inc ?_ (sub_nonneg.mpr (W.hσ_mono _ _ (by linarith)))
        (hδ_pos.le.trans (hpos_inv (t + 1)).2.2.1)
      linarith [W.hσ_mono (z_2 + α_seq t * vecNormSq μ_val) (z_2 + α_seq (t + 1) * vecNormSq μ_val) (by linarith),
        W.hσ_mono (z_2 - α_seq (t + 1) * vecNormSq μ_val) (z_2 - α_seq t * vecNormSq μ_val) (by linarith)]
    have hbal : ∀ t : ℕ, (∀ s < t, α_seq s * vecNormSq μ_val ≤ W.h) → γ_bal * v_seq t ≤ α_seq t := by
      intro t; induction t with
      | zero => intro _; exact mul_le_of_le_one_left hδ_pos.le (min_le_left _ _)
      | succ t ih =>
        intro hall
        have hbt := ih (fun s hs => hall s (Nat.lt_succ_of_lt hs))
        have huh := hall t (Nat.lt_succ_self t)
        obtain ⟨hα0, _, hv0, _⟩ := hpos_inv t
        set u := α_seq t * vecNormSq μ_val
        have hu_nn : 0 ≤ u := mul_nonneg (hδ_pos.le.trans hα0) hμ_pos.le
        set q := logisticResidual (v_seq t * (W.σ (z_2 + u) - W.σ (z_2 - u)))
        have hq_b := logisticResidual_bounds (v_seq t * (W.σ (z_2 + u) - W.σ (z_2 - u)))
        have hlip_u : W.σ (z_2 + u) - W.σ (z_2 - u) ≤ 2 * W.L_σ * u := by
          have hl := W.hσ_lip (z_2 + u) (z_2 - u)
          rw [show (z_2 + u) - (z_2 - u) = 2 * u by ring, abs_of_nonneg (by linarith : 0 ≤ 2 * u)] at hl
          exact ((le_abs_self _).trans hl).trans_eq (by ring)
        have hsec_lb : 2 * w_min ≤ symSecant W.σ W.h (z_2 + u) + symSecant W.σ W.h (z_2 - u) := by
          rw [← hw_eq, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * W.h)]
          linarith [hgap.trans (secant_pair_sum_floor_on_h W hu_nn huh)]
        have hα_s : η * q * v_seq t * w_min ≤ α_seq (t + 1) - α_seq t := by
          rw [show α_seq (t + 1) - α_seq t =
            (η / 2) * q * v_seq t * (symSecant W.σ W.h (z_2 + u) + symSecant W.σ W.h (z_2 - u)) by
              dsimp [α_seq, v_seq, seq, stepPair, q, u]; ring]
          have hv_nn : 0 ≤ v_seq t := hδ_pos.le.trans hv0
          have hq_nn : 0 ≤ q := hq_b.1.le
          nlinarith [mul_le_mul_of_nonneg_left hsec_lb (by positivity : 0 ≤ (η / 2) * q * v_seq t)]
        have hv_s : v_seq (t + 1) - v_seq t ≤ η * q * W.L_σ * vecNormSq μ_val * α_seq t := by
          rw [show v_seq (t + 1) - v_seq t = (η / 2) * q * (W.σ (z_2 + u) - W.σ (z_2 - u)) by
            dsimp [α_seq, v_seq, seq, stepPair, q, u]; ring]
          have hq_nn : 0 ≤ q := hq_b.1.le
          have hm := mul_le_mul_of_nonneg_left hlip_u (by positivity : 0 ≤ (η / 2) * q)
          dsimp [u] at hm; linarith
        rcases le_or_gt (α_seq t) (2 * γ_bal * v_seq t) with hs1 | hs2
        · have hγ1 : γ_bal ≤ 1 := min_le_left _ _
          have hγ2 : γ_bal ≤ w_min / (2 * W.L_σ * vecNormSq μ_val) := min_le_right _ _
          have h2L : 0 < 2 * W.L_σ * vecNormSq μ_val := by positivity
          have hγ_sq : 2 * γ_bal ^ 2 * W.L_σ * vecNormSq μ_val ≤ w_min := by
            have hp := (le_div_iff₀ h2L).mp hγ2; nlinarith [hγ1, hγ_pos]
          have hv_nn : 0 ≤ v_seq t := hδ_pos.le.trans hv0
          have hq_nn : 0 ≤ q := hq_b.1.le
          have ha : γ_bal * (v_seq (t + 1) - v_seq t) ≤ η * q * v_seq t * w_min := by
            have h1 : γ_bal * (η * q * W.L_σ * vecNormSq μ_val * α_seq t) ≤
                γ_bal * (η * q * W.L_σ * vecNormSq μ_val * (2 * γ_bal * v_seq t)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hs1 (mul_nonneg (mul_nonneg (mul_nonneg hη0.le hq_nn) hL.le) hμ_pos.le))
                hγ_pos.le
            have h2 : (2 * γ_bal ^ 2 * W.L_σ * vecNormSq μ_val) * (η * q * v_seq t) ≤ w_min * (η * q * v_seq t) :=
              mul_le_mul_of_nonneg_right hγ_sq (mul_nonneg (mul_nonneg hη0.le hq_nn) hv_nn)
            calc γ_bal * (v_seq (t + 1) - v_seq t)
                ≤ γ_bal * (η * q * W.L_σ * vecNormSq μ_val * α_seq t) := mul_le_mul_of_nonneg_left hv_s hγ_pos.le
              _ ≤ γ_bal * (η * q * W.L_σ * vecNormSq μ_val * (2 * γ_bal * v_seq t)) := h1
              _ = (2 * γ_bal ^ 2 * W.L_σ * vecNormSq μ_val) * (η * q * v_seq t) := by ring
              _ ≤ w_min * (η * q * v_seq t) := h2
              _ = η * q * v_seq t * w_min := by ring
          linarith
        · have h2L : 0 < 2 * W.L_σ * vecNormSq μ_val := by positivity
          have hηp : η * W.L_σ * vecNormSq μ_val ≤ 1 / 2 := by have := (le_div_iff₀ h2L).mp hηm; linarith
          have hγ1 : γ_bal ≤ 1 := min_le_left _ _
          have hα_nn : 0 ≤ α_seq t := hδ_pos.le.trans hα0
          have hv_nn : 0 ≤ v_seq t := hδ_pos.le.trans hv0
          have hq_nn : 0 ≤ q := hq_b.1.le
          have hq_le1 : q ≤ 1 := hq_b.2.le
          have hm1 : η * q * W.L_σ * vecNormSq μ_val ≤ 1 / 2 := by
            calc η * q * W.L_σ * vecNormSq μ_val
                = q * (η * W.L_σ * vecNormSq μ_val) := by ring
              _ ≤ 1 * (1 / 2) := mul_le_mul hq_le1 hηp (mul_nonneg (mul_nonneg hη0.le hL.le) hμ_pos.le) zero_le_one
              _ = 1 / 2 := one_mul _
          have hv1 : v_seq (t + 1) - v_seq t ≤ (1 / 2) * α_seq t :=
            hv_s.trans (mul_le_mul_of_nonneg_right hm1 hα_nn)
          have hα1 : 0 ≤ α_seq (t + 1) - α_seq t := by
            linarith [(by positivity : 0 ≤ η * q * v_seq t * w_min)]
          have hgv : γ_bal * (v_seq (t + 1) - v_seq t) ≤ 1 * ((1 / 2) * α_seq t) :=
            mul_le_mul hγ1 hv1 (sub_nonneg.mpr (hpos_inv t).2.2.2) zero_le_one
          linarith
    set q_min : ℝ := ε_goal / (1 + ε_goal)
    have hq_min : 0 < q_min := div_pos hε_pos (by linarith)
    obtain ⟨τ_1, hτ1_not, _⟩ := first_hit_of_bounded_step
      (fun t => ε_goal < twoValleyCELoss W b₁ μ_val (twoLayerValleyTraj W b₁ μ_val η θ_0 t) ∧
        α_seq t * vecNormSq μ_val ≤ W.h)
      (fun t => α_seq t * vecNormSq μ_val) (B := W.h) (δ := η * q_min * δ_0 * w_min * vecNormSq μ_val)
      (mul_nonneg hδ_pos.le hμ_pos.le) (by positivity) fun t ⟨hgt, huh⟩ => by
        refine ⟨huh, ?_⟩
        obtain ⟨hα0, _, hv0, _⟩ := hpos_inv t
        set u := α_seq t * vecNormSq μ_val
        have hu_nn : 0 ≤ u := mul_nonneg (hδ_pos.le.trans hα0) hμ_pos.le
        have hlt := antipodal_logits_and_step W b_bg j_pos j_neg hne μ_val W_perp hperp z_2 η (α_seq t) (v_seq t)
        unfold twoValleyCELoss at hgt; rw [hstate t, hlt.1, hlt.2.1] at hgt
        have hq_lb := (residual_and_logit_of_sym_loss_gt hε_pos hgt).1
        have hsec_lb : 2 * w_min ≤ symSecant W.σ W.h (z_2 + u) + symSecant W.σ W.h (z_2 - u) := by
          rw [← hw_eq, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * W.h)]
          linarith [hgap.trans (secant_pair_sum_floor_on_h W hu_nn huh)]
        have hα_s : η * q_min * δ_0 * w_min ≤ α_seq (t + 1) - α_seq t := by
          rw [show α_seq (t + 1) - α_seq t =
            (η / 2) * logisticResidual (v_seq t * (W.σ (z_2 + u) - W.σ (z_2 - u))) * v_seq t *
              (symSecant W.σ W.h (z_2 + u) + symSecant W.σ W.h (z_2 - u)) by
              dsimp [α_seq, v_seq, seq, stepPair, u]; ring]
          have h1 : q_min * (δ_0 * (2 * w_min)) ≤
              logisticResidual (v_seq t * (W.σ (z_2 + u) - W.σ (z_2 - u))) *
                (v_seq t * (symSecant W.σ W.h (z_2 + u) + symSecant W.σ W.h (z_2 - u))) :=
            mul_le_mul hq_lb (mul_le_mul hv0 hsec_lb (by positivity) (hδ_pos.le.trans hv0))
              (by positivity) (logisticResidual_bounds _).1.le
          nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η / 2)]
        have := mul_le_mul_of_nonneg_right hα_s hμ_pos.le; linarith
    have hex_loss : ∃ n : ℕ, twoValleyCELoss W b₁ μ_val (twoLayerValleyTraj W b₁ μ_val η θ_0 n) ≤ ε_goal := by
      by_cases h1 : twoValleyCELoss W b₁ μ_val (twoLayerValleyTraj W b₁ μ_val η θ_0 τ_1) ≤ ε_goal
      · exact ⟨τ_1, h1⟩
      · have hu_τ1 : W.h < α_seq τ_1 * vecNormSq μ_val :=
          lt_of_not_ge fun hle => hτ1_not ⟨lt_of_not_ge h1, hle⟩
        have hα_mono : ∀ k : ℕ, W.h ≤ α_seq (τ_1 + k) * vecNormSq μ_val := by
          intro k; induction k with
          | zero => exact hu_τ1.le
          | succ k ih => exact ih.trans (mul_le_mul_of_nonneg_right (hpos_inv (τ_1 + k)).2.1 hμ_pos.le)
        obtain ⟨k_2, hk2_not, _⟩ := first_hit_of_bounded_step
          (fun k => ε_goal < twoValleyCELoss W b₁ μ_val (twoLayerValleyTraj W b₁ μ_val η θ_0 (τ_1 + k)))
          (fun k => v_seq (τ_1 + k)) (B := 1 / (ε_goal * Δ_1)) (δ := (η / 2) * q_min * Δ_1)
          (hδ_pos.le.trans (hpos_inv τ_1).2.2.1) (by positivity) fun k hgt => by
            set t := τ_1 + k
            have huh_ge := hα_mono k
            have hlt := antipodal_logits_and_step W b_bg j_pos j_neg hne μ_val W_perp hperp z_2 η (α_seq t) (v_seq t)
            unfold twoValleyCELoss at hgt; rw [hstate t, hlt.1, hlt.2.1] at hgt
            obtain ⟨hq_lb, hf_ub⟩ := residual_and_logit_of_sym_loss_gt hε_pos hgt
            have hΔ_le : Δ_1 ≤ W.σ (z_2 + α_seq t * vecNormSq μ_val) - W.σ (z_2 - α_seq t * vecNormSq μ_val) := by
              linarith [hgap, W.hσ_mono (z_2 + W.h) (z_2 + α_seq t * vecNormSq μ_val) (by linarith),
                W.hσ_mono (z_2 - α_seq t * vecNormSq μ_val) (z_2 - W.h) (by linarith)]
            have hv_nn : 0 ≤ v_seq t := hδ_pos.le.trans (hpos_inv t).2.2.1
            have hvb : v_seq t ≤ 1 / (ε_goal * Δ_1) := by
              rw [le_div_iff₀ (mul_pos hε_pos hΔ1_pos)]
              have hvf : v_seq t * Δ_1 < 1 / ε_goal :=
                lt_of_le_of_lt (mul_le_mul_of_nonneg_left hΔ_le hv_nn) hf_ub
              have := (lt_div_iff₀ hε_pos).mp hvf; linarith
            refine ⟨hvb, ?_⟩
            have hstep_v : (η / 2) * q_min * Δ_1 ≤ v_seq (t + 1) - v_seq t := by
              rw [show v_seq (t + 1) - v_seq t = (η / 2) * logisticResidual
                  (v_seq t * (W.σ (z_2 + α_seq t * vecNormSq μ_val) - W.σ (z_2 - α_seq t * vecNormSq μ_val))) *
                  (W.σ (z_2 + α_seq t * vecNormSq μ_val) - W.σ (z_2 - α_seq t * vecNormSq μ_val)) by
                dsimp [α_seq, v_seq, seq, stepPair]; ring]
              have hm := mul_le_mul hq_lb hΔ_le hΔ1_pos.le (logisticResidual_bounds _).1.le
              nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ η / 2)]
            have hstep_v' : (η / 2) * q_min * Δ_1 ≤ v_seq (τ_1 + (k + 1)) - v_seq (τ_1 + k) := by
              simpa [t, Nat.add_assoc] using hstep_v
            linarith
        exact ⟨τ_1 + k_2, le_of_not_gt hk2_not⟩
    refine ⟨Nat.find hex_loss, α_seq, v_seq, fun t => ⟨hstate t, hmono_loss t⟩, Nat.find_spec hex_loss, ?_⟩
    set τ := Nat.find hex_loss
    by_cases hall_le : ∀ s < τ, α_seq s * vecNormSq μ_val ≤ W.h
    · have hbal_τ := hbal τ hall_le
      have hlt := antipodal_logits_and_step W b_bg j_pos j_neg hne μ_val W_perp hperp z_2 η (α_seq τ) (v_seq τ)
      have hloss_τ : binaryLogisticLoss (v_seq τ * (W.σ (z_2 + α_seq τ * vecNormSq μ_val) -
          W.σ (z_2 - α_seq τ * vecNormSq μ_val)))
          (-(v_seq τ * (W.σ (z_2 + α_seq τ * vecNormSq μ_val) -
            W.σ (z_2 - α_seq τ * vecNormSq μ_val)))) ≤ ε_goal := by
        have hsp : twoValleyCELoss W b₁ μ_val (twoLayerValleyTraj W b₁ μ_val η θ_0 τ) ≤ ε_goal :=
          Nat.find_spec hex_loss
        unfold twoValleyCELoss at hsp; rwa [hstate τ, hlt.1, hlt.2.1] at hsp
      have hmarg := margin_lb_of_sym_loss_le hloss_τ
      have hu_nn : 0 ≤ α_seq τ * vecNormSq μ_val := mul_nonneg (hδ_pos.le.trans (hpos_inv τ).1) hμ_pos.le
      have hlip : W.σ (z_2 + α_seq τ * vecNormSq μ_val) - W.σ (z_2 - α_seq τ * vecNormSq μ_val) ≤
          2 * W.L_σ * (α_seq τ * vecNormSq μ_val) := by
        have hl := W.hσ_lip (z_2 + α_seq τ * vecNormSq μ_val) (z_2 - α_seq τ * vecNormSq μ_val)
        rw [show (z_2 + α_seq τ * vecNormSq μ_val) - (z_2 - α_seq τ * vecNormSq μ_val) =
          2 * (α_seq τ * vecNormSq μ_val) by ring, abs_of_nonneg (by linarith : 0 ≤ 2 * (α_seq τ * vecNormSq μ_val))] at hl
        exact ((le_abs_self _).trans hl).trans_eq (by ring)
      have hv_ub : v_seq τ ≤ α_seq τ / γ_bal := (le_div_iff₀ hγ_pos).mpr (by linarith)
      have hv_nn : 0 ≤ v_seq τ := hδ_pos.le.trans (hpos_inv τ).2.2.1
      have hprod : 2 * (Real.log 2 - ε_goal) ≤ (2 * W.L_σ * vecNormSq μ_val / γ_bal) * α_seq τ ^ 2 := by
        calc 2 * (Real.log 2 - ε_goal)
            ≤ v_seq τ * (W.σ (z_2 + α_seq τ * vecNormSq μ_val) - W.σ (z_2 - α_seq τ * vecNormSq μ_val)) := hmarg
          _ ≤ (α_seq τ / γ_bal) * (2 * W.L_σ * (α_seq τ * vecNormSq μ_val)) :=
              mul_le_mul hv_ub hlip (sub_nonneg.mpr (W.hσ_mono _ _ (by linarith)))
                (div_nonneg (hδ_pos.le.trans (hpos_inv τ).1) hγ_pos.le)
          _ = (2 * W.L_σ * vecNormSq μ_val / γ_bal) * α_seq τ ^ 2 := by field_simp [hγ_pos.ne']
      have hsq_lb : γ_bal * (Real.log 2 - ε_goal) / (W.L_σ * vecNormSq μ_val) ≤ α_seq τ ^ 2 := by
        rw [div_le_iff₀ (mul_pos hL hμ_pos)]
        have hprod' : 2 * (Real.log 2 - ε_goal) ≤ (2 * W.L_σ * vecNormSq μ_val * α_seq τ ^ 2) / γ_bal :=
          hprod.trans_eq (by ring)
        have := (le_div_iff₀ hγ_pos).mp hprod'
        linarith
      have hsqrt_le := Real.sqrt_le_sqrt hsq_lb
      rw [Real.sqrt_sq (hδ_pos.le.trans (hpos_inv τ).1)] at hsqrt_le
      exact (min_le_right _ _).trans hsqrt_le
    · have hex_s : ∃ s < τ, W.h < α_seq s * vecNormSq μ_val := by
        by_contra hno
        exact hall_le fun s hs => le_of_not_gt fun hgt => hno ⟨s, hs, hgt⟩
      obtain ⟨s, hs_lt, hs_gt⟩ := hex_s
      have hα_mono : ∀ a b : ℕ, a ≤ b → α_seq a ≤ α_seq b := by
        intro a b hab; induction hab with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (hpos_inv _).2.1
      have hu_τ : W.h ≤ α_seq τ * vecNormSq μ_val :=
        hs_gt.le.trans (mul_le_mul_of_nonneg_right (hα_mono s τ hs_lt.le) hμ_pos.le)
      exact (min_le_left _ _).trans ((div_le_iff₀ hμ_pos).mpr hu_τ)
  refine ⟨fun hδ_le η hη0 hηm => ?_, fun η hη0 hηm => ?_⟩
  · obtain ⟨τ, α_seq, v_seq, hst, hloss, hα_lb⟩ := hcore η hη0 hηm
    refine ⟨τ, hloss, ?_, ?_⟩
    · have hfrob : 2 * (α_seq τ - δ_0) ^ 2 * vecNormSq μ_val ≤
          frobSq ((twoLayerValleyTraj W b₁ μ_val η θ_0 τ).W₁ - θ_0.W₁) := by
        rw [(hst τ).1]
        unfold frobSq
        rw [sum_pair_two hne _ (fun j h1 h2 => by
          simp [θ_0, overlappingTwoLayerInit, antipodalTwoLayerState, h1, h2])]
        have hpos_row : ∑ l : Fin d, (((antipodalTwoLayerState W_perp μ_val j_pos j_neg (α_seq τ) (v_seq τ)).W₁ -
            θ_0.W₁) j_pos l) ^ 2 = (α_seq τ - δ_0) ^ 2 * vecNormSq μ_val := by
          unfold vecNormSq; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp [θ_0, overlappingTwoLayerInit, antipodalTwoLayerState]; ring
        have hneg_row : ∑ l : Fin d, (((antipodalTwoLayerState W_perp μ_val j_pos j_neg (α_seq τ) (v_seq τ)).W₁ -
            θ_0.W₁) j_neg l) ^ 2 = (α_seq τ - δ_0) ^ 2 * vecNormSq μ_val := by
          unfold vecNormSq; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp [θ_0, overlappingTwoLayerInit, antipodalTwoLayerState, hne.symm]; ring
        linarith
      have hdiff : Δ_macro / 2 ≤ α_seq τ - δ_0 := by linarith
      have hsq : (Δ_macro / 2) ^ 2 ≤ (α_seq τ - δ_0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiff 2
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_two) hμ_pos.le).trans hfrob
    · intro heq
      have h0 : frobSq ((twoLayerValleyTraj W b₁ μ_val η θ_0 τ).W₁ - θ_0.W₁) = 0 := by
        rw [heq, sub_self]; simp [frobSq]
      have hfrob : 2 * (α_seq τ - δ_0) ^ 2 * vecNormSq μ_val ≤
          frobSq ((twoLayerValleyTraj W b₁ μ_val η θ_0 τ).W₁ - θ_0.W₁) := by
        rw [(hst τ).1]; unfold frobSq
        rw [sum_pair_two hne _ (fun j h1 h2 => by
          simp [θ_0, overlappingTwoLayerInit, antipodalTwoLayerState, h1, h2])]
        have h1 : ∑ l : Fin d, (((antipodalTwoLayerState W_perp μ_val j_pos j_neg (α_seq τ) (v_seq τ)).W₁ -
            θ_0.W₁) j_pos l) ^ 2 = (α_seq τ - δ_0) ^ 2 * vecNormSq μ_val := by
          unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
          simp [θ_0, overlappingTwoLayerInit, antipodalTwoLayerState]; ring
        have h2 : ∑ l : Fin d, (((antipodalTwoLayerState W_perp μ_val j_pos j_neg (α_seq τ) (v_seq τ)).W₁ -
            θ_0.W₁) j_neg l) ^ 2 = (α_seq τ - δ_0) ^ 2 * vecNormSq μ_val := by
          unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
          simp [θ_0, overlappingTwoLayerInit, antipodalTwoLayerState, hne.symm]; ring
        linarith
      have hpos : 0 < 2 * (α_seq τ - δ_0) ^ 2 * vecNormSq μ_val :=
        mul_pos (mul_pos zero_lt_two (sq_pos_of_pos (by linarith))) hμ_pos
      linarith
  · obtain ⟨τ, _, _, hst, hloss, _⟩ := hcore η hη0 hηm
    refine ⟨τ, fun t hle => ?_⟩
    induction hle with
    | refl => exact hloss
    | step _ ih => exact ((hst _).2).trans ih

end
end Paper.Chapters.Ch17_NecessitySufficiency.OverlappingTwoLayerArrival
