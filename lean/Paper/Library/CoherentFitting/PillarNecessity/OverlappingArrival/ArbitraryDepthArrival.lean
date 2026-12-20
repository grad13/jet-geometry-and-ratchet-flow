module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.PillarNecessity.OverlappingArrival.ArbitraryDepthRelays

/-!
# `Paper.Library.CoherentFitting.PillarNecessity.OverlappingArrival.ArbitraryDepthArrival`

Reduced 2-scalar arbitrary-depth trajectory tracking, phase-1/phase-2 amplitude bounds,
Lipschitz/secant-product estimates, and core arrival theorem (`bareDepthSeq_core_arrival`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.PillarNecessity.OverlappingTwoLayerArrival

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra
open Paper.Definition.VanillaModels.TwoLayerM2Model
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
open Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze

noncomputable section
set_option autoImplicit false

private lemma bareDepthSignalAmp_phase1_le (W : OrderKJetMotherWavelet) {z_2 u_0 : ℝ}
    (hgap : 0 < W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) (hu0 : u_0 ≤ W.h) :
    ∀ ℓ : ℕ, bareDepthSignalAmp W z_2 (bareRelayGain W z_2) u_0 ℓ ≤ W.h
  | 0 => hu0
  | ℓ + 1 => by
      have ih := bareDepthSignalAmp_phase1_le W hgap hu0 ℓ
      change bareRelayGain W z_2 *
          (W.σ (z_2 + bareDepthSignalAmp W z_2 (bareRelayGain W z_2) u_0 ℓ) -
           W.σ (z_2 - bareDepthSignalAmp W z_2 (bareRelayGain W z_2) u_0 ℓ)) ≤ W.h
      have hmono : W.σ (z_2 + bareDepthSignalAmp W z_2 (bareRelayGain W z_2) u_0 ℓ) -
          W.σ (z_2 - bareDepthSignalAmp W z_2 (bareRelayGain W z_2) u_0 ℓ) ≤
          W.σ (z_2 + W.h) - W.σ (z_2 - W.h) :=
        sub_le_sub (W.hσ_mono _ _ (by linarith)) (W.hσ_mono _ _ (by linarith))
      calc bareRelayGain W z_2 *
            (W.σ (z_2 + bareDepthSignalAmp W z_2 (bareRelayGain W z_2) u_0 ℓ) -
             W.σ (z_2 - bareDepthSignalAmp W z_2 (bareRelayGain W z_2) u_0 ℓ))
          ≤ bareRelayGain W z_2 * (W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) :=
              mul_le_mul_of_nonneg_left hmono (div_nonneg W.hh_pos.le hgap.le)
        _ = W.h := by unfold bareRelayGain; field_simp [hgap.ne']

private lemma bareDepthSignalAmp_phase2_ge (W : OrderKJetMotherWavelet) {z_2 u_0 : ℝ}
    (hgap : 0 < W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) (hu0 : W.h ≤ u_0) :
    ∀ ℓ : ℕ, W.h ≤ bareDepthSignalAmp W z_2 (bareRelayGain W z_2) u_0 ℓ
  | 0 => hu0
  | ℓ + 1 => by
      have ih := bareDepthSignalAmp_phase2_ge W hgap hu0 ℓ
      change W.h ≤ bareRelayGain W z_2 *
          (W.σ (z_2 + bareDepthSignalAmp W z_2 (bareRelayGain W z_2) u_0 ℓ) -
           W.σ (z_2 - bareDepthSignalAmp W z_2 (bareRelayGain W z_2) u_0 ℓ))
      have hmono : W.σ (z_2 + W.h) - W.σ (z_2 - W.h) ≤
          W.σ (z_2 + bareDepthSignalAmp W z_2 (bareRelayGain W z_2) u_0 ℓ) -
          W.σ (z_2 - bareDepthSignalAmp W z_2 (bareRelayGain W z_2) u_0 ℓ) :=
        sub_le_sub (W.hσ_mono _ _ (by linarith)) (W.hσ_mono _ _ (by linarith))
      calc W.h
          = bareRelayGain W z_2 * (W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) := by
              unfold bareRelayGain; field_simp [hgap.ne']
        _ ≤ bareRelayGain W z_2 *
              (W.σ (z_2 + bareDepthSignalAmp W z_2 (bareRelayGain W z_2) u_0 ℓ) -
               W.σ (z_2 - bareDepthSignalAmp W z_2 (bareRelayGain W z_2) u_0 ℓ)) :=
              mul_le_mul_of_nonneg_left hmono (div_nonneg W.hh_pos.le hgap.le)


/-- Reduced symmetric two-valley scalar logistic loss `(α, v) ↦ binaryLogisticLoss f (-f)`
tracking `antipodalBareDepthState` across depth `L = k + 2`. -/
def bareDepthScalarLoss (W : OrderKJetMotherWavelet) (k : ℕ) (z_2 β μ_sq : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  let u := bareDepthSignalAmp W z_2 β (p.1 * μ_sq)
  let f := p.2 * (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1)))
  binaryLogisticLoss f (-f)

lemma antipodalBareDepth_loss_eq (W : OrderKJetMotherWavelet) {k m d : ℕ}
    (b_bg : Fin m → ℝ) (b_hid_bg : Fin (k + 1) → Fin m → ℝ)
    (j_pos j_neg : Fin m) (hne : j_pos ≠ j_neg)
    (μ_val : Fin d → ℝ) (W_perp : Matrix (Fin m) (Fin d) ℝ)
    (hperp : ∀ j : Fin m, (W_perp *ᵥ μ_val) j = 0) (z_2 β α v : ℝ) :
    bareDepthTwoValleyCELoss W (overlappingBias b_bg j_pos j_neg z_2)
      (fun ℓ => overlappingBias (b_hid_bg ℓ) j_pos j_neg z_2) μ_val
      (antipodalBareDepthState W_perp μ_val j_pos j_neg β α v) =
    bareDepthScalarLoss W k z_2 β (vecNormSq μ_val) (α, v) := by
  have hlt := antipodalBareDepth_logits_and_step W b_bg b_hid_bg j_pos j_neg hne
    μ_val W_perp hperp z_2 β 0 α v
  unfold bareDepthTwoValleyCELoss bareDepthScalarLoss
  rw [hlt.1, hlt.2.1]

/-- Reduced 2-scalar simultaneous step `(α, v) ↦ (α', v')` induced by `bareDepthValleyStep`
on `antipodalBareDepthState` across depth `L = k + 2`. -/
def bareDepthSeqStep (W : OrderKJetMotherWavelet) (k : ℕ) (z_2 β μ_sq η : ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  let u := bareDepthSignalAmp W z_2 β (p.1 * μ_sq)
  let q := logisticResidual (p.2 * (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1))))
  let s_prod := ∏ ℓ : Fin (k + 2),
    (symSecant W.σ W.h (z_2 + u ℓ.val) + symSecant W.σ W.h (z_2 - u ℓ.val))
  (p.1 + (η / 2) * q * p.2 * β ^ (k + 1) * s_prod,
   p.2 + (η / 2) * q * (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1))))

/-- `Nat`-recursive 2-scalar trajectory `(α_t, v_t)` tracking `bareDepthValleyTraj`. -/
def bareDepthSeq (W : OrderKJetMotherWavelet) (k : ℕ) (z_2 β μ_sq δ_0 η : ℝ) : ℕ → ℝ × ℝ
  | 0 => (δ_0, δ_0)
  | t + 1 => bareDepthSeqStep W k z_2 β μ_sq η (bareDepthSeq W k z_2 β μ_sq δ_0 η t)

lemma bareDepth_sig_lip (W : OrderKJetMotherWavelet) (k : ℕ) (z_2 β μ_sq α : ℝ)
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ_sq) (hα : 0 ≤ α) :
    W.σ (z_2 + bareDepthSignalAmp W z_2 β (α * μ_sq) (k + 1)) -
      W.σ (z_2 - bareDepthSignalAmp W z_2 β (α * μ_sq) (k + 1)) ≤
      2 * (W.L_σ * (2 * β * W.L_σ) ^ (k + 1) * μ_sq) * α := by
  set u := bareDepthSignalAmp W z_2 β (α * μ_sq)
  have hu_nn : 0 ≤ u (k + 1) :=
    bareDepthSignalAmp_nonneg W z_2 β _ hβ (mul_nonneg hα hμ) (k + 1)
  have hlip_u : W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1)) ≤ 2 * W.L_σ * u (k + 1) := by
    have hl := W.hσ_lip (z_2 + u (k + 1)) (z_2 - u (k + 1))
    rw [show (z_2 + u (k + 1)) - (z_2 - u (k + 1)) = 2 * u (k + 1) by ring,
      abs_of_nonneg (by linarith : 0 ≤ 2 * u (k + 1))] at hl
    exact ((le_abs_self _).trans hl).trans_eq (by ring)
  have hpow := bareDepthSignalAmp_le_lip_pow W z_2 β (α * μ_sq) hβ (mul_nonneg hα hμ) (k + 1)
  calc W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1))
      ≤ 2 * W.L_σ * u (k + 1) := hlip_u
    _ ≤ 2 * W.L_σ * ((2 * β * W.L_σ) ^ (k + 1) * (α * μ_sq)) :=
        mul_le_mul_of_nonneg_left hpow (by linarith [W.hL_pos])
    _ = 2 * (W.L_σ * (2 * β * W.L_σ) ^ (k + 1) * μ_sq) * α := by ring

private lemma bareDepth_sprod_lb (W : OrderKJetMotherWavelet) (k : ℕ) {z_2 Δ_1 w_min μ_sq α : ℝ}
    (hgap : Δ_1 ≤ W.σ (z_2 + W.h) - W.σ (z_2 - W.h))
    (hΔr_pos : 0 < W.σ (z_2 + W.h) - W.σ (z_2 - W.h))
    (hw_eq : Δ_1 / (2 * W.h) = 2 * w_min) (hw_min : 0 ≤ w_min)
    (hμ : 0 ≤ μ_sq) (hα : 0 ≤ α) (huh : α * μ_sq ≤ W.h) :
    let β := bareRelayGain W z_2
    2 * (w_min * (2 * β * w_min) ^ (k + 1)) ≤ β ^ (k + 1) * ∏ ℓ : Fin (k + 2),
      (symSecant W.σ W.h (z_2 + bareDepthSignalAmp W z_2 β (α * μ_sq) ℓ.val) +
       symSecant W.σ W.h (z_2 - bareDepthSignalAmp W z_2 β (α * μ_sq) ℓ.val)) := by
  intro β
  have hβ : 0 ≤ β := div_nonneg W.hh_pos.le hΔr_pos.le
  set u := bareDepthSignalAmp W z_2 β (α * μ_sq)
  have hℓ_lb : ∀ ℓ : Fin (k + 2),
      2 * w_min ≤ symSecant W.σ W.h (z_2 + u ℓ.val) + symSecant W.σ W.h (z_2 - u ℓ.val) := fun ℓ => by
    have hu_nn := bareDepthSignalAmp_nonneg W z_2 β (α * μ_sq) hβ (mul_nonneg hα hμ) ℓ.val
    have hu_le := bareDepthSignalAmp_phase1_le W hΔr_pos huh ℓ.val
    rw [← hw_eq, div_le_iff₀ (by linarith [W.hh_pos] : (0 : ℝ) < 2 * W.h)]
    linarith [hgap.trans (secant_pair_sum_floor_on_h W hu_nn hu_le)]
  have hprod : (2 * w_min) ^ (k + 2) ≤ ∏ ℓ : Fin (k + 2),
      (symSecant W.σ W.h (z_2 + u ℓ.val) + symSecant W.σ W.h (z_2 - u ℓ.val)) := by
    calc (2 * w_min) ^ (k + 2)
        = ∏ _ℓ : Fin (k + 2), (2 * w_min) := by simp
      _ ≤ ∏ ℓ : Fin (k + 2), (symSecant W.σ W.h (z_2 + u ℓ.val) +
            symSecant W.σ W.h (z_2 - u ℓ.val)) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun ℓ _ => hℓ_lb ℓ)
  calc 2 * (w_min * (2 * β * w_min) ^ (k + 1))
      = β ^ (k + 1) * (2 * w_min) ^ (k + 2) := by rw [pow_succ']; ring
    _ ≤ β ^ (k + 1) * ∏ ℓ : Fin (k + 2),
          (symSecant W.σ W.h (z_2 + u ℓ.val) + symSecant W.σ W.h (z_2 - u ℓ.val)) :=
        mul_le_mul_of_nonneg_left hprod (pow_nonneg hβ _)

lemma bareDepthSeq_mono_bounds (W : OrderKJetMotherWavelet) (k : ℕ) (z_2 β μ_sq δ_0 η : ℝ)
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ_sq) (hδ : 0 ≤ δ_0) (hη : 0 ≤ η) :
    ∀ t : ℕ,
      let s := bareDepthSeq W k z_2 β μ_sq δ_0 η
      δ_0 ≤ (s t).1 ∧ (s t).1 ≤ (s (t + 1)).1 ∧ δ_0 ≤ (s t).2 ∧ (s t).2 ≤ (s (t + 1)).2 := by
  intro t
  induction t with
  | zero =>
    have hu_nn : 0 ≤ bareDepthSignalAmp W z_2 β (δ_0 * μ_sq) (k + 1) :=
      bareDepthSignalAmp_nonneg W z_2 β _ hβ (mul_nonneg hδ hμ) (k + 1)
    have hσ : 0 ≤ W.σ (z_2 + bareDepthSignalAmp W z_2 β (δ_0 * μ_sq) (k + 1)) -
        W.σ (z_2 - bareDepthSignalAmp W z_2 β (δ_0 * μ_sq) (k + 1)) :=
      sub_nonneg.mpr (W.hσ_mono _ _ (by linarith))
    have hsp : 0 ≤ ∏ ℓ : Fin (k + 2),
        (symSecant W.σ W.h (z_2 + bareDepthSignalAmp W z_2 β (δ_0 * μ_sq) ℓ.val) +
         symSecant W.σ W.h (z_2 - bareDepthSignalAmp W z_2 β (δ_0 * μ_sq) ℓ.val)) :=
      Finset.prod_nonneg fun _ _ =>
        add_nonneg (W.symSecant_regularity _ 0).1.1 (W.symSecant_regularity _ 0).1.1
    have hq := (logisticResidual_bounds (δ_0 *
      (W.σ (z_2 + bareDepthSignalAmp W z_2 β (δ_0 * μ_sq) (k + 1)) -
       W.σ (z_2 - bareDepthSignalAmp W z_2 β (δ_0 * μ_sq) (k + 1))))).1.le
    refine ⟨le_rfl, le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg hη zero_le_two) hq) hδ) (pow_nonneg hβ _)) hsp),
      le_rfl, le_add_of_nonneg_right (mul_nonneg (mul_nonneg (div_nonneg hη zero_le_two) hq) hσ)⟩
  | succ t ih =>
    have hα1 : δ_0 ≤ (bareDepthSeq W k z_2 β μ_sq δ_0 η (t + 1)).1 := ih.1.trans ih.2.1
    have hv1 : δ_0 ≤ (bareDepthSeq W k z_2 β μ_sq δ_0 η (t + 1)).2 := ih.2.2.1.trans ih.2.2.2
    have hα1_nn : 0 ≤ (bareDepthSeq W k z_2 β μ_sq δ_0 η (t + 1)).1 := hδ.trans hα1
    have hv1_nn : 0 ≤ (bareDepthSeq W k z_2 β μ_sq δ_0 η (t + 1)).2 := hδ.trans hv1
    have hu_nn : 0 ≤ bareDepthSignalAmp W z_2 β
        ((bareDepthSeq W k z_2 β μ_sq δ_0 η (t + 1)).1 * μ_sq) (k + 1) :=
      bareDepthSignalAmp_nonneg W z_2 β _ hβ (mul_nonneg hα1_nn hμ) (k + 1)
    have hσ : 0 ≤ W.σ (z_2 + bareDepthSignalAmp W z_2 β
        ((bareDepthSeq W k z_2 β μ_sq δ_0 η (t + 1)).1 * μ_sq) (k + 1)) -
        W.σ (z_2 - bareDepthSignalAmp W z_2 β
        ((bareDepthSeq W k z_2 β μ_sq δ_0 η (t + 1)).1 * μ_sq) (k + 1)) :=
      sub_nonneg.mpr (W.hσ_mono _ _ (by linarith))
    have hsp : 0 ≤ ∏ ℓ : Fin (k + 2),
        (symSecant W.σ W.h (z_2 + bareDepthSignalAmp W z_2 β
            ((bareDepthSeq W k z_2 β μ_sq δ_0 η (t + 1)).1 * μ_sq) ℓ.val) +
         symSecant W.σ W.h (z_2 - bareDepthSignalAmp W z_2 β
            ((bareDepthSeq W k z_2 β μ_sq δ_0 η (t + 1)).1 * μ_sq) ℓ.val)) :=
      Finset.prod_nonneg fun _ _ =>
        add_nonneg (W.symSecant_regularity _ 0).1.1 (W.symSecant_regularity _ 0).1.1
    have hq := (logisticResidual_bounds ((bareDepthSeq W k z_2 β μ_sq δ_0 η (t + 1)).2 *
      (W.σ (z_2 + bareDepthSignalAmp W z_2 β
          ((bareDepthSeq W k z_2 β μ_sq δ_0 η (t + 1)).1 * μ_sq) (k + 1)) -
       W.σ (z_2 - bareDepthSignalAmp W z_2 β
          ((bareDepthSeq W k z_2 β μ_sq δ_0 η (t + 1)).1 * μ_sq) (k + 1))))).1.le
    refine ⟨hα1, le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg hη zero_le_two) hq) hv1_nn) (pow_nonneg hβ _)) hsp),
      hv1, le_add_of_nonneg_right (mul_nonneg (mul_nonneg (div_nonneg hη zero_le_two) hq) hσ)⟩

private lemma bareDepthSeq_balance (W : OrderKJetMotherWavelet) (k : ℕ)
    {z_2 Δ_1 w_min μ_sq δ_0 η : ℝ}
    (hgap : Δ_1 ≤ W.σ (z_2 + W.h) - W.σ (z_2 - W.h))
    (hΔr_pos : 0 < W.σ (z_2 + W.h) - W.σ (z_2 - W.h))
    (hw_eq : Δ_1 / (2 * W.h) = 2 * w_min) (hw_min : 0 < w_min)
    (hμ : 0 < μ_sq) (hδ : 0 < δ_0) (hη0 : 0 < η)
    (hηm : η ≤ 1 / (2 * (W.L_σ * (2 * bareRelayGain W z_2 * W.L_σ) ^ (k + 1) * μ_sq))) :
    let β := bareRelayGain W z_2
    let w_eff := w_min * (2 * β * w_min) ^ (k + 1)
    let L_eff := W.L_σ * (2 * β * W.L_σ) ^ (k + 1) * μ_sq
    let γ_bal := min 1 (w_eff / (2 * L_eff))
    ∀ t : ℕ,
      (∀ r_s < t, (bareDepthSeq W k z_2 β μ_sq δ_0 η r_s).1 * μ_sq ≤ W.h) →
      γ_bal * (bareDepthSeq W k z_2 β μ_sq δ_0 η t).2 ≤
        (bareDepthSeq W k z_2 β μ_sq δ_0 η t).1 := by
  intro β w_eff L_eff γ_bal t
  have hL := W.hL_pos
  have hβ_pos : 0 < β := div_pos W.hh_pos hΔr_pos
  have hw_eff_pos : 0 < w_eff := mul_pos hw_min (pow_pos (by positivity) _)
  have hL_eff_pos : 0 < L_eff := mul_pos (mul_pos hL (pow_pos (by positivity) _)) hμ
  have hγ_pos : 0 < γ_bal := lt_min zero_lt_one (by positivity)
  set s := bareDepthSeq W k z_2 β μ_sq δ_0 η
  induction t with
  | zero => intro _; exact mul_le_of_le_one_left hδ.le (min_le_left _ _)
  | succ t ih =>
    intro hall
    have hbt := ih (fun r_s hr => hall r_s (Nat.lt_succ_of_lt hr))
    have huh := hall t (Nat.lt_succ_self t)
    have hm := bareDepthSeq_mono_bounds W k z_2 β μ_sq δ_0 η hβ_pos.le hμ.le hδ.le hη0.le t
    have hα_nn : 0 ≤ (s t).1 := hδ.le.trans hm.1
    have hv_nn : 0 ≤ (s t).2 := hδ.le.trans hm.2.2.1
    set u := bareDepthSignalAmp W z_2 β ((s t).1 * μ_sq)
    set q := logisticResidual ((s t).2 * (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1))))
    have hq_b := logisticResidual_bounds ((s t).2 * (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1))))
    have hq_nn : 0 ≤ q := hq_b.1.le
    have hα_s : η * q * (s t).2 * w_eff ≤ (s (t + 1)).1 - (s t).1 := by
      have heq : (s (t + 1)).1 - (s t).1 =
          (η / 2) * q * (s t).2 * (β ^ (k + 1) * ∏ ℓ : Fin (k + 2),
            (symSecant W.σ W.h (z_2 + u ℓ.val) + symSecant W.σ W.h (z_2 - u ℓ.val))) := by
        change (bareDepthSeqStep W k z_2 β μ_sq η (s t)).1 - (s t).1 = _
        unfold bareDepthSeqStep; ring
      rw [heq]
      have hsec := bareDepth_sprod_lb W k hgap hΔr_pos hw_eq hw_min.le hμ.le hα_nn huh
      nlinarith [mul_le_mul_of_nonneg_left hsec (by positivity : 0 ≤ (η / 2) * q * (s t).2)]
    have hv_s : (s (t + 1)).2 - (s t).2 ≤ η * q * L_eff * (s t).1 := by
      have heq : (s (t + 1)).2 - (s t).2 =
          (η / 2) * q * (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1))) := by
        change (bareDepthSeqStep W k z_2 β μ_sq η (s t)).2 - (s t).2 = _
        unfold bareDepthSeqStep; ring
      rw [heq]
      have hlip := bareDepth_sig_lip W k z_2 β μ_sq (s t).1 hβ_pos.le hμ.le hα_nn
      have hmul := mul_le_mul_of_nonneg_left hlip (by positivity : 0 ≤ (η / 2) * q)
      change _ ≤ (η / 2) * q * (2 * L_eff * (s t).1) at hmul
      linarith
    rcases le_or_gt (s t).1 (2 * γ_bal * (s t).2) with hs1 | hs2
    · have hγ1 : γ_bal ≤ 1 := min_le_left _ _
      have hγ2 : γ_bal ≤ w_eff / (2 * L_eff) := min_le_right _ _
      have h2L : 0 < 2 * L_eff := by positivity
      have hγ_sq : 2 * γ_bal ^ 2 * L_eff ≤ w_eff := by
        have hp := (le_div_iff₀ h2L).mp hγ2; nlinarith [hγ1, hγ_pos]
      have ha : γ_bal * ((s (t + 1)).2 - (s t).2) ≤ η * q * (s t).2 * w_eff := by
        have h1 : γ_bal * (η * q * L_eff * (s t).1) ≤
            γ_bal * (η * q * L_eff * (2 * γ_bal * (s t).2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hs1 (mul_nonneg (mul_nonneg hη0.le hq_nn) hL_eff_pos.le))
            hγ_pos.le
        have h2 : (2 * γ_bal ^ 2 * L_eff) * (η * q * (s t).2) ≤ w_eff * (η * q * (s t).2) :=
          mul_le_mul_of_nonneg_right hγ_sq (mul_nonneg (mul_nonneg hη0.le hq_nn) hv_nn)
        calc γ_bal * ((s (t + 1)).2 - (s t).2)
            ≤ γ_bal * (η * q * L_eff * (s t).1) := mul_le_mul_of_nonneg_left hv_s hγ_pos.le
          _ ≤ γ_bal * (η * q * L_eff * (2 * γ_bal * (s t).2)) := h1
          _ = (2 * γ_bal ^ 2 * L_eff) * (η * q * (s t).2) := by ring
          _ ≤ w_eff * (η * q * (s t).2) := h2
          _ = η * q * (s t).2 * w_eff := by ring
      linarith
    · have h2L : 0 < 2 * L_eff := by positivity
      have hηp : η * L_eff ≤ 1 / 2 := by have := (le_div_iff₀ h2L).mp hηm; linarith
      have hγ1 : γ_bal ≤ 1 := min_le_left _ _
      have hm1 : η * q * L_eff ≤ 1 / 2 := by
        calc η * q * L_eff = q * (η * L_eff) := by ring
          _ ≤ 1 * (1 / 2) := mul_le_mul hq_b.2.le hηp (mul_nonneg hη0.le hL_eff_pos.le) zero_le_one
          _ = 1 / 2 := one_mul _
      have hv1 : (s (t + 1)).2 - (s t).2 ≤ (1 / 2) * (s t).1 :=
        hv_s.trans (mul_le_mul_of_nonneg_right hm1 hα_nn)
      have hα1 : 0 ≤ (s (t + 1)).1 - (s t).1 := by
        linarith [(by positivity : 0 ≤ η * q * (s t).2 * w_eff)]
      have hgv : γ_bal * ((s (t + 1)).2 - (s t).2) ≤ 1 * ((1 / 2) * (s t).1) :=
        mul_le_mul hγ1 hv1 (sub_nonneg.mpr hm.2.2.2) zero_le_one
      linarith

theorem bareDepthSeq_core_arrival (W : OrderKJetMotherWavelet) (k : ℕ)
    {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {μ_sq δ_0 ε_goal : ℝ} (hμ : 0 < μ_sq) (hδ : 0 < δ_0)
    (hε_pos : 0 < ε_goal) (hε_lt : ε_goal < Real.log 2) :
    ∃ (r : ℕ) (η_max Δ_macro : ℝ),
      r ≤ W.k_star - 2 ∧ 0 < η_max ∧ 0 < Δ_macro ∧
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      let β := bareRelayGain W z_2
      ∀ η : ℝ, 0 < η → η ≤ η_max →
        ∃ τ : ℕ,
          bareDepthScalarLoss W k z_2 β μ_sq (bareDepthSeq W k z_2 β μ_sq δ_0 η τ) ≤ ε_goal ∧
          Δ_macro ≤ (bareDepthSeq W k z_2 β μ_sq δ_0 η τ).1 := by
  have hh := W.hh_pos; have hL := W.hL_pos
  obtain ⟨_, _, r, hr_le, hgap, _, _⟩ := W.derived_active_ball_secant_floor hz_star
  set w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
  set z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
  set Δ_1 : ℝ := W.κ_wave / (2 : ℝ) ^ (W.k_star - 2)
  have hΔ1 : 0 < Δ_1 := by dsimp [Δ_1]; have := W.hκ_pos; positivity
  have hw_eq : Δ_1 / (2 * W.h) = 2 * w_min := by
    have hpow : (2 : ℝ) ^ W.k_star = 4 * (2 : ℝ) ^ (W.k_star - 2) := by
      have hk : W.k_star = (W.k_star - 2) + 2 := (Nat.sub_add_cancel W.hk_ge_two).symm
      nth_rw 1 [hk]; rw [pow_add]; ring
    dsimp [Δ_1, w_min]; rw [hpow]; field_simp [hh.ne']; ring
  have hw_min : 0 < w_min := by dsimp [w_min]; have := W.hκ_pos; positivity
  have hΔr_pos : 0 < W.σ (z_2 + W.h) - W.σ (z_2 - W.h) := lt_of_lt_of_le hΔ1 hgap
  set β : ℝ := bareRelayGain W z_2
  have hβ_pos : 0 < β := div_pos hh hΔr_pos
  set w_eff : ℝ := w_min * (2 * β * w_min) ^ (k + 1)
  have hw_eff_pos : 0 < w_eff := mul_pos hw_min (pow_pos (by positivity) _)
  set L_eff : ℝ := W.L_σ * (2 * β * W.L_σ) ^ (k + 1) * μ_sq
  have hL_eff_pos : 0 < L_eff := mul_pos (mul_pos hL (pow_pos (by positivity) _)) hμ
  set γ_bal : ℝ := min 1 (w_eff / (2 * L_eff))
  have hγ_pos : 0 < γ_bal := lt_min zero_lt_one (by positivity)
  set η_max : ℝ := 1 / (2 * L_eff)
  set Δ_macro : ℝ := min (W.h / μ_sq) (Real.sqrt (γ_bal * (Real.log 2 - ε_goal) / L_eff))
  have hΔm_pos : 0 < Δ_macro := lt_min (div_pos hh hμ)
    (Real.sqrt_pos.mpr (div_pos (mul_pos hγ_pos (sub_pos.mpr hε_lt)) hL_eff_pos))
  refine ⟨r, η_max, Δ_macro, hr_le, by positivity, hΔm_pos, fun η hη0 hηm => ?_⟩
  set s := bareDepthSeq W k z_2 β μ_sq δ_0 η
  have hpos_inv := bareDepthSeq_mono_bounds W k z_2 β μ_sq δ_0 η hβ_pos.le hμ.le hδ.le hη0.le
  set q_min : ℝ := ε_goal / (1 + ε_goal)
  have hq_min : 0 < q_min := div_pos hε_pos (by linarith)
  obtain ⟨τ_1, hτ1_not, _⟩ := first_hit_of_bounded_step
    (fun t => ε_goal < bareDepthScalarLoss W k z_2 β μ_sq (s t) ∧ (s t).1 * μ_sq ≤ W.h)
    (fun t => (s t).1 * μ_sq) (B := W.h) (δ := η * q_min * δ_0 * w_eff * μ_sq)
    (mul_nonneg hδ.le hμ.le) (by positivity) fun t ⟨hgt, huh⟩ => by
      refine ⟨huh, ?_⟩
      obtain ⟨hα0, _, hv0, _⟩ := hpos_inv t
      unfold bareDepthScalarLoss at hgt
      have hq_lb := (residual_and_logit_of_sym_loss_gt hε_pos hgt).1
      have hsec_lb := bareDepth_sprod_lb W k hgap hΔr_pos hw_eq hw_min.le hμ.le (hδ.le.trans hα0) huh
      set u := bareDepthSignalAmp W z_2 β ((s t).1 * μ_sq)
      have hα_s : η * q_min * δ_0 * w_eff ≤ (s (t + 1)).1 - (s t).1 := by
        have heq : (s (t + 1)).1 - (s t).1 =
            (η / 2) * logisticResidual ((s t).2 * (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1)))) *
              (s t).2 * (β ^ (k + 1) * ∏ ℓ : Fin (k + 2),
                (symSecant W.σ W.h (z_2 + u ℓ.val) + symSecant W.σ W.h (z_2 - u ℓ.val))) := by
          change (bareDepthSeqStep W k z_2 β μ_sq η (s t)).1 - (s t).1 = _
          unfold bareDepthSeqStep; ring
        rw [heq]
        have h1 : q_min * (δ_0 * (2 * w_eff)) ≤
            logisticResidual ((s t).2 * (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1)))) *
              ((s t).2 * (β ^ (k + 1) * ∏ ℓ : Fin (k + 2),
                (symSecant W.σ W.h (z_2 + u ℓ.val) + symSecant W.σ W.h (z_2 - u ℓ.val)))) :=
          mul_le_mul hq_lb (mul_le_mul hv0 hsec_lb (by positivity) (hδ.le.trans hv0))
            (by positivity) (logisticResidual_bounds _).1.le
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η / 2)]
      have := mul_le_mul_of_nonneg_right hα_s hμ.le; linarith
  have hex_loss : ∃ n : ℕ, bareDepthScalarLoss W k z_2 β μ_sq (s n) ≤ ε_goal := by
    by_cases h1 : bareDepthScalarLoss W k z_2 β μ_sq (s τ_1) ≤ ε_goal
    · exact ⟨τ_1, h1⟩
    · have hu_τ1 : W.h < (s τ_1).1 * μ_sq :=
        lt_of_not_ge fun hle => hτ1_not ⟨lt_of_not_ge h1, hle⟩
      have hα_mono : ∀ j : ℕ, W.h ≤ (s (τ_1 + j)).1 * μ_sq := by
        intro j; induction j with
        | zero => exact hu_τ1.le
        | succ j ih => exact ih.trans (mul_le_mul_of_nonneg_right (hpos_inv (τ_1 + j)).2.1 hμ.le)
      obtain ⟨k_2, hk2_not, _⟩ := first_hit_of_bounded_step
        (fun j => ε_goal < bareDepthScalarLoss W k z_2 β μ_sq (s (τ_1 + j)))
        (fun j => (s (τ_1 + j)).2) (B := 1 / (ε_goal * Δ_1)) (δ := (η / 2) * q_min * Δ_1)
        (hδ.le.trans (hpos_inv τ_1).2.2.1) (by positivity) fun j hgt => by
          set t := τ_1 + j
          have huh_ge := hα_mono j
          have hu_k_ge := bareDepthSignalAmp_phase2_ge W hΔr_pos huh_ge (k + 1)
          unfold bareDepthScalarLoss at hgt
          obtain ⟨hq_lb, hf_ub⟩ := residual_and_logit_of_sym_loss_gt hε_pos hgt
          set u := bareDepthSignalAmp W z_2 β ((s t).1 * μ_sq)
          have hΔ_le : Δ_1 ≤ W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1)) := by
            linarith [hgap,
              W.hσ_mono (z_2 + W.h) (z_2 + u (k + 1)) (by linarith),
              W.hσ_mono (z_2 - u (k + 1)) (z_2 - W.h) (by linarith)]
          have hv_nn : 0 ≤ (s t).2 := hδ.le.trans (hpos_inv t).2.2.1
          have hvb : (s t).2 ≤ 1 / (ε_goal * Δ_1) := by
            rw [le_div_iff₀ (mul_pos hε_pos hΔ1)]
            have hvf : (s t).2 * Δ_1 < 1 / ε_goal :=
              lt_of_le_of_lt (mul_le_mul_of_nonneg_left hΔ_le hv_nn) hf_ub
            have := (lt_div_iff₀ hε_pos).mp hvf; linarith
          refine ⟨hvb, ?_⟩
          have hstep_v : (η / 2) * q_min * Δ_1 ≤ (s (t + 1)).2 - (s t).2 := by
            have heq : (s (t + 1)).2 - (s t).2 =
                (η / 2) * logisticResidual ((s t).2 * (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1)))) *
                  (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1))) := by
              change (bareDepthSeqStep W k z_2 β μ_sq η (s t)).2 - (s t).2 = _
              unfold bareDepthSeqStep; ring
            rw [heq]
            have hm := mul_le_mul hq_lb hΔ_le hΔ1.le (logisticResidual_bounds _).1.le
            nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ η / 2)]
          rw [show τ_1 + (j + 1) = t + 1 by dsimp [t]; omega]
          linarith
      exact ⟨τ_1 + k_2, le_of_not_gt hk2_not⟩
  refine ⟨Nat.find hex_loss, Nat.find_spec hex_loss, ?_⟩
  set τ := Nat.find hex_loss
  by_cases hall_le : ∀ r_s < τ, (s r_s).1 * μ_sq ≤ W.h
  · have hbal_τ := bareDepthSeq_balance W k hgap hΔr_pos hw_eq hw_min hμ hδ hη0 hηm τ hall_le
    have hloss_τ : bareDepthScalarLoss W k z_2 β μ_sq (s τ) ≤ ε_goal := Nat.find_spec hex_loss
    unfold bareDepthScalarLoss at hloss_τ
    have hmarg := margin_lb_of_sym_loss_le hloss_τ
    set uτ := bareDepthSignalAmp W z_2 β ((s τ).1 * μ_sq)
    have hu_nn : 0 ≤ uτ (k + 1) :=
      bareDepthSignalAmp_nonneg W z_2 β _ hβ_pos.le (mul_nonneg (hδ.le.trans (hpos_inv τ).1) hμ.le) (k + 1)
    have hlip := bareDepth_sig_lip W k z_2 β μ_sq (s τ).1 hβ_pos.le hμ.le (hδ.le.trans (hpos_inv τ).1)
    change W.σ (z_2 + uτ (k + 1)) - W.σ (z_2 - uτ (k + 1)) ≤ 2 * L_eff * (s τ).1 at hlip
    have hv_ub : (s τ).2 ≤ (s τ).1 / γ_bal := (le_div_iff₀ hγ_pos).mpr (by linarith)
    have hprod : 2 * (Real.log 2 - ε_goal) ≤ (2 * L_eff / γ_bal) * (s τ).1 ^ 2 := by
      calc 2 * (Real.log 2 - ε_goal)
          ≤ (s τ).2 * (W.σ (z_2 + uτ (k + 1)) - W.σ (z_2 - uτ (k + 1))) := hmarg
        _ ≤ ((s τ).1 / γ_bal) * (2 * L_eff * (s τ).1) :=
            mul_le_mul hv_ub hlip (sub_nonneg.mpr (W.hσ_mono _ _ (by linarith)))
              (div_nonneg (hδ.le.trans (hpos_inv τ).1) hγ_pos.le)
        _ = (2 * L_eff / γ_bal) * (s τ).1 ^ 2 := by field_simp [hγ_pos.ne']
    have hsq_lb : γ_bal * (Real.log 2 - ε_goal) / L_eff ≤ (s τ).1 ^ 2 := by
      rw [div_le_iff₀ hL_eff_pos]
      have hprod' : 2 * (Real.log 2 - ε_goal) ≤ (2 * L_eff * (s τ).1 ^ 2) / γ_bal :=
        hprod.trans_eq (by ring)
      have := (le_div_iff₀ hγ_pos).mp hprod'
      linarith
    have hsqrt_le := Real.sqrt_le_sqrt hsq_lb
    rw [Real.sqrt_sq (hδ.le.trans (hpos_inv τ).1)] at hsqrt_le
    exact (min_le_right _ _).trans hsqrt_le
  · have hex_s : ∃ r_s < τ, W.h < (s r_s).1 * μ_sq := by
      by_contra hno
      exact hall_le fun r_s hr => le_of_not_gt fun hgt => hno ⟨r_s, hr, hgt⟩
    obtain ⟨r_s, hrs_lt, hrs_gt⟩ := hex_s
    have hα_mono : ∀ a b : ℕ, a ≤ b → (s a).1 ≤ (s b).1 := by
      intro a b hab; induction hab with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (hpos_inv _).2.1
    have hu_τ : W.h ≤ (s τ).1 * μ_sq :=
      hrs_gt.le.trans (mul_le_mul_of_nonneg_right (hα_mono r_s τ hrs_lt.le) hμ.le)
    exact (min_le_left _ _).trans ((div_le_iff₀ hμ).mpr hu_τ)

end
end Paper.Library.CoherentFitting.PillarNecessity.OverlappingTwoLayerArrival
