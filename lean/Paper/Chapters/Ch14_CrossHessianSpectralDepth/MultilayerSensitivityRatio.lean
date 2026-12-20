module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.VanillaModels.VanillaModel
public import Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerRatioLaw
public import Paper.Library.CoherentFitting.SpectralAndHinges.RatioDischarge
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.TrunkDispersionDischarge
import Mathlib.Tactic

/-!
# `Paper.Chapters.Ch14_CrossHessianSpectralDepth.MultilayerSensitivityRatio`

Chapter 13 monograph theorems for arbitrary-depth vanilla CE-SGD sensitivity ratios and Random
Reshuffling (RR) trajectory discharge (`0 sorry`, `0 admit`, `0` Grönwall, `0` `η → 0`):
1. `vanilla_multilayer_one_step_ratio`: 1-step trunk-cancelling sensitivity ratio law.
2. `vanilla_multilayer_trajectory_ratio`: `T`-step trajectory telescoping ratio law.
3. `discharged_multilayer_rr_ratio`: fully discharged clean-valley RR CE-SGD ratio law.
4. `mislabeled_private_rr_ratio`: arbitrary-label / mislabeled private-sample RR ratio law.
5. `discharged_m2_valley_rotating_rr_ratio`: discharged `(M2)` rotating-axis RR ratio law.
6. `kink_straddling_zero_scale_obstruction_witness`: zero-scale kink-straddling obstruction witness.
-/

namespace Paper.Chapters.Ch14_CrossHessianSpectralDepth.MultilayerSensitivityRatio
open Paper.Library.Common.LinearAlgebra

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.VanillaModels.VanillaModel
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerRatioLaw
open Paper.Library.CoherentFitting.SpectralAndHinges.RatioDischarge
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.TrunkDispersionRatio
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.TrunkDispersionDischarge

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## 1. Theorems 15.6 & 15.7 — Vanilla Multilayer 1-Step & `T`-Step Sensitivity Ratio Laws -/

/-- **Theorem 15.6 (Arbitrary-Depth Vanilla CE-SGD 1-Step Trunk-Cancelling Ratio Law)**:
For an actual `L`-hidden-layer vanilla MLP (`(M2)` `OrderKJetMotherWavelet`, any depth `L`, any widths, any
biases, any `η > 0`), on a valley `U` containing private sample `s_*` with valley-mean sensitivity
`δ̄_0 ≠ 0` and relative within-valley sensitivity dispersion `≤ ε < 1`:
`η`, `m_b`, and the entire grown trunk norm `‖δ̄_0‖` cancel identically, yielding:
`‖(W_0⁺ - W_0) e_*‖ / ⟨u_hat, (W_0⁺ - W_0) e_coh⟩ ≤ (N_*(B) / N_U(B)) * (r_* / β_c) * ((1 + ε) / (1 - ε))`. -/
theorem vanilla_multilayer_one_step_ratio
    (arch : MLPArch) {n m_b : ℕ}
    (X : Fin n → Fin (arch.widths 0) → ℝ)
    (Y : Fin n → Fin (arch.widths (Fin.last (arch.depth + 1))))
    {η r_star β_c ε : ℝ} (hη : 0 < η) (hm_b : 0 < m_b)
    (hr : 0 < r_star) (hβ : 0 < β_c) (hε_lt : ε < 1)
    (B : Fin m_b → Fin n) (θ : MLPParams arch)
    (U : Finset (Fin n)) (hB_in_U : ∀ slot : Fin m_b, B slot ∈ U)
    (s_star : Fin n) (hs_in_U : s_star ∈ U)
    (e_star e_coh : Fin (arch.widths 0) → ℝ)
    (hpriv : ∀ s : Fin n, inputDot (X s) e_star = if s = s_star then r_star else 0)
    (hcoh : ∀ s ∈ U, β_c ≤ inputDot (X s) e_coh)
    (δ_bar : EuclideanSpace ℝ (Fin (arch.widths 1))) (hδ_ne : δ_bar ≠ 0)
    (hdisp : ∀ s ∈ U, ‖firstLayerSens arch θ (X s) (Y s) - δ_bar‖ ≤ ε * ‖δ_bar‖) :
    let u_hat : EuclideanSpace ℝ (Fin (arch.widths 1)) := (‖δ_bar‖⁻¹) • (-δ_bar)
    0 < inner ℝ u_hat (firstLayerStepAction arch X Y η B θ e_coh) ∧
    ‖firstLayerStepAction arch X Y η B θ e_star‖ /
      inner ℝ u_hat (firstLayerStepAction arch X Y η B θ e_coh) ≤
        ((batchHits B {s_star} : ℝ) / (batchHits B U : ℝ)) *
          (r_star / β_c) * ((1 + ε) / (1 - ε)) := by
  intro u_hat
  have hδ_pos : 0 < ‖δ_bar‖ := norm_pos_iff.mpr hδ_ne
  have hm_pos : (0 : ℝ) < (m_b : ℝ) := Nat.cast_pos.mpr hm_b
  have hhitsU : batchHits B U = m_b := by
    dsimp [batchHits]
    rw [Finset.filter_true_of_mem (fun slot _ => hB_in_U slot), Finset.card_univ, Fintype.card_fin]
  have hu_norm : ‖u_hat‖ = 1 := by
    dsimp [u_hat]
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ_pos),
      inv_mul_cancel₀ (ne_of_gt hδ_pos)]
  have halign : 1 * ‖δ_bar‖ ≤ inner ℝ u_hat (-δ_bar) := by
    dsimp [u_hat]
    rw [inner_smul_left, real_inner_self_eq_norm_sq, norm_neg]
    simp only [conj_trivial]
    have hcalc : ‖δ_bar‖⁻¹ * ‖δ_bar‖ ^ 2 = 1 * ‖δ_bar‖ := by
      field_simp
    linarith
  have hnum := private_step_norm_le arch X Y hη hm_b hr B θ s_star e_star hpriv δ_bar
    (hdisp s_star hs_in_U)
  have hden := coherent_step_inner_ge arch X Y hη hm_b hβ hε_lt B θ U hB_in_U e_coh hcoh
    u_hat δ_bar hu_norm halign hdisp
  have hden_lb_pos : 0 < (η / (m_b : ℝ)) * (batchHits B U : ℝ) * β_c * (1 - ε) * ‖δ_bar‖ := by
    rw [hhitsU]
    have h1 : 0 < 1 - ε := sub_pos.mpr hε_lt
    positivity
  have hden_pos : 0 < inner ℝ u_hat (firstLayerStepAction arch X Y η B θ e_coh) :=
    lt_of_lt_of_le hden_lb_pos hden
  refine ⟨hden_pos, ?_⟩
  have hdiv_le :
      ‖firstLayerStepAction arch X Y η B θ e_star‖ /
        inner ℝ u_hat (firstLayerStepAction arch X Y η B θ e_coh) ≤
      ((η / (m_b : ℝ)) * (batchHits B {s_star} : ℝ) * r_star * (1 + ε) * ‖δ_bar‖) /
        ((η / (m_b : ℝ)) * (batchHits B U : ℝ) * β_c * (1 - ε) * ‖δ_bar‖) := by
    calc ‖firstLayerStepAction arch X Y η B θ e_star‖ /
          inner ℝ u_hat (firstLayerStepAction arch X Y η B θ e_coh)
        ≤ ((η / (m_b : ℝ)) * (batchHits B {s_star} : ℝ) * r_star * (1 + ε) * ‖δ_bar‖) /
            inner ℝ u_hat (firstLayerStepAction arch X Y η B θ e_coh) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
      _ ≤ ((η / (m_b : ℝ)) * (batchHits B {s_star} : ℝ) * r_star * (1 + ε) * ‖δ_bar‖) /
            ((η / (m_b : ℝ)) * (batchHits B U : ℝ) * β_c * (1 - ε) * ‖δ_bar‖) :=
          div_le_div_of_nonneg_left
            (le_trans (norm_nonneg _) hnum) hden_lb_pos hden
  refine le_trans hdiv_le (le_of_eq ?_)
  have hη0 : η ≠ 0 := ne_of_gt hη
  have hm0 : (m_b : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hδ0 : ‖δ_bar‖ ≠ 0 := ne_of_gt hδ_pos
  have hβ0 : β_c ≠ 0 := ne_of_gt hβ
  have hε0 : 1 - ε ≠ 0 := ne_of_gt (sub_pos.mpr hε_lt)
  rw [hhitsU]
  field_simp

/-- **Theorem 15.7 (Arbitrary-Depth Vanilla CE-SGD `T`-Step Trajectory Ratio Law)**:
Along ANY `T`-step trajectory `θ : Fin T → MLPParams arch` and mini-batch sequence
`B : Fin T → Fin m_b → Fin n` (zero Grönwall, zero `L`-th power blowup, zero `hw_step`),
the cumulative `T`-step private-to-coherent ratio obeys:
`‖∑_t ΔW_0^{(t)} e_*‖ / ⟨u_hat, ∑_t ΔW_0^{(t)} e_coh⟩ ≤ θ_draw * (r_* / β_c) * ((1 + ε) / (c_ang - ε))`. -/
theorem vanilla_multilayer_trajectory_ratio
    (arch : MLPArch) {n m_b T : ℕ}
    (X : Fin n → Fin (arch.widths 0) → ℝ)
    (Y : Fin n → Fin (arch.widths (Fin.last (arch.depth + 1))))
    {η r_star β_c c_ang ε θ_draw : ℝ}
    (hη : 0 < η) (hm_b : 0 < m_b) (hr : 0 < r_star) (hβ : 0 < β_c)
    (hε_nn : 0 ≤ ε) (hε_lt : ε < c_ang)
    (B : Fin T → Fin m_b → Fin n) (θ : Fin T → MLPParams arch)
    (U : Finset (Fin n)) (hB_in_U : ∀ t slot, B t slot ∈ U)
    (s_star : Fin n) (hs_in_U : s_star ∈ U)
    (e_star e_coh : Fin (arch.widths 0) → ℝ)
    (hpriv : ∀ s : Fin n, inputDot (X s) e_star = if s = s_star then r_star else 0)
    (hcoh : ∀ s ∈ U, β_c ≤ inputDot (X s) e_coh)
    (u_hat : EuclideanSpace ℝ (Fin (arch.widths 1))) (hu_norm : ‖u_hat‖ = 1)
    (δ_bar : Fin T → EuclideanSpace ℝ (Fin (arch.widths 1)))
    (halign : ∀ t : Fin T, c_ang * ‖δ_bar t‖ ≤ inner ℝ u_hat (-δ_bar t))
    (hdisp : ∀ t : Fin T, ∀ s ∈ U,
      ‖firstLayerSens arch (θ t) (X s) (Y s) - δ_bar t‖ ≤ ε * ‖δ_bar t‖)
    (hclock_pos : 0 < ∑ t : Fin T, (η / (m_b : ℝ)) * (batchHits (B t) U : ℝ) * ‖δ_bar t‖)
    (hdraw : ∑ t : Fin T, (η / (m_b : ℝ)) * (batchHits (B t) {s_star} : ℝ) * ‖δ_bar t‖ ≤
      θ_draw * ∑ t : Fin T, (η / (m_b : ℝ)) * (batchHits (B t) U : ℝ) * ‖δ_bar t‖) :
    let Δ_priv := ∑ t : Fin T, firstLayerStepAction arch X Y η (B t) (θ t) e_star
    let Δ_coh  := ∑ t : Fin T, firstLayerStepAction arch X Y η (B t) (θ t) e_coh
    0 < inner ℝ u_hat Δ_coh ∧
    ‖Δ_priv‖ / inner ℝ u_hat Δ_coh ≤ θ_draw * (r_star / β_c) * ((1 + ε) / (c_ang - ε)) := by
  intro Δ_priv Δ_coh
  set C_U := ∑ t : Fin T, (η / (m_b : ℝ)) * (batchHits (B t) U : ℝ) * ‖δ_bar t‖
  set C_p := ∑ t : Fin T, (η / (m_b : ℝ)) * (batchHits (B t) {s_star} : ℝ) * ‖δ_bar t‖
  have hpriv_le : ‖Δ_priv‖ ≤ r_star * (1 + ε) * C_p := by
    calc ‖Δ_priv‖
        ≤ ∑ t : Fin T, ‖firstLayerStepAction arch X Y η (B t) (θ t) e_star‖ :=
          norm_sum_le _ _
      _ ≤ ∑ t : Fin T,
            (η / (m_b : ℝ)) * (batchHits (B t) {s_star} : ℝ) * r_star * (1 + ε) * ‖δ_bar t‖ :=
          Finset.sum_le_sum fun t _ =>
            private_step_norm_le arch X Y hη hm_b hr (B t) (θ t) s_star e_star hpriv
              (δ_bar t) (hdisp t s_star hs_in_U)
      _ = r_star * (1 + ε) * C_p := by
          dsimp [C_p]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
  have hpriv_le' : ‖Δ_priv‖ ≤ θ_draw * r_star * (1 + ε) * C_U := by
    have hfac : 0 ≤ r_star * (1 + ε) := by positivity
    calc ‖Δ_priv‖ ≤ r_star * (1 + ε) * C_p := hpriv_le
      _ ≤ r_star * (1 + ε) * (θ_draw * C_U) := mul_le_mul_of_nonneg_left hdraw hfac
      _ = θ_draw * r_star * (1 + ε) * C_U := by ring
  have hcoh_ge : β_c * (c_ang - ε) * C_U ≤ inner ℝ u_hat Δ_coh := by
    dsimp [Δ_coh]
    rw [inner_sum]
    calc β_c * (c_ang - ε) * C_U
        = ∑ t : Fin T,
            (η / (m_b : ℝ)) * (batchHits (B t) U : ℝ) * β_c * (c_ang - ε) * ‖δ_bar t‖ := by
          dsimp [C_U]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ ∑ t : Fin T, inner ℝ u_hat (firstLayerStepAction arch X Y η (B t) (θ t) e_coh) :=
          Finset.sum_le_sum fun t _ =>
            coherent_step_inner_ge arch X Y hη hm_b hβ hε_lt (B t) (θ t) U (hB_in_U t)
              e_coh hcoh u_hat (δ_bar t) hu_norm (halign t) (hdisp t)
  have hden_lb_pos : 0 < β_c * (c_ang - ε) * C_U := by
    have hgap : 0 < c_ang - ε := sub_pos.mpr hε_lt
    positivity
  have hden_pos : 0 < inner ℝ u_hat Δ_coh := lt_of_lt_of_le hden_lb_pos hcoh_ge
  refine ⟨hden_pos, ?_⟩
  have hdiv_le :
      ‖Δ_priv‖ / inner ℝ u_hat Δ_coh ≤
        (θ_draw * r_star * (1 + ε) * C_U) / (β_c * (c_ang - ε) * C_U) := by
    calc ‖Δ_priv‖ / inner ℝ u_hat Δ_coh
        ≤ (θ_draw * r_star * (1 + ε) * C_U) / inner ℝ u_hat Δ_coh :=
          div_le_div_of_nonneg_right hpriv_le' (le_of_lt hden_pos)
      _ ≤ (θ_draw * r_star * (1 + ε) * C_U) / (β_c * (c_ang - ε) * C_U) :=
          div_le_div_of_nonneg_left (le_trans (norm_nonneg _) hpriv_le') hden_lb_pos hcoh_ge
  refine le_trans hdiv_le (le_of_eq ?_)
  have hCU0 : C_U ≠ 0 := ne_of_gt hclock_pos
  have hβ0 : β_c ≠ 0 := ne_of_gt hβ
  have hgap0 : c_ang - ε ≠ 0 := ne_of_gt (sub_pos.mpr hε_lt)
  field_simp

/-! ## 2. Theorems 15.8 & 15.8b — Discharged Multilayer RR CE-SGD Ratio Laws -/

/-- **Master Theorem 15.8 (Fully Discharged Arbitrary-Depth Vanilla `(M2)` RR CE-SGD Ratio Law)** -/
theorem discharged_multilayer_rr_ratio
    (arch : MLPArch) (hC : arch.widths (Fin.last (arch.depth + 1)) = 2)
    {n m_b K E : ℕ} (hm_b : 0 < m_b) (hK : 0 < K) (hE : 0 < E)
    (X : Fin n → Fin (arch.widths 0) → ℝ) (y o : Fin (arch.widths (Fin.last (arch.depth + 1))))
    (hyo : o ≠ y) (Y : Fin n → Fin (arch.widths (Fin.last (arch.depth + 1))))
    (U : Finset (Fin n)) (hY_pure : ∀ s ∈ U, Y s = y)
    {η r_star β_c Δ κ_ep : ℝ} (hη : 0 < η) (hr : 0 < r_star) (hβ : 0 < β_c)
    (hΔ_nn : 0 ≤ Δ) (hΔ_lt : Real.exp Δ < 2)
    (B : Fin E → Fin K → Fin m_b → Fin n) (θ : Fin E → Fin K → MLPParams arch)
    (hU_ne : U.Nonempty) (hB_in_U : ∀ e b slot, B e b slot ∈ U)
    (s_star : Fin n) (hs_in_U : s_star ∈ U)
    (hRR_once : ∀ e : Fin E, ∑ b : Fin K, batchHits (B e b) {s_star} ≤ 1)
    (e_star e_coh : Fin (arch.widths 0) → ℝ)
    (hpriv : ∀ s : Fin n, inputDot (X s) e_star = if s = s_star then r_star else 0)
    (hcoh : ∀ s ∈ U, β_c ≤ inputDot (X s) e_coh)
    (gateMask : Fin E → Fin K → (k : Fin arch.depth) → Fin (arch.widths k.castSucc.succ) → ℝ)
    (hmask : ∀ e b, ∀ s ∈ U, ∀ (k : Fin arch.depth) (r : Fin (arch.widths k.castSucc.succ)),
      Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.symSecant arch.act.σ arch.act.h (preAct arch (θ e b) (X s) k.castSucc r) = gateMask e b k r)
    (htrunk_ne : ∀ e b, firstLayerTrunkVec arch (θ e b) (gateMask e b) y ≠ 0)
    (hspread : ∀ e b, ∀ s ∈ U, ∀ s' ∈ U,
      |(forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1)) y -
          forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1)) o) -
       (forwardActs arch (θ e b) (X s') (Fin.last (arch.depth + 1)) y -
          forwardActs arch (θ e b) (X s') (Fin.last (arch.depth + 1)) o)| ≤ Δ)
    (hκ_ep : ∀ e b₁ b₂,
      let ω := fun b s => binResid (forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1))) y
      let ω_bar := fun b => (U.card : ℝ)⁻¹ * ∑ s ∈ U, ω b s
      ‖(-ω_bar b₁) • firstLayerTrunkVec arch (θ e b₁) (gateMask e b₁) y‖ ≤
        κ_ep * ‖(-ω_bar b₂) • firstLayerTrunkVec arch (θ e b₂) (gateMask e b₂) y‖) :
    let ω := fun e b s => binResid (forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1))) y
    let ω_bar := fun e b => (U.card : ℝ)⁻¹ * ∑ s ∈ U, ω e b s
    let δ_bar := fun e b => (-ω_bar e b) • firstLayerTrunkVec arch (θ e b) (gateMask e b) y
    let u_hat := fun e b => (‖δ_bar e b‖⁻¹) • (-δ_bar e b)
    let Δ_priv := ∑ e : Fin E, ∑ b : Fin K, firstLayerStepAction arch X Y η (B e b) (θ e b) e_star
    let W_coh  := ∑ e : Fin E, ∑ b : Fin K,
      inner ℝ (u_hat e b) (firstLayerStepAction arch X Y η (B e b) (θ e b) e_coh)
    0 < W_coh ∧ ‖Δ_priv‖ / W_coh ≤
      (κ_ep / ((K : ℝ) * (m_b : ℝ))) * (r_star / β_c) * (Real.exp Δ / (2 - Real.exp Δ)) := by
  refine discharged_rr_ratio_core arch hC hm_b hm_b hK hE X y o hyo Y U hY_pure hη hr hβ hΔ_nn
    hΔ_lt (Real.exp_nonneg Δ) B θ hU_ne
    (fun e b => by dsimp [batchHits]; rw [Finset.filter_true_of_mem (fun slot _ => hB_in_U e b slot),
      Finset.card_univ, Fintype.card_fin])
    s_star hRR_once e_star e_coh hpriv hcoh
    (fun e b slot hnot => absurd (hB_in_U e b slot) hnot) gateMask hmask htrunk_ne hspread
    (fun e b => by
      dsimp only; rw [hY_pure s_star hs_in_U]
      have hD := (valley_relative_dispersion_le arch hC X y o hyo (θ e b) (gateMask e b) U hU_ne
        (hmask e b) hΔ_nn (hspread e b)).2 s_star hs_in_U
      set δ := (-((U.card : ℝ)⁻¹ * ∑ s ∈ U,
        binResid (forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1))) y)) •
        firstLayerTrunkVec arch (θ e b) (gateMask e b) y
      have htri := norm_add_le δ (firstLayerSens arch (θ e b) (X s_star) y - δ)
      rw [add_sub_cancel] at htri; linarith) hκ_ep

/-- **Theorem 15.8b (Mislabeled / Arbitrary-Label Private Sample RR Ratio Law)**:
Regardless of whether `Y s_star = y` or `Y s_star = o ≠ y` (mislabeled), `0 < W_coh` and
`‖Δ_priv‖ / W_coh ≤ (κ_ep / (ω_min * K * m_clean)) * (r_star / β_c) * (1 / (2 - exp Δ))`. -/
theorem mislabeled_private_rr_ratio
    (arch : MLPArch) (hC : arch.widths (Fin.last (arch.depth + 1)) = 2)
    {n m_b m_clean K E : ℕ} (hm_b : 0 < m_b) (hm_clean : 0 < m_clean) (hK : 0 < K) (hE : 0 < E)
    (X : Fin n → Fin (arch.widths 0) → ℝ) (y o : Fin (arch.widths (Fin.last (arch.depth + 1))))
    (hyo : o ≠ y) (Y : Fin n → Fin (arch.widths (Fin.last (arch.depth + 1))))
    (U : Finset (Fin n)) (hY_pure : ∀ s ∈ U, Y s = y)
    {η r_star β_c Δ ω_min κ_ep : ℝ} (hη : 0 < η) (hr : 0 < r_star) (hβ : 0 < β_c)
    (hΔ_nn : 0 ≤ Δ) (hΔ_lt : Real.exp Δ < 2) (hω_min_pos : 0 < ω_min)
    (B : Fin E → Fin K → Fin m_b → Fin n) (θ : Fin E → Fin K → MLPParams arch)
    (hU_ne : U.Nonempty) (hB_clean : ∀ e b, m_clean ≤ batchHits (B e b) U)
    (s_star : Fin n) (hRR_once : ∀ e : Fin E, ∑ b : Fin K, batchHits (B e b) {s_star} ≤ 1)
    (e_star e_coh : Fin (arch.widths 0) → ℝ)
    (hpriv : ∀ s : Fin n, inputDot (X s) e_star = if s = s_star then r_star else 0)
    (hcoh : ∀ s ∈ U, β_c ≤ inputDot (X s) e_coh)
    (hcoh_out : ∀ s : Fin n, s ∉ U → inputDot (X s) e_coh = 0)
    (gateMask : Fin E → Fin K → (k : Fin arch.depth) → Fin (arch.widths k.castSucc.succ) → ℝ)
    (hmask : ∀ e b s, (s ∈ U ∨ s = s_star) →
      ∀ (k : Fin arch.depth) (r : Fin (arch.widths k.castSucc.succ)),
        Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.symSecant arch.act.σ arch.act.h (preAct arch (θ e b) (X s) k.castSucc r) = gateMask e b k r)
    (htrunk_ne : ∀ e b, firstLayerTrunkVec arch (θ e b) (gateMask e b) y ≠ 0)
    (hspread : ∀ e b, ∀ s ∈ U, ∀ s' ∈ U,
      |(forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1)) y -
          forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1)) o) -
       (forwardActs arch (θ e b) (X s') (Fin.last (arch.depth + 1)) y -
          forwardActs arch (θ e b) (X s') (Fin.last (arch.depth + 1)) o)| ≤ Δ)
    (hω_floor : ∀ e b, ω_min ≤ (U.card : ℝ)⁻¹ * ∑ s ∈ U,
      binResid (forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1))) y)
    (hκ_ep : ∀ e b₁ b₂,
      let ω := fun b s => binResid (forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1))) y
      let ω_bar := fun b => (U.card : ℝ)⁻¹ * ∑ s ∈ U, ω b s
      ‖(-ω_bar b₁) • firstLayerTrunkVec arch (θ e b₁) (gateMask e b₁) y‖ ≤
        κ_ep * ‖(-ω_bar b₂) • firstLayerTrunkVec arch (θ e b₂) (gateMask e b₂) y‖) :
    let ω := fun e b s => binResid (forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1))) y
    let ω_bar := fun e b => (U.card : ℝ)⁻¹ * ∑ s ∈ U, ω e b s
    let δ_bar := fun e b => (-ω_bar e b) • firstLayerTrunkVec arch (θ e b) (gateMask e b) y
    let u_hat := fun e b => (‖δ_bar e b‖⁻¹) • (-δ_bar e b)
    let Δ_priv := ∑ e : Fin E, ∑ b : Fin K, firstLayerStepAction arch X Y η (B e b) (θ e b) e_star
    let W_coh  := ∑ e : Fin E, ∑ b : Fin K,
      inner ℝ (u_hat e b) (firstLayerStepAction arch X Y η (B e b) (θ e b) e_coh)
    0 < W_coh ∧ ‖Δ_priv‖ / W_coh ≤
      (κ_ep / (ω_min * (K : ℝ) * (m_clean : ℝ))) * (r_star / β_c) * (1 / (2 - Real.exp Δ)) := by
  have hcore := discharged_rr_ratio_core arch hC hm_b hm_clean hK hE X y o hyo Y U hY_pure hη hr
    hβ hΔ_nn hΔ_lt (inv_pos.mpr hω_min_pos).le B θ hU_ne hB_clean s_star hRR_once e_star e_coh
    hpriv hcoh (fun e b slot hnot => hcoh_out (B e b slot) hnot) gateMask
    (fun e b s hs => hmask e b s (Or.inl hs)) htrunk_ne hspread
    (fun e b => by
      dsimp only
      set ωb := (U.card : ℝ)⁻¹ * ∑ s ∈ U,
        binResid (forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1))) y
      have hω_pos : 0 < ωb := lt_of_lt_of_le hω_min_pos (hω_floor e b)
      rw [firstLayerSens_eq_neg_binResid_smul_trunk arch hC (θ e b) (gateMask e b) (X s_star)
        (Y s_star) (hmask e b s_star (Or.inr rfl)), norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (binResid_pos hC _ _),
        norm_firstLayerTrunkVec_eq arch hC (θ e b) (gateMask e b) (Y s_star) y,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hω_pos]
      calc binResid (forwardActs arch (θ e b) (X s_star) (Fin.last (arch.depth + 1))) (Y s_star) *
            ‖firstLayerTrunkVec arch (θ e b) (gateMask e b) y‖
          ≤ 1 * ‖firstLayerTrunkVec arch (θ e b) (gateMask e b) y‖ :=
            mul_le_mul_of_nonneg_right (binResid_le_one hC _ _) (norm_nonneg _)
        _ = ωb⁻¹ * (ωb * ‖firstLayerTrunkVec arch (θ e b) (gateMask e b) y‖) := by
            rw [one_mul, inv_mul_cancel_left₀ hω_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ hω_min_pos (hω_floor e b)) (by positivity))
    hκ_ep
  refine ⟨hcore.1, le_trans hcore.2 (le_of_eq ?_)⟩
  have hω0 : ω_min ≠ 0 := hω_min_pos.ne'; have h20 : 2 - Real.exp Δ ≠ 0 := (sub_pos.mpr hΔ_lt).ne'
  field_simp

/-! ## 3. Discharged `(M2)` Valley Rotating-Axis RR Ratio & Kink-Straddling Obstruction -/

/-- **Discharged `OrderKJetMotherWavelet` Valley Rotating-Axis Random-Reshuffling Ratio Theorem**:
Derives Lipschitzness, bounded slope, and anchor slope stability (`K_slope = W.L_σ / W.h`) directly from `W`. -/
theorem discharged_m2_valley_rotating_rr_ratio (W : OrderKJetMotherWavelet)
    {E K m_b m_clean k L C : ℕ} (hE : 0 < E) (hK : 0 < K) (hmb : 0 < m_b) (hmclean : 0 < m_clean)
    (hk : 0 < k) (hL : 1 ≤ L) {widths : Fin (L + 1) → ℕ}
    (layers : Fin E → Fin K → ∀ j : Fin L, M2AffineLayer (widths j.castSucc) (widths j.succ))
    (readout : Fin E → Fin K → M2AffineLayer (widths (Fin.last L)) C) (Λ_bar : Fin (L + 1) → ℝ) (v_L : Fin C → ℝ)
    (x : Fin E → Fin K → Fin k → (Fin (widths 0) → ℝ)) (x_ref : Fin E → Fin K → (Fin (widths 0) → ℝ))
    (q : Fin E → Fin K → Fin k → ℝ) (slotIdx : Fin E → Fin K → Fin m_clean → Fin k) (hits_star : Fin E → Fin K → ℕ)
    (step_priv_clean step_priv_mis : Fin E → Fin K → (Fin (widths (⟨0, hL⟩ : Fin L).succ) → ℝ))
    {R_V τ_min q_min η r_star β_c ω_min : ℝ}
    (_hRV : 0 ≤ R_V) (hτ_min : 0 < τ_min) (hq_min : 0 < q_min)
    (hη : 0 < η) (hr_star : 0 < r_star) (hβ_c : 0 < β_c) (hω : 0 < ω_min) (hΛ_nn : ∀ j : Fin (L + 1), 0 ≤ Λ_bar j)
    (hW_op : ∀ e b (j : Fin L), IsOpBoundedLayer (layers e b j) (Λ_bar j.castSucc))
    (hread_op : ∀ e b, IsOpBoundedLayer (readout e b) (Λ_bar (Fin.last L)))
    (hball : ∀ e b i, vecNorm (x e b i - x_ref e b) ≤ R_V)
    (hτ_floor : ∀ e b, τ_min ≤ vecNorm (valleyVecMean fun i =>
      trunkZero W.σ (symSecant W.σ W.h) hL (layers e b) (readout e b) v_L (x e b i)))
    (hq_range : ∀ e b, ∃ q_lo : ℝ, q_min ≤ q_lo ∧ ∀ i : Fin k, q_lo ≤ q e b i ∧
      q e b i ≤ Real.exp (2 * mLogitBound W.L_σ Λ_bar v_L * R_V) * q_lo ∧ q e b i ≤ 1)
    (hhits : ∀ e, ∑ b : Fin K, hits_star e b ≤ 1)
    (hbudget : Real.exp (2 * mLogitBound W.L_σ Λ_bar v_L * R_V) *
      (1 + (2 * mTrunkBound (W.L_σ / W.h) W.L_σ Λ_bar v_L * R_V) / τ_min) < 2)
    (hpriv_clean : ∀ e b, vecNorm (step_priv_clean e b) ≤ (η / (m_b : ℝ)) * (hits_star e b : ℝ) * r_star *
      ((Real.exp (2 * mLogitBound W.L_σ Λ_bar v_L * R_V) *
        (1 + (2 * mTrunkBound (W.L_σ / W.h) W.L_σ Λ_bar v_L * R_V) / τ_min)) *
        vecNorm (valleyScalarMean (q e b) •
          valleyVecMean (fun i => trunkZero W.σ (symSecant W.σ W.h) hL (layers e b) (readout e b) v_L (x e b i)))))
    (hpriv_mis : ∀ e b, vecNorm (step_priv_mis e b) ≤ (η / (m_b : ℝ)) * (hits_star e b : ℝ) * r_star *
      ((1 / ω_min) * vecNorm (valleyScalarMean (q e b) •
        valleyVecMean (fun i => trunkZero W.σ (symSecant W.σ W.h) hL (layers e b) (readout e b) v_L (x e b i))))) :
    let s : ℝ → ℝ := symSecant W.σ W.h
    let Δ_val := 2 * mLogitBound W.L_σ Λ_bar v_L * R_V
    let η_gate := (2 * mTrunkBound (W.L_σ / W.h) W.L_σ Λ_bar v_L * R_V) / τ_min
    let κ_ep := tauMaxBound W.L_σ Λ_bar v_L / (q_min * τ_min)
    let τ_eb := fun e b i => trunkZero W.σ s hL (layers e b) (readout e b) v_L (x e b i)
    let g_bar := fun e b => valleyScalarMean (q e b) • valleyVecMean (τ_eb e b)
    let work_coh := fun e b => ∑ s_idx : Fin m_clean, (η / (m_b : ℝ)) * β_c *
      ((q e b (slotIdx e b s_idx) • τ_eb e b (slotIdx e b s_idx)) ⬝ᵥ unitCoherentAxis (g_bar e b))
    (∀ e b (i₁ i₂ : Fin k), |v_L ⬝ᵥ (trunkLogits W.σ (layers e b) (readout e b) (x e b i₁) -
        trunkLogits W.σ (layers e b) (readout e b) (x e b i₂))| ≤ Δ_val) ∧
      vecNorm (∑ e : Fin E, ∑ b : Fin K, step_priv_clean e b) / (∑ e : Fin E, ∑ b : Fin K, work_coh e b) ≤
        (κ_ep / ((K : ℝ) * (m_clean : ℝ))) * (r_star / β_c) * ((Real.exp Δ_val * (1 + η_gate)) / (2 - Real.exp Δ_val * (1 + η_gate))) ∧
      vecNorm (∑ e : Fin E, ∑ b : Fin K, step_priv_mis e b) / (∑ e : Fin E, ∑ b : Fin K, work_coh e b) ≤
        (κ_ep / ((K : ℝ) * (m_clean : ℝ))) * (r_star / β_c) * ((1 / ω_min) / (2 - Real.exp Δ_val * (1 + η_gate))) := by
  intro s Δ_val η_gate κ_ep τ_eb g_bar work_coh
  let L_σ := W.L_σ; let K_slope := W.L_σ / W.h; let σ := W.σ
  have hL_σ : 0 ≤ L_σ := W.hL_pos.le; have hK_slope : 0 ≤ K_slope := div_nonneg W.hL_pos.le W.hh_pos.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hML_nn : 0 ≤ mLogitBound L_σ Λ_bar v_L := mul_nonneg (mul_nonneg (vecNorm_nonneg _) (pow_nonneg hL_σ _))
    (Finset.prod_nonneg fun _ _ => hΛ_nn _)
  have hMT_nn : 0 ≤ mTrunkBound K_slope L_σ Λ_bar v_L :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK_slope (vecNorm_nonneg _)) (pow_nonneg hL_σ _))
      (Finset.prod_nonneg fun _ _ => hΛ_nn _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hL_σ _) (Finset.prod_nonneg fun _ _ => hΛ_nn _))
  have hΔ_nn : 0 ≤ Δ_val := by dsimp [Δ_val]; positivity
  have hη_gate_nn : 0 ≤ η_gate := by dsimp [η_gate]; positivity
  have hsample : ∀ e b (i : Fin k),
      |v_L ⬝ᵥ (trunkLogits σ (layers e b) (readout e b) (x e b i) -
        trunkLogits σ (layers e b) (readout e b) (x_ref e b))| ≤ mLogitBound L_σ Λ_bar v_L * R_V ∧
      vecNorm (τ_eb e b i) ≤ tauMaxBound L_σ Λ_bar v_L ∧
      vecNorm (τ_eb e b i - trunkZero σ s hL (layers e b) (readout e b) v_L (x_ref e b)) ≤
        mTrunkBound K_slope L_σ Λ_bar v_L * R_V := fun e b i => by
    obtain ⟨hm, htmax, htlip⟩ := multilayer_m2_anchor_trunk_and_margin_lipschitz W hL (layers e b) (readout e b)
      Λ_bar v_L hΛ_nn (hW_op e b) (hread_op e b) (x e b i) (x_ref e b)
    exact ⟨hm.trans (mul_le_mul_of_nonneg_left (hball e b i) hML_nn), htmax,
      htlip.trans (mul_le_mul_of_nonneg_left (hball e b i) hMT_nn)⟩
  have hspread : ∀ e b (i₁ i₂ : Fin k), |v_L ⬝ᵥ (trunkLogits σ (layers e b) (readout e b) (x e b i₁) -
      trunkLogits σ (layers e b) (readout e b) (x e b i₂))| ≤ Δ_val := fun e b i₁ i₂ => by
    set f := trunkLogits σ (layers e b) (readout e b)
    rw [show v_L ⬝ᵥ (f (x e b i₁) - f (x e b i₂)) =
      v_L ⬝ᵥ (f (x e b i₁) - f (x_ref e b)) - v_L ⬝ᵥ (f (x e b i₂) - f (x_ref e b)) by
      simp [dotProduct, mul_sub, Finset.sum_sub_distrib]]
    exact (abs_sub _ _).trans (by dsimp [Δ_val]; linarith [(hsample e b i₁).1, (hsample e b i₂).1])
  have hτ_disp : ∀ e b (i : Fin k),
      vecNorm (τ_eb e b i - valleyVecMean (τ_eb e b)) ≤ η_gate * vecNorm (valleyVecMean (τ_eb e b)) := fun e b i => by
    set τ_ref := trunkZero σ s hL (layers e b) (readout e b) v_L (x_ref e b)
    have hmean_ub := valleyVecMean_norm_le hk _ fun j => (hsample e b j).2.2
    have hmeq : valleyVecMean (τ_eb e b) - τ_ref = valleyVecMean (fun j => τ_eb e b j - τ_ref) := by
      ext r; unfold valleyVecMean; simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hk_pos.ne']
    have htri : vecNorm (τ_eb e b i - valleyVecMean (τ_eb e b)) ≤ 2 * mTrunkBound K_slope L_σ Λ_bar v_L * R_V := by
      rw [show τ_eb e b i - valleyVecMean (τ_eb e b) = (τ_eb e b i - τ_ref) - (valleyVecMean (τ_eb e b) - τ_ref) by ext r; simp]
      have h1 := vecNorm_sub_le (τ_eb e b i - τ_ref) (valleyVecMean (τ_eb e b) - τ_ref)
      have h2 := (hsample e b i).2.2
      have h3 : vecNorm (valleyVecMean (τ_eb e b) - τ_ref) ≤ mTrunkBound K_slope L_σ Λ_bar v_L * R_V := hmeq ▸ hmean_ub
      calc vecNorm ((τ_eb e b i - τ_ref) - (valleyVecMean (τ_eb e b) - τ_ref))
          ≤ mTrunkBound K_slope L_σ Λ_bar v_L * R_V + mTrunkBound K_slope L_σ Λ_bar v_L * R_V := h1.trans (add_le_add h2 h3)
        _ = 2 * mTrunkBound K_slope L_σ Λ_bar v_L * R_V := by ring
    exact htri.trans ((by dsimp [η_gate, K_slope, L_σ]; exact (div_mul_cancel₀ _ hτ_min.ne').symm :
      2 * mTrunkBound K_slope L_σ Λ_bar v_L * R_V = η_gate * τ_min).le.trans
      (mul_le_mul_of_nonneg_left (hτ_floor e b) hη_gate_nn))
  have hgbar_bounds : ∀ e b, q_min * τ_min ≤ vecNorm (g_bar e b) ∧
      vecNorm (g_bar e b) ≤ tauMaxBound L_σ Λ_bar v_L := fun e b => by
    obtain ⟨q_lo, hqlo_ge, hq_i⟩ := hq_range e b
    have hqbar_lo : q_min ≤ valleyScalarMean (q e b) := hqlo_ge.trans <| by
      unfold valleyScalarMean; rw [one_div, le_inv_mul_iff₀ hk_pos]
      exact (by simp [Finset.sum_const, nsmul_eq_mul] : (k : ℝ) * q_lo = ∑ _i : Fin k, q_lo).le.trans
        (Finset.sum_le_sum fun i _ => (hq_i i).1)
    have hqbar_hi : valleyScalarMean (q e b) ≤ 1 := by
      unfold valleyScalarMean; rw [one_div, inv_mul_le_iff₀ hk_pos]
      exact (Finset.sum_le_sum fun i _ => (hq_i i).2.2).trans_eq (by simp [Finset.sum_const])
    have hτbar_hi := valleyVecMean_norm_le hk (τ_eb e b) fun i => (hsample e b i).2.1
    rw [show vecNorm (g_bar e b) = valleyScalarMean (q e b) * vecNorm (valleyVecMean (τ_eb e b)) by
      dsimp [g_bar]; rw [vecNorm_smul, abs_of_pos (lt_of_lt_of_le hq_min hqbar_lo)]]
    exact ⟨mul_le_mul hqbar_lo (hτ_floor e b) hτ_min.le (lt_of_lt_of_le hq_min hqbar_lo).le,
      (mul_le_mul hqbar_hi hτbar_hi (vecNorm_nonneg _) zero_le_one).trans_eq (one_mul _)⟩
  have hgbar_pos : ∀ e b, 0 < vecNorm (g_bar e b) := fun e b => lt_of_lt_of_le (mul_pos hq_min hτ_min) (hgbar_bounds e b).1
  have hκ_ep : ∀ e b₁ b₂, vecNorm (g_bar e b₁) ≤ κ_ep * vecNorm (g_bar e b₂) := fun e b₁ b₂ => by
    have hqt : 0 < q_min * τ_min := mul_pos hq_min hτ_min
    exact (hgbar_bounds e b₁).2.trans ((by dsimp [κ_ep, L_σ]; exact (div_mul_cancel₀ _ hqt.ne').symm :
      tauMaxBound L_σ Λ_bar v_L = κ_ep * (q_min * τ_min)).le.trans (mul_le_mul_of_nonneg_left (hgbar_bounds e b₂).1
        (div_nonneg ((vecNorm_nonneg _).trans (hgbar_bounds e b₁).2) hqt.le)))
  have hcoh : ∀ e b, (η / (m_b : ℝ)) * (m_clean : ℝ) * β_c * (2 - Real.exp Δ_val * (1 + η_gate)) *
      vecNorm (g_bar e b) ≤ work_coh e b := fun e b => by
    obtain ⟨q_lo, hqlo_ge, hq_i⟩ := hq_range e b
    have hmism := (per_sample_trunk_gradient_mismatch_bound hk (q e b) (τ_eb e b)
      (lt_of_lt_of_le hq_min hqlo_ge) hΔ_nn hη_gate_nn (fun i => ⟨(hq_i i).1, (hq_i i).2.1⟩) (hτ_disp e b)).2.2.2
    exact batch_coherent_work_floor_under_dispersion (g_bar e b)
      (fun s_idx => q e b (slotIdx e b s_idx) • τ_eb e b (slotIdx e b s_idx))
      hη.le (Nat.cast_pos.mpr hmb) hβ_c.le (hgbar_pos e b) fun s_idx => hmism (slotIdx e b s_idx)
  exact ⟨hspread,
    multilayer_rotating_rr_clean_private_ratio hE hK hmb hmclean g_bar hits_star step_priv_clean work_coh
      hη hr_star hβ_c hΔ_nn hη_gate_nn hbudget hgbar_pos hκ_ep hhits hpriv_clean hcoh,
    multilayer_rotating_rr_mislabeled_private_ratio hE hK hmb hmclean g_bar hits_star step_priv_mis work_coh
      hη hr_star hβ_c hΔ_nn hη_gate_nn hω hbudget hgbar_pos hκ_ep hhits hpriv_mis hcoh⟩

/-- **Kink-Straddling Zero-Scale Obstruction Witness** (`η_gate ≥ 1` at `u₀ = 0` for all `ε > 0`). -/
theorem kink_straddling_zero_scale_obstruction_witness {ε η_gate Δ : ℝ} (hε : 0 < ε) (hΔ : 0 ≤ Δ) :
    let x : Fin 2 → ℝ := ![-ε, ε]; let τ : Fin 2 → (Fin 1 → ℝ) := fun i _ => stepGate 1 0 (x i)
    (∀ i : Fin 2, |x i - 0| ≤ ε) ∧ vecNorm (valleyVecMean τ) = 1 / 2 ∧
      ((∀ i : Fin 2, vecNorm (τ i - valleyVecMean τ) ≤ η_gate * vecNorm (valleyVecMean τ)) →
        1 ≤ η_gate ∧ 2 ≤ Real.exp Δ * (1 + η_gate)) := by
  intro x τ
  have hτ0 : τ 0 0 = 0 := by simp [τ, x, stepGate, not_lt.mpr (by linarith : -ε ≤ 0)]
  have hτ1 : τ 1 0 = 1 := by simp [τ, x, stepGate, hε]
  have hmv : valleyVecMean τ 0 = 1 / 2 := by unfold valleyVecMean; rw [Fin.sum_univ_two, hτ0, hτ1]; norm_num
  have hmn : vecNorm (valleyVecMean τ) = 1 / 2 := by unfold vecNorm vecNormSq; rw [Fin.sum_univ_one, hmv, Real.sqrt_sq (by norm_num)]
  refine ⟨fun i => by fin_cases i <;> simp [x, abs_of_pos hε], hmn, fun hdisp => ?_⟩
  have h1 := hdisp 1
  have hd1 : vecNorm (τ 1 - valleyVecMean τ) = 1 / 2 := by unfold vecNorm vecNormSq; rw [Fin.sum_univ_one, Pi.sub_apply, hτ1, hmv]; norm_num
  rw [hd1, hmn] at h1; exact ⟨by linarith, by nlinarith [Real.one_le_exp hΔ]⟩

end
end
end Paper.Chapters.Ch14_CrossHessianSpectralDepth.MultilayerSensitivityRatio
