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
# `Paper.Chapters.Ch17_NecessitySufficiency.OverlappingArrival.GeneralWidthDepthArrival`

Monograph theorems `general_width_dim_m2_xor_breakout_vs_ntk` and
`overlapping_init_arbitrary_depth_m2_cesgd_arrival` under pure `(M2)` hypotheses.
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

/-- **General-`(m, d)` Non-Zero Overlapping XOR Escape (`general_width_dim_m2_xor_breakout_vs_ntk`)**:
For every width `m ≥ 2` (`j_pos ≠ j_neg`), dimension `d ≥ 2` (`c₁ ≠ c₂`), arbitrary orthogonal
background weights `W_perp` vanishing on `{c₁, c₂}` (with arbitrary non-zero entries on the
remaining `d - 2` coordinates and `m - 2` neurons, so `θ_0.W₁ = W_perp ≠ 0`), and arbitrary
background biases `b_bg`:
(a) the linearized NTK tangent predictor around `(θ_0, b₁)` is paralyzed at embedded `{±1}²`
    parity risk `≥ log 2` for all parameters `(W₁, b₁', w₂, b₂)`;
(b) simultaneous `(M2)` discrete-jet CE-SGD breaks out macroscopically
    (`(W.h / 2)² ≤ frobSq (θ_τ.W₁ - θ_0.W₁)`, `θ_τ.W₁ ≠ θ_0.W₁`) and reaches risk `< ε_goal < log 2`. -/
theorem general_width_dim_m2_xor_breakout_vs_ntk (W : OrderKJetMotherWavelet)
    {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {m d : ℕ} (j_pos j_neg : Fin m) (hne : j_pos ≠ j_neg)
    (c₁ c₂ : Fin d) (hc_ne : c₁ ≠ c₂)
    (W_perp : Matrix (Fin m) (Fin d) ℝ)
    (hperp : ∀ j : Fin m, W_perp j c₁ = 0 ∧ W_perp j c₂ = 0)
    (b_bg : Fin m → ℝ)
    {δ_0 ε_goal : ℝ} (hδ_pos : 0 < δ_0)
    (hε_pos : 0 < ε_goal) (hε_lt : ε_goal < Real.log 2) :
    ∃ (r : ℕ) (η_max c_lr : ℝ),
      r ≤ W.k_star - 2 ∧ 0 < η_max ∧ 0 < c_lr ∧
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      let b₁ : Fin m → ℝ := overlappingBias b_bg j_pos j_neg z_2
      let θ_0 : TwoLayerFullParam m d := xorSymInitGen W W_perp j_pos j_neg z_2 δ_0
      θ_0.W₁ = W_perp ∧
      (∀ (W₁ : Matrix (Fin m) (Fin d) ℝ) (b₁' w₂ : Fin m → ℝ) (b₂ : ℝ),
        Real.log 2 ≤ parityRiskEmbed c₁ c₂ (ntkTangent2LayerGen W b₁ θ_0 W₁ b₁' w₂ b₂)) ∧
      (∀ η : ℝ, 0 < η → η ≤ η_max →
        ∃ τ : ℕ,
          let θ_τ := xorSimultaneousTrajGen W b₁ W_perp j_pos j_neg c₁ c₂ z_2 c_lr η θ_0 τ
          parityRiskEmbed c₁ c₂ (twoLayerLogit W b₁ θ_τ) < ε_goal ∧
          (W.h / 2) ^ 2 ≤ frobSq (θ_τ.W₁ - θ_0.W₁) ∧
          θ_τ.W₁ ≠ θ_0.W₁) := by
  obtain ⟨r, η_max, c_lr, hr_le, hηm_pos, hclr_pos, _, _, hescape⟩ :=
    simultaneous_two_layer_m2_xor_two_jet_escape W hz_star hδ_pos hε_pos hε_lt
  set z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
  set b₁ : Fin m → ℝ := overlappingBias b_bg j_pos j_neg z_2
  set θ_0 : TwoLayerFullParam m d := xorSymInitGen W W_perp j_pos j_neg z_2 δ_0
  refine ⟨r, η_max, c_lr, hr_le, hηm_pos, hclr_pos, rfl,
    fun W₁ b₁' w₂ b₂ =>
      lazy_ntk_linearization_xor_risk_ge_log_two_gen W c₁ c₂ hc_ne b₁ θ_0 hperp W₁ b₁' w₂ b₂,
    fun η hη0 hηm => ?_⟩
  obtain ⟨τ, hτ_risk, hτ_frob, hτ_ne⟩ := hescape η hη0 hηm
  set θ₂_0 : TwoLayerFullParam 2 2 := xorSymInit W z_2 δ_0
  let seq := xorSeqUVB W z_2 δ_0 c_lr η
  have hinit_embed : θ_0 = embed2x2Param W_perp j_pos j_neg c₁ c₂ θ₂_0 := by
    refine congr (congr (congrArg TwoLayerFullParam.mk ?_) ?_) rfl
    · ext j l; dsimp [θ_0, xorSymInitGen, embed2x2Param, θ₂_0, xorSymInit]; simp
    · ext j; dsimp [θ_0, xorSymInitGen, θ₂_0, xorSymInit, embed2x2Param, xorJetSign]
      by_cases h1 : j = j_pos
      · simp [h1]
      · by_cases h2 : j = j_neg
        · simp [h2]
        · simp only [h1, h2, or_self, ↓reduceIte]
  have hact_pos : 0 < W.h - xorActRadius W / 2 := by
    obtain ⟨r₀, _, hjet2_0⟩ := (W.automatic_twoJet_and_arbitrary_depth_escape hz_star).1
    set z_2_0 : ℝ := z_star + ((r₀ : ℝ) + 1) * W.h
    have hj_ub : |jet2 W.σ W.h z_2_0| ≤ 2 * W.L_σ * W.h := by
      rw [show jet2 W.σ W.h z_2_0 = (W.σ (z_2_0 + W.h) - W.σ z_2_0) -
        (W.σ z_2_0 - W.σ (z_2_0 - W.h)) by unfold jet2; ring]
      have h1 := W.hσ_lip (z_2_0 + W.h) z_2_0; rw [add_sub_cancel_left, abs_of_pos W.hh_pos] at h1
      have h2 := W.hσ_lip z_2_0 (z_2_0 - W.h); rw [sub_sub_cancel, abs_of_pos W.hh_pos] at h2
      linarith [(abs_sub _ _).trans (add_le_add h1 h2)]
    have hpow : (2 : ℝ) ^ W.k_star = 4 * (2 : ℝ) ^ (W.k_star - 2) := by
      have hk : W.k_star = (W.k_star - 2) + 2 := (Nat.sub_add_cancel W.hk_ge_two).symm
      nth_rw 1 [hk]; rw [pow_add]; ring
    have hr_half : xorActRadius W ≤ W.h / 2 := by
      unfold xorActRadius
      have h4L : 0 < 4 * W.L_σ := by have := W.hL_pos; positivity
      rw [hpow, show W.κ_wave / (4 * (2 : ℝ) ^ (W.k_star - 2) * W.L_σ) =
        (W.κ_wave / (2 : ℝ) ^ (W.k_star - 2)) / (4 * W.L_σ) by ring,
        div_le_iff₀ h4L]
      linarith [hjet2_0.trans hj_ub]
    linarith [W.hh_pos]
  have hseq_succ : ∀ t : ℕ, seq (t + 1) = xorStepUVB W z_2 c_lr η (seq t) := fun _ => rfl
  have hdiag_t : ∀ t : ℕ,
      xorSimultaneousTraj W z_2 c_lr η θ₂_0 t =
        xorDiagState W z_2 (seq t).1 (seq t).2.1 (seq t).2.2 ∧
      ((2 * (seq t).1) ^ 2 < (W.h - xorActRadius W / 2) ^ 2 ∨
        (seq t).2.2 = xorMeanBias W z_2
          (xorDiagState W z_2 (seq t).1 (seq t).2.1 (seq t).2.2).W₁
          (xorDiagState W z_2 (seq t).1 (seq t).2.1 (seq t).2.2).w₂) := by
    intro t; induction t with
    | zero =>
      refine ⟨?_, ?_⟩
      · dsimp [xorSimultaneousTraj, θ₂_0, xorSymInit, seq, xorSeqUVB, xorDiagState]
        congr 1; ext j l; fin_cases j <;> simp
      · left; dsimp [seq, xorSeqUVB]; simpa using sq_pos_of_pos hact_pos
    | succ t ih =>
      obtain ⟨ih_eq, ih_b⟩ := ih
      have hfs := xorDiagState_frob_and_step W z_2 c_lr η (seq t).1 (seq t).2.1 (seq t).2.2
      by_cases hlt : (2 * (seq t).1) ^ 2 < (W.h - xorActRadius W / 2) ^ 2
      · have hlt' : frobSq (xorDiagState W z_2 (seq t).1 (seq t).2.1 (seq t).2.2).W₁ <
            (W.h - xorActRadius W / 2) ^ 2 := by rwa [hfs.1]
        obtain ⟨b₂', hst, hb'⟩ := hfs.2.2.1 hlt'
        refine ⟨?_, Or.inr ?_⟩
        · change xorSimultaneousStep W z_2 c_lr η (xorSimultaneousTraj W z_2 c_lr η θ₂_0 t) =
            xorDiagState W z_2 (seq (t + 1)).1 (seq (t + 1)).2.1 (seq (t + 1)).2.2
          rw [ih_eq, hst, hseq_succ]; simp only [xorStepUVB, hlt, ↓reduceIte]; rw [hb']; rfl
        · rw [hseq_succ]; simp only [xorStepUVB, hlt, ↓reduceIte]; rfl
      · have hge' : ¬ frobSq (xorDiagState W z_2 (seq t).1 (seq t).2.1 (seq t).2.2).W₁ <
            (W.h - xorActRadius W / 2) ^ 2 := by rwa [hfs.1]
        obtain ⟨b₂', hst, hb'⟩ := hfs.2.2.2 hge' (ih_b.resolve_left hlt)
        refine ⟨?_, Or.inr ?_⟩
        · change xorSimultaneousStep W z_2 c_lr η (xorSimultaneousTraj W z_2 c_lr η θ₂_0 t) =
            xorDiagState W z_2 (seq (t + 1)).1 (seq (t + 1)).2.1 (seq (t + 1)).2.2
          rw [ih_eq, hst, hseq_succ]; simp only [xorStepUVB, hlt, ↓reduceIte]; rw [hb']; rfl
        · rw [hseq_succ]; simp only [xorStepUVB, hlt, ↓reduceIte]; rfl
  have htraj_embed : ∀ t : ℕ,
      xorSimultaneousTrajGen W b₁ W_perp j_pos j_neg c₁ c₂ z_2 c_lr η θ_0 t =
        embed2x2Param W_perp j_pos j_neg c₁ c₂ (xorSimultaneousTraj W z_2 c_lr η θ₂_0 t) := by
    intro t; induction t with
    | zero => exact hinit_embed
    | succ t ih =>
      change xorSimultaneousStepGen W b₁ W_perp j_pos j_neg c₁ c₂ z_2 c_lr η
          (xorSimultaneousTrajGen W b₁ W_perp j_pos j_neg c₁ c₂ z_2 c_lr η θ_0 t) =
        embed2x2Param W_perp j_pos j_neg c₁ c₂
          (xorSimultaneousStep W z_2 c_lr η (xorSimultaneousTraj W z_2 c_lr η θ₂_0 t))
      rw [ih]
      set θ₂ := xorSimultaneousTraj W z_2 c_lr η θ₂_0 t
      set θ := embed2x2Param W_perp j_pos j_neg c₁ c₂ θ₂
      have hsub := embed2x2Param_logit_frob_risk W W_perp b_bg hne hc_ne hperp z_2 θ₂
      have hmv := embed2x2Param_mulVec_parityEmbed W_perp hne hc_ne hperp θ₂
      have h_bpos : b₁ j_pos = z_2 := by simp [b₁, overlappingBias]
      have h_bneg : b₁ j_neg = z_2 := by simp [b₁, overlappingBias]
      have h_wpos : θ.w₂ j_pos = θ₂.w₂ 0 := by simp [θ, embed2x2Param]
      have h_wneg : θ.w₂ j_neg = θ₂.w₂ 1 := by simp [θ, embed2x2Param, hne.symm]
      unfold xorSimultaneousStepGen xorSimultaneousStep
      change (if frobSq (θ.W₁ - W_perp) < (W.h - xorActRadius W / 2) ^ 2 then _ else _) = _
      rw [hsub.2.1]
      by_cases hlt : frobSq θ₂.W₁ < (W.h - xorActRadius W / 2) ^ 2
      · simp only [hlt, ↓reduceIte]
        have hzA : (θ.W₁ *ᵥ parityEmbed c₁ c₂ 0) j_pos + b₁ j_pos =
            (θ₂.W₁ *ᵥ parityInput 0) 0 + z_2 := by rw [(hmv 0).1, h_bpos]
        have hzB : (θ.W₁ *ᵥ parityEmbed c₁ c₂ 3) j_neg + b₁ j_neg =
            (θ₂.W₁ *ᵥ parityInput 3) 1 + z_2 := by rw [(hmv 3).2.1, h_bneg]
        have hW_eq : (Matrix.of fun (j : Fin m) (l : Fin d) =>
            if j = j_pos then θ.W₁ j l + η * logisticResidual (θ.w₂ j_pos *
                (W.σ ((θ.W₁ *ᵥ parityEmbed c₁ c₂ 0) j_pos + b₁ j_pos) - W.σ z_2)) *
              θ.w₂ j_pos * symSecant W.σ W.h ((θ.W₁ *ᵥ parityEmbed c₁ c₂ 0) j_pos + b₁ j_pos) *
              parityEmbed c₁ c₂ 0 l
            else if j = j_neg then θ.W₁ j l + η * logisticResidual (θ.w₂ j_neg *
                (W.σ ((θ.W₁ *ᵥ parityEmbed c₁ c₂ 3) j_neg + b₁ j_neg) - W.σ z_2)) *
              θ.w₂ j_neg * symSecant W.σ W.h ((θ.W₁ *ᵥ parityEmbed c₁ c₂ 3) j_neg + b₁ j_neg) *
              parityEmbed c₁ c₂ 3 l
            else θ.W₁ j l + η * logisticResidual (θ.w₂ j *
                (W.σ ((θ.W₁ *ᵥ parityEmbed c₁ c₂ 0) j + b₁ j) - W.σ (b₁ j))) *
              θ.w₂ j * symSecant W.σ W.h ((θ.W₁ *ᵥ parityEmbed c₁ c₂ 0) j + b₁ j) *
              parityEmbed c₁ c₂ 0 l) =
            (embed2x2Param W_perp j_pos j_neg c₁ c₂
              { W₁ := Matrix.of fun j l =>
                  if j = 0 then θ₂.W₁ 0 l + η * logisticResidual (θ₂.w₂ 0 *
                      (W.σ ((θ₂.W₁ *ᵥ parityInput 0) 0 + z_2) - W.σ z_2)) *
                    θ₂.w₂ 0 * symSecant W.σ W.h ((θ₂.W₁ *ᵥ parityInput 0) 0 + z_2) * parityInput 0 l
                  else θ₂.W₁ 1 l + η * logisticResidual (θ₂.w₂ 1 *
                      (W.σ ((θ₂.W₁ *ᵥ parityInput 3) 1 + z_2) - W.σ z_2)) *
                    θ₂.w₂ 1 * symSecant W.σ W.h ((θ₂.W₁ *ᵥ parityInput 3) 1 + z_2) * parityInput 3 l
                w₂ := fun j =>
                  if j = 0 then θ₂.w₂ 0 + η * logisticResidual (θ₂.w₂ 0 *
                      (W.σ ((θ₂.W₁ *ᵥ parityInput 0) 0 + z_2) - W.σ z_2)) *
                    (W.σ ((θ₂.W₁ *ᵥ parityInput 0) 0 + z_2) - W.σ z_2)
                  else θ₂.w₂ 1 + η * logisticResidual (θ₂.w₂ 1 *
                      (W.σ ((θ₂.W₁ *ᵥ parityInput 3) 1 + z_2) - W.σ z_2)) *
                    (W.σ ((θ₂.W₁ *ᵥ parityInput 3) 1 + z_2) - W.σ z_2)
                b₂ := 0 }).W₁ := by
          ext j l
          by_cases hj1 : j = j_pos
          · subst hj1; rw [hzA, h_wpos]
            by_cases hl1 : l = c₁
            · subst hl1; simp [θ, embed2x2Param, parityEmbed, (hperp j).1]
            · by_cases hl2 : l = c₂
              · subst hl2; simp [θ, embed2x2Param, parityEmbed, hl1, (hperp j).2]
              · simp [θ, embed2x2Param, parityEmbed, hl1, hl2]
          · by_cases hj2 : j = j_neg
            · subst hj2; rw [hzB, h_wneg]
              by_cases hl1 : l = c₁
              · subst hl1; simp [θ, embed2x2Param, parityEmbed, hj1, (hperp j).1]
              · by_cases hl2 : l = c₂
                · subst hl2; simp [θ, embed2x2Param, parityEmbed, hj1, hl1, (hperp j).2]
                · simp [θ, embed2x2Param, parityEmbed, hj1, hl1, hl2]
            · simp [θ, embed2x2Param, hj1, hj2]
        have hw_eq : (fun j : Fin m =>
            if j = j_pos then θ.w₂ j_pos + η * logisticResidual (θ.w₂ j_pos *
                (W.σ ((θ.W₁ *ᵥ parityEmbed c₁ c₂ 0) j_pos + b₁ j_pos) - W.σ z_2)) *
              (W.σ ((θ.W₁ *ᵥ parityEmbed c₁ c₂ 0) j_pos + b₁ j_pos) - W.σ z_2)
            else if j = j_neg then θ.w₂ j_neg + η * logisticResidual (θ.w₂ j_neg *
                (W.σ ((θ.W₁ *ᵥ parityEmbed c₁ c₂ 3) j_neg + b₁ j_neg) - W.σ z_2)) *
              (W.σ ((θ.W₁ *ᵥ parityEmbed c₁ c₂ 3) j_neg + b₁ j_neg) - W.σ z_2)
            else θ.w₂ j + η * logisticResidual (θ.w₂ j *
                (W.σ ((θ.W₁ *ᵥ parityEmbed c₁ c₂ 0) j + b₁ j) - W.σ (b₁ j))) *
              (W.σ ((θ.W₁ *ᵥ parityEmbed c₁ c₂ 0) j + b₁ j) - W.σ (b₁ j))) =
            (embed2x2Param W_perp j_pos j_neg c₁ c₂
              { W₁ := Matrix.of fun j l => 0
                w₂ := fun j =>
                  if j = 0 then θ₂.w₂ 0 + η * logisticResidual (θ₂.w₂ 0 *
                      (W.σ ((θ₂.W₁ *ᵥ parityInput 0) 0 + z_2) - W.σ z_2)) *
                    (W.σ ((θ₂.W₁ *ᵥ parityInput 0) 0 + z_2) - W.σ z_2)
                  else θ₂.w₂ 1 + η * logisticResidual (θ₂.w₂ 1 *
                      (W.σ ((θ₂.W₁ *ᵥ parityInput 3) 1 + z_2) - W.σ z_2)) *
                    (W.σ ((θ₂.W₁ *ᵥ parityInput 3) 1 + z_2) - W.σ z_2)
                b₂ := 0 }).w₂ := by
          ext j
          by_cases hj1 : j = j_pos
          · subst hj1; rw [hzA, h_wpos]; simp [embed2x2Param]
          · by_cases hj2 : j = j_neg
            · subst hj2; rw [hzB, h_wneg]; simp [embed2x2Param, hj1]
            · rw [(hmv 0).2.2 j hj1 hj2]; simp [θ, embed2x2Param, hj1, hj2]
        let θ₂' : TwoLayerFullParam 2 2 :=
          { W₁ := Matrix.of fun j l =>
              if j = 0 then θ₂.W₁ 0 l + η * logisticResidual (θ₂.w₂ 0 *
                  (W.σ ((θ₂.W₁ *ᵥ parityInput 0) 0 + z_2) - W.σ z_2)) *
                θ₂.w₂ 0 * symSecant W.σ W.h ((θ₂.W₁ *ᵥ parityInput 0) 0 + z_2) * parityInput 0 l
              else θ₂.W₁ 1 l + η * logisticResidual (θ₂.w₂ 1 *
                  (W.σ ((θ₂.W₁ *ᵥ parityInput 3) 1 + z_2) - W.σ z_2)) *
                θ₂.w₂ 1 * symSecant W.σ W.h ((θ₂.W₁ *ᵥ parityInput 3) 1 + z_2) * parityInput 3 l
            w₂ := fun j =>
              if j = 0 then θ₂.w₂ 0 + η * logisticResidual (θ₂.w₂ 0 *
                  (W.σ ((θ₂.W₁ *ᵥ parityInput 0) 0 + z_2) - W.σ z_2)) *
                (W.σ ((θ₂.W₁ *ᵥ parityInput 0) 0 + z_2) - W.σ z_2)
              else θ₂.w₂ 1 + η * logisticResidual (θ₂.w₂ 1 *
                  (W.σ ((θ₂.W₁ *ᵥ parityInput 3) 1 + z_2) - W.σ z_2)) *
                (W.σ ((θ₂.W₁ *ᵥ parityInput 3) 1 + z_2) - W.σ z_2)
            b₂ := 0 }
        have hW_eq' : _ = (embed2x2Param W_perp j_pos j_neg c₁ c₂ θ₂').W₁ := hW_eq
        have hw_eq' : _ = (embed2x2Param W_perp j_pos j_neg c₁ c₂ θ₂').w₂ := hw_eq
        exact congr (congr (congrArg TwoLayerFullParam.mk hW_eq') hw_eq')
          (by rw [hW_eq', hw_eq']; exact embed2x2Param_meanBias W W_perp b_bg hne hc_ne hperp z_2 θ₂')
      · simp only [hlt, ↓reduceIte]
        obtain ⟨hθ2_diag, hb2_or⟩ := hdiag_t t
        have hfs := xorDiagState_frob_and_step W z_2 c_lr η (seq t).1 (seq t).2.1 (seq t).2.2
        have hge_seq : ¬ (2 * (seq t).1) ^ 2 < (W.h - xorActRadius W / 2) ^ 2 := by
          rw [← hfs.1, ← hθ2_diag]; exact hlt
        have hb_diag := hb2_or.resolve_left hge_seq
        set qM : ℝ := logisticResidual ((seq t).2.1 / 2 * (xorJetSign W z_2 * jet2 W.σ (2 * (seq t).1) z_2))
        have hq_const : ∀ k : Fin 4,
            logisticResidual (paritySign k * twoLayerLogit W b₁ θ (parityEmbed c₁ c₂ k)) = qM := fun k => by
          rw [hsub.1 k]; dsimp [θ₂]; rw [hθ2_diag, hfs.2.1 hb_diag k]
        have hq_const2 : ∀ k : Fin 4,
            logisticResidual (paritySign k * twoLayerLogit W (fun _ => z_2) θ₂ (parityInput k)) = qM := fun k => by
          dsimp [θ₂]; rw [hθ2_diag, hfs.2.1 hb_diag k]
        have hsum_sign : ∑ k : Fin 4, paritySign k = 0 := by
          simp [Fin.sum_univ_four, paritySign, parityInput]
        let θ₂' : TwoLayerFullParam 2 2 :=
          { W₁ := Matrix.of fun j l => θ₂.W₁ j l + ((c_lr * η) / 4) * θ₂.w₂ j *
              ∑ k : Fin 4, paritySign k *
                logisticResidual (paritySign k * twoLayerLogit W (fun _ => z_2) θ₂ (parityInput k)) *
                symSecant W.σ W.h ((θ₂.W₁ *ᵥ parityInput k) j + z_2) * parityInput k l
            w₂ := fun j => θ₂.w₂ j + (η / 4) * ∑ k : Fin 4, paritySign k *
              logisticResidual (paritySign k * twoLayerLogit W (fun _ => z_2) θ₂ (parityInput k)) *
              W.σ ((θ₂.W₁ *ᵥ parityInput k) j + z_2)
            b₂ := 0 }
        have hW_eq : (Matrix.of fun (j : Fin m) (l : Fin d) => θ.W₁ j l + ((c_lr * η) / 4) * θ.w₂ j *
            ∑ k : Fin 4, paritySign k *
              logisticResidual (paritySign k * twoLayerLogit W b₁ θ (parityEmbed c₁ c₂ k)) *
              symSecant W.σ W.h ((θ.W₁ *ᵥ parityEmbed c₁ c₂ k) j + b₁ j) * parityEmbed c₁ c₂ k l) =
            (embed2x2Param W_perp j_pos j_neg c₁ c₂ θ₂').W₁ := by
          ext j l
          dsimp [embed2x2Param, θ₂']
          simp_rw [hq_const, hq_const2]
          by_cases hj1 : j = j_pos
          · subst hj1; rw [h_wpos]
            have hterm : ∀ k : Fin 4, ((θ.W₁ *ᵥ parityEmbed c₁ c₂ k) j + b₁ j) =
                ((θ₂.W₁ *ᵥ parityInput k) 0 + z_2) := fun k => by rw [(hmv k).1, h_bpos]
            simp_rw [hterm]
            by_cases hl1 : l = c₁
            · subst hl1; simp [θ, embed2x2Param, parityEmbed, (hperp j).1]
            · by_cases hl2 : l = c₂
              · subst hl2; simp [θ, embed2x2Param, parityEmbed, hl1, (hperp j).2]
              · simp [θ, embed2x2Param, parityEmbed, hl1, hl2]
          · by_cases hj2 : j = j_neg
            · subst hj2; rw [h_wneg]
              have hterm : ∀ k : Fin 4, ((θ.W₁ *ᵥ parityEmbed c₁ c₂ k) j + b₁ j) =
                  ((θ₂.W₁ *ᵥ parityInput k) 1 + z_2) := fun k => by rw [(hmv k).2.1, h_bneg]
              simp_rw [hterm]
              by_cases hl1 : l = c₁
              · subst hl1; simp [θ, embed2x2Param, parityEmbed, hj1, (hperp j).1]
              · by_cases hl2 : l = c₂
                · subst hl2; simp [θ, embed2x2Param, parityEmbed, hj1, hl1, (hperp j).2]
                · simp [θ, embed2x2Param, parityEmbed, hj1, hl1, hl2]
            · simp [θ, embed2x2Param, hj1, hj2]
        have hw_eq : (fun j : Fin m => θ.w₂ j + (η / 4) * ∑ k : Fin 4, paritySign k *
            logisticResidual (paritySign k * twoLayerLogit W b₁ θ (parityEmbed c₁ c₂ k)) *
            W.σ ((θ.W₁ *ᵥ parityEmbed c₁ c₂ k) j + b₁ j)) =
            (embed2x2Param W_perp j_pos j_neg c₁ c₂ θ₂').w₂ := by
          ext j
          dsimp [θ₂']
          simp_rw [hq_const, hq_const2]
          by_cases hj1 : j = j_pos
          · subst hj1; rw [h_wpos]
            have hterm : ∀ k : Fin 4, ((θ.W₁ *ᵥ parityEmbed c₁ c₂ k) j + b₁ j) =
                ((θ₂.W₁ *ᵥ parityInput k) 0 + z_2) := fun k => by rw [(hmv k).1, h_bpos]
            simp_rw [hterm]; simp [embed2x2Param]
          · by_cases hj2 : j = j_neg
            · subst hj2; rw [h_wneg]
              have hterm : ∀ k : Fin 4, ((θ.W₁ *ᵥ parityEmbed c₁ c₂ k) j + b₁ j) =
                  ((θ₂.W₁ *ᵥ parityInput k) 1 + z_2) := fun k => by rw [(hmv k).2.1, h_bneg]
              simp_rw [hterm]; simp [embed2x2Param, hj1]
            · have hterm : ∀ k : Fin 4, ((θ.W₁ *ᵥ parityEmbed c₁ c₂ k) j + b₁ j) = b₁ j :=
                fun k => by rw [(hmv k).2.2 j hj1 hj2, zero_add]
              simp_rw [hterm]
              have hzero : ∑ k : Fin 4, paritySign k * qM * W.σ (b₁ j) = 0 := by
                calc ∑ k : Fin 4, paritySign k * qM * W.σ (b₁ j)
                    = (∑ k : Fin 4, paritySign k) * (qM * W.σ (b₁ j)) := by
                        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
                  _ = 0 := by rw [hsum_sign, zero_mul]
              simp [θ, embed2x2Param, hj1, hj2, hzero]
        exact congr (congr (congrArg TwoLayerFullParam.mk hW_eq) hw_eq)
          (by rw [hW_eq, hw_eq]; exact embed2x2Param_meanBias W W_perp b_bg hne hc_ne hperp z_2 θ₂')
  have h2_0 : θ₂_0.W₁ = 0 := rfl
  rw [h2_0, sub_zero] at hτ_frob
  refine ⟨τ, ?_, ?_, ?_⟩
  · rw [htraj_embed τ, (embed2x2Param_logit_frob_risk W W_perp b_bg hne hc_ne hperp z_2 _).2.2]
    exact hτ_risk
  · have h0W : θ_0.W₁ = W_perp := rfl
    rw [htraj_embed τ, h0W, (embed2x2Param_logit_frob_risk W W_perp b_bg hne hc_ne hperp z_2 _).2.1]
    exact hτ_frob
  · intro heq
    have h0W : θ_0.W₁ = W_perp := rfl
    have hsub0 : frobSq ((xorSimultaneousTrajGen W b₁ W_perp j_pos j_neg c₁ c₂ z_2 c_lr η θ_0 τ).W₁ -
        θ_0.W₁) = 0 := by rw [heq, sub_self]; simp [frobSq]
    rw [htraj_embed τ, h0W, (embed2x2Param_logit_frob_risk W W_perp b_bg hne hc_ne hperp z_2 _).2.1] at hsub0
    have hpos : (0 : ℝ) < (W.h / 2) ^ 2 := by have := W.hh_pos; positivity
    linarith

/-- **Arbitrary-Depth Bare `(k + 2)`-Layer Overlapping Arrival (`overlapping_init_arbitrary_depth_m2_cesgd_arrival`)**:
For every unrestricted `OrderKJetMotherWavelet` `W` (`0` extra symmetry axioms beyond `(M2)`) and
`z_star ∈ W.S_active`, in a standard bare `(k + 2)`-layer MLP (`0` `P_⊥` projections, arbitrary depth
`k : ℕ`, arbitrary width `m ≥ 2` with `j_pos ≠ j_neg`, arbitrary input dimension `d`, arbitrary
overlapping transverse rows `W_perp` with `W_perp *ᵥ μ_val = 0`, and arbitrary background biases
`b_bg, b_hid_bg`), unmodified simultaneous discrete-jet CE-SGD (`bareDepthValleyTraj`, updating
`(W₁, w_out, b_out)` with fixed active antisymmetric hidden relays `W_hid 0..k = antisymRelayMat j_pos j_neg (bareRelayGain W z_2)` and `0` step-gate `if`s) achieves:
- monotone CE loss descent `ℒ_CE(t + 1) ≤ ℒ_CE(t)` for every `t : ℕ`,
- finite-time arrival below `ε_goal` AND persistence `∀ t ≥ τ, ℒ_CE(t) ≤ ε_goal`,
- macroscopic Layer-1 Frobenius movement `2 * (Δ_macro / 2)² * ‖μ_val‖² ≤ ‖W₁(τ) - W₁(0)‖_F²`
  with `W₁(τ) ≠ W₁(0)`.
Here `W_hid 0..k` are kept as fixed antisymmetric relays because under general `(M2)`
shift-equivariance `σ ↦ σ + C_0`, unequal secants `s⁺ ≠ s⁻` inject asymmetric row sums into
unconstrained `W_hid` updates; all-layer simultaneous updates `(W₁, W_hid, W_out, b)` are
discharged unconditionally in Chapter 15 (`bregman_full_trajectory_discharge`). -/
theorem overlapping_init_arbitrary_depth_m2_cesgd_arrival (W : OrderKJetMotherWavelet)
    {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {k m d : ℕ} (j_pos j_neg : Fin m) (hne : j_pos ≠ j_neg)
    (μ_val : Fin d → ℝ) (hμ_pos : 0 < vecNormSq μ_val)
    (W_perp : Matrix (Fin m) (Fin d) ℝ) (hperp : ∀ j : Fin m, (W_perp *ᵥ μ_val) j = 0)
    (b_bg : Fin m → ℝ) (b_hid_bg : Fin (k + 1) → Fin m → ℝ)
    {δ_0 ε_goal : ℝ} (hδ_pos : 0 < δ_0)
    (hε_pos : 0 < ε_goal) (hε_lt : ε_goal < Real.log 2) :
    ∃ (r : ℕ) (η_max Δ_macro : ℝ),
      r ≤ W.k_star - 2 ∧ 0 < η_max ∧ 0 < Δ_macro ∧
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      let b₁ : Fin m → ℝ := overlappingBias b_bg j_pos j_neg z_2
      let b_hid : Fin (k + 1) → Fin m → ℝ := fun ℓ => overlappingBias (b_hid_bg ℓ) j_pos j_neg z_2
      let θ_0 : BareDepthMLPParam k m d :=
        overlappingBareDepthInit W_perp μ_val j_pos j_neg (bareRelayGain W z_2) δ_0
      (δ_0 ≤ Δ_macro / 2 →
        ∀ η : ℝ, 0 < η → η ≤ η_max →
          ∃ τ : ℕ,
            let θ_τ := bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 τ
            bareDepthTwoValleyCELoss W b₁ b_hid μ_val θ_τ ≤ ε_goal ∧
            (∀ t : ℕ, τ ≤ t →
              bareDepthTwoValleyCELoss W b₁ b_hid μ_val
                (bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 t) ≤ ε_goal) ∧
            2 * (Δ_macro / 2) ^ 2 * vecNormSq μ_val ≤ frobSq (θ_τ.W₁ - θ_0.W₁) ∧
            θ_τ.W₁ ≠ θ_0.W₁) ∧
      (∀ η : ℝ, 0 < η → η ≤ η_max →
        (∀ t : ℕ,
          bareDepthTwoValleyCELoss W b₁ b_hid μ_val
            (bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 (t + 1)) ≤
          bareDepthTwoValleyCELoss W b₁ b_hid μ_val
            (bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 t)) ∧
        ∃ T_star : ℕ, ∀ t : ℕ, T_star ≤ t →
          bareDepthTwoValleyCELoss W b₁ b_hid μ_val
            (bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 t) ≤ ε_goal) := by
  obtain ⟨r, η_max, Δ_macro, hr_le, hηm_pos, hΔm_pos, hcore_seq⟩ :=
    bareDepthSeq_core_arrival W k hz_star hμ_pos hδ_pos hε_pos hε_lt
  set z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
  set β : ℝ := bareRelayGain W z_2
  have hβ_nn : 0 ≤ β :=
    div_nonneg W.hh_pos.le (sub_nonneg.mpr (W.hσ_mono _ _ (by linarith [W.hh_pos])))
  refine ⟨r, η_max, Δ_macro, hr_le, hηm_pos, hΔm_pos, ?_⟩
  set b₁ := overlappingBias b_bg j_pos j_neg z_2
  set b_hid : Fin (k + 1) → Fin m → ℝ := fun ℓ => overlappingBias (b_hid_bg ℓ) j_pos j_neg z_2
  set θ_0 := overlappingBareDepthInit W_perp μ_val j_pos j_neg β δ_0
  have hcore : ∀ (η : ℝ), 0 < η → η ≤ η_max →
      ∃ (τ : ℕ) (α_seq v_seq : ℕ → ℝ),
        (∀ t : ℕ, bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 t =
            antipodalBareDepthState W_perp μ_val j_pos j_neg β (α_seq t) (v_seq t) ∧
          bareDepthTwoValleyCELoss W b₁ b_hid μ_val
              (bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 (t + 1)) ≤
            bareDepthTwoValleyCELoss W b₁ b_hid μ_val
              (bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 t)) ∧
        bareDepthTwoValleyCELoss W b₁ b_hid μ_val
          (bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 τ) ≤ ε_goal ∧
        Δ_macro ≤ α_seq τ := by
    intro η hη0 hηm
    let s := bareDepthSeq W k z_2 β (vecNormSq μ_val) δ_0 η
    let α_seq : ℕ → ℝ := fun t => (s t).1
    let v_seq : ℕ → ℝ := fun t => (s t).2
    have hpos_inv := bareDepthSeq_mono_bounds W k z_2 β (vecNormSq μ_val) δ_0 η
      hβ_nn hμ_pos.le hδ_pos.le hη0.le
    have hstate : ∀ t : ℕ, bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 t =
        antipodalBareDepthState W_perp μ_val j_pos j_neg β (α_seq t) (v_seq t) := by
      intro t; induction t with
      | zero => rfl
      | succ t ih =>
        simp only [bareDepthValleyTraj, ih]
        exact (antipodalBareDepth_logits_and_step W b_bg b_hid_bg j_pos j_neg hne
          μ_val W_perp hperp z_2 β η (α_seq t) (v_seq t)).2.2
    have hmono_loss : ∀ t : ℕ,
        bareDepthTwoValleyCELoss W b₁ b_hid μ_val
            (bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 (t + 1)) ≤
          bareDepthTwoValleyCELoss W b₁ b_hid μ_val
            (bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 t) := fun t => by
      obtain ⟨hα0, hα_inc, _, hv_inc⟩ := hpos_inv t
      have hu_nn : 0 ≤ bareDepthSignalAmp W z_2 β (α_seq t * vecNormSq μ_val) (k + 1) :=
        bareDepthSignalAmp_nonneg W z_2 β _ hβ_nn (mul_nonneg (hδ_pos.le.trans hα0) hμ_pos.le) (k + 1)
      have hu_inc : bareDepthSignalAmp W z_2 β (α_seq t * vecNormSq μ_val) (k + 1) ≤
          bareDepthSignalAmp W z_2 β (α_seq (t + 1) * vecNormSq μ_val) (k + 1) :=
        bareDepthSignalAmp_mono W z_2 β hβ_nn (mul_le_mul_of_nonneg_right hα_inc hμ_pos.le) (k + 1)
      rw [hstate t, hstate (t + 1),
        antipodalBareDepth_loss_eq W b_bg b_hid_bg j_pos j_neg hne μ_val W_perp hperp z_2 β,
        antipodalBareDepth_loss_eq W b_bg b_hid_bg j_pos j_neg hne μ_val W_perp hperp z_2 β]
      unfold bareDepthScalarLoss
      apply binaryLogisticLoss_sym_anti
      refine mul_le_mul hv_inc ?_ (sub_nonneg.mpr (W.hσ_mono _ _ (by linarith)))
        (hδ_pos.le.trans (hpos_inv (t + 1)).2.2.1)
      exact sub_le_sub (W.hσ_mono _ _ (by linarith)) (W.hσ_mono _ _ (by linarith))
    obtain ⟨τ, hτ_loss, hτ_α⟩ := hcore_seq η hη0 hηm
    refine ⟨τ, α_seq, v_seq, fun t => ⟨hstate t, hmono_loss t⟩, ?_, hτ_α⟩
    rw [hstate τ, antipodalBareDepth_loss_eq W b_bg b_hid_bg j_pos j_neg hne μ_val W_perp hperp z_2 β]
    exact hτ_loss
  refine ⟨fun hδ_le η hη0 hηm => ?_, fun η hη0 hηm => ?_⟩
  · obtain ⟨τ, α_seq, v_seq, hst, hloss, hα_lb⟩ := hcore η hη0 hηm
    have hpersist : ∀ t : ℕ, τ ≤ t →
        bareDepthTwoValleyCELoss W b₁ b_hid μ_val
          (bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 t) ≤ ε_goal := fun t hle => by
      induction hle with
      | refl => exact hloss
      | step _ ih => exact ((hst _).2).trans ih
    have hfrob : 2 * (α_seq τ - δ_0) ^ 2 * vecNormSq μ_val ≤
        frobSq ((bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 τ).W₁ - θ_0.W₁) := by
      rw [(hst τ).1]
      unfold frobSq
      rw [sum_pair_two hne _ (fun j h1 h2 => by
        simp [θ_0, overlappingBareDepthInit, antipodalBareDepthState, h1, h2])]
      have hpos_row : ∑ l : Fin d, (((antipodalBareDepthState (k := k) W_perp μ_val j_pos j_neg β
          (α_seq τ) (v_seq τ)).W₁ - θ_0.W₁) j_pos l) ^ 2 = (α_seq τ - δ_0) ^ 2 * vecNormSq μ_val := by
        unfold vecNormSq; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [θ_0, overlappingBareDepthInit, antipodalBareDepthState]; ring
      have hneg_row : ∑ l : Fin d, (((antipodalBareDepthState (k := k) W_perp μ_val j_pos j_neg β
          (α_seq τ) (v_seq τ)).W₁ - θ_0.W₁) j_neg l) ^ 2 = (α_seq τ - δ_0) ^ 2 * vecNormSq μ_val := by
        unfold vecNormSq; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [θ_0, overlappingBareDepthInit, antipodalBareDepthState, hne.symm]; ring
      linarith
    refine ⟨τ, hloss, hpersist, ?_, ?_⟩
    · have hdiff : Δ_macro / 2 ≤ α_seq τ - δ_0 := by linarith
      have hsq : (Δ_macro / 2) ^ 2 ≤ (α_seq τ - δ_0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiff 2
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_two) hμ_pos.le).trans hfrob
    · intro heq
      have h0 : frobSq ((bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 τ).W₁ - θ_0.W₁) = 0 := by
        rw [heq, sub_self]; simp [frobSq]
      have hpos : 0 < 2 * (α_seq τ - δ_0) ^ 2 * vecNormSq μ_val :=
        mul_pos (mul_pos zero_lt_two (sq_pos_of_pos (by linarith))) hμ_pos
      linarith
  · obtain ⟨τ, _, _, hst, hloss, _⟩ := hcore η hη0 hηm
    refine ⟨fun t => (hst t).2, τ, fun t hle => ?_⟩
    induction hle with
    | refl => exact hloss
    | step _ ih => exact ((hst _).2).trans ih

end
end Paper.Chapters.Ch17_NecessitySufficiency.OverlappingTwoLayerArrival
