module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
public import Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame

/-!
# `Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble`

Pure-`(M2)` (`v4.35.0`, `0 sorry`) canonical active wavelet center (`m2ActiveShiftIdx`,
`m2ActiveCenter`, `m2ActiveCenter_spec`) and bare i.i.d. Rademacher parameter ensemble
(`BareRandomEnsemble`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble

open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame

noncomputable section
set_option autoImplicit false

/-- Canonical active shift index `r ≤ W.k_star - 2` derived purely from `hz_star : z_star ∈ W.S_active`. -/
def m2ActiveShiftIdx (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active) : ℕ :=
  (W.derived_active_ball_secant_floor hz_star).2.2.choose

/-- Canonical active wavelet center `z_2 = z_star + (r + 1) W.h` derived from `hz_star`. -/
def m2ActiveCenter (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active) : ℝ :=
  z_star + ((m2ActiveShiftIdx W hz_star : ℝ) + 1) * W.h

lemma m2ActiveCenter_spec (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active) :
    let Δ_star : ℝ := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    let z_2 : ℝ := m2ActiveCenter W hz_star
    0 < Δ_star ∧ 0 < w_min ∧ 0 < r_act ∧
    m2ActiveShiftIdx W hz_star ≤ W.k_star - 2 ∧
    Δ_star ≤ (W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) / 2 ∧
    w_min ≤ symSecant W.σ W.h z_2 ∧
    (∀ z : ℝ, |z - z_2| ≤ r_act → w_min ≤ symSecant W.σ W.h z) := by
  have hfull := W.derived_active_ball_secant_floor hz_star
  obtain ⟨hr_le, hgap, hsec_z2, hball⟩ := hfull.2.2.choose_spec
  have hΔ_pos : 0 < W.κ_wave / (2 : ℝ) ^ (W.k_star - 1) := by have := W.hκ_pos; positivity
  have hpow : W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) = 2 * (W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)) := by
    have hk1 : W.k_star - 1 = (W.k_star - 2) + 1 := by have := W.hk_ge_two; omega
    rw [hk1, pow_succ]; field_simp
  exact ⟨hΔ_pos, hfull.1, hfull.2.1, hr_le,
    by unfold m2ActiveCenter m2ActiveShiftIdx; linarith,
    by unfold m2ActiveCenter m2ActiveShiftIdx; linarith [hfull.1, hsec_z2], hball⟩

/-- Finite product probability space of all i.i.d. Rademacher initial weights across `L + 1` layers. -/
abbrev BareRandomEnsemble (k m d r_task : ℕ) : Type :=
  (Fin m → RadVec d) × (Fin (k + 1) → Fin m → RadVec m) × (Fin r_task → RadVec m)

end
end Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
