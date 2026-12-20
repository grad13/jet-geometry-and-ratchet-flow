module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration
public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopGramMGF

/-!
# `Paper.Chapters.Ch15_SpacetimeRatchetClosure.PullbackIgnition`

Chapter 15 (`\label{thm:hinge-fa-bn}`):
Random-Feedback Pullback Ignition, FA-to-Backprop Crossover, BatchNorm Common-Mode Reset,
and Exponential Finite-Width Single-Hop & Multi-Hop Rademacher Pullback Concentration.
-/

namespace Paper.Chapters.Ch15_SpacetimeRatchetClosure.PullbackIgnition

open scoped BigOperators
export Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
  (simGoodEvent_prob simGoodEvent_pullbackGram_coercive_and_posDef
   simGoodEvent_centeredPullbackGram_coercive_and_posDef
   pullbackCol_outlier_subset_energy_prob)
export Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration
  (multihopGoodEvent_prob multihopGoodEvent_consequences)

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Initial Feedback Alignment to Aligned Backprop Transition**:
Let `u_B : Fin m → ℝ` represent the random initial feedback vector `Bᵀ d` (`u_B ≠ 0`),
`c > 0` the class-mean error magnitude, `η > 0` the step size, and `d_norm_sq > 0` the
squared norm `‖d‖²`.
1. *Opposite-sign random feedback*: `inner ℝ (c • u_B) ((-c) • u_B) = -(c ^ 2 * ‖u_B‖ ^ 2) < 0`.
2. *1-step lower alignment*: for gates `s : Fin m → ℝ` (`∀ j, 0 ≤ s j`), if some `j₀` has
   `0 < s j₀` and `u_B j₀ ≠ 0`, and `0 < prev_sq`, then
`0 < η * c * prev_sq * ∑ j : Fin m, s j * (u_B j) ^ 2`.
3. *Constructive FA-to-BP crossover*: in any real inner product space `H`, if `u_B ≠ 0`,
   `r_perp : H` satisfies `inner ℝ r_perp u_B = 0`, `γ > 0`, and
   `w_new := u_B + (η * c * d_norm_sq) • (γ • u_B + r_perp)`, then
   `inner ℝ w_new u_B = (1 + η * c * γ * d_norm_sq) * ‖u_B‖ ^ 2` and
   `‖u_B‖ ^ 2 < inner ℝ w_new u_B`. -/
theorem feedback_alignment_to_backprop_transition :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (u_B : H) {c : ℝ}, u_B ≠ 0 → 0 < c →
        inner ℝ (c • u_B) ((-c) • u_B) = -(c ^ 2 * ‖u_B‖ ^ 2) ∧
        inner ℝ (c • u_B) ((-c) • u_B) < 0) ∧
    (∀ {m : ℕ} (u_B s : Fin m → ℝ) {η c prev_sq : ℝ},
        0 < η → 0 < c → 0 < prev_sq →
        (∀ j, 0 ≤ s j) → (∃ j₀, 0 < s j₀ ∧ u_B j₀ ≠ 0) →
        0 < η * c * prev_sq * ∑ j : Fin m, s j * (u_B j) ^ 2) ∧
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (u_B r_perp : H) {η c γ d_norm_sq : ℝ},
        u_B ≠ 0 → inner ℝ r_perp u_B = 0 →
        0 < η → 0 < c → 0 < γ → 0 < d_norm_sq →
        let w_new : H := u_B + (η * c * d_norm_sq) • (γ • u_B + r_perp)
        inner ℝ w_new u_B = (1 + η * c * γ * d_norm_sq) * ‖u_B‖ ^ 2 ∧
        ‖u_B‖ ^ 2 < inner ℝ w_new u_B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ u_B c hu hc
    have h1 : inner ℝ (c • u_B) ((-c) • u_B) = -(c ^ 2 * ‖u_B‖ ^ 2) := by
      rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      ring
    have hnorm : 0 < ‖u_B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    exact ⟨h1, by rw [h1]; nlinarith [sq_pos_of_pos hc]⟩
  · intro m u_B s η c prev_sq hη hc hprev hs ⟨j₀, hs0, hu0⟩
    have hterm_pos : 0 < s j₀ * (u_B j₀) ^ 2 := mul_pos hs0 (sq_pos_of_ne_zero hu0)
    have hsum_pos : 0 < ∑ j : Fin m, s j * (u_B j) ^ 2 :=
      Finset.sum_pos' (fun j _ => mul_nonneg (hs j) (sq_nonneg _)) ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩
    positivity
  · intro H _ _ u_B r_perp η c γ d_norm_sq hu horth hη hc hγ hd w_new
    have hnorm : 0 < ‖u_B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hinner : inner ℝ w_new u_B = (1 + η * c * γ * d_norm_sq) * ‖u_B‖ ^ 2 := by
      dsimp [w_new]
      rw [inner_add_left, inner_smul_left, inner_add_left, inner_smul_left, horth, add_zero,
        real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      ring
    have hgain : 0 < η * c * γ * d_norm_sq := by positivity
    exact ⟨hinner, by rw [hinner]; nlinarith⟩

/-- **Theorem 15.5 (BatchNorm Common-Mode Reset and Antipodal Contrast Restoration)**:
For any two class means `μ_pos, μ_neg : E` with common mode `μ_bar := (1 / 2 : ℝ) • (μ_pos + μ_neg)`
and centered means `μ_pos' := μ_pos - μ_bar`, `μ_neg' := μ_neg - μ_bar`:
1. *Exact common-mode annihilation*: `(1 / 2 : ℝ) • (μ_pos' + μ_neg') = 0`.
2. *Exact contrast preservation*: `μ_pos' - μ_neg' = μ_pos - μ_neg`.
3. *Antipodal separation*: `inner ℝ μ_pos' μ_neg' = -(1 / 4) * ‖μ_pos - μ_neg‖ ^ 2`, which is
   strictly negative whenever `μ_pos ≠ μ_neg`. -/
theorem batchnorm_common_mode_reset
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ_pos μ_neg : E) :
    let μ_bar : E := (1 / 2 : ℝ) • (μ_pos + μ_neg)
    let μ_pos' : E := μ_pos - μ_bar
    let μ_neg' : E := μ_neg - μ_bar
    ((1 / 2 : ℝ) • (μ_pos' + μ_neg') = 0) ∧
    (μ_pos' - μ_neg' = μ_pos - μ_neg) ∧
    (inner ℝ μ_pos' μ_neg' = -(1 / 4 : ℝ) * ‖μ_pos - μ_neg‖ ^ 2) ∧
    (μ_pos ≠ μ_neg → inner ℝ μ_pos' μ_neg' < 0) := by
  intro μ_bar μ_pos' μ_neg'
  have hp : μ_pos' = (1 / 2 : ℝ) • (μ_pos - μ_neg) := by
    dsimp [μ_pos', μ_bar]
    module
  have hm : μ_neg' = (-(1 / 2 : ℝ)) • (μ_pos - μ_neg) := by
    dsimp [μ_neg', μ_bar]
    module
  have hzero : (1 / 2 : ℝ) • (μ_pos' + μ_neg') = 0 := by
    rw [hp, hm]
    module
  have hdiff : μ_pos' - μ_neg' = μ_pos - μ_neg := by
    dsimp [μ_pos', μ_neg']
    abel
  have hinner : inner ℝ μ_pos' μ_neg' = -(1 / 4 : ℝ) * ‖μ_pos - μ_neg‖ ^ 2 := by
    rw [hp, hm, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    ring
  refine ⟨hzero, hdiff, hinner, ?_⟩
  intro hne
  have hpos : 0 < ‖μ_pos - μ_neg‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [hinner]
  nlinarith

end
end
end Paper.Chapters.Ch15_SpacetimeRatchetClosure.PullbackIgnition
