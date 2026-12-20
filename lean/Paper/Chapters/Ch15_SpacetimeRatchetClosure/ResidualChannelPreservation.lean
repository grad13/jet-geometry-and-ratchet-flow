module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.JetGeometry.TransportBounds

/-!
# Chapter 15: Residual Channel Preservation vs. Plain-MLP Decay (`theorem_2_5`)

Monograph theorem establishing residual-skip channel preservation versus plain-MLP exponential
decay, moved to Chapter 15 (`ch11_batchnorm_and_optimizers.tex`) to match the monograph chapter
organization 1-to-1.
-/

@[expose] public section
namespace Paper.Chapters.Ch15_SpacetimeRatchetClosure.ResidualChannelPreservation

open scoped BigOperators
open Paper.Library.JetGeometry.TransportBounds

noncomputable section
set_option autoImplicit false

/-- **Theorem 2.5 (Plain-MLP Exponential Decay vs. Residual Channel Preservation)**:
1. **(a) Plain-MLP exponential decay**: If `‖J m‖ ≤ ρ` (`0 ≤ ρ`), then `‖cLinSeg J a len‖ ≤ ρ ^ len`,
   and every layer-`l` (`l < L`) channel decays with norm at most `ρ ^ (L - 1 + l) * ‖Q l‖ * ‖u‖ * ‖v‖`.
2. **(b) Residual uniform preservation**: If `J m = id + A m` with `∑ m ∈ Ico a (a + len), ‖A m‖ ≤ ε`,
   then `‖cLinSeg J a len - id‖ ≤ exp (∑ m ∈ Ico a (a + len), ‖A m‖) - 1 ≤ exp ε - 1`;
   whenever `exp ε - 1 ≤ δ` (in particular `δ = 1 / 2`), every vector is preserved up to
   `(1 - δ) * ‖w‖ ≤ ‖cLinSeg J a len w‖ ≤ (1 + δ) * ‖w‖`, and under `∑ m ∈ range L, ‖A m‖ ≤ ε`
   every layer-`l` channel deviates from `Q l u v` by at most `((1 + δ) ^ 3 - 1) * ‖Q l‖ * ‖u‖ * ‖v‖`,
   independently of depth `L`. -/
theorem residual_channel_preservation_vs_plain_decay
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : ℕ → V →L[ℝ] V →L[ℝ] V) :
    (∀ (J : ℕ → V →L[ℝ] V) (ρ : ℝ), 0 ≤ ρ → (∀ m, ‖J m‖ ≤ ρ) →
      (∀ a len, ‖cLinSeg J a len‖ ≤ ρ ^ len) ∧
      (∀ L l, l < L → ∀ u v : V,
        ‖cLinSeg J (l + 1) (L - 1 - l) (Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v))‖ ≤
          ρ ^ (L - 1 + l) * ‖Q l‖ * ‖u‖ * ‖v‖)) ∧
    (∀ (J A : ℕ → V →L[ℝ] V), (∀ m, J m = ContinuousLinearMap.id ℝ V + A m) →
      (∀ a len ε, ∑ m ∈ Finset.Ico a (a + len), ‖A m‖ ≤ ε →
        ‖cLinSeg J a len - ContinuousLinearMap.id ℝ V‖ ≤
          Real.exp (∑ m ∈ Finset.Ico a (a + len), ‖A m‖) - 1 ∧
        ‖cLinSeg J a len - ContinuousLinearMap.id ℝ V‖ ≤ Real.exp ε - 1) ∧
      (∀ a len ε δ, ∑ m ∈ Finset.Ico a (a + len), ‖A m‖ ≤ ε → Real.exp ε - 1 ≤ δ →
        ∀ w : V, (1 - δ) * ‖w‖ ≤ ‖cLinSeg J a len w‖ ∧ ‖cLinSeg J a len w‖ ≤ (1 + δ) * ‖w‖) ∧
      (∀ L l ε δ, l < L → ∑ m ∈ Finset.range L, ‖A m‖ ≤ ε → Real.exp ε - 1 ≤ δ →
        ∀ u v : V,
          ‖cLinSeg J (l + 1) (L - 1 - l) (Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v)) - Q l u v‖ ≤
            ((1 + δ) ^ 3 - 1) * ‖Q l‖ * ‖u‖ * ‖v‖) ∧
      (∀ L l ε, l < L → ∑ m ∈ Finset.range L, ‖A m‖ ≤ ε → Real.exp ε - 1 ≤ (1 / 2 : ℝ) →
        ∀ u v : V,
          ‖cLinSeg J (l + 1) (L - 1 - l) (Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v)) - Q l u v‖ ≤
            ((3 / 2 : ℝ) ^ 3 - 1) * ‖Q l‖ * ‖u‖ * ‖v‖)) := by
  refine ⟨?_, ?_⟩
  · intro J ρ hρ hJ
    exact ⟨fun a len => cLinSeg_opNorm_le J hρ hJ a len,
      fun L l hl u v => plain_channel_norm_le J Q hρ hJ hl u v⟩
  · intro J A hJ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a len ε hsum
      exact ⟨cLinSeg_residual_sub_id_norm_le_sum J A hJ a len,
        cLinSeg_residual_sub_id_norm_le J A hJ hsum⟩
    · intro a len ε δ hsum hδ w
      exact residual_two_sided_bounds (cLinSeg J a len)
        ((cLinSeg_residual_sub_id_norm_le J A hJ hsum).trans hδ) w
    · intro L l ε δ hl hsum hδ u v
      exact residual_channel_sub_norm_le J A Q hJ hl hsum hδ u v
    · intro L l ε hl hsum hδ u v
      have h := residual_channel_sub_norm_le J A Q hJ hl hsum hδ u v
      norm_num at h ⊢
      exact h

end
end Paper.Chapters.Ch15_SpacetimeRatchetClosure.ResidualChannelPreservation
