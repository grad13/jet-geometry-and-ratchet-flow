module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicLaplacian.Plancherel.DataShellResolution
public import Paper.Library.HarmonicLaplacian.Plancherel.DualBandCells
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch06_DualPlancherel.DualPlancherelSelection

Chapter 6 proofs of the Dual Kronecker–Laplacian Plancherel Identity (`dual_kronecker_laplacian_plancherel`, `dual_cross_hessian_plancherel`) and Symmetry Selection Rule Vanishing (`symmetry_selection_rule_vanishing`).
-/

namespace Paper.Chapters.Ch06_DualPlancherel.DualPlancherelSelection
open Paper.Definition.TrainingAxioms.T1_DataLaplacian

open Matrix Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicLaplacian.Plancherel.DataShellResolution
open Paper.Library.HarmonicLaplacian.Plancherel.DualBandCells
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 1.1 (Exact Dual Kronecker–Laplacian Plancherel Identity & Cell Orthogonality)**.
For any nested parameter subspace filtration `U₀ ≤ ⋯ ≤ U_K = E` and scalar `p`-orthogonal
data-shell projector resolution `Q_mat`, parameter band projections and data shell projections:
1. commute pointwise;
2. reconstruct every field `g : Fin N → E` across the `(K + 1) × (R + 1)` dual lattice;
3. decompose `L²(p; E)` into pairwise orthogonal 2D cells `(s, r)`; and
4. satisfy the exact zero-error Dual Plancherel Identity. -/
theorem dual_kronecker_laplacian_plancherel {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hU_mono : Monotone U)
    (hU_top : ∀ v : E, ((U (Fin.last K)).starProjection v : E) = v)
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hQ_sum : ∑ r : Fin (R + 1), Q_mat r = 1)
    (hQ_orth : ∀ r r' : Fin (R + 1), r ≠ r' → (Q_mat r)ᵀ * Matrix.diagonal p * Q_mat r' = 0)
    (f g : Fin N → E) :
    (∀ (s : Fin (K + 1)) (r : Fin (R + 1)) (i : Fin N),
      bandProj U s (Q_lift Q_mat r g i) = Q_lift Q_mat r (fun j => bandProj U s (g j)) i) ∧
    (∀ i : Fin N,
      ∑ s : Fin (K + 1), ∑ r : Fin (R + 1), dualBandCell U Q_mat s r g i = g i) ∧
    (∀ (s s' : Fin (K + 1)) (r r' : Fin (R + 1)), (s, r) ≠ (s', r') →
      l2Inner p (dualBandCell U Q_mat s r f) (dualBandCell U Q_mat s' r' g) = 0) ∧
    (l2NormSq p g =
      ∑ s : Fin (K + 1), ∑ r : Fin (R + 1), dualCellEnergy p U Q_mat s r g) :=
  ⟨fun s r i => bandProj_comm_qLift U Q_mat s r g i,
   fun i => dualBandCell_sum_reconstruction U hU_top Q_mat hQ_sum g i,
   fun _ _ _ _ hne => dualBandCell_orthogonal p U hU_mono Q_mat hQ_sum hQ_orth hne f g,
   dual_plancherel_identity p U hU_mono hU_top Q_mat hQ_sum hQ_orth g⟩

/-- **Cross-Hessian / Multi-Column Frobenius Plancherel Corollary**.
Decomposes the `p`-weighted Frobenius energy of an operator family `M : Fin N → Fin d_in → E`
(representing the `d_in` columns of `M(x_i, θ)` in `E`) across all dual `(s, r)` cells without
remainder. -/
theorem dual_cross_hessian_plancherel {N K R d_in : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hU_mono : Monotone U)
    (hU_top : ∀ v : E, ((U (Fin.last K)).starProjection v : E) = v)
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hQ_sum : ∑ r : Fin (R + 1), Q_mat r = 1)
    (hQ_orth : ∀ r r' : Fin (R + 1), r ≠ r' → (Q_mat r)ᵀ * Matrix.diagonal p * Q_mat r' = 0)
    (M : Fin N → Fin d_in → E) :
    ∑ i : Fin N, p i * (∑ c : Fin d_in, ‖M i c‖ ^ 2) =
      ∑ s : Fin (K + 1), ∑ r : Fin (R + 1), ∑ c : Fin d_in,
        dualCellEnergy p U Q_mat s r (fun i => M i c) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol : ∀ c : Fin d_in,
      ∑ i : Fin N, p i * ‖M i c‖ ^ 2 =
        ∑ s : Fin (K + 1), ∑ r : Fin (R + 1),
          dualCellEnergy p U Q_mat s r (fun i => M i c) :=
    fun c => dual_plancherel_identity p U hU_mono hU_top Q_mat hQ_sum hQ_orth (fun i => M i c)
  simp_rw [hcol]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Finset.sum_comm

/-! ## 3. Symmetry Selection Rule & Forbidden High-Stage Vanishing -/

/-- **Theorem 1.2 (Symmetry Selection Rule & Forbidden High-Stage Vanishing)**.
If `g : Fin N → E` takes values in the coarse symmetry subspace `U s₀` (e.g. per-sample gradients
or Cross-Hessian columns evaluated at `θ ∈ U s₀`), then for every high parameter stage `s > s₀`
and every data frequency shell `r`, both the dual cell field `dualBandCell` and its spectral
energy `dualCellEnergy` vanish identically. -/
theorem symmetry_selection_rule_vanishing {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hU_mono : Monotone U)
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    {s₀ s : Fin (K + 1)} (hs : s₀ < s) (r : Fin (R + 1))
    {g : Fin N → E} (hg : ∀ i : Fin N, g i ∈ U s₀) :
    (∀ i : Fin N, dualBandCell U Q_mat s r g i = 0) ∧
      dualCellEnergy p U Q_mat s r g = 0 := by
  have hcell : ∀ i : Fin N, dualBandCell U Q_mat s r g i = 0 := by
    intro i
    exact bandProj_eq_zero_of_mem_of_lt U hU_mono hs (qLift_mem_of_mem Q_mat (U s₀) r hg i)
  refine ⟨hcell, ?_⟩
  unfold dualCellEnergy l2NormSq
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [hcell i]

/-! ## 4. Two-Sided Littlewood–Paley Tight-Frame Equivalence on Kron Shells -/

end
end
end Paper.Chapters.Ch06_DualPlancherel.DualPlancherelSelection
