module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Mathlib.Data.Matrix.Basic

/-!
# `Paper.Definition.TrainingAxioms.T1_DataLaplacian` — Training Axiom (T1): Intrinsic Data Laplacian

Pure definitions for Training Axiom **(T1)** (observer-side data Laplacian `L_U`, orthogonal
`L²(p)` data-shell resolutions, hierarchical Data-DAG Dirichlet forms, measure-weighted kernel
Dirichlet energies, and strict/non-strict class-margin predicates).
-/

@[expose] public section
namespace Paper.Definition.TrainingAxioms.T1_DataLaplacian

open scoped BigOperators
open Paper.Definition.ModelAxioms.M1_RedundantJetFiber

noncomputable section
set_option autoImplicit false

/-- Weighted `L²(p; E)` inner product on `Fin N → E`. -/
def l2Inner {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ) (f g : Fin N → E) : ℝ :=
  ∑ i : Fin N, p i * inner ℝ (f i) (g i)

/-- Weighted `L²(p; E)` squared norm on `Fin N → E`. -/
def l2NormSq {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ) (g : Fin N → E) : ℝ :=
  ∑ i : Fin N, p i * ‖g i‖ ^ 2

/-- An orthogonal `L²(p)` data-shell decomposition of `Fin N → E` into `R + 1` shells,
compatible with `ℝ`-linear maps on the fiber `E`. -/
structure IsDataShellResolution {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ) {R : ℕ} (Q : Fin (R + 1) → (Fin N → E) → (Fin N → E)) : Prop where
  complete : ∀ (g : Fin N → E) (i : Fin N), ∑ r : Fin (R + 1), Q r g i = g i
  orthogonal : ∀ (r r' : Fin (R + 1)), r ≠ r' → ∀ (f g : Fin N → E),
    l2Inner p (Q r f) (Q r' g) = 0
  map_linear : ∀ (r : Fin (R + 1)) (T : E →ₗ[ℝ] E) (g : Fin N → E) (i : Fin N),
    Q r (fun j => T (g j)) i = T (Q r g i)

/-- Componentwise lift of scalar `(N × N)` data-shell matrices `Q_mat r` to vector-valued fields
`Fin N → E`. -/
def Q_lift {N R : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (r : Fin (R + 1)) (g : Fin N → E) : Fin N → E :=
  fun i => ∑ j : Fin N, Q_mat r i j • g j

/-- Hierarchical tree Dirichlet form `E_tree(u) = ∑ r, lam r * ‖bandProj V r u‖ ^ 2`. -/
def treeDirichlet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {R : ℕ} (V : Fin (R + 1) → Submodule ℝ H)
    (lam : Fin (R + 1) → ℝ) (u : H) : ℝ :=
  ∑ r : Fin (R + 1), lam r * ‖bandProj V r u‖ ^ 2

/-- Conductance-penalized label-bundling Dirichlet form
`E_gamma(u) = E_dag(u) + γ * ‖u - Q_y u‖ ^ 2`. -/
def E_gamma {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (V_y : Submodule ℝ H) (E_dag : H → ℝ) (γ : ℝ) (u : H) : ℝ :=
  E_dag u + γ * ‖u - (V_y.starProjection u : H)‖ ^ 2

/-- Squared Euclidean norm `∑_c z_c²` on finite class-logit vectors. -/
def vecSq {C : Type*} [Fintype C] (z : C → ℝ) : ℝ := ∑ c : C, (z c) ^ 2

/-- Measure-weighted bilinear cross-Dirichlet energy between distributions `μ` and `ν`. -/
def kernelCrossDirichlet {X C : Type*} [Fintype X] [Fintype C]
    (K : X → X → ℝ) (μ ν : X → ℝ) (f : X → C → ℝ) : ℝ :=
  ∑ x : X, ∑ x' : X, μ x * ν x' * K x x' * vecSq (fun c => f x c - f x' c)

/-- Measure-weighted kernel self-Dirichlet energy `(1/2) * kernelCrossDirichlet K μ μ f`. -/
def kernelSelfDirichlet {X C : Type*} [Fintype X] [Fintype C]
    (K : X → X → ℝ) (μ : X → ℝ) (f : X → C → ℝ) : ℝ :=
  (1 / 2 : ℝ) * kernelCrossDirichlet K μ μ f

/-- Non-strict class-margin predicate `∀ c ≠ y, γ ≤ z y - z c`. -/
def HasClassMargin {C : Type*} (z : C → ℝ) (y : C) (γ : ℝ) : Prop :=
  ∀ c : C, c ≠ y → γ ≤ z y - z c

/-- Strict class-margin predicate `∀ c ≠ y, γ < z y - z c`. -/
def HasStrictClassMargin {C : Type*} (z : C → ℝ) (y : C) (γ : ℝ) : Prop :=
  ∀ c : C, c ≠ y → γ < z y - z c

/-- `0–1` margin error indicator (`0` when `HasStrictClassMargin z y γ`, else `1`). -/
def marginErrInd {C : Type*} (z : C → ℝ) (y : C) (γ : ℝ) : ℝ :=
  open Classical in if HasStrictClassMargin z y γ then 0 else 1

/-- Mean-centered class logits `z c - (1/|C|) ∑_k z k`. -/
def centerLogits {C : Type*} [Fintype C] (z : C → ℝ) : C → ℝ :=
  fun c => z c - (∑ k : C, z k) / (Fintype.card C : ℝ)

end
end Paper.Definition.TrainingAxioms.T1_DataLaplacian
