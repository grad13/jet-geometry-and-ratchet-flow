module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet

/-!
# `Paper.Definition.VanillaModels.TwoLayerM2Model` — Concrete 2-Layer & Bare Relay `(M2)` Models

Concrete parameter structures for the overlapping-initialization two-layer `(M2)` MLP
(`TwoLayerFullParam`) and bare multilayer relay network (`BareMultilayerParam`).
-/

@[expose] public section
namespace Paper.Definition.VanillaModels.TwoLayerM2Model

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet

noncomputable section
set_option autoImplicit false

/-- Trainable parameters `(W₁, w₂, b₂)` of a width-`m` 2-layer `(M2)` MLP. -/
structure TwoLayerFullParam (m d : ℕ) where
  W₁ : Matrix (Fin m) (Fin d) ℝ
  w₂ : Fin m → ℝ
  b₂ : ℝ

/-- Trainable parameters `(w₁, w_rel, v_out)` of a bare `(k + 1)`-layer relay network. -/
structure BareMultilayerParam (k d : ℕ) where
  w₁ : Fin d → ℝ
  w_rel : Fin k → ℝ
  v_out : ℝ

end
end Paper.Definition.VanillaModels.TwoLayerM2Model
