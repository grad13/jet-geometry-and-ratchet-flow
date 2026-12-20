module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# `Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss` — Training Axiom (T2): Bregman–Margin Loss Class

Pure definitions for Training Axiom **(T2)** (coordinate-free `BregmanMarginLoss` structure
unifying Softmax CE, BCE/DPO, and InfoNCE/CLIP, together with the DPO, InfoNCE, and MSE
loss/gradient primitives).
-/

@[expose] public section
namespace Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss

open scoped BigOperators

noncomputable section
set_option autoImplicit false

/-- Coordinate-free limit-purged Bregman–Margin loss over any finite output/logit index type `I`. -/
structure BregmanMarginLoss (I : Type*) [Fintype I] where
  loss : (I → ℝ) → ℝ
  grad : (I → ℝ) → (I → ℝ)
  L_smooth : ℝ
  hL_pos : 0 < L_smooth
  loss_nonneg : ∀ z : I → ℝ, 0 ≤ loss z
  bregman_nonneg : ∀ z u : I → ℝ, 0 ≤ loss (z + u) - loss z - dotProduct (grad z) u
  bregman_quad_upper : ∀ z u : I → ℝ,
    loss (z + u) - loss z - dotProduct (grad z) u ≤ (L_smooth / 2) * dotProduct u u

/-- Finite-index shorthand `BregmanMarginLoss (Fin D)`. -/
abbrev BregmanMarginLossFin (D : ℕ) : Type := BregmanMarginLoss (Fin D)

/-- Binary DPO / logistic margin loss `log(1 + exp(-β m))`. -/
def dpoLoss (β m : ℝ) : ℝ := Real.log (1 + Real.exp (-β * m))

/-- Derivative of `dpoLoss` with respect to margin `m`: `-β / (1 + exp(β m))`. -/
def dpoGrad (β m : ℝ) : ℝ := -β / (1 + Real.exp (β * m))

/-- Polysemous mixture DPO loss `q * dpoLoss β m + (1 - q) * dpoLoss β (-m)`. -/
def polyDpoLoss (q β m : ℝ) : ℝ := q * dpoLoss β m + (1 - q) * dpoLoss β (-m)

/-- Temperature-scaled InfoNCE / CLIP loss `log(∑_k exp(s_k / τ)) - s_{k₀} / τ`. -/
def infoNCELoss {K : Type*} [Fintype K] (τ : ℝ) (k₀ : K) (s : K → ℝ) : ℝ :=
  Real.log (∑ k : K, Real.exp (s k / τ)) - s k₀ / τ

/-- InfoNCE / CLIP softmax probability `exp(s_k / τ) / ∑_j exp(s_j / τ)`. -/
def infoNCEProb {K : Type*} [Fintype K] (τ : ℝ) (s : K → ℝ) (k : K) : ℝ :=
  Real.exp (s k / τ) / ∑ j : K, Real.exp (s j / τ)

/-- InfoNCE / CLIP score gradient `(1 / τ) (p_k - 1_{k = k₀})`. -/
def infoNCEGrad {K : Type*} [Fintype K] [DecidableEq K] (τ : ℝ) (k₀ : K) (s : K → ℝ) (k : K) : ℝ :=
  (1 / τ) * (infoNCEProb τ s k - if k = k₀ then 1 else 0)

/-- Squared-margin MSE baseline loss `(1/2) (m - 1)²` (converse lacking margin self-quenching). -/
def mseLoss (m : ℝ) : ℝ := (1 / 2 : ℝ) * (m - 1) ^ 2

/-- Derivative of `mseLoss`: `m - 1`. -/
def mseGrad (m : ℝ) : ℝ := m - 1

end
end Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
