module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# `Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses` — Training Axiom (T2): Base-Space CE & Binary Logistic Losses

Pure definitions for Training Axiom **(T2)** on finite-sample logit base space `F = ℝ^{N × C}`
(`LogitSpace`, Frobenius inner product/norm, Softmax probabilities, Cross-Entropy residuals and
empirical CE loss, plus binary two-valley logistic residual and loss).
-/

@[expose] public section
namespace Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

open scoped BigOperators

noncomputable section
set_option autoImplicit false

/-- Finite-sample logit base space `F = ℝ^{N × C}` (neuron-coordinate-free). -/
abbrev LogitSpace (N C : ℕ) : Type := Fin N → Fin C → ℝ

/-- Frobenius inner product on `LogitSpace N C`. -/
def baseInner {N C : ℕ} (A B : LogitSpace N C) : ℝ :=
  ∑ i : Fin N, ∑ c : Fin C, A i c * B i c

/-- Squared Frobenius norm on `LogitSpace N C`. -/
def baseNormSq {N C : ℕ} (A : LogitSpace N C) : ℝ :=
  ∑ i : Fin N, ∑ c : Fin C, (A i c) ^ 2

/-- Frobenius norm on `LogitSpace N C`. -/
def baseNorm {N C : ℕ} (A : LogitSpace N C) : ℝ := Real.sqrt (baseNormSq A)

/-- Samplewise softmax probability `exp(f_{i,c}) / ∑_k exp(f_{i,k})` on `LogitSpace N C`. -/
def logitProb {N C : ℕ} (f : LogitSpace N C) : LogitSpace N C :=
  fun i c => Real.exp (f i c) / ∑ k : Fin C, Real.exp (f i k)

/-- Base-space Cross-Entropy residual `R_{i,c} = (1 / N) (p_{i,c} - 1_{c = y_i})`. -/
def baseResidual {N C : ℕ} (p : LogitSpace N C) (y : Fin N → Fin C) : LogitSpace N C :=
  fun i c => (1 / (N : ℝ)) * (p i c - if c = y i then (1 : ℝ) else 0)

/-- Empirical Cross-Entropy loss `(1 / N) ∑_i (-log p_{i, y_i})` from probabilities `p`. -/
def empiricalCELossFromProb {N C : ℕ} (p : LogitSpace N C) (y : Fin N → Fin C) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (-Real.log (p i (y i)))

/-- Empirical Cross-Entropy loss on the logit base space `F = LogitSpace N C`. -/
def empiricalCELoss {N C : ℕ} (f : LogitSpace N C) (y : Fin N → Fin C) : ℝ :=
  empiricalCELossFromProb (logitProb f) y

/-- Binary logistic Cross-Entropy residual `1 / (1 + exp u) ∈ (0, 1)`. -/
def logisticResidual (u : ℝ) : ℝ := 1 / (1 + Real.exp u)

/-- Mean two-valley binary Cross-Entropy loss `(1/2) (log(1 + exp(-f_+)) + log(1 + exp(f_-)))`. -/
def binaryLogisticLoss (f_pos f_neg : ℝ) : ℝ :=
  (1 / 2) * (Real.log (1 + Real.exp (-f_pos)) + Real.log (1 + Real.exp f_neg))

end
end Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
