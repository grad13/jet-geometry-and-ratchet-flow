module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Tactic

/-!
# Paper.Library.JetGeometry.MetricCurves — Linearized Pullback Metrics & Bilinear Curve Derivatives

Reusable definitions and derivative helpers shared across Chapters 4 and 5:
- `linearizedFirstJet` and `partAMetricAt` for Metric Birth expansions;
- `metric_curve_hasDerivAt`, `weighted_metric_curve_hasDerivAt`, and
  `bilinear_family_metric_hasDerivAt` for differentiable bilinear metric evolution.
-/

namespace Paper.Library.JetGeometry.MetricCurves

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Linearized first jet along a path `θ(t) = θ₀ + t • u` with first-order differential
`DPhi0 : U →ₗ[ℝ] F`, second-order jet `D2Phi0 : U →ₗ[ℝ] U →ₗ[ℝ] F`, and remainder
`R : ℝ → U → F`: `DPhi_t(t)(v) = DPhi0 v + t • D2Phi0 u v + R t v`. -/
def linearizedFirstJet {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : U →ₗ[ℝ] F) (D2Phi0 : U →ₗ[ℝ] U →ₗ[ℝ] F) (R : ℝ → U → F)
    (u : U) (t : ℝ) (v : U) : F :=
  DPhi0 v + t • D2Phi0 u v + R t v

/-- Time-dependent Part A pullback metric induced by `linearizedFirstJet` and a bilinear loss
Hessian `D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ`: `g_A(t)(v, v) = D²ℓ(DΦ_t(v), DΦ_t(v))`. -/
def partAMetricAt {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : U →ₗ[ℝ] F) (D2Phi0 : U →ₗ[ℝ] U →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (R : ℝ → U → F) (u : U) (t : ℝ) (v : U) : ℝ :=
  D2l (linearizedFirstJet DPhi0 D2Phi0 R u t v) (linearizedFirstJet DPhi0 D2Phi0 R u t v)

/-- Exact derivative of a quadratic metric curve `s ↦ B (φ s) (φ s)` for a constant symmetric
continuous bilinear form `B` along a curve `φ` with `HasDerivAt φ q 0`. -/
lemma metric_curve_hasDerivAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hB_symm : ∀ x y : F, B x y = B y x)
    (φ : ℝ → F) (q : F) (hφ : HasDerivAt φ q 0) :
    HasDerivAt (fun s : ℝ => B (φ s) (φ s)) (2 * B q (φ 0)) 0 := by
  have hB_left : HasDerivAt (fun s : ℝ => B (φ s)) (B q) 0 :=
    (B.hasFDerivAt : HasFDerivAt B B (φ 0)).comp_hasDerivAt 0 hφ
  refine (hB_left.clm_apply hφ).congr_deriv ?_
  rw [hB_symm (φ 0) q]
  ring

/-- Exact derivative of `s ↦ c s * B (φ s) (φ s)` combining a loss-side cubic curvature term
`c'` and the second-jet coupling term `2 * c 0 * B q (φ 0)`. -/
lemma weighted_metric_curve_hasDerivAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hB_symm : ∀ x y : F, B x y = B y x)
    (φ : ℝ → F) (q : F) (hφ : HasDerivAt φ q 0)
    (c : ℝ → ℝ) (c' : ℝ) (hc : HasDerivAt c c' 0) :
    HasDerivAt (fun s : ℝ => c s * B (φ s) (φ s))
      (c' * B (φ 0) (φ 0) + 2 * c 0 * B q (φ 0)) 0 := by
  have hB := metric_curve_hasDerivAt B hB_symm φ q hφ
  refine (hc.mul hB).congr_deriv ?_
  ring

/-- Exact derivative of a differentiable bilinear family `s ↦ B s (φ s) (φ s)` with symmetric `B 0`. -/
lemma bilinear_family_metric_hasDerivAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ℝ → (F →L[ℝ] F →L[ℝ] ℝ)) (B' : F →L[ℝ] F →L[ℝ] ℝ)
    (hB : HasDerivAt B B' 0) (hB0_symm : ∀ x y : F, B 0 x y = B 0 y x)
    (φ : ℝ → F) (q : F) (hφ : HasDerivAt φ q 0) :
    HasDerivAt (fun s : ℝ => B s (φ s) (φ s))
      (B' (φ 0) (φ 0) + 2 * B 0 q (φ 0)) 0 := by
  have h1 := hB.clm_apply hφ
  have h2 := h1.clm_apply hφ
  refine h2.congr_deriv ?_
  simp only [add_apply, hB0_symm (φ 0) q]
  ring

end
end
end Paper.Library.JetGeometry.MetricCurves
