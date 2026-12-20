module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.JetGeometry.MetricCurves
public import Paper.Library.JetGeometry.InfoGeo
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch05_InfoGeoDuality.InfoGeoPullback — Exponential-Family KL Pullback & Amari Info-Geo

Proves Theorems 4.0 and 4.1 of Chapter 5:
- `exp_family_kl_jet_specialization`: Fréchet derivative, Bregman `m`-residual form,
  Part A / Part B composite Hessian identity, kernel orthogonality, and minimal vs. non-minimal
  Fisher positivity;
- `amari_info_geo_pullback`: `e/m`-dual orthogonality at stationarity, exact
  `H_L = G_F` boundary, and Amari–Chentsov Fisher metric evolution.
-/

namespace Paper.Chapters.Ch05_InfoGeoDuality.InfoGeoPullback

open Paper.Library.JetGeometry.MetricCurves
open Paper.Library.JetGeometry.InfoGeo

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Proposition 4.1 / Theorem 4.0 (Exponential-Family KL Pullback Jet Specialization)**:
For `L(θ) = expFamilyKLLoss ψ μ_star (Φ θ) = ψ(Φ(θ)) - ⟨Φ(θ), μ*⟩`:
1. **(a) Exact Fréchet derivative & Bregman `m`-residual form**;
2. **(b) Exact Part A / Part B composite Hessian identity**;
3. **(c) Kernel orthogonality & minimal vs. non-minimal Fisher positivity**. -/
theorem exp_family_kl_jet_specialization
    {U F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ψ : F → ℝ) (μ_star : F) :
    (∀ (Φ : U → F) (θ₀ : U) (η₀ μ_η : F) (DPhi0 : U →L[ℝ] F),
      Φ θ₀ = η₀ →
      HasFDerivAt ψ (innerSL ℝ μ_η) η₀ →
      HasFDerivAt Φ DPhi0 θ₀ →
      HasFDerivAt (fun θ => expFamilyKLLoss ψ μ_star (Φ θ))
        ((innerSL ℝ (μ_η - μ_star)).comp DPhi0) θ₀ ∧
      (∀ u : U, ((innerSL ℝ (μ_η - μ_star)).comp DPhi0) u =
        inner ℝ (μ_η - μ_star) (DPhi0 u)) ∧
      (∀ u ∈ LinearMap.ker DPhi0.toLinearMap,
        ((innerSL ℝ (μ_η - μ_star)).comp DPhi0) u = 0) ∧
      (μ_η = μ_star → (innerSL ℝ (μ_η - μ_star)).comp DPhi0 = 0)) ∧
    (∀ (Φ : U → F) (μ : F → F) (θ₀ : U)
       (DPhi : U → (U →L[ℝ] F)) (D2Phi0 : U →L[ℝ] (U →L[ℝ] F)) (I_eta : F →L[ℝ] F),
      (∀ y₁ y₂ : F, inner ℝ (I_eta y₁) y₂ = inner ℝ y₁ (I_eta y₂)) →
      HasFDerivAt Φ (DPhi θ₀) θ₀ →
      HasFDerivAt μ I_eta (Φ θ₀) →
      HasFDerivAt DPhi D2Phi0 θ₀ →
      ∀ v : U, ∃ h2L_v : U →L[ℝ] ℝ,
        HasFDerivAt (fun θ => ((innerSL ℝ (μ (Φ θ) - μ_star)).comp (DPhi θ)) v) h2L_v θ₀ ∧
        ∀ u : U, h2L_v u =
          inner ℝ (DPhi θ₀ u) (I_eta (DPhi θ₀ v)) +
          inner ℝ (μ (Φ θ₀) - μ_star) (D2Phi0 u v)) ∧
    (∀ (DPhi0 : U →L[ℝ] F) (I_eta : F →L[ℝ] F),
      (∀ u_tan v_ker : U, v_ker ∈ LinearMap.ker DPhi0.toLinearMap →
        inner ℝ (DPhi0 u_tan) (I_eta (DPhi0 v_ker)) = 0) ∧
      ((∀ y : F, y ≠ 0 → 0 < inner ℝ y (I_eta y)) →
        (∀ u : U, DPhi0 u ≠ 0 → 0 < inner ℝ (DPhi0 u) (I_eta (DPhi0 u))) ∧
        (LinearMap.ker DPhi0.toLinearMap = ⊥ →
          ∀ u : U, u ≠ 0 → 0 < inner ℝ (DPhi0 u) (I_eta (DPhi0 u)))) ∧
      (∀ (ones : F) (u : U), I_eta ones = 0 → DPhi0 u = ones →
        inner ℝ (DPhi0 u) (I_eta (DPhi0 u)) = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Φ θ₀ η₀ μ_η DPhi0 hη₀ hψ hΦ
    subst hη₀
    have hlin : HasFDerivAt (fun η : F => inner ℝ η μ_star) (innerSL ℝ μ_star) (Φ θ₀) := by
      have hfn : (fun η : F => inner ℝ η μ_star) = ⇑(innerSL ℝ μ_star) := by
        ext η; simp only [innerSL_apply_apply, real_inner_comm]
      rw [hfn]
      exact (innerSL ℝ μ_star).hasFDerivAt
    have hloss : HasFDerivAt (expFamilyKLLoss ψ μ_star) (innerSL ℝ (μ_η - μ_star)) (Φ θ₀) := by
      refine (hψ.sub hlin).congr_fderiv ?_
      ext y; simp only [sub_apply, innerSL_apply_apply, inner_sub_left]
    refine ⟨hloss.comp θ₀ hΦ, fun u => rfl, ?_, ?_⟩
    · intro u hu
      have hu0 : DPhi0 u = 0 := LinearMap.mem_ker.mp hu
      simp [hu0]
    · intro hμ
      ext u
      simp [hμ]
  · intro Φ μ θ₀ DPhi D2Phi0 I_eta hsymm hΦ hμ hDPhi v
    have h1 : HasFDerivAt (fun θ => μ (Φ θ) - μ_star) (I_eta.comp (DPhi θ₀)) θ₀ :=
      (hμ.comp θ₀ hΦ).sub_const μ_star
    have h2 : HasFDerivAt (fun θ => DPhi θ v)
        ((ContinuousLinearMap.apply ℝ F v).comp D2Phi0) θ₀ :=
      ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt).comp θ₀ hDPhi
    have hin := HasFDerivAt.inner ℝ h1 h2
    refine ⟨_, hin, fun u => ?_⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.apply_apply]
    rw [hsymm (DPhi θ₀ u) (DPhi θ₀ v)]
    ring
  · intro DPhi0 I_eta
    refine ⟨?_, ?_, ?_⟩
    · intro u_tan v_ker hv
      have hv0 : DPhi0 v_ker = 0 := LinearMap.mem_ker.mp hv
      simp [hv0]
    · intro hpd
      refine ⟨fun u hu => hpd (DPhi0 u) hu, fun hker u hu => hpd (DPhi0 u) ?_⟩
      intro h0
      have hmem : u ∈ LinearMap.ker DPhi0.toLinearMap := LinearMap.mem_ker.mpr h0
      rw [hker] at hmem
      exact hu hmem
    · intro ones u hones hu
      simp [hu, hones]

/-- **Theorem 4.1 (Specialization to Amari's Information Geometry)**:
For a stacked exponential family with Fisher bilinear form `I_eta` and `m`-residual functional
`m_res = ⟨μ(η) - μ*, ·⟩`:
1. **Stationarity iff `e/m`-dual orthogonality**;
2. **Exact `H_L = G_F` boundary** at `m_res = 0` or `D2Phi = 0`, and kernel reduction to `Part B`;
3. **Amari–Chentsov Fisher metric evolution** along a differentiable Fisher curve `I_curve`. -/
theorem amari_info_geo_pullback
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F)
    (I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (m_res : F →ₗ[ℝ] ℝ) :
    ((∀ u : U, m_res (DPhi u) = 0) ↔ ∀ y ∈ LinearMap.range DPhi, m_res y = 0) ∧
    ((m_res = 0 ∨ D2Phi = 0) →
      ∀ u v : U, expFamilyHessian DPhi D2Phi I_eta m_res u v = fisherPullback DPhi I_eta u v) ∧
    (∀ u ∈ LinearMap.ker DPhi, ∀ v : U,
      fisherPullback DPhi I_eta u v = 0 ∧
      expFamilyHessian DPhi D2Phi I_eta m_res u v = mResidualSecondForm D2Phi m_res u v) ∧
    (∀ (I_curve : ℝ → (F →L[ℝ] F →L[ℝ] ℝ)) (T_AC : F →L[ℝ] F →L[ℝ] ℝ),
      HasDerivAt I_curve T_AC 0 → (∀ x y : F, I_curve 0 x y = I_curve 0 y x) →
      ∀ (φ : ℝ → F) (q : F), HasDerivAt φ q 0 →
        deriv (fun s : ℝ => I_curve s (φ s) (φ s)) 0 =
          T_AC (φ 0) (φ 0) + 2 * I_curve 0 q (φ 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h y hy
      rcases hy with ⟨u, rfl⟩
      exact h u
    · intro h u
      exact h (DPhi u) ⟨u, rfl⟩
  · rintro (hm | h2) u v
    · unfold expFamilyHessian mResidualSecondForm
      simp [hm]
    · unfold expFamilyHessian mResidualSecondForm
      simp [h2]
  · intro u hu v
    have h0 : DPhi u = 0 := LinearMap.mem_ker.mp hu
    have hF : fisherPullback DPhi I_eta u v = 0 := by
      unfold fisherPullback; rw [h0, map_zero, LinearMap.zero_apply]
    refine ⟨hF, ?_⟩
    unfold expFamilyHessian
    rw [hF, zero_add]
  · intro I_curve T_AC hI hsymm φ q hφ
    exact (bilinear_family_metric_hasDerivAt I_curve T_AC hI hsymm φ q hφ).deriv

end
end
end Paper.Chapters.Ch05_InfoGeoDuality.InfoGeoPullback
