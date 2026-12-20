module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.JetGeometry.InfoGeo
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch05_InfoGeoDuality.SingularDualConnections — Dual Connections & Radical Christoffel Forms

Proves Theorems 4.1b, 4.1c, and 4.1d of Chapter 5:
- `connection_invariance_and_exact_boundary`: ambient Christoffel vanishing on
  `ker DPhi`, exact `H_L = G_F` iff criterion, and singular `T_AC` vanishing;
- `polarized_dual_connection_identity`: polarized Fisher metric derivative equals
  `Γ^(e)_{wuv} + Γ^(m)_{wvu}`;
- `radical_christoffel_equals_schur_shift`: on `K₁ × K₁ × E`, both first-kind dual
  Christoffel forms equal the chart-dependent Schur-complement shift pairing `I_η(DΦ w*, DΦ w)`.
-/

namespace Paper.Chapters.Ch05_InfoGeoDuality.SingularDualConnections

open Paper.Library.JetGeometry.InfoGeo

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 4.1b (Connection Invariance on `ker DPhi`, Exact `H_L = G_F` Iff, and Singular `T_AC` Vanishing)**:
1. Ambient Christoffel vanishing on `ker DPhi` for any ambient connection `Γ`.
2. Exact `H_L = G_F` iff `∀ u v, m_res (D2Phi u v) = 0`.
3. Amari–Chentsov skewness vanishing along singular steps `w ∈ ker DPhi`. -/
theorem connection_invariance_and_exact_boundary
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F)
    (I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (m_res : F →ₗ[ℝ] ℝ) :
    (∀ (Γ : F →ₗ[ℝ] F →ₗ[ℝ] F) (u v : U),
      (u ∈ LinearMap.ker DPhi ∨ v ∈ LinearMap.ker DPhi) → Γ (DPhi u) (DPhi v) = 0) ∧
    ((∀ u v : U, expFamilyHessian DPhi D2Phi I_eta m_res u v = fisherPullback DPhi I_eta u v) ↔
      (∀ u v : U, m_res (D2Phi u v) = 0)) ∧
    (∀ (T : F →ₗ[ℝ] F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (u w : U),
      w ∈ LinearMap.ker DPhi → T (DPhi u) (DPhi u) (DPhi w) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro Γ u v (hu | hv)
    · rw [LinearMap.mem_ker.mp hu, map_zero, LinearMap.zero_apply]
    · rw [LinearMap.mem_ker.mp hv, map_zero]
  · constructor
    · intro h u v
      have huv := h u v
      unfold expFamilyHessian mResidualSecondForm at huv
      linarith
    · intro h u v
      unfold expFamilyHessian mResidualSecondForm
      rw [h u v, add_zero]
  · intro T u w hw
    rw [LinearMap.mem_ker.mp hw, map_zero]

/-- **Theorem 4.1c (Polarized Dual-Connection Metric Identity)**:
The polarized directional derivative of the pullback Fisher metric equals the exact sum of the
first-kind `e`- and `m`-Christoffel forms `Γ^(e)_{wuv} + Γ^(m)_{wvu}`. -/
theorem polarized_dual_connection_identity
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F)
    (I_curve : ℝ → (F →L[ℝ] F →L[ℝ] ℝ))
    (T_AC_w : F →L[ℝ] F →L[ℝ] ℝ)
    (w u v : U)
    (hI : HasDerivAt I_curve T_AC_w 0)
    (φ_u φ_v : ℝ → F)
    (hu0 : φ_u 0 = DPhi u) (hv0 : φ_v 0 = DPhi v)
    (hφu : HasDerivAt φ_u (D2Phi w u) 0) (hφv : HasDerivAt φ_v (D2Phi w v) 0) :
    deriv (fun s : ℝ => I_curve s (φ_u s) (φ_v s)) 0 =
      I_curve 0 (D2Phi w u) (DPhi v) +
      (I_curve 0 (DPhi u) (D2Phi w v) + T_AC_w (DPhi u) (DPhi v)) := by
  have h1 : HasDerivAt (fun s => I_curve s (φ_u s))
      (T_AC_w (φ_u 0) + I_curve 0 (D2Phi w u)) 0 :=
    hI.clm_apply hφu
  have h2 : HasDerivAt (fun s => (I_curve s (φ_u s)) (φ_v s))
      ((T_AC_w (φ_u 0) + I_curve 0 (D2Phi w u)) (φ_v 0) +
        (I_curve 0 (φ_u 0)) (D2Phi w v)) 0 :=
    h1.clm_apply hφv
  rw [h2.deriv, hu0, hv0]
  simp only [add_apply]
  ring

/-- **Theorem 4.1d (Radical First-Kind Christoffel Form Equals the Schur-Complement Shift `w_star`)**:
For `u, v ∈ ker DPhi` and `D2Phi u v = DPhi w_star + q_perp` with `q_perp ⊥_{I_eta} im DPhi`,
both first-kind dual Christoffel forms coincide and equal `I_eta (DPhi w_star) (DPhi w)`. -/
theorem radical_christoffel_equals_schur_shift
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F)
    (I_eta : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (T_AC : F →ₗ[ℝ] F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hI_symm : ∀ x y : F, I_eta x y = I_eta y x)
    (u v w : U) (hu : u ∈ LinearMap.ker DPhi) (hv : v ∈ LinearMap.ker DPhi)
    (w_star : U) (q_perp : F)
    (hdecomp : D2Phi u v = DPhi w_star + q_perp)
    (horth : ∀ z : U, I_eta q_perp (DPhi z) = 0) :
    eConnectionFirstKind DPhi D2Phi I_eta u v w = I_eta (DPhi w_star) (DPhi w) ∧
    mConnectionFirstKind DPhi D2Phi I_eta T_AC u v w = I_eta (DPhi w_star) (DPhi w) := by
  have hu0 : DPhi u = 0 := LinearMap.mem_ker.mp hu
  have hv0 : DPhi v = 0 := LinearMap.mem_ker.mp hv
  have he : eConnectionFirstKind DPhi D2Phi I_eta u v w = I_eta (DPhi w_star) (DPhi w) := by
    unfold eConnectionFirstKind
    rw [hdecomp, map_add, LinearMap.add_apply, horth w, add_zero]
  have hm : mConnectionFirstKind DPhi D2Phi I_eta T_AC u v w = I_eta (DPhi w_star) (DPhi w) := by
    unfold mConnectionFirstKind
    simp only [hu0, hv0, map_zero, LinearMap.zero_apply, add_zero]
    rw [hI_symm, hdecomp, map_add, LinearMap.add_apply, horth w, add_zero]
  exact ⟨he, hm⟩

end
end
end Paper.Chapters.Ch05_InfoGeoDuality.SingularDualConnections
