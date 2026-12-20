module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicLaplacian.Wavelets.ReluHaarWavelets
public import Paper.Library.HarmonicLaplacian.Wavelets.ObliqueMomentCalculus
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch07_MotherWavelets.ReluObliqueCurvatureLeak

Chapter 7 proof of Oblique Mixed-Hessian Curvature Leak (`oblique_mixed_hessian_curvature_leak`).
-/

namespace Paper.Chapters.Ch07_MotherWavelets.ReluObliqueCurvatureLeak

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicLaplacian.Wavelets.ReluHaarWavelets
open Paper.Library.HarmonicLaplacian.Wavelets.ObliqueMomentCalculus
open scoped BigOperators InnerProductSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 2.6 (Oblique Mixed-Hessian Curvature-Leak Theorem)**:
Consider two compactly supported `ReLU` hat wavelets along oblique parent directions
`w_a, w_b` with inner product `cosθ = ⟨w_a, w_b⟩` and half-width `δ > 0`.
1. **Exact Cubic-Order Parity Cancellation & Mixed-Hessian Isolation**:
   Integrating `haarMotherWavelet δ u * haarMotherWavelet δ v` against any 2D cubic Taylor
   polynomial `obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v` over `[-δ, δ]²`
   cancels all 9 non-mixed monomials (`1, u, v, u², v², u³, u²v, uv², v³`) identically,
   yielding the exact closed-form Dirichlet cross-term
   `cosθ * ∫∫ h_δ(u) h_δ(v) P_3(u, v) = cosθ * δ⁴ * c₁₂`.
2. **Factorized / Locally Independent Vanishing**:
   Whenever `c₁₂ = 0` (e.g. a locally factorized 2D marginal density), the leading `δ⁴`
   oblique cross-term vanishes identically (`= 0`) regardless of `cosθ`.
3. **Explicit `O(δ⁶)` Bound on 4th-Order Remainders**:
   For any interval-integrable 4th-order remainder `R : ℝ → ℝ → ℝ` satisfying
   `|R u v| ≤ M₄ * δ⁴` on `[-δ, δ]²`, the residual oblique leak is bounded by
   `|cosθ * ∫∫ h_δ(u) h_δ(v) R(u, v)| ≤ 4 * |cosθ| * M₄ * δ⁶`. -/
theorem oblique_mixed_hessian_curvature_leak
    {δ : ℝ} (hδ : 0 < δ) (cosθ : ℝ)
    (c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ : ℝ) :
    -- (1) Exact cubic-order parity cancellation & mixed-Hessian isolation
    (cosθ * (∫ u in (-δ)..δ, ∫ v in (-δ)..δ,
        haarMotherWavelet δ u * haarMotherWavelet δ v *
          obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v) =
      cosθ * δ ^ 4 * c₁₂) ∧
    -- (2) Exact vanishing when mixed Hessian c₁₂ = 0
    (c₁₂ = 0 → cosθ * (∫ u in (-δ)..δ, ∫ v in (-δ)..δ,
        haarMotherWavelet δ u * haarMotherWavelet δ v *
          obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v) = 0) ∧
    -- (3) Explicit 4 * |cosθ| * M₄ * δ⁶ bound on 4th-order remainders
    (∀ (R : ℝ → ℝ → ℝ) (M₄ : ℝ), 0 ≤ M₄ →
      (∀ u ∈ Set.Icc (-δ) δ, IntervalIntegrable (fun v => haarMotherWavelet δ u * haarMotherWavelet δ v * R u v) MeasureTheory.volume (-δ) δ) →
      (∀ u ∈ Set.Icc (-δ) δ, ∀ v ∈ Set.Icc (-δ) δ, |R u v| ≤ M₄ * δ ^ 4) →
      |cosθ * (∫ u in (-δ)..δ, ∫ v in (-δ)..δ,
        haarMotherWavelet δ u * haarMotherWavelet δ v * R u v)| ≤
          4 * |cosθ| * M₄ * δ ^ 6) := by
  obtain ⟨hm0, hm1, hm2, hm3⟩ := haarMotherWavelet_moments hδ
  have hi0 : IntervalIntegrable (fun v => haarMotherWavelet δ v * (1 : ℝ)) MeasureTheory.volume (-δ) δ :=
    intervalIntegrable_mul_haar hδ continuous_const
  have hi1 : IntervalIntegrable (fun v => haarMotherWavelet δ v * v) MeasureTheory.volume (-δ) δ :=
    intervalIntegrable_mul_haar hδ continuous_id
  have hi2 : IntervalIntegrable (fun v => haarMotherWavelet δ v * v ^ 2) MeasureTheory.volume (-δ) δ :=
    intervalIntegrable_mul_haar hδ (continuous_pow 2)
  have hi3 : IntervalIntegrable (fun v => haarMotherWavelet δ v * v ^ 3) MeasureTheory.volume (-δ) δ :=
    intervalIntegrable_mul_haar hδ (continuous_pow 3)
  have hinner : ∀ u : ℝ,
      ∫ v in (-δ)..δ, haarMotherWavelet δ u * haarMotherWavelet δ v *
          obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v =
        haarMotherWavelet δ u *
          (-(δ ^ 2) * (c₂ + c₁₂ * u + c₂₁ * u ^ 2) + (-(δ ^ 4) / 2) * c₀₃) := by
    intro u
    have hsplit : ∀ v : ℝ,
        haarMotherWavelet δ u * haarMotherWavelet δ v *
            obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v =
          (haarMotherWavelet δ u * (c₀ + c₁ * u + c₁₁ * u ^ 2 + c₃₀ * u ^ 3)) *
              (haarMotherWavelet δ v * (1 : ℝ)) +
          (haarMotherWavelet δ u * (c₂ + c₁₂ * u + c₂₁ * u ^ 2)) *
              (haarMotherWavelet δ v * v) +
          (haarMotherWavelet δ u * (c₂₂ + c₁₂' * u)) *
              (haarMotherWavelet δ v * v ^ 2) +
          (haarMotherWavelet δ u * c₀₃) *
              (haarMotherWavelet δ v * v ^ 3) := by
      intro v; unfold obliqueCubicPoly; ring
    simp_rw [hsplit]
    have ha := hi0.const_mul (haarMotherWavelet δ u * (c₀ + c₁ * u + c₁₁ * u ^ 2 + c₃₀ * u ^ 3))
    have hb := hi1.const_mul (haarMotherWavelet δ u * (c₂ + c₁₂ * u + c₂₁ * u ^ 2))
    have hc := hi2.const_mul (haarMotherWavelet δ u * (c₂₂ + c₁₂' * u))
    have hd := hi3.const_mul (haarMotherWavelet δ u * c₀₃)
    rw [intervalIntegral.integral_add ((ha.add hb).add hc) hd,
        intervalIntegral.integral_add (ha.add hb) hc,
        intervalIntegral.integral_add ha hb]
    simp_rw [intervalIntegral.integral_const_mul]
    have hm0' : ∫ v in (-δ)..δ, haarMotherWavelet δ v * (1 : ℝ) = 0 := by
      simpa [mul_one] using hm0
    rw [hm0', hm1, hm2, hm3]
    ring
  have hmain :
      cosθ * (∫ u in (-δ)..δ, ∫ v in (-δ)..δ,
          haarMotherWavelet δ u * haarMotherWavelet δ v *
            obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v) =
        cosθ * δ ^ 4 * c₁₂ := by
    simp_rw [hinner]
    have hrew : ∀ u : ℝ,
        haarMotherWavelet δ u *
            (-(δ ^ 2) * (c₂ + c₁₂ * u + c₂₁ * u ^ 2) + (-(δ ^ 4) / 2) * c₀₃) =
          (-(δ ^ 2) * c₂ + (-(δ ^ 4) / 2) * c₀₃) * (haarMotherWavelet δ u * (1 : ℝ)) +
          (-(δ ^ 2) * c₁₂) * (haarMotherWavelet δ u * u) +
          (-(δ ^ 2) * c₂₁) * (haarMotherWavelet δ u * u ^ 2) := fun u => by ring
    simp_rw [hrew]
    have hu0 := hi0.const_mul (-(δ ^ 2) * c₂ + (-(δ ^ 4) / 2) * c₀₃)
    have hu1 := hi1.const_mul (-(δ ^ 2) * c₁₂)
    have hu2 := hi2.const_mul (-(δ ^ 2) * c₂₁)
    rw [intervalIntegral.integral_add (hu0.add hu1) hu2,
        intervalIntegral.integral_add hu0 hu1]
    simp_rw [intervalIntegral.integral_const_mul]
    have hm0' : ∫ u in (-δ)..δ, haarMotherWavelet δ u * (1 : ℝ) = 0 := by
      simpa [mul_one] using hm0
    rw [hm0', hm1, hm2]
    ring
  refine ⟨hmain, fun hc => by rw [hmain, hc]; ring, ?_⟩
  intro R M₄ hM₄ _hInt hR
  rw [abs_mul]
  have hle : (-δ) ≤ δ := by linarith
  have hhaar_le : ∀ z : ℝ, |haarMotherWavelet δ z| ≤ 1 := by
    intro z; unfold haarMotherWavelet
    split_ifs <;> norm_num
  have hinner_bd : ∀ u ∈ Set.Icc (-δ) δ,
      |∫ v in (-δ)..δ, haarMotherWavelet δ u * haarMotherWavelet δ v * R u v| ≤
        (M₄ * δ ^ 4) * (2 * δ) := by
    intro u hu
    have hpt : ∀ v ∈ Set.uIoc (-δ) δ,
        ‖haarMotherWavelet δ u * haarMotherWavelet δ v * R u v‖ ≤ M₄ * δ ^ 4 := by
      intro v hv
      rw [Set.uIoc_of_le hle] at hv
      have hv_icc : v ∈ Set.Icc (-δ) δ := ⟨hv.1.le, hv.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |haarMotherWavelet δ u| * |haarMotherWavelet δ v| ≤ 1 := by
        nlinarith [hhaar_le u, hhaar_le v, abs_nonneg (haarMotherWavelet δ u),
          abs_nonneg (haarMotherWavelet δ v)]
      have h2 : |R u v| ≤ M₄ * δ ^ 4 := hR u hu v hv_icc
      nlinarith [abs_nonneg (R u v), mul_nonneg hM₄ (pow_nonneg hδ.le 4)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hnorm
    have habs : |δ - -δ| = 2 * δ := by
      rw [abs_of_pos (by linarith)]; ring
    rw [habs] at hnorm
    exact hnorm
  have houter_pt : ∀ u ∈ Set.uIoc (-δ) δ,
      ‖∫ v in (-δ)..δ, haarMotherWavelet δ u * haarMotherWavelet δ v * R u v‖ ≤
        (M₄ * δ ^ 4) * (2 * δ) := by
    intro u hu
    rw [Set.uIoc_of_le hle] at hu
    rw [Real.norm_eq_abs]
    exact hinner_bd u ⟨hu.1.le, hu.2⟩
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const houter_pt
  rw [Real.norm_eq_abs] at houter
  have habs : |δ - -δ| = 2 * δ := by
    rw [abs_of_pos (by linarith)]; ring
  rw [habs] at houter
  have hbound : |∫ u in (-δ)..δ, ∫ v in (-δ)..δ,
      haarMotherWavelet δ u * haarMotherWavelet δ v * R u v| ≤ 4 * M₄ * δ ^ 6 := by
    linarith [show (M₄ * δ ^ 4) * (2 * δ) * (2 * δ) = 4 * M₄ * δ ^ 6 by ring]
  have hfinal := mul_le_mul_of_nonneg_left hbound (abs_nonneg cosθ)
  linarith [show |cosθ| * (4 * M₄ * δ ^ 6) = 4 * |cosθ| * M₄ * δ ^ 6 by ring]

/-! ## Section 7: Smooth `tanh` Oblique Curvature Leak & Inverse Activation Dichotomy (Theorem 2.7) -/

end
end
end Paper.Chapters.Ch07_MotherWavelets.ReluObliqueCurvatureLeak
