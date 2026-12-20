module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicLaplacian.Wavelets.TanhCalculusBounds
public import Paper.Library.HarmonicLaplacian.Wavelets.ReluHaarWavelets
public import Paper.Library.HarmonicLaplacian.Wavelets.ObliqueMomentCalculus
public import Paper.Chapters.Ch07_MotherWavelets.TanhSecondJetWavelet
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch07_MotherWavelets.TanhObliqueDichotomy

Chapter 7 proof of the `tanh` Oblique Leak & Activation Dichotomy (`tanh_oblique_leak_and_activation_dichotomy`).
-/

namespace Paper.Chapters.Ch07_MotherWavelets.TanhObliqueDichotomy

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicLaplacian.Wavelets.TanhCalculusBounds
open Paper.Library.HarmonicLaplacian.Wavelets.ReluHaarWavelets
open Paper.Library.HarmonicLaplacian.Wavelets.ObliqueMomentCalculus
open Paper.Chapters.Ch07_MotherWavelets.TanhSecondJetWavelet
open scoped BigOperators InnerProductSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 2.7 (Smooth `tanh` Oblique Curvature Leak & Inverse Characterization of Underperforming Activations)**:
For any symmetric window `L > 0`, oblique angle cosine `cosθ : ℝ`, and cubic Taylor coefficients
`c₀, c₁, c₂, c₁₁, c₂₂, c₁₂, c₃₀, c₂₁, c₁₂', c₀₃ : ℝ`:
1. **General Cubic Moment-Characterization Identity**:
   For any derivative profile `g : ℝ → ℝ` with integrable moments `M_k = ∫_{-L}^L u^k g(u) du`
   (`k = 0, 1, 2, 3`),
   `∫∫ g(u) g(v) P₃(u, v) = c₀ M₀² + (c₁ + c₂) M₀ M₁ + (c₁₁ + c₂₂) M₀ M₂ + c₁₂ M₁² + (c₃₀ + c₀₃) M₀ M₃ + (c₂₁ + c₁₂') M₁ M₂`.
2. **Inverse Failure Mode 1 (DC-Crosstalk Obstruction when `M₀ ≠ 0`)**:
   - Any continuous strictly positive slope `g > 0` on `[-L, L]` has `M₀ > 0`, producing
     unavoidable `cosθ * c₀ * M₀² ≠ 0` background-density crosstalk on constant density `c₀ ≠ 0`.
   - Concretely, the un-differenced 1st-jet `tanh` slope `tanhSlope` satisfies
     `∫_{-L}^L tanhSlope u du = 2 * Real.tanh L > 0`, incurring `4 * cosθ * c₀ * (Real.tanh L)²`
     DC crosstalk whenever `cosθ ≠ 0` and `c₀ ≠ 0`.
3. **Inverse Failure Mode 2 (Mixed-Hessian Blindness for Even Zero-Mean Profiles)**:
   Any even integrable profile `g (-u) = g u` with `M₀ = 0` automatically has `M₁ = 0` and `M₃ = 0`,
   so the entire cubic oblique cross-term vanishes identically (`= 0`) even when `c₁₂ ≠ 0` and
   `cosθ ≠ 0` — rendering the activation blind to mixed-Hessian curvature.
4. **Exact Smooth `tanh` 2nd-Jet Oblique Mixed-Hessian Curvature-Leak Theorem (`tanhD2`)**:
   The 2nd-jet `tanh` derivative `tanhD2 u = -2 tanh(u) sech²(u)` lies in the exact sweet spot
   (`M₀ = 0, M₂ = 0, M₁ = -2 (Real.tanh L - L * tanhSlope L) < 0`), cancelling all 9 non-mixed
   cubic monomials identically and isolating the mixed Hessian `c₁₂`:
   `cosθ * ∫∫ tanhD2 u * tanhD2 v * P₃(u, v) = cosθ * (4 * (Real.tanh L - L * tanhSlope L)²) * c₁₂`
   with strictly positive sensitivity `0 < 4 * (Real.tanh L - L * tanhSlope L)²`, and every
   4th-order remainder `|R u v| ≤ M₄ * L⁴` is bounded by `4 * |cosθ| * M₄ * L⁶`. -/
theorem tanh_oblique_leak_and_activation_dichotomy
    {L : ℝ} (hL : 0 < L) (cosθ : ℝ)
    (c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ : ℝ) :
    -- (1) General cubic moment-characterization identity
    (∀ (g : ℝ → ℝ),
      IntervalIntegrable (fun u => g u * (1 : ℝ)) MeasureTheory.volume (-L) L →
      IntervalIntegrable (fun u => g u * u) MeasureTheory.volume (-L) L →
      IntervalIntegrable (fun u => g u * u ^ 2) MeasureTheory.volume (-L) L →
      IntervalIntegrable (fun u => g u * u ^ 3) MeasureTheory.volume (-L) L →
      ∫ u in (-L)..L, ∫ v in (-L)..L,
          g u * g v * obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v =
        c₀ * (∫ u in (-L)..L, g u) ^ 2 +
        (c₁ + c₂) * (∫ u in (-L)..L, g u) * (∫ u in (-L)..L, g u * u) +
        (c₁₁ + c₂₂) * (∫ u in (-L)..L, g u) * (∫ u in (-L)..L, g u * u ^ 2) +
        c₁₂ * (∫ u in (-L)..L, g u * u) ^ 2 +
        (c₃₀ + c₀₃) * (∫ u in (-L)..L, g u) * (∫ u in (-L)..L, g u * u ^ 3) +
        (c₂₁ + c₁₂') * (∫ u in (-L)..L, g u * u) * (∫ u in (-L)..L, g u * u ^ 2)) ∧
    -- (2) Failure Mode 1: DC-crosstalk obstruction for positive slopes & concrete tanhSlope witness
    ((∀ (g : ℝ → ℝ), Continuous g → (∀ u ∈ Set.Icc (-L) L, 0 < g u) →
        0 < ∫ u in (-L)..L, g u ∧
        (cosθ ≠ 0 → c₀ ≠ 0 →
          cosθ * (∫ u in (-L)..L, ∫ v in (-L)..L,
            g u * g v * obliqueCubicPoly c₀ 0 0 0 0 0 0 0 0 0 u v) ≠ 0)) ∧
      (∫ u in (-L)..L, tanhSlope u = 2 * Real.tanh L ∧
        0 < 2 * Real.tanh L ∧
        cosθ * (∫ u in (-L)..L, ∫ v in (-L)..L,
          tanhSlope u * tanhSlope v * obliqueCubicPoly c₀ 0 0 0 0 0 0 0 0 0 u v) =
          cosθ * c₀ * (2 * Real.tanh L) ^ 2)) ∧
    -- (3) Failure Mode 2: Even zero-mean profiles are completely blind to mixed Hessian c₁₂
    (∀ (g : ℝ → ℝ),
      (∀ u : ℝ, g (-u) = g u) →
      (∫ u in (-L)..L, g u = 0) →
      IntervalIntegrable (fun u => g u * (1 : ℝ)) MeasureTheory.volume (-L) L →
      IntervalIntegrable (fun u => g u * u) MeasureTheory.volume (-L) L →
      IntervalIntegrable (fun u => g u * u ^ 2) MeasureTheory.volume (-L) L →
      IntervalIntegrable (fun u => g u * u ^ 3) MeasureTheory.volume (-L) L →
      cosθ * (∫ u in (-L)..L, ∫ v in (-L)..L,
        g u * g v * obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v) = 0) ∧
    -- (4) Exact smooth tanh 2nd-jet oblique mixed-Hessian leak + O(L⁶) remainder bound
    (0 < 4 * (Real.tanh L - L * tanhSlope L) ^ 2 ∧
      cosθ * (∫ u in (-L)..L, ∫ v in (-L)..L,
          tanhD2 u * tanhD2 v *
            obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v) =
        cosθ * (4 * (Real.tanh L - L * tanhSlope L) ^ 2) * c₁₂ ∧
      (∀ (R : ℝ → ℝ → ℝ) (M₄ : ℝ), 0 ≤ M₄ →
        (∀ u ∈ Set.Icc (-L) L, ∀ v ∈ Set.Icc (-L) L, |R u v| ≤ M₄ * L ^ 4) →
        |cosθ * (∫ u in (-L)..L, ∫ v in (-L)..L, tanhD2 u * tanhD2 v * R u v)| ≤
          4 * |cosθ| * M₄ * L ^ 6)) := by
  have htanh_all := (tanh_second_jet_mother_wavelet (X := ℝ) (k := 1) le_rfl 0 0
    (fun _ => 0) (fun _ => 0) (by simp) (by simp)).2.2
  have hdtanh : ∀ z : ℝ, HasDerivAt Real.tanh (tanhSlope z) z := fun z => (htanh_all.1 z).1
  have hdtanhSlope : ∀ z : ℝ, HasDerivAt tanhSlope (tanhD2 z) z := fun z => (htanh_all.2.1 z).1
  have hdtanhD2 : ∀ z : ℝ, HasDerivAt tanhD2 (tanhD3 z) z := fun z => (htanh_all.2.2.1 z).1
  have htanhD2_le : ∀ z : ℝ, |tanhD2 z| ≤ 1 := fun z => (htanh_all.2.1 z).2
  have hcont_tanhSlope : Continuous tanhSlope := continuous_iff_continuousAt.mpr fun z =>
    (hdtanhSlope z).continuousAt
  have hcont_tanhD2 : Continuous tanhD2 := continuous_iff_continuousAt.mpr fun z =>
    (hdtanhD2 z).continuousAt
  refine ⟨fun g hi0 hi1 hi2 hi3 =>
      oblique_cubic_moment_identity hi0 hi1 hi2 hi3 c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · -- Failure Mode 1 (general strictly positive continuous slope)
    intro g hg_cont hg_pos
    have hM0_pos : 0 < ∫ u in (-L)..L, g u :=
      intervalIntegral.integral_pos (by linarith) hg_cont.continuousOn
        (fun u hu => (hg_pos u ⟨hu.1.le, hu.2⟩).le) ⟨0, ⟨by linarith, by linarith⟩, hg_pos 0 ⟨by linarith, by linarith⟩⟩
    refine ⟨hM0_pos, ?_⟩
    intro hcos hc0
    have hid := oblique_cubic_moment_identity
      ((hg_cont.mul continuous_const).intervalIntegrable (-L) L)
      ((hg_cont.mul continuous_id).intervalIntegrable (-L) L)
      ((hg_cont.mul (continuous_pow 2)).intervalIntegrable (-L) L)
      ((hg_cont.mul (continuous_pow 3)).intervalIntegrable (-L) L)
      c₀ 0 0 0 0 0 0 0 0 0
    simp only [zero_mul, add_zero] at hid
    rw [hid]
    exact mul_ne_zero hcos (mul_ne_zero hc0 (pow_ne_zero 2 hM0_pos.ne'))
  · -- Failure Mode 1 (concrete tanhSlope witness)
    have hM0_slope : ∫ u in (-L)..L, tanhSlope u = 2 * Real.tanh L := by
      have hint : IntervalIntegrable tanhSlope MeasureTheory.volume (-L) L :=
        hcont_tanhSlope.intervalIntegrable (-L) L
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdtanh x) hint,
          real_tanh_neg L]
      ring
    have h2tanh_pos : 0 < 2 * Real.tanh L := by
      have := real_tanh_pos_of_pos hL; linarith
    have hid := oblique_cubic_moment_identity
      ((hcont_tanhSlope.mul continuous_const).intervalIntegrable (-L) L)
      ((hcont_tanhSlope.mul continuous_id).intervalIntegrable (-L) L)
      ((hcont_tanhSlope.mul (continuous_pow 2)).intervalIntegrable (-L) L)
      ((hcont_tanhSlope.mul (continuous_pow 3)).intervalIntegrable (-L) L)
      c₀ 0 0 0 0 0 0 0 0 0
    simp only [zero_mul, add_zero] at hid
    refine ⟨hM0_slope, h2tanh_pos, ?_⟩
    rw [hid, hM0_slope]
    ring
  · -- Failure Mode 2 (even zero-mean profile => M₁ = M₃ = 0 => total cubic leak = 0)
    intro g heven hM0 hi0 hi1 hi2 hi3
    have hM1 : ∫ u in (-L)..L, g u * u = 0 :=
      integral_odd_eq_zero (fun u => by rw [heven]; ring)
    have hM3 : ∫ u in (-L)..L, g u * u ^ 3 = 0 :=
      integral_odd_eq_zero (fun u => by rw [heven]; ring)
    have hid := oblique_cubic_moment_identity hi0 hi1 hi2 hi3 c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃
    rw [hid, hM0, hM1, hM3]
    ring
  · -- Smooth tanh 2nd-jet (tanhD2) exact oblique mixed-Hessian leak + O(L⁶) remainder bound
    obtain ⟨hm0, hm1, hm2, hsens_pos⟩ := tanhD2_moments hL
    have hcoeff_pos : 0 < 4 * (Real.tanh L - L * tanhSlope L) ^ 2 := by positivity
    have hid := oblique_cubic_moment_identity
      ((hcont_tanhD2.mul continuous_const).intervalIntegrable (-L) L)
      ((hcont_tanhD2.mul continuous_id).intervalIntegrable (-L) L)
      ((hcont_tanhD2.mul (continuous_pow 2)).intervalIntegrable (-L) L)
      ((hcont_tanhD2.mul (continuous_pow 3)).intervalIntegrable (-L) L)
      c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃
    have hexact :
        cosθ * (∫ u in (-L)..L, ∫ v in (-L)..L,
            tanhD2 u * tanhD2 v *
              obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v) =
          cosθ * (4 * (Real.tanh L - L * tanhSlope L) ^ 2) * c₁₂ := by
      rw [hid, hm0, hm1, hm2]
      ring
    refine ⟨hcoeff_pos, hexact, ?_⟩
    intro R M₄ hM₄ hR
    rw [abs_mul]
    have hle : (-L) ≤ L := by linarith
    have hinner_bd : ∀ u ∈ Set.Icc (-L) L,
        |∫ v in (-L)..L, tanhD2 u * tanhD2 v * R u v| ≤ (M₄ * L ^ 4) * (2 * L) := by
      intro u hu
      have hpt : ∀ v ∈ Set.uIoc (-L) L,
          ‖tanhD2 u * tanhD2 v * R u v‖ ≤ M₄ * L ^ 4 := by
        intro v hv
        rw [Set.uIoc_of_le hle] at hv
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 : |tanhD2 u| * |tanhD2 v| ≤ 1 := by
          nlinarith [htanhD2_le u, htanhD2_le v, abs_nonneg (tanhD2 u), abs_nonneg (tanhD2 v)]
        have h2 : |R u v| ≤ M₄ * L ^ 4 := hR u hu v ⟨hv.1.le, hv.2⟩
        nlinarith [abs_nonneg (R u v), mul_nonneg hM₄ (pow_nonneg hL.le 4)]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs] at hnorm
      have habs : |L - -L| = 2 * L := by rw [abs_of_pos (by linarith)]; ring
      rw [habs] at hnorm
      exact hnorm
    have houter_pt : ∀ u ∈ Set.uIoc (-L) L,
        ‖∫ v in (-L)..L, tanhD2 u * tanhD2 v * R u v‖ ≤ (M₄ * L ^ 4) * (2 * L) := by
      intro u hu
      rw [Set.uIoc_of_le hle] at hu
      rw [Real.norm_eq_abs]
      exact hinner_bd u ⟨hu.1.le, hu.2⟩
    have houter := intervalIntegral.norm_integral_le_of_norm_le_const houter_pt
    rw [Real.norm_eq_abs] at houter
    have habs : |L - -L| = 2 * L := by rw [abs_of_pos (by linarith)]; ring
    rw [habs] at houter
    have hbound : |∫ u in (-L)..L, ∫ v in (-L)..L, tanhD2 u * tanhD2 v * R u v| ≤ 4 * M₄ * L ^ 6 := by
      linarith [show (M₄ * L ^ 4) * (2 * L) * (2 * L) = 4 * M₄ * L ^ 6 by ring]
    have hfinal := mul_le_mul_of_nonneg_left hbound (abs_nonneg cosθ)
    linarith [show |cosθ| * (4 * M₄ * L ^ 6) = 4 * |cosθ| * M₄ * L ^ 6 by ring]

/-! ## Section 8: Depth-2 `ReLU` `m`-Dimensional `ℓ¹`-Pyramid Wavelet Packet (Theorem 2.8) -/

end
end
end Paper.Chapters.Ch07_MotherWavelets.TanhObliqueDichotomy
