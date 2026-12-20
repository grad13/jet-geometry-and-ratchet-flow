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
import Mathlib.Tactic

/-!
# Paper.Library.HarmonicLaplacian.Wavelets.ObliqueMomentCalculus

Haar and `tanh''` moment identities, oblique cubic polynomial form, and odd-integrand vanishing lemmas.
-/

namespace Paper.Library.HarmonicLaplacian.Wavelets.ObliqueMomentCalculus

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicLaplacian.Wavelets.TanhCalculusBounds
open Paper.Library.HarmonicLaplacian.Wavelets.ReluHaarWavelets
open scoped BigOperators InnerProductSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

lemma haar_eq_one_left {δ u : ℝ} (hu : u ∈ Set.Ioo (-δ) 0) :
    haarMotherWavelet δ u = 1 := by
  simp only [haarMotherWavelet, hu.1, hu.2, and_self, ↓reduceIte]

lemma haar_eq_neg_one_right {δ u : ℝ} (hu : u ∈ Set.Ioo 0 δ) :
    haarMotherWavelet δ u = -1 := by
  have hnot : ¬ (-δ < u ∧ u < 0) := fun h => by linarith [hu.1, h.2]
  simp only [haarMotherWavelet, hnot, hu.1, hu.2, and_self, ↓reduceIte]

/-- Helper: `haarMotherWavelet δ u * f u` is interval-integrable on `(-δ)..δ` for any
continuous `f : ℝ → ℝ`. -/
lemma intervalIntegrable_mul_haar {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun u => haarMotherWavelet δ u * f u) MeasureTheory.volume (-δ) δ := by
  have h1 : IntervalIntegrable (fun u => haarMotherWavelet δ u * f u) MeasureTheory.volume (-δ) 0 :=
    intervalIntegrable_congr_Ioo (by linarith) (hf.intervalIntegrable (-δ) 0) (fun u hu => by
      rw [haar_eq_one_left hu, one_mul])
  have h2 : IntervalIntegrable (fun u => haarMotherWavelet δ u * f u) MeasureTheory.volume 0 δ :=
    intervalIntegrable_congr_Ioo hδ.le (g := fun u => -f u)
      ((continuous_neg.comp hf).intervalIntegrable 0 δ) (fun u hu => by
        rw [haar_eq_neg_one_right hu]; ring)
  exact h1.trans h2

/-- Helper: splitting `∫ u in (-δ)..δ, haarMotherWavelet δ u * f u` into left and right halves. -/
lemma integral_mul_haar_split {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ u in (-δ)..δ, haarMotherWavelet δ u * f u =
      (∫ u in (-δ)..0, f u) - (∫ u in 0..δ, f u) := by
  have h1 : IntervalIntegrable (fun u => haarMotherWavelet δ u * f u) MeasureTheory.volume (-δ) 0 :=
    intervalIntegrable_congr_Ioo (by linarith) (hf.intervalIntegrable (-δ) 0) (fun u hu => by
      rw [haar_eq_one_left hu, one_mul])
  have h2 : IntervalIntegrable (fun u => haarMotherWavelet δ u * f u) MeasureTheory.volume 0 δ :=
    intervalIntegrable_congr_Ioo hδ.le (g := fun u => -f u)
      ((continuous_neg.comp hf).intervalIntegrable 0 δ) (fun u hu => by
        rw [haar_eq_neg_one_right hu]; ring)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [intervalIntegral_congr_Ioo (by linarith) (g := f) (fun u hu => by
        rw [haar_eq_one_left hu, one_mul]),
      intervalIntegral_congr_Ioo hδ.le (g := fun u => -f u) (fun u hu => by
        rw [haar_eq_neg_one_right hu]; ring)]
  rw [intervalIntegral.integral_neg, sub_eq_add_neg]

lemma hasDerivAt_pow_nat (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
  induction n with
  | zero =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    have hmul : HasDerivAt (fun t : ℝ => t ^ k * t) (((k : ℝ) * x ^ (k - 1)) * x + x ^ k * 1) x :=
      ih.mul (hasDerivAt_id x)
    have hfun : (fun t : ℝ => t ^ (k + 1)) = (fun t : ℝ => t ^ k * t) := by
      ext t; rw [pow_succ]
    rw [hfun]
    refine hmul.congr_deriv ?_
    cases k with
    | zero => simp
    | succ m =>
      push_cast
      have hpow : x ^ m * x = x ^ (m + 1) := (pow_succ x m).symm
      rw [mul_assoc, hpow]
      ring

lemma integral_pow_ftc (n : ℕ) (a b : ℝ) :
    ∫ u in a..b, u ^ n = (b ^ (n + 1) - a ^ (n + 1)) / ((n : ℝ) + 1) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => t ^ (n + 1) / ((n : ℝ) + 1)) (x ^ n) x := by
    intro x _
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hd := (hasDerivAt_pow_nat (n + 1) x).div_const ((n : ℝ) + 1)
    convert hd using 1
    push_cast
    field_simp [hne]
  have hint : IntervalIntegrable (fun u : ℝ => u ^ n) MeasureTheory.volume a b :=
    (continuous_pow n).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Exact 1D Haar moments on `[-δ, δ]` for `0 < δ`:
- 0th moment: `∫ h = 0`
- 1st moment: `∫ h(u) u = -δ²`
- 2nd moment: `∫ h(u) u² = 0`
- 3rd moment: `∫ h(u) u³ = -δ⁴ / 2` -/
lemma haarMotherWavelet_moments {δ : ℝ} (hδ : 0 < δ) :
    (∫ u in (-δ)..δ, haarMotherWavelet δ u = 0) ∧
    (∫ u in (-δ)..δ, haarMotherWavelet δ u * u = -(δ ^ 2)) ∧
    (∫ u in (-δ)..δ, haarMotherWavelet δ u * u ^ 2 = 0) ∧
    (∫ u in (-δ)..δ, haarMotherWavelet δ u * u ^ 3 = -(δ ^ 4) / 2) := by
  have h0 : ∫ u in (-δ)..δ, haarMotherWavelet δ u = 0 := by
    have hs := integral_mul_haar_split hδ (continuous_const (y := (1 : ℝ)))
    simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at hs
    linarith
  have h1 : ∫ u in (-δ)..δ, haarMotherWavelet δ u * u = -(δ ^ 2) := by
    rw [integral_mul_haar_split hδ (f := fun u : ℝ => u) continuous_id]
    have hpow : ∀ a b : ℝ, ∫ u in a..b, u = (b ^ 2 - a ^ 2) / 2 := by
      intro a b
      simpa [pow_one, one_add_one_eq_two] using integral_pow_ftc 1 a b
    rw [hpow (-δ) 0, hpow 0 δ]
    ring
  have h2 : ∫ u in (-δ)..δ, haarMotherWavelet δ u * u ^ 2 = 0 := by
    rw [integral_mul_haar_split hδ (f := fun u : ℝ => u ^ 2) (continuous_pow 2)]
    rw [integral_pow_ftc 2 (-δ) 0, integral_pow_ftc 2 0 δ]
    norm_num
    ring
  have h3 : ∫ u in (-δ)..δ, haarMotherWavelet δ u * u ^ 3 = -(δ ^ 4) / 2 := by
    rw [integral_mul_haar_split hδ (f := fun u : ℝ => u ^ 3) (continuous_pow 3)]
    rw [integral_pow_ftc 3 (-δ) 0, integral_pow_ftc 3 0 δ]
    norm_num
    ring
  exact ⟨h0, h1, h2, h3⟩

/-- General cubic 2D Taylor polynomial in oblique ridge coordinates `(u, v)`. -/
def obliqueCubicPoly (c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ : ℝ) (u v : ℝ) : ℝ :=
  c₀ + c₁ * u + c₂ * v + c₁₁ * u ^ 2 + c₂₂ * v ^ 2 + c₁₂ * u * v +
    c₃₀ * u ^ 3 + c₂₁ * u ^ 2 * v + c₁₂' * u * v ^ 2 + c₀₃ * v ^ 3

/-- Exact symmetric-interval vanishing of any odd function `f (-u) = -f u`. -/
lemma integral_odd_eq_zero {L : ℝ} {f : ℝ → ℝ} (hodd : ∀ u : ℝ, f (-u) = -f u) :
    ∫ u in (-L)..L, f u = 0 := by
  have hcomp : ∫ u in (-L)..L, f (-u) = ∫ u in (-L)..L, f u := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have hneg : ∫ u in (-L)..L, f (-u) = -(∫ u in (-L)..L, f u) := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  linarith

/-- General cubic 2D oblique moment identity for any profile `g : ℝ → ℝ` whose monomial
products `g u * u ^ k` (`k = 0, 1, 2, 3`) are interval-integrable on `[-L, L]`. -/
lemma oblique_cubic_moment_identity {L : ℝ} {g : ℝ → ℝ}
    (hi0 : IntervalIntegrable (fun u => g u * (1 : ℝ)) MeasureTheory.volume (-L) L)
    (hi1 : IntervalIntegrable (fun u => g u * u) MeasureTheory.volume (-L) L)
    (hi2 : IntervalIntegrable (fun u => g u * u ^ 2) MeasureTheory.volume (-L) L)
    (hi3 : IntervalIntegrable (fun u => g u * u ^ 3) MeasureTheory.volume (-L) L)
    (c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ : ℝ) :
    let M₀ : ℝ := ∫ u in (-L)..L, g u
    let M₁ : ℝ := ∫ u in (-L)..L, g u * u
    let M₂ : ℝ := ∫ u in (-L)..L, g u * u ^ 2
    let M₃ : ℝ := ∫ u in (-L)..L, g u * u ^ 3
    ∫ u in (-L)..L, ∫ v in (-L)..L,
        g u * g v * obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v =
      c₀ * M₀ ^ 2 + (c₁ + c₂) * M₀ * M₁ + (c₁₁ + c₂₂) * M₀ * M₂ + c₁₂ * M₁ ^ 2 +
        (c₃₀ + c₀₃) * M₀ * M₃ + (c₂₁ + c₁₂') * M₁ * M₂ := by
  intro M₀ M₁ M₂ M₃
  have hM0_eq : ∫ v in (-L)..L, g v * (1 : ℝ) = M₀ := by simp [M₀]
  have hinner : ∀ u : ℝ,
      ∫ v in (-L)..L, g u * g v *
          obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v =
        (c₀ * M₀ + c₂ * M₁ + c₂₂ * M₂ + c₀₃ * M₃) * (g u * (1 : ℝ)) +
        (c₁ * M₀ + c₁₂ * M₁ + c₁₂' * M₂) * (g u * u) +
        (c₁₁ * M₀ + c₂₁ * M₁) * (g u * u ^ 2) +
        (c₃₀ * M₀) * (g u * u ^ 3) := by
    intro u
    have hsplit : ∀ v : ℝ,
        g u * g v * obliqueCubicPoly c₀ c₁ c₂ c₁₁ c₂₂ c₁₂ c₃₀ c₂₁ c₁₂' c₀₃ u v =
          (g u * (c₀ + c₁ * u + c₁₁ * u ^ 2 + c₃₀ * u ^ 3)) * (g v * (1 : ℝ)) +
          (g u * (c₂ + c₁₂ * u + c₂₁ * u ^ 2)) * (g v * v) +
          (g u * (c₂₂ + c₁₂' * u)) * (g v * v ^ 2) +
          (g u * c₀₃) * (g v * v ^ 3) := by
      intro v; unfold obliqueCubicPoly; ring
    simp_rw [hsplit]
    have ha := hi0.const_mul (g u * (c₀ + c₁ * u + c₁₁ * u ^ 2 + c₃₀ * u ^ 3))
    have hb := hi1.const_mul (g u * (c₂ + c₁₂ * u + c₂₁ * u ^ 2))
    have hc := hi2.const_mul (g u * (c₂₂ + c₁₂' * u))
    have hd := hi3.const_mul (g u * c₀₃)
    rw [intervalIntegral.integral_add ((ha.add hb).add hc) hd,
        intervalIntegral.integral_add (ha.add hb) hc,
        intervalIntegral.integral_add ha hb]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [hM0_eq]
    dsimp [M₁, M₂, M₃]
    ring
  simp_rw [hinner]
  have hu0 := hi0.const_mul (c₀ * M₀ + c₂ * M₁ + c₂₂ * M₂ + c₀₃ * M₃)
  have hu1 := hi1.const_mul (c₁ * M₀ + c₁₂ * M₁ + c₁₂' * M₂)
  have hu2 := hi2.const_mul (c₁₁ * M₀ + c₂₁ * M₁)
  have hu3 := hi3.const_mul (c₃₀ * M₀)
  rw [intervalIntegral.integral_add ((hu0.add hu1).add hu2) hu3,
      intervalIntegral.integral_add (hu0.add hu1) hu2,
      intervalIntegral.integral_add hu0 hu1]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [hM0_eq]
  dsimp [M₁, M₂, M₃]
  ring

lemma real_tanh_neg (z : ℝ) : Real.tanh (-z) = -Real.tanh z := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]
  ring

lemma tanhSlope_even (z : ℝ) : tanhSlope (-z) = tanhSlope z := by
  unfold tanhSlope
  rw [real_tanh_neg]
  ring

lemma tanhD2_odd (z : ℝ) : tanhD2 (-z) = -tanhD2 z := by
  unfold tanhD2
  rw [real_tanh_neg, tanhSlope_even]
  ring

lemma real_tanh_pos_of_pos {z : ℝ} (hz : 0 < z) : 0 < Real.tanh z := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hz) (Real.cosh_pos z)

/-- Exact 1D moments of the smooth `tanh` 2nd-jet derivative `tanhD2 u = -2 tanh(u) sech²(u)`
on `[-L, L]` for `L > 0`:
- `M₀ = 0`, `M₂ = 0` (by exact oddness),
- `M₁ = -2 * (Real.tanh L - L * tanhSlope L) < 0` (exact closed form via FTC),
- `0 < Real.tanh L - L * tanhSlope L`. -/
lemma tanhD2_moments {L : ℝ} (hL : 0 < L) :
    (∫ u in (-L)..L, tanhD2 u = 0) ∧
    (∫ u in (-L)..L, tanhD2 u * u = -2 * (Real.tanh L - L * tanhSlope L)) ∧
    (∫ u in (-L)..L, tanhD2 u * u ^ 2 = 0) ∧
    (0 < Real.tanh L - L * tanhSlope L) := by
  have hdtanh : ∀ z : ℝ, HasDerivAt Real.tanh (tanhSlope z) z := hasDerivAt_tanh
  have hslope_pos : ∀ z : ℝ, 0 < tanhSlope z := fun z => (tanhSlope_bounds z).1
  have hdtanhSlope : ∀ z : ℝ, HasDerivAt tanhSlope (tanhD2 z) z := hasDerivAt_tanhSlope
  have hdtanhD2 : ∀ z : ℝ, HasDerivAt tanhD2 (tanhD3 z) z := hasDerivAt_tanhD2
  have hcont_tanhD2 : Continuous tanhD2 := continuous_iff_continuousAt.mpr fun z =>
    (hdtanhD2 z).continuousAt
  have hm0 : ∫ u in (-L)..L, tanhD2 u = 0 := integral_odd_eq_zero tanhD2_odd
  have hm2 : ∫ u in (-L)..L, tanhD2 u * u ^ 2 = 0 :=
    integral_odd_eq_zero (fun u => by rw [tanhD2_odd]; ring)
  have hm1 : ∫ u in (-L)..L, tanhD2 u * u = -2 * (Real.tanh L - L * tanhSlope L) := by
    have hderiv : ∀ x ∈ Set.uIcc (-L) L,
        HasDerivAt (fun t : ℝ => t * tanhSlope t - Real.tanh t) (tanhD2 x * x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => t * tanhSlope t)
          (1 * tanhSlope x + x * tanhD2 x) x := (hasDerivAt_id x).mul (hdtanhSlope x)
      refine (h1.sub (hdtanh x)).congr_deriv ?_
      ring
    have hint : IntervalIntegrable (fun u : ℝ => tanhD2 u * u) MeasureTheory.volume (-L) L :=
      (hcont_tanhD2.mul continuous_id).intervalIntegrable (-L) L
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        tanhSlope_even L, real_tanh_neg L]
    ring
  have hpos : 0 < Real.tanh L - L * tanhSlope L := by
    let φ : ℝ → ℝ := fun t => Real.tanh t - t * tanhSlope t
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-t * tanhD2 t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s * tanhSlope s)
          (1 * tanhSlope t + t * tanhD2 t) t := (hasDerivAt_id t).mul (hdtanhSlope t)
      refine ((hdtanh t).sub h1).congr_deriv ?_
      ring
    have hcont : ContinuousOn φ (Set.Icc 0 L) :=
      fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (Set.Ioo 0 L) :=
      fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hderiv_eq⟩ := exists_deriv_eq_slope φ hL hcont hdiff
    have hc_deriv : deriv φ c = -c * tanhD2 c := (hφ_deriv c).deriv
    rw [hc_deriv] at hderiv_eq
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hneg_pos : 0 < -c * tanhD2 c := by
      have hrew : -c * tanhD2 c = 2 * c * Real.tanh c * tanhSlope c := by
        unfold tanhD2; ring
      rw [hrew]
      have h1 : 0 < c := hc.1
      have h2 : 0 < Real.tanh c := real_tanh_pos_of_pos h1
      have h3 : 0 < tanhSlope c := hslope_pos c
      positivity
    have hslope_pos' : 0 < (φ L - φ 0) / (L - 0) := by linarith
    rw [hφ0, sub_zero, sub_zero, div_pos_iff_of_pos_right hL] at hslope_pos'
    exact hslope_pos'
  exact ⟨hm0, hm1, hm2, hpos⟩

end
end
end Paper.Library.HarmonicLaplacian.Wavelets.ObliqueMomentCalculus
