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
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch07_MotherWavelets.ReluWaveletsDirichletH1

Chapter 7 proofs of ReLU Kink Haar & Hat Wavelets (`relu_kink_haar_and_hat_wavelets`) and Dirichlet `H¹` Orthogonality (`dirichlet_h1_orthogonality`).
-/

namespace Paper.Chapters.Ch07_MotherWavelets.ReluWaveletsDirichletH1

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber Paper.Library.HarmonicLaplacian.Wavelets.ReluHaarWavelets
open scoped BigOperators InnerProductSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 2.4 (Piecewise-Linear `ReLU` Kink Haar-Ramp & Compactly Supported Hat Mother Wavelets)**:
For `Paper.Definition.ModelAxioms.M1_RedundantJetFiber.relu` and any scale `δ > 0`:
1. **2-Branch Antisymmetric Kink Difference (`reluRampWavelet`)**:
   - `z ≤ -δ → reluRampWavelet δ z = 0`,
   - `-δ ≤ z ∧ z ≤ δ → reluRampWavelet δ z = (z + δ) / (2 * δ)`,
   - `δ ≤ z → reluRampWavelet δ z = 1`, and
   - `0 ≤ reluRampWavelet δ z ∧ reluRampWavelet δ z ≤ 1` for every `z : ℝ`.
2. **3-Branch Second-Difference Hat / Tent Mother Wavelet (`reluHatWavelet`)**:
   - Exact closed-form identity `reluHatWavelet δ z = max (δ - |z|) 0` for every `z : ℝ`,
   - Strict compact localization: `(|z| ≥ δ → reluHatWavelet δ z = 0)`,
     `reluHatWavelet δ 0 = δ`, and `(|z| < δ → 0 < reluHatWavelet δ z)`. -/
theorem relu_kink_haar_and_hat_wavelets
    {δ : ℝ} (hδ : 0 < δ) :
    -- (1) 2-branch antisymmetric kink Haar-ramp wavelet
    ((∀ z : ℝ, z ≤ -δ → reluRampWavelet δ z = 0) ∧
     (∀ z : ℝ, -δ ≤ z ∧ z ≤ δ → reluRampWavelet δ z = (z + δ) / (2 * δ)) ∧
     (∀ z : ℝ, δ ≤ z → reluRampWavelet δ z = 1) ∧
     (∀ z : ℝ, 0 ≤ reluRampWavelet δ z ∧ reluRampWavelet δ z ≤ 1)) ∧
    -- (2) 3-branch second-difference compactly supported hat mother wavelet
    ((∀ z : ℝ, reluHatWavelet δ z = max (δ - |z|) 0) ∧
     (∀ z : ℝ, |z| ≥ δ → reluHatWavelet δ z = 0) ∧
     reluHatWavelet δ 0 = δ ∧
     (∀ z : ℝ, |z| < δ → 0 < reluHatWavelet δ z)) := by
  have h2δ_pos : 0 < 2 * δ := by linarith
  have h2δ_ne : 2 * δ ≠ 0 := h2δ_pos.ne'
  have hramp_left : ∀ z : ℝ, z ≤ -δ → reluRampWavelet δ z = 0 := by
    intro z hz
    unfold reluRampWavelet relu
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  have hramp_mid : ∀ z : ℝ, -δ ≤ z ∧ z ≤ δ → reluRampWavelet δ z = (z + δ) / (2 * δ) := by
    rintro z ⟨hz1, hz2⟩
    unfold reluRampWavelet relu
    rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
  have hramp_right : ∀ z : ℝ, δ ≤ z → reluRampWavelet δ z = 1 := by
    intro z hz
    unfold reluRampWavelet relu
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    field_simp [h2δ_ne]
    ring
  have hramp_bounds : ∀ z : ℝ, 0 ≤ reluRampWavelet δ z ∧ reluRampWavelet δ z ≤ 1 := by
    intro z
    rcases le_total z (-δ) with h1 | h1
    · rw [hramp_left z h1]; norm_num
    · rcases le_total z δ with h2 | h2
      · rw [hramp_mid z ⟨h1, h2⟩]
        exact ⟨div_nonneg (by linarith) h2δ_pos.le,
          (div_le_one h2δ_pos).mpr (by linarith)⟩
      · rw [hramp_right z h2]; norm_num
  have hhat_eq : ∀ z : ℝ, reluHatWavelet δ z = max (δ - |z|) 0 := by
    intro z
    unfold reluHatWavelet relu
    rcases le_total z 0 with hz0 | hz0
    · rw [abs_of_nonpos hz0, max_eq_right hz0, max_eq_right (by linarith : z - δ ≤ 0)]
      rcases le_total z (-δ) with h1 | h1
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg hz0, max_eq_left hz0, max_eq_left (by linarith : 0 ≤ z + δ)]
      rcases le_total z δ with h2 | h2
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  refine ⟨⟨hramp_left, hramp_mid, hramp_right, hramp_bounds⟩,
    ⟨hhat_eq, ?_, ?_, ?_⟩⟩
  · intro z hz
    rw [hhat_eq z, max_eq_right (by linarith)]
  · rw [hhat_eq 0, abs_zero, sub_zero, max_eq_left hδ.le]
  · intro z hz
    rw [hhat_eq z, max_eq_left (by linarith)]
    linarith

/-! ## Section 5: Dirichlet `H^1` Wavelet Orthogonality (`ReLU` & `tanh`, Theorem 2.5) -/

/-- **Theorem 2.5 (Exact Dirichlet `H^1` Wavelet Orthogonality for `ReLU` and `tanh`)**:
1. **Orthogonal-Ridge Dirichlet Orthogonality (`ReLU` & `tanh`, arbitrary distribution)**:
   For any orthogonal parent directions `⟨w₁, w₂⟩ = 0`, any finite sample weights `p : Fin N → ℝ`
   (without Gaussianity or independence), and any scalar slopes `ψ₁', ψ₂'` (e.g., `tanhSlope`,
   `tanhD2`, `reluSlope`, `haarMotherWavelet`), the empirical Dirichlet inner product vanishes:
   `dirichletInner p x (ridgeGrad ψ₁' w₁ b₁) (ridgeGrad ψ₂' w₂ b₂) = 0`.
2. **Exact Haar Derivative of the 3-Branch `ReLU` Hat Mother Wavelet**:
   For `δ > 0`, `reluHatWavelet δ` has exact derivative `+1` on `(-δ, 0)`, `-1` on `(0, δ)`,
   and `0` on `|z| > δ`, matching `haarMotherWavelet δ` at every `z ∉ {-δ, 0, δ}`.
3. **Multi-Scale Dyadic Faber–Schauder / Haar Dirichlet `H^1` Orthogonality**:
   Every dyadic Haar derivative `dyadicHaar a b` (`a ≤ b`) has zero mean `∫ a..b = 0` and exact
   `H^1` energy `∫ a..b (dyadicHaar a b)^2 = b - a`; moreover, any two dyadic Haar wavelets that
   are either disjoint (`b₁ ≤ a₂`) or nested inside one half of the parent
   (`a₁ ≤ a₂ ≤ b₂ ≤ (a₁ + b₁)/2` or `(a₁ + b₁)/2 ≤ a₂ ≤ b₂ ≤ b₁`) satisfy exact `H^1`
   orthogonality `∫ z in L..R, dyadicHaar a₁ b₁ z * dyadicHaar a₂ b₂ z = 0`. -/
theorem dirichlet_h1_orthogonality
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {N : ℕ} (p : Fin N → ℝ) (x : Fin N → X)
    (ψ₁' ψ₂' : ℝ → ℝ) {w₁ w₂ : X} (horth : inner ℝ w₁ w₂ = 0) (b₁ b₂ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    -- (1) Exact orthogonal-ridge Dirichlet orthogonality for arbitrary weights `p`
    dirichletInner p x (ridgeGrad ψ₁' w₁ b₁) (ridgeGrad ψ₂' w₂ b₂) = 0 ∧
    -- (2) Exact Haar derivative of `reluHatWavelet δ` away from `{-δ, 0, δ}`
    ((∀ z : ℝ, -δ < z → z < 0 → HasDerivAt (reluHatWavelet δ) 1 z) ∧
     (∀ z : ℝ, 0 < z → z < δ → HasDerivAt (reluHatWavelet δ) (-1) z) ∧
     (∀ z : ℝ, δ < |z| → HasDerivAt (reluHatWavelet δ) 0 z)) ∧
    -- (3) Multi-scale dyadic Faber–Schauder / Haar Dirichlet `H^1` orthogonality
    ((∀ a b : ℝ, a ≤ b → ∫ z in a..b, dyadicHaar a b z = 0) ∧
     (∀ a b : ℝ, a ≤ b → ∫ z in a..b, (dyadicHaar a b z) ^ 2 = b - a) ∧
     (∀ a₁ b₁ a₂ b₂ L R : ℝ, b₁ ≤ a₂ →
       ∫ z in L..R, dyadicHaar a₁ b₁ z * dyadicHaar a₂ b₂ z = 0) ∧
     (∀ a₁ b₁ a₂ b₂ L R : ℝ, L ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ R →
       ((a₁ ≤ a₂ ∧ b₂ ≤ (a₁ + b₁) / 2) ∨ ((a₁ + b₁) / 2 ≤ a₂ ∧ b₂ ≤ b₁)) →
       ∫ z in L..R, dyadicHaar a₁ b₁ z * dyadicHaar a₂ b₂ z = 0)) := by
  refine ⟨dirichletInner_ridgeGrad_eq_zero_of_orth p x ψ₁' ψ₂' horth b₁ b₂,
    ⟨fun z h1 h2 => hasDerivAt_reluHatWavelet_left hδ h1 h2,
     fun z h1 h2 => hasDerivAt_reluHatWavelet_right hδ h1 h2,
     fun z hz => hasDerivAt_reluHatWavelet_out hδ hz⟩,
    ⟨fun a b hab => integral_dyadicHaar_eq_zero hab,
     fun a b hab => integral_dyadicHaar_sq hab, ?_, ?_⟩⟩
  · intro a₁ b₁ a₂ b₂ L R hdisj
    have hzero : ∀ z : ℝ, dyadicHaar a₁ b₁ z * dyadicHaar a₂ b₂ z = 0 := by
      intro z
      rcases le_total z b₁ with hz | hz
      · rw [dyadicHaar_eq_zero_of_le_left (le_trans hz hdisj), mul_zero]
      · rw [dyadicHaar_eq_zero_of_ge_right hz, zero_mul]
    simp_rw [hzero, intervalIntegral.integral_zero]
  · intro a₁ b₁ a₂ b₂ L R hLa₂ ha₂b₂ hb₂R hnest
    rcases hnest with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hpt : ∀ z : ℝ, dyadicHaar a₁ b₁ z * dyadicHaar a₂ b₂ z = dyadicHaar a₂ b₂ z := by
        intro z
        by_cases hz : a₂ < z ∧ z < b₂
        · rw [dyadicHaar_eq_one_on_left ⟨lt_of_le_of_lt h1 hz.1, lt_of_lt_of_le hz.2 h2⟩, one_mul]
        · push Not at hz
          rcases le_or_gt z a₂ with hle | hgt
          · rw [dyadicHaar_eq_zero_of_le_left hle, mul_zero]
          · rw [dyadicHaar_eq_zero_of_ge_right (hz hgt), mul_zero]
      simp_rw [hpt]
      exact integral_dyadicHaar_enclosing_eq_zero hLa₂ ha₂b₂ hb₂R
    · have hpt : ∀ z : ℝ, dyadicHaar a₁ b₁ z * dyadicHaar a₂ b₂ z = -(dyadicHaar a₂ b₂ z) := by
        intro z
        by_cases hz : a₂ < z ∧ z < b₂
        · rw [dyadicHaar_eq_neg_one_on_right ⟨lt_of_le_of_lt h1 hz.1, lt_of_lt_of_le hz.2 h2⟩]
          ring
        · push Not at hz
          rcases le_or_gt z a₂ with hle | hgt
          · rw [dyadicHaar_eq_zero_of_le_left hle]; ring
          · rw [dyadicHaar_eq_zero_of_ge_right (hz hgt)]; ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_neg, integral_dyadicHaar_enclosing_eq_zero hLa₂ ha₂b₂ hb₂R, neg_zero]

/-! ## Section 6: Oblique Mixed-Hessian Curvature-Leak Theorem (Theorem 2.6) -/

end
end
end Paper.Chapters.Ch07_MotherWavelets.ReluWaveletsDirichletH1
