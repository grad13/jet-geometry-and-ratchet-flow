module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch12_HyperbolicCoupledAlignment.HyperbolicSumDifference — Dual Schur Coordinates & Hyperbolic Boost

Chapter 13 theorem establishing the natural two-class contrast/common channel split, biorthogonal
dual-ray Schur-complement decoupling, discrete 2D and 3D hyperbolic boosts with exact `(1 - s²)`
contraction, and additive Cross-Entropy clock cancellation.
-/

namespace Paper.Chapters.Ch12_HyperbolicCoupledAlignment.HyperbolicSumDifference

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 15.17 (Two-Class Natural Pair, Dual Schur Coordinates, Discrete Hyperbolic Boost & Additive CE Clock)**:
Pure exact finite-step algebra (0 `sorry`, 0 Taylor, 0 `η → 0`, 0 calculus/limits):
1. **Natural 2-Class Pair Channel Split**:
   For class kernels `K_pp, K_mm, K_pm` with `K_contrast := K_pp + K_mm - 2 K_pm`,
   `K_common := K_pp + K_mm + 2 K_pm`, and `r_bar := 2 K_pm / (K_pp + K_mm)` (`K_pp + K_mm ≠ 0`):
   `K_contrast = (1 - r_bar) * (K_pp + K_mm)` and `K_common = (1 + r_bar) * (K_pp + K_mm)`.
2. **Biorthogonal Dual Ray Coordinates & Schur-Complement Decoupling**:
   For `r_p := K_pm / K_mm` (`K_mm ≠ 0`), the dual coordinate `ψ_+ = M_+ + r_p M_-` cancels the
   opposite-ray update identically (`(-c_m K_pm) + r_p (c_m K_mm) = 0`) and advances under its own
   ray solely by the Schur complement `(c_p K_pp) + r_p (-c_p K_pm) = c_p ((K_pp K_mm - K_pm²) / K_mm)`.
3. **Discrete 2D & 3D Hyperbolic Boost (1st-Order Invariant, 2nd-Order `(1 - s²)` Contraction)**:
   - One-sided unit `(v, w) ↦ (v + s w, s v + w)`: light-cone diagonalization
     `P⁺ = (1 + s) P`, `Q⁺ = (1 - s) Q`, and `(v⁺)² - (w⁺)² = (1 - s²) (v² - w²)`.
   - Two-sided unit `(a, m, d) ↦ (a + 2 s_m m + 2 s_d d, m + s_m a, d + s_d a)`:
     `(a⁺)² - 2(m⁺)² - 2(d⁺)² = (a² - 2 m² - 2 d²) + ((2 s_m m + 2 s_d d)² - (2 s_m² + 2 s_d²) a²)`
     (zero first-order drift; exact `(1 - 2 s_m²)` / `(1 - 2 s_d²)` contraction along pure channels).
4. **Additive CE Clock Cancellation**:
   `(1 + Real.exp (Φ / 2)) * (1 / (1 + Real.exp (Φ / 2))) = 1` identically for every `Φ : ℝ`. -/
theorem dual_schur_coordinates_and_discrete_hyperbolic_boost
    {K_pp K_mm K_pm c_p c_m v w s a m_val d_val s_m s_d Φ : ℝ}
    (hKsum : K_pp + K_mm ≠ 0) (hKmm : K_mm ≠ 0) :
    let r_bar : ℝ := 2 * K_pm / (K_pp + K_mm)
    let r_p : ℝ := K_pm / K_mm
    let v_plus : ℝ := v + s * w
    let w_plus : ℝ := s * v + w
    let a_plus : ℝ := a + 2 * s_m * m_val + 2 * s_d * d_val
    let m_plus : ℝ := m_val + s_m * a
    let d_plus : ℝ := d_val + s_d * a
    -- (1) Natural 2-class contrast/common split
    (K_pp + K_mm - 2 * K_pm = (1 - r_bar) * (K_pp + K_mm) ∧
      K_pp + K_mm + 2 * K_pm = (1 + r_bar) * (K_pp + K_mm)) ∧
    -- (2) Biorthogonal dual ray cancellation & Schur complement self-drive
    ((-c_m * K_pm) + r_p * (c_m * K_mm) = 0 ∧
      (c_p * K_pp) + r_p * (-c_p * K_pm) = c_p * ((K_pp * K_mm - K_pm ^ 2) / K_mm)) ∧
    -- (3) Discrete 2D hyperbolic boost & (1 - s²) contraction
    (v_plus + w_plus = (1 + s) * (v + w) ∧
      v_plus - w_plus = (1 - s) * (v - w) ∧
      v_plus ^ 2 - w_plus ^ 2 = (1 - s ^ 2) * (v ^ 2 - w ^ 2)) ∧
    -- (4) Discrete 3D two-sided hyperbolic boost (zero 1st-order drift) & additive CE clock
    (a_plus ^ 2 - 2 * m_plus ^ 2 - 2 * d_plus ^ 2 =
        (a ^ 2 - 2 * m_val ^ 2 - 2 * d_val ^ 2) +
        ((2 * s_m * m_val + 2 * s_d * d_val) ^ 2 - (2 * s_m ^ 2 + 2 * s_d ^ 2) * a ^ 2) ∧
      (1 + Real.exp (Φ / 2)) * (1 / (1 + Real.exp (Φ / 2))) = 1) := by
  intro r_bar r_p v_plus w_plus a_plus m_plus d_plus
  have h1a : K_pp + K_mm - 2 * K_pm = (1 - r_bar) * (K_pp + K_mm) := by
    dsimp [r_bar]; field_simp [hKsum]
  have h1b : K_pp + K_mm + 2 * K_pm = (1 + r_bar) * (K_pp + K_mm) := by
    dsimp [r_bar]; field_simp [hKsum]
  have h2a : (-c_m * K_pm) + r_p * (c_m * K_mm) = 0 := by
    dsimp [r_p]; field_simp [hKmm]; ring
  have h2b : (c_p * K_pp) + r_p * (-c_p * K_pm) = c_p * ((K_pp * K_mm - K_pm ^ 2) / K_mm) := by
    dsimp [r_p]; field_simp [hKmm]; ring
  have h3a : v_plus + w_plus = (1 + s) * (v + w) := by dsimp [v_plus, w_plus]; ring
  have h3b : v_plus - w_plus = (1 - s) * (v - w) := by dsimp [v_plus, w_plus]; ring
  have h3c : v_plus ^ 2 - w_plus ^ 2 = (1 - s ^ 2) * (v ^ 2 - w ^ 2) := by
    dsimp [v_plus, w_plus]; ring
  have h4a : a_plus ^ 2 - 2 * m_plus ^ 2 - 2 * d_plus ^ 2 =
      (a ^ 2 - 2 * m_val ^ 2 - 2 * d_val ^ 2) +
      ((2 * s_m * m_val + 2 * s_d * d_val) ^ 2 - (2 * s_m ^ 2 + 2 * s_d ^ 2) * a ^ 2) := by
    dsimp [a_plus, m_plus, d_plus]; ring
  have h4b : (1 + Real.exp (Φ / 2)) * (1 / (1 + Real.exp (Φ / 2))) = 1 := by
    have hpos : 0 < 1 + Real.exp (Φ / 2) := by linarith [Real.exp_pos (Φ / 2)]
    field_simp [hpos.ne']
  exact ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b, h3c⟩, ⟨h4a, h4b⟩⟩

end
end
end Paper.Chapters.Ch12_HyperbolicCoupledAlignment.HyperbolicSumDifference
