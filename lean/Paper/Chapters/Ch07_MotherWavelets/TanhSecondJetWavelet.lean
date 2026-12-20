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
public import Paper.Library.HarmonicLaplacian.Wavelets.SecondJetTaylor
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch07_MotherWavelets.TanhSecondJetWavelet

Chapter 7 proof of the `tanh` 2nd-Jet Differential Mother Wavelet (`tanh_second_jet_mother_wavelet`).
-/

namespace Paper.Chapters.Ch07_MotherWavelets.TanhSecondJetWavelet

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicLaplacian.Wavelets.TanhCalculusBounds
open Paper.Library.HarmonicLaplacian.Wavelets.SecondJetTaylor
open scoped BigOperators InnerProductSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 2.3 (Explicit 2nd-Jet Differential Mother-Wavelet Expansion for Smooth `tanh` / `C³` Blocks)**:
For a `k`-unit (`1 ≤ k`) smooth block `F_split(x)` vs. parent coarse unit `F_coarse(x)` under
zero-sum antisymmetric perturbations `∑ j, δv j = 0` and `∑ j, δw j = 0`:
1. **Identical First-Order Cancellation**: Pure `δv`-linear and pure `δw`-linear terms cancel
   identically (`∑ j, δv j * σ(⟨w_bar, x⟩) = 0`, `∑ j, (v_bar / k) * σ'(⟨w_bar, x⟩) * ⟨δw j, x⟩ = 0`,
   and `splitBlock σ v_bar w_bar δv 0 x = coarseUnit σ v_bar w_bar x`).
2. **Cubic 1D Taylor Remainder & Exact 2nd-Jet Mother-Wavelet Expansion**: For any `σ : ℝ → ℝ`
   with `HasDerivAt σ (σ' z) z`, `HasDerivAt σ' (σ'' z) z`, `|σ'' z| ≤ M₂`, and
   `|σ'' b - σ'' a| ≤ M₃ * |b - a|`, both the 1D cubic remainder
   `|σ (z₀ + h) - (σ z₀ + σ' z₀ * h + (1 / 2) * σ'' z₀ * h ^ 2)| ≤ (1 / 6) * M₃ * |h| ^ 3`
   and the exact `k`-unit 2nd-jet mother-wavelet bound hold:
   `|F_split(x) - F_coarse(x) - secondJetWavelet σ' σ'' v_bar w_bar δv δw x| ≤ ∑ j, ((1 / 2) * M₂ * |δv j| * |⟨δw j, x⟩| ^ 2 + (|v_bar| / (6 * k)) * M₃ * |⟨δw j, x⟩| ^ 3)`.
3. **Concrete `Real.tanh` Jet & Sharp Bounds**: `Real.tanh` satisfies `HasDerivAt Real.tanh (tanhSlope z) z`
   with `0 < tanhSlope z ≤ 1`, `HasDerivAt tanhSlope (tanhD2 z) z` with sharp `|tanhD2 z| ≤ 1`,
   `HasDerivAt tanhD2 (tanhD3 z) z` with sharp `|tanhD3 z| ≤ 2` (`|tanhD3 0| = 2`), and therefore
   satisfies the explicit 2nd-jet mother-wavelet bound unconditionally with `M₂ = 1` and `M₃ = 2`. -/
theorem tanh_second_jet_mother_wavelet
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (hk : 1 ≤ k)
    (v_bar : ℝ) (w_bar : X)
    (δv : Fin k → ℝ) (δw : Fin k → X)
    (hδv : ∑ j : Fin k, δv j = 0)
    (hδw : ∑ j : Fin k, δw j = 0) :
    -- (1) Identical cancellation of first-order terms in δv alone and δw alone
    (∀ (σ σ' : ℝ → ℝ) (x : X),
      (∑ j : Fin k, δv j * σ (inner ℝ w_bar x) = 0) ∧
      (∑ j : Fin k, (v_bar / (k : ℝ)) * (σ' (inner ℝ w_bar x) * inner ℝ (δw j) x) = 0) ∧
      splitBlock σ v_bar w_bar δv 0 x - coarseUnit σ v_bar w_bar x = 0) ∧
    -- (2) General C³ 1D cubic Taylor remainder & exact 2nd-jet mother-wavelet expansion
    (∀ (σ σ' σ'' : ℝ → ℝ) (M₂ M₃ : ℝ),
      (∀ z : ℝ, HasDerivAt σ (σ' z) z) →
      (∀ z : ℝ, HasDerivAt σ' (σ'' z) z) →
      (∀ z : ℝ, |σ'' z| ≤ M₂) →
      (∀ a b : ℝ, |σ'' b - σ'' a| ≤ M₃ * |b - a|) →
      (∀ z₀ h : ℝ,
        |σ (z₀ + h) - (σ z₀ + σ' z₀ * h + (1 / 2) * σ'' z₀ * h ^ 2)| ≤
          (1 / 6) * M₃ * |h| ^ 3) ∧
      (∀ x : X,
        |splitBlock σ v_bar w_bar δv δw x - coarseUnit σ v_bar w_bar x -
          (σ' (inner ℝ w_bar x) * ∑ j : Fin k, δv j * inner ℝ (δw j) x +
            (v_bar / (2 * (k : ℝ))) * σ'' (inner ℝ w_bar x) *
              ∑ j : Fin k, (inner ℝ (δw j) x) ^ 2)| ≤
          ∑ j : Fin k,
            ((1 / 2) * M₂ * |δv j| * |inner ℝ (δw j) x| ^ 2 +
              (|v_bar| / (6 * (k : ℝ))) * M₃ * |inner ℝ (δw j) x| ^ 3))) ∧
    -- (3) Concrete Real.tanh derivatives, sharp uniform bounds, and specialized 2nd-jet bound
    ((∀ z : ℝ, HasDerivAt Real.tanh (tanhSlope z) z ∧ 0 < tanhSlope z ∧ tanhSlope z ≤ 1) ∧
     (∀ z : ℝ, HasDerivAt tanhSlope (tanhD2 z) z ∧ |tanhD2 z| ≤ 1) ∧
     (∀ z : ℝ, HasDerivAt tanhD2 (tanhD3 z) z ∧ |tanhD3 z| ≤ 2) ∧
     |tanhD3 0| = 2 ∧
     (∀ x : X,
      |splitBlock Real.tanh v_bar w_bar δv δw x - coarseUnit Real.tanh v_bar w_bar x -
        secondJetWavelet tanhSlope tanhD2 v_bar w_bar δv δw x| ≤
        ∑ j : Fin k,
          ((1 / 2) * |δv j| * |inner ℝ (δw j) x| ^ 2 +
            (|v_bar| / (3 * (k : ℝ))) * |inner ℝ (δw j) x| ^ 3))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hsum_inner_δw : ∀ x : X, ∑ j : Fin k, inner ℝ (δw j) x = 0 := by
    intro x
    rw [← sum_inner, hδw, inner_zero_left]
  have hpart2 : ∀ (σ σ' σ'' : ℝ → ℝ) (M₂ M₃ : ℝ),
      (∀ z : ℝ, HasDerivAt σ (σ' z) z) →
      (∀ z : ℝ, HasDerivAt σ' (σ'' z) z) →
      (∀ z : ℝ, |σ'' z| ≤ M₂) →
      (∀ a b : ℝ, |σ'' b - σ'' a| ≤ M₃ * |b - a|) →
      (∀ z₀ h : ℝ,
        |σ (z₀ + h) - (σ z₀ + σ' z₀ * h + (1 / 2) * σ'' z₀ * h ^ 2)| ≤
          (1 / 6) * M₃ * |h| ^ 3) ∧
      (∀ x : X,
        |splitBlock σ v_bar w_bar δv δw x - coarseUnit σ v_bar w_bar x -
          (σ' (inner ℝ w_bar x) * ∑ j : Fin k, δv j * inner ℝ (δw j) x +
            (v_bar / (2 * (k : ℝ))) * σ'' (inner ℝ w_bar x) *
              ∑ j : Fin k, (inner ℝ (δw j) x) ^ 2)| ≤
          ∑ j : Fin k,
            ((1 / 2) * M₂ * |δv j| * |inner ℝ (δw j) x| ^ 2 +
              (|v_bar| / (6 * (k : ℝ))) * M₃ * |inner ℝ (δw j) x| ^ 3)) := by
    intro σ σ' σ'' M₂ M₃ hσ hσ' hM₂ hM₃
    refine ⟨taylor_second_order_remainder_bound hσ hσ' hM₃, ?_⟩
    intro x
    set z₀ : ℝ := inner ℝ w_bar x
    let h : Fin k → ℝ := fun j => inner ℝ (δw j) x
    let R₁ : Fin k → ℝ := fun j => σ (z₀ + h j) - (σ z₀ + σ' z₀ * h j)
    let R₂ : Fin k → ℝ := fun j =>
      σ (z₀ + h j) - (σ z₀ + σ' z₀ * h j + (1 / 2) * σ'' z₀ * (h j) ^ 2)
    have hsplit_eq :
        splitBlock σ v_bar w_bar δv δw x - coarseUnit σ v_bar w_bar x -
          (σ' z₀ * ∑ j : Fin k, δv j * h j +
            (v_bar / (2 * (k : ℝ))) * σ'' z₀ * ∑ j : Fin k, (h j) ^ 2) =
        ∑ j : Fin k, (δv j * R₁ j + (v_bar / (k : ℝ)) * R₂ j) := by
      have hterm : ∀ j : Fin k,
          (v_bar / (k : ℝ) + δv j) * σ (inner ℝ (w_bar + δw j) x) =
            (v_bar / (k : ℝ)) * σ z₀ +
              (v_bar / (k : ℝ) * σ' z₀) * h j +
              (δv j * σ z₀) +
              σ' z₀ * (δv j * h j) +
              ((v_bar / (2 * (k : ℝ))) * σ'' z₀) * (h j) ^ 2 +
              (δv j * R₁ j + (v_bar / (k : ℝ)) * R₂ j) := by
        intro j
        have hz : inner ℝ (w_bar + δw j) x = z₀ + h j := by
          dsimp [z₀, h]; exact inner_add_left w_bar (δw j) x
        rw [hz]
        dsimp [R₁, R₂]
        ring
      unfold splitBlock coarseUnit
      simp_rw [hterm, Finset.sum_add_distrib]
      have hc0 : ∑ _j : Fin k, (v_bar / (k : ℝ)) * σ z₀ = v_bar * σ z₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hk_ne]
      have hc1 : ∑ j : Fin k, (v_bar / (k : ℝ) * σ' z₀) * h j = 0 := by
        rw [← Finset.mul_sum]
        have hh0 : ∑ j : Fin k, h j = 0 := hsum_inner_δw x
        rw [hh0, mul_zero]
      have hc2 : ∑ j : Fin k, δv j * σ z₀ = 0 := by
        rw [← Finset.sum_mul, hδv, zero_mul]
      have hc3 : ∑ j : Fin k, σ' z₀ * (δv j * h j) = σ' z₀ * ∑ j : Fin k, δv j * h j := by
        rw [← Finset.mul_sum]
      have hc4 : ∑ j : Fin k, ((v_bar / (2 * (k : ℝ))) * σ'' z₀) * (h j) ^ 2 =
          (v_bar / (2 * (k : ℝ))) * σ'' z₀ * ∑ j : Fin k, (h j) ^ 2 := by
        rw [← Finset.mul_sum]
      rw [hc0, hc1, hc2, hc3, hc4]
      dsimp [z₀]
      ring
    rw [hsplit_eq]
    calc
      |∑ j : Fin k, (δv j * R₁ j + (v_bar / (k : ℝ)) * R₂ j)|
        ≤ ∑ j : Fin k, |δv j * R₁ j + (v_bar / (k : ℝ)) * R₂ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin k,
          ((1 / 2) * M₂ * |δv j| * |h j| ^ 2 +
            (|v_bar| / (6 * (k : ℝ))) * M₃ * |h j| ^ 3) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hR1 : |R₁ j| ≤ (1 / 2) * M₂ * |h j| ^ 2 :=
            taylor_first_order_remainder_bound hσ hσ' hM₂ z₀ (h j)
          have hR2 : |R₂ j| ≤ (1 / 6) * M₃ * |h j| ^ 3 :=
            taylor_second_order_remainder_bound hσ hσ' hM₃ z₀ (h j)
          have htri : |δv j * R₁ j + (v_bar / (k : ℝ)) * R₂ j| ≤
              |δv j| * |R₁ j| + (|v_bar| / (k : ℝ)) * |R₂ j| := by
            calc
              |δv j * R₁ j + (v_bar / (k : ℝ)) * R₂ j|
                ≤ |δv j * R₁ j| + |(v_bar / (k : ℝ)) * R₂ j| := abs_add_le _ _
              _ = |δv j| * |R₁ j| + (|v_bar| / (k : ℝ)) * |R₂ j| := by
                  rw [abs_mul, abs_mul, abs_div, abs_of_pos hk_pos]
          have hb1 : |δv j| * |R₁ j| ≤ (1 / 2) * M₂ * |δv j| * |h j| ^ 2 := by
            calc
              |δv j| * |R₁ j| ≤ |δv j| * ((1 / 2) * M₂ * |h j| ^ 2) :=
                mul_le_mul_of_nonneg_left hR1 (abs_nonneg _)
              _ = (1 / 2) * M₂ * |δv j| * |h j| ^ 2 := by ring
          have hb2 : (|v_bar| / (k : ℝ)) * |R₂ j| ≤
              (|v_bar| / (6 * (k : ℝ))) * M₃ * |h j| ^ 3 := by
            have hvk_nn : 0 ≤ |v_bar| / (k : ℝ) := div_nonneg (abs_nonneg _) hk_pos.le
            calc
              (|v_bar| / (k : ℝ)) * |R₂ j|
                ≤ (|v_bar| / (k : ℝ)) * ((1 / 6) * M₃ * |h j| ^ 3) :=
                  mul_le_mul_of_nonneg_left hR2 hvk_nn
              _ = (|v_bar| / (6 * (k : ℝ))) * M₃ * |h j| ^ 3 := by ring
          linarith
  refine ⟨?_, hpart2, ?_⟩
  · intro σ σ' x
    refine ⟨?_, ?_, ?_⟩
    · rw [← Finset.sum_mul, hδv, zero_mul]
    · have hpull : ∑ j : Fin k, (v_bar / (k : ℝ)) * (σ' (inner ℝ w_bar x) * inner ℝ (δw j) x) =
          ((v_bar / (k : ℝ)) * σ' (inner ℝ w_bar x)) * ∑ j : Fin k, inner ℝ (δw j) x := by
        simp_rw [← mul_assoc, ← Finset.mul_sum]
      rw [hpull, hsum_inner_δw x, mul_zero]
    · unfold splitBlock coarseUnit
      simp only [Pi.zero_apply, add_zero, add_mul, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, hδv, zero_mul]
      field_simp [hk_ne]
      ring
  · refine ⟨fun z => ⟨hasDerivAt_tanh z, (tanhSlope_bounds z).1, (tanhSlope_bounds z).2⟩,
      fun z => ⟨hasDerivAt_tanhSlope z, abs_tanhD2_le_one z⟩,
      fun z => ⟨hasDerivAt_tanhD2 z, abs_tanhD3_le_two z⟩,
      abs_tanhD3_zero, ?_⟩
    intro x
    have hlip_d2 : ∀ a b : ℝ, |tanhD2 b - tanhD2 a| ≤ 2 * |b - a| :=
      lipschitz_of_abs_deriv_le hasDerivAt_tanhD2 abs_tanhD3_le_two
    have hexp := (hpart2 Real.tanh tanhSlope tanhD2 1 2
      hasDerivAt_tanh hasDerivAt_tanhSlope abs_tanhD2_le_one hlip_d2).2 x
    unfold secondJetWavelet
    refine le_trans hexp (Finset.sum_le_sum fun j _ => ?_)
    exact le_of_eq (by ring)

/-! ## Section 4: Piecewise-Linear `ReLU` Kink Haar-Ramp & Hat Mother Wavelets (Theorem 2.4) -/

end
end
end Paper.Chapters.Ch07_MotherWavelets.TanhSecondJetWavelet
