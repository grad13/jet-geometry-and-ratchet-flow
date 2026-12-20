module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.ContextDirichletEquilibrium

/-!
# Implicit Frequency–Norm Self-Regulation via Data-Laplacian Context Cancellation (`λ_w = 0`)

Standalone Mathlib-only algebraic and finite-step formalization of Theorems E1–E3 of
companion derivation notes:
1. **Section 1 (Theorem E1)**: Data-Laplacian two-sided spectral cancellation bracket and dual
   Poincaré coherence / reverse-Poincaré polysemous cancellation corollaries.
2. **Section 2 (Theorem E2A)**: Centered log-odds equilibrium `polysemousEqLogit` at `λ_w = 0`,
   pure algebraic KL optimality, finite `log(q_max / q_min)` norm bound, and uniform collapse.
3. **Section 3 (Theorems E2B–E3)**: Mini-batch frequency cancellation in stationary variance,
   two-sided discrete logarithmic realizable CE envelope, and inverted-U frequency–norm peak.
-/

@[expose] public section

namespace Paper.Library.CoherentFitting.SpacetimeClosure.Core.FrequencyLaplacianSelfRegulation

set_option autoImplicit false

open scoped BigOperators

lemma realizable_margin_nonneg (z : ℕ → ℝ) (a : ℝ) (hz0 : 0 ≤ z 0) (ha : 0 < a)
    (hstep : ∀ t : ℕ, z (t + 1) = z t + a / (1 + Real.exp (z t))) (t : ℕ) : 0 ≤ z t := by
  induction t with
  | zero => exact hz0
  | succ k ih =>
    rw [hstep k]
    linarith [div_pos ha (by linarith [Real.exp_pos (z k)] : 0 < 1 + Real.exp (z k))]

/-- **Theorem E2B (`realizable_ce_discrete_exp_recursion`)**:
Discrete realizable CE recursion `z_{t+1} = z_t + a / (1 + exp(z_t))` (`z_0 ≥ 0`, `a > 0`) obeys
both the linear cap `z_T ≤ z_0 + a T` and `exp(z_T) ≤ exp(z_0) + exp(a) a T`. -/
theorem realizable_ce_discrete_exp_recursion
    (z : ℕ → ℝ) (a : ℝ) (hz0 : 0 ≤ z 0) (ha : 0 < a)
    (hstep : ∀ t : ℕ, z (t + 1) = z t + a / (1 + Real.exp (z t))) (T : ℕ) :
    z T ≤ z 0 + a * (T : ℝ) ∧
      Real.exp (z T) ≤ Real.exp (z 0) + Real.exp a * a * (T : ℝ) ∧
      z T ≤ Real.log (Real.exp (z 0) + Real.exp a * a * (T : ℝ)) := by
  have hz_nn := realizable_margin_nonneg z a hz0 ha hstep
  have hlin : ∀ t : ℕ, z t ≤ z 0 + a * (t : ℝ) := by
    intro t
    induction t with
    | zero => simp
    | succ k ih =>
      rw [hstep k, Nat.cast_succ]
      have h1 : (1 : ℝ) ≤ 1 + Real.exp (z k) := by linarith [Real.one_le_exp (hz_nn k)]
      linarith [div_le_self (le_of_lt ha) h1]
  have hexp_rec : ∀ t : ℕ, Real.exp (z t) ≤ Real.exp (z 0) + Real.exp a * a * (t : ℝ) := by
    intro t
    induction t with
    | zero => simp
    | succ k ih =>
      set δ : ℝ := a / (1 + Real.exp (z k))
      have hdenom_pos : 0 < 1 + Real.exp (z k) := by linarith [Real.exp_pos (z k)]
      have hδ_pos : 0 < δ := div_pos ha hdenom_pos
      have hδ_le : δ ≤ a := div_le_self (le_of_lt ha) (by linarith [Real.one_le_exp (hz_nn k)])
      have hexp_δ_sub : Real.exp δ - 1 ≤ δ * Real.exp a := by
        have hneg := Real.add_one_le_exp (-δ)
        rw [Real.exp_neg] at hneg
        have hmul := mul_le_mul_of_nonneg_right hneg (le_of_lt (Real.exp_pos δ))
        rw [inv_mul_cancel₀ (Real.exp_ne_zero δ)] at hmul
        linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hδ_le) (le_of_lt hδ_pos)]
      have hfac : Real.exp (z (k + 1)) - Real.exp (z k) = Real.exp (z k) * (Real.exp δ - 1) := by
        rw [hstep k]
        change Real.exp (z k + δ) - Real.exp (z k) = _
        rw [Real.exp_add]
        ring
      have hfrac_le : Real.exp (z k) / (1 + Real.exp (z k)) ≤ 1 :=
        (div_le_one hdenom_pos).mpr (by linarith)
      have hm1 := mul_le_mul_of_nonneg_left hexp_δ_sub (le_of_lt (Real.exp_pos (z k)))
      have hid : Real.exp (z k) * (δ * Real.exp a) =
          (Real.exp a * a) * (Real.exp (z k) / (1 + Real.exp (z k))) := by
        dsimp [δ]
        ring
      have hm2 := mul_le_mul_of_nonneg_left hfrac_le (le_of_lt (mul_pos (Real.exp_pos a) ha))
      rw [Nat.cast_succ]
      linarith
  have hexpT := hexp_rec T
  refine ⟨hlin T, hexpT, ?_⟩
  have hlog := Real.log_le_log (Real.exp_pos (z T)) hexpT
  rwa [Real.log_exp] at hlog

/-- Companion discrete lower bound for Theorem E2B: `log((1 + a T) / 2) ≤ z_T` when `z_0 = 0`. -/
theorem realizable_ce_discrete_log_lower_bound
    (z : ℕ → ℝ) (a : ℝ) (hz0 : z 0 = 0) (ha : 0 < a)
    (hstep : ∀ t : ℕ, z (t + 1) = z t + a / (1 + Real.exp (z t))) (T : ℕ) :
    Real.log ((1 + a * (T : ℝ)) / 2) ≤ z T := by
  have hPhi : ∀ t : ℕ, 1 + a * (t : ℝ) ≤ z t + Real.exp (z t) := by
    intro t
    induction t with
    | zero => simp [hz0]
    | succ k ih =>
      set δ : ℝ := a / (1 + Real.exp (z k))
      have hdenom_ne : 1 + Real.exp (z k) ≠ 0 := ne_of_gt (by linarith [Real.exp_pos (z k)])
      have hδ_le_exp : δ ≤ Real.exp δ - 1 := by linarith [Real.add_one_le_exp δ]
      have hmul := mul_le_mul_of_nonneg_left hδ_le_exp (le_of_lt (Real.exp_pos (z k)))
      have hident : δ + Real.exp (z k) * δ = a := by
        dsimp [δ]
        field_simp [hdenom_ne]
      have hfac : z (k + 1) + Real.exp (z (k + 1)) - (z k + Real.exp (z k)) =
          δ + Real.exp (z k) * (Real.exp δ - 1) := by
        rw [hstep k]
        change z k + δ + Real.exp (z k + δ) - (z k + Real.exp (z k)) = _
        rw [Real.exp_add]
        ring
      rw [Nat.cast_succ]
      linarith
  have h2exp : (1 + a * (T : ℝ)) / 2 ≤ Real.exp (z T) := by
    linarith [hPhi T, Real.add_one_le_exp (z T)]
  have hpos_lhs : 0 < (1 + a * (T : ℝ)) / 2 := by
    linarith [mul_nonneg (le_of_lt ha) (Nat.cast_nonneg T)]
  have hlog := Real.log_le_log hpos_lhs h2exp
  rwa [Real.log_exp] at hlog

/-- **Theorem E3 (`inverted_u_frequency_norm_envelope`)**:
`min(η α T p, C_cancel / p^{β - 1}) ≤ (η α T)^{1 - 1 / β} C_cancel^{1 / β}` for all `β > 1, p > 0`. -/
theorem inverted_u_frequency_norm_envelope
    (η α T C_cancel β p : ℝ) (hη : 0 ≤ η) (hα : 0 ≤ α) (hT : 0 ≤ T) (hC : 0 ≤ C_cancel)
    (hβ : 1 < β) (hp : 0 < p) :
    min (η * α * T * p) (C_cancel / p ^ (β - 1)) ≤
      (η * α * T) ^ (1 - 1 / β) * C_cancel ^ (1 / β) := by
  set A : ℝ := η * α * T
  have hA_nonneg : 0 ≤ A := mul_nonneg (mul_nonneg hη hα) hT
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ
  have hexp2_pos : 0 < 1 / β := one_div_pos.mpr hβ_pos
  have hexp1_pos : 0 < 1 - 1 / β := sub_pos.mpr ((div_lt_one hβ_pos).mpr hβ)
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · rw [← hA0, zero_mul, Real.zero_rpow (ne_of_gt hexp1_pos), zero_mul]
    exact min_le_left _ _
  · rcases eq_or_lt_of_le hC with hC0 | hC_pos
    · rw [← hC0, zero_div, Real.zero_rpow (ne_of_gt hexp2_pos), mul_zero]
      exact min_le_right _ _
    · set X : ℝ := A * p
      set Y : ℝ := C_cancel / p ^ (β - 1)
      set M : ℝ := min X Y
      have hp_pow_pos : 0 < p ^ (β - 1) := Real.rpow_pos_of_pos hp (β - 1)
      have hX_pos : 0 < X := mul_pos hA_pos hp
      have hM_pos : 0 < M := lt_min hX_pos (div_pos hC_pos hp_pow_pos)
      have h1 := Real.rpow_le_rpow (le_of_lt hM_pos) (min_le_left X Y) (le_of_lt hexp1_pos)
      have h2 := Real.rpow_le_rpow (le_of_lt hM_pos) (min_le_right X Y) (le_of_lt hexp2_pos)
      have hM_eq : M = M ^ (1 - 1 / β) * M ^ (1 / β) := by
        rw [← Real.rpow_add hM_pos, sub_add_cancel, Real.rpow_one]
      have hProd : X ^ (1 - 1 / β) * Y ^ (1 / β) = A ^ (1 - 1 / β) * C_cancel ^ (1 / β) := by
        dsimp [X, Y]
        rw [Real.mul_rpow (le_of_lt hA_pos) (le_of_lt hp),
          Real.div_rpow (le_of_lt hC_pos) (le_of_lt hp_pow_pos), ← Real.rpow_mul (le_of_lt hp)]
        have hexp_eq : (β - 1) * (1 / β) = 1 - 1 / β := by field_simp [ne_of_gt hβ_pos]
        rw [hexp_eq]
        have hp_ne : p ^ (1 - 1 / β) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hp _)
        field_simp [hp_ne]
      calc
        M = M ^ (1 - 1 / β) * M ^ (1 / β) := hM_eq
        _ ≤ X ^ (1 - 1 / β) * Y ^ (1 / β) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (le_of_lt hM_pos) _)
            (Real.rpow_nonneg (le_of_lt hX_pos) _)
        _ = A ^ (1 - 1 / β) * C_cancel ^ (1 / β) := hProd

/-- Exact attainment of the inverted-U peak at `p* = (C_cancel / (η α T))^{1 / β}`. -/
theorem inverted_u_peak_attained_at_pStar (η α T C_cancel β : ℝ)
    (hη : 0 < η) (hα : 0 < α) (hT : 0 < T) (hC : 0 < C_cancel) (hβ : 1 < β) :
    let pStar := (C_cancel / (η * α * T)) ^ (1 / β)
    0 < pStar ∧ min (η * α * T * pStar) (C_cancel / pStar ^ (β - 1)) =
      (η * α * T) ^ (1 - 1 / β) * C_cancel ^ (1 / β) := by
  set A : ℝ := η * α * T
  have hA_pos : 0 < A := mul_pos (mul_pos hη hα) hT
  have hβ_ne : β ≠ 0 := ne_of_gt (lt_trans zero_lt_one hβ)
  set pStar : ℝ := (C_cancel / A) ^ (1 / β)
  have hpStar_pos : 0 < pStar := Real.rpow_pos_of_pos (div_pos hC hA_pos) (1 / β)
  have hLeft : A * pStar = A ^ (1 - 1 / β) * C_cancel ^ (1 / β) := by
    dsimp [pStar]
    rw [Real.div_rpow (le_of_lt hC) (le_of_lt hA_pos), Real.rpow_sub hA_pos, Real.rpow_one]
    have hA_pow_ne : A ^ (1 / β) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hA_pos _)
    field_simp [hA_pow_ne]
  have hEqBranches : C_cancel / pStar ^ (β - 1) = A * pStar := by
    have hp_pow_ne : pStar ^ (β - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpStar_pos _)
    rw [div_eq_iff hp_pow_ne, mul_assoc]
    have hpow : pStar * pStar ^ (β - 1) = C_cancel / A := by
      calc
        pStar * pStar ^ (β - 1) = pStar ^ (1 : ℝ) * pStar ^ (β - 1) := by rw [Real.rpow_one]
        _ = pStar ^ ((1 : ℝ) + (β - 1)) := (Real.rpow_add hpStar_pos _ _).symm
        _ = pStar ^ β := by rw [show (1 : ℝ) + (β - 1) = β by ring]
        _ = (C_cancel / A) ^ ((1 / β) * β) := by
          dsimp [pStar]
          exact (Real.rpow_mul (le_of_lt (div_pos hC hA_pos)) _ _).symm
        _ = C_cancel / A := by rw [one_div_mul_cancel hβ_ne, Real.rpow_one]
    rw [hpow, mul_div_cancel₀ _ (ne_of_gt hA_pos)]
  refine ⟨hpStar_pos, ?_⟩
  rw [hEqBranches, min_self, hLeft]

/-- Two-sided endpoint vanishing of the inverted-U envelope at rare and high-polysemy extremes. -/
theorem inverted_u_endpoint_vanishing (η α T C_cancel β ε : ℝ)
    (hη : 0 < η) (hα : 0 < α) (hT : 0 < T) (hC : 0 ≤ C_cancel) (hβ : 1 < β) (hε : 0 < ε) :
    (∀ p : ℝ, 0 < p → p ≤ ε / (η * α * T) →
      min (η * α * T * p) (C_cancel / p ^ (β - 1)) ≤ ε) ∧
    (∀ p : ℝ, 0 < p → (C_cancel / ε) ^ (1 / (β - 1)) ≤ p →
      min (η * α * T * p) (C_cancel / p ^ (β - 1)) ≤ ε) := by
  have hA_pos : 0 < η * α * T := mul_pos (mul_pos hη hα) hT
  have hβ1_pos : 0 < β - 1 := sub_pos.mpr hβ
  constructor
  · intro p _hp hp_le
    exact le_trans (min_le_left _ _) ((le_div_iff₀' hA_pos).mp hp_le)
  · intro p hp hp_ge
    have hp_pow_pos : 0 < p ^ (β - 1) := Real.rpow_pos_of_pos hp (β - 1)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hC (le_of_lt hε)) _)
      hp_ge (le_of_lt hβ1_pos)
    rw [← Real.rpow_mul (div_nonneg hC (le_of_lt hε)),
      one_div_mul_cancel (ne_of_gt hβ1_pos), Real.rpow_one] at hrpow
    have hcancel_le : C_cancel / p ^ (β - 1) ≤ ε := by
      rw [div_le_iff₀ hp_pow_pos]
      have hmul := mul_le_mul_of_nonneg_left hrpow (le_of_lt hε)
      rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at hmul
    exact le_trans (min_le_right _ _) hcancel_le

end Paper.Library.CoherentFitting.SpacetimeClosure.Core.FrequencyLaplacianSelfRegulation

end
