module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.ConesAndBregman.TraceStrainSkewSplit
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

/-!
# Paper.Library.RatchetFlow.ConesAndBregman.RiccatiSuperlinearArrival — Multiplicative Riccati, Unlocking Time & Tidal Identities

Multiplicative Riccati arrival (`discrete_riccati_multiplicative_arrival`), discrete superlinear
unlocking time (`discrete_superlinear_unlocking_time`), and two-step forward–backward tidal /
volume-radius second-difference identities.
-/

namespace Paper.Library.RatchetFlow.ConesAndBregman.TraceStrainSkewSplit

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Thm L5b**: Multiplicative Discrete Riccati Focusing Bound. -/
theorem discrete_riccati_multiplicative_arrival (u : ℕ → ℝ) (c ε : ℝ)
    (hc : 0 < c) (hε0 : 0 < ε) (hεu : ε < u 0)
    (hu_nn : ∀ t, 0 ≤ u t)
    (hstep : ∀ t, u (t + 1) ≤ u t / (1 + c * u t)) :
    let N := Nat.ceil ((1 / ε - 1 / u 0) / c)
    u N ≤ ε := by
  dsimp only
  set N : ℕ := Nat.ceil ((1 / ε - 1 / u 0) / c)
  have hinv_ind : ∀ k : ℕ, u k = 0 ∨ (0 < u k ∧ 1 / u 0 + (k : ℝ) * c ≤ 1 / u k) := by
    intro k
    induction k with
    | zero => right; exact ⟨lt_trans hε0 hεu, by simp⟩
    | succ k ih =>
      rcases eq_or_lt_of_le (hu_nn (k + 1)) with hk1_0 | hk1_pos
      · left; exact hk1_0.symm
      · right; refine ⟨hk1_pos, ?_⟩
        rcases ih with hk0 | ⟨hk_pos, hrec⟩
        · exfalso; have hs := hstep k; rw [hk0] at hs; norm_num at hs; linarith
        · have hden_pos : 0 < 1 + c * u k := by positivity
          have hinv_le : (1 + c * u k) / u k ≤ 1 / u (k + 1) := by
            rw [le_div_iff₀ hk1_pos]
            calc (1 + c * u k) / u k * u (k + 1)
                ≤ (1 + c * u k) / u k * (u k / (1 + c * u k)) :=
                  mul_le_mul_of_nonneg_left (hstep k) (div_nonneg hden_pos.le hk_pos.le)
              _ = 1 := by field_simp
          have hid : (1 + c * u k) / u k = 1 / u k + c := by field_simp
          push_cast; linarith
  rcases hinv_ind N with hN0 | ⟨hN_pos, hN_rec⟩
  · linarith
  · have hNc : 1 / ε ≤ 1 / u 0 + (N : ℝ) * c := by
      linarith [(div_le_iff₀ hc).mp (Nat.le_ceil ((1 / ε - 1 / u 0) / c))]
    exact (one_div_le_one_div hε0 hN_pos).mp (le_trans hNc hN_rec)

private lemma geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, q ^ k ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hmul : (∑ k ∈ Finset.range K, q ^ k) * (1 - q) = 1 - q ^ K := by
    have := geom_sum_mul q K
    linarith
  exact (le_div_iff₀ h1q).mpr (by linarith [pow_nonneg hq0 K])

/-- **Thm L5c**: Dyadic Superlinear Unlocking Arrival Time (`p > 1`, arbitrary `c > 0`, `0 < y 0 < Y`). -/
theorem discrete_superlinear_unlocking_time (y : ℕ → ℝ) (c p Y : ℝ)
    (hc : 0 < c) (hp : 1 < p) (hy0 : 0 < y 0) (hyY : y 0 < Y)
    (hstep : ∀ t, y t < Y → y t + c * y t ^ p ≤ y (t + 1)) :
    ∃ T : ℕ, (T : ℝ) ≤ (Nat.ceil (Real.logb 2 (Y / y 0)) : ℝ) +
      1 / (c * y 0 ^ (p - 1) * (1 - (2 : ℝ) ^ (-(p - 1)))) ∧ Y ≤ y T := by
  let K : ℕ := Nat.ceil (Real.logb 2 (Y / y 0))
  let w : ℕ → ℝ := fun k => (2 : ℝ) ^ k * y 0
  let δ : ℕ → ℝ := fun k => c * (w k) ^ p
  let N : ℕ → ℕ := fun k => Nat.ceil (w k / δ k)
  have hw_pos : ∀ k, 0 < w k := fun k => mul_pos (by positivity) hy0
  have hδ_pos : ∀ k, 0 < δ k := fun k => mul_pos hc (Real.rpow_pos_of_pos (hw_pos k) p)
  have hband : ∀ k t₀ : ℕ, (Y ≤ y t₀ ∨ w k ≤ y t₀) →
      ∃ t₁ : ℕ, t₁ ≤ t₀ + N k ∧ (Y ≤ y t₁ ∨ w (k + 1) ≤ y t₁) := by
    intro k t₀ h0
    rcases h0 with hY | hw0
    · exact ⟨t₀, Nat.le_add_right t₀ (N k), Or.inl hY⟩
    · by_cases hhit : ∃ j : ℕ, j ≤ N k ∧ Y ≤ y (t₀ + j)
      · rcases hhit with ⟨j, hj, hyj⟩; exact ⟨t₀ + j, Nat.add_le_add_left hj t₀, Or.inl hyj⟩
      · refine ⟨t₀ + N k, le_rfl, Or.inr ?_⟩
        have hlt : ∀ j : ℕ, j ≤ N k → y (t₀ + j) < Y := fun j hj =>
          lt_of_not_ge fun hge => hhit ⟨j, hj, hge⟩
        have hprog : ∀ j : ℕ, j ≤ N k → w k + (j : ℝ) * δ k ≤ y (t₀ + j) := by
          intro j hj
          induction j with
          | zero => simpa using hw0
          | @succ j ih =>
            have hj_le : j ≤ N k := Nat.le_of_succ_le hj
            have hwy : w k ≤ y (t₀ + j) := by
              linarith [ih hj_le, mul_nonneg (Nat.cast_nonneg j) (hδ_pos k).le]
            have hrpow : (w k) ^ p ≤ (y (t₀ + j)) ^ p :=
              Real.rpow_le_rpow (hw_pos k).le hwy (by linarith : 0 ≤ p)
            have hmul : δ k ≤ c * (y (t₀ + j)) ^ p := mul_le_mul_of_nonneg_left hrpow hc.le
            rw [← Nat.add_assoc]
            push_cast; linarith [ih hj_le, hstep (t₀ + j) (hlt j hj_le), hmul]
        have hN_ge : w k ≤ (N k : ℝ) * δ k := (div_le_iff₀ (hδ_pos k)).mp (Nat.le_ceil _)
        have hw_next : w (k + 1) = w k + w k := by dsimp [w]; rw [pow_succ']; ring
        linarith [hprog (N k) le_rfl]
  have hwalk : ∀ k : ℕ, ∃ t : ℕ, (t : ℝ) ≤ ∑ i ∈ Finset.range k, (N i : ℝ) ∧
      (Y ≤ y t ∨ w k ≤ y t) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp, Or.inr (by simp [w])⟩
    | succ k ih =>
      rcases ih with ⟨t₀, ht₀, hstate⟩
      obtain ⟨t₁, ht₁, hstate₁⟩ := hband k t₀ hstate
      have hcast : (t₁ : ℝ) ≤ (t₀ : ℝ) + (N k : ℝ) := by exact_mod_cast ht₁
      exact ⟨t₁, by rw [Finset.sum_range_succ]; linarith, hstate₁⟩
  obtain ⟨T, hT_sum, hT_state⟩ := hwalk K
  have hYK : Y ≤ w K := by
    have heq : (2 : ℝ) ^ Real.logb 2 (Y / y 0) = Y / y 0 :=
      Real.rpow_logb (by norm_num) (by norm_num) (div_pos (lt_trans hy0 hyY) hy0)
    have hrpow : Y / y 0 ≤ (2 : ℝ) ^ K := by
      rw [← heq, ← Real.rpow_natCast (2 : ℝ) K]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    exact (div_le_iff₀ hy0).mp hrpow
  let q : ℝ := (2 : ℝ) ^ (-(p - 1))
  have hN_le : ∀ k : ℕ, (N k : ℝ) ≤ 1 + q ^ k / (c * y 0 ^ (p - 1)) := fun k => by
    have hceil_lt : (N k : ℝ) < w k / δ k + 1 :=
      Nat.ceil_lt_add_one (div_pos (hw_pos k) (hδ_pos k)).le
    have h2_eq : ((2 : ℝ) ^ k) ^ p = (2 : ℝ) ^ k * (2 : ℝ) ^ ((k : ℝ) * (p - 1)) := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hy_eq : y 0 ^ p = y 0 * y 0 ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add hy0, Real.rpow_one]
    have hq_eq : q ^ k = ((2 : ℝ) ^ ((k : ℝ) * (p - 1)))⁻¹ := by
      dsimp [q]
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num), neg_mul,
        mul_comm (p - 1) (k : ℝ), Real.rpow_neg (by norm_num)]
    have hwp : w k ^ p = ((2 : ℝ) ^ k) ^ p * y 0 ^ p := Real.mul_rpow (by positivity) hy0.le
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h2kp_ne : (2 : ℝ) ^ ((k : ℝ) * (p - 1)) ≠ 0 := by positivity
    have hc_ne : c ≠ 0 := hc.ne'
    have hyp_ne : y 0 ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
    have hratio_eq : w k / δ k = q ^ k / (c * y 0 ^ (p - 1)) := by
      dsimp [w, δ]; rw [hwp, h2_eq, hy_eq, hq_eq]; field_simp
    linarith
  have hq1 : q < 1 := by
    simpa [q] using Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hsum_le : ∑ k ∈ Finset.range K, (N k : ℝ) ≤
      (K : ℝ) + 1 / (c * y 0 ^ (p - 1) * (1 - q)) := by
    calc ∑ k ∈ Finset.range K, (N k : ℝ)
        ≤ ∑ k ∈ Finset.range K, (1 + q ^ k / (c * y 0 ^ (p - 1))) :=
          Finset.sum_le_sum fun k _ => hN_le k
      _ = (K : ℝ) + (∑ k ∈ Finset.range K, q ^ k) / (c * y 0 ^ (p - 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          ← Finset.sum_div]
      _ ≤ (K : ℝ) + (1 / (1 - q)) / (c * y 0 ^ (p - 1)) := by
        gcongr; exact geom_sum_le_inv_one_sub (Real.rpow_nonneg (by norm_num) _) hq1 K
      _ = (K : ℝ) + 1 / (c * y 0 ^ (p - 1) * (1 - q)) := by rw [div_div, mul_comm (1 - q)]
  exact ⟨T, le_trans hT_sum hsum_le, hT_state.elim id (le_trans hYK)⟩

/-! ## Section 3 — 2-Step Tidal Acceleration & Volume-Radius Identity (`L6`–`L7`) -/

/-- **Thm L6**: Exact 2-Step Forward–Backward Tidal Acceleration Identity (`finite-step closure` fixed). -/
theorem two_step_forward_backward_tidal_identity {m r : ℕ}
    (H₀ H₁ H₂ : Matrix (Fin m) (Fin r) ℝ) (G₁Inv : Matrix (Fin r) (Fin r) ℝ)
    (hG₁ : G₁Inv * (H₁ᵀ * H₁) = 1) :
    (G₁Inv * (H₁ᵀ * H₂) - 1) - (1 - G₁Inv * (H₁ᵀ * H₀)) =
      G₁Inv * (H₁ᵀ * (H₂ - (2 : ℝ) • H₁ + H₀)) := by
  have hrhs : G₁Inv * (H₁ᵀ * (H₂ - (2 : ℝ) • H₁ + H₀)) =
      G₁Inv * (H₁ᵀ * H₂) - (2 : ℝ) • (G₁Inv * (H₁ᵀ * H₁)) + G₁Inv * (H₁ᵀ * H₀) := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul]
  rw [hrhs, hG₁, two_smul]
  abel

/-- **Thm L7**: Exact Volume-Radius 2nd-Difference Expansion Identity (zero Taylor). -/
theorem volume_radius_second_diff_identity {r : ℕ} (hr : 0 < r)
    {V₀ V₁ V₂ θ₀ θ₁ : ℝ} (hV₀ : 0 < V₀) (h1θ₀ : 0 < 1 + θ₀ / (r : ℝ))
    (hV₁ : V₁ = (1 + θ₀ / (r : ℝ)) * V₀) (hV₂ : V₂ = (1 + θ₁ / (r : ℝ)) * V₁) :
    (V₂ - 2 * V₁ + V₀) / V₁ =
      (θ₁ - θ₀) / (r : ℝ) + (θ₀ / (r : ℝ)) ^ 2 / (1 + θ₀ / (r : ℝ)) := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have h1θ₀_ne : 1 + θ₀ / (r : ℝ) ≠ 0 := h1θ₀.ne'
  have hrθ_ne : (r : ℝ) + θ₀ ≠ 0 := by
    have hmul : (r : ℝ) + θ₀ = (r : ℝ) * (1 + θ₀ / (r : ℝ)) := by field_simp
    rw [hmul]; exact mul_ne_zero hr_ne h1θ₀_ne
  have hV₀_ne : V₀ ≠ 0 := hV₀.ne'
  rw [hV₂, hV₁]; field_simp; ring

end
end
end Paper.Library.RatchetFlow.ConesAndBregman.TraceStrainSkewSplit
