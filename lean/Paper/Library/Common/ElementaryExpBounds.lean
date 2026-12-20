module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-!
# `Paper.Library.Common.ElementaryExpBounds` — Scalar Exponential Bounds

Elementary power-series inequalities for `Real.exp` shared across finite-averaging and closure modules:
1. `exp_avg_le_exp_half_sq`: `(exp t + exp (-t)) / 2 ≤ exp (t² / 2)`.
2. `real_exp_neg_le_one_sub_add_half_sq`: `exp (-x) ≤ 1 - x + x² / 2` for `0 ≤ x`.
3. `exp_sub_one_sub_bounds`: `0 ≤ exp x - 1 - x ≤ (x² / 2) exp |x|`.
4. `finset_avg_exp_sq_le_of_even_moments`: finite-average `exp (lam * Z²)` bound from even moments.
5. `bernoulli_exp_le_exp_eighth_sq`: `(1 - p) exp (-p h) + p exp ((1 - p) h) ≤ exp (h² / 8)`.
-/

@[expose] public section
namespace Paper.Library.Common.ElementaryExpBounds

open scoped BigOperators
set_option autoImplicit false

private lemma hasSum_exp_div (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  simpa [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

private lemma neg_pow_even (x : ℝ) (k : ℕ) : (-x) ^ (2 * k) = x ^ (2 * k) := by
  rw [pow_mul, neg_sq, ← pow_mul]

private lemma neg_pow_odd (x : ℝ) (k : ℕ) : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
  rw [pow_succ, neg_pow_even]
  ring

private lemma two_pow_mul_factorial_le : ∀ k : ℕ, 2 ^ k * k.factorial ≤ (2 * k).factorial
  | 0 => by decide
  | k + 1 => by
      have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h1, Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), pow_succ', Nat.factorial_succ k]
      calc 2 * 2 ^ k * ((k + 1) * k.factorial)
          = (2 * k + 1 + 1) * (1 * (2 ^ k * k.factorial)) := by ring
        _ ≤ (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial) :=
          Nat.mul_le_mul le_rfl (Nat.mul_le_mul (by omega) (two_pow_mul_factorial_le k))

/-- Symmetrized exponential upper bound `(exp t + exp (-t)) / 2 ≤ exp (t² / 2)` for all `t ∈ ℝ`. -/
theorem exp_avg_le_exp_half_sq (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  have hadd : HasSum (fun n : ℕ => (t ^ n + (-t) ^ n) / (2 * (n.factorial : ℝ)))
      ((Real.exp t + Real.exp (-t)) / 2) :=
    (((hasSum_exp_div t).add (hasSum_exp_div (-t))).div_const 2).congr_fun fun _ => by ring
  have hinj : Function.Injective (fun k : ℕ => 2 * k) :=
    fun a b (h : 2 * a = 2 * b) => by omega
  have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => 2 * k) →
      (t ^ n + (-t) ^ n) / (2 * (n.factorial : ℝ)) = 0 := by
    intro n hn
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact False.elim (hn ⟨k, show 2 * k = n by omega⟩)
    · rw [hk, neg_pow_odd, add_neg_cancel, zero_div]
  have heven : HasSum (fun k : ℕ => (t ^ 2) ^ k / ((2 * k).factorial : ℝ))
      ((Real.exp t + Real.exp (-t)) / 2) :=
    ((hinj.hasSum_iff hzero).mpr hadd).congr_fun fun k => by
      dsimp [Function.comp]
      rw [neg_pow_even, pow_mul]
      ring
  have hrhs : HasSum (fun k : ℕ => (t ^ 2) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ)))
      (Real.exp (t ^ 2 / 2)) :=
    (hasSum_exp_div (t ^ 2 / 2)).congr_fun fun k => by rw [div_pow, div_div]
  have hle : ∀ k : ℕ, (t ^ 2) ^ k / ((2 * k).factorial : ℝ) ≤
      (t ^ 2) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := fun k =>
    div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg t) k) (by positivity)
      (by exact_mod_cast two_pow_mul_factorial_le k)
  exact hasSum_le hle heven hrhs

/-- Series bound `exp (-x) ≤ 1 - x + x² / 2` for `0 ≤ x`. -/
theorem real_exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h0 : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := hasSum_exp_div x
  have h1 : HasSum (fun n : ℕ => x ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp x - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr h0
  have h2 : HasSum (fun n : ℕ => x ^ (n + 2) / ((n + 2).factorial : ℝ)) (Real.exp x - (1 + x)) := by
    simpa [Finset.sum_range_succ, Finset.sum_range_one] using (hasSum_nat_add_iff' 2).mpr h0
  have hcomb : HasSum (fun n : ℕ => x ^ (n + 2) / ((n + 2).factorial : ℝ) -
        x * (x ^ (n + 1) / ((n + 1).factorial : ℝ)) + (x ^ 2 / 2) * (x ^ n / (n.factorial : ℝ)))
      ((1 - x + x ^ 2 / 2) * Real.exp x - 1) := by
    convert (h2.sub (h1.mul_left x)).add (h0.mul_left (x ^ 2 / 2)) using 1
    ring
  have hnn : ∀ n : ℕ, 0 ≤ x ^ (n + 2) / ((n + 2).factorial : ℝ) -
      x * (x ^ (n + 1) / ((n + 1).factorial : ℝ)) + (x ^ 2 / 2) * (x ^ n / (n.factorial : ℝ)) := by
    intro n
    have hf : ∀ k : ℕ, ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
      intro k
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfp : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have heq : x ^ (n + 2) / ((n + 2).factorial : ℝ) - x * (x ^ (n + 1) / ((n + 1).factorial : ℝ)) +
        (x ^ 2 / 2) * (x ^ n / (n.factorial : ℝ)) =
        x ^ (n + 2) * ((n : ℝ) * ((n : ℝ) + 1)) / (2 * ((n + 2).factorial : ℝ)) := by
      rw [hf (n + 1), hf n, pow_succ x (n + 1), pow_succ x n]
      push_cast
      field_simp [hfp.ne']
      ring
    rw [heq]
    positivity
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos x)]
  linarith [hcomb.nonneg hnn]

/-- Two-sided quadratic remainder bounds for `exp x - 1 - x`. -/
theorem exp_sub_one_sub_bounds (x : ℝ) :
    0 ≤ Real.exp x - 1 - x ∧ Real.exp x - 1 - x ≤ x ^ 2 / 2 * Real.exp |x| := by
  refine ⟨by linarith [Real.add_one_le_exp x], ?_⟩
  have hshift := (hasSum_nat_add_iff' 2).mpr (hasSum_exp_div x)
  have hhead : ∑ i ∈ Finset.range 2, x ^ i / (i.factorial : ℝ) = 1 + x := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hhead, show Real.exp x - (1 + x) = Real.exp x - 1 - x by ring] at hshift
  refine hasSum_le (fun m => ?_) hshift ((hasSum_exp_div |x|).mul_left (x ^ 2 / 2))
  have hpow : x ^ (m + 2) ≤ x ^ 2 * |x| ^ m :=
    (le_abs_self _).trans (by rw [abs_pow, pow_add, sq_abs, mul_comm])
  have hfac_nat : 2 * m.factorial ≤ (m + 2).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ m + 2)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
  have hfac : 2 * (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by exact_mod_cast hfac_nat
  calc x ^ (m + 2) / ((m + 2).factorial : ℝ)
      ≤ (x ^ 2 * |x| ^ m) / (2 * (m.factorial : ℝ)) :=
        (div_le_div_of_nonneg_right hpow (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac)
    _ = (x ^ 2 / 2) * (|x| ^ m / (m.factorial : ℝ)) := by ring

private lemma even_coeff_tail_le :
    ∀ k : ℕ, ((2 * (k + 2)).factorial : ℝ) /
      ((2 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ) ^ 2) ≤ (3 / 2 : ℝ) * 2 ^ k
  | 0 => by norm_num [Nat.factorial]
  | k + 1 => by
      rw [show 2 * (k + 3) = (2 * (k + 2) + 1) + 1 by omega]
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ (k + 2), pow_succ']
      push_cast
      have hs : ((2 * ((k : ℝ) + 2) + 1 + 1) * (2 * ((k : ℝ) + 2) + 1)) /
          (2 * ((k : ℝ) + 2 + 1) ^ 2) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      calc _ = ((2 * ((k : ℝ) + 2) + 1 + 1) * (2 * ((k : ℝ) + 2) + 1) / (2 * ((k : ℝ) + 2 + 1) ^ 2)) *
            (((2 * (k + 2)).factorial : ℝ) / ((2 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ) ^ 2)) := by
            field_simp
        _ ≤ 2 * ((3 / 2 : ℝ) * 2 ^ k) :=
          mul_le_mul hs (even_coeff_tail_le k) (by positivity) (by positivity)
        _ = (3 / 2 : ℝ) * 2 ^ (k + 1) := by
          rw [pow_succ']
          ring

/-- Finite-average exponential-square MGF bound under sub-Gaussian even moments. -/
theorem finset_avg_exp_sq_le_of_even_moments
    {α : Type*} [Fintype α] [Nonempty α] (Z : α → ℝ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 4)
    (hM1 : (∑ u : α, (Z u) ^ 2) / (Fintype.card α : ℝ) ≤ 1)
    (hMk : ∀ k : ℕ, (∑ u : α, (Z u) ^ (2 * (k + 2))) / (Fintype.card α : ℝ) ≤
      ((2 * (k + 2)).factorial : ℝ) / ((2 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ))) :
    (∑ u : α, Real.exp (lam * (Z u) ^ 2)) / (Fintype.card α : ℝ) ≤
      Real.exp (lam + 3 * lam ^ 2) := by
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_all : HasSum (fun n : ℕ => (lam ^ n / (n.factorial : ℝ)) *
        ((∑ u : α, (Z u) ^ (2 * n)) / (Fintype.card α : ℝ)))
      ((∑ u : α, Real.exp (lam * (Z u) ^ 2)) / (Fintype.card α : ℝ)) := by
    have hsu := hasSum_sum fun u (_ : u ∈ Finset.univ) => hasSum_exp_div (lam * (Z u) ^ 2)
    refine (hsu.div_const (Fintype.card α : ℝ)).congr_fun fun n => ?_
    rw [← Finset.sum_div, ← mul_div_assoc, div_mul_eq_mul_div, Finset.mul_sum]
    have hpow : ∑ u : α, (lam * (Z u) ^ 2) ^ n = ∑ u : α, lam ^ n * (Z u) ^ (2 * n) :=
      Finset.sum_congr rfl fun u _ => by rw [mul_pow, ← pow_mul]
    rw [hpow]
  have h0 : (lam ^ 0 / ((0 : ℕ).factorial : ℝ)) *
      ((∑ u : α, (Z u) ^ (2 * 0)) / (Fintype.card α : ℝ)) = 1 := by
    simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self hcard_ne
  have h1 : (lam ^ 1 / ((1 : ℕ).factorial : ℝ)) *
      ((∑ u : α, (Z u) ^ (2 * 1)) / (Fintype.card α : ℝ)) ≤ lam := by
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, mul_one]
    exact (mul_le_mul_of_nonneg_left hM1 hlam0).trans_eq (mul_one lam)
  have ht := (hasSum_nat_add_iff' 2).mpr hsum_all
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at ht
  have hgeom : HasSum (fun k : ℕ => (3 / 2 : ℝ) * lam ^ 2 * (1 / 2 : ℝ) ^ k) (3 * lam ^ 2) :=
    (congrArg (HasSum _) (by ring : (3 / 2 : ℝ) * lam ^ 2 * (1 - 1 / 2)⁻¹ = 3 * lam ^ 2)).mp
      ((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((3 / 2 : ℝ) * lam ^ 2))
  have hbound := hasSum_le (fun k => by
    have hm := mul_le_mul_of_nonneg_left (hMk k)
      (by positivity : 0 ≤ lam ^ (k + 2) / ((k + 2).factorial : ℝ))
    calc (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) *
          ((∑ u : α, (Z u) ^ (2 * (k + 2))) / (Fintype.card α : ℝ))
        ≤ ((2 * (k + 2)).factorial : ℝ) / ((2 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ) ^ 2) *
            (lam ^ 2 * lam ^ k) := hm.trans_eq (by
          rw [pow_add, mul_comm (lam ^ k)]
          ring)
      _ ≤ (3 / 2 : ℝ) * lam ^ 2 * (2 * lam) ^ k :=
          (mul_le_mul_of_nonneg_right (even_coeff_tail_le k) (by positivity)).trans_eq (by
            rw [mul_pow]
            ring)
      _ ≤ (3 / 2 : ℝ) * lam ^ 2 * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith) (by linarith) k) (by positivity)) ht hgeom
  linarith [Real.add_one_le_exp (lam + 3 * lam ^ 2)]

private lemma quad_nonneg {A B C x : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hD : B ^ 2 ≤ 4 * A * C) : 0 ≤ A - B * x + C * x ^ 2 := by
  rcases hC.eq_or_lt with rfl | hCp
  · have hB : B = 0 := by nlinarith [sq_nonneg B]
    simp [hB, hA]
  · have : 4 * C * (A - B * x + C * x ^ 2) = (2 * C * x - B) ^ 2 + (4 * A * C - B ^ 2) := by ring
    nlinarith [sq_nonneg (2 * C * x - B)]

private lemma eight_pow_fac_le_six_mul_two_fac :
    ∀ m : ℕ, 2 ≤ m → 8 ^ m * m.factorial ≤ 6 * (2 * m).factorial
  | 0, hm | 1, hm => by omega
  | 2, _ => by norm_num [Nat.factorial]
  | m + 3, _ => by
      have ih := eight_pow_fac_le_six_mul_two_fac (m + 2) (by omega)
      rw [show 2 * (m + 3) = (2 * (m + 2) + 1) + 1 by omega,
        Nat.factorial_succ (2 * (m + 2) + 1), Nat.factorial_succ (2 * (m + 2)),
        pow_succ', Nat.factorial_succ (m + 2)]
      have hst : 8 * (m + 3) ≤ (2 * (m + 2) + 1 + 1) * (2 * (m + 2) + 1) := by nlinarith
      calc 8 * 8 ^ (m + 2) * ((m + 3) * (m + 2).factorial)
          = (8 * (m + 3)) * (8 ^ (m + 2) * (m + 2).factorial) := by ring
        _ ≤ ((2 * (m + 2) + 1 + 1) * (2 * (m + 2) + 1)) * (6 * (2 * (m + 2)).factorial) :=
            Nat.mul_le_mul hst ih
        _ = 6 * ((2 * (m + 2) + 1 + 1) * ((2 * (m + 2) + 1) * (2 * (m + 2)).factorial)) := by ring

private lemma eight_pow_odd_fac_prod_le :
    ∀ m : ℕ, 3 ≤ m →
      8 ^ (2 * m + 1) * m.factorial * (m + 1).factorial ≤ 36 * (2 * m + 1).factorial ^ 2
  | 0, hm | 1, hm | 2, hm => by omega
  | 3, _ => by norm_num [Nat.factorial]
  | m + 4, _ => by
      have ih := eight_pow_odd_fac_prod_le (m + 3) (by omega)
      have hpw : 8 ^ (2 * (m + 4) + 1) = 64 * 8 ^ (2 * (m + 3) + 1) := by
        rw [show 2 * (m + 4) + 1 = 2 + (2 * (m + 3) + 1) by omega, pow_add]; norm_num
      have hfc : (2 * (m + 4) + 1).factorial =
          (2 * m + 9) * (2 * m + 8) * (2 * (m + 3) + 1).factorial := by
        rw [show 2 * (m + 4) + 1 = (2 * m + 8) + 1 by omega, Nat.factorial_succ,
          show 2 * m + 8 = (2 * (m + 3) + 1) + 1 by omega, Nat.factorial_succ]; ring
      have hs1 : 8 * (m + 4) ≤ (2 * m + 9) * (2 * m + 8) := by nlinarith
      have hs2 : 8 * (m + 5) ≤ (2 * m + 9) * (2 * m + 8) := by nlinarith
      have hst : 64 * (m + 4) * (m + 5) ≤ ((2 * m + 9) * (2 * m + 8)) ^ 2 := by
        rw [sq]
        calc 64 * (m + 4) * (m + 5) = (8 * (m + 4)) * (8 * (m + 5)) := by ring
          _ ≤ ((2 * m + 9) * (2 * m + 8)) * ((2 * m + 9) * (2 * m + 8)) := Nat.mul_le_mul hs1 hs2
      rw [hpw, Nat.factorial_succ (m + 4), Nat.factorial_succ (m + 3), hfc]
      calc 64 * 8 ^ (2 * (m + 3) + 1) * ((m + 4) * (m + 3).factorial) *
            ((m + 5) * ((m + 4) * (m + 3).factorial))
          = (64 * (m + 4) * (m + 5)) *
            (8 ^ (2 * (m + 3) + 1) * (m + 3).factorial * ((m + 4) * (m + 3).factorial)) := by ring
        _ ≤ ((2 * m + 9) * (2 * m + 8)) ^ 2 * (36 * (2 * (m + 3) + 1).factorial ^ 2) :=
            Nat.mul_le_mul hst ih
        _ = 36 * ((2 * m + 9) * (2 * m + 8) * (2 * (m + 3) + 1).factorial) ^ 2 := by ring

private lemma bern_coeff_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ} (hm : 2 ≤ m) :
    let c := fun n : ℕ => (1 - p) * (-p) ^ n + p * (1 - p) ^ n
    c (2 * m) ≤ 1 / 12 ∧ |c (2 * m + 1)| ≤ 1 / 12 := by
  intro c
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hq1 : 1 - p ≤ 1 := by linarith
  have hle3 : ∀ k, 3 ≤ k → p ^ k + (1 - p) ^ k ≤ p ^ 3 + (1 - p) ^ 3 := fun k hk =>
    add_le_add (pow_le_pow_of_le_one hp0 hp1 hk) (pow_le_pow_of_le_one hq0 hq1 hk)
  have ht : p * (1 - p) * (p ^ 3 + (1 - p) ^ 3) ≤ 1 / 12 := by
    rw [show p ^ 3 + (1 - p) ^ 3 = 1 - 3 * (p * (1 - p)) by ring]
    nlinarith [sq_nonneg (p * (1 - p) - 1 / 6)]
  refine ⟨?_, ?_⟩
  · have hfac : c (2 * m) = p * (1 - p) * (p ^ (2 * m - 1) + (1 - p) ^ (2 * m - 1)) := by
      have he1 : (-p) ^ (2 * m) = p ^ (2 * m - 1) * p := by
        rw [neg_pow_even, ← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]
      have he2 : (1 - p) ^ (2 * m) = (1 - p) ^ (2 * m - 1) * (1 - p) := by
        rw [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]
      dsimp [c]
      rw [he1, he2]
      ring
    rw [hfac]
    exact (mul_le_mul_of_nonneg_left (hle3 (2 * m - 1) (by omega)) (mul_nonneg hp0 hq0)).trans ht
  · rw [show c (2 * m + 1) = p * (1 - p) * ((1 - p) ^ (2 * m) - p ^ (2 * m)) by
      dsimp [c]; rw [neg_pow_odd]; ring, abs_mul, abs_of_nonneg (mul_nonneg hp0 hq0)]
    have hab : |(1 - p) ^ (2 * m) - p ^ (2 * m)| ≤ p ^ (2 * m) + (1 - p) ^ (2 * m) :=
      abs_le.mpr ⟨by linarith [pow_nonneg hq0 (2 * m)], by linarith [pow_nonneg hp0 (2 * m)]⟩
    exact (mul_le_mul_of_nonneg_left (hab.trans (hle3 (2 * m) (by omega)))
      (mul_nonneg hp0 hq0)).trans ht

/-- Hoeffding's lemma via pure power-series pairing (zero derivatives, zero subdivision limits):
`(1 - p) * exp (-p * h) + p * exp ((1 - p) * h) ≤ exp (h ^ 2 / 8)` for `p ∈ [0, 1]`, `h ≥ 0`. -/
theorem bernoulli_exp_le_exp_eighth_sq {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (_hh : 0 ≤ h) :
    (1 - p) * Real.exp (-p * h) + p * Real.exp ((1 - p) * h) ≤ Real.exp (h ^ 2 / 8) := by
  let c : ℕ → ℝ := fun n => (1 - p) * (-p) ^ n + p * (1 - p) ^ n
  let a : ℕ → ℝ := fun k => 1 / ((8 : ℝ) ^ k * (k.factorial : ℝ)) - c (2 * k) / ((2 * k).factorial : ℝ)
  let b : ℕ → ℝ := fun k => c (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
  let f : ℕ → ℝ := fun n => c n * h ^ n / (n.factorial : ℝ)
  let A : ℕ → ℝ := fun k => a k * h ^ (2 * k)
  let B : ℕ → ℝ := fun k => b k * h ^ (2 * k + 1)
  have hfp : ∀ n : ℕ, (0 : ℝ) < (n.factorial : ℝ) := fun n => Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hlhs : HasSum f ((1 - p) * Real.exp (-p * h) + p * Real.exp ((1 - p) * h)) :=
    (((hasSum_exp_div (-p * h)).mul_left (1 - p)).add
      ((hasSum_exp_div ((1 - p) * h)).mul_left p)).congr_fun fun n => by
        dsimp [f, c]; rw [mul_pow, mul_pow]; ring
  have hev : Summable (fun k : ℕ => f (2 * k)) :=
    hlhs.summable.comp_injective fun i j (hij : 2 * i = 2 * j) => by omega
  have hod : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hlhs.summable.comp_injective fun i j (hij : 2 * i + 1 = 2 * j + 1) => by omega
  have hsp : (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) =
      (1 - p) * Real.exp (-p * h) + p * Real.exp ((1 - p) * h) :=
    (hev.hasSum.even_add_odd hod.hasSum).unique hlhs
  have hexp : HasSum (fun k : ℕ => h ^ (2 * k) / ((8 : ℝ) ^ k * (k.factorial : ℝ)))
      (Real.exp (h ^ 2 / 8)) :=
    (hasSum_exp_div (h ^ 2 / 8)).congr_fun fun k => by rw [div_pow, div_div, ← pow_mul]
  have hA : HasSum A (Real.exp (h ^ 2 / 8) - ∑' k : ℕ, f (2 * k)) :=
    (hexp.sub hev.hasSum).congr_fun fun k => by dsimp [A, a, f]; ring
  have hB : HasSum B (∑' k : ℕ, f (2 * k + 1)) :=
    hod.hasSum.congr_fun fun k => by dsimp [B, b, f]; ring
  have hA0 : A 0 = 0 := by dsimp [A, a, c]; norm_num [Nat.factorial]
  have hB0 : B 0 = 0 := by dsimp [B, b, c]; ring
  have hQ0 : 0 ≤ A 1 - B 1 + (2 / 3 : ℝ) * A 2 := by
    let d : ℝ := 1 - 2 * p
    have ha1 : a 1 = d ^ 2 / 8 := by dsimp [a, c, d]; norm_num [Nat.factorial]; ring
    have hb1 : b 1 = d * (1 - d ^ 2) / 24 := by dsimp [b, c, d]; norm_num [Nat.factorial]; ring
    have ha2 : a 2 = (2 - 2 * d ^ 2 + 3 * d ^ 4) / 384 := by
      dsimp [a, c, d]; norm_num [Nat.factorial]; ring
    have hD0 : b 1 ^ 2 ≤ 4 * a 1 * ((2 / 3 : ℝ) * a 2) := by
      rw [ha1, hb1, ha2]
      have : 4 * (d ^ 2 / 8) * ((2 / 3 : ℝ) * ((2 - 2 * d ^ 2 + 3 * d ^ 4) / 384)) -
          (d * (1 - d ^ 2) / 24) ^ 2 = d ^ 2 * (16 * d ^ 2 + 8 * d ^ 4) / 9216 := by ring
      nlinarith [sq_nonneg d, sq_nonneg (d ^ 2)]
    have ha2_nn : 0 ≤ (2 / 3 : ℝ) * a 2 := by
      rw [ha2]; nlinarith [sq_nonneg (d ^ 2 - 1 / 3)]
    rw [show A 1 - B 1 + (2 / 3 : ℝ) * A 2 =
      h ^ 2 * (a 1 - b 1 * h + ((2 / 3 : ℝ) * a 2) * h ^ 2) by dsimp [A, B]; ring]
    exact mul_nonneg (sq_nonneg h) (quad_nonneg (by rw [ha1]; positivity) ha2_nn hD0)
  have hQ1 : 0 ≤ (1 / 3 : ℝ) * A 2 - B 2 + (1 / 2 : ℝ) * A 3 := by
    have hb2 := bern_coeff_bounds hp0 hp1 (by norm_num : 2 ≤ 2)
    have ha2 : 5 / 1152 ≤ a 2 := by
      have : c 4 ≤ 1 / 12 := hb2.1; dsimp [a]; norm_num [Nat.factorial]; linarith
    have ha3 : 29 / 138240 ≤ a 3 := by
      have : c 6 ≤ 1 / 12 := (bern_coeff_bounds hp0 hp1 (by norm_num : 2 ≤ 3)).1
      dsimp [a]; norm_num [Nat.factorial]; linarith
    have hb2' : b 2 ^ 2 ≤ (1 / 1440 : ℝ) ^ 2 := by
      have hc5 : |c 5| ≤ 1 / 12 := hb2.2
      have hba : |b 2| ≤ 1 / 1440 := by
        dsimp [b]
        rw [abs_div, abs_of_pos (hfp 5)]
        norm_num [Nat.factorial]
        linarith
      nlinarith [abs_nonneg (b 2), sq_abs (b 2)]
    have hD1 : b 2 ^ 2 ≤ 4 * ((1 / 3 : ℝ) * a 2) * ((1 / 2 : ℝ) * a 3) := by
      linarith [mul_le_mul ha2 ha3 (by norm_num) (by linarith)]
    rw [show (1 / 3 : ℝ) * A 2 - B 2 + (1 / 2 : ℝ) * A 3 =
      h ^ 4 * ((1 / 3 : ℝ) * a 2 - b 2 * h + ((1 / 2 : ℝ) * a 3) * h ^ 2) by dsimp [A, B]; ring]
    exact mul_nonneg (pow_nonneg _hh 4) (quad_nonneg (by linarith) (by linarith) hD1)
  have hA_lo : ∀ m : ℕ, 2 ≤ m → 1 / (2 * (8 : ℝ) ^ m * (m.factorial : ℝ)) ≤ a m := fun m hm => by
    have hnat : (8 : ℝ) ^ m * (m.factorial : ℝ) ≤ 6 * ((2 * m).factorial : ℝ) := by
      exact_mod_cast eight_pow_fac_le_six_mul_two_fac m hm
    have hpos_m : 0 < (8 : ℝ) ^ m * (m.factorial : ℝ) := mul_pos (by positivity) (hfp m)
    have hcle : c (2 * m) / ((2 * m).factorial : ℝ) ≤
        1 / (2 * (8 : ℝ) ^ m * (m.factorial : ℝ)) :=
      calc c (2 * m) / ((2 * m).factorial : ℝ)
          ≤ (1 / 12) / ((2 * m).factorial : ℝ) :=
            div_le_div_of_nonneg_right (bern_coeff_bounds hp0 hp1 hm).1 (hfp (2 * m)).le
        _ = 1 / (2 * (6 * ((2 * m).factorial : ℝ))) := by ring
        _ ≤ 1 / (2 * ((8 : ℝ) ^ m * (m.factorial : ℝ))) :=
            div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) hpos_m) (by linarith)
        _ = 1 / (2 * (8 : ℝ) ^ m * (m.factorial : ℝ)) := by ring
    dsimp [a]; linarith [show 1 / ((8 : ℝ) ^ m * (m.factorial : ℝ)) -
      1 / (2 * (8 : ℝ) ^ m * (m.factorial : ℝ)) = 1 / (2 * (8 : ℝ) ^ m * (m.factorial : ℝ)) by ring]
  have htail_nn : ∀ j : ℕ, 0 ≤ (1 / 2 : ℝ) * A (j + 3) - B (j + 3) + (1 / 2 : ℝ) * A (j + 4) :=
    fun j => by
      set m := j + 3
      have hm_lo := hA_lo m (by omega)
      have hm1_lo := hA_lo (m + 1) (by omega)
      have hpos_m : 0 < 1 / (2 * (8 : ℝ) ^ m * (m.factorial : ℝ)) :=
        one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (by positivity)) (hfp m))
      have hpos_m1 : 0 < 1 / (2 * (8 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)) :=
        one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (by positivity)) (hfp (m + 1)))
      have hpn : (8 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ) ≤
          36 * ((2 * m + 1).factorial : ℝ) ^ 2 := by
        exact_mod_cast eight_pow_odd_fac_prod_le m (by omega)
      have hba : |b m| ≤ 1 / (12 * ((2 * m + 1).factorial : ℝ)) := by
        dsimp [b]
        rw [abs_div, abs_of_pos (hfp (2 * m + 1))]
        exact (div_le_div_of_nonneg_right (bern_coeff_bounds hp0 hp1 (by omega)).2
          (hfp (2 * m + 1)).le).trans_eq (by ring)
      have hbsq : b m ^ 2 ≤ (1 / (12 * ((2 * m + 1).factorial : ℝ))) ^ 2 := by
        nlinarith [abs_nonneg (b m), sq_abs (b m)]
      have hden_pos : 0 < 4 * ((8 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) :=
        mul_pos (by norm_num) (mul_pos (mul_pos (by positivity) (hfp m)) (hfp (m + 1)))
      have hDm : b m ^ 2 ≤ 4 * ((1 / 2 : ℝ) * a m) * ((1 / 2 : ℝ) * a (m + 1)) :=
        calc b m ^ 2
            ≤ 1 / (4 * (36 * ((2 * m + 1).factorial : ℝ) ^ 2)) := hbsq.trans_eq (by ring)
          _ ≤ 1 / (4 * ((8 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) :=
              div_le_div_of_nonneg_left (by norm_num) hden_pos (by linarith)
          _ = (1 / (2 * (8 : ℝ) ^ m * (m.factorial : ℝ))) *
              (1 / (2 * (8 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ))) := by
              rw [show 2 * m + 1 = m + (m + 1) by omega, pow_add]; ring
          _ ≤ a m * a (m + 1) := mul_le_mul hm_lo hm1_lo hpos_m1.le (hpos_m.le.trans hm_lo)
          _ = 4 * ((1 / 2 : ℝ) * a m) * ((1 / 2 : ℝ) * a (m + 1)) := by ring
      rw [show (1 / 2 : ℝ) * A m - B m + (1 / 2 : ℝ) * A (m + 1) =
        h ^ (2 * m) * ((1 / 2 : ℝ) * a m - b m * h + ((1 / 2 : ℝ) * a (m + 1)) * h ^ 2) by
          dsimp [A, B]; rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add h (2 * m) 2,
            pow_succ h (2 * m)]; ring]
      exact mul_nonneg (pow_nonneg _hh (2 * m)) (quad_nonneg (by linarith) (by linarith) hDm)
  have hA3 := (hasSum_nat_add_iff' 3).mpr hA
  have hA4 := (hasSum_nat_add_iff' 4).mpr hA
  have hB3 := (hasSum_nat_add_iff' 3).mpr hB
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hA0, hB0] at hA3 hA4 hB3
  have htail := (((hA3.mul_left (1 / 2 : ℝ)).sub hB3).add (hA4.mul_left (1 / 2 : ℝ))).nonneg htail_nn
  linarith [hQ0, hQ1, htail, hsp]

/-- Single-point finite evaluation zero lemma (`Thm. 10.2(1)` limit-free `A_ν = 0` step):
any constant `A` bounded by `S * exp(2 δ t)` on `t ≤ 0` (`δ > 0, S ≥ 0`) vanishes identically
via a single evaluation at `t_r = -S / (2 δ |A|) ≤ 0`. -/
theorem zero_of_exp_decay_on_nonpos {A S δ : ℝ} (hδ : 0 < δ) (hS : 0 ≤ S)
    (hbound : ∀ t : ℝ, t ≤ 0 → |A| ≤ S * Real.exp (2 * δ * t)) : A = 0 := by
  by_contra hA
  have hApos : 0 < |A| := abs_pos.mpr hA
  have h1 := hbound (-(S / (2 * δ * |A|))) (neg_nonpos.mpr (div_nonneg hS (by positivity)))
  have harg : 2 * δ * -(S / (2 * δ * |A|)) = -(S / |A|) := by field_simp
  rw [harg, Real.exp_neg] at h1
  have hexp : 1 + S / |A| ≤ Real.exp (S / |A|) := by
    linarith [(exp_sub_one_sub_bounds (S / |A|)).1]
  have hmul : |A| * Real.exp (S / |A|) ≤ S := by
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (S / |A|)).le
    rwa [mul_assoc, inv_mul_cancel₀ (Real.exp_pos (S / |A|)).ne', mul_one] at hm
  have h2 : |A| * (1 + S / |A|) = |A| + S := by field_simp
  nlinarith
