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
# Paper.Library.HarmonicLaplacian.Uncertainty.ActivationFiniteDiffBounds

Expansion-block definitions (`blockCentroid`, `expansionBlock`, `coarsePredictor`, `dirichletEnergy1D`),
`relu_one_lipschitz`, and hyperbolic `Real.tanh` Lipschitz, quadratic remainder, and centered
second-difference bounds.
-/

namespace Paper.Library.HarmonicLaplacian.Uncertainty.ActivationFiniteDiffBounds

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Centroid `w_bar = (1 / k) • ∑ j, w j` of a `k`-unit incoming weight tuple `w : Fin k → X`. -/
def blockCentroid {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ} (w : Fin k → X) : X :=
  (1 / (k : ℝ)) • ∑ j : Fin k, w j

/-- `k`-unit CC-allocated expansion block predictor
`f_θ(x) = ∑ j : Fin k, (a j * v_out) * σ ⟨w j, x⟩`. -/
def expansionBlock {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (σ : ℝ → ℝ) (v_out : ℝ) (a : Fin k → ℝ) (w : Fin k → X) (x : X) : ℝ :=
  ∑ j : Fin k, (a j * v_out) * σ (inner ℝ (w j) x)

/-- Coarse symmetric centroid predictor `f_coarse(x) = v_out * σ ⟨w_bar, x⟩`. -/
def coarsePredictor {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (σ : ℝ → ℝ) (v_out : ℝ) (w : Fin k → X) (x : X) : ℝ :=
  v_out * σ (inner ℝ (blockCentroid w) x)

/-- Weighted 1D data-space Dirichlet energy
`dirichletEnergy1D p L_U f = ∑ i, p i * f i * (∑ j, L_U i j * f j)`. -/
def dirichletEnergy1D {N : ℕ} (p : Fin N → ℝ) (L_U : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, p i * f i * (∑ j : Fin N, L_U i j * f j)

/-- Transverse weight deviations from the block centroid sum identically to zero (`1 ≤ k`). -/
lemma sum_sub_blockCentroid_eq_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    {k : ℕ} (hk : 1 ≤ k) (w : Fin k → X) :
    ∑ j : Fin k, (w j - blockCentroid w) = 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hnsmul : ∀ (m : ℕ) (v : X), m • v = (m : ℝ) • v := by
    intro m v
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, ih, Nat.cast_succ, add_smul, one_smul]
  unfold blockCentroid
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hnsmul, smul_smul, mul_one_div_cancel hk_ne, one_smul, sub_self]

/-! ## 2. Explicit `relu` & `Real.tanh` Lipschitz and Smooth Remainder Helpers -/

/-- `relu` is globally `1`-Lipschitz: `|relu u - relu v| ≤ 1 * |u - v|`. -/
lemma relu_one_lipschitz : ∀ u v : ℝ, |relu u - relu v| ≤ 1 * |u - v| := by
  intro u v
  rw [one_mul]
  unfold relu
  rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
  · rw [max_eq_right hu, max_eq_right hv, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right hu, max_eq_left hv, zero_sub, abs_neg, abs_of_nonneg hv, abs_sub_comm u v]
    exact le_trans (by linarith) (le_abs_self (v - u))
  · rw [max_eq_left hu, max_eq_right hv, sub_zero, abs_of_nonneg hu]
    exact le_trans (by linarith) (le_abs_self (u - v))
  · rw [max_eq_left hu, max_eq_left hv]

private lemma tanhSlope_eq_inv_cosh_sq (x : ℝ) : tanhSlope x = ((Real.cosh x) ^ 2)⁻¹ := by
  have hcs := Real.cosh_sq_sub_sinh_sq x
  have hne : Real.cosh x ^ 2 ≠ 0 := (sq_pos_of_pos (Real.cosh_pos x)).ne'
  unfold tanhSlope
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  field_simp [hne]
  linarith

private lemma one_le_cosh_alg (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  have hsq_exp : 0 ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := sq_nonneg _
  have hmul : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp_pos : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp_neg : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  nlinarith

/-- Pointwise bounds `0 ≤ tanhSlope x ≤ 1` and `|Real.tanh x| ≤ 1`. -/
lemma tanhSlope_bounds_and_abs_tanh_le_one (x : ℝ) :
    0 ≤ tanhSlope x ∧ tanhSlope x ≤ 1 ∧ |Real.tanh x| ≤ 1 := by
  have hinv := tanhSlope_eq_inv_cosh_sq x
  have hc1 := one_le_cosh_alg x
  have h0 : 0 ≤ tanhSlope x := by
    rw [hinv]
    positivity
  have hsq : (Real.tanh x) ^ 2 ≤ 1 := by
    unfold tanhSlope at h0
    linarith
  exact ⟨h0, by rw [hinv]; exact inv_le_one_of_one_le₀ (by nlinarith), abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

private lemma sinh_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]

lemma tanh_eq_exp_ratio (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  have hinv : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
    div_eq_div_iff (by positivity) (by positivity), h2x]
  linear_combination -2 * Real.exp x * hinv

lemma tanh_neg_eq (x : ℝ) : Real.tanh (-x) = -Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_neg, Real.cosh_neg, neg_div]

/-- Exact double-angle identity `tanh(2x) = 2 tanh x / (1 + tanh² x)`. -/
lemma tanh_two_mul_eq (x : ℝ) :
    Real.tanh (2 * x) = 2 * Real.tanh x / (1 + Real.tanh x ^ 2) := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have hc2 : 0 < Real.cosh (2 * x) := Real.cosh_pos (2 * x)
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_two_mul, Real.cosh_two_mul]
  have hd2 : Real.cosh x ^ 2 + Real.sinh x ^ 2 ≠ 0 := by positivity
  rw [div_pow, show (1 : ℝ) + Real.sinh x ^ 2 / Real.cosh x ^ 2 =
      (Real.cosh x ^ 2 + Real.sinh x ^ 2) / Real.cosh x ^ 2 by field_simp [hc.ne']]
  field_simp [hc.ne', hc2.ne', hd2]

private lemma tanh_le_self_small {t : ℝ} (ht : 0 ≤ t) (ht_le : t ≤ 1 / 2) :
    Real.tanh t ≤ t := by
  set u : ℝ := 2 * t with hu
  have hu_nn : 0 ≤ u := by linarith
  have hu_le : u ≤ 1 := by linarith
  have hb := Real.exp_bound (x := u) (by rwa [abs_of_nonneg hu_nn]) (n := 3) (by norm_num)
  rw [abs_of_nonneg hu_nn] at hb
  have hle := (abs_le.mp hb).2
  simp [Finset.sum_range_succ, Nat.factorial] at hle
  norm_num at hle
  have hexp_le : Real.exp u ≤ 1 + u + u ^ 2 / 2 + (2 / 9 : ℝ) * u ^ 3 := by linarith
  have hprod : (2 - u) * Real.exp u ≤ 2 + u := by
    calc (2 - u) * Real.exp u
        ≤ (2 - u) * (1 + u + u ^ 2 / 2 + (2 / 9 : ℝ) * u ^ 3) :=
          mul_le_mul_of_nonneg_left hexp_le (by linarith)
      _ = (2 + u) - ((1 / 18 : ℝ) * u ^ 3 + (2 / 9 : ℝ) * u ^ 4) := by ring
      _ ≤ 2 + u := by linarith [pow_nonneg hu_nn 3, pow_nonneg hu_nn 4]
  rw [tanh_eq_exp_ratio, ← hu, div_le_iff₀ (by linarith [Real.exp_pos u]),
    show t = u / 2 by linarith]
  linarith [show (2 - u) * Real.exp u - (2 + u) =
    2 * ((Real.exp u - 1) - u / 2 * (Real.exp u + 1)) by ring]

/-- Hyperbolic bound `Real.sinh t ≤ t * Real.cosh t` for all `t ≥ 0`. -/
lemma sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  have htanh : Real.tanh t ≤ t := by
    by_cases h1 : t ≤ 1 / 2
    · exact tanh_le_self_small ht h1
    · by_cases h2 : t ≤ 1
      · have hs : Real.tanh (t / 2) ≤ t / 2 :=
          tanh_le_self_small (by linarith) (by linarith)
        have hs_nn : 0 ≤ Real.tanh (t / 2) := by
          rw [tanh_eq_exp_ratio]
          exact div_nonneg
            (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
            (by positivity)
        have hdbl := tanh_two_mul_eq (t / 2)
        rw [show 2 * (t / 2) = t by ring] at hdbl
        have hden : (1 : ℝ) ≤ 1 + Real.tanh (t / 2) ^ 2 := by
          linarith [sq_nonneg (Real.tanh (t / 2))]
        calc Real.tanh t
            = 2 * Real.tanh (t / 2) / (1 + Real.tanh (t / 2) ^ 2) := hdbl
          _ ≤ 2 * Real.tanh (t / 2) / 1 :=
              div_le_div_of_nonneg_left (by linarith) zero_lt_one hden
          _ = 2 * Real.tanh (t / 2) := div_one _
          _ ≤ t := by linarith
      · have habs := (abs_le.mp (tanhSlope_bounds_and_abs_tanh_le_one t).2.2).2
        linarith
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ hc] at htanh
  exact htanh

/-- Monotonicity and `1`-Lipschitz difference bounds for `Real.tanh`. -/
lemma tanh_sub_bounds {u v : ℝ} (huv : u ≤ v) :
    0 ≤ Real.tanh v - Real.tanh u ∧ Real.tanh v - Real.tanh u ≤ v - u := by
  have hcv := Real.cosh_pos v
  have hcu := Real.cosh_pos u
  have hcd := Real.cosh_pos ((v - u) / 2)
  have hdiff : Real.tanh v - Real.tanh u = Real.sinh (v - u) / (Real.cosh v * Real.cosh u) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]
    field_simp [hcv.ne', hcu.ne']
  have hsh_nn := sinh_nn (by linarith : 0 ≤ v - u)
  refine ⟨by rw [hdiff]; exact div_nonneg hsh_nn (mul_pos hcv hcu).le, ?_⟩
  have hden : Real.cosh ((v - u) / 2) ^ 2 ≤ Real.cosh v * Real.cosh u := by
    have hprod := (by rw [Real.cosh_add, Real.cosh_sub]; ring :
      2 * (Real.cosh v * Real.cosh u) = Real.cosh (v + u) + Real.cosh (v - u))
    have h2 := Real.cosh_two_mul ((v - u) / 2)
    rw [show 2 * ((v - u) / 2) = v - u by ring] at h2
    linarith [Real.cosh_sq_sub_sinh_sq ((v - u) / 2), one_le_cosh_alg (v + u)]
  have hnum : Real.sinh (v - u) = 2 * Real.sinh ((v - u) / 2) * Real.cosh ((v - u) / 2) := by
    have h2 := Real.sinh_two_mul ((v - u) / 2)
    rwa [show 2 * ((v - u) / 2) = v - u by ring] at h2
  calc Real.tanh v - Real.tanh u = Real.sinh (v - u) / (Real.cosh v * Real.cosh u) := hdiff
    _ ≤ Real.sinh (v - u) / Real.cosh ((v - u) / 2) ^ 2 :=
        div_le_div_of_nonneg_left hsh_nn (sq_pos_of_pos hcd) hden
    _ = 2 * Real.sinh ((v - u) / 2) / Real.cosh ((v - u) / 2) := by
        rw [hnum]
        field_simp [hcd.ne']
    _ ≤ 2 * (((v - u) / 2) * Real.cosh ((v - u) / 2)) / Real.cosh ((v - u) / 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sinh_le_mul_cosh (by linarith)) (by norm_num)) hcd.le
    _ = v - u := by field_simp [hcd.ne']

/-- `Real.tanh` is globally `1`-Lipschitz: `|Real.tanh u - Real.tanh v| ≤ 1 * |u - v|`. -/
lemma tanh_one_lipschitz : ∀ u v : ℝ, |Real.tanh u - Real.tanh v| ≤ 1 * |u - v| := by
  intro u v; rw [one_mul]; rcases le_total u v with h | h
  · have hb := tanh_sub_bounds h
    rw [abs_sub_comm, abs_of_nonneg hb.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact hb.2
  · have hb := tanh_sub_bounds h
    rw [abs_of_nonneg hb.1, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hb.2

/-- Elementary lower bound `δ / (1 + δ) ≤ Real.tanh δ` for all `δ ≥ 0`,
from `1 + 2 * δ ≤ Real.exp (2 * δ)`. -/
lemma tanh_ge_div_one_add {δ : ℝ} (hδ : 0 ≤ δ) : δ / (1 + δ) ≤ Real.tanh δ := by
  have hexp : 1 + 2 * δ ≤ Real.exp (2 * δ) := by linarith [Real.add_one_le_exp (2 * δ)]
  have hden1 : 0 < 1 + δ := by linarith
  have hden2 : 0 < Real.exp (2 * δ) + 1 := by linarith [Real.exp_pos (2 * δ)]
  rw [tanh_eq_exp_ratio, div_le_div_iff₀ hden1 hden2]
  have hdiff : (Real.exp (2 * δ) - 1) * (1 + δ) - δ * (Real.exp (2 * δ) + 1) =
      Real.exp (2 * δ) - (1 + 2 * δ) := by ring
  linarith

private lemma sub_tanh_le_half_sq {h : ℝ} (hh : 0 ≤ h) : h - Real.tanh h ≤ h ^ 2 / 2 := by
  have hratio := tanh_eq_exp_ratio h
  have hexp_ge : 1 + 2 * h + 2 * h ^ 2 + (4 / 3) * h ^ 3 ≤ Real.exp (2 * h) := by
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * h) 4
    have hval : ∑ i ∈ Finset.range 4, (2 * h) ^ i / (i.factorial : ℝ) =
        1 + 2 * h + 2 * h ^ 2 + (4 / 3) * h ^ 3 := by simp [Finset.sum_range_succ, Nat.factorial]; ring
    linarith
  have hcoeff : 0 < 1 - h + h ^ 2 / 2 := by
    linarith [sq_nonneg (1 - h),
      show 1 - h + h ^ 2 / 2 = (1 - h) ^ 2 / 2 + 1 / 2 by ring]
  have hpoly : 1 + h - h ^ 2 / 2 ≤ (1 - h + h ^ 2 / 2) * (1 + 2 * h + 2 * h ^ 2 + (4 / 3) * h ^ 3) := by
    linarith [sq_nonneg h, mul_nonneg (pow_nonneg hh 3) (by positivity : 0 ≤ 2 * (h - 1 / 4) ^ 2 + 7 / 8),
      show (1 - h + h ^ 2 / 2) * (1 + 2 * h + 2 * h ^ 2 + (4 / 3) * h ^ 3) - (1 + h - h ^ 2 / 2) =
        h ^ 2 + (1 / 3) * h ^ 3 * (2 * (h - 1 / 4) ^ 2 + 7 / 8) by ring]
  have hmul := hpoly.trans (mul_le_mul_of_nonneg_left hexp_ge hcoeff.le)
  rw [hratio]
  have hfrac : h - h ^ 2 / 2 ≤ (Real.exp (2 * h) - 1) / (Real.exp (2 * h) + 1) := by
    rw [le_div_iff₀ (by linarith [Real.exp_pos (2 * h)])]
    linarith [show (1 - h + h ^ 2 / 2) * Real.exp (2 * h) - (1 + h - h ^ 2 / 2) =
      (Real.exp (2 * h) - 1) - (h - h ^ 2 / 2) * (Real.exp (2 * h) + 1) by ring]
  linarith

private lemma tanh_quad_rem_nonneg_h (z : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |Real.tanh (z + h) - Real.tanh z - tanhSlope z * h| ≤ h ^ 2 := by
  have hcz := Real.cosh_pos z
  have hch := Real.cosh_pos h
  have hczh := Real.cosh_pos (z + h)
  have hdiff_eq : Real.tanh (z + h) - Real.tanh z = Real.sinh h / (Real.cosh z * Real.cosh (z + h)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      show Real.sinh h = Real.sinh ((z + h) - z) from congrArg Real.sinh (by ring), Real.sinh_sub]
    field_simp [hcz.ne', hczh.ne']
  set fac : ℝ := Real.cosh h / (Real.cosh z * Real.cosh (z + h))
  have hfac_pos : 0 < fac := by
    dsimp [fac]
    positivity
  have hdiff_fac : Real.tanh (z + h) - Real.tanh z = Real.tanh h * fac := by
    rw [hdiff_eq, Real.tanh_eq_sinh_div_cosh]; dsimp [fac]; field_simp [hch.ne', hcz.ne', hczh.ne']
  set T1 : ℝ := -(h - Real.tanh h) * fac
  set T2 : ℝ := -h * Real.tanh z * (Real.tanh (z + h) - Real.tanh z)
  have hdecomp : Real.tanh (z + h) - Real.tanh z - tanhSlope z * h = T1 + T2 := by
    have hsum : fac + Real.tanh z * (Real.tanh (z + h) - Real.tanh z) = tanhSlope z := by
      rw [hdiff_eq, tanhSlope_eq_inv_cosh_sq z, Real.tanh_eq_sinh_div_cosh]; dsimp [fac]
      rw [show Real.cosh h / (Real.cosh z * Real.cosh (z + h)) +
          Real.sinh z / Real.cosh z * (Real.sinh h / (Real.cosh z * Real.cosh (z + h))) =
          (Real.cosh z * Real.cosh h + Real.sinh z * Real.sinh h) /
            (Real.cosh z ^ 2 * Real.cosh (z + h)) by field_simp [hcz.ne', hczh.ne'],
          ← Real.cosh_add z h]; field_simp [hcz.ne', hczh.ne']
    dsimp [T1, T2]; linear_combination hdiff_fac + h * hsum
  have htanh_h_le : Real.tanh h ≤ h := by linarith [(tanh_sub_bounds hh).2, Real.tanh_zero]
  have hsub_le := sub_tanh_le_half_sq hh
  have hdiff_nn := (tanh_sub_bounds (by linarith : z ≤ z + h)).1
  have hdiff_le : Real.tanh (z + h) - Real.tanh z ≤ h := by
    simpa using (tanh_sub_bounds (show z ≤ z + h by linarith)).2
  have hfac_le_two : fac ≤ 2 := by
    dsimp [fac]; rw [div_le_iff₀ (mul_pos hcz hczh)]
    have hprod : 2 * (Real.cosh z * Real.cosh (z + h)) =
        Real.cosh ((z + h) + z) + Real.cosh ((z + h) - z) := by
      rw [Real.cosh_add (z + h) z, Real.cosh_sub (z + h) z]; ring
    rw [show (z + h) - z = h by ring] at hprod; linarith [(Real.cosh_pos ((z + h) + z)).le]
  have hT1 : -(h ^ 2) ≤ T1 ∧ T1 ≤ 0 := by
    dsimp [T1]; rw [neg_mul]; exact ⟨by linarith [mul_le_mul hsub_le hfac_le_two hfac_pos.le (by positivity)],
      by linarith [mul_nonneg (sub_nonneg.mpr htanh_h_le) hfac_pos.le]⟩
  rw [hdecomp, abs_le]; rcases le_or_gt 0 z with hz | hz
  · have ht_nn : 0 ≤ Real.tanh z := by linarith [(tanh_sub_bounds hz).1, Real.tanh_zero]
    have hT2_le : T2 ≤ 0 := by
      linarith [show T2 = -(h * Real.tanh z * (Real.tanh (z + h) - Real.tanh z)) by dsimp [T2]; ring,
        mul_nonneg (mul_nonneg hh ht_nn) hdiff_nn]
    have hfac_le_slope : fac ≤ tanhSlope z := by
      have hge : Real.cosh z * Real.cosh h ≤ Real.cosh (z + h) := by
        rw [Real.cosh_add]; linarith [mul_nonneg (sinh_nn hz) (sinh_nn hh)]
      rw [tanhSlope_eq_inv_cosh_sq z]; dsimp [fac]; rw [div_le_iff₀ (mul_pos hcz hczh)]
      exact (by field_simp [hcz.ne'] :
          Real.cosh h = (Real.cosh z ^ 2)⁻¹ * (Real.cosh z * (Real.cosh z * Real.cosh h))).trans_le
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hge hcz.le) (by positivity))
    have hpoly : tanhSlope z * (1 / 2 + Real.tanh z) ≤ 1 := by
      change (1 - Real.tanh z ^ 2) * (1 / 2 + Real.tanh z) ≤ 1
      linarith [sq_nonneg (1 - Real.tanh z), pow_nonneg ht_nn 3,
        show 1 - (1 - Real.tanh z ^ 2) * (1 / 2 + Real.tanh z) =
          (1 / 2) * (1 - Real.tanh z) ^ 2 + Real.tanh z ^ 3 by ring]
    have hneg_le : -(T1 + T2) ≤ h ^ 2 := by
      dsimp [T1, T2]; rw [hdiff_fac]
      calc -(-(h - Real.tanh h) * fac + -h * Real.tanh z * (Real.tanh h * fac))
          = ((h - Real.tanh h) + h * Real.tanh z * Real.tanh h) * fac := by ring
        _ ≤ (h ^ 2 / 2 + h * Real.tanh z * h) * tanhSlope z := mul_le_mul
            (add_le_add hsub_le (mul_le_mul_of_nonneg_left htanh_h_le (mul_nonneg hh ht_nn)))
            hfac_le_slope hfac_pos.le (by positivity)
        _ = tanhSlope z * (1 / 2 + Real.tanh z) * h ^ 2 := by ring
        _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hpoly (sq_nonneg h)
        _ = h ^ 2 := one_mul _
    exact ⟨by linarith, by linarith⟩
  · have ht_le : Real.tanh z ≤ 0 := by linarith [(tanh_sub_bounds hz.le).1, Real.tanh_zero]
    have ht_abs : -Real.tanh z ≤ 1 := by linarith [(abs_le.mp (tanhSlope_bounds_and_abs_tanh_le_one z).2.2).1]
    have hT2_eq : T2 = (h * (-Real.tanh z)) * (Real.tanh (z + h) - Real.tanh z) := by
      dsimp [T2]
      ring
    have hT2_nn : 0 ≤ T2 := hT2_eq.symm ▸ mul_nonneg (mul_nonneg hh (by linarith)) hdiff_nn
    have hT2_le : T2 ≤ h ^ 2 := hT2_eq.symm ▸ (mul_le_mul (mul_le_mul_of_nonneg_left ht_abs hh)
      hdiff_le hdiff_nn (by positivity)).trans_eq (by ring)
    exact ⟨by linarith, by linarith⟩

/-- Explicit `C^{1,1}` quadratic remainder bound for `Real.tanh` (`L_σ' = 2`):
`|Real.tanh (z + h) - Real.tanh z - tanhSlope z * h| ≤ (1 / 2) * 2 * h ^ 2`. -/
lemma tanh_quadratic_remainder_le (z h : ℝ) :
    |Real.tanh (z + h) - Real.tanh z - tanhSlope z * h| ≤ (1 / 2) * 2 * h ^ 2 := by
  rw [show (1 / 2 : ℝ) * 2 * h ^ 2 = h ^ 2 by ring]; rcases le_total 0 h with hh | hh
  · exact tanh_quad_rem_nonneg_h z hh
  · have hneg := tanh_quad_rem_nonneg_h (-z) (by linarith : 0 ≤ -h)
    have hslope_neg : tanhSlope (-z) = tanhSlope z := by
      unfold tanhSlope
      rw [tanh_neg_eq]
      ring
    have hrew : Real.tanh (-z + -h) - Real.tanh (-z) - tanhSlope (-z) * -h =
        -(Real.tanh (z + h) - Real.tanh z - tanhSlope z * h) := by
      rw [show -z + -h = -(z + h) by ring, tanh_neg_eq, tanh_neg_eq, hslope_neg]; ring
    rwa [hrew, abs_neg, neg_sq] at hneg

/-- Centered second-difference bound for `Real.tanh` (`κ₂ = 2`):
`|Real.tanh (z₀ + δ) - 2 * Real.tanh z₀ + Real.tanh (z₀ - δ)| ≤ 2 * δ ^ 2`. -/
lemma tanh_centered_second_diff_le (z₀ δ : ℝ) :
    |Real.tanh (z₀ + δ) - 2 * Real.tanh z₀ + Real.tanh (z₀ - δ)| ≤ 2 * δ ^ 2 := by
  have hpos := tanh_quadratic_remainder_le z₀ δ
  have hneg := tanh_quadratic_remainder_le z₀ (-δ)
  rw [show z₀ + -δ = z₀ - δ by ring, neg_sq] at hneg
  have hrew : Real.tanh (z₀ + δ) - 2 * Real.tanh z₀ + Real.tanh (z₀ - δ) =
      (Real.tanh (z₀ + δ) - Real.tanh z₀ - tanhSlope z₀ * δ) +
        (Real.tanh (z₀ - δ) - Real.tanh z₀ - tanhSlope z₀ * -δ) := by ring
  rw [hrew]
  calc |(Real.tanh (z₀ + δ) - Real.tanh z₀ - tanhSlope z₀ * δ) +
          (Real.tanh (z₀ - δ) - Real.tanh z₀ - tanhSlope z₀ * -δ)|
      ≤ |Real.tanh (z₀ + δ) - Real.tanh z₀ - tanhSlope z₀ * δ| +
          |Real.tanh (z₀ - δ) - Real.tanh z₀ - tanhSlope z₀ * -δ| := abs_add_le _ _
    _ ≤ (1 / 2) * 2 * δ ^ 2 + (1 / 2) * 2 * δ ^ 2 := add_le_add hpos hneg
    _ = 2 * δ ^ 2 := by ring

end
end
end Paper.Library.HarmonicLaplacian.Uncertainty.ActivationFiniteDiffBounds
