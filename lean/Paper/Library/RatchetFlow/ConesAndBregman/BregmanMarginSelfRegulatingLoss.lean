module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.ElementaryExpBounds
public import Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic
/-! # Universal Bregman–Margin Self-Regulating Losses (limit-purged) -/
@[expose] public section
namespace Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
open Matrix
open scoped BigOperators
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
noncomputable section
set_option autoImplicit false
/-! ### Section 1: Universal Coordinate-Free `BregmanMarginLoss` & Simplicity Stopping -/
/-! ### Section 2: Pure limit-purged Discrete Log-Sum-Exp & Strict Binary KL Engine -/
def weightedLSE {K : Type*} [Fintype K] (p u : K → ℝ) : ℝ := Real.log (∑ k : K, p k * Real.exp (u k))
theorem lse_bregman_nonneg_0p10 {K : Type*} [Fintype K] {p : K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : K, p k = 1) (u : K → ℝ) :
    0 ≤ weightedLSE p u - ∑ k : K, p k * u k := by
  set ubar := ∑ k : K, p k * u k
  have hid : (1 : ℝ) = ∑ k : K, p k * (1 + (u k - ubar)) := by
    simp_rw [mul_add, mul_one, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]; ring
  have h1 : 1 ≤ ∑ k : K, p k * Real.exp (u k - ubar) := hid.le.trans (Finset.sum_le_sum
    fun k _ => mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u k - ubar)]) (hp_nn k))
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ubar).le
  rw [one_mul, Finset.sum_mul, show (∑ k : K, p k * Real.exp (u k - ubar) * Real.exp ubar) =
      ∑ k : K, p k * Real.exp (u k) from Finset.sum_congr rfl fun k _ => by
    rw [mul_assoc, ← Real.exp_add, sub_add_cancel]] at hmul
  have hlog := Real.log_le_log (Real.exp_pos ubar) hmul; rw [Real.log_exp] at hlog; unfold weightedLSE; linarith
private lemma exp_mul_le_convex_comb {w s : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Real.exp (w * s) ≤ (1 - w) + w * Real.exp s := by
  have h1 : 1 ≤ (1 - w) * Real.exp (-(w * s)) + w * Real.exp (s - w * s) := by
    nlinarith [show (1 - w) * (1 - w * s) + w * (1 + (s - w * s)) = 1 by ring,
      Real.add_one_le_exp (-(w * s)), Real.add_one_le_exp (s - w * s)]
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (w * s)).le
  rwa [one_mul, add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
    neg_add_cancel, sub_add_cancel, Real.exp_zero, mul_one] at hmul
private lemma exp_avg_le_exp_half_sq (x : ℝ) : (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) :=
  Paper.Library.Common.ElementaryExpBounds.exp_avg_le_exp_half_sq x
private lemma bernoulli_cgf_le_half_sq {θ L : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (_hL : 0 ≤ L) :
    Real.log ((1 - θ) + θ * Real.exp L) - θ * L ≤ L ^ 2 / 2 := by
  have h1 : Real.exp (-θ * L) ≤ ((1 + θ) / 2) * Real.exp (-L) + ((1 - θ) / 2) * Real.exp L := by
    have hc := exp_mul_le_convex_comb (w := (1 - θ) / 2) (s := 2 * L) (by linarith) (by linarith)
    calc Real.exp (-θ * L)
        = Real.exp (-L) * Real.exp ((1 - θ) / 2 * (2 * L)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-L) * ((1 - (1 - θ) / 2) + (1 - θ) / 2 * Real.exp (2 * L)) :=
            mul_le_mul_of_nonneg_left hc (Real.exp_pos (-L)).le
      _ = ((1 + θ) / 2) * Real.exp (-L) + ((1 - θ) / 2) * (Real.exp (-L) * Real.exp (2 * L)) := by ring
      _ = ((1 + θ) / 2) * Real.exp (-L) + ((1 - θ) / 2) * Real.exp L := by
            rw [← Real.exp_add, show -L + 2 * L = L by ring]
  have h2 : Real.exp ((1 - θ) * L) ≤ (θ / 2) * Real.exp (-L) + ((2 - θ) / 2) * Real.exp L := by
    have hc := exp_mul_le_convex_comb (w := (2 - θ) / 2) (s := 2 * L) (by linarith) (by linarith)
    calc Real.exp ((1 - θ) * L)
        = Real.exp (-L) * Real.exp ((2 - θ) / 2 * (2 * L)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-L) * ((1 - (2 - θ) / 2) + (2 - θ) / 2 * Real.exp (2 * L)) :=
            mul_le_mul_of_nonneg_left hc (Real.exp_pos (-L)).le
      _ = (θ / 2) * Real.exp (-L) + ((2 - θ) / 2) * (Real.exp (-L) * Real.exp (2 * L)) := by ring
      _ = (θ / 2) * Real.exp (-L) + ((2 - θ) / 2) * Real.exp L := by
            rw [← Real.exp_add, show -L + 2 * L = L by ring]
  have hcomb : ((1 - θ) + θ * Real.exp L) * Real.exp (-θ * L) ≤ (Real.exp L + Real.exp (-L)) / 2 := by
    have ha := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - θ)
    have hb := mul_le_mul_of_nonneg_left h2 hθ0
    have hlhs : (1 - θ) * Real.exp (-θ * L) + θ * Real.exp ((1 - θ) * L) =
        ((1 - θ) + θ * Real.exp L) * Real.exp (-θ * L) := by
      rw [show (1 - θ) * L = L + (-θ * L) by ring, Real.exp_add]; ring
    linarith
  have hbound : (1 - θ) + θ * Real.exp L ≤ Real.exp (θ * L + L ^ 2 / 2) := by
    have hle := mul_le_mul_of_nonneg_right (hcomb.trans (exp_avg_le_exp_half_sq L)) (Real.exp_pos (θ * L)).le
    rwa [mul_assoc, ← Real.exp_add, show -θ * L + θ * L = 0 by ring, Real.exp_zero, mul_one,
      ← Real.exp_add, add_comm (L ^ 2 / 2) (θ * L)] at hle
  have hpos : 0 < (1 - θ) + θ * Real.exp L := (Real.exp_pos (θ * L)).trans_le (exp_mul_le_convex_comb hθ0 hθ1)
  have hlog := Real.log_le_log hpos hbound
  rw [Real.log_exp] at hlog; linarith
theorem lse_tilted_kl_quadratic_upper {K : Type*} [Fintype K] [Nonempty K] {p u : K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : K, p k = 1)
    {u_min u_max : ℝ} (hu_min : ∀ k, u_min ≤ u k) (hu_max : ∀ k, u k ≤ u_max) :
    weightedLSE p u - ∑ k : K, p k * u k ≤ (u_max - u_min) ^ 2 / 2 := by
  obtain ⟨k_any⟩ := ‹Nonempty K›; set L := u_max - u_min
  have hL_nn : 0 ≤ L := by dsimp [L]; linarith [hu_min k_any, hu_max k_any]
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · have hu_eq : ∀ k : K, u k = u_min := fun k => by dsimp [L] at hL0; linarith [hu_min k, hu_max k]
    unfold weightedLSE; simp_rw [hu_eq, ← Finset.sum_mul, hp_sum, one_mul, Real.log_exp, ← hL0]; norm_num
  · let θ : K → ℝ := fun k => (u k - u_min) / L
    have hθ0 : ∀ k, 0 ≤ θ k := fun k => div_nonneg (by linarith [hu_min k]) hL_pos.le
    have hθ1 : ∀ k, θ k ≤ 1 := fun k => (div_le_one hL_pos).mpr (by dsimp [L]; linarith [hu_max k])
    set θbar := ∑ k : K, p k * θ k; have hθbar0 : 0 ≤ θbar := Finset.sum_nonneg fun k _ => mul_nonneg (hp_nn k) (hθ0 k)
    have hθbar1 : θbar ≤ 1 := (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hθ1 k) (hp_nn k)).trans_eq (by rw [← Finset.sum_mul, hp_sum, one_mul])
    have hsum_ub : ∑ k : K, p k * Real.exp (u k) ≤ Real.exp u_min * ((1 - θbar) + θbar * Real.exp L) := by
      refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (show Real.exp (u k) ≤ Real.exp u_min * ((1 - θ k) + θ k * Real.exp L) by
          rw [show u k = u_min + θ k * L by dsimp [θ]; rw [div_mul_cancel₀ _ hL_pos.ne']; ring, Real.exp_add]
          exact mul_le_mul_of_nonneg_left (exp_mul_le_convex_comb (hθ0 k) (hθ1 k)) (Real.exp_pos u_min).le) (hp_nn k)).trans_eq ?_
      rw [show (∑ k : K, p k * (Real.exp u_min * ((1 - θ k) + θ k * Real.exp L))) =
        Real.exp u_min * ∑ k : K, (p k - p k * θ k + (p k * θ k) * Real.exp L) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum]; rfl
    have hmin_le : Real.exp u_min ≤ ∑ k : K, p k * Real.exp (u k) :=
      (by rw [← Finset.sum_mul, hp_sum, one_mul] : Real.exp u_min = ∑ k, p k * Real.exp u_min).le.trans
        (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu_min k)) (hp_nn k))
    have hden_pos : 0 < (1 - θbar) + θbar * Real.exp L := (Real.exp_pos (θbar * L)).trans_le (exp_mul_le_convex_comb hθbar0 hθbar1)
    have hlog := Real.log_le_log ((Real.exp_pos u_min).trans_le hmin_le) hsum_ub
    rw [Real.log_mul (Real.exp_pos u_min).ne' hden_pos.ne', Real.log_exp] at hlog
    have hmean_eq : ∑ k : K, p k * u k = u_min + θbar * L := by
      simp_rw [show ∀ k, p k * u k = p k * u_min + (p k * θ k) * L from fun k => by
        dsimp [θ]; field_simp [hL_pos.ne']; ring, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]; rfl
    unfold weightedLSE; linarith [bernoulli_cgf_le_half_sq hθbar0 hθbar1 hL_pos.le]
theorem lse_quad_upper_0p10 {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] {p : K → ℝ}
    (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : K, p k = 1) (u : K → ℝ) :
    weightedLSE p u - ∑ k : K, p k * u k ≤ ∑ k : K, (u k) ^ 2 := by
  obtain ⟨k0⟩ := ‹Nonempty K›
  obtain ⟨kmax, _, hkmax⟩ := Finset.exists_max_image Finset.univ u ⟨k0, Finset.mem_univ k0⟩
  obtain ⟨kmin, _, hkmin⟩ := Finset.exists_min_image Finset.univ u ⟨k0, Finset.mem_univ k0⟩
  refine (lse_tilted_kl_quadratic_upper hp_nn hp_sum (fun k => hkmin k (Finset.mem_univ k)) (fun k => hkmax k (Finset.mem_univ k))).trans ?_
  by_cases heq : kmax = kmin
  · subst heq; rw [sub_self, sq, mul_zero, zero_div]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have hpair : (u kmax) ^ 2 + (u kmin) ^ 2 ≤ ∑ k : K, (u k) ^ 2 := by
      rw [← Finset.sum_pair heq (f := fun k => (u k) ^ 2)]; exact Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg (u k)
    nlinarith [sq_nonneg (u kmax + u kmin)]
private lemma one_add_lt_exp_of_ne_zero_0p10 {x : ℝ} (hx : x ≠ 0) : 1 + x < Real.exp x := by
  by_cases hle : x ≤ -1
  · linarith [Real.exp_pos x]
  · push Not at hle
    have hsq_le := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + x / 2)
      (by linarith [Real.add_one_le_exp (x / 2)] : 1 + x / 2 ≤ Real.exp (x / 2)) 2
    have hexp_sq : (Real.exp (x / 2)) ^ 2 = Real.exp x := by rw [sq, ← Real.exp_add]; congr 1; ring
    linarith [sq_pos_of_ne_zero (div_ne_zero hx two_ne_zero), show (1 + x / 2) ^ 2 = 1 + x + (x / 2) ^ 2 by ring]
/-! ### Section 3: Theorem 2 — Logistic / BCE / DPO Self-Attenuating Bregman Loss & Equilibrium -/
private lemma exp_neg_div_one_add {x : ℝ} : Real.exp (-x) / (1 + Real.exp (-x)) = 1 / (1 + Real.exp x) := by
  have h1 : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
  have h2 : 0 < 1 + Real.exp x := by linarith [Real.exp_pos x]
  rw [div_eq_div_iff h1.ne' h2.ne', mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
private lemma dpo_bregman_sandwich (β m u : ℝ) :
    0 ≤ dpoLoss β (m + u) - dpoLoss β m - dpoGrad β m * u ∧
      dpoLoss β (m + u) - dpoLoss β m - dpoGrad β m * u ≤ (β ^ 2 / 2) * u ^ 2 := by
  set Z := 1 + Real.exp (-β * m); have hZ : 0 < Z := by dsimp [Z]; linarith [Real.exp_pos (-β * m)]
  have hZ' : 0 < 1 + Real.exp (-β * (m + u)) := by linarith [Real.exp_pos (-β * (m + u))]
  let p : Fin 2 → ℝ := ![1 / Z, Real.exp (-β * m) / Z]; let δ : Fin 2 → ℝ := ![0, -β * u]
  have hp_nn : ∀ k : Fin 2, 0 ≤ p k := fun k => by fin_cases k <;> simp [p] <;> positivity
  have hp_sum : ∑ k : Fin 2, p k = 1 := by
    simp only [Fin.sum_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [← add_div]; exact div_self hZ.ne'
  have hexp_add : Real.exp (-β * m) * Real.exp (-β * u) = Real.exp (-β * (m + u)) := by rw [← Real.exp_add]; congr 1; ring
  have hlse : weightedLSE p δ = dpoLoss β (m + u) - dpoLoss β m := by
    unfold weightedLSE dpoLoss; simp only [Fin.sum_univ_two, p, δ, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero, mul_one]
    rw [div_mul_eq_mul_div, hexp_add, ← add_div, Real.log_div hZ'.ne' hZ.ne']
  have hlin : ∑ k : Fin 2, p k * δ k = dpoGrad β m * u := by
    unfold dpoGrad; simp only [Fin.sum_univ_two, p, δ, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
    have hexp := exp_neg_div_one_add (x := β * m)
    rw [show -(β * m) = -β * m by ring] at hexp; dsimp [Z]; rw [hexp]; ring
  rw [show dpoLoss β (m + u) - dpoLoss β m - dpoGrad β m * u = weightedLSE p δ - ∑ k : Fin 2, p k * δ k by rw [hlse, hlin]]
  refine ⟨lse_bregman_nonneg_0p10 hp_nn hp_sum δ, ?_⟩
  refine (lse_tilted_kl_quadratic_upper (u_min := min 0 (-β * u)) (u_max := max 0 (-β * u)) hp_nn hp_sum
    (fun k => by fin_cases k <;> simp [δ]) (fun k => by fin_cases k <;> simp [δ])).trans_eq ?_
  rcases le_total 0 (-β * u) with h | h <;> [rw [max_eq_right h, min_eq_left h]; rw [max_eq_left h, min_eq_right h]] <;> ring
def dpoBregmanMarginLoss (β : ℝ) (hβ : 0 < β) : BregmanMarginLoss (Fin 1) where
  loss z := dpoLoss β (z 0); grad z := fun _ => dpoGrad β (z 0); L_smooth := β ^ 2; hL_pos := by positivity
  loss_nonneg z := Real.log_nonneg (by linarith [Real.exp_pos (-β * z 0)])
  bregman_nonneg z u := by simpa [dotProduct] using (dpo_bregman_sandwich β (z 0) (u 0)).1
  bregman_quad_upper z u := by
    simpa only [dotProduct, Fin.sum_univ_one, Pi.add_apply, sq] using
      ((dpo_bregman_sandwich β (z 0) (u 0)).2.trans_eq (by ring : (β ^ 2 / 2) * (u 0) ^ 2 = (β ^ 2 / 2) * (u 0 * u 0)))
/-- **Theorem 2 (`logistic_dpo_is_bregman_margin_loss_and_self_attenuates`)**: Logistic/BCE/DPO limit-purged Bregman & equilibrium law. -/
theorem logistic_dpo_is_bregman_margin_loss_and_self_attenuates {β : ℝ} (hβ : 0 < β) :
    (dpoBregmanMarginLoss β hβ).L_smooth = β ^ 2 ∧
    (∀ m : ℝ, 0 < |dpoGrad β m| ∧ |dpoGrad β m| ≤ β * Real.exp (-β * m) ∧
      (1 - Real.exp (-dpoLoss β m)) * β = |dpoGrad β m|) ∧
    (∀ m u : ℝ, 0 ≤ dpoLoss β (m + u) - dpoLoss β m - dpoGrad β m * u ∧
      dpoLoss β (m + u) - dpoLoss β m - dpoGrad β m * u ≤ (β ^ 2 / 2) * u ^ 2) ∧
    (∀ {q : ℝ}, 0 < q → q < 1 →
      let m_star := (1 / β) * Real.log (q / (1 - q))
      ∀ m : ℝ, m ≠ m_star → polyDpoLoss q β m_star < polyDpoLoss q β m) := by
  refine ⟨rfl, fun m => ?_, dpo_bregman_sandwich β, fun {q} hq0 hq1 m hm_ne => ?_⟩
  · have hden : 0 < 1 + Real.exp (β * m) := by linarith [Real.exp_pos (β * m)]
    have hden_neg : 0 < 1 + Real.exp (-β * m) := by linarith [Real.exp_pos (-β * m)]
    have habs : |dpoGrad β m| = β / (1 + Real.exp (β * m)) := by
      unfold dpoGrad; rw [neg_div, abs_neg, abs_of_pos (div_pos hβ hden)]
    refine ⟨by rw [habs]; exact div_pos hβ hden, ?_, ?_⟩
    · rw [habs, show -β * m = -(β * m) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hβ.le (Real.exp_pos (β * m)) (by linarith)
    · rw [habs]; unfold dpoLoss
      rw [Real.exp_neg, Real.exp_log hden_neg, ← one_div, one_sub_div hden_neg.ne', add_sub_cancel_left]
      have hexp := exp_neg_div_one_add (x := β * m)
      rw [show -(β * m) = -β * m by ring] at hexp; rw [hexp]; ring
  · set m_star := (1 / β) * Real.log (q / (1 - q)); have h1q : 0 < 1 - q := by linarith
    set p_m := 1 / (1 + Real.exp (-β * m)); have hden1 : 0 < 1 + Real.exp (-β * m) := by linarith [Real.exp_pos (-β * m)]
    have hp0 : 0 < p_m := div_pos one_pos hden1; have hden2 : 0 < 1 + Real.exp (β * m) := by linarith [Real.exp_pos (β * m)]
    have h1p_eq : 1 - p_m = 1 / (1 + Real.exp (β * m)) := by
      dsimp [p_m]; rw [one_sub_div hden1.ne', add_sub_cancel_left]
      have hexp := exp_neg_div_one_add (x := β * m); rwa [show -(β * m) = -β * m by ring] at hexp
    have h1p0 : 0 < 1 - p_m := by rw [h1p_eq]; exact div_pos one_pos hden2
    have hβm_star : β * m_star = Real.log (q / (1 - q)) := by dsimp [m_star]; field_simp [hβ.ne']
    have hdpo_star1 : dpoLoss β m_star = -Real.log q := by
      unfold dpoLoss; rw [show -β * m_star = -(β * m_star) by ring, hβm_star, Real.exp_neg,
        Real.exp_log (div_pos hq0 h1q), inv_div, show 1 + (1 - q) / q = 1 / q by field_simp [hq0.ne']; ring,
        Real.log_div one_ne_zero hq0.ne', Real.log_one, zero_sub]
    have hdpo_star2 : dpoLoss β (-m_star) = -Real.log (1 - q) := by
      unfold dpoLoss; rw [show -β * -m_star = β * m_star by ring, hβm_star, Real.exp_log (div_pos hq0 h1q),
        show 1 + q / (1 - q) = 1 / (1 - q) by field_simp [h1q.ne']; ring,
        Real.log_div one_ne_zero h1q.ne', Real.log_one, zero_sub]
    have hdpo_m1 : dpoLoss β m = -Real.log p_m := by
      unfold dpoLoss; dsimp [p_m]; rw [Real.log_div one_ne_zero hden1.ne', Real.log_one, zero_sub, neg_neg]
    have hdpo_m2 : dpoLoss β (-m) = -Real.log (1 - p_m) := by
      unfold dpoLoss; rw [h1p_eq, show -β * -m = β * m by ring, Real.log_div one_ne_zero hden2.ne', Real.log_one, zero_sub, neg_neg]
    have hlog_ne : Real.log (p_m / q) ≠ 0 := fun h0 => by
      have hp_eq : p_m = q := (div_eq_one_iff_eq hq0.ne').mp
        (by have h1 := congrArg Real.exp h0; rwa [Real.exp_log (div_pos hp0 hq0), Real.exp_zero] at h1)
      have hinv : 1 + Real.exp (-β * m) = 1 / q := by
        dsimp [p_m] at hp_eq; rw [div_eq_iff hden1.ne'] at hp_eq; rw [eq_div_iff hq0.ne']; linarith
      have hexp_eq : Real.exp (-β * m) = Real.exp (-(β * m_star)) := by
        rw [hβm_star, Real.exp_neg, Real.exp_log (div_pos hq0 h1q), inv_div]
        linarith [show (1 - q) / q = 1 / q - 1 by field_simp [hq0.ne']]
      exact hm_ne (mul_left_cancel₀ hβ.ne' (by linarith [Real.exp_injective hexp_eq]))
    have hlt1 : 1 + Real.log (p_m / q) < p_m / q := by
      have h := one_add_lt_exp_of_ne_zero_0p10 hlog_ne; rwa [Real.exp_log (div_pos hp0 hq0)] at h
    have hle2 : 1 + Real.log ((1 - p_m) / (1 - q)) ≤ (1 - p_m) / (1 - q) := by
      have h := Real.add_one_le_exp (Real.log ((1 - p_m) / (1 - q))); rw [Real.exp_log (div_pos h1p0 h1q)] at h; linarith
    have hm1 := mul_lt_mul_of_pos_left hlt1 hq0; have hm2 := mul_le_mul_of_nonneg_left hle2 h1q.le
    rw [mul_div_cancel₀ _ hq0.ne', Real.log_div hp0.ne' hq0.ne'] at hm1
    rw [mul_div_cancel₀ _ h1q.ne', Real.log_div h1p0.ne' h1q.ne'] at hm2
    unfold polyDpoLoss; rw [hdpo_star1, hdpo_star2, hdpo_m1, hdpo_m2]; linarith
/-! ### Section 4: Theorem 3 — `K`-Way InfoNCE / CLIP Contrastive Bregman Loss -/
private lemma infoNCE_bregman_id {K : Type*} [Fintype K] [DecidableEq K] (τ : ℝ) (k₀ : K) (s u : K → ℝ) :
    (∀ k : K, 0 ≤ infoNCEProb τ s k) ∧ (∑ k : K, infoNCEProb τ s k = 1) ∧
    infoNCELoss τ k₀ (s + u) - infoNCELoss τ k₀ s - dotProduct (infoNCEGrad τ k₀ s) u =
      weightedLSE (infoNCEProb τ s) (fun k => u k / τ) - ∑ k : K, infoNCEProb τ s k * (u k / τ) := by
  have hS : 0 < ∑ j : K, Real.exp (s j / τ) := Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨k₀, Finset.mem_univ k₀⟩
  have hS' : 0 < ∑ j : K, Real.exp ((s + u) j / τ) := Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨k₀, Finset.mem_univ k₀⟩
  refine ⟨fun k => div_nonneg (Real.exp_pos _).le hS.le,
    by unfold infoNCEProb; rw [← Finset.sum_div]; exact div_self hS.ne', ?_⟩
  unfold infoNCELoss weightedLSE infoNCEGrad dotProduct
  have hrat : ∑ k : K, infoNCEProb τ s k * Real.exp (u k / τ) =
      (∑ k : K, Real.exp ((s + u) k / τ)) / (∑ j : K, Real.exp (s j / τ)) := by
    unfold infoNCEProb; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_mul_eq_mul_div, ← Real.exp_add]; simp only [Pi.add_apply]; congr 2; ring
  have hlin : (∑ k : K, (1 / τ) * (infoNCEProb τ s k - if k = k₀ then 1 else 0) * u k) =
      (∑ k : K, infoNCEProb τ s k * (u k / τ)) - u k₀ / τ := by
    rw [show (∑ k : K, (1 / τ) * (infoNCEProb τ s k - if k = k₀ then 1 else 0) * u k) =
      ∑ k : K, (infoNCEProb τ s k * (u k / τ) - if k = k₀ then u k / τ else 0) from
        Finset.sum_congr rfl fun k _ => by split_ifs <;> ring]
    simp [Finset.sum_sub_distrib]
  rw [hrat, Real.log_div hS'.ne' hS.ne', hlin]; simp only [Pi.add_apply]; rw [add_div]; ring
def infoNCEBregmanMarginLoss {K : Type*} [Fintype K] [DecidableEq K] (τ : ℝ) (hτ : 0 < τ) (k₀ : K) : BregmanMarginLoss K where
  loss := infoNCELoss τ k₀; grad := infoNCEGrad τ k₀; L_smooth := 2 / τ ^ 2; hL_pos := by positivity
  loss_nonneg s := by
    unfold infoNCELoss
    have hlog := Real.log_le_log (Real.exp_pos (s k₀ / τ))
      (Finset.single_le_sum (fun k _ => (Real.exp_pos (s k / τ)).le) (Finset.mem_univ k₀))
    rw [Real.log_exp] at hlog; linarith
  bregman_nonneg s u := by
    obtain ⟨hp_nn, hp_sum, hid⟩ := infoNCE_bregman_id τ k₀ s u; rw [hid]; exact lse_bregman_nonneg_0p10 hp_nn hp_sum _
  bregman_quad_upper s u := by
    have : Nonempty K := ⟨k₀⟩
    obtain ⟨hp_nn, hp_sum, hid⟩ := infoNCE_bregman_id τ k₀ s u
    rw [hid]; refine (lse_quad_upper_0p10 hp_nn hp_sum (fun k => u k / τ)).trans_eq ?_
    unfold dotProduct; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
      rw [show (2 / τ ^ 2) / 2 = 1 / τ ^ 2 by ring, div_pow, sq]; ring
/-- **Theorem 3 (`infoNCE_contrastive_is_bregman_margin_loss`)**: `K`-way InfoNCE/CLIP limit-purged Bregman & margin-attenuation law. -/
theorem infoNCE_contrastive_is_bregman_margin_loss {K : Type*} [Fintype K] [DecidableEq K]
    {τ : ℝ} (hτ : 0 < τ) (k₀ : K) :
    (infoNCEBregmanMarginLoss τ hτ k₀).L_smooth = 2 / τ ^ 2 ∧
    (∀ (s : K → ℝ) {M : ℝ}, (∀ k : K, k ≠ k₀ → M ≤ s k₀ - s k) →
      |infoNCEGrad τ k₀ s k₀| ≤ ((1 / τ) * ((Fintype.card K : ℝ) - 1)) * Real.exp (-M / τ) ∧
      dotProduct (infoNCEGrad τ k₀ s) (infoNCEGrad τ k₀ s) ≤
        (2 / τ ^ 2) * ((Fintype.card K : ℝ) - 1) ^ 2 * Real.exp (-2 * M / τ)) := by
  refine ⟨rfl, fun s {M} hM => ?_⟩
  let S_neg : Finset K := Finset.univ.erase k₀
  have hS : 0 < ∑ j : K, Real.exp (s j / τ) := Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨k₀, Finset.mem_univ k₀⟩
  have hsplit := (Finset.add_sum_erase Finset.univ (fun j : K => Real.exp (s j / τ)) (Finset.mem_univ k₀)).symm
  have hcard : (S_neg.card : ℝ) = (Fintype.card K : ℝ) - 1 := by
    dsimp [S_neg]; rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨k₀⟩), Nat.cast_one]
  have hneg_ub : ∑ k ∈ S_neg, Real.exp (s k / τ) ≤
      ((Fintype.card K : ℝ) - 1) * (Real.exp (s k₀ / τ) * Real.exp (-M / τ)) := by
    refine (Finset.sum_le_sum fun k hk => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hdiv := (div_le_div_iff_of_pos_right hτ).mpr (by linarith [hM k (Finset.ne_of_mem_erase hk)] : s k ≤ s k₀ - M)
    linarith [show (s k₀ - M) / τ = s k₀ / τ + -M / τ by ring]
  have h1p : 1 - infoNCEProb τ s k₀ = (∑ k ∈ S_neg, Real.exp (s k / τ)) / (∑ j : K, Real.exp (s j / τ)) := by unfold infoNCEProb; rw [one_sub_div hS.ne', hsplit]; ring
  have h1p_nn : 0 ≤ 1 - infoNCEProb τ s k₀ := by rw [h1p]; exact div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hS.le
  have h1p_ub : 1 - infoNCEProb τ s k₀ ≤ ((Fintype.card K : ℝ) - 1) * Real.exp (-M / τ) := by
    rw [h1p]
    have hden_ge : Real.exp (s k₀ / τ) ≤ ∑ j : K, Real.exp (s j / τ) := by
      rw [hsplit]; linarith [Finset.sum_nonneg fun k (_ : k ∈ S_neg) => (Real.exp_pos (s k / τ)).le]
    exact (div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      (Real.exp_pos _) hden_ge).trans ((div_le_div_of_nonneg_right hneg_ub
        (Real.exp_pos _).le).trans_eq (by field_simp [(Real.exp_pos (s k₀ / τ)).ne']))
  have habs_k0 : |infoNCEGrad τ k₀ s k₀| = (1 / τ) * (1 - infoNCEProb τ s k₀) := by
    unfold infoNCEGrad; simp only [↓reduceIte, abs_mul, abs_of_pos (one_div_pos.mpr hτ)]
    rw [show |infoNCEProb τ s k₀ - 1| = |-(1 - infoNCEProb τ s k₀)| by ring_nf, abs_neg, abs_of_nonneg h1p_nn]
  refine ⟨by rw [habs_k0]; exact (mul_le_mul_of_nonneg_left h1p_ub (by positivity)).trans_eq (by ring), ?_⟩
  obtain ⟨hp_nn, hp_sum, _⟩ := infoNCE_bregman_id τ k₀ s 0
  have herase_p : ∑ k ∈ S_neg, infoNCEProb τ s k = 1 - infoNCEProb τ s k₀ := by linarith [Finset.add_sum_erase Finset.univ (infoNCEProb τ s) (Finset.mem_univ k₀)]
  have hnorm_res : ∑ k : K, (infoNCEProb τ s k - if k = k₀ then 1 else 0) ^ 2 ≤ 2 * (1 - infoNCEProb τ s k₀) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun k : K => (infoNCEProb τ s k - if k = k₀ then 1 else 0) ^ 2) (Finset.mem_univ k₀)]
    have hhead : (infoNCEProb τ s k₀ - if k₀ = k₀ then (1 : ℝ) else 0) ^ 2 = (1 - infoNCEProb τ s k₀) ^ 2 := by simp; ring
    have htail : ∑ k ∈ S_neg, (infoNCEProb τ s k - if k = k₀ then (1 : ℝ) else 0) ^ 2 ≤ (1 - infoNCEProb τ s k₀) ^ 2 := by
      refine (Finset.sum_le_sum fun k hk => ?_).trans_eq (by rw [← Finset.mul_sum, herase_p, sq])
      simp only [Finset.ne_of_mem_erase hk, ↓reduceIte, sub_zero]
      have hle : infoNCEProb τ s k ≤ 1 - infoNCEProb τ s k₀ := by
        rw [← herase_p]; exact Finset.single_le_sum (fun j _ => hp_nn j) hk
      nlinarith [hp_nn k]
    dsimp [S_neg] at htail; linarith
  have hgrad_sq : dotProduct (infoNCEGrad τ k₀ s) (infoNCEGrad τ k₀ s) =
      (1 / τ ^ 2) * ∑ k : K, (infoNCEProb τ s k - if k = k₀ then 1 else 0) ^ 2 := by
    unfold dotProduct infoNCEGrad; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hexp2 : (Real.exp (-M / τ)) ^ 2 = Real.exp (-2 * M / τ) := by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hgrad_sq]; refine (mul_le_mul_of_nonneg_left hnorm_res (by positivity)).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1p_nn h1p_ub 2) (by norm_num)) (by positivity)).trans_eq (by rw [mul_pow, hexp2]; ring))
/-! ### Section 5: Theorem 4 — MSE Structural Violation of Monotone Margin Self-Attenuation -/
/-- **Theorem 4 (`mse_fails_monotone_margin_attenuation_witness`)**: MSE reverse-pull and unbounded gradient blow-up for `M > 1`. -/
theorem mse_fails_monotone_margin_attenuation_witness :
    (∀ M : ℝ, 1 < M → mseGrad M = M - 1 ∧ 0 < mseGrad M ∧ -mseGrad M < 0) ∧
    (∀ B_cap : ℝ, 0 < B_cap → ∃ M : ℝ, 1 < M ∧ B_cap < |mseGrad M|) := by
  refine ⟨fun M hM => ⟨rfl, by unfold mseGrad; linarith, by unfold mseGrad; linarith⟩,
    fun B_cap hB => ⟨B_cap + 2, by linarith, ?_⟩⟩
  unfold mseGrad; rw [abs_of_pos (by linarith : 0 < B_cap + 2 - 1)]; linarith
end
end Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
end
