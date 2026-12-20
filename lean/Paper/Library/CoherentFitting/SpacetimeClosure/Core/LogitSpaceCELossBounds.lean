module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.ElementaryExpBounds
public import Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-!
# SpacetimeClosure.Core: Logit-Space Inner Product & CE Quadratic Upper Bounds
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
open scoped BigOperators RealInnerProductSpace
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Base-Space Softmax Residual Positivity & Bounds -/
lemma baseInner_comm {N C : ℕ} (A B : LogitSpace N C) : baseInner A B = baseInner B A :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
lemma baseNormSq_nonneg {N C : ℕ} (A : LogitSpace N C) : 0 ≤ baseNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma baseNorm_nonneg {N C : ℕ} (A : LogitSpace N C) : 0 ≤ baseNorm A := Real.sqrt_nonneg _
lemma sq_baseNorm {N C : ℕ} (A : LogitSpace N C) : (baseNorm A) ^ 2 = baseNormSq A :=
  Real.sq_sqrt (baseNormSq_nonneg A)
lemma baseInner_add_right {N C : ℕ} (A B D : LogitSpace N C) :
    baseInner A (B + D) = baseInner A B + baseInner A D := by
  unfold baseInner; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma baseInner_smul_right {N C : ℕ} (A B : LogitSpace N C) (s : ℝ) :
    baseInner A (s • B) = s * baseInner A B := by
  unfold baseInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
/-- Frobenius Cauchy–Schwarz inequality on `LogitSpace N C`. -/
lemma abs_baseInner_le {N C : ℕ} (A B : LogitSpace N C) : |baseInner A B| ≤ baseNorm A * baseNorm B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin C))
    (fun q => A q.1 q.2) (fun q => B q.1 q.2)
  have hcs' : |baseInner A B| ^ 2 ≤ baseNormSq A * baseNormSq B := by
    rw [sq_abs]; simpa only [baseInner, baseNormSq, Fintype.sum_prod_type] using hcs
  unfold baseNorm; rw [← Real.sqrt_mul (baseNormSq_nonneg A)]
  exact Real.le_sqrt_of_sq_le hcs'
lemma logitProb_pos {N C : ℕ} (hC : 1 ≤ C) (f : LogitSpace N C) (i : Fin N) (c : Fin C) :
    0 < logitProb f i c :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
lemma logitProb_sum_one {N C : ℕ} (hC : 1 ≤ C) (f : LogitSpace N C) (i : Fin N) :
    ∑ c : Fin C, logitProb f i c = 1 := by
  have hS := Finset.sum_pos (fun k _ => Real.exp_pos (f i k)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  unfold logitProb; rw [← Finset.sum_div]; exact div_self hS.ne'
/-- Per-sample residual bounds `C/(C-1) (1 - p_{i,y_i})² ≤ ∑_c (p_{i,c} - 1_{c=y_i})² ≤ 2(1 - p_{i,y_i})² ≤ 2`. -/
theorem per_sample_residual_sq_bounds {N C : ℕ} (hC : 2 ≤ C) (p : LogitSpace N C)
    (y : Fin N → Fin C) (i : Fin N) (hp_nn : ∀ c : Fin C, 0 ≤ p i c) (hp_sum : ∑ c : Fin C, p i c = 1) :
    ((C : ℝ) / ((C : ℝ) - 1)) * (1 - p i (y i)) ^ 2 ≤
        ∑ c : Fin C, (p i c - if c = y i then (1 : ℝ) else 0) ^ 2 ∧
      ∑ c : Fin C, (p i c - if c = y i then (1 : ℝ) else 0) ^ 2 ≤ 2 * (1 - p i (y i)) ^ 2 ∧
      2 * (1 - p i (y i)) ^ 2 ≤ 2 := by
  let S : Finset (Fin C) := Finset.univ.erase (y i)
  have herase_p : ∑ c ∈ S, p i c = 1 - p i (y i) := by
    linarith [Finset.add_sum_erase Finset.univ (p i) (Finset.mem_univ (y i))]
  have hq_nn : 0 ≤ 1 - p i (y i) := by rw [← herase_p]; exact Finset.sum_nonneg fun c _ => hp_nn c
  have hdecomp : ∑ c : Fin C, (p i c - if c = y i then (1 : ℝ) else 0) ^ 2 =
      (1 - p i (y i)) ^ 2 + ∑ c ∈ S, (p i c) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun c => (p i c - if c = y i then (1 : ℝ) else 0) ^ 2) (Finset.mem_univ (y i))]
    have hhead : (p i (y i) - if y i = y i then (1 : ℝ) else 0) ^ 2 = (1 - p i (y i)) ^ 2 := by simp; ring
    rw [hhead]; congr 1
    exact Finset.sum_congr rfl fun c hc => by simp [Finset.ne_of_mem_erase hc]
  have hC1_pos : (0 : ℝ) < (C : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ C by exact_mod_cast hC]
  have hcard : (S.card : ℝ) = (C : ℝ) - 1 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem (Finset.mem_univ (y i)), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ C), Nat.cast_one]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (p i)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, herase_p, hcard] at hcs
  have hdiv : (1 - p i (y i)) ^ 2 / ((C : ℝ) - 1) ≤ ∑ c ∈ S, (p i c) ^ 2 := (div_le_iff₀ hC1_pos).mpr (by linarith)
  have hub : ∑ c ∈ S, (p i c) ^ 2 ≤ (1 - p i (y i)) ^ 2 :=
    (Finset.sum_le_sum fun c hc => show (p i c) ^ 2 ≤ (1 - p i (y i)) * p i c by
      have hle : p i c ≤ 1 - p i (y i) := by rw [← herase_p]; exact Finset.single_le_sum (fun k _ => hp_nn k) hc
      nlinarith [hp_nn c]).trans_eq (by rw [← Finset.mul_sum, herase_p, sq])
  rw [hdecomp]; exact ⟨by linarith [show ((C : ℝ) / ((C : ℝ) - 1)) * (1 - p i (y i)) ^ 2 =
    (1 - p i (y i)) ^ 2 + (1 - p i (y i)) ^ 2 / ((C : ℝ) - 1) by field_simp [hC1_pos.ne']; ring],
    by linarith, by nlinarith [hp_nn (y i)]⟩
private lemma baseResidual_normSq_eq {N C : ℕ} (p : LogitSpace N C) (y : Fin N → Fin C) :
    baseNormSq (baseResidual p y) =
      (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ c : Fin C, (p i c - if c = y i then (1 : ℝ) else 0) ^ 2 := by
  unfold baseNormSq baseResidual; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma baseResidual_normSq_le_two_div {N C : ℕ} (hN : 1 ≤ N) (hC : 2 ≤ C) (p : LogitSpace N C)
    (y : Fin N → Fin C) (hp_nn : ∀ i c, 0 ≤ p i c) (hp_sum : ∀ i, ∑ c : Fin C, p i c = 1) :
    baseNormSq (baseResidual p y) ≤ 2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [baseResidual_normSq_eq]
  have hub : (∑ i : Fin N, ∑ c : Fin C, (p i c - if c = y i then (1 : ℝ) else 0) ^ 2) ≤ (N : ℝ) * 2 :=
    (Finset.sum_le_sum fun i _ => (per_sample_residual_sq_bounds hC p y i (hp_nn i) (hp_sum i)).2.1.trans
      (per_sample_residual_sq_bounds hC p y i (hp_nn i) (hp_sum i)).2.2).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_left hub (by positivity)).trans_eq (by field_simp [hN_pos.ne'])
/-- Global neuron-free Frobenius residual floor `‖R‖_F² ≥ C / (N²(C-1)) (1 - exp(-ε_goal))² > 0`
and upper bound `‖R‖_F² ≤ 2 / N` whenever empirical CE loss is at least `ε_goal > 0`. -/
theorem base_residual_frobenius_floor_of_loss_gt {N C : ℕ} (hN : 1 ≤ N) (hC : 2 ≤ C)
    (p : LogitSpace N C) (y : Fin N → Fin C) {ε_goal : ℝ}
    (hp_pos : ∀ i c, 0 < p i c) (hp_sum : ∀ i, ∑ c : Fin C, p i c = 1)
    (hε : 0 < ε_goal) (hloss : ε_goal ≤ empiricalCELossFromProb p y) :
    let R := baseResidual p y
    (∃ i_star : Fin N, ε_goal ≤ -Real.log (p i_star (y i_star)) ∧
      1 - Real.exp (-ε_goal) ≤ 1 - p i_star (y i_star)) ∧
    0 < ((C : ℝ) / ((N : ℝ) ^ 2 * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2 ∧
    ((C : ℝ) / ((N : ℝ) ^ 2 * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2 ≤ baseNormSq R ∧
    baseNormSq R ≤ 2 / (N : ℝ) := by
  dsimp only; have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hex : ∃ i_star : Fin N, ε_goal ≤ -Real.log (p i_star (y i_star)) := by
    by_contra hnot; push Not at hnot
    have hlt := Finset.sum_lt_sum_of_nonempty (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin N)).Nonempty) fun i _ => hnot i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    unfold empiricalCELossFromProb at hloss
    have hEq : (N : ℝ) * ((1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (p i (y i))) =
        ∑ i : Fin N, -Real.log (p i (y i)) := by
      rw [← mul_assoc, one_div, mul_inv_cancel₀ hN_pos.ne', one_mul]
    linarith [mul_le_mul_of_nonneg_left hloss hN_pos.le, hEq]
  obtain ⟨i_star, hi_star⟩ := hex
  have hp_le : p i_star (y i_star) ≤ Real.exp (-ε_goal) := by
    rw [← Real.exp_log (hp_pos i_star (y i_star))]; exact Real.exp_le_exp.mpr (by linarith)
  have hgap_pos : 0 < 1 - Real.exp (-ε_goal) := by
    linarith [show Real.exp (-ε_goal) < 1 by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)]
  have hC1_pos : (0 : ℝ) < (C : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ C by exact_mod_cast hC]
  have hC_pos : (0 : ℝ) < (C : ℝ) := by linarith
  have hsample := (per_sample_residual_sq_bounds hC p y i_star (fun c => (hp_pos i_star c).le) (hp_sum i_star)).1
  have hsingle : ∑ c : Fin C, (p i_star c - if c = y i_star then (1 : ℝ) else 0) ^ 2 ≤
      ∑ i : Fin N, ∑ c : Fin C, (p i c - if c = y i then (1 : ℝ) else 0) ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin N => ∑ c : Fin C, (p i c - if c = y i then (1 : ℝ) else 0) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i_star)
  have hfloor_le : ((C : ℝ) / ((N : ℝ) ^ 2 * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2 ≤
      baseNormSq (baseResidual p y) := by
    rw [baseResidual_normSq_eq]
    have h1 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgap_pos.le (by linarith) 2)
      (by positivity : 0 ≤ (C : ℝ) / ((C : ℝ) - 1))).trans (hsample.trans hsingle)
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq' (by rw [← mul_assoc, div_mul_div_comm, one_mul])
  exact ⟨⟨i_star, hi_star, by linarith⟩, by positivity, hfloor_le,
    baseResidual_normSq_le_two_div hN hC p y (fun i c => (hp_pos i c).le) hp_sum⟩
/-! ## Section 2 — Pure limit-purged Discrete Log-Sum-Exp & Softmax Quadratic Descent Step -/
/-- Weighted Log-Sum-Exp functional `log (∑_c p_c exp(u_c))`. -/
def weightedLSE {C : ℕ} (p u : Fin C → ℝ) : ℝ := Real.log (∑ c : Fin C, p c * Real.exp (u c))
/-- limit-purged Jensen / Bregman nonnegativity of Log-Sum-Exp from `1 + x ≤ exp x`. -/
theorem lse_bregman_nonneg {C : ℕ} {p : Fin C → ℝ} (hp_nn : ∀ c, 0 ≤ p c)
    (hp_sum : ∑ c : Fin C, p c = 1) (u : Fin C → ℝ) :
    0 ≤ weightedLSE p u - ∑ c : Fin C, p c * u c := by
  set ubar := ∑ c : Fin C, p c * u c
  have hid : (1 : ℝ) = ∑ c : Fin C, p c * (1 + (u c - ubar)) := by
    simp_rw [mul_add, mul_one, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hp_sum, one_mul]; ring
  have h1 : 1 ≤ ∑ c : Fin C, p c * Real.exp (u c - ubar) := hid.le.trans (Finset.sum_le_sum
    fun c _ => mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u c - ubar)]) (hp_nn c))
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ubar).le
  rw [one_mul, Finset.sum_mul, show (∑ c : Fin C, p c * Real.exp (u c - ubar) * Real.exp ubar) =
    ∑ c : Fin C, p c * Real.exp (u c) from Finset.sum_congr rfl fun c _ => by
      rw [mul_assoc, ← Real.exp_add, sub_add_cancel]] at hmul
  have hlog := Real.log_le_log (Real.exp_pos ubar) hmul
  rw [Real.log_exp] at hlog; unfold weightedLSE; linarith
private lemma exp_mul_le_convex_comb {w s : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Real.exp (w * s) ≤ (1 - w) + w * Real.exp s := by
  have h1 : 1 ≤ (1 - w) * Real.exp (-(w * s)) + w * Real.exp (s - w * s) := by
    nlinarith [show (1 - w) * (1 - w * s) + w * (1 + (s - w * s)) = 1 by ring,
      Real.add_one_le_exp (-(w * s)), Real.add_one_le_exp (s - w * s)]
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (w * s)).le
  rwa [one_mul, add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
    neg_add_cancel, sub_add_cancel, Real.exp_zero, mul_one] at hmul
/-- Zero-subdivision limit-purged sub-Gaussian moment bound `(exp x + exp (-x)) / 2 ≤ exp (x² / 2)`. -/
theorem exp_avg_le_exp_half_sq (x : ℝ) : (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) :=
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
/-- Pure limit-purged sub-Gaussian Log-Sum-Exp bound `log (∑_c p_c exp(u_c)) - ∑_c p_c u_c ≤ (u_max - u_min)² / 2`. -/
theorem lse_tilted_kl_quadratic_upper {C : ℕ} (hC : 1 ≤ C) {p u : Fin C → ℝ}
    (hp_nn : ∀ c, 0 ≤ p c) (hp_sum : ∑ c : Fin C, p c = 1)
    {u_min u_max : ℝ} (hu_min : ∀ c, u_min ≤ u c) (hu_max : ∀ c, u c ≤ u_max) :
    weightedLSE p u - ∑ c : Fin C, p c * u c ≤ (u_max - u_min) ^ 2 / 2 := by
  set L := u_max - u_min
  have hL_nn : 0 ≤ L := by dsimp [L]; linarith [hu_min ⟨0, by omega⟩, hu_max ⟨0, by omega⟩]
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · have hu_eq : ∀ c : Fin C, u c = u_min := fun c => by dsimp [L] at hL0; linarith [hu_min c, hu_max c]
    unfold weightedLSE; simp_rw [hu_eq, ← Finset.sum_mul, hp_sum, one_mul, Real.log_exp, ← hL0]; norm_num
  · let θ : Fin C → ℝ := fun c => (u c - u_min) / L
    have hθ0 : ∀ c, 0 ≤ θ c := fun c => div_nonneg (by linarith [hu_min c]) hL_pos.le
    have hθ1 : ∀ c, θ c ≤ 1 := fun c => (div_le_one hL_pos).mpr (by dsimp [L]; linarith [hu_max c])
    set θbar := ∑ c : Fin C, p c * θ c
    have hθbar0 : 0 ≤ θbar := Finset.sum_nonneg fun c _ => mul_nonneg (hp_nn c) (hθ0 c)
    have hθbar1 : θbar ≤ 1 := (Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (hθ1 c) (hp_nn c)).trans_eq (by rw [← Finset.sum_mul, hp_sum, one_mul])
    have hsum_ub : ∑ c : Fin C, p c * Real.exp (u c) ≤ Real.exp u_min * ((1 - θbar) + θbar * Real.exp L) := by
      refine (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
        (show Real.exp (u c) ≤ Real.exp u_min * ((1 - θ c) + θ c * Real.exp L) by
          rw [show u c = u_min + θ c * L by dsimp [θ]; rw [div_mul_cancel₀ _ hL_pos.ne']; ring, Real.exp_add]
          exact mul_le_mul_of_nonneg_left (exp_mul_le_convex_comb (hθ0 c) (hθ1 c))
            (Real.exp_pos u_min).le) (hp_nn c)).trans_eq ?_
      calc ∑ c : Fin C, p c * (Real.exp u_min * ((1 - θ c) + θ c * Real.exp L))
          = Real.exp u_min * ∑ c : Fin C, (p c - p c * θ c + (p c * θ c) * Real.exp L) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        _ = Real.exp u_min * ((∑ c : Fin C, p c) - (∑ c : Fin C, p c * θ c) + (∑ c : Fin C, p c * θ c) * Real.exp L) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = Real.exp u_min * ((1 - θbar) + θbar * Real.exp L) := by rw [hp_sum]
    have hmin_le : Real.exp u_min ≤ ∑ c : Fin C, p c * Real.exp (u c) :=
      (by rw [← Finset.sum_mul, hp_sum, one_mul] : Real.exp u_min = ∑ c, p c * Real.exp u_min).le.trans
        (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu_min c)) (hp_nn c))
    have hden_pos : 0 < (1 - θbar) + θbar * Real.exp L :=
      (Real.exp_pos (θbar * L)).trans_le (exp_mul_le_convex_comb hθbar0 hθbar1)
    have hlog := Real.log_le_log ((Real.exp_pos u_min).trans_le hmin_le) hsum_ub
    rw [Real.log_mul (Real.exp_pos u_min).ne' hden_pos.ne', Real.log_exp] at hlog
    have hmean_eq : ∑ c : Fin C, p c * u c = u_min + θbar * L := by
      simp_rw [show ∀ c, p c * u c = p c * u_min + (p c * θ c) * L from fun c => by
        dsimp [θ]; field_simp [hL_pos.ne']; ring, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      rfl
    unfold weightedLSE; linarith [bernoulli_cgf_le_half_sq hθbar0 hθbar1 hL_pos.le]
/-- Global limit-purged Log-Sum-Exp quadratic upper bound `log (∑_c p_c exp(u_c)) - ∑_c p_c u_c ≤ ∑_c u_c²`. -/
theorem lse_quad_upper_0p10 {C : ℕ} (hC : 1 ≤ C) {p : Fin C → ℝ}
    (hp_nn : ∀ c, 0 ≤ p c) (hp_sum : ∑ c : Fin C, p c = 1) (u : Fin C → ℝ) :
    weightedLSE p u - ∑ c : Fin C, p c * u c ≤ ∑ c : Fin C, (u c) ^ 2 := by
  have hne : (Finset.univ : Finset (Fin C)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨cmax, _, hcmax⟩ := Finset.exists_max_image Finset.univ u hne
  obtain ⟨cmin, _, hcmin⟩ := Finset.exists_min_image Finset.univ u hne
  refine (lse_tilted_kl_quadratic_upper hC hp_nn hp_sum
    (fun c => hcmin c (Finset.mem_univ c)) (fun c => hcmax c (Finset.mem_univ c))).trans ?_
  by_cases heq : cmax = cmin
  · subst heq; rw [sub_self, sq, mul_zero, zero_div]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have hpair : (u cmax) ^ 2 + (u cmin) ^ 2 ≤ ∑ c : Fin C, (u c) ^ 2 := by
      rw [show (u cmax) ^ 2 + (u cmin) ^ 2 = ∑ c ∈ ({cmax, cmin} : Finset (Fin C)), (u c) ^ 2 by
        rw [Finset.sum_pair heq]]
      exact Finset.sum_le_univ_sum_of_nonneg fun c => sq_nonneg (u c)
    nlinarith [sq_nonneg (u cmax + u cmin)]
/-- limit-purged empirical Cross-Entropy Bregman & `(1 / N)` quadratic smoothness sandwich on `LogitSpace N C`. -/
theorem empirical_ce_quad_descent_upper_0p10 {N C : ℕ} (_hN : 1 ≤ N) (hC : 1 ≤ C)
    (f f' : LogitSpace N C) (y : Fin N → Fin C) :
    let R := baseResidual (logitProb f) y
    0 ≤ empiricalCELoss f' y - empiricalCELoss f y - baseInner R (f' - f) ∧
      empiricalCELoss f' y - empiricalCELoss f y ≤
        baseInner R (f' - f) + (1 / (N : ℝ)) * baseNormSq (f' - f) := by
  dsimp only; have hneC : (Finset.univ : Finset (Fin C)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let p := logitProb f; let Δ : LogitSpace N C := f' - f
  have hsample : ∀ i : Fin N, (-Real.log (logitProb f' i (y i))) - (-Real.log (p i (y i))) -
      ∑ c : Fin C, (p i c - if c = y i then (1 : ℝ) else 0) * Δ i c =
      weightedLSE (p i) (Δ i) - ∑ c : Fin C, p i c * Δ i c := fun i => by
    have hS := Finset.sum_pos (fun k _ => Real.exp_pos (f i k)) hneC
    have hS' := Finset.sum_pos (fun k _ => Real.exp_pos (f' i k)) hneC
    have hlog : (-Real.log (logitProb f' i (y i))) - (-Real.log (p i (y i))) =
        weightedLSE (p i) (Δ i) - Δ i (y i) := by
      dsimp [p, logitProb, weightedLSE, Δ]
      rw [Real.log_div (Real.exp_pos _).ne' hS'.ne', Real.log_div (Real.exp_pos _).ne' hS.ne', Real.log_exp, Real.log_exp]
      have hrat : (∑ c : Fin C, Real.exp (f' i c)) / (∑ k : Fin C, Real.exp (f i k)) =
          ∑ c : Fin C, (Real.exp (f i c) / ∑ k : Fin C, Real.exp (f i k)) * Real.exp (f' i c - f i c) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => by rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
      rw [← hrat, Real.log_div hS'.ne' hS.ne']; ring
    have hres : ∑ c : Fin C, (p i c - if c = y i then (1 : ℝ) else 0) * Δ i c = (∑ c : Fin C, p i c * Δ i c) - Δ i (y i) := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hdiff : empiricalCELoss f' y - empiricalCELoss f y - baseInner (baseResidual p y) (f' - f) =
      (1 / (N : ℝ)) * ∑ i : Fin N, (weightedLSE (p i) (Δ i) - ∑ c : Fin C, p i c * Δ i c) := by
    unfold empiricalCELoss empiricalCELossFromProb baseInner baseResidual
    have hlin : ∑ i : Fin N, ∑ c : Fin C, (1 / (N : ℝ)) * (p i c - if c = y i then (1 : ℝ) else 0) * (f' - f) i c =
        (1 / (N : ℝ)) * ∑ i : Fin N, ∑ c : Fin C, (p i c - if c = y i then (1 : ℝ) else 0) * Δ i c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by dsimp [Δ]; ring
    rw [hlin, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact congrArg ((1 / (N : ℝ)) * ·) (Finset.sum_congr rfl fun i _ => hsample i)
  have hlb : 0 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, (weightedLSE (p i) (Δ i) - ∑ c : Fin C, p i c * Δ i c) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      lse_bregman_nonneg (fun c => (logitProb_pos hC f i c).le) (logitProb_sum_one hC f i) (Δ i))
  have hsum_le : ∑ i : Fin N, (weightedLSE (p i) (Δ i) - ∑ c : Fin C, p i c * Δ i c) ≤ baseNormSq (f' - f) := by
    unfold baseNormSq; exact Finset.sum_le_sum fun i _ =>
      lse_quad_upper_0p10 hC (fun c => (logitProb_pos hC f i c).le) (logitProb_sum_one hC f i) (Δ i)
  have hub := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  dsimp [p] at hdiff hlb hub; exact ⟨by rw [hdiff]; exact hlb, by linarith [hdiff, hub]⟩
/-! ## Section 3 — Discrete 2-Jet Pushforward, Simplicity-Bias Dichotomy & 2-Jet Metric Birth -/
section JetPushforward
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N C : ℕ}

end JetPushforward
end
end Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
end
