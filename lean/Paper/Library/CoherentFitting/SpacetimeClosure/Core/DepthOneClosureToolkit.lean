module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Paper.Library.Common.ElementaryExpBounds

/-!
# Paper.Library.CoherentFitting.SpacetimeClosure.Core.DepthOneClosureToolkit — limit-purged Depth-`L = 1` Decoupled Closure Toolkit

Standalone Mathlib-only Lean 4 (`v4.35.0`) formalization (`0 sorry`, `0 admit`, zero calculus/limits —
zero MVT, zero FTC-2, zero `GaussianIntegral`, standard 3 axioms only) of the Attack
Vector 3 Part A Tier-2 toolkit (Lemmas 1.3, 1.6, and 1.7, incorporating `exact finite-horizon discharge`
`Finset.univ.sup'` pinning):
- `amgm_cubic_nonlinear_const`: exact SOS inequality `b³ / 9 + a b² ≤ (3 / 16) (a + b)³`.
- `softmaxVec` & `softmax_fisher_quadForm_le`: softmax Fisher quadratic-form bound
  `⟨u, F_p u⟩ ≤ min(1 / 2, 2 (1 - pmax)) ‖u‖₂²`.
- `softmax_quad_rem_0p10`: limit-purged power-series quadratic remainder bound for `softmaxVec`.
- `discrete_bernoulli_cubic_comparison`: discrete Bernoulli cubic contraction comparison.
-/

namespace Paper.Library.CoherentFitting.SpacetimeClosure.DeepClosure

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Sharp Active-Neuron Cubic Constant & Softmax limit-purged Quadratic Remainder -/

/-- **Lemma 1.3 (`amgm_cubic_nonlinear_const`)**:
Exact polynomial sum-of-squares bound `b³ / 9 + a b² ≤ (3 / 16) (a + b)³` for `0 ≤ a, b`. -/
theorem amgm_cubic_nonlinear_const {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ^ 3 / 9 + a * b ^ 2 ≤ 3 / 16 * (a + b) ^ 3 := by
  have hid : 3 / 16 * (a + b) ^ 3 - (b ^ 3 / 9 + a * b ^ 2) =
      (3 * a - b) ^ 2 * (3 * a + 11 * b) / 144 := by ring
  linarith [show 0 ≤ (3 * a - b) ^ 2 * (3 * a + 11 * b) / 144 by positivity]

/-- Softmax probability vector `softmaxVec f c = exp(f_c) / ∑_k exp(f_k)`. -/
def softmaxVec {C : ℕ} (f : Fin C → ℝ) : Fin C → ℝ :=
  fun c => Real.exp (f c) / ∑ k : Fin C, Real.exp (f k)

/-- Mean minimizes probability-weighted squared deviation. -/
lemma prob_var_le_shift {C : ℕ} {p u : Fin C → ℝ} (hp_sum : ∑ c, p c = 1) (s : ℝ) :
    ∑ c, p c * (u c - ∑ k, p k * u k) ^ 2 ≤ ∑ c, p c * (u c - s) ^ 2 := by
  set pu := ∑ k : Fin C, p k * u k
  simp_rw [show ∀ c, p c * (u c - s) ^ 2 =
    p c * (u c - pu) ^ 2 + 2 * (pu - s) * (p c * u c - p c * pu) + p c * (pu - s) ^ 2
    from fun _ => by ring, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hp_sum]
  linarith [sq_nonneg (pu - s)]

/-- Universal `1/2` variance bound on the probability simplex: `Var_p(u) ≤ (1/2) ‖u‖₂²`. -/
lemma prob_var_le_half_sum_sq {C : ℕ} (hC : 0 < C) {p u : Fin C → ℝ}
    (hp_nn : ∀ c, 0 ≤ p c) (hp_sum : ∑ c, p c = 1) :
    ∑ c, p c * (u c - ∑ k, p k * u k) ^ 2 ≤ (1 / 2 : ℝ) * ∑ c, u c ^ 2 := by
  set hne : (Finset.univ : Finset (Fin C)).Nonempty := ⟨⟨0, hC⟩, Finset.mem_univ _⟩
  obtain ⟨cmax, _, hcmax⟩ := Finset.exists_max_image Finset.univ u hne
  obtain ⟨cmin, _, hcmin⟩ := Finset.exists_min_image Finset.univ u hne
  set s := (u cmax + u cmin) / 2
  have h1 : ∑ c, p c * (u c - s) ^ 2 ≤ (u cmax - u cmin) ^ 2 / 4 :=
    (Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left
      (show (u c - s) ^ 2 ≤ (u cmax - u cmin) ^ 2 / 4 by
        dsimp [s]; nlinarith [hcmax c hc, hcmin c hc]) (hp_nn c)).trans_eq
      (by rw [← Finset.sum_mul, hp_sum, one_mul])
  have h2 : (u cmax - u cmin) ^ 2 / 4 ≤ (1 / 2 : ℝ) * ∑ c, u c ^ 2 := by
    by_cases heq : cmax = cmin
    · subst heq
      rw [sub_self, sq, mul_zero, zero_div]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hpair : u cmax ^ 2 + u cmin ^ 2 ≤ ∑ c, u c ^ 2 := by
        rw [show u cmax ^ 2 + u cmin ^ 2 = ∑ c ∈ ({cmax, cmin} : Finset (Fin C)), u c ^ 2 by
          rw [Finset.sum_pair heq]]
        exact Finset.sum_le_univ_sum_of_nonneg fun c => sq_nonneg (u c)
      nlinarith [sq_nonneg (u cmax + u cmin)]
  exact (prob_var_le_shift hp_sum s).trans (h1.trans h2)

/-- Peak-probability variance bound on the probability simplex: `Var_p(u) ≤ 2 (1 - pmax) ‖u‖₂²`. -/
lemma prob_var_le_two_one_sub_pmax {C : ℕ} (hC : 0 < C) {p u : Fin C → ℝ}
    (hp_nn : ∀ c, 0 ≤ p c) (hp_sum : ∑ c, p c = 1) :
    let pmax := Finset.univ.sup' ⟨⟨0, hC⟩, Finset.mem_univ _⟩ p
    ∑ c, p c * (u c - ∑ k, p k * u k) ^ 2 ≤ 2 * (1 - pmax) * ∑ c, u c ^ 2 := by
  dsimp only
  set hne : (Finset.univ : Finset (Fin C)).Nonempty := ⟨⟨0, hC⟩, Finset.mem_univ _⟩
  set pmax := Finset.univ.sup' hne p
  obtain ⟨cs, _, hcs_eq⟩ := Finset.exists_mem_eq_sup' hne p
  have herase : ∑ c ∈ Finset.univ.erase cs, p c = 1 - pmax := by
    linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ cs)]
  have hp_le : ∀ c ∈ Finset.univ.erase cs, p c ≤ 1 - pmax := fun c hc => by
    rw [← herase]; exact Finset.single_le_sum (fun k _ => hp_nn k) hc
  have h0 : ∑ c, p c * (u c - u cs) ^ 2 = ∑ c ∈ Finset.univ.erase cs, p c * (u c - u cs) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun c => p c * (u c - u cs) ^ 2) (Finset.mem_univ cs)]
    simp
  have hstep0 : ∑ c, p c * (u c - ∑ k, p k * u k) ^ 2 ≤
      ∑ c ∈ Finset.univ.erase cs, p c * (u c - u cs) ^ 2 := by
    rw [← h0]; exact prob_var_le_shift hp_sum (u cs)
  refine hstep0.trans ((Finset.sum_le_sum fun c hc =>
    show p c * (u c - u cs) ^ 2 ≤ 2 * (1 - pmax) * u c ^ 2 + 2 * p c * u cs ^ 2 by
      nlinarith [hp_le c hc, hp_nn c, sq_nonneg (u c + u cs), sq_nonneg (u c)]).trans_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, show (∑ c ∈ Finset.univ.erase cs, 2 * p c * u cs ^ 2) =
    2 * (∑ c ∈ Finset.univ.erase cs, p c) * u cs ^ 2 by rw [Finset.mul_sum, Finset.sum_mul],
    herase, ← mul_add, add_comm,
    Finset.add_sum_erase Finset.univ (fun c => u c ^ 2) (Finset.mem_univ cs)]

private lemma exp_sub_one_sub_bounds (x : ℝ) :
    0 ≤ Real.exp x - 1 - x ∧ Real.exp x - 1 - x ≤ x ^ 2 / 2 * Real.exp |x| :=
  Paper.Library.Common.ElementaryExpBounds.exp_sub_one_sub_bounds x

private lemma sum_sq_le_sq_sum_of_nonneg {C : ℕ} {a : Fin C → ℝ} (ha : ∀ c, 0 ≤ a c) :
    ∑ c : Fin C, a c ^ 2 ≤ (∑ c : Fin C, a c) ^ 2 := by
  rw [sq (∑ c : Fin C, a c), Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun k _ => ha k) (Finset.mem_univ c)) (ha c)

private lemma l2_sub_sqrt_le_gen {d : Type*} [Fintype d] (a b : d → ℝ) :
    Real.sqrt (∑ c : d, (a c - b c) ^ 2) ≤
      Real.sqrt (∑ c : d, a c ^ 2) + Real.sqrt (∑ c : d, b c ^ 2) := by
  let ea : EuclideanSpace ℝ d := (WithLp.equiv 2 (d → ℝ)).symm a
  let eb : EuclideanSpace ℝ d := (WithLp.equiv 2 (d → ℝ)).symm b
  simpa [ea, eb, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using norm_sub_le ea eb

/-- **Lemma 1.6(3) (`softmax_quad_rem_0p10`)**:
limit-purged power-series quadratic remainder bound for `softmaxVec`. -/
theorem softmax_quad_rem_0p10 {C : ℕ} (f fbar : Fin C → ℝ) (hC : 0 < C) :
    let p := softmaxVec fbar
    let q := softmaxVec f
    let u := fun c => f c - fbar c
    let pu := ∑ k, p k * u k
    let M := Finset.univ.sup' ⟨⟨0, hC⟩, Finset.mem_univ _⟩ (fun c => |u c - pu|)
    let Csm := if M ≤ 1 then Real.exp M * Real.sqrt (1 + (1 + M) ^ 2) / 2
               else Real.exp M * (2 + M) / 2
    Real.sqrt (∑ c, (q c - p c - p c * (u c - pu)) ^ 2) ≤
      Csm * min (1 / 2 : ℝ) (2 * (1 - Finset.univ.sup' ⟨⟨0, hC⟩, Finset.mem_univ _⟩ p)) *
        ∑ c, u c ^ 2 := by
  dsimp only
  set hne : (Finset.univ : Finset (Fin C)).Nonempty := ⟨⟨0, hC⟩, Finset.mem_univ _⟩
  set p := softmaxVec fbar
  set q := softmaxVec f
  set u : Fin C → ℝ := fun c => f c - fbar c
  set pu := ∑ k, p k * u k
  set δ : Fin C → ℝ := fun c => u c - pu
  set M := Finset.univ.sup' hne (fun c => |δ c|)
  set Csm := if M ≤ 1 then Real.exp M * Real.sqrt (1 + (1 + M) ^ 2) / 2
             else Real.exp M * (2 + M) / 2
  have hS0 : 0 < ∑ k : Fin C, Real.exp (fbar k) := Finset.sum_pos (fun _ _ => Real.exp_pos _) hne
  have hp_nn : ∀ c, 0 ≤ p c := fun _ => div_nonneg (Real.exp_pos _).le hS0.le
  have hp_sum : ∑ c, p c = 1 := by
    dsimp [p, softmaxVec]; rw [← Finset.sum_div]; exact div_self hS0.ne'
  have hδ_le_M : ∀ c : Fin C, |δ c| ≤ M := fun c => Finset.le_sup' (fun k => |δ k|) (Finset.mem_univ c)
  have hM_nn : 0 ≤ M := (abs_nonneg (δ ⟨0, hC⟩)).trans (hδ_le_M ⟨0, hC⟩)
  let R : Fin C → ℝ := fun c => Real.exp (δ c) - 1 - δ c
  let Z : ℝ := ∑ k : Fin C, p k * Real.exp (δ k)
  let F : ℝ := ∑ k : Fin C, p k * δ k ^ 2
  have hF_nn : 0 ≤ F := Finset.sum_nonneg fun k _ => mul_nonneg (hp_nn k) (sq_nonneg _)
  have hR_bounds : ∀ c : Fin C, 0 ≤ R c ∧ R c ≤ (Real.exp M / 2) * δ c ^ 2 := fun c => by
    have h1 := (exp_sub_one_sub_bounds (δ c)).1
    have h2 := (exp_sub_one_sub_bounds (δ c)).2
    have hexp : Real.exp |δ c| ≤ Real.exp M := Real.exp_le_exp.mpr (hδ_le_M c)
    exact ⟨h1, h2.trans (by linarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ δ c ^ 2 / 2)])⟩
  have hpδ_zero : ∑ k : Fin C, p k * δ k = 0 := by
    dsimp [δ]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    exact sub_self pu
  have hZ_sub : Z - 1 = ∑ k : Fin C, p k * R k := by
    dsimp [Z, R]
    simp_rw [show ∀ k, p k * (Real.exp (δ k) - 1 - δ k) =
      p k * Real.exp (δ k) - p k - p k * δ k from fun _ => by ring]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp_sum, hpδ_zero, sub_zero]
  have hZ1_nn : 0 ≤ Z - 1 := by
    rw [hZ_sub]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hp_nn k) (hR_bounds k).1
  have hZ_ge : 1 ≤ Z := by linarith
  have hZ_ub : Z - 1 ≤ (Real.exp M / 2) * F := by
    rw [hZ_sub]
    refine (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hR_bounds k).2 (hp_nn k)).trans_eq ?_
    dsimp [F]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  let A : Fin C → ℝ := fun c => p c * R c
  let B : Fin C → ℝ := fun c => p c * (1 + δ c) * (Z - 1)
  have hrem_eq : ∀ c : Fin C, q c - p c - p c * δ c = (A c - B c) / Z := fun c => by
    have hZ_ne : Z ≠ 0 := by linarith
    have hfc : ∀ k : Fin C, Real.exp (f k) = Real.exp (fbar k) * Real.exp pu * Real.exp (δ k) :=
      fun k => by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [δ, u]; ring
    have hp_mul : ∀ k : Fin C, p k * ∑ i : Fin C, Real.exp (fbar i) = Real.exp (fbar k) :=
      fun k => by dsimp [p, softmaxVec]; exact div_mul_cancel₀ _ hS0.ne'
    have hsum_f : (∑ k : Fin C, Real.exp (f k)) = (∑ k, Real.exp (fbar k)) * Real.exp pu * Z := by
      simp_rw [hfc]; dsimp [Z]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := hp_mul k
      linear_combination -(Real.exp pu * Real.exp (δ k)) * hk
    have hqc : q c = p c * Real.exp (δ c) / Z := by
      dsimp [q, softmaxVec]; rw [hfc c, hsum_f]
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hS0.ne' (Real.exp_pos pu).ne') hZ_ne) hZ_ne]
      have hc := hp_mul c
      linear_combination -(Real.exp pu * Real.exp (δ c) * Z) * hc
    rw [hqc, eq_div_iff hZ_ne, sub_mul, sub_mul, div_mul_cancel₀ _ hZ_ne]
    dsimp [A, B, R]; ring
  have hA_sq : ∑ c, A c ^ 2 ≤ ((Real.exp M / 2) * F) ^ 2 := by
    refine (Finset.sum_le_sum fun c _ => pow_le_pow_left₀
      (mul_nonneg (hp_nn c) (hR_bounds c).1)
      (show A c ≤ (Real.exp M / 2) * (p c * δ c ^ 2) by
        dsimp [A]; linarith [mul_le_mul_of_nonneg_left (hR_bounds c).2 (hp_nn c)]) 2).trans ?_
    simp_rw [mul_pow (Real.exp M / 2), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_sq_le_sq_sum_of_nonneg (a := fun c => p c * δ c ^ 2)
        fun c => mul_nonneg (hp_nn c) (sq_nonneg _)) (sq_nonneg _)
  have hB_sq : ∑ c, B c ^ 2 ≤ ((1 + M) * (Real.exp M / 2) * F) ^ 2 := by
    have hpt : ∀ c, B c ^ 2 ≤ ((1 + M) * ((Real.exp M / 2) * F)) ^ 2 * p c ^ 2 := fun c => by
      have h1d : |1 + δ c| ≤ 1 + M :=
        (abs_add_le 1 (δ c)).trans (by rw [abs_one]; linarith [hδ_le_M c])
      have hBc : |B c| ≤ ((1 + M) * ((Real.exp M / 2) * F)) * p c := by
        dsimp [B]; rw [abs_mul, abs_mul, abs_of_nonneg (hp_nn c), abs_of_nonneg hZ1_nn]
        calc p c * |1 + δ c| * (Z - 1)
            ≤ p c * (1 + M) * ((Real.exp M / 2) * F) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1d (hp_nn c)) hZ_ub hZ1_nn
                (mul_nonneg (hp_nn c) (by linarith))
          _ = ((1 + M) * ((Real.exp M / 2) * F)) * p c := by ring
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hBc 2
    have h1 : ∑ c, B c ^ 2 ≤ ((1 + M) * ((Real.exp M / 2) * F)) ^ 2 * ∑ c, p c ^ 2 :=
      (Finset.sum_le_sum fun c _ => hpt c).trans_eq (Finset.mul_sum _ _ _).symm
    have hp2 : ∑ c, p c ^ 2 ≤ 1 := by simpa [hp_sum] using sum_sq_le_sq_sum_of_nonneg hp_nn
    refine h1.trans ?_
    rw [show ((1 + M) * (Real.exp M / 2) * F) ^ 2 =
      ((1 + M) * ((Real.exp M / 2) * F)) ^ 2 * 1 by ring]
    exact mul_le_mul_of_nonneg_left hp2 (sq_nonneg _)
  have hZ_drop : Real.sqrt (∑ c, (q c - p c - p c * δ c) ^ 2) ≤ Real.sqrt (∑ c, (A c - B c) ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun c _ => by
      rw [hrem_eq c, div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith : 1 ≤ Z ^ 2))
  have hstep_F : Real.sqrt (∑ c, (A c - B c) ^ 2) ≤ Csm * F := by
    by_cases hM1 : M ≤ 1
    · rw [show Csm = Real.exp M * Real.sqrt (1 + (1 + M) ^ 2) / 2 by simp [Csm, hM1],
        ← Real.sqrt_sq (by positivity : 0 ≤ Real.exp M * Real.sqrt (1 + (1 + M) ^ 2) / 2 * F)]
      refine Real.sqrt_le_sqrt ?_
      have hAB_le : ∑ c, (A c - B c) ^ 2 ≤ (∑ c, A c ^ 2) + (∑ c, B c ^ 2) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun c _ => ?_
        have hAc : 0 ≤ A c := mul_nonneg (hp_nn c) (hR_bounds c).1
        have h1dc : 0 ≤ 1 + δ c := by linarith [(abs_le.mp (hδ_le_M c)).1]
        have hBc : 0 ≤ B c := mul_nonneg (mul_nonneg (hp_nn c) h1dc) hZ1_nn
        nlinarith
      have hrhs_sq : (Real.exp M * Real.sqrt (1 + (1 + M) ^ 2) / 2 * F) ^ 2 =
          ((Real.exp M / 2) * F) ^ 2 + ((1 + M) * (Real.exp M / 2) * F) ^ 2 := by
        rw [show (Real.exp M * Real.sqrt (1 + (1 + M) ^ 2) / 2 * F) ^ 2 =
          (Real.exp M / 2 * F) ^ 2 * Real.sqrt (1 + (1 + M) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by positivity)]; ring
      linarith
    · rw [show Csm = Real.exp M * (2 + M) / 2 by simp [Csm, hM1]]
      have hAs : Real.sqrt (∑ c, A c ^ 2) ≤ (Real.exp M / 2) * F :=
        (Real.sqrt_le_sqrt hA_sq).trans_eq (Real.sqrt_sq (by positivity))
      have hBs : Real.sqrt (∑ c, B c ^ 2) ≤ (1 + M) * (Real.exp M / 2) * F :=
        (Real.sqrt_le_sqrt hB_sq).trans_eq (Real.sqrt_sq (by positivity))
      linarith [l2_sub_sqrt_le_gen A B,
        show (Real.exp M / 2) * F + (1 + M) * (Real.exp M / 2) * F = Real.exp M * (2 + M) / 2 * F by ring]
  have hCsm_nn : 0 ≤ Csm := by dsimp [Csm]; split_ifs <;> positivity
  refine hZ_drop.trans (hstep_F.trans ?_)
  rw [mul_assoc]
  have hfisher : ∑ c, p c * (u c - ∑ k, p k * u k) ^ 2 ≤
      min (1 / 2 : ℝ) (2 * (1 - Finset.univ.sup' ⟨⟨0, hC⟩, Finset.mem_univ _⟩ p)) * ∑ c, u c ^ 2 := by
    rcases le_total (1 / 2 : ℝ) (2 * (1 - Finset.univ.sup' ⟨⟨0, hC⟩, Finset.mem_univ _⟩ p)) with hmin | hmin
    · rw [min_eq_left hmin]; exact prob_var_le_half_sum_sq hC hp_nn hp_sum
    · rw [min_eq_right hmin]; exact prob_var_le_two_one_sub_pmax hC hp_nn hp_sum
  exact mul_le_mul_of_nonneg_left hfisher hCsm_nn

/-! ## Section 2 — Discrete Bernoulli Cubic Contraction Comparison -/

/-- **Lemma 1.7 (`discrete_bernoulli_cubic_comparison`)**:
Non-circular cubic comparison: if `0 < a 0`, `0 ≤ a (t + 1) ≤ (1 + α t) a t + β t (a t)³` for
`t < N`, and `1 - 2 a₀² ∑_{t < N} c_t > 0`, then `a t ≤ L_t a₀ / √(1 - 2 a₀² ∑_{s < t} c_s)`. -/
theorem discrete_bernoulli_cubic_comparison (N : ℕ) (a α β : ℕ → ℝ)
    (ha0 : 0 < a 0) (ha_nn : ∀ t ≤ N, 0 ≤ a t)
    (hα : ∀ t < N, 0 ≤ α t) (hβ : ∀ t < N, 0 ≤ β t)
    (hstep : ∀ t < N, a (t + 1) ≤ (1 + α t) * a t + β t * a t ^ 3) :
    let L : ℕ → ℝ := Nat.rec 1 (fun t rec => (1 + α t) * rec)
    let c : ℕ → ℝ := fun t => (β t / (1 + α t)) * L t ^ 2
    0 < 1 - 2 * a 0 ^ 2 * ∑ t ∈ Finset.range N, c t →
    ∀ t ≤ N, a t ≤ L t * a 0 / Real.sqrt (1 - 2 * a 0 ^ 2 * ∑ s ∈ Finset.range t, c s) := by
  intro L c hposN t ht
  have hL_pos : ∀ k ≤ N, 0 < L k := by
    intro k hk; induction k with
    | zero => exact zero_lt_one
    | succ k ih => exact mul_pos (by linarith [hα k (by omega)]) (ih (by omega))
  have hc_nn : ∀ k < N, 0 ≤ c k := fun k hk =>
    mul_nonneg (div_nonneg (hβ k hk) (by linarith [hα k hk])) (sq_nonneg _)
  let S : ℕ → ℝ := fun k => 1 - 2 * a 0 ^ 2 * ∑ s ∈ Finset.range k, c s
  have hS_pos : ∀ k ≤ N, 0 < S k := fun k hk => by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun s hs _ => hc_nn s (Finset.mem_range.mp hs))
    dsimp [S]; linarith [mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2 * a 0 ^ 2)]
  have hinv : ∀ k ≤ N, (a k / L k) ^ 2 * S k ≤ a 0 ^ 2 := by
    intro k hk; induction k with
    | zero => rw [show L 0 = 1 from rfl, show S 0 = 1 by simp [S], div_one, mul_one]
    | succ k ih =>
      have hk_lt : k < N := by omega
      have ihk := ih (by omega)
      set bk := a k / L k
      set bk1 := a (k + 1) / L (k + 1)
      have hLk := hL_pos k (by omega)
      have hLk1 := hL_pos (k + 1) hk
      have h1a : 0 < 1 + α k := by linarith [hα k hk_lt]
      have hbk1_le : bk1 ≤ bk * (1 + c k * bk ^ 2) := by
        dsimp [bk1]; rw [show L (k + 1) = (1 + α k) * L k from rfl, div_le_iff₀ (mul_pos h1a hLk)]
        have hid : bk * (1 + c k * bk ^ 2) * ((1 + α k) * L k) =
            (1 + α k) * a k + β k * a k ^ 3 := by
          dsimp [bk, c]; field_simp [h1a.ne', hLk.ne']
        linarith [hstep k hk_lt]
      have hSk := hS_pos k (by omega)
      have hSk1 := hS_pos (k + 1) hk
      set x := c k * a 0 ^ 2
      have hx_nn : 0 ≤ x := mul_nonneg (hc_nn k hk_lt) (sq_nonneg _)
      have hbk1_sq : bk1 ^ 2 * S (k + 1) ≤ (bk * (1 + c k * bk ^ 2)) ^ 2 * S (k + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (ha_nn (k + 1) hk) hLk1.le)
          hbk1_le 2) hSk1.le
      have hfac_nn : 0 ≤ (1 + c k * bk ^ 2) * S k :=
        mul_nonneg (add_nonneg zero_le_one (mul_nonneg (hc_nn k hk_lt) (sq_nonneg _))) hSk.le
      have hfactor : (1 + c k * bk ^ 2) * S k ≤ S k + x := by
        dsimp [x]; linarith [mul_le_mul_of_nonneg_left ihk (hc_nn k hk_lt)]
      have hmul_S3 : S k ^ 3 * ((bk * (1 + c k * bk ^ 2)) ^ 2 * S (k + 1)) ≤ S k ^ 3 * a 0 ^ 2 := by
        calc S k ^ 3 * ((bk * (1 + c k * bk ^ 2)) ^ 2 * S (k + 1))
            = (bk ^ 2 * S k) * ((1 + c k * bk ^ 2) * S k) ^ 2 * S (k + 1) := by ring
          _ ≤ a 0 ^ 2 * (S k + x) ^ 2 * S (k + 1) := mul_le_mul_of_nonneg_right
              (mul_le_mul ihk (pow_le_pow_left₀ hfac_nn hfactor 2)
                (sq_nonneg _) (sq_nonneg _)) hSk1.le
          _ = a 0 ^ 2 * ((S k + x) ^ 2 * (S k - 2 * x)) := by
              rw [show S (k + 1) = S k - 2 * x by dsimp [S, x]; rw [Finset.sum_range_succ]; ring]; ring
          _ ≤ a 0 ^ 2 * S k ^ 3 := mul_le_mul_of_nonneg_left
              (by nlinarith [show S k ^ 3 - (S k + x) ^ 2 * (S k - 2 * x) =
                3 * S k * x ^ 2 + 2 * x ^ 3 by ring]) (sq_nonneg _)
          _ = S k ^ 3 * a 0 ^ 2 := mul_comm _ _
      exact le_of_mul_le_mul_left
        ((mul_le_mul_of_nonneg_left hbk1_sq (pow_pos hSk 3).le).trans hmul_S3) (pow_pos hSk 3)
  have hSt := hS_pos t ht
  have hLt := hL_pos t ht
  have hsq : (a t / L t) ^ 2 ≤ (a 0 / Real.sqrt (S t)) ^ 2 := by
    rw [div_pow (a 0), Real.sq_sqrt hSt.le, le_div_iff₀ hSt]; exact hinv t ht
  have habs_le : a t / L t ≤ a 0 / Real.sqrt (S t) :=
    (Real.sqrt_sq (div_nonneg (ha_nn t ht) hLt.le)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (div_nonneg ha0.le (Real.sqrt_nonneg _))))
  rw [div_le_iff₀ hLt] at habs_le
  linarith [show a 0 / Real.sqrt (S t) * L t = L t * a 0 / Real.sqrt (S t) by ring]

end
end
end Paper.Library.CoherentFitting.SpacetimeClosure.DeepClosure
