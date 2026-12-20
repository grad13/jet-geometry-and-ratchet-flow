module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.ElementaryExpBounds
public import Paper.Library.CoherentFitting.RatchetEnclosure.PopulationMomentClosure

/-!
# `BoundedDispersionHoeffding` — Cor. 16.9 Sub-Lemmas

Elementary, calculus-free, measure-free companion to `PopulationMomentClosure`:
1. `centered_fourth_moment_le_sixteen_mul`: `E[‖x - μ_y‖⁴] ≤ 16 * E[‖x‖⁴]`.
2. `hoeffding_bounded_dispersion_tail`: two-point chord / Hoeffding concentration
   `P(empAvg Z - μ_2 > ε) ≤ exp(-2 N ε² / B²)` for `0 ≤ Z x ≤ B` on `prodWeightExpectation`.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.BoundedDispersionHoeffding

open scoped BigOperators Classical
open Real (exp)
open Paper.Library.Common.ElementaryExpBounds (bernoulli_exp_le_exp_eighth_sq)
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.RatchetEnclosure.PopulationMomentClosure
  (LinearExpectation prodWeightExpectation prodWeightExpectation_iid_laws empAvg
   var_le_of_second_moment_bound vecNormSq_nn vecNorm_sq exp_mul_le_convex_comb)

noncomputable section
set_option autoImplicit false

/-- **Centered 4th-Moment Inequality**: `E[‖x - μ_y‖⁴] ≤ 16 * E[‖x‖⁴]` (pure algebra). -/
theorem centered_fourth_moment_le_sixteen_mul {Ω : Type*} (E : LinearExpectation Ω) {d : ℕ}
    (x : Ω → Fin d → ℝ) (μ_y : Fin d → ℝ)
    (hmean : ∀ j, E.exp (fun ω => x ω j) = μ_y j)
    (hadm_xj : ∀ j, E.adm (fun ω => x ω j))
    (hadm_xj2 : ∀ j, E.adm (fun ω => (x ω j) ^ 2))
    (hadm_x4 : E.adm (fun ω => vecNormSq (x ω) ^ 2))
    (hadm_xc4 : E.adm (fun ω => vecNormSq (fun j => x ω j - μ_y j) ^ 2)) :
    E.exp (fun ω => vecNorm (fun j => x ω j - μ_y j) ^ 4) ≤
      16 * E.exp (fun ω => vecNorm (x ω) ^ 4) := by
  have h4 : ∀ v : Fin d → ℝ, vecNorm v ^ 4 = vecNormSq v ^ 2 := fun v => by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, vecNorm_sq]
  have hj : ∀ {Y : Ω → ℝ} {m}, E.adm Y → E.adm (fun ω => Y ω ^ 2) → E.exp Y = m →
      m ^ 2 ≤ E.exp (fun ω => Y ω ^ 2) := fun hY hY2 hm => by
    obtain ⟨ha, he⟩ := var_le_of_second_moment_bound E hY (by simpa [sq] using hY2) hm le_rfl
    simp_rw [← sq] at he
    linarith [E.exp_nonneg ha fun _ => sq_nonneg _]
  obtain ⟨xa, xe⟩ := E.adm_exp_sum Finset.univ (fun j ω => (x ω j) ^ 2) fun j _ => hadm_xj2 j
  have hμ2 := (Finset.sum_le_sum fun j _ =>
    hj (hadm_xj j) (hadm_xj2 j) (hmean j)).trans_eq xe.symm
  have hμ4 := (pow_le_pow_left₀ (vecNormSq_nn μ_y) hμ2 2).trans (hj xa hadm_x4 rfl)
  have hm := E.exp_mono hadm_xc4
    (E.adm_add (E.adm_smul 8 hadm_x4) (E.adm_const (8 * vecNormSq μ_y ^ 2))) fun ω => by
      have h2 : vecNormSq (fun j => x ω j - μ_y j) ≤ 2 * vecNormSq (x ω) + 2 * vecNormSq μ_y := by
        unfold vecNormSq
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (x ω j + μ_y j)]
      nlinarith [pow_le_pow_left₀ (vecNormSq_nn _) h2 2, sq_nonneg (vecNormSq (x ω) - vecNormSq μ_y)]
  rw [E.exp_add (E.adm_smul 8 hadm_x4) (E.adm_const _), E.exp_smul 8 hadm_x4, E.exp_const] at hm
  simp_rw [h4]
  change vecNormSq μ_y ^ 2 ≤ E.exp (fun ω => vecNormSq (x ω) ^ 2) at hμ4
  linarith

/-- **Hoeffding Bounded-Dispersion Tail**: for `0 ≤ Z x ≤ B` (`B > 0`), `ε > 0`,
`P(empAvg Z - μ_2 > ε) ≤ exp(-2 N ε² / B²)` on `prodWeightExpectation`. -/
theorem hoeffding_bounded_dispersion_tail {X : Type*} [Fintype X] {N : ℕ} (hN : 0 < N)
    (w_law : X → ℝ) (hw_nn : ∀ x, 0 ≤ w_law x) (hw_sum : ∑ x, w_law x = 1) (Z : X → ℝ) {B ε : ℝ}
    (hB_pos : 0 < B) (hε_pos : 0 < ε) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ B) :
    let E := prodWeightExpectation (N := N) w_law hw_nn hw_sum
    let μ_2 := ∑ x, w_law x * Z x
    E.prob (fun ω => ε < empAvg (fun i ω' => Z (ω' i)) ω - μ_2) ≤
      exp (-2 * (N : ℝ) * ε ^ 2 / B ^ 2) := by
  intro E μ_2
  set lam := 4 * ε / B ^ 2
  set h := lam * B
  set p := μ_2 / B
  have hlp : 0 < lam := by positivity
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp0 : 0 ≤ p := div_nonneg (Finset.sum_nonneg fun x _ =>
    mul_nonneg (hw_nn x) (hZ_nn x)) hB_pos.le
  have hp1 : p ≤ 1 := (div_le_one hB_pos).mpr ((Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hZ_le x) (hw_nn x)).trans_eq
      (by rw [← Finset.sum_mul, hw_sum, one_mul]))
  have hiid := prodWeightExpectation_iid_laws (N := N) w_law hw_nn hw_sum
    (fun x => exp (lam * (Z x - μ_2)))
  have h1 : ∑ x, w_law x * exp (lam * (Z x - μ_2)) ≤ exp (lam ^ 2 * B ^ 2 / 8) := by
    have hsZ : ∑ x, w_law x * (Z x / B) = p := by
      dsimp [p, μ_2]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hpt : ∀ x, w_law x * exp (lam * (Z x - μ_2)) ≤
        exp (-p * h) * (w_law x * (1 - Z x / B) + w_law x * (Z x / B) * exp h) := fun x => by
      have hv := exp_mul_le_convex_comb (s := h) (div_nonneg (hZ_nn x) hB_pos.le)
        ((div_le_one hB_pos).mpr (hZ_le x))
      rw [show (Z x / B) * h = lam * Z x by dsimp [h]; field_simp [hB_pos.ne']] at hv
      have heq : exp (lam * (Z x - μ_2)) = exp (-p * h) * exp (lam * Z x) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [p, h]
        field_simp [hB_pos.ne']
        ring
      have hmul := mul_le_mul_of_nonneg_left
        (heq.le.trans (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)) (hw_nn x)
      exact hmul.trans_eq (by ring)
    have hsum : ∑ x, w_law x * exp (lam * (Z x - μ_2)) ≤
        exp (-p * h) * ((1 - p) + p * exp h) := by
      refine (Finset.sum_le_sum fun x _ => hpt x).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hsZ]
      have h1p : ∑ x, w_law x * (1 - Z x / B) = 1 - p := by
        have hrw : ∑ x, w_law x * (1 - Z x / B) =
            ∑ x, w_law x - ∑ x, w_law x * (Z x / B) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hrw, hw_sum, hsZ]
      rw [h1p]
    have hch_eq : exp (-p * h) * ((1 - p) + p * exp h) =
        (1 - p) * exp (-p * h) + p * exp ((1 - p) * h) := by
      rw [mul_add, mul_comm (exp (-p * h)) (1 - p), mul_left_comm (exp (-p * h)) p,
        ← Real.exp_add, show -p * h + h = (1 - p) * h by ring]
    have hpow : h ^ 2 / 8 = lam ^ 2 * B ^ 2 / 8 := by dsimp [h]; ring
    exact (hsum.trans_eq hch_eq).trans
      ((bernoulli_exp_le_exp_eighth_sq (h := h) hp0 hp1 (mul_pos hlp hB_pos).le).trans_eq
        (congrArg exp hpow))
  have hpr : E.exp (fun ω => ∏ i : Fin N, exp (lam * (Z (ω i) - μ_2))) ≤
      exp ((N : ℝ) * (lam ^ 2 * B ^ 2 / 8)) := by
    rw [(prodWeightExpectation_iid_laws (N := N) w_law hw_nn hw_sum (fun x => Z x - μ_2)).2.2 lam]
    exact (Finset.prod_le_prod₀ (fun _ _ => E.exp_nonneg trivial fun _ => (Real.exp_pos _).le)
      fun i _ => (hiid.1 i).le.trans h1).trans_eq
      (by rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul])
  set c_sh := exp (-lam * (N : ℝ) * ε)
  have hpb := E.prob_le_exp_of_ind (fun ω => ε < empAvg (fun i ω' => Z (ω' i)) ω - μ_2)
    (f := fun ω => c_sh * ∏ i : Fin N, exp (lam * (Z (ω i) - μ_2))) trivial
    (fun _ => mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
    fun ω hω => by
      have hm := mul_lt_mul_of_pos_left hω hNp
      unfold empAvg at hm
      rw [mul_sub, ← mul_assoc, mul_one_div_cancel hNp.ne', one_mul] at hm
      rw [show c_sh * ∏ i : Fin N, exp (lam * (Z (ω i) - μ_2)) =
          exp (lam * ((∑ i : Fin N, Z (ω i)) - (N : ℝ) * μ_2 - (N : ℝ) * ε)) by
        dsimp [c_sh]
        rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        congr 1
        ring]
      exact Real.one_le_exp (mul_nonneg hlp.le (by linarith))
  rw [E.exp_smul c_sh trivial] at hpb
  exact hpb.trans ((mul_le_mul_of_nonneg_left hpr (Real.exp_pos _).le).trans_eq
    (by dsimp [c_sh, lam]; rw [← Real.exp_add]; congr 1; field_simp [hB_pos.ne']; ring))

end
end Paper.Library.CoherentFitting.RatchetEnclosure.BoundedDispersionHoeffding
