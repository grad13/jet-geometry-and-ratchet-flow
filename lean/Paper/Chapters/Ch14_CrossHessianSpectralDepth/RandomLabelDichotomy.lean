module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.PillarNecessity.RandomLabelDichotomy

/-!
# Chapter 11: Uniform Random-Label Energy Dichotomy & Unseen Test Risk (`≥ log C`)

Monograph theorems establishing the uniform random-label expected coarse vs. memorization
energy split and all-step unseen test Cross-Entropy lower bound `≥ log C`.
-/

@[expose] public section
namespace Paper.Chapters.Ch14_CrossHessianSpectralDepth.RandomLabelDichotomy

open Matrix
open scoped BigOperators Matrix
open Paper.Library.CoherentFitting.PillarNecessity.RandomLabelDichotomy

noncomputable section
set_option autoImplicit false

/-- **Theorem 1C (limit-purged First-Principles Expected Coarse vs. Memorization Energy Allocation)**. -/
theorem random_label_expected_coarse_and_memorization_energy {N C r_task : ℕ}
    (hC : 0 < C) (U : Matrix (Fin N) (Fin r_task) ℝ) (hU : Uᵀ * U = 1) :
    let P_perp : Matrix (Fin N) (Fin N) ℝ := 1 - U * Uᵀ
    (1 / ((C : ℝ) ^ N)) *
        ∑ y : LabelAssignment N C, frobNormSq (Uᵀ * centeredLabelResidual y) =
      (r_task : ℝ) * ((C : ℝ) - 1) / (C : ℝ) ∧
    (1 / ((C : ℝ) ^ N)) *
        ∑ y : LabelAssignment N C, frobNormSq (P_perp * centeredLabelResidual y) =
      ((N : ℝ) - (r_task : ℝ)) * ((C : ℝ) - 1) / (C : ℝ) := by
  intro P_perp
  have hCN_ne : ((C : ℝ) ^ N) ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hC))
  have hcol : ∀ k : Fin r_task, ∑ i : Fin N, (U i k) ^ 2 = 1 := fun k => by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, ← sq] using congr_fun (congr_fun hU k) k
  have hcoarse_sum :
      ∑ y : LabelAssignment N C, frobNormSq (Uᵀ * centeredLabelResidual y) =
        ((C : ℝ) ^ N) * ((r_task : ℝ) * ((C : ℝ) - 1) / (C : ℝ)) := by
    have hexp : ∀ y : LabelAssignment N C, frobNormSq (Uᵀ * centeredLabelResidual y) =
        ∑ k : Fin r_task, ∑ i : Fin N, ∑ j : Fin N, U i k * U j k *
          (∑ c : Fin C, centeredLabelResidual y i c * centeredLabelResidual y j c) := fun y => by
      unfold frobNormSq; refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : ∀ c : Fin C, ((Uᵀ * centeredLabelResidual y) k c) ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N,
            U i k * U j k * (centeredLabelResidual y i c * centeredLabelResidual y j c) := fun c => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hsq]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hexp]; rw [Finset.sum_comm]
    have hk_eval : ∀ k : Fin r_task,
        (∑ y : LabelAssignment N C, ∑ i : Fin N, ∑ j : Fin N, U i k * U j k *
          (∑ c : Fin C, centeredLabelResidual y i c * centeredLabelResidual y j c)) =
          ((C : ℝ) ^ N) * (((C : ℝ) - 1) / (C : ℝ)) := fun k => by
      rw [Finset.sum_comm]
      have hi_eval : ∀ i : Fin N,
          (∑ y : LabelAssignment N C, ∑ j : Fin N, U i k * U j k *
            (∑ c : Fin C, centeredLabelResidual y i c * centeredLabelResidual y j c)) =
            (U i k) ^ 2 * (((C : ℝ) ^ N) * (((C : ℝ) - 1) / (C : ℝ))) := fun i => by
        rw [Finset.sum_comm]
        have hj_eval : ∀ j : Fin N,
            (∑ y : LabelAssignment N C, U i k * U j k *
              (∑ c : Fin C, centeredLabelResidual y i c * centeredLabelResidual y j c)) =
              if i = j then (U i k) ^ 2 * (((C : ℝ) ^ N) * (((C : ℝ) - 1) / (C : ℝ))) else 0 := fun j => by
          rw [← Finset.mul_sum, sum_row_dot_centeredLabelResidual hC i j]
          by_cases hij : i = j <;> simp [hij, sq]
        simp_rw [hj_eval]; simp
      simp_rw [hi_eval, ← Finset.sum_mul, hcol k, one_mul]
    simp_rw [hk_eval]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h1 : (1 / ((C : ℝ) ^ N)) *
      ∑ y : LabelAssignment N C, frobNormSq (Uᵀ * centeredLabelResidual y) =
        (r_task : ℝ) * ((C : ℝ) - 1) / (C : ℝ) := by rw [hcoarse_sum]; field_simp [hCN_ne]
  refine ⟨h1, ?_⟩
  have htot_sum : (1 / ((C : ℝ) ^ N)) *
      ∑ y : LabelAssignment N C, frobNormSq (centeredLabelResidual y) =
        (N : ℝ) * ((C : ℝ) - 1) / (C : ℝ) := by
    simp_rw [random_label_pointwise_total_energy hC]
    have hcard : (Fintype.card (LabelAssignment N C) : ℝ) = (C : ℝ) ^ N := by
      exact_mod_cast card_labelAssignment N C
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp [hCN_ne]
  have hadd :
      (1 / ((C : ℝ) ^ N)) * ∑ y : LabelAssignment N C, frobNormSq (Uᵀ * centeredLabelResidual y) +
      (1 / ((C : ℝ) ^ N)) * ∑ y : LabelAssignment N C, frobNormSq (P_perp * centeredLabelResidual y) =
      (1 / ((C : ℝ) ^ N)) * ∑ y : LabelAssignment N C, frobNormSq (centeredLabelResidual y) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg ((1 / ((C : ℝ) ^ N)) * ·)
      (Finset.sum_congr rfl fun y _ => frobNormSq_proj_add_perp U hU (centeredLabelResidual y))
  rw [h1, htot_sum] at hadd
  linarith [show ((N : ℝ) - (r_task : ℝ)) * ((C : ℝ) - 1) / (C : ℝ) =
    (N : ℝ) * ((C : ℝ) - 1) / (C : ℝ) - (r_task : ℝ) * ((C : ℝ) - 1) / (C : ℝ) by ring]

/-- **Theorem 1D (limit-purged Structured-Task vs. Uniform-Random Energy Dichotomy)**. -/
theorem structured_vs_random_energy_dichotomy {N C r_task : ℕ}
    (U : Matrix (Fin N) (Fin r_task) ℝ) (hU : Uᵀ * U = 1) (A : Matrix (Fin r_task) (Fin C) ℝ) :
    let R_struct : Matrix (Fin N) (Fin C) ℝ := U * A
    let P_perp : Matrix (Fin N) (Fin N) ℝ := 1 - U * Uᵀ
    frobNormSq (Uᵀ * R_struct) = frobNormSq R_struct ∧ frobNormSq (P_perp * R_struct) = 0 := by
  intro R_struct P_perp
  have hUA : (U * Uᵀ) * (U * A) = U * A := by
    calc (U * Uᵀ) * (U * A) = U * ((Uᵀ * U) * A) := by simp [Matrix.mul_assoc]
      _ = U * A := by rw [hU, Matrix.one_mul]
  have hfrob0 : frobNormSq (P_perp * R_struct) = 0 := by
    have h0 : P_perp * R_struct = 0 := by
      dsimp [P_perp, R_struct]; rw [Matrix.sub_mul, Matrix.one_mul, hUA, sub_self]
    rw [h0]; simp [frobNormSq]
  have hpyth := frobNormSq_proj_add_perp U hU R_struct
  exact ⟨by dsimp [P_perp] at hfrob0; linarith, hfrob0⟩

/-! ## All-Step (`∀ t : ℕ`) Unseen-Test / Held-Out Random-Label No-Generalization -/

/-- Multi-class cross-entropy loss `(1 / N_test) ∑ i, (log (∑ k, exp (L i k)) - L i (y i))`. -/
def multiclassCELoss {N_test C : ℕ} (L : Matrix (Fin N_test) (Fin C) ℝ)
    (y : LabelAssignment N_test C) : ℝ :=
  (1 / (N_test : ℝ)) *
    ∑ i : Fin N_test, (Real.log (∑ k : Fin C, Real.exp (L i k)) - L i (y i))

/-- **Theorem 1E (limit-purged All-Step Zero Expected Held-Out Test Margin Correlation)**:
For any held-out test logit trajectory `F_test : ℕ → Matrix (Fin N_test) (Fin C) ℝ` independent of
held-out uniform random labels `y_test`, the expected centered margin correlation vanishes at
**every** training step `t : ℕ` (including after `100%` training-set memorization). -/
theorem random_label_all_step_test_margin_corr_zero {N_test C : ℕ}
    (F_test : ℕ → Matrix (Fin N_test) (Fin C) ℝ) (t : ℕ) :
    ∑ y_test : LabelAssignment N_test C,
      (∑ i : Fin N_test, ∑ c : Fin C,
        F_test t i c * centeredLabelResidual y_test i c) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [← Finset.mul_sum, sum_centeredLabelResidual_eq_zero i c, mul_zero]

private lemma log_card_le_lse_sub_mean {C : ℕ} (hC : 0 < C) (v : Fin C → ℝ) :
    Real.log (C : ℝ) ≤
      Real.log (∑ k : Fin C, Real.exp (v k)) - (1 / (C : ℝ)) * ∑ k : Fin C, v k := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hC_ne : (C : ℝ) ≠ 0 := hC_pos.ne'
  set m_bar : ℝ := (1 / (C : ℝ)) * ∑ k : Fin C, v k
  have hm_sum : (C : ℝ) * m_bar = ∑ k : Fin C, v k := by
    dsimp [m_bar]; field_simp [hC_ne]
  have hsum_ge : (C : ℝ) ≤ ∑ k : Fin C, Real.exp (v k - m_bar) := by
    have hlin : (C : ℝ) = ∑ k : Fin C, (1 + (v k - m_bar)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith
    rw [hlin]
    exact Finset.sum_le_sum fun k _ => by linarith [Real.add_one_le_exp (v k - m_bar)]
  have hexp_lse : Real.exp m_bar * (C : ℝ) ≤ ∑ k : Fin C, Real.exp (v k) := by
    calc Real.exp m_bar * (C : ℝ)
        ≤ Real.exp m_bar * ∑ k : Fin C, Real.exp (v k - m_bar) :=
          mul_le_mul_of_nonneg_left hsum_ge (Real.exp_pos m_bar).le
      _ = ∑ k : Fin C, Real.exp (v k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Real.exp_add, add_sub_cancel]
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos m_bar) hC_pos) hexp_lse
  rw [Real.log_mul (Real.exp_pos m_bar).ne' hC_ne, Real.log_exp] at hlog
  linarith

/-- **Theorem 1F (limit-purged All-Step Unseen-Test Random-Label CE Loss Floor `≥ log C`)**:
At **every** training step `t : ℕ`, the expected multi-class cross-entropy loss of any held-out test
logit trajectory `F_test t` over independent uniform random test labels `y_test` remains locked
above the chance barrier `Real.log C`. -/
theorem random_label_all_step_unseen_test_ce_loss_ge_log_card {N_test C : ℕ}
    (hN : 0 < N_test) (hC : 0 < C)
    (F_test : ℕ → Matrix (Fin N_test) (Fin C) ℝ) (t : ℕ) :
    Real.log (C : ℝ) ≤
      (1 / ((C : ℝ) ^ N_test)) *
        ∑ y_test : LabelAssignment N_test C, multiclassCELoss (F_test t) y_test := by
  have hN_pos : (0 : ℝ) < (N_test : ℝ) := Nat.cast_pos.mpr hN
  have hC_ne : (C : ℝ) ≠ 0 := (Nat.cast_pos.mpr hC).ne'
  have hCN_ne : ((C : ℝ) ^ N_test) ≠ 0 := pow_ne_zero N_test hC_ne
  have hcard : (Fintype.card (LabelAssignment N_test C) : ℝ) = (C : ℝ) ^ N_test := by
    exact_mod_cast card_labelAssignment N_test C
  have hsample : ∀ i : Fin N_test,
      Real.log (C : ℝ) ≤
        (1 / ((C : ℝ) ^ N_test)) *
          ∑ y_test : LabelAssignment N_test C,
            (Real.log (∑ k : Fin C, Real.exp (F_test t i k)) - F_test t i (y_test i)) := by
    intro i
    rw [Finset.sum_sub_distrib, mul_sub]
    have hconst : (1 / ((C : ℝ) ^ N_test)) *
        ∑ _y_test : LabelAssignment N_test C, Real.log (∑ k : Fin C, Real.exp (F_test t i k)) =
          Real.log (∑ k : Fin C, Real.exp (F_test t i k)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      field_simp [hCN_ne]
    have hmean : (1 / ((C : ℝ) ^ N_test)) *
        ∑ y_test : LabelAssignment N_test C, F_test t i (y_test i) =
          (1 / (C : ℝ)) * ∑ k : Fin C, F_test t i k := by
      have hm := sum_eval_coord_mul_card hC i (fun k => F_test t i k)
      apply mul_left_cancel₀ hC_ne
      calc (C : ℝ) * ((1 / ((C : ℝ) ^ N_test)) *
              ∑ y_test : LabelAssignment N_test C, F_test t i (y_test i))
          = (1 / ((C : ℝ) ^ N_test)) *
              ((C : ℝ) * ∑ y_test : LabelAssignment N_test C, F_test t i (y_test i)) := by ring
        _ = (1 / ((C : ℝ) ^ N_test)) * (((C : ℝ) ^ N_test) * ∑ k : Fin C, F_test t i k) := by
              rw [hm]
        _ = ∑ k : Fin C, F_test t i k := by field_simp [hCN_ne]
        _ = (C : ℝ) * ((1 / (C : ℝ)) * ∑ k : Fin C, F_test t i k) := by field_simp [hC_ne]
    rw [hconst, hmean]
    exact log_card_le_lse_sub_mean hC (fun k => F_test t i k)
  unfold multiclassCELoss
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / ((C : ℝ) ^ N_test)) (1 / (N_test : ℝ)),
    mul_assoc, Finset.sum_comm, Finset.mul_sum]
  have hsum_ge : (N_test : ℝ) * Real.log (C : ℝ) ≤
      ∑ i : Fin N_test, (1 / ((C : ℝ) ^ N_test)) *
        ∑ y_test : LabelAssignment N_test C,
          (Real.log (∑ k : Fin C, Real.exp (F_test t i k)) - F_test t i (y_test i)) := by
    calc (N_test : ℝ) * Real.log (C : ℝ)
        = ∑ _i : Fin N_test, Real.log (C : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hsample i
  rw [one_div (N_test : ℝ)]
  exact (le_inv_mul_iff₀ hN_pos).mpr hsum_ge

end
end Paper.Chapters.Ch14_CrossHessianSpectralDepth.RandomLabelDichotomy
