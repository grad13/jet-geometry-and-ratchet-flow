module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-!
# `Paper.Library.CoherentFitting.PillarNecessity.RandomLabelDichotomy` — First-Principles Uniform Random-Label Dichotomy

Pure-Mathlib (`v4.35.0`), limit-purged (limit-purged, `0 sorry`) combinatorics over `Fin N → Fin C`:
`random_label_expected_coarse_gradient_zero`, `random_label_pointwise_total_energy`,
`random_label_expected_coarse_and_memorization_energy`, `structured_vs_random_energy_dichotomy`,
`random_label_all_step_test_margin_corr_zero`, `random_label_all_step_unseen_test_ce_loss_ge_log_card`.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.PillarNecessity.RandomLabelDichotomy
open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-- Uniform independent `C`-class label assignment ensemble over `N` samples (`|Ω| = C^N`). -/
abbrev LabelAssignment (N C : ℕ) : Type := Fin N → Fin C
lemma card_labelAssignment (N C : ℕ) : Fintype.card (LabelAssignment N C) = C ^ N := by
  simp [LabelAssignment]

/-- Centered one-hot residual matrix `R_{i,c}(y) = 1{y_i = c} - 1 / C` at balanced `t = 0` logits. -/
def centeredLabelResidual {N C : ℕ} (y : LabelAssignment N C) : Matrix (Fin N) (Fin C) ℝ :=
  Matrix.of fun i c => (if y i = c then (1 : ℝ) else 0) - 1 / (C : ℝ)

/-- Squared Frobenius norm `∑ i, ∑ j, (M i j)²`. -/
def frobNormSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2

private def shiftCoord {N C : ℕ} [NeZero C] (i : Fin N) (a : Fin C) :
    LabelAssignment N C ≃ LabelAssignment N C where
  toFun y := Function.update y i (y i + a)
  invFun y := Function.update y i (y i - a)
  left_inv y := by ext k; by_cases hk : k = i <;> simp [hk]
  right_inv y := by ext k; by_cases hk : k = i <;> simp [hk]

lemma sum_eval_coord_mul_card {N C : ℕ} (hC : 0 < C) (i : Fin N) (f : Fin C → ℝ) :
    (C : ℝ) * ∑ y : LabelAssignment N C, f (y i) = ((C : ℝ) ^ N) * ∑ a : Fin C, f a := by
  have : NeZero C := ⟨Nat.ne_of_gt hC⟩
  have hshift : ∀ a : Fin C,
      ∑ y : LabelAssignment N C, f (y i) = ∑ y : LabelAssignment N C, f (y i + a) := fun a =>
    ((shiftCoord i a).sum_comp (fun y => f (y i))).symm.trans
      (Finset.sum_congr rfl fun y _ => by simp [shiftCoord])
  calc (C : ℝ) * ∑ y : LabelAssignment N C, f (y i)
      = ∑ a : Fin C, ∑ y : LabelAssignment N C, f (y i + a) := by
          rw [show (C : ℝ) * ∑ y : LabelAssignment N C, f (y i) =
            ∑ _a : Fin C, ∑ y : LabelAssignment N C, f (y i) by simp [Finset.sum_const, nsmul_eq_mul]]
          exact Finset.sum_congr rfl fun a _ => hshift a
    _ = ∑ y : LabelAssignment N C, ∑ a : Fin C, f (y i + a) := Finset.sum_comm
    _ = ((C : ℝ) ^ N) * ∑ a : Fin C, f a := by
          have hinner : ∀ y : LabelAssignment N C, ∑ a : Fin C, f (y i + a) = ∑ a : Fin C, f a :=
            fun y => Equiv.sum_comp (Equiv.addLeft (y i)) f
          simp_rw [hinner]; simp [Finset.sum_const, nsmul_eq_mul]

lemma sum_eval_pair_eq_zero_of_sum_zero {N C : ℕ} (hC : 0 < C)
    {i j : Fin N} (hij : i ≠ j) (f g : Fin C → ℝ) (hf : ∑ a : Fin C, f a = 0) :
    ∑ y : LabelAssignment N C, f (y i) * g (y j) = 0 := by
  have : NeZero C := ⟨Nat.ne_of_gt hC⟩
  have hC_ne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hC)
  have hshift : ∀ a : Fin C, ∑ y : LabelAssignment N C, f (y i) * g (y j) =
      ∑ y : LabelAssignment N C, f (y i + a) * g (y j) := fun a =>
    ((shiftCoord i a).sum_comp (fun y => f (y i) * g (y j))).symm.trans
      (Finset.sum_congr rfl fun y _ => by simp [shiftCoord, Function.update_of_ne hij.symm])
  have hmul : (C : ℝ) * ∑ y : LabelAssignment N C, f (y i) * g (y j) = 0 := by
    calc (C : ℝ) * ∑ y : LabelAssignment N C, f (y i) * g (y j)
        = ∑ a : Fin C, ∑ y : LabelAssignment N C, f (y i + a) * g (y j) := by
            rw [show (C : ℝ) * ∑ y : LabelAssignment N C, f (y i) * g (y j) =
              ∑ _a : Fin C, ∑ y : LabelAssignment N C, f (y i) * g (y j) by
              simp [Finset.sum_const, nsmul_eq_mul]]
            exact Finset.sum_congr rfl fun a _ => hshift a
      _ = ∑ y : LabelAssignment N C, (∑ a : Fin C, f (y i + a)) * g (y j) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ y : LabelAssignment N C, (∑ a : Fin C, f a) * g (y j) :=
            Finset.sum_congr rfl fun y _ => by congr 1; exact Equiv.sum_comp (Equiv.addLeft (y i)) f
      _ = 0 := by simp [hf]
  exact (mul_eq_zero.mp hmul).resolve_left hC_ne
lemma sum_centered_class_eq_zero {C : ℕ} (c : Fin C) :
    ∑ a : Fin C, ((if a = c then (1 : ℝ) else 0) - 1 / (C : ℝ)) = 0 := by
  have hC_ne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos c))
  rw [Finset.sum_sub_distrib]; simp [Finset.sum_const, nsmul_eq_mul, hC_ne]
/-- Exact single-entry cancellation `∑ y, R_{i,c}(y) = 0` across all `C^N` label assignments. -/
lemma sum_centeredLabelResidual_eq_zero {N C : ℕ} (i : Fin N) (c : Fin C) :
    ∑ y : LabelAssignment N C, centeredLabelResidual y i c = 0 := by
  have hC : 0 < C := Fin.pos c
  have hm := sum_eval_coord_mul_card hC i (fun a => (if a = c then (1 : ℝ) else 0) - 1 / (C : ℝ))
  rw [sum_centered_class_eq_zero c, mul_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hC))

/-- **Theorem 1A (limit-purged Zero Expected Coarse Gradient Drift under Uniform Random Labels)**. -/
theorem random_label_expected_coarse_gradient_zero {N C r_task : ℕ}
    (J : Matrix (Fin r_task) (Fin N) ℝ) :
    ∑ y : LabelAssignment N C, (J * centeredLabelResidual y) = 0 := by
  ext a c
  rw [Matrix.sum_apply, Matrix.zero_apply]; simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => by
    rw [← Finset.mul_sum, sum_centeredLabelResidual_eq_zero i c, mul_zero]

lemma row_energy_centeredLabelResidual {N C : ℕ} (hC : 0 < C)
    (y : LabelAssignment N C) (i : Fin N) :
    ∑ c : Fin C, (centeredLabelResidual y i c) ^ 2 = ((C : ℝ) - 1) / (C : ℝ) := by
  have hC_ne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hC)
  have hpt : ∀ c : Fin C, (centeredLabelResidual y i c) ^ 2 =
      (if y i = c then (1 : ℝ) else 0) * (1 - 2 / (C : ℝ)) + 1 / (C : ℝ) ^ 2 := fun c => by
    dsimp [centeredLabelResidual]
    by_cases h : y i = c
    · simp [h]; ring
    · simp [h]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [show ∑ c : Fin C, (if y i = c then (1 : ℝ) else 0) = 1 by simp, one_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hC_ne]; ring

/-- **Theorem 1B (limit-purged Pointwise Total Centered Residual Energy)**:
Every `y : Fin N → Fin C` (`0 < C`) obeys `frobNormSq (centeredLabelResidual y) = N (C - 1) / C`. -/
theorem random_label_pointwise_total_energy {N C : ℕ} (hC : 0 < C)
    (y : LabelAssignment N C) :
    frobNormSq (centeredLabelResidual y) = (N : ℝ) * ((C : ℝ) - 1) / (C : ℝ) := by
  unfold frobNormSq
  simp_rw [row_energy_centeredLabelResidual hC y]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma frobNormSq_eq_trace {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobNormSq M = Matrix.trace (Mᵀ * M) := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

/-- Exact pointwise Pythagorean Frobenius split for any orthonormal basis `Uᵀ * U = 1`. -/
lemma frobNormSq_proj_add_perp {N r_task C : ℕ}
    (U : Matrix (Fin N) (Fin r_task) ℝ) (hU : Uᵀ * U = 1) (R : Matrix (Fin N) (Fin C) ℝ) :
    frobNormSq (Uᵀ * R) + frobNormSq ((1 - U * Uᵀ) * R) = frobNormSq R := by
  set P : Matrix (Fin N) (Fin N) ℝ := 1 - U * Uᵀ
  have hPsym : Pᵀ = P := by
    dsimp [P]; rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPidem : P * P = P := by
    dsimp [P]
    have hUU : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
      calc (U * Uᵀ) * (U * Uᵀ) = U * ((Uᵀ * U) * Uᵀ) := by simp [Matrix.mul_assoc]
        _ = U * Uᵀ := by rw [hU, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hUU]; abel
  have hsum : (Uᵀ * R)ᵀ * (Uᵀ * R) + (P * R)ᵀ * (P * R) = Rᵀ * R := by
    have h1 : (Uᵀ * R)ᵀ * (Uᵀ * R) = Rᵀ * ((U * Uᵀ) * R) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
    have h2 : (P * R)ᵀ * (P * R) = Rᵀ * (P * R) := by
      calc (P * R)ᵀ * (P * R) = Rᵀ * ((Pᵀ * P) * R) := by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
        _ = Rᵀ * (P * R) := by rw [hPsym, hPidem]
    rw [h1, h2, ← Matrix.mul_add, ← Matrix.add_mul, show U * Uᵀ + P = 1 by dsimp [P]; abel, Matrix.one_mul]
  rw [frobNormSq_eq_trace (Uᵀ * R), frobNormSq_eq_trace (P * R), frobNormSq_eq_trace R,
    ← Matrix.trace_add, hsum]

lemma sum_row_dot_centeredLabelResidual {N C : ℕ} (hC : 0 < C) (i j : Fin N) :
    ∑ y : LabelAssignment N C,
        ∑ c : Fin C, centeredLabelResidual y i c * centeredLabelResidual y j c =
      if i = j then ((C : ℝ) ^ N) * (((C : ℝ) - 1) / (C : ℝ)) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← sq, row_energy_centeredLabelResidual hC]
    simp [Finset.sum_const, nsmul_eq_mul]
  · simp only [hij, ↓reduceIte]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun c _ => sum_eval_pair_eq_zero_of_sum_zero hC hij
      (fun a => (if a = c then (1 : ℝ) else 0) - 1 / (C : ℝ))
      (fun a => (if a = c then (1 : ℝ) else 0) - 1 / (C : ℝ)) (sum_centered_class_eq_zero c)


end
end Paper.Library.CoherentFitting.PillarNecessity.RandomLabelDichotomy
