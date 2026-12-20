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
# Paper.Library.LimitPurged.DiscreteLevyArea — Epoch Carry, Discrete Lévy Area & ReLU Secant

Reusable definitions and helper lemmas for the cumulative `m`-step half-adder Carry,
symmetric permutation invariance, Discrete Lévy Area reversal negation, and finite-step
`ReLU` secant / second-difference operators.
-/

namespace Paper.Library.LimitPurged.DiscreteLevyArea

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Outer product matrix `(u ⊗ v)_{ab} = u a * v b`. -/
def outerMat {d : ℕ} (u v : Fin d → ℝ) (a b : Fin d) : ℝ :=
  u a * v b

/-- Symmetric part `Sym(M)_{ab} = (M_{ab} + M_{ba}) / 2`. -/
def symMat {d : ℕ} (M : Fin d → Fin d → ℝ) (a b : Fin d) : ℝ :=
  (M a b + M b a) / 2

/-- Antisymmetric part `Skew(M)_{ab} = (M_{ab} - M_{ba}) / 2`. -/
def skewMat {d : ℕ} (M : Fin d → Fin d → ℝ) (a b : Fin d) : ℝ :=
  (M a b - M b a) / 2

/-- Cumulative `m`-step half-adder Carry `∑_{i < j} g_i ⊗ g_j`. -/
def epochCarry {m d : ℕ} (g : Fin m → Fin d → ℝ) (a b : Fin d) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then outerMat (g i) (g j) a b else 0

/-- Discrete Lévy Area `∑_{i < j} Skew(g_i ⊗ g_j)`. -/
def discreteLevyArea {m d : ℕ} (g : Fin m → Fin d → ℝ) (a b : Fin d) : ℝ :=
  skewMat (epochCarry g) a b

/-- Sum of `m` finite-step updates. -/
def epochSum {m d : ℕ} (g : Fin m → Fin d → ℝ) (a : Fin d) : ℝ :=
  ∑ i : Fin m, g i a

/-- Exact symmetric Carry identity: `Sym(epochCarry g)` equals
`(1/2) * (epochSum g ⊗ epochSum g - ∑ i, g_i ⊗ g_i)`. -/
lemma sym_epochCarry_eq_sum_sub_diag {m d : ℕ} (g : Fin m → Fin d → ℝ) (a b : Fin d) :
    symMat (epochCarry g) a b =
      (outerMat (epochSum g) (epochSum g) a b - ∑ i : Fin m, outerMat (g i) (g i) a b) / 2 := by
  have hprod : outerMat (epochSum g) (epochSum g) a b =
      ∑ i : Fin m, ∑ j : Fin m, outerMat (g i) (g j) a b := by
    unfold outerMat epochSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hsplit : ∑ i : Fin m, ∑ j : Fin m, outerMat (g i) (g j) a b =
      (∑ i : Fin m, ∑ j : Fin m, if i < j then outerMat (g i) (g j) a b else 0) +
      (∑ i : Fin m, ∑ j : Fin m, if j < i then outerMat (g i) (g j) a b else 0) +
      (∑ i : Fin m, outerMat (g i) (g i) a b) := by
    have hcell : ∀ i j : Fin m, outerMat (g i) (g j) a b =
        (if i < j then outerMat (g i) (g j) a b else 0) +
        (if j < i then outerMat (g i) (g j) a b else 0) +
        (if i = j then outerMat (g i) (g j) a b else 0) := by
      intro i j
      rcases lt_trichotomy i j with hlt | heq | hgt
      · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
      · simp [heq]
      · simp [hgt, hgt.ne', not_lt.mpr hgt.le]
    have hdiag : ∑ i : Fin m, ∑ j : Fin m, (if i = j then outerMat (g i) (g j) a b else 0) =
        ∑ i : Fin m, outerMat (g i) (g i) a b := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    calc
      ∑ i : Fin m, ∑ j : Fin m, outerMat (g i) (g j) a b
          = ∑ i : Fin m, ∑ j : Fin m,
              ((if i < j then outerMat (g i) (g j) a b else 0) +
               (if j < i then outerMat (g i) (g j) a b else 0) +
               (if i = j then outerMat (g i) (g j) a b else 0)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcell i j
      _ = (∑ i : Fin m, ∑ j : Fin m, if i < j then outerMat (g i) (g j) a b else 0) +
          (∑ i : Fin m, ∑ j : Fin m, if j < i then outerMat (g i) (g j) a b else 0) +
          (∑ i : Fin m, ∑ j : Fin m, if i = j then outerMat (g i) (g j) a b else 0) := by
            simp only [Finset.sum_add_distrib]
      _ = _ := by rw [hdiag]
  have hswap : (∑ i : Fin m, ∑ j : Fin m, if j < i then outerMat (g i) (g j) a b else 0) =
      epochCarry g b a := by
    unfold epochCarry outerMat
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp [h, mul_comm]
    · simp [h]
  unfold symMat epochCarry at *
  linarith [hprod, hsplit, hswap]

/-- Exact permutation invariance of `Sym(epochCarry g)` for every permutation `π : Equiv.Perm`. -/
lemma sym_epochCarry_perm_invariant {m d : ℕ} (g : Fin m → Fin d → ℝ)
    (π : Equiv.Perm (Fin m)) (a b : Fin d) :
    symMat (epochCarry (fun i => g (π i))) a b = symMat (epochCarry g) a b := by
  rw [sym_epochCarry_eq_sum_sub_diag, sym_epochCarry_eq_sum_sub_diag]
  have hsum : epochSum (fun i => g (π i)) = epochSum g := by
    funext c
    unfold epochSum
    exact Equiv.sum_comp π (fun i => g i c)
  have hdiag : (∑ i : Fin m, outerMat (g (π i)) (g (π i)) a b) =
      ∑ i : Fin m, outerMat (g i) (g i) a b :=
    Equiv.sum_comp π (fun i => outerMat (g i) (g i) a b)
  rw [hsum, hdiag]

/-- Reversal transpose identity for `epochCarry`. -/
lemma epochCarry_rev_eq_transpose {m d : ℕ} (g : Fin m → Fin d → ℝ) (a b : Fin d) :
    epochCarry (fun i => g i.rev) a b = epochCarry g b a := by
  unfold epochCarry
  calc
    ∑ i : Fin m, ∑ j : Fin m, (if i < j then outerMat (g i.rev) (g j.rev) a b else 0)
        = ∑ i : Fin m, ∑ j : Fin m,
            (if i.rev < j.rev then outerMat (g i) (g j) a b else 0) := by
          refine (Equiv.sum_comp Fin.revPerm _).symm.trans ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          refine (Equiv.sum_comp Fin.revPerm _).symm.trans ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Fin.revPerm]
    _ = ∑ i : Fin m, ∑ j : Fin m, (if j < i then outerMat (g i) (g j) a b else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hiff : i.rev < j.rev ↔ j < i := Fin.rev_lt_rev
          by_cases h : j < i
          · simp [h, hiff.mpr h]
          · have hn : ¬ i.rev < j.rev := fun h' => h (hiff.mp h')
            simp [h, hn]
    _ = ∑ j : Fin m, ∑ i : Fin m, (if j < i then outerMat (g i) (g j) a b else 0) :=
          Finset.sum_comm
    _ = ∑ j : Fin m, ∑ i : Fin m, (if j < i then outerMat (g j) (g i) b a else 0) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          by_cases h : j < i
          · simp [h, outerMat, mul_comm]
          · simp [h]

/-- Exact sign-flipping of the Discrete Lévy Area under epoch reversal `i ↦ g (Fin.rev i)`. -/
lemma discreteLevyArea_rev_neg {m d : ℕ} (g : Fin m → Fin d → ℝ) (a b : Fin d) :
    discreteLevyArea (fun i => g i.rev) a b = -discreteLevyArea g a b := by
  unfold discreteLevyArea skewMat
  rw [epochCarry_rev_eq_transpose g a b, epochCarry_rev_eq_transpose g b a]
  ring

/-- Exact finite secant slope of `relu` across `[z0, z1]`. -/
def reluSecant (z0 z1 : ℝ) : ℝ :=
  (relu z1 - relu z0) / (z1 - z0)

/-- Exact discrete second difference of `relu` at `z` with step `δ`. -/
def reluSecondDiff (z δ : ℝ) : ℝ :=
  relu (z + δ) + relu (z - δ) - 2 * relu z

end
end
end Paper.Library.LimitPurged.DiscreteLevyArea
