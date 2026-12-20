module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Chapters.AppA_SupportingLemmas.BaseSimplicityMinibatch
public import Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze
import Mathlib.Tactic

/-!
# Chapter 17: Complete Algebraic Dichotomy (Cases A/B/C) for the 2×2 XOR Readout-Hidden Determinant

Establishes the exhaustive algebraic trichotomy for the 2×2 XOR readout-hidden determinant
`D = a₁ * b₂' - a₂ * b₁'` with minimal sufficient hypotheses:
- **Case A (`D ≠ 0`)**: invertible 2×2 system ⇒ unique exact Cramer solution and unique exact
  `{±1}²` XOR separation reaching arbitrarily small parity logistic risk `< ε_goal`.
- **Case B (`D = 0 ∧ a₂ = 0 ∧ b₂' = 0`)**: zero-row reduction, infeasibility of non-zero odd-row
  targets, rank-≤1 solvability characterization, and unconditional `> (1/2) log 2` XOR risk floor.
- **Case C (`D = 0 ∧ (a₂ ≠ 0 ∨ b₂' ≠ 0)`)**: unique proportionality `∃! λ, a₁ = λ a₂ ∧ b₁' = λ b₂'`,
  exact solvability characterization `y₁ = λ y₂`, non-negative proportionality XOR risk floor, AND
  concrete proof that any non-collinear `(M2)` second-jet curvature perturbation breaks the
  collinearity (`D' ≠ 0`) with explicit `OrderKJetMotherWavelet` lower bound and immediate Case A
  XOR separation discharge.
-/

@[expose] public section

namespace Paper.Chapters.Ch17_NecessitySufficiency.XORCaseBCResolution

open scoped BigOperators
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze

noncomputable section
set_option autoImplicit false

/-- The 2×2 readout-hidden determinant `D = a₁ * b₂' - a₂ * b₁'`. -/
def xorDet (a₁ a₂ b₁' b₂' : ℝ) : ℝ := a₁ * b₂' - a₂ * b₁'

/-- Two-channel `{±1}²` parity-orbit representation predicate: `(φ₁, φ₂)` evaluates to `(a₁, b₁')`
on even-parity inputs (`paritySign k = 1`) and to `(a₂, b₂')` on odd-parity inputs (`-1`). -/
def IsXorOrbitPair (φ₁ φ₂ : (Fin 2 → ℝ) → ℝ) (a₁ a₂ b₁' b₂' : ℝ) : Prop :=
  (∀ k : Fin 4, paritySign k = 1 → φ₁ (parityInput k) = a₁ ∧ φ₂ (parityInput k) = b₁') ∧
  (∀ k : Fin 4, paritySign k = -1 → φ₁ (parityInput k) = a₂ ∧ φ₂ (parityInput k) = b₂')

/-- Concrete symmetric 2-unit `(M2)` second-jet curvature feature on `ℝ²`, vanishing identically
on odd-parity `{±1}²` inputs and equaling `jet2 W.σ W.h z_2 / 2` on even-parity inputs. -/
def m2XorCurvFeature (W : OrderKJetMotherWavelet) (z_2 : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (W.σ ((W.h / 2) * (x 0 + x 1) + z_2) + W.σ (-(W.h / 2) * (x 0 + x 1) + z_2)) / 2 - W.σ z_2

private lemma paritySign_cases (k : Fin 4) : paritySign k = 1 ∨ paritySign k = -1 := by
  fin_cases k <;> simp [paritySign, parityInput]

/-- Exact evaluation of `m2XorCurvFeature` on the four `{±1}²` XOR corners. -/
lemma m2XorCurvFeature_parity_eval (W : OrderKJetMotherWavelet) (z_2 : ℝ) :
    (∀ k : Fin 4, paritySign k = 1 → m2XorCurvFeature W z_2 (parityInput k) = jet2 W.σ W.h z_2 / 2) ∧
    (∀ k : Fin 4, paritySign k = -1 → m2XorCurvFeature W z_2 (parityInput k) = 0) := by
  constructor
  · intro k hk
    fin_cases k
    · simp only [m2XorCurvFeature, parityInput, jet2, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show W.h / 2 * (1 + 1) + z_2 = z_2 + W.h by ring,
          show -(W.h / 2) * (1 + 1) + z_2 = z_2 - W.h by ring]; ring
    · simp [paritySign, parityInput] at hk; norm_num at hk
    · simp [paritySign, parityInput] at hk; norm_num at hk
    · simp only [m2XorCurvFeature, parityInput, jet2, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show W.h / 2 * (-1 + -1) + z_2 = z_2 - W.h by ring,
          show -(W.h / 2) * (-1 + -1) + z_2 = z_2 + W.h by ring]; ring
  · intro k hk
    fin_cases k
    · simp [paritySign, parityInput] at hk; norm_num at hk
    · simp only [m2XorCurvFeature, parityInput, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show W.h / 2 * (1 + -1) + z_2 = z_2 by ring,
          show -(W.h / 2) * (1 + -1) + z_2 = z_2 by ring]; ring
    · simp only [m2XorCurvFeature, parityInput, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show W.h / 2 * (-1 + 1) + z_2 = z_2 by ring,
          show -(W.h / 2) * (-1 + 1) + z_2 = z_2 by ring]; ring
    · simp [paritySign, parityInput] at hk; norm_num at hk

/-- Exhaustive and mutually exclusive algebraic trichotomy for `D = a₁ * b₂' - a₂ * b₁'`:
Case A (`D ≠ 0`), Case B (`D = 0 ∧ a₂ = 0 ∧ b₂' = 0`), or Case C (`D = 0 ∧ (a₂ ≠ 0 ∨ b₂' ≠ 0)`). -/
theorem xor_det_trichotomy (a₁ a₂ b₁' b₂' : ℝ) :
    xorDet a₁ a₂ b₁' b₂' ≠ 0 ∨
      (xorDet a₁ a₂ b₁' b₂' = 0 ∧ a₂ = 0 ∧ b₂' = 0) ∨
      (xorDet a₁ a₂ b₁' b₂' = 0 ∧ (a₂ ≠ 0 ∨ b₂' ≠ 0)) := by
  by_cases hD : xorDet a₁ a₂ b₁' b₂' = 0
  · by_cases ha₂ : a₂ = 0
    · by_cases hb₂ : b₂' = 0
      · exact Or.inr (Or.inl ⟨hD, ha₂, hb₂⟩)
      · exact Or.inr (Or.inr ⟨hD, Or.inr hb₂⟩)
    · exact Or.inr (Or.inr ⟨hD, Or.inl ha₂⟩)
  · exact Or.inl hD

/-! ## Case A (`D ≠ 0`): Invertible 2×2 System & Unique Exact XOR Separation -/

/-- **Case A (Invertible 2×2 System)**: When `D = a₁ * b₂' - a₂ * b₁' ≠ 0`, every 2×2 target
`(y₁, y₂)` has a unique exact solution given by Cramer's rule. -/
theorem xor_caseA_cramer_unique {a₁ a₂ b₁' b₂' : ℝ}
    (hD : xorDet a₁ a₂ b₁' b₂' ≠ 0) (y₁ y₂ : ℝ) :
    let D := xorDet a₁ a₂ b₁' b₂'
    let w_star : ℝ × ℝ := ((b₂' * y₁ - b₁' * y₂) / D, (a₁ * y₂ - a₂ * y₁) / D)
    (a₁ * w_star.1 + b₁' * w_star.2 = y₁ ∧ a₂ * w_star.1 + b₂' * w_star.2 = y₂) ∧
    (∀ w : ℝ × ℝ, a₁ * w.1 + b₁' * w.2 = y₁ → a₂ * w.1 + b₂' * w.2 = y₂ → w = w_star) := by
  intro D w_star
  have hsol : a₁ * w_star.1 + b₁' * w_star.2 = y₁ ∧ a₂ * w_star.1 + b₂' * w_star.2 = y₂ := by
    have hD' : a₁ * b₂' - a₂ * b₁' ≠ 0 := hD
    dsimp [w_star, D, xorDet]
    constructor <;> (rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD']; ring)
  refine ⟨hsol, fun w hw₁ hw₂ => ?_⟩
  ext
  · have hmul : D * w.1 = b₂' * y₁ - b₁' * y₂ := by
      dsimp [D, xorDet]; linear_combination b₂' * hw₁ - b₁' * hw₂
    exact eq_div_of_mul_eq hD (by linarith)
  · have hmul : D * w.2 = a₁ * y₂ - a₂ * y₁ := by
      dsimp [D, xorDet]; linear_combination a₁ * hw₂ - a₂ * hw₁
    exact eq_div_of_mul_eq hD (by linarith)

/-- **Case A (Unique Exact XOR Separation & Arbitrary Risk Discharge)**:
For any parity-orbit feature pair `(φ₁, φ₂)` with non-vanishing determinant `D ≠ 0`:
1. Every target margin `γ : ℝ` admits a unique readout `w : ℝ × ℝ` with exact uniform XOR margin
   `paritySign k * (w.1 * φ₁ x_k + w.2 * φ₂ x_k) = γ` on all four `{±1}²` corners.
2. Every tolerance `ε_goal > 0` is strictly beaten (`parityLogisticRisk < ε_goal`). -/
theorem xor_caseA_unique_exact_separation {φ₁ φ₂ : (Fin 2 → ℝ) → ℝ} {a₁ a₂ b₁' b₂' : ℝ}
    (hD : xorDet a₁ a₂ b₁' b₂' ≠ 0) (horb : IsXorOrbitPair φ₁ φ₂ a₁ a₂ b₁' b₂') :
    (∀ γ : ℝ, ∃! w : ℝ × ℝ, ∀ k : Fin 4,
      paritySign k * (w.1 * φ₁ (parityInput k) + w.2 * φ₂ (parityInput k)) = γ) ∧
    (∀ ε_goal : ℝ, 0 < ε_goal → ∃ w : ℝ × ℝ,
      parityLogisticRisk (fun x => w.1 * φ₁ x + w.2 * φ₂ x) < ε_goal) := by
  have hex_unique : ∀ γ : ℝ, ∃! w : ℝ × ℝ, ∀ k : Fin 4,
      paritySign k * (w.1 * φ₁ (parityInput k) + w.2 * φ₂ (parityInput k)) = γ := by
    intro γ
    obtain ⟨⟨h1, h2⟩, huniq⟩ := xor_caseA_cramer_unique hD γ (-γ)
    let D := xorDet a₁ a₂ b₁' b₂'
    let w_star : ℝ × ℝ := ((b₂' * γ - b₁' * (-γ)) / D, (a₁ * (-γ) - a₂ * γ) / D)
    refine ⟨w_star, fun k => ?_, fun w hw => ?_⟩
    · rcases paritySign_cases k with hk | hk
      · obtain ⟨hφ1, hφ2⟩ := horb.1 k hk
        rw [hk, hφ1, hφ2]; linarith
      · obtain ⟨hφ1, hφ2⟩ := horb.2 k hk
        rw [hk, hφ1, hφ2]; linarith
    · apply huniq w
      · have h0 := hw 0
        have hs0 : paritySign 0 = 1 := by simp [paritySign, parityInput]
        obtain ⟨hφ1, hφ2⟩ := horb.1 0 hs0
        rw [hs0, hφ1, hφ2] at h0; linarith
      · have h1' := hw 1
        have hs1 : paritySign 1 = -1 := by simp [paritySign, parityInput]
        obtain ⟨hφ1, hφ2⟩ := horb.2 1 hs1
        rw [hs1, hφ1, hφ2] at h1'; linarith
  refine ⟨hex_unique, fun ε_goal hε => ?_⟩
  obtain ⟨w, hw, _⟩ := hex_unique (1 / ε_goal)
  refine ⟨w, ?_⟩
  unfold parityLogisticRisk
  have hpt : ∀ k : Fin 4,
      Real.log (1 + Real.exp (-paritySign k * (w.1 * φ₁ (parityInput k) + w.2 * φ₂ (parityInput k)))) < ε_goal := by
    intro k
    have hrew : -paritySign k * (w.1 * φ₁ (parityInput k) + w.2 * φ₂ (parityInput k)) = -(1 / ε_goal) := by
      have hk := hw k; linarith
    rw [hrew]
    have hexp_gt : 1 / ε_goal < Real.exp (1 / ε_goal) := by
      linarith [Real.add_one_le_exp (1 / ε_goal)]
    have hexp_lt : Real.exp (-(1 / ε_goal)) < ε_goal := by
      rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ hε (by simpa [one_div] using hexp_gt)
    exact (log_one_add_exp_neg_le_exp (1 / ε_goal)).trans_lt hexp_lt
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k (_ : k ∈ Finset.univ) => hpt k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact (mul_lt_mul_of_pos_left hsum (by norm_num : (0 : ℝ) < 1 / 4)).trans_eq (by ring)

/-! ## Case B (`D = 0 ∧ a₂ = 0 ∧ b₂' = 0`): Zero-Row Reduction -/

private lemma log_one_add_exp_pos (u : ℝ) : 0 < Real.log (1 + Real.exp u) := by
  have h1 : (1 : ℝ) < 1 + Real.exp u := by linarith [Real.exp_pos u]
  simpa [Real.log_one] using Real.log_lt_log zero_lt_one h1

/-- **Case B (Zero-Row Reduction)**: When `a₂ = 0 ∧ b₂' = 0`:
1. `D = 0` automatically, and the second row vanishes identically (`a₂ * w₁ + b₂' * w₂ = 0`),
   so any target `(y₁, y₂)` with `y₂ ≠ 0` is strictly infeasible.
2. When `y₂ = 0`, the system reduces to the single equation `a₁ * w₁ + b₁' * w₂ = y₁`, which is
   solvable for every `y₁` whenever `a₁ ≠ 0 ∨ b₁' ≠ 0`.
3. On `{±1}²`, every linear readout `w₁ φ₁ + w₂ φ₂` vanishes on both odd-parity corners and
   therefore suffers `parityLogisticRisk > (1 / 2) * Real.log 2`. -/
theorem xor_caseB_zero_row_reduction {a₁ a₂ b₁' b₂' : ℝ}
    (ha₂ : a₂ = 0) (hb₂ : b₂' = 0) :
    xorDet a₁ a₂ b₁' b₂' = 0 ∧
    (∀ y₁ y₂ : ℝ, y₂ ≠ 0 → ¬ ∃ w : ℝ × ℝ, a₁ * w.1 + b₁' * w.2 = y₁ ∧ a₂ * w.1 + b₂' * w.2 = y₂) ∧
    ((a₁ ≠ 0 ∨ b₁' ≠ 0) → ∀ y₁ : ℝ, ∃ w : ℝ × ℝ,
      a₁ * w.1 + b₁' * w.2 = y₁ ∧ a₂ * w.1 + b₂' * w.2 = 0) ∧
    (∀ (φ₁ φ₂ : (Fin 2 → ℝ) → ℝ), IsXorOrbitPair φ₁ φ₂ a₁ a₂ b₁' b₂' →
      ∀ w : ℝ × ℝ, (1 / 2) * Real.log 2 < parityLogisticRisk (fun x => w.1 * φ₁ x + w.2 * φ₂ x)) := by
  subst ha₂; subst hb₂
  refine ⟨by simp [xorDet], ?_, ?_, ?_⟩
  · intro y₁ y₂ hy₂ ⟨w, _, h2⟩; simp at h2; exact hy₂ h2.symm
  · rintro (ha₁ | hb₁) y₁
    · exact ⟨(y₁ / a₁, 0), by field_simp [ha₁]; ring, by ring⟩
    · exact ⟨(0, y₁ / b₁'), by field_simp [hb₁]; ring, by ring⟩
  · intro φ₁ φ₂ horb w
    unfold parityLogisticRisk
    rw [Fin.sum_univ_four]
    dsimp only
    have h0 := log_one_add_exp_pos (-paritySign 0 * (w.1 * φ₁ (parityInput 0) + w.2 * φ₂ (parityInput 0)))
    have h3 := log_one_add_exp_pos (-paritySign 3 * (w.1 * φ₁ (parityInput 3) + w.2 * φ₂ (parityInput 3)))
    obtain ⟨h1a, h1b⟩ := horb.2 1 (by simp [paritySign, parityInput])
    obtain ⟨h2a, h2b⟩ := horb.2 2 (by simp [paritySign, parityInput])
    rw [h1a, h1b, h2a, h2b]
    have h12 : Real.log (1 + Real.exp (-paritySign 1 * (w.1 * 0 + w.2 * 0))) = Real.log 2 ∧
        Real.log (1 + Real.exp (-paritySign 2 * (w.1 * 0 + w.2 * 0))) = Real.log 2 := by
      constructor <;> (simp; norm_num)
    linarith [h12.1, h12.2]

/-! ## Case C (`D = 0 ∧ (a₂ ≠ 0 ∨ b₂' ≠ 0)`): Exact Proportionality & `(M2)` Second-Jet Escape -/

/-- **Case C (Exact Proportionality & Rank-1 Obstruction)**:
When `D = 0` and `(a₂ ≠ 0 ∨ b₂' ≠ 0)`:
1. There exists a unique scalar `λ : ℝ` with `a₁ = λ * a₂ ∧ b₁' = λ * b₂'`.
2. For that `λ`, a target `(y₁, y₂)` is solvable iff `y₁ = λ * y₂`; in particular, symmetric XOR
   separation `(γ, -γ)` (`γ ≠ 0`) is strictly infeasible whenever `λ ≠ -1`.
3. Whenever `0 ≤ λ`, every linear readout suffers `parityLogisticRisk > (1 / 2) * Real.log 2`. -/
theorem xor_caseC_exact_proportionality {a₁ a₂ b₁' b₂' : ℝ}
    (hD : xorDet a₁ a₂ b₁' b₂' = 0) (hrow : a₂ ≠ 0 ∨ b₂' ≠ 0) :
    (∃! lam : ℝ, a₁ = lam * a₂ ∧ b₁' = lam * b₂') ∧
    (∀ lam : ℝ, a₁ = lam * a₂ → b₁' = lam * b₂' →
      (∀ y₁ y₂ : ℝ, (∃ w : ℝ × ℝ, a₁ * w.1 + b₁' * w.2 = y₁ ∧ a₂ * w.1 + b₂' * w.2 = y₂) ↔ y₁ = lam * y₂) ∧
      (0 ≤ lam → ∀ (φ₁ φ₂ : (Fin 2 → ℝ) → ℝ), IsXorOrbitPair φ₁ φ₂ a₁ a₂ b₁' b₂' →
        ∀ w : ℝ × ℝ, (1 / 2) * Real.log 2 < parityLogisticRisk (fun x => w.1 * φ₁ x + w.2 * φ₂ x))) := by
  have hdet_eq : a₁ * b₂' = a₂ * b₁' := sub_eq_zero.mp hD
  have hex_lam : ∃! lam : ℝ, a₁ = lam * a₂ ∧ b₁' = lam * b₂' := by
    have huniq : ∀ l₁ l₂ : ℝ, (a₁ = l₁ * a₂ ∧ b₁' = l₁ * b₂') →
        (a₁ = l₂ * a₂ ∧ b₁' = l₂ * b₂') → l₁ = l₂ := fun l₁ l₂ ⟨ha1, hb1⟩ ⟨ha2, hb2⟩ => by
      rcases hrow with ha₂ | hb₂
      · exact mul_right_cancel₀ ha₂ (by linarith)
      · exact mul_right_cancel₀ hb₂ (by linarith)
    rcases hrow with ha₂ | hb₂
    · refine ⟨a₁ / a₂, ⟨by field_simp [ha₂], ?_⟩, fun l hl => huniq l (a₁ / a₂) hl ⟨by field_simp [ha₂], ?_⟩⟩ <;>
        (field_simp [ha₂]; linarith)
    · refine ⟨b₁' / b₂', ⟨?_, by field_simp [hb₂]⟩, fun l hl => huniq l (b₁' / b₂') hl ⟨?_, by field_simp [hb₂]⟩⟩ <;>
        (field_simp [hb₂]; linarith)
  refine ⟨hex_lam, fun lam ha₁ hb₁ => ⟨fun y₁ y₂ => ?_, fun hlam φ₁ φ₂ horb w => ?_⟩⟩
  · constructor
    · rintro ⟨w, h1, h2⟩; rw [ha₁, hb₁] at h1; linear_combination -h1 + lam * h2
    · intro hy; rcases hrow with ha₂ | hb₂
      · refine ⟨(y₂ / a₂, 0), ?_, by field_simp [ha₂]; ring⟩
        rw [ha₁, hy]; field_simp [ha₂]; ring
      · refine ⟨(0, y₂ / b₂'), ?_, by field_simp [hb₂]; ring⟩
        rw [hb₁, hy]; field_simp [hb₂]; ring
  · unfold parityLogisticRisk
    rw [Fin.sum_univ_four]
    dsimp only
    obtain ⟨h0a, h0b⟩ := horb.1 0 (by simp [paritySign, parityInput])
    obtain ⟨h1a, h1b⟩ := horb.2 1 (by simp [paritySign, parityInput])
    obtain ⟨h2a, h2b⟩ := horb.2 2 (by simp [paritySign, parityInput])
    obtain ⟨h3a, h3b⟩ := horb.1 3 (by simp [paritySign, parityInput])
    rw [h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b]
    have hs0 : paritySign 0 = 1 := by simp [paritySign, parityInput]
    have hs1 : paritySign 1 = -1 := by simp [paritySign, parityInput]
    have hs2 : paritySign 2 = -1 := by simp [paritySign, parityInput]
    have hs3 : paritySign 3 = 1 := by simp [paritySign, parityInput]
    rw [hs0, hs1, hs2, hs3]
    set v := w.1 * a₂ + w.2 * b₂'
    have hv1 : w.1 * a₁ + w.2 * b₁' = lam * v := by dsimp [v]; rw [ha₁, hb₁]; ring
    rw [hv1]
    simp only [neg_neg, one_mul, neg_one_mul]
    have hlog_ge : ∀ u : ℝ, 0 ≤ u → Real.log 2 ≤ Real.log (1 + Real.exp u) := fun u hu =>
      Real.log_le_log (by norm_num) (by linarith [Real.one_le_exp hu])
    rcases le_total 0 v with hv | hv
    · have hp0 := log_one_add_exp_pos (-(lam * v))
      have hp1 := hlog_ge v hv
      linarith
    · have hp0 := hlog_ge (-(lam * v)) (by nlinarith)
      have hp1 := log_one_add_exp_pos v
      linarith

/-- **Case C (`(M2)` Second-Jet Curvature Collinearity Breaking)**:
Starting from any collinear state `xorDet a₁ a₂ b₁' b₂' = 0`, perturbing the two channels along
any non-collinear direction `(c_a, c_b)` (`c_a * b₂' - a₂ * c_b ≠ 0`) by scale `α ≠ 0` of the
concrete `(M2)` second-jet feature `m2XorCurvFeature W z_2` at the automatically guaranteed
active center `z_2 = z_star + (r + 1) * W.h`:
1. Breaks collinearity strictly (`D' ≠ 0`) with exact identity
   `D' = (α / 2) * (c_a * b₂' - a₂ * c_b) * jet2 W.σ W.h z_2` and quantitative `(M2)` lower bound
   `(|α| / 2) * |c_a * b₂' - a₂ * c_b| * (W.κ_wave / 2^(W.k_star - 2)) ≤ |D'|`.
2. Immediately discharges Case A on `{±1}²`: unique exact XOR separation for every margin `γ`
   and `parityLogisticRisk < ε_goal` for every `ε_goal > 0`. -/
theorem xor_caseC_m2_second_jet_breaks_collinearity (W : OrderKJetMotherWavelet)
    {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {a₁ a₂ b₁' b₂' c_a c_b α : ℝ}
    (hD : xorDet a₁ a₂ b₁' b₂' = 0)
    (hnoncol : c_a * b₂' - a₂ * c_b ≠ 0) (hα : α ≠ 0) :
    ∃ r ≤ W.k_star - 2,
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      let a₁' : ℝ := a₁ + α * c_a * (jet2 W.σ W.h z_2 / 2)
      let b₁'' : ℝ := b₁' + α * c_b * (jet2 W.σ W.h z_2 / 2)
      xorDet a₁' a₂ b₁'' b₂' = (α / 2) * (c_a * b₂' - a₂ * c_b) * jet2 W.σ W.h z_2 ∧
      (|α| / 2) * |c_a * b₂' - a₂ * c_b| * (W.κ_wave / (2 : ℝ) ^ (W.k_star - 2)) ≤
        |xorDet a₁' a₂ b₁'' b₂'| ∧
      xorDet a₁' a₂ b₁'' b₂' ≠ 0 ∧
      (∀ (φ₁ φ₂ : (Fin 2 → ℝ) → ℝ), IsXorOrbitPair φ₁ φ₂ a₁ a₂ b₁' b₂' →
        let φ₁' : (Fin 2 → ℝ) → ℝ := fun x => φ₁ x + α * c_a * m2XorCurvFeature W z_2 x
        let φ₂' : (Fin 2 → ℝ) → ℝ := fun x => φ₂ x + α * c_b * m2XorCurvFeature W z_2 x
        (∀ γ : ℝ, ∃! w : ℝ × ℝ, ∀ k : Fin 4,
          paritySign k * (w.1 * φ₁' (parityInput k) + w.2 * φ₂' (parityInput k)) = γ) ∧
        (∀ ε_goal : ℝ, 0 < ε_goal → ∃ w : ℝ × ℝ,
          parityLogisticRisk (fun x => w.1 * φ₁' x + w.2 * φ₂' x) < ε_goal)) := by
  obtain ⟨r, hr_le, hjet2⟩ := (W.automatic_twoJet_and_arbitrary_depth_escape hz_star).1
  refine ⟨r, hr_le, ?_⟩
  intro z_2 a₁' b₁''
  have hdet_eq : xorDet a₁' a₂ b₁'' b₂' = (α / 2) * (c_a * b₂' - a₂ * c_b) * jet2 W.σ W.h z_2 := by
    dsimp [xorDet, a₁', b₁''] at hD ⊢; linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (W.k_star - 2) := by positivity
  have hlb : (|α| / 2) * |c_a * b₂' - a₂ * c_b| * (W.κ_wave / (2 : ℝ) ^ (W.k_star - 2)) ≤
      |xorDet a₁' a₂ b₁'' b₂'| := by
    rw [hdet_eq, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hjet2 (by positivity)
  have hpos_lb : 0 < (|α| / 2) * |c_a * b₂' - a₂ * c_b| * (W.κ_wave / (2 : ℝ) ^ (W.k_star - 2)) :=
    mul_pos (mul_pos (div_pos (abs_pos.mpr hα) (by norm_num)) (abs_pos.mpr hnoncol))
      (div_pos W.hκ_pos hpow_pos)
  have hD' : xorDet a₁' a₂ b₁'' b₂' ≠ 0 := abs_pos.mp (lt_of_lt_of_le hpos_lb hlb)
  refine ⟨hdet_eq, hlb, hD', fun φ₁ φ₂ horb => ?_⟩
  intro φ₁' φ₂'
  apply xor_caseA_unique_exact_separation hD'
  have hev := m2XorCurvFeature_parity_eval W z_2
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨hφ1, hφ2⟩ := horb.1 k hk
    dsimp only [φ₁', φ₂', a₁', b₁'']
    rw [hφ1, hφ2, hev.1 k hk]; exact ⟨rfl, rfl⟩
  · obtain ⟨hφ1, hφ2⟩ := horb.2 k hk
    dsimp only [φ₁', φ₂']
    rw [hφ1, hφ2, hev.2 k hk]; constructor <;> ring

/-- **Case C Canonical Orthogonal `(M2)` Perturbation Corollary**:
For EVERY Case C state (`D = 0 ∧ (a₂ ≠ 0 ∨ b₂' ≠ 0)`), choosing the canonical orthogonal direction
`(c_a, c_b) = (b₂', -a₂)` yields `c_a * b₂' - a₂ * c_b = a₂ ^ 2 + b₂' ^ 2 > 0` uniformly across
both subcases, breaking collinearity with `|D'| ≥ (|α| / 2) * (a₂ ^ 2 + b₂' ^ 2) * (κ_wave / 2^(k_* - 2))`. -/
theorem xor_caseC_canonical_m2_escape (W : OrderKJetMotherWavelet)
    {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {a₁ a₂ b₁' b₂' α : ℝ}
    (hD : xorDet a₁ a₂ b₁' b₂' = 0) (hrow : a₂ ≠ 0 ∨ b₂' ≠ 0) (hα : α ≠ 0) :
    ∃ r ≤ W.k_star - 2,
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      let a₁' : ℝ := a₁ + α * b₂' * (jet2 W.σ W.h z_2 / 2)
      let b₁'' : ℝ := b₁' + α * (-a₂) * (jet2 W.σ W.h z_2 / 2)
      (|α| / 2) * (a₂ ^ 2 + b₂' ^ 2) * (W.κ_wave / (2 : ℝ) ^ (W.k_star - 2)) ≤
        |xorDet a₁' a₂ b₁'' b₂'| ∧
      xorDet a₁' a₂ b₁'' b₂' ≠ 0 := by
  have hsq_pos : 0 < a₂ ^ 2 + b₂' ^ 2 := by
    rcases hrow with ha₂ | hb₂
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha₂) (sq_nonneg b₂')
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a₂) (sq_pos_of_ne_zero hb₂)
  have hnoncol : b₂' * b₂' - a₂ * (-a₂) ≠ 0 := by linarith
  obtain ⟨r, hr_le, _, hlb, hD', _⟩ :=
    xor_caseC_m2_second_jet_breaks_collinearity W hz_star hD hnoncol hα
  refine ⟨r, hr_le, ?_, hD'⟩
  have heq : |b₂' * b₂' - a₂ * (-a₂)| = a₂ ^ 2 + b₂' ^ 2 := by
    rw [show b₂' * b₂' - a₂ * (-a₂) = a₂ ^ 2 + b₂' ^ 2 by ring, abs_of_pos hsq_pos]
  rw [heq] at hlb
  exact hlb

end
end Paper.Chapters.Ch17_NecessitySufficiency.XORCaseBCResolution
