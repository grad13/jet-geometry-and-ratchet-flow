module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic
public import Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
public import Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity

/-!
# BareRandomInit.Core: Uniform Finite Probability, Chernoff & Paley-Zygmund
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le dotProduct_le_vecNorm_mul)
open Paper.Library.Common.LinearAlgebra (frobSq)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Finite Uniform Counting Probability & Expectation (`0` `MeasureTheory`) -/

/-- Uniform counting probability `|univ.filter P| / |Ω|` on a finite type `Ω`. -/
def unifProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  ((@Finset.filter Ω P (Classical.decPred P) Finset.univ).card : ℝ) / (Fintype.card Ω : ℝ)

lemma unifProb_eq_card_filter {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    unifProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold unifProb
  rw [congrArg Finset.card (@Finset.filter_congr Ω P P (Classical.decPred P) _ Finset.univ (fun _ _ => Iff.rfl))]

/-- Uniform expectation `(∑_ω X(ω)) / |Ω|` on a finite type `Ω`. -/
def unifExpect {Ω : Type*} [Fintype Ω] (X : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, X ω) / (Fintype.card Ω : ℝ)

lemma unifProb_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    0 ≤ unifProb P := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma unifProb_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    unifProb P ≤ 1 := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [unifProb_eq_card_filter, div_le_one hpos]
  exact_mod_cast Finset.card_le_univ (Finset.univ.filter P)

lemma unifProb_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    (hPQ : ∀ ω, P ω → Q ω) : unifProb P ≤ unifProb Q := by
  classical
  rw [unifProb_eq_card_filter, unifProb_eq_card_filter]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun ω hω =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hPQ ω (Finset.mem_filter.mp hω).2⟩)

lemma unifProb_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    unifProb (fun ω => ¬ P ω) = 1 - unifProb P := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : (Finset.univ.filter P).card + (Finset.univ.filter (fun ω => ¬ P ω)).card =
      Fintype.card Ω := by
    simpa using Finset.sum_filter_add_sum_filter_not (s := Finset.univ) P (fun _ : Ω => (1 : ℕ))
  have hreal : ((Finset.univ.filter P).card : ℝ) +
      ((Finset.univ.filter (fun ω => ¬ P ω)).card : ℝ) = (Fintype.card Ω : ℝ) := by
    exact_mod_cast hcard
  rw [unifProb_eq_card_filter, unifProb_eq_card_filter]; field_simp [hpos.ne']; linarith

lemma unifProb_or_le {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) :
    unifProb (fun ω => P ω ∨ Q ω) ≤ unifProb P + unifProb Q := by
  classical
  rw [unifProb_eq_card_filter, unifProb_eq_card_filter, unifProb_eq_card_filter, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (fun ω => P ω ∨ Q ω) ⊆
      Finset.univ.filter P ∪ Finset.univ.filter Q := fun ω hω => by
    rcases (Finset.mem_filter.mp hω).2 with hp | hq
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
  have hnat := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact (Nat.cast_le.mpr hnat).trans_eq (Nat.cast_add _ _)

lemma unifProb_exists_fin_le {Ω : Type*} [Fintype Ω] :
    ∀ {k : ℕ} (P : Fin k → Ω → Prop),
      unifProb (fun ω => ∃ i : Fin k, P i ω) ≤ ∑ i : Fin k, unifProb (P i)
  | 0, P => by
      classical
      rw [unifProb_eq_card_filter]
      have hemp : Finset.univ.filter (fun ω : Ω => ∃ i : Fin 0, P i ω) = ∅ := by
        ext ω; simp
      rw [hemp]; simp
  | k + 1, P => by
      have hcov : ∀ ω : Ω, (∃ i : Fin (k + 1), P i ω) → P 0 ω ∨ (∃ j : Fin k, P j.succ ω) :=
        fun _ ⟨i, hi⟩ => Fin.cases (fun h0 => Or.inl h0) (fun j hj => Or.inr ⟨j, hj⟩) i hi
      rw [Fin.sum_univ_succ]
      linarith [unifProb_mono hcov,
        unifProb_or_le (P 0) (fun ω => ∃ j : Fin k, P j.succ ω),
        unifProb_exists_fin_le (fun j => P j.succ)]

lemma unifProb_and_ge_sub_not {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P Q : Ω → Prop) :
    unifProb P - unifProb (fun ω => ¬ Q ω) ≤ unifProb (fun ω => P ω ∧ Q ω) := by
  classical
  have hcov : ∀ ω, P ω → (P ω ∧ Q ω) ∨ ¬ Q ω := fun ω hp =>
    if hq : Q ω then Or.inl ⟨hp, hq⟩ else Or.inr hq
  linarith [(unifProb_mono hcov).trans (unifProb_or_le (fun ω => P ω ∧ Q ω) (fun ω => ¬ Q ω))]

/-- Exponential Chernoff–Markov bound on a finite uniform space. -/
theorem unifProb_chernoff_exp_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) {τ l : ℝ} (hl : 0 ≤ l) :
    unifProb (fun ω => τ ≤ X ω) ≤
      Real.exp (-(l * τ)) * unifExpect (fun ω => Real.exp (l * X ω)) := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let S := Finset.univ.filter (fun ω : Ω => τ ≤ X ω)
  have hsum : (S.card : ℝ) * Real.exp (l * τ) ≤ ∑ ω : Ω, Real.exp (l * X ω) := by
    calc (S.card : ℝ) * Real.exp (l * τ) = ∑ _ω ∈ S, Real.exp (l * τ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ S, Real.exp (l * X ω) := Finset.sum_le_sum fun ω hω =>
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 hl)
      _ ≤ ∑ ω : Ω, Real.exp (l * X ω) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
  rw [unifProb_eq_card_filter]; unfold unifExpect
  have hmul := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-(l * τ))).le
  rw [← mul_assoc, mul_comm (Real.exp (-(l * τ))) (S.card : ℝ), mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact (div_le_div_of_nonneg_right hmul hcard.le).trans_eq (mul_div_assoc _ _ _)

/-- Second-moment Markov / Chebyshev bound `ℙ[|X| ≥ τ] ≤ 𝔼[X²] / τ²`. -/
theorem unifProb_second_moment_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    unifProb (fun ω => τ ≤ |X ω|) ≤ unifExpect (fun ω => (X ω) ^ 2) / τ ^ 2 := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let S := Finset.univ.filter (fun ω : Ω => τ ≤ |X ω|)
  have hsum : (S.card : ℝ) * τ ^ 2 ≤ ∑ ω : Ω, (X ω) ^ 2 := by
    calc (S.card : ℝ) * τ ^ 2 = ∑ _ω ∈ S, τ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ S, (X ω) ^ 2 := Finset.sum_le_sum fun ω hω =>
            (pow_le_pow_left₀ hτ.le (Finset.mem_filter.mp hω).2 2).trans_eq (sq_abs _)
      _ ≤ ∑ ω : Ω, (X ω) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  rw [unifProb_eq_card_filter]; unfold unifExpect
  rw [le_div_iff₀ (sq_pos_of_pos hτ), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hsum hcard.le

/-- **Finite Paley–Zygmund Lower Bound**: if `Z ≥ 0`, `𝔼[Z] = μ > 0`, and `𝔼[Z²] ≤ C₄ μ²`,
then `ℙ[Z ≥ μ / 2] ≥ 1 / (4 C₄)`. -/
theorem unifProb_paley_zygmund_half {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Z : Ω → ℝ) {μ C_4 : ℝ} (hμ : 0 < μ) (hC4 : 0 < C_4)
    (_hZ_nn : ∀ ω, 0 ≤ Z ω) (hmean : unifExpect Z = μ)
    (hmom2 : unifExpect (fun ω => (Z ω) ^ 2) ≤ C_4 * μ ^ 2) :
    1 / (4 * C_4) ≤ unifProb (fun ω => μ / 2 ≤ Z ω) := by
  classical
  have hN : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set N : ℝ := (Fintype.card Ω : ℝ)
  let A := Finset.univ.filter (fun ω : Ω => μ / 2 ≤ Z ω)
  let Ac := Finset.univ.filter (fun ω : Ω => ¬ (μ / 2 ≤ Z ω))
  have hsplit : ∑ ω : Ω, Z ω = (∑ ω ∈ A, Z ω) + ∑ ω ∈ Ac, Z ω :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Ω => μ / 2 ≤ Z ω) Z).symm
  have hsum_eq : ∑ ω : Ω, Z ω = N * μ := ((div_eq_iff hN.ne').mp hmean).trans (mul_comm _ _)
  have hAc_le : ∑ ω ∈ Ac, Z ω ≤ N * (μ / 2) := by
    calc ∑ ω ∈ Ac, Z ω ≤ ∑ _ω ∈ Ac, (μ / 2) := Finset.sum_le_sum fun ω hω =>
            le_of_not_ge (Finset.mem_filter.mp hω).2
      _ = (Ac.card : ℝ) * (μ / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (μ / 2) := mul_le_mul_of_nonneg_right
            (by dsimp [N]; exact_mod_cast Finset.card_le_univ Ac) (by positivity)
  have hA_lb : N * (μ / 2) ≤ ∑ ω ∈ A, Z ω := by linarith
  have hcs : (∑ ω ∈ A, Z ω) ^ 2 ≤ (A.card : ℝ) * ∑ ω : Ω, (Z ω) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) Z
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_univ_sum_of_nonneg fun ω => sq_nonneg (Z ω)) (Nat.cast_nonneg _))
  have hsum2_ub : ∑ ω : Ω, (Z ω) ^ 2 ≤ N * (C_4 * μ ^ 2) := by
    unfold unifExpect at hmom2
    have hm := mul_le_mul_of_nonneg_left hmom2 hN.le
    rwa [mul_div_cancel₀ _ hN.ne'] at hm
  have hsq : (N * (μ / 2)) ^ 2 ≤ (A.card : ℝ) * (N * (C_4 * μ ^ 2)) :=
    (pow_le_pow_left₀ (by positivity) hA_lb 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hsum2_ub (Nat.cast_nonneg _)))
  rw [unifProb_eq_card_filter, div_le_div_iff₀ (by positivity) hN]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < N * μ ^ 2)
  nlinarith

end
end Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
