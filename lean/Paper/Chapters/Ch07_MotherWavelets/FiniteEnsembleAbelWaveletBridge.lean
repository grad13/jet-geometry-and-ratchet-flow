module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.Common.LinearAlgebra
import Mathlib.Tactic

/-!
# `Paper.Chapters.Ch07_MotherWavelets.FiniteEnsembleAbelWaveletBridge`

Purely algebraic, limit-free (`0` `MeasureTheory`, `0` `Filter.Tendsto`, `0` `HasDerivAt`,
`0` `sSup`, `0` `Real.exp`) formalization of:
1. **Section 1**: Finite-sum Abel summation bridge from pointwise exact-slope `σ'` ensembles
   to exact finite-width wavelets `jetK σ h k` (binomial identity, finite-lattice Abel summation,
   ReLU single-crossing-cell bridge, general-`σ` finite-scale slope bridge, and `(M2)` corollary).
2. **Section 2 (Vestige ⑦)**: Finite subspace restriction `Q_y L_DAG Q_y` replacing Mosco `γ → ∞`.
-/

@[expose] public section
namespace Paper.Chapters.Ch07_MotherWavelets.FiniteEnsembleAbelWaveletBridge

open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.Common.LinearAlgebra
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Finite-Sum Abel Summation Bridge (`σ'` Ensemble → Wavelet `Δ_h^{(k)} σ`) -/

/-- Pointwise ReLU subgradient `1_{z > 0}`. -/
def reluSubgrad (z : ℝ) : ℝ := if 0 < z then (1 : ℝ) else 0
/-- Forward shifted difference of two ReLU units `max 0 (z + h) - max 0 z`. -/
def reluDiff (h z : ℝ) : ℝ := max 0 (z + h) - max 0 z
/-- `k`-th order alternating binomial ensemble weights `(-1)^(k - j) * C(k, j)`. -/
def binomWeight (k : ℕ) (j : Fin (k + 1)) : ℝ := (-1 : ℝ) ^ (k - j.val) * (Nat.choose k j.val : ℝ)
/-- Uniform `M`-neuron bias-grid pointwise-slope ensemble sum `(h / M) * ∑_{j < M} g(z + j * (h / M))`. -/
def slopeEnsembleSum (g : ℝ → ℝ) (h : ℝ) (M : ℕ) (z : ℝ) : ℝ :=
  (h / (M : ℝ)) * ∑ j ∈ Finset.range M, g (z + (j : ℝ) * (h / (M : ℝ)))

/-- `reluDiff` coincides with `M1`'s `delta1 relu` and `M2`'s `jetK (max 0) h 1`. -/
lemma reluDiff_eq_delta1_relu_and_jetK_one (h z : ℝ) :
    reluDiff h z = delta1 relu h z ∧ reluDiff h z = jetK (fun u => max 0 u) h 1 z :=
  ⟨by simp only [reluDiff, delta1, relu, max_comm], rfl⟩

private lemma binomWeight_range_sum_eq_jetK (σ : ℝ → ℝ) (h : ℝ) :
    ∀ (k : ℕ) (z : ℝ),
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * σ (z + (j : ℝ) * h) =
        jetK σ h k z
  | 0, z => by simp [jetK]
  | k + 1, z => by
    rw [Finset.sum_range_succ']
    have hsplit :
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k + 1 - (j + 1)) * (Nat.choose (k + 1) (j + 1) : ℝ) * σ (z + ((j + 1 : ℕ) : ℝ) * h) =
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * σ ((z + h) + (j : ℝ) * h)) +
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k (j + 1) : ℝ) * σ (z + ((j + 1 : ℕ) : ℝ) * h)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add,
        show z + ((j + 1 : ℕ) : ℝ) * h = (z + h) + (j : ℝ) * h by push_cast; ring]; ring
    have htail :
        (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k (j + 1) : ℝ) * σ (z + ((j + 1 : ℕ) : ℝ) * h)) +
          (-1 : ℝ) ^ (k + 1 - 0) * (Nat.choose (k + 1) 0 : ℝ) * σ (z + ((0 : ℕ) : ℝ) * h) =
        -(∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * σ (z + (j : ℝ) * h)) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero,
        mul_zero, zero_mul, add_zero]
      have hneg :
          ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (k - j) * (Nat.choose k (j + 1) : ℝ) * σ (z + ((j + 1 : ℕ) : ℝ) * h) =
          -(∑ j ∈ Finset.range k, (-1 : ℝ) ^ (k - (j + 1)) * (Nat.choose k (j + 1) : ℝ) * σ (z + ((j + 1 : ℕ) : ℝ) * h)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < k := Finset.mem_range.mp hj
        rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ]; ring
      rw [hneg, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, pow_succ]; ring
    rw [hsplit, add_assoc, htail, binomWeight_range_sum_eq_jetK σ h k (z + h),
      binomWeight_range_sum_eq_jetK σ h k z, ← sub_eq_add_neg]; rfl

/-- **Exact `k`-th Order Alternating Binomial Ensemble Identity**:
`∑_{j=0}^k binomWeight k j * σ(z + j h) = jetK σ h k z`. -/
theorem binomWeight_sum_eq_jetK (σ : ℝ → ℝ) (h : ℝ) (k : ℕ) (z : ℝ) :
    ∑ j : Fin (k + 1), binomWeight k j * σ (z + (j.val : ℝ) * h) = jetK σ h k z := by
  simpa [binomWeight] using
    (Fin.sum_univ_eq_sum_range
      (fun j => (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * σ (z + (j : ℝ) * h)) (k + 1)).trans
      (binomWeight_range_sum_eq_jetK σ h k z)

/-- **Exact Abel Summation by Parts on a Finite `M`-Neuron Bias Lattice** (zero integrals/limits). -/
theorem abel_summation_finite_lattice (a b : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range M, a j * (b (j + 1) - b j) =
      a M * b M - a 0 * b 0 - ∑ j ∈ Finset.range M, (a (j + 1) - a j) * b (j + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

/-- Composition law `jetK (jetK σ h a) h b z = jetK σ h (a + b) z`. -/
lemma jetK_jetK_eq_add (σ : ℝ → ℝ) (h : ℝ) (a : ℕ) :
    ∀ (b : ℕ) (z : ℝ), jetK (jetK σ h a) h b z = jetK σ h (a + b) z
  | 0, _ => rfl
  | b + 1, z => by
    change jetK (jetK σ h a) h b (z + h) - jetK (jetK σ h a) h b z =
      jetK σ h (a + b) (z + h) - jetK σ h (a + b) z
    rw [jetK_jetK_eq_add σ h a b (z + h), jetK_jetK_eq_add σ h a b z]

/-- Stability of `jetK`: `∀ u, |F u - G u| ≤ E` implies `|Δ_h^m F z - Δ_h^m G z| ≤ 2^m E`. -/
lemma jetK_sub_abs_le {F G : ℝ → ℝ} {h E : ℝ} (hFG : ∀ u : ℝ, |F u - G u| ≤ E) :
    ∀ (m : ℕ) (z : ℝ), |jetK F h m z - jetK G h m z| ≤ (2 : ℝ) ^ m * E
  | 0, z => by simpa [jetK] using hFG z
  | m + 1, z => by
    rw [show jetK F h (m + 1) z - jetK G h (m + 1) z =
        (jetK F h m (z + h) - jetK G h m (z + h)) - (jetK F h m z - jetK G h m z) by
      simp only [jetK]; ring]
    calc |(jetK F h m (z + h) - jetK G h m (z + h)) - (jetK F h m z - jetK G h m z)|
        ≤ |jetK F h m (z + h) - jetK G h m (z + h)| + |jetK F h m z - jetK G h m z| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ m * E + (2 : ℝ) ^ m * E :=
          add_le_add (jetK_sub_abs_le hFG m (z + h)) (jetK_sub_abs_le hFG m z)
      _ = (2 : ℝ) ^ (m + 1) * E := by rw [pow_succ]; ring

/-- Double-sum expansion showing `jetK (slopeEnsembleSum g h M) h m` is an explicit finite
alternating-binomial ensemble of pointwise slope evaluations `g`. -/
lemma jetK_slopeEnsembleSum_eq (g : ℝ → ℝ) (h : ℝ) (M m : ℕ) (z : ℝ) :
    jetK (slopeEnsembleSum g h M) h m z =
      (h / (M : ℝ)) * ∑ j ∈ Finset.range M,
        ∑ i : Fin (m + 1), binomWeight m i * g (z + (i.val : ℝ) * h + (j : ℝ) * (h / (M : ℝ))) := by
  rw [← binomWeight_sum_eq_jetK (slopeEnsembleSum g h M) h m z]
  unfold slopeEnsembleSum
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_comm (binomWeight m i), mul_assoc, Finset.mul_sum]

private lemma relu_cell_error_cases {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    let e := δ * reluSubgrad u - (max 0 (u + δ) - max 0 u)
    (¬ (u ≤ 0 ∧ 0 < u + δ) → e = 0) ∧
    ((u ≤ 0 ∧ 0 < u + δ) → e = -(u + δ) ∧ -δ ≤ e ∧ e ≤ 0 ∧ |e| ≤ δ) := by
  intro e
  refine ⟨fun hnot => ?_, fun ⟨hu0, hud⟩ => ?_⟩
  · dsimp only [e, reluSubgrad]; split_ifs with hpos
    · rw [max_eq_right (by linarith : 0 ≤ u + δ), max_eq_right hpos.le]; ring
    · have hu_le : u ≤ 0 := not_lt.mp hpos
      rw [max_eq_left (not_lt.mp fun hlt => hnot ⟨hu_le, hlt⟩), max_eq_left hu_le]; ring
  · have heq : e = -(u + δ) := by
      dsimp only [e, reluSubgrad]; simp only [not_lt.mpr hu0, ↓reduceIte]
      rw [max_eq_right hud.le, max_eq_left hu0]; ring
    exact ⟨heq, by linarith, by linarith, by rw [heq, abs_neg, abs_of_pos hud]; linarith⟩

/-- **Exact Single-Crossing-Cell Fundamental Theorem for ReLU Pointwise Slope**:
On a uniform `M`-point bias grid (`δ = h / M`), at most one cell crosses `0`; outside that unique
cell every discrete increment matches `δ * reluSubgrad` identically, giving exact crossing-cell
correction and the sharp one-sided bound `0 ≤ reluDiff - sum ≤ δ`. -/
theorem relu_slope_grid_exact_error {M : ℕ} (hM : 1 ≤ M) {h : ℝ} (hh : 0 < h) (z : ℝ) :
    let δ : ℝ := h / (M : ℝ)
    let S : Finset ℕ := open Classical in
      (Finset.range M).filter (fun j : ℕ => z + (j : ℝ) * δ ≤ 0 ∧ 0 < z + ((j + 1 : ℕ) : ℝ) * δ)
    S.card ≤ 1 ∧
      slopeEnsembleSum reluSubgrad h M z + ∑ j ∈ S, (z + ((j + 1 : ℕ) : ℝ) * δ) = reluDiff h z ∧
      (0 ≤ reluDiff h z - slopeEnsembleSum reluSubgrad h M z ∧
        reluDiff h z - slopeEnsembleSum reluSubgrad h M z ≤ δ) ∧
      |slopeEnsembleSum reluSubgrad h M z - reluDiff h z| ≤ δ ∧
      ((z ≤ -h ∨ 0 < z) → slopeEnsembleSum reluSubgrad h M z = reluDiff h z) := by
  classical
  intro δ S
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hδ_pos : 0 < δ := div_pos hh hM_pos
  have hMδ : (M : ℝ) * δ = h := mul_div_cancel₀ h hM_pos.ne'
  let e : ℕ → ℝ := fun j =>
    δ * reluSubgrad (z + (j : ℝ) * δ) -
      (max 0 (z + ((j + 1 : ℕ) : ℝ) * δ) - max 0 (z + (j : ℝ) * δ))
  have htel : slopeEnsembleSum reluSubgrad h M z - reluDiff h z = ∑ j ∈ Finset.range M, e j := by
    have hsub : ∑ j ∈ Finset.range M,
        (max 0 (z + ((j + 1 : ℕ) : ℝ) * δ) - max 0 (z + (j : ℝ) * δ)) = reluDiff h z := by
      rw [Finset.sum_range_sub (fun j => max 0 (z + (j : ℝ) * δ)) M]; simp [reluDiff, hMδ]
    dsimp only [e, slopeEnsembleSum]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsub]
  have hstep : ∀ j : ℕ, z + ((j + 1 : ℕ) : ℝ) * δ = (z + (j : ℝ) * δ) + δ := fun j => by
    push_cast; ring
  have hS_card : S.card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => by
    obtain ⟨_, h₁a, h₁b⟩ := Finset.mem_filter.mp hj₁
    obtain ⟨_, h₂a, h₂b⟩ := Finset.mem_filter.mp hj₂
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · have hle : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      linarith [mul_le_mul_of_nonneg_right hle hδ_pos.le]
    · exact heq
    · have hle : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      linarith [mul_le_mul_of_nonneg_right hle hδ_pos.le]
  have hsum_filt : ∑ j ∈ Finset.range M, e j = ∑ j ∈ S, e j := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M)
      (fun j : ℕ => z + (j : ℝ) * δ ≤ 0 ∧ 0 < z + ((j + 1 : ℕ) : ℝ) * δ) e]
    have hzero : ∑ j ∈ (Finset.range M).filter
        (fun j : ℕ => ¬ (z + (j : ℝ) * δ ≤ 0 ∧ 0 < z + ((j + 1 : ℕ) : ℝ) * δ)), e j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hnot := (Finset.mem_filter.mp hj).2
        dsimp only [e]; rw [hstep j] at hnot ⊢
        exact (relu_cell_error_cases hδ_pos (z + (j : ℝ) * δ)).1 hnot
    rw [hzero, add_zero]
  have he_on_S : ∀ j ∈ S, e j = -(z + ((j + 1 : ℕ) : ℝ) * δ) ∧ -δ ≤ e j ∧ e j ≤ 0 := fun j hj => by
    have hcross := (Finset.mem_filter.mp hj).2
    dsimp only [e]; rw [hstep j] at hcross ⊢
    obtain ⟨h1, h2, h3, _⟩ := (relu_cell_error_cases hδ_pos (z + (j : ℝ) * δ)).2 hcross
    exact ⟨h1, h2, h3⟩
  have hcorr : slopeEnsembleSum reluSubgrad h M z +
      ∑ j ∈ S, (z + ((j + 1 : ℕ) : ℝ) * δ) = reluDiff h z := by
    have hsum_neg : ∑ j ∈ S, e j = -(∑ j ∈ S, (z + ((j + 1 : ℕ) : ℝ) * δ)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j hj => (he_on_S j hj).1
    linarith [htel, hsum_filt, hsum_neg]
  have hsum_le0 : ∑ j ∈ S, e j ≤ 0 := Finset.sum_nonpos fun j hj => (he_on_S j hj).2.2
  have hsum_ge : -δ ≤ ∑ j ∈ S, e j := by
    have h1 : (S.card : ℝ) * (-δ) ≤ ∑ j ∈ S, e j := by
      simpa using Finset.sum_le_sum fun j hj => (he_on_S j hj).2.1
    have hcard_le : (S.card : ℝ) ≤ 1 := by exact_mod_cast hS_card
    nlinarith
  have hdiff_bounds : 0 ≤ reluDiff h z - slopeEnsembleSum reluSubgrad h M z ∧
      reluDiff h z - slopeEnsembleSum reluSubgrad h M z ≤ δ :=
    ⟨by linarith [htel, hsum_filt, hsum_le0], by linarith [htel, hsum_filt, hsum_ge]⟩
  have hexact : (z ≤ -h ∨ 0 < z) → slopeEnsembleSum reluSubgrad h M z = reluDiff h z := by
    intro hside
    have hS_empty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
      obtain ⟨hjM, hle0, hgt0⟩ := Finset.mem_filter.mp hj
      rcases hside with hneg | hpos
      · have hleM : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hjM)
        linarith [mul_le_mul_of_nonneg_right hleM hδ_pos.le, hMδ]
      · linarith [mul_nonneg (Nat.cast_nonneg j) hδ_pos.le]
    simpa [hS_empty] using hcorr
  exact ⟨hS_card, hcorr, hdiff_bounds,
    abs_le.mpr ⟨by linarith [hdiff_bounds.2], by linarith [hdiff_bounds.1]⟩, hexact⟩

/-- **Finite-Ensemble Pointwise ReLU Slope → Exact `k`-th Order Wavelet Bridge**:
A finite `M`-neuron ensemble running pointwise exact-slope `reluSubgrad` reproduces the exact
finite-width ReLU wavelet `jetK (max 0) h k z` to accuracy `2^(k - 1) * (h / M)` for every `k ≥ 1`
(explicitly `δ`, `2δ`, `4δ` for `k = 1, 2, 3`), with zero `h → 0` derivative limit. -/
theorem relu_pointwise_slope_ensemble_to_wavelet
    {M : ℕ} (hM : 1 ≤ M) {h : ℝ} (hh : 0 < h) :
    let δ : ℝ := h / (M : ℝ)
    (∀ z : ℝ, |δ * (∑ j ∈ Finset.range M, reluSubgrad (z + (j : ℝ) * δ)) -
        (max 0 (z + h) - max 0 z)| ≤ δ) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ z : ℝ,
      |jetK (slopeEnsembleSum reluSubgrad h M) h (k - 1) z -
        jetK (fun u => max 0 u) h k z| ≤ (2 : ℝ) ^ (k - 1) * δ) ∧
    (∀ z : ℝ, |δ * (∑ j ∈ Finset.range M,
          (reluSubgrad (z + h + (j : ℝ) * δ) - reluSubgrad (z + (j : ℝ) * δ))) -
        jetK (fun u => max 0 u) h 2 z| ≤ 2 * δ) ∧
    (∀ z : ℝ, |δ * (∑ j ∈ Finset.range M,
          (reluSubgrad (z + 2 * h + (j : ℝ) * δ) - 2 * reluSubgrad (z + h + (j : ℝ) * δ) +
            reluSubgrad (z + (j : ℝ) * δ))) -
        jetK (fun u => max 0 u) h 3 z| ≤ 4 * δ) := by
  intro δ
  have h1 : ∀ u : ℝ, |slopeEnsembleSum reluSubgrad h M u - jetK (fun t => max 0 t) h 1 u| ≤ δ :=
    fun u => (relu_slope_grid_exact_error hM hh u).2.2.2.1
  have hk : ∀ (k : ℕ), 1 ≤ k → ∀ z : ℝ,
      |jetK (slopeEnsembleSum reluSubgrad h M) h (k - 1) z -
        jetK (fun u => max 0 u) h k z| ≤ (2 : ℝ) ^ (k - 1) * δ := fun k hk1 z => by
    rw [← (by rw [jetK_jetK_eq_add, show 1 + (k - 1) = k by omega] :
      jetK (jetK (fun u => max 0 u) h 1) h (k - 1) z = jetK (fun u => max 0 u) h k z)]
    exact jetK_sub_abs_le h1 (k - 1) z
  refine ⟨h1, hk, fun z => ?_, fun z => ?_⟩
  · have hrew : jetK (slopeEnsembleSum reluSubgrad h M) h 1 z = δ * ∑ j ∈ Finset.range M,
        (reluSubgrad (z + h + (j : ℝ) * δ) - reluSubgrad (z + (j : ℝ) * δ)) := by
      simp only [jetK, slopeEnsembleSum, δ, Finset.sum_sub_distrib, mul_sub]
    simpa [hrew] using hk 2 (by omega) z
  · have hrew : jetK (slopeEnsembleSum reluSubgrad h M) h 2 z = δ * ∑ j ∈ Finset.range M,
        (reluSubgrad (z + 2 * h + (j : ℝ) * δ) - 2 * reluSubgrad (z + h + (j : ℝ) * δ) +
          reluSubgrad (z + (j : ℝ) * δ)) := by
      simp only [jetK, slopeEnsembleSum, δ, show z + h + h = z + 2 * h by ring]
      rw [← mul_sub, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    have h3 := hk 3 (by omega) z
    rw [hrew, show (2 : ℝ) ^ (3 - 1) * δ = 4 * δ by norm_num] at h3; exact h3

/-- **General-`σ` Finite-Scale Secant-to-Slope Wavelet Bridge**:
For ANY `σ, g : ℝ → ℝ` satisfying the calculus-free finite-scale slope bracket
`|δ * g u - (σ (u + δ) - σ u)| ≤ (L_1 / 2) * δ²`, the `M`-neuron pointwise-slope ensemble reproduces
`σ(z + h) - σ(z)` to accuracy `(L_1 / 2) * h * δ` and every order-`k` (`k ≥ 2`) wavelet
`jetK σ h k z` to accuracy `2^(k - 2) * L_1 * h * δ`. -/
theorem general_secant_to_slope_wavelet_bridge
    (σ g : ℝ → ℝ) {M : ℕ} (hM : 1 ≤ M) (h L_1 : ℝ)
    (hbrack : ∀ u : ℝ, |(h / (M : ℝ)) * g u - (σ (u + (h / (M : ℝ))) - σ u)| ≤
      (L_1 / 2) * (h / (M : ℝ)) ^ 2) :
    let δ : ℝ := h / (M : ℝ)
    (∀ z : ℝ, |δ * (∑ j ∈ Finset.range M, g (z + (j : ℝ) * δ)) - (σ (z + h) - σ z)| ≤
        (L_1 / 2) * h * δ) ∧
    (∀ (k : ℕ), 2 ≤ k → ∀ z : ℝ,
      |jetK (slopeEnsembleSum g h M) h (k - 1) z - jetK σ h k z| ≤
        (2 : ℝ) ^ (k - 2) * L_1 * h * δ) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ z : ℝ,
      |δ * (∑ j ∈ Finset.range M,
          ∑ i : Fin (m + 1), binomWeight m i * g (z + (i.val : ℝ) * h + (j : ℝ) * δ)) -
        jetK σ h (m + 1) z| ≤ (2 : ℝ) ^ (m - 1) * L_1 * h * δ) := by
  intro δ
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hMδ : (M : ℝ) * δ = h := mul_div_cancel₀ h hM_pos.ne'
  have h1 : ∀ z : ℝ, |slopeEnsembleSum g h M z - jetK σ h 1 z| ≤ (L_1 / 2) * h * δ := fun z => by
    have htel : slopeEnsembleSum g h M z - jetK σ h 1 z = ∑ j ∈ Finset.range M,
        (δ * g (z + (j : ℝ) * δ) - (σ (z + ((j + 1 : ℕ) : ℝ) * δ) - σ (z + (j : ℝ) * δ))) := by
      have hsub : ∑ j ∈ Finset.range M,
          (σ (z + ((j + 1 : ℕ) : ℝ) * δ) - σ (z + (j : ℝ) * δ)) = σ (z + h) - σ z := by
        rw [Finset.sum_range_sub (fun j => σ (z + (j : ℝ) * δ)) M]; simp [hMδ]
      dsimp only [slopeEnsembleSum, jetK]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsub]
    rw [htel]
    calc |∑ j ∈ Finset.range M,
            (δ * g (z + (j : ℝ) * δ) - (σ (z + ((j + 1 : ℕ) : ℝ) * δ) - σ (z + (j : ℝ) * δ)))|
        ≤ ∑ j ∈ Finset.range M,
            |δ * g (z + (j : ℝ) * δ) - (σ (z + ((j + 1 : ℕ) : ℝ) * δ) - σ (z + (j : ℝ) * δ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range M, (L_1 / 2) * δ ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [show z + ((j + 1 : ℕ) : ℝ) * δ = (z + (j : ℝ) * δ) + δ by push_cast; ring]
          exact hbrack (z + (j : ℝ) * δ)
      _ = (M : ℝ) * ((L_1 / 2) * δ ^ 2) := by simp
      _ = (L_1 / 2) * h * δ := by rw [← hMδ]; ring
  have hk : ∀ (k : ℕ), 2 ≤ k → ∀ z : ℝ,
      |jetK (slopeEnsembleSum g h M) h (k - 1) z - jetK σ h k z| ≤
        (2 : ℝ) ^ (k - 2) * L_1 * h * δ := fun k hk2 z => by
    rw [← (by rw [jetK_jetK_eq_add, show 1 + (k - 1) = k by omega] :
      jetK (jetK σ h 1) h (k - 1) z = jetK σ h k z),
      ← (by rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring :
      (2 : ℝ) ^ (k - 1) * ((L_1 / 2) * h * δ) = (2 : ℝ) ^ (k - 2) * L_1 * h * δ)]
    exact jetK_sub_abs_le h1 (k - 1) z
  exact ⟨h1, hk, fun m hm z => by
    simpa [← jetK_slopeEnsembleSum_eq g h M m z, δ] using hk (m + 1) (by omega) z⟩

/-- Direct `(M2)` corollary: every `W : OrderKJetMotherWavelet` (`k_* ≥ 2`) transfers any
finite-scale Lipschitz-slope ensemble `g` directly to `jetK W.σ W.h W.k_star`. -/
theorem OrderKJetMotherWavelet.finite_ensemble_slope_bridge
    (W : OrderKJetMotherWavelet) (g : ℝ → ℝ) {M : ℕ} (hM : 1 ≤ M) {L_1 : ℝ}
    (hbrack : ∀ u : ℝ, |(W.h / (M : ℝ)) * g u - (W.σ (u + (W.h / (M : ℝ))) - W.σ u)| ≤
      (L_1 / 2) * (W.h / (M : ℝ)) ^ 2) (z : ℝ) :
    |jetK (slopeEnsembleSum g W.h M) W.h (W.k_star - 1) z -
      jetK W.σ W.h W.k_star z| ≤ (2 : ℝ) ^ (W.k_star - 2) * L_1 * W.h * (W.h / (M : ℝ)) :=
  (general_secant_to_slope_wavelet_bridge W.σ g hM W.h L_1 hbrack).2.1 W.k_star W.hk_ge_two z

/-! ## Section 2: Finite Subspace Restriction `Q_y L_DAG Q_y` Replacing Mosco `γ → ∞` -/

/-- Matrix quadratic form `uᵀ A u = u ⬝ᵥ (A *ᵥ u)` on `Fin N → ℝ`. -/
def quadForm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) : ℝ := u ⬝ᵥ (A *ᵥ u)
/-- Orthogonal complement projector `P_perp := 1 - Q_y`. -/
def perpProj {N : ℕ} (Q_y : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ := 1 - Q_y
/-- Finite subspace-restricted operator `L_restr := Q_y * L_DAG * Q_y`. -/
def restrictedOp {N : ℕ} (L_DAG Q_y : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ := Q_y * L_DAG * Q_y
/-- Finite-`γ` penalized operator `L_pen(γ) := L_DAG + γ • (1 - Q_y)`. -/
def penalizedOp {N : ℕ} (L_DAG Q_y : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  L_DAG + γ • perpProj Q_y
/-- Constant all-ones vector `1 ∈ ℝ^N`. -/
def onesVec {N : ℕ} : Fin N → ℝ := fun _ => 1

private lemma dotProduct_self_eq_vecNormSq {N : ℕ} (v : Fin N → ℝ) : v ⬝ᵥ v = vecNormSq v :=
  Finset.sum_congr rfl fun _ _ => by ring

private lemma vecNormSq_pos_of_ne_zero {N : ℕ} {v : Fin N → ℝ} (hv : v ≠ 0) : 0 < vecNormSq v := by
  have hex : ∃ i : Fin N, v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (f := fun i => (v i) ^ 2) (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i₀))

private lemma perpProj_symm {N : ℕ} {Q_y : Matrix (Fin N) (Fin N) ℝ} (hQ_sym : Q_yᵀ = Q_y) :
    (perpProj Q_y)ᵀ = perpProj Q_y := by simp [perpProj, hQ_sym]

private lemma perpProj_idem {N : ℕ} {Q_y : Matrix (Fin N) (Fin N) ℝ} (hQ_idem : Q_y * Q_y = Q_y) :
    perpProj Q_y * perpProj Q_y = perpProj Q_y := by
  unfold perpProj
  calc (1 - Q_y) * (1 - Q_y) = 1 - Q_y - Q_y + Q_y * Q_y := by noncomm_ring
    _ = 1 - Q_y := by rw [hQ_idem]; abel

private lemma quadForm_restrictedOp_eq {N : ℕ} (L_DAG Q_y : Matrix (Fin N) (Fin N) ℝ)
    (hQ_sym : Q_yᵀ = Q_y) (v : Fin N → ℝ) :
    quadForm (restrictedOp L_DAG Q_y) v = quadForm L_DAG (Q_y *ᵥ v) := by
  unfold quadForm restrictedOp
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_sym]

private lemma quadForm_penalizedOp_eq {N : ℕ} (L_DAG Q_y : Matrix (Fin N) (Fin N) ℝ)
    (hQ_sym : Q_yᵀ = Q_y) (hQ_idem : Q_y * Q_y = Q_y) (γ : ℝ) (v : Fin N → ℝ) :
    quadForm (penalizedOp L_DAG Q_y γ) v = quadForm L_DAG v + γ * vecNormSq (perpProj Q_y *ᵥ v) := by
  unfold quadForm penalizedOp
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 2
  calc v ⬝ᵥ (perpProj Q_y *ᵥ v)
      = v ⬝ᵥ ((perpProj Q_y * perpProj Q_y) *ᵥ v) := by rw [perpProj_idem hQ_idem]
    _ = v ⬝ᵥ (perpProj Q_y *ᵥ (perpProj Q_y *ᵥ v)) := by rw [Matrix.mulVec_mulVec]
    _ = ((perpProj Q_y)ᵀ *ᵥ v) ⬝ᵥ (perpProj Q_y *ᵥ v) := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = (perpProj Q_y *ᵥ v) ⬝ᵥ (perpProj Q_y *ᵥ v) := by rw [perpProj_symm hQ_sym]
    _ = vecNormSq (perpProj Q_y *ᵥ v) := dotProduct_self_eq_vecNormSq _

/-- **Exact Limit-Free Finite Subspace Restriction Equivalence Replacing Mosco `γ → ∞`**:
For any symmetric PSD `L_DAG` and orthogonal projector `Q_y` (`Q_yᵀ = Q_y`, `Q_y * Q_y = Q_y`),
`L_restr := Q_y * L_DAG * Q_y` gives symmetry, `γ`-independent equality on `V_y := range(Q_y)`,
orthogonal decomposition and PSD, finite-`γ` off-subspace linear growth plus exact `γ`-invariant
Rayleigh quotients on `V_y`, and exact spectral-gap transfer on `V_y ∩ span{1}⊥` (zero `γ → ∞`). -/
theorem finite_subspace_restriction_replaces_mosco
    {N : ℕ} (L_DAG Q_y : Matrix (Fin N) (Fin N) ℝ)
    (hL_sym : L_DAGᵀ = L_DAG) (hL_psd : ∀ u : Fin N → ℝ, 0 ≤ quadForm L_DAG u)
    (hQ_sym : Q_yᵀ = Q_y) (hQ_idem : Q_y * Q_y = Q_y) :
    ((restrictedOp L_DAG Q_y)ᵀ = restrictedOp L_DAG Q_y ∧
      ∀ γ : ℝ, (penalizedOp L_DAG Q_y γ)ᵀ = penalizedOp L_DAG Q_y γ) ∧
    (∀ u : Fin N → ℝ,
      (Q_y *ᵥ u = u ↔ perpProj Q_y *ᵥ u = 0) ∧
      (Q_y *ᵥ u = u → ∀ γ : ℝ,
        quadForm (penalizedOp L_DAG Q_y γ) u = quadForm L_DAG u ∧
        quadForm L_DAG u = quadForm (restrictedOp L_DAG Q_y) u)) ∧
    (∀ v : Fin N → ℝ,
      v = Q_y *ᵥ v + perpProj Q_y *ᵥ v ∧
      (Q_y *ᵥ v) ⬝ᵥ (perpProj Q_y *ᵥ v) = 0 ∧
      vecNormSq v = vecNormSq (Q_y *ᵥ v) + vecNormSq (perpProj Q_y *ᵥ v) ∧
      quadForm (restrictedOp L_DAG Q_y) v = quadForm L_DAG (Q_y *ᵥ v) ∧
      0 ≤ quadForm (restrictedOp L_DAG Q_y) v) ∧
    ((∀ (v : Fin N → ℝ) (γ : ℝ),
        γ * vecNormSq (perpProj Q_y *ᵥ v) ≤ quadForm (penalizedOp L_DAG Q_y γ) v ∧
        (perpProj Q_y *ᵥ v ≠ 0 →
          0 < vecNormSq (perpProj Q_y *ᵥ v) ∧
          ∀ B : ℝ, ∃ γ₀ : ℝ, 0 ≤ γ₀ ∧ B ≤ quadForm (penalizedOp L_DAG Q_y γ₀) v)) ∧
      (∀ u : Fin N → ℝ, Q_y *ᵥ u = u → ∀ γ : ℝ,
        quadForm (restrictedOp L_DAG Q_y) u / (u ⬝ᵥ u) = quadForm L_DAG u / (u ⬝ᵥ u) ∧
        quadForm (penalizedOp L_DAG Q_y γ) u / (u ⬝ᵥ u) = quadForm L_DAG u / (u ⬝ᵥ u))) ∧
    (∀ lam_min : ℝ,
      (∀ u : Fin N → ℝ, Q_y *ᵥ u = u → onesVec ⬝ᵥ u = 0 →
        lam_min * (u ⬝ᵥ u) ≤ quadForm L_DAG u) →
      (∀ u : Fin N → ℝ, Q_y *ᵥ u = u → onesVec ⬝ᵥ u = 0 →
        lam_min * (u ⬝ᵥ u) ≤ quadForm (restrictedOp L_DAG Q_y) u) ∧
      (∀ v : Fin N → ℝ, onesVec ⬝ᵥ (Q_y *ᵥ v) = 0 →
        lam_min * vecNormSq (Q_y *ᵥ v) ≤ quadForm (restrictedOp L_DAG Q_y) v)) := by
  have hperp_vec : ∀ v : Fin N → ℝ, perpProj Q_y *ᵥ v = v - Q_y *ᵥ v := fun v => by
    simp [perpProj, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hQ_iff : ∀ u : Fin N → ℝ, Q_y *ᵥ u = u ↔ perpProj Q_y *ᵥ u = 0 := fun u => by
    rw [hperp_vec, sub_eq_zero, eq_comm]
  have horth : ∀ v : Fin N → ℝ, (Q_y *ᵥ v) ⬝ᵥ (perpProj Q_y *ᵥ v) = 0 := fun v => by
    calc (Q_y *ᵥ v) ⬝ᵥ (perpProj Q_y *ᵥ v)
        = (Q_yᵀ *ᵥ v) ⬝ᵥ (perpProj Q_y *ᵥ v) := by rw [hQ_sym]
      _ = v ⬝ᵥ ((Q_y * perpProj Q_y) *ᵥ v) := by
            rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = 0 := by simp [perpProj, mul_sub, hQ_idem]
  have hVy_eq : ∀ u : Fin N → ℝ, Q_y *ᵥ u = u → ∀ γ : ℝ,
      quadForm (penalizedOp L_DAG Q_y γ) u = quadForm L_DAG u ∧
      quadForm L_DAG u = quadForm (restrictedOp L_DAG Q_y) u := fun u hu γ => by
    have hnorm0 : vecNormSq (perpProj Q_y *ᵥ u) = 0 := by simp [(hQ_iff u).mp hu, vecNormSq]
    exact ⟨by rw [quadForm_penalizedOp_eq L_DAG Q_y hQ_sym hQ_idem γ u, hnorm0, mul_zero, add_zero],
      by rw [quadForm_restrictedOp_eq L_DAG Q_y hQ_sym u, hu]⟩
  refine ⟨⟨by unfold restrictedOp; rw [Matrix.transpose_mul, Matrix.transpose_mul, hQ_sym, hL_sym,
        Matrix.mul_assoc],
      fun γ => by unfold penalizedOp; rw [Matrix.transpose_add, Matrix.transpose_smul, hL_sym,
        perpProj_symm hQ_sym]⟩,
    fun u => ⟨hQ_iff u, hVy_eq u⟩, fun v => ?_, ⟨?_, fun u hu γ => ?_⟩, fun lam_min hgap => ?_⟩
  · have hdecomp : v = Q_y *ᵥ v + perpProj Q_y *ᵥ v := by rw [hperp_vec]; abel
    have hpyth : vecNormSq v = vecNormSq (Q_y *ᵥ v) + vecNormSq (perpProj Q_y *ᵥ v) := by
      rw [← dotProduct_self_eq_vecNormSq, ← dotProduct_self_eq_vecNormSq, ← dotProduct_self_eq_vecNormSq]
      calc v ⬝ᵥ v = (Q_y *ᵥ v + perpProj Q_y *ᵥ v) ⬝ᵥ (Q_y *ᵥ v + perpProj Q_y *ᵥ v) := by rw [← hdecomp]
        _ = (Q_y *ᵥ v) ⬝ᵥ (Q_y *ᵥ v) + (perpProj Q_y *ᵥ v) ⬝ᵥ (perpProj Q_y *ᵥ v) := by
            rw [add_dotProduct, dotProduct_add, dotProduct_add, horth v,
              dotProduct_comm (perpProj Q_y *ᵥ v), horth v, add_zero, zero_add]
    have hqr := quadForm_restrictedOp_eq L_DAG Q_y hQ_sym v
    exact ⟨hdecomp, horth v, hpyth, hqr, hqr ▸ hL_psd (Q_y *ᵥ v)⟩
  · intro v γ
    have hpen_ge : ∀ γ' : ℝ,
        γ' * vecNormSq (perpProj Q_y *ᵥ v) ≤ quadForm (penalizedOp L_DAG Q_y γ') v := fun γ' => by
      rw [quadForm_penalizedOp_eq L_DAG Q_y hQ_sym hQ_idem γ' v]; linarith [hL_psd v]
    refine ⟨hpen_ge γ, fun hne => ?_⟩
    have hpos : 0 < vecNormSq (perpProj Q_y *ᵥ v) := vecNormSq_pos_of_ne_zero hne
    exact ⟨hpos, fun B => ⟨max 0 (B / vecNormSq (perpProj Q_y *ᵥ v)), le_max_left _ _,
      ((div_le_iff₀ hpos).mp (le_max_right _ _)).trans (hpen_ge _)⟩⟩
  · obtain ⟨h1, h2⟩ := hVy_eq u hu γ
    exact ⟨by rw [← h2], by rw [h1]⟩
  · refine ⟨fun u hu h1 => by rw [quadForm_restrictedOp_eq L_DAG Q_y hQ_sym u, hu]; exact hgap u hu h1,
      fun v h1 => ?_⟩
    rw [quadForm_restrictedOp_eq L_DAG Q_y hQ_sym v, ← dotProduct_self_eq_vecNormSq]
    exact hgap (Q_y *ᵥ v) (by rw [Matrix.mulVec_mulVec, hQ_idem]) h1

/-! ## Section 3: Discrete-Jet Forward vs. Symmetric Secant Agreement on Affine Cones -/

/-- Finite-step forward secant `(σ (z + Δ) - σ z) / Δ`, defaulting to `symSecant σ h z` at `Δ = 0`. -/
def fwdSecant (σ : ℝ → ℝ) (h z Δ : ℝ) : ℝ :=
  if Δ = 0 then symSecant σ h z else (σ (z + Δ) - σ z) / Δ

/-- On any local affine window `[z - h, z + h]` (`0 < h`), `symSecant` and `fwdSecant` agree
identically with the window slope `a` for every step `|Δ| ≤ h`. -/
theorem fwdSecant_eq_symSecant_on_affine_cone (σ : ℝ → ℝ) {h z Δ a b : ℝ} (hh : 0 < h)
    (hAff : ∀ u : ℝ, |u - z| ≤ h → σ u = a * u + b) (hΔ : |Δ| ≤ h) :
    symSecant σ h z = a ∧ fwdSecant σ h z Δ = a ∧
      |symSecant σ h z - fwdSecant σ h z Δ| = 0 := by
  have hsym : symSecant σ h z = a := by
    unfold symSecant
    rw [hAff (z + h) (by simp [abs_of_pos hh]), hAff (z - h) (by simp [abs_of_pos hh])]
    field_simp [hh.ne']; ring
  have hfwd : fwdSecant σ h z Δ = a := by
    unfold fwdSecant; by_cases h0 : Δ = 0
    · simp only [h0, ↓reduceIte]; exact hsym
    · simp only [h0, ↓reduceIte]
      rw [hAff (z + Δ) (by simpa using hΔ), hAff z (by simpa using hh.le)]
      field_simp [h0]; ring
  exact ⟨hsym, hfwd, by rw [hsym, hfwd, sub_self, abs_zero]⟩

/-- Concrete shifted-ReLU cone witness: for `0 < h`, `0 < z - h`, and `|Δ| ≤ h`,
`symSecant relu h z` and `fwdSecant relu h z Δ` both equal `1` identically. -/
theorem relu_fwdSecant_eq_symSecant_on_pos_cone {h z Δ : ℝ} (hh : 0 < h) (hz : 0 < z - h)
    (hΔ : |Δ| ≤ h) :
    symSecant relu h z = 1 ∧ fwdSecant relu h z Δ = 1 ∧
      |symSecant relu h z - fwdSecant relu h z Δ| = 0 :=
  fwdSecant_eq_symSecant_on_affine_cone relu hh (a := 1) (b := 0) (fun u hu => by
    have hu_nn : 0 ≤ u := by linarith [(abs_le.mp hu).1]
    simp [relu, max_eq_left hu_nn]) hΔ

end
end Paper.Chapters.Ch07_MotherWavelets.FiniteEnsembleAbelWaveletBridge
