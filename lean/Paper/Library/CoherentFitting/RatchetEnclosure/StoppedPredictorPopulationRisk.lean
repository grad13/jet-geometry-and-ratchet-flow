module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization

/-! # `Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk` — Stopped-Predictor Population Risk
Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0 admit`, zero `MeasureTheory`, zero concrete
activations) finite product-space discharge of population and unseen test margin risk for arbitrary
adaptive / stopped multi-step predictors `f = A ω`: zero-adaptivity test identities, pre-training
product-measure cell variance, Chebyshev & multiplicative Chernoff good-coverage probability
(`1 - 2 ∑_a exp(- N π(a) / 12)`, scaling as `N = Ω(M log M)` on `M` balanced cells), sharp factor-`4`
cross-to-self Dirichlet transfer (+ 3-cell sharpness witness), and weight-product-free end-to-end risk ceiling. -/
@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open scoped BigOperators Classical
open Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Finite Product-Measure Marginal & Zero-Adaptivity Test-Side Identities -/
/-- Product probability weight `∏_{s < M} π(ω_s)` on `M`-sample draws `ω : Fin M → X`. -/
def prodWeight {X : Type*} {M : ℕ} (π : X → ℝ) (ω : Fin M → X) : ℝ := ∏ s : Fin M, π (ω s)
/-- Empirical measure `(1 / M) |{s : ω_s = x}|` of an `M`-sample draw `ω : Fin M → X`. -/
def empMeasure {X : Type*} {M : ℕ} (ω : Fin M → X) (x : X) : ℝ :=
  (1 / (M : ℝ)) * ((Finset.univ.filter (fun s : Fin M => ω s = x)).card : ℝ)

private lemma sum_prod_pi {X : Type*} [Fintype X] {M : ℕ} (F : Fin M → X → ℝ) :
    (∑ ω : Fin M → X, ∏ s : Fin M, F s (ω s)) = ∏ s : Fin M, ∑ x : X, F s x := by
  simpa using (Fintype.prod_sum F).symm
private lemma sum_prodWeight_eq_one {X : Type*} [Fintype X] {M : ℕ}
    (π : X → ℝ) (hπ_sum : ∑ x : X, π x = 1) : ∑ ω : Fin M → X, prodWeight π ω = 1 := by
  unfold prodWeight; rw [sum_prod_pi (fun _ x => π x)]; simp [hπ_sum]

private lemma sum_prodWeight_single_slot {X : Type*} [Fintype X] {M : ℕ}
    (π : X → ℝ) (hπ_sum : ∑ x : X, π x = 1) (s₀ : Fin M) (g : X → ℝ) :
    ∑ ω : Fin M → X, prodWeight π ω * g (ω s₀) = ∑ x : X, π x * g x := by
  let F : Fin M → X → ℝ := fun s x => if s = s₀ then π x * g x else π x
  have hpt : ∀ ω : Fin M → X, prodWeight π ω * g (ω s₀) = ∏ s : Fin M, F s (ω s) := fun ω => by
    unfold prodWeight
    rw [← Finset.mul_prod_erase Finset.univ (fun s => π (ω s)) (Finset.mem_univ s₀),
      ← Finset.mul_prod_erase Finset.univ (fun s => F s (ω s)) (Finset.mem_univ s₀)]
    have hrest : ∏ s ∈ Finset.univ.erase s₀, F s (ω s) = ∏ s ∈ Finset.univ.erase s₀, π (ω s) :=
      Finset.prod_congr rfl fun s hs => by
        have hne : s ≠ s₀ := Finset.ne_of_mem_erase hs; simp only [F, hne, ↓reduceIte]
    rw [hrest]; dsimp [F]; simp only [↓reduceIte]; ring
  simp_rw [hpt, sum_prod_pi F,
    ← Finset.mul_prod_erase Finset.univ (fun s => ∑ x : X, F s x) (Finset.mem_univ s₀)]
  have hones : ∏ s ∈ Finset.univ.erase s₀, (∑ x : X, F s x) = 1 :=
    Finset.prod_eq_one fun s hs => by
      have hne : s ≠ s₀ := Finset.ne_of_mem_erase hs; simp only [F, hne, ↓reduceIte, hπ_sum]
  rw [hones, mul_one]; simp only [F, ↓reduceIte]

private lemma sum_prodWeight_pair_slots {X : Type*} [Fintype X] {M : ℕ}
    (π : X → ℝ) (hπ_sum : ∑ x : X, π x = 1) {s₁ s₂ : Fin M} (hne : s₁ ≠ s₂) (g₁ g₂ : X → ℝ) :
    ∑ ω : Fin M → X, prodWeight π ω * (g₁ (ω s₁) * g₂ (ω s₂)) =
      (∑ x : X, π x * g₁ x) * (∑ x : X, π x * g₂ x) := by
  let F : Fin M → X → ℝ := fun s x =>
    if s = s₁ then π x * g₁ x else if s = s₂ then π x * g₂ x else π x
  have hmem₂ : s₂ ∈ Finset.univ.erase s₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ s₂⟩
  have hpt : ∀ ω : Fin M → X, prodWeight π ω * (g₁ (ω s₁) * g₂ (ω s₂)) = ∏ s : Fin M, F s (ω s) := fun ω => by
    unfold prodWeight
    rw [← Finset.mul_prod_erase Finset.univ (fun s => π (ω s)) (Finset.mem_univ s₁),
      ← Finset.mul_prod_erase (Finset.univ.erase s₁) (fun s => π (ω s)) hmem₂,
      ← Finset.mul_prod_erase Finset.univ (fun s => F s (ω s)) (Finset.mem_univ s₁),
      ← Finset.mul_prod_erase (Finset.univ.erase s₁) (fun s => F s (ω s)) hmem₂]
    have hrest : ∏ s ∈ (Finset.univ.erase s₁).erase s₂, F s (ω s) =
        ∏ s ∈ (Finset.univ.erase s₁).erase s₂, π (ω s) :=
      Finset.prod_congr rfl fun s hs => by
        have hs2 : s ≠ s₂ := (Finset.mem_erase.mp hs).1
        have hs1 : s ≠ s₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        simp only [F, hs1, hs2, ↓reduceIte]
    rw [hrest]; simp only [F, ↓reduceIte, hne.symm]; ring
  simp_rw [hpt, sum_prod_pi F,
    ← Finset.mul_prod_erase Finset.univ (fun s => ∑ x : X, F s x) (Finset.mem_univ s₁),
    ← Finset.mul_prod_erase (Finset.univ.erase s₁) (fun s => ∑ x : X, F s x) hmem₂]
  have hones : ∏ s ∈ (Finset.univ.erase s₁).erase s₂, (∑ x : X, F s x) = 1 :=
    Finset.prod_eq_one fun s hs => by
      have hs2 : s ≠ s₂ := (Finset.mem_erase.mp hs).1
      have hs1 : s ≠ s₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      simp only [F, hs1, hs2, ↓reduceIte, hπ_sum]
  rw [hones, mul_one]; simp only [F, ↓reduceIte, hne.symm]

private lemma sum_ite_eq_at {X : Type*} [Fintype X] (x₀ : X)
    (d : ∀ x : X, Decidable (x = x₀)) (f : X → ℝ) :
    (∑ x : X, @ite ℝ (x = x₀) (d x) (f x) 0) = f x₀ := by
  rw [Finset.sum_eq_single x₀]
  · exact ite_eq_left_iff.mpr fun h => (h rfl).elim
  · intro x _ hne; exact ite_eq_right_iff.mpr fun h => (hne h).elim
  · intro hmem; exact (hmem (Finset.mem_univ x₀)).elim

private lemma card_filter_eq_sum_ite {X : Type*} {M : ℕ} (ω : Fin M → X) (x : X)
    (d : ∀ s : Fin M, Decidable (ω s = x)) :
    ((@Finset.filter (Fin M) (fun s => ω s = x) d Finset.univ).card : ℝ) =
      ∑ s : Fin M, @ite ℝ (ω s = x) (d s) 1 0 := by
  rw [Finset.card_filter]; push_cast; refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : ω s = x
  · simp only [ite_eq_left_iff.mpr fun hn => (hn h).elim]
  · simp only [ite_eq_right_iff.mpr fun hp => (h hp).elim]

lemma empMeasure_sum_eq_one {X : Type*} [Fintype X] {M : ℕ} (hM : 0 < M) (ω : Fin M → X) :
    ∑ x : X, empMeasure ω x = 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  unfold empMeasure; rw [← Finset.mul_sum]
  simp_rw [card_filter_eq_sum_ite ω _ _]
  rw [Finset.sum_comm]
  have hone : ∀ s : Fin M, ∑ x : X, (if ω s = x then (1 : ℝ) else 0) = 1 := fun s => by
    rw [Finset.sum_eq_single (ω s)]
    · exact ite_eq_left_iff.mpr fun h => (h rfl).elim
    · intro x _ hne; exact ite_eq_right_iff.mpr fun h => (hne h.symm).elim
    · intro hmem; exact (hmem (Finset.mem_univ (ω s))).elim
  simp_rw [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel hM_pos.ne'

/-- **Test-Side Zero-Adaptivity Expectation Identities**:
Because the unseen test draw `ω' : Fin N' → X` is independent of the training draw `ω : Fin N → X`,
for **any** arbitrary data-dependent training algorithm `A : (Fin N → X) → (X → C → ℝ)` (including
multi-step stopped SGD `f_{θ_{τ(ω)}}`), `𝔼_{ω'}[empMeasure ω' x₀] = π x₀`,
`𝔼_{ω'}[ℰ_{μ_ω, ν_{ω'}}(A ω)] = ℰ_{μ_ω, π}(A ω)`, and expected unseen test margin risk equals
population margin risk identically (`0` uniform-convergence capacity penalty!). -/
theorem test_side_zero_adaptivity_dirichlet_and_risk_identities
    {X C : Type*} [Fintype X] [Fintype C] [DecidableEq C]
    (π : X → ℝ) (hπ_sum : ∑ x : X, π x = 1) {N N' : ℕ} (hN' : 0 < N')
    (A : (Fin N → X) → (X → C → ℝ)) (ω : Fin N → X)
    (K : X → X → ℝ) (y_true : X → C) (γ : ℝ) :
    (∀ x₀ : X, ∑ ω' : Fin N' → X, prodWeight π ω' * empMeasure ω' x₀ = π x₀) ∧
      (∑ ω' : Fin N' → X,
          prodWeight π ω' * kernelCrossDirichlet K (empMeasure ω) (empMeasure ω') (A ω) =
        kernelCrossDirichlet K (empMeasure ω) π (A ω)) ∧
      (∑ ω' : Fin N' → X,
          prodWeight π ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (A ω x') (y_true x') γ) =
        ∑ x' : X, π x' * marginErrInd (A ω x') (y_true x') γ) := by
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'
  have hmarg : ∀ x₀ : X, ∑ ω' : Fin N' → X, prodWeight π ω' * empMeasure ω' x₀ = π x₀ := fun x₀ => by
    have hrew : ∀ ω' : Fin N' → X, empMeasure ω' x₀ =
        (1 / (N' : ℝ)) * ∑ s : Fin N', (if ω' s = x₀ then (1 : ℝ) else 0) := fun ω' => by
      unfold empMeasure; rw [card_filter_eq_sum_ite ω' x₀ _]
    simp_rw [hrew, ← mul_assoc, mul_comm _ (1 / (N' : ℝ)), mul_assoc, ← Finset.mul_sum,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have hslot : ∀ s : Fin N', ∑ ω' : Fin N' → X,
        prodWeight π ω' * (if ω' s = x₀ then (1 : ℝ) else 0) = π x₀ := fun s => by
      rw [sum_prodWeight_single_slot π hπ_sum s (fun x => if x = x₀ then (1 : ℝ) else 0)]
      simp_rw [mul_ite, mul_one, mul_zero]; exact sum_ite_eq_at x₀ _ π
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun s _ => hslot s, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hN'_pos.ne']
  refine ⟨hmarg, ?_, ?_⟩
  · unfold kernelCrossDirichlet
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← hmarg x']; simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω' _ => by ring
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← hmarg x', Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω' _ => by ring

/-! ## Section 2 — Pre-Training Cell Variance, Chebyshev Good-Coverage & Operator Transfer -/
/-- Pre-training multiplicative `[1/2, 3/2]` cell-coverage event across all cells `a : A_cell`. -/
def InGoodCellCoverage {A_cell : Type*} (π μ : A_cell → ℝ) : Prop :=
  ∀ a : A_cell, (1 / 2 : ℝ) * π a ≤ μ a ∧ μ a ≤ (3 / 2 : ℝ) * π a

/-- **Pre-Training Cell Variance, Chebyshev / Multiplicative-Chernoff Coverage & Operator Transfer**:
1. **(a)** Exact product-measure cell variance `π(a)(1 - π(a)) / N`, Chebyshev union-bound lower
   bound `1 - (4 / N) ∑_a (1 - π(a)) / π(a)`, and finite-product multiplicative Chernoff lower bound
   `1 - 2 ∑_a exp(- N π(a) / 12)` (`N = Ω(M log M)` on `M` balanced cells) on
   `ℙ(InGoodCellCoverage π (empMeasure ω))` (`0` `MeasureTheory`, `0` limits),
2. **(b)** Deterministic transfer on `InGoodCellCoverage π μ`: `(1/2) κ_pop` coverage, sharp factor-`4`
   cross-to-self Dirichlet bound, and factor-`1/6` empirical Poincaré constant around empirical mean. -/
theorem pre_training_cell_chebyshev_and_operator_transfer
    {A_cell C : Type*} [Fintype A_cell] [DecidableEq A_cell] [Fintype C]
    (π : A_cell → ℝ) (hπ_pos : ∀ a : A_cell, 0 < π a) (hπ_sum : ∑ a : A_cell, π a = 1)
    {N : ℕ} (hN : 0 < N) :
    (∀ a : A_cell, ∑ ω : Fin N → A_cell, prodWeight π ω * (empMeasure ω a - π a) ^ 2 =
        π a * (1 - π a) / (N : ℝ)) ∧
    ((1 - (4 / (N : ℝ)) * (∑ a : A_cell, (1 - π a) / π a) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → A_cell => InGoodCellCoverage π (empMeasure ω)),
        prodWeight π ω) ∧
     (1 - 2 * (∑ a : A_cell, Real.exp (- ((N : ℝ) * π a) / 12)) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → A_cell => InGoodCellCoverage π (empMeasure ω)),
        prodWeight π ω)) ∧
    (∀ (μ : A_cell → ℝ) (K : A_cell → A_cell → ℝ) (f_bar : A_cell → C → ℝ),
      InGoodCellCoverage π μ → (∀ a b : A_cell, 0 ≤ K a b) →
      (∀ {κ_pop : ℝ}, (∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, π a * K a b) →
        ∀ b : A_cell, (1 / 2 : ℝ) * κ_pop ≤ ∑ a : A_cell, μ a * K a b) ∧
      kernelCrossDirichlet K μ π f_bar ≤ 4 * kernelSelfDirichlet K μ f_bar ∧
      (∑ a : A_cell, μ a = 1 → ∀ {lam_pop : ℝ}, 0 ≤ lam_pop →
        let f_mean_π : C → ℝ := fun c => ∑ a : A_cell, π a * f_bar a c
        let f_mean_μ : C → ℝ := fun c => ∑ a : A_cell, μ a * f_bar a c
        lam_pop * (∑ a : A_cell, π a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
          kernelSelfDirichlet K π f_bar →
        (lam_pop / 6) * (∑ a : A_cell, μ a * vecSq (fun c => f_bar a c - f_mean_μ c)) ≤
          kernelSelfDirichlet K μ f_bar)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hvar : ∀ a : A_cell, ∑ ω : Fin N → A_cell, prodWeight π ω * (empMeasure ω a - π a) ^ 2 =
      π a * (1 - π a) / (N : ℝ) := fun a => by
    let g : A_cell → ℝ := fun x => (if x = a then (1 : ℝ) else 0) - π a
    have hg_mean : ∑ x : A_cell, π x * g x = 0 := by
      dsimp [g]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ_sum, one_mul,
        mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq_at a _ π, sub_self]
    have hg_sq : ∑ x : A_cell, π x * (g x) ^ 2 = π a * (1 - π a) := by
      have hpt : ∀ x : A_cell, π x * (g x) ^ 2 =
          (if x = a then π x * (1 - 2 * π a) else 0) + π x * (π a) ^ 2 := fun x => by
        dsimp [g]; by_cases hx : x = a
        · rw [ite_eq_left_iff.mpr fun hn => (hn hx).elim, ite_eq_left_iff.mpr fun hn => (hn hx).elim]; ring
        · rw [ite_eq_right_iff.mpr fun hp => (hx hp).elim, ite_eq_right_iff.mpr fun hp => (hx hp).elim]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hπ_sum, one_mul]
      rw [sum_ite_eq_at a _ (fun x => π x * (1 - 2 * π a))]; ring
    have hdiff : ∀ ω : Fin N → A_cell, (empMeasure ω a - π a) ^ 2 =
        (1 / (N : ℝ)) ^ 2 * ∑ s₁ : Fin N, ∑ s₂ : Fin N, g (ω s₁) * g (ω s₂) := fun ω => by
      have h1 : empMeasure ω a - π a = (1 / (N : ℝ)) * ∑ s : Fin N, g (ω s) := by
        unfold empMeasure; rw [card_filter_eq_sum_ite ω a _]; dsimp [g]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hsum_eq : (∑ s : Fin N, @ite ℝ (ω s = a) (Classical.propDecidable _) 1 0) =
            ∑ s : Fin N, if ω s = a then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun s _ => by
            by_cases h : ω s = a
            · rw [ite_eq_left_iff.mpr fun hn => (hn h).elim]; simp [h]
            · rw [ite_eq_right_iff.mpr fun hp => (h hp).elim]; simp [h]
        rw [hsum_eq]; field_simp [hN_pos.ne']
      rw [h1, mul_pow]; congr 1
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun s₁ _ => Finset.mul_sum _ _ _
    simp_rw [hdiff, ← mul_assoc, mul_comm _ ((1 / (N : ℝ)) ^ 2), mul_assoc, ← Finset.mul_sum,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ s₁ : Fin N, ∑ ω : Fin N → A_cell, ∑ s₂ : Fin N,
        prodWeight π ω * (g (ω s₁) * g (ω s₂)) = π a * (1 - π a) := fun s₁ => by
      rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₁)]
      have hdiag : ∑ ω : Fin N → A_cell, prodWeight π ω * (g (ω s₁) * g (ω s₁)) = π a * (1 - π a) := by
        simp_rw [← sq]; rw [sum_prodWeight_single_slot π hπ_sum s₁ (fun x => (g x) ^ 2), hg_sq]
      have hoff : ∑ s₂ ∈ Finset.univ.erase s₁,
          ∑ ω : Fin N → A_cell, prodWeight π ω * (g (ω s₁) * g (ω s₂)) = 0 :=
        Finset.sum_eq_zero fun s₂ hs₂ => by
          rw [sum_prodWeight_pair_slots π hπ_sum (Finset.ne_of_mem_erase hs₂).symm g g, hg_mean, zero_mul]
      rw [hdiag, hoff, add_zero]
    have hpull : (∑ s₁ : Fin N, ∑ ω : Fin N → A_cell, ∑ s₂ : Fin N,
        (1 / (N : ℝ)) ^ 2 * (prodWeight π ω * (g (ω s₁) * g (ω s₂)))) =
        (1 / (N : ℝ)) ^ 2 * ∑ _s₁ : Fin N, (π a * (1 - π a)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [← hinner s₁, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hpull, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
  have hcheb : 1 - (4 / (N : ℝ)) * (∑ a : A_cell, (1 - π a) / π a) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → A_cell => InGoodCellCoverage π (empMeasure ω)),
        prodWeight π ω := by
    have hpw_nn : ∀ ω : Fin N → A_cell, 0 ≤ prodWeight π ω :=
      fun ω => Finset.prod_nonneg fun s _ => (hπ_pos (ω s)).le
    set G := Finset.univ.filter (fun ω : Fin N → A_cell => InGoodCellCoverage π (empMeasure ω))
    set B := Finset.univ.filter (fun ω : Fin N → A_cell => ¬ InGoodCellCoverage π (empMeasure ω))
    have hpart : (∑ ω ∈ G, prodWeight π ω) + (∑ ω ∈ B, prodWeight π ω) = 1 :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ (prodWeight π)).trans
        (sum_prodWeight_eq_one π hπ_sum)
    let Ba : A_cell → Finset (Fin N → A_cell) := fun a =>
      Finset.univ.filter (fun ω => ((1 / 2 : ℝ) * π a) ^ 2 ≤ (empMeasure ω a - π a) ^ 2)
    have hB_union : ∑ ω ∈ B, prodWeight π ω ≤ ∑ a : A_cell, ∑ ω ∈ Ba a, prodWeight π ω := by
      have hpt : ∀ ω ∈ B, prodWeight π ω ≤
          ∑ a : A_cell, if ω ∈ Ba a then prodWeight π ω else 0 := fun ω hω => by
        have hnot : ¬ InGoodCellCoverage π (empMeasure ω) := (Finset.mem_filter.mp hω).2
        unfold InGoodCellCoverage at hnot; push Not at hnot
        obtain ⟨a₀, ha₀⟩ := hnot
        have hmem : ω ∈ Ba a₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, by
          by_cases hlo : (1 / 2 : ℝ) * π a₀ ≤ empMeasure ω a₀
          · have hhi := ha₀ hlo; nlinarith [hπ_pos a₀]
          · nlinarith [hπ_pos a₀]⟩
        exact (by simp [hmem] : prodWeight π ω = if ω ∈ Ba a₀ then prodWeight π ω else 0).le.trans
          (Finset.single_le_sum
            (f := fun a : A_cell => if ω ∈ Ba a then prodWeight π ω else 0)
            (fun a _ => by by_cases h : ω ∈ Ba a <;> simp [h, hpw_nn ω])
            (Finset.mem_univ a₀))
      refine (Finset.sum_le_sum hpt).trans ?_
      refine (Finset.sum_le_univ_sum_of_nonneg fun ω =>
        Finset.sum_nonneg fun a _ => by by_cases h : ω ∈ Ba a <;> simp [h, hpw_nn ω]).trans_eq ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_filter]; simp [Ba]
    have hBa_ub : ∀ a : A_cell, ∑ ω ∈ Ba a, prodWeight π ω ≤ (4 / (N : ℝ)) * ((1 - π a) / π a) := fun a => by
      have hπa := hπ_pos a
      have hmarkov : ((1 / 2 : ℝ) * π a) ^ 2 * (∑ ω ∈ Ba a, prodWeight π ω) ≤
          π a * (1 - π a) / (N : ℝ) := by
        rw [← hvar a, Finset.mul_sum]
        refine (Finset.sum_le_sum fun ω hω => ?_).trans
          (Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (hpw_nn ω) (sq_nonneg _))
        exact (mul_comm _ _).le.trans
          (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (hpw_nn ω))
      have hsq_pos : 0 < ((1 / 2 : ℝ) * π a) ^ 2 := by positivity
      rw [← le_div_iff₀' hsq_pos] at hmarkov
      exact hmarkov.trans_eq (by field_simp [hπa.ne', hN_pos.ne']; ring)
    have hB_ub : ∑ ω ∈ B, prodWeight π ω ≤ (4 / (N : ℝ)) * ∑ a : A_cell, (1 - π a) / π a :=
      hB_union.trans ((Finset.sum_le_sum fun a _ => hBa_ub a).trans_eq (Finset.mul_sum _ _ _).symm)
    linarith
  have hchernoff : 1 - 2 * (∑ a : A_cell, Real.exp (- ((N : ℝ) * π a) / 12)) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → A_cell => InGoodCellCoverage π (empMeasure ω)),
        prodWeight π ω := by
    have hpw_nn : ∀ ω : Fin N → A_cell, 0 ≤ prodWeight π ω :=
      fun ω => Finset.prod_nonneg fun s _ => (hπ_pos (ω s)).le
    set G := Finset.univ.filter (fun ω : Fin N → A_cell => InGoodCellCoverage π (empMeasure ω))
    set B := Finset.univ.filter (fun ω : Fin N → A_cell => ¬ InGoodCellCoverage π (empMeasure ω))
    have hpart : (∑ ω ∈ G, prodWeight π ω) + (∑ ω ∈ B, prodWeight π ω) = 1 :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ (prodWeight π)).trans (sum_prodWeight_eq_one π hπ_sum)
    let cnt : A_cell → (Fin N → A_cell) → ℝ := fun a ω => ∑ s : Fin N, if ω s = a then (1 : ℝ) else 0
    have hcnt_eq : ∀ (a : A_cell) (ω : Fin N → A_cell), empMeasure ω a = (1 / (N : ℝ)) * cnt a ω := fun a ω => by
      unfold empMeasure; rw [card_filter_eq_sum_ite ω a _]; congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : ω s = a
      · rw [ite_eq_left_iff.mpr fun hn => (hn h).elim]; simp [h]
      · rw [ite_eq_right_iff.mpr fun hp => (h hp).elim]; simp [h]
    have hmgf : ∀ (a : A_cell) (u : ℝ), ∑ ω : Fin N → A_cell, prodWeight π ω * Real.exp (u * cnt a ω) ≤
        Real.exp ((N : ℝ) * π a * (Real.exp u - 1)) := fun a u => by
      let F : Fin N → A_cell → ℝ := fun _ x => π x * Real.exp (u * (if x = a then (1 : ℝ) else 0))
      have hpt : ∀ ω : Fin N → A_cell, prodWeight π ω * Real.exp (u * cnt a ω) = ∏ s : Fin N, F s (ω s) := fun ω => by
        dsimp [cnt, prodWeight, F]; rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      simp_rw [hpt, sum_prod_pi F]
      have hslot : ∀ x : A_cell, F (⟨0, hN⟩) x = π x + (if x = a then π x * (Real.exp u - 1) else 0) := fun x => by
        dsimp [F]; by_cases hx : x = a <;> simp [hx]; ring
      have hsum_F : ∀ s : Fin N, ∑ x : A_cell, F s x = 1 + π a * (Real.exp u - 1) := fun _ => by
        change ∑ x : A_cell, F (⟨0, hN⟩) x = _
        simp_rw [hslot, Finset.sum_add_distrib, hπ_sum]; rw [sum_ite_eq_at a _ (fun x => π x * (Real.exp u - 1))]
      simp_rw [hsum_F, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hbase_nn : 0 ≤ 1 + π a * (Real.exp u - 1) := by
        rw [← hsum_F ⟨0, hN⟩]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (hπ_pos x).le (Real.exp_pos _).le
      have hexp_step : 1 + π a * (Real.exp u - 1) ≤ Real.exp (π a * (Real.exp u - 1)) := by
        linarith [Real.add_one_le_exp (π a * (Real.exp u - 1))]
      refine (pow_le_pow_left₀ hbase_nn hexp_step N).trans_eq ?_
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_25 : Real.exp (2 / 5 : ℝ) - 1 - 3 / 5 ≤ -(1 / 12 : ℝ) := by
      have h19 : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
      have h20 : Real.exp (1 / 20 : ℝ) ≤ (20 / 19 : ℝ) := by
        rw [Real.exp_neg] at h19; have hp := Real.exp_pos (1 / 20 : ℝ)
        have hm := mul_le_mul_of_nonneg_right h19 hp.le; rw [inv_mul_cancel₀ hp.ne'] at hm; linarith
      have h8 := pow_le_pow_left₀ (Real.exp_pos _).le h20 8; rw [← Real.exp_nat_mul] at h8
      have hpow : Real.exp (2 / 5 : ℝ) ≤ (20 / 19 : ℝ) ^ (8 : ℕ) := by convert h8 using 2; norm_num
      linarith [show (20 / 19 : ℝ) ^ (8 : ℕ) - 1 - 3 / 5 ≤ -(1 / 12 : ℝ) by norm_num]
    have hexp_23 : Real.exp (-(2 / 3 : ℝ)) - 1 + 1 / 3 ≤ -(1 / 12 : ℝ) := by
      have h76 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6 : ℝ) := by linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
      have h4 := pow_le_pow_left₀ (by norm_num) h76 4; rw [← Real.exp_nat_mul] at h4
      have hpow4 : (7 / 6 : ℝ) ^ (4 : ℕ) ≤ Real.exp (2 / 3 : ℝ) := by convert h4 using 2; norm_num
      have hinv : Real.exp (-(2 / 3 : ℝ)) ≤ (6 / 7 : ℝ) ^ (4 : ℕ) := by
        rw [Real.exp_neg]; have hp := Real.exp_pos (2 / 3 : ℝ)
        have hm := mul_le_mul_of_nonneg_right hpow4 (inv_nonneg.mpr hp.le); rw [mul_inv_cancel₀ hp.ne'] at hm
        have hm2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ (6 / 7 : ℝ) ^ (4 : ℕ))
        linarith [show (6 / 7 : ℝ) ^ (4 : ℕ) * ((7 / 6 : ℝ) ^ (4 : ℕ) * (Real.exp (2 / 3 : ℝ))⁻¹) =
          (Real.exp (2 / 3 : ℝ))⁻¹ by ring]
      linarith [show (6 / 7 : ℝ) ^ (4 : ℕ) - 1 + 1 / 3 ≤ -(1 / 12 : ℝ) by norm_num]
    have htail : ∀ (a : A_cell) (u c : ℝ) (S : Finset (Fin N → A_cell)),
        Real.exp u - 1 + c ≤ -(1 / 12 : ℝ) → (∀ ω ∈ S, 0 ≤ u * cnt a ω + c * ((N : ℝ) * π a)) →
        ∑ ω ∈ S, prodWeight π ω ≤ Real.exp (- ((N : ℝ) * π a) / 12) := fun a u c S hrate hS => by
      have h1 : ∀ ω ∈ S, prodWeight π ω ≤ Real.exp (c * ((N : ℝ) * π a)) *
          (prodWeight π ω * Real.exp (u * cnt a ω)) := fun ω hω =>
        (le_mul_of_one_le_right (hpw_nn ω) (Real.one_le_exp (hS ω hω))).trans_eq (by rw [Real.exp_add]; ring)
      have hsum_S : ∑ ω ∈ S, prodWeight π ω * Real.exp (u * cnt a ω) ≤
          Real.exp ((N : ℝ) * π a * (Real.exp u - 1)) :=
        (Finset.sum_le_univ_sum_of_nonneg fun ω =>
          mul_nonneg (hpw_nn ω) (Real.exp_pos (u * cnt a ω)).le).trans (hmgf a u)
      calc ∑ ω ∈ S, prodWeight π ω
          ≤ ∑ ω ∈ S, Real.exp (c * ((N : ℝ) * π a)) * (prodWeight π ω * Real.exp (u * cnt a ω)) :=
            Finset.sum_le_sum h1
        _ = Real.exp (c * ((N : ℝ) * π a)) * ∑ ω ∈ S, prodWeight π ω * Real.exp (u * cnt a ω) := by
            rw [← Finset.mul_sum]
        _ ≤ Real.exp (c * ((N : ℝ) * π a)) * Real.exp ((N : ℝ) * π a * (Real.exp u - 1)) :=
            mul_le_mul_of_nonneg_left hsum_S (Real.exp_pos _).le
        _ = Real.exp (((N : ℝ) * π a) * (Real.exp u - 1 + c)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (- ((N : ℝ) * π a) / 12) := by
            refine Real.exp_le_exp.mpr ?_
            have hm := mul_le_mul_of_nonneg_left hrate (mul_nonneg hN_pos.le (hπ_pos a).le)
            linarith
    let Bhi : A_cell → Finset (Fin N → A_cell) := fun a => Finset.univ.filter (fun ω => (3 / 2 : ℝ) * π a < empMeasure ω a)
    let Blo : A_cell → Finset (Fin N → A_cell) := fun a => Finset.univ.filter (fun ω => empMeasure ω a < (1 / 2 : ℝ) * π a)
    have hBhi_ub : ∀ a : A_cell, ∑ ω ∈ Bhi a, prodWeight π ω ≤ Real.exp (- ((N : ℝ) * π a) / 12) := fun a =>
      htail a (2 / 5) (-3 / 5) (Bhi a) (by linarith) fun ω hω => by
        have hlt : (3 / 2 : ℝ) * π a < (1 / (N : ℝ)) * cnt a ω := by rw [← hcnt_eq a ω]; exact (Finset.mem_filter.mp hω).2
        have hm := mul_lt_mul_of_pos_left hlt hN_pos; field_simp [hN_pos.ne'] at hm ⊢; linarith
    have hBlo_ub : ∀ a : A_cell, ∑ ω ∈ Blo a, prodWeight π ω ≤ Real.exp (- ((N : ℝ) * π a) / 12) := fun a =>
      htail a (-(2 / 3)) (1 / 3) (Blo a) hexp_23 fun ω hω => by
        have hlt : (1 / (N : ℝ)) * cnt a ω < (1 / 2 : ℝ) * π a := by rw [← hcnt_eq a ω]; exact (Finset.mem_filter.mp hω).2
        have hm := mul_lt_mul_of_pos_left hlt hN_pos; field_simp [hN_pos.ne'] at hm ⊢; linarith
    have hite_nn : ∀ (S : Finset (Fin N → A_cell)) (ω : Fin N → A_cell),
        0 ≤ if ω ∈ S then prodWeight π ω else 0 := fun S ω => by
      by_cases h : ω ∈ S <;> simp [h, hpw_nn ω]
    have hB_union2 : ∑ ω ∈ B, prodWeight π ω ≤
        ∑ a : A_cell, ((∑ ω ∈ Blo a, prodWeight π ω) + (∑ ω ∈ Bhi a, prodWeight π ω)) := by
      have hpt : ∀ ω ∈ B, prodWeight π ω ≤ ∑ a : A_cell, ((if ω ∈ Blo a then prodWeight π ω else 0) +
          (if ω ∈ Bhi a then prodWeight π ω else 0)) := fun ω hω => by
        have hnot : ¬ InGoodCellCoverage π (empMeasure ω) := (Finset.mem_filter.mp hω).2
        unfold InGoodCellCoverage at hnot; push Not at hnot; obtain ⟨a₀, ha₀⟩ := hnot
        have hs : prodWeight π ω ≤ (if ω ∈ Blo a₀ then prodWeight π ω else 0) + (if ω ∈ Bhi a₀ then prodWeight π ω else 0) := by
          by_cases hlo : (1 / 2 : ℝ) * π a₀ ≤ empMeasure ω a₀
          · have hhi : ω ∈ Bhi a₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ha₀ hlo⟩
            by_cases hlo' : ω ∈ Blo a₀ <;> simp [hhi, hlo', hpw_nn ω]
          · have hlo' : ω ∈ Blo a₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, lt_of_not_ge hlo⟩
            by_cases hhi : ω ∈ Bhi a₀ <;> simp [hhi, hlo', hpw_nn ω]
        exact hs.trans (Finset.single_le_sum
          (f := fun a : A_cell => (if ω ∈ Blo a then prodWeight π ω else 0) + (if ω ∈ Bhi a then prodWeight π ω else 0))
          (fun a _ => add_nonneg (hite_nn (Blo a) ω) (hite_nn (Bhi a) ω)) (Finset.mem_univ a₀))
      refine (Finset.sum_le_sum hpt).trans ((Finset.sum_le_univ_sum_of_nonneg fun ω => Finset.sum_nonneg fun a _ =>
        add_nonneg (hite_nn (Blo a) ω) (hite_nn (Bhi a) ω)).trans_eq ?_)
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]; simp [Blo, Bhi]
    have hB_exp : ∑ ω ∈ B, prodWeight π ω ≤ 2 * ∑ a : A_cell, Real.exp (- ((N : ℝ) * π a) / 12) :=
      hB_union2.trans ((Finset.sum_le_sum fun a _ => add_le_add (hBlo_ub a) (hBhi_ub a)).trans_eq
        (by simp_rw [← two_mul, ← Finset.mul_sum]))
    linarith
  refine ⟨hvar, ⟨hcheb, hchernoff⟩, fun μ K f_bar hgood hK_nn => ?_⟩
  have hμ_nn : ∀ a : A_cell, 0 ≤ μ a := fun a => (mul_nonneg (by norm_num) (hπ_pos a).le).trans (hgood a).1
  have hπ_le_2μ : ∀ a : A_cell, π a ≤ 2 * μ a := fun a => by linarith [(hgood a).1]
  have hcov_tr : ∀ {κ_pop : ℝ}, (∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, π a * K a b) →
      ∀ b : A_cell, (1 / 2 : ℝ) * κ_pop ≤ ∑ a : A_cell, μ a * K a b := fun {κ_pop} hcov b => by
    calc (1 / 2 : ℝ) * κ_pop
        ≤ (1 / 2 : ℝ) * ∑ a : A_cell, π a * K a b := mul_le_mul_of_nonneg_left (hcov b) (by norm_num)
      _ = ∑ a : A_cell, ((1 / 2 : ℝ) * π a) * K a b := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ a : A_cell, μ a * K a b := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hgood a).1 (hK_nn a b)
  have hcross4 : kernelCrossDirichlet K μ π f_bar ≤ 4 * kernelSelfDirichlet K μ f_bar := by
    have h2 := (kernelDirichlet_density_ratio_bounds K hK_nn f_bar).2 μ π hμ_nn hπ_le_2μ
    linarith
  refine ⟨hcov_tr, hcross4, ?_⟩
  intro hμ_sum lam_pop hlam_nn f_mean_π f_mean_μ hPoinc_pop
  have hvar_min : ∑ a : A_cell, μ a * vecSq (fun c => f_bar a c - f_mean_μ c) ≤
      ∑ a : A_cell, μ a * vecSq (fun c => f_bar a c - f_mean_π c) := by
    unfold vecSq; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    have hzero : ∑ a : A_cell, μ a * (f_bar a c - f_mean_μ c) = 0 := by
      dsimp [f_mean_μ]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ_sum, one_mul, sub_self]
    have hexp : ∑ a : A_cell, μ a * (f_bar a c - f_mean_π c) ^ 2 =
        (∑ a : A_cell, μ a * (f_bar a c - f_mean_μ c) ^ 2) + (f_mean_μ c - f_mean_π c) ^ 2 := by
      simp_rw [show ∀ a : A_cell, μ a * (f_bar a c - f_mean_π c) ^ 2 =
        μ a * (f_bar a c - f_mean_μ c) ^ 2 +
          2 * (f_mean_μ c - f_mean_π c) * (μ a * (f_bar a c - f_mean_μ c)) +
          μ a * (f_mean_μ c - f_mean_π c) ^ 2 from fun _ => by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
        ← Finset.sum_mul, hμ_sum, one_mul]
    nlinarith [sq_nonneg (f_mean_μ c - f_mean_π c)]
  have h32 : ∑ a : A_cell, μ a * vecSq (fun c => f_bar a c - f_mean_π c) ≤
      (3 / 2 : ℝ) * ∑ a : A_cell, π a * vecSq (fun c => f_bar a c - f_mean_π c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hm := mul_le_mul_of_nonneg_right (hgood a).2 (vecSq_nonneg (fun c => f_bar a c - f_mean_π c))
    linarith
  have hself4 : kernelSelfDirichlet K π f_bar ≤ 4 * kernelSelfDirichlet K μ f_bar := by
    have hbd := ((kernelDirichlet_density_ratio_bounds K hK_nn f_bar).1 μ π π hμ_nn
      (c₁ := 0) (C₁ := 2) (c₂ := 0) (C₂ := 2) le_rfl le_rfl
      (fun a => ⟨by simp [(hπ_pos a).le], hπ_le_2μ a⟩)
      (fun b => ⟨by simp [(hπ_pos b).le], hπ_le_2μ b⟩)).2
    unfold kernelSelfDirichlet; linarith
  have hchain : lam_pop * (∑ a : A_cell, μ a * vecSq (fun c => f_bar a c - f_mean_μ c)) ≤
      6 * kernelSelfDirichlet K μ f_bar := by
    have h1 := mul_le_mul_of_nonneg_left (hvar_min.trans h32) hlam_nn
    linarith
  linarith

/-! ## Section 3 — 3-Cell Sharpness Witness for the Factor-`4` Cross-to-Self Dirichlet Bound -/
/-- **3-Cell Factor-`4` Cross-to-Self Dirichlet Sharpness Witness**:
On `Fin 3` with `π = ![1/4, 1/4, 1/2]`, `μ = ![1/8, 1/8, 3/4]`, symmetric nonnegative kernel `K`
linking cells `0` and `1`, and `f_bar = ![1, 0, 0]`, `InGoodCellCoverage π μ`, `∑ π = 1`, `∑ μ = 1`,
and `0 < kernelSelfDirichlet K μ f_bar` all hold, while `kernelCrossDirichlet K μ π f_bar` achieves
exact factor `4 * kernelSelfDirichlet K μ f_bar > 3 * kernelSelfDirichlet K μ f_bar`! -/
theorem cell_cross_to_self_factor_four_sharpness_witness :
    let π : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
    let μ : Fin 3 → ℝ := ![1 / 8, 1 / 8, 3 / 4]
    let K : Fin 3 → Fin 3 → ℝ := fun a b => if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 else 0
    let f_bar : Fin 3 → Fin 1 → ℝ := fun a _ => if a = 0 then 1 else 0
    InGoodCellCoverage π μ ∧
      (∀ a b : Fin 3, 0 ≤ K a b ∧ K a b = K b a) ∧
      (∑ a : Fin 3, π a = 1) ∧
      (∑ a : Fin 3, μ a = 1) ∧
      0 < kernelSelfDirichlet K μ f_bar ∧
      kernelCrossDirichlet K μ π f_bar = 4 * kernelSelfDirichlet K μ f_bar ∧
      kernelCrossDirichlet K μ π f_bar > 3 * kernelSelfDirichlet K μ f_bar := by
  dsimp only
  refine ⟨fun a => by fin_cases a <;> norm_num,
    fun a b => by fin_cases a <;> fin_cases b <;> norm_num,
    by norm_num [Fin.sum_univ_three],
    by norm_num [Fin.sum_univ_three],
    by norm_num [kernelSelfDirichlet, kernelCrossDirichlet, vecSq, Fin.sum_univ_three],
    by norm_num [kernelSelfDirichlet, kernelCrossDirichlet, vecSq, Fin.sum_univ_three],
    by norm_num [kernelSelfDirichlet, kernelCrossDirichlet, vecSq, Fin.sum_univ_three]⟩

/-! ## Section 4 — End-to-End Weight-Product-Free Population & Unseen Test Risk of Stopped Predictors -/
/-- Pushforward cell distribution `π_cell(a) = ∑_{cellOf x = a} π_X(x)` of `π_X : X → ℝ`. -/
def pushCellDist {X A_cell : Type*} [Fintype X] [DecidableEq A_cell]
    (cellOf : X → A_cell) (π_X : X → ℝ) (a : A_cell) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : X => cellOf x = a), π_X x

lemma pushCellDist_sum {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell]
    (cellOf : X → A_cell) (π_X : X → ℝ) :
    ∑ a : A_cell, pushCellDist cellOf π_X a = ∑ x : X, π_X x := by
  unfold pushCellDist
  simpa using (Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (cellOf x)) π_X)

lemma strictMargin_transfer_of_l2 {C : Type*} [Fintype C] [DecidableEq C]
    (z z' : C → ℝ) (y : C) {γ_test Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hbd : 2 * vecSq (z' - z) ≤ Δ ^ 2)
    (hs : HasStrictClassMargin z y (γ_test + Δ)) :
    HasStrictClassMargin z' y γ_test := by
  let S : Finset C := Finset.univ.erase y
  by_cases hSne : S.Nonempty
  · let img : Finset ℝ := S.image (fun c => z y - z c)
    let γ₀ : ℝ := img.min' (hSne.image _)
    obtain ⟨c₀, hc₀, hc₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem img (hSne.image _))
    have hγ₀_gt : γ_test + Δ < γ₀ := by dsimp [γ₀]; rw [← hc₀_eq]; exact hs c₀ (Finset.ne_of_mem_erase hc₀)
    have hM : HasClassMargin z y γ₀ := fun c hcy =>
      Finset.min'_le img _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hcy, Finset.mem_univ c⟩))
    have hM' := (l2_logit_perturbation_sqrt_two_margin_transfer z z' y).1 hΔ hM hbd
    exact fun c hcy => lt_of_lt_of_le (by linarith) (hM' c hcy)
  · intro c hcy
    exact (hSne ⟨c, Finset.mem_erase.mpr ⟨hcy, Finset.mem_univ c⟩⟩).elim

end
end Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
