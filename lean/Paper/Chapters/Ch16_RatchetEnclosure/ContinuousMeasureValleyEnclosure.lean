module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.BregmanLipschitzCell

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.ContinuousMeasureValleyEnclosure`

Lifts Chapter 16's Wall-2 cell-partition generalization enclosure (`StoppedPredictorPopulationRisk`
and `Wall2.BregmanLipschitzCell`) from `[Fintype X]` to **arbitrary measurable spaces**
`(X, MeasurableSpace X)` and **arbitrary probability measures** `μ : MeasureTheory.Measure X`
`[MeasureTheory.IsProbabilityMeasure μ]`, including **arbitrary Borel probability measures on
continuous `ℝ^d` (`Fin d → ℝ`)**:

1. Pushforward finite cell probability `pushCellMeasure μ cellOf a := (μ (cellOf ⁻¹' {a})).toReal`
   (`0 ≤ π_cell a`, `∑ a, π_cell a = 1`) and continuous `L²(μ)` intra-cell variance
   `intraCellEnergyMeasure μ cellOf f f_bar := ∫ x, vecSq (fun c => f x c - f_bar (cellOf x) c) ∂μ`.
2. **`continuous_measure_cell_markov_risk_decomposition`**: pure Chebyshev–Markov + finite cell
   decomposition bounding both `μ.real {x | ¬ HasClassMargin (f x) c₀ γ_test}` and
   `μ.real {x | ¬ HasStrictClassMargin (f x) c₀ γ_test}` (`ZERO [Fintype X]`).
3. **`continuous_measure_valley_test_risk_enclosure`**: direct composition with the finite-cell
   Poincaré and good-coverage operator transfer on `A_cell` yielding the exact Chapter 16 Wall-2
   population risk ceiling on arbitrary probability spaces.
4. **`borel_rd_lipschitz_valley_test_risk_enclosure`** &
   **`borel_rd_bregman_stage_network_valley_enclosure`**: concrete continuous specializations on
   `Fin d → ℝ` for arbitrary Borel probability measures `μ` (including continuous Lebesgue measure on
   `[0, 1]^d`), discharging measurability and `L²(μ)` integrability directly from `L_eff`-Lipschitz
   continuity and yielding the exact Chapter 16 Wall-2 ceiling `R_lip`.
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.ContinuousMeasureValleyEnclosure

open Matrix MeasureTheory
open scoped BigOperators Classical Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm)
open Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Pushforward Finite Cell Probability & Continuous `L²(μ)` Intra-Cell Energy -/

/-- Pushforward finite cell probability `π_cell(a) = (μ (cellOf ⁻¹' {a})).toReal` of a probability
measure `μ` along a finite measurable cell partition `cellOf : X → A_cell`. -/
def pushCellMeasure {X A_cell : Type*} [MeasurableSpace X]
    (μ : Measure X) (cellOf : X → A_cell) (a : A_cell) : ℝ :=
  (μ (cellOf ⁻¹' {a})).toReal

lemma pushCellMeasure_eq_real {X A_cell : Type*} [MeasurableSpace X]
    (μ : Measure X) (cellOf : X → A_cell) (a : A_cell) :
    pushCellMeasure μ cellOf a = μ.real (cellOf ⁻¹' {a}) := rfl

lemma pushCellMeasure_nonneg {X A_cell : Type*} [MeasurableSpace X]
    (μ : Measure X) (cellOf : X → A_cell) (a : A_cell) :
    0 ≤ pushCellMeasure μ cellOf a := ENNReal.toReal_nonneg

lemma pushCellMeasure_sum_eq_one {X A_cell : Type*} [MeasurableSpace X] [Fintype A_cell]
    (μ : Measure X) [IsProbabilityMeasure μ] (cellOf : X → A_cell)
    (hcell : ∀ a : A_cell, MeasurableSet (cellOf ⁻¹' {a})) :
    ∑ a : A_cell, pushCellMeasure μ cellOf a = 1 := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset A_cell) (fun a => cellOf ⁻¹' {a}) :=
    fun a _ b _ hab => Set.disjoint_left.mpr fun x hxa hxb =>
      hab ((Set.mem_singleton_iff.mp hxa).symm.trans (Set.mem_singleton_iff.mp hxb))
  have huniv : (⋃ a ∈ (Finset.univ : Finset A_cell), cellOf ⁻¹' {a}) = Set.univ := by
    ext x; simp
  have hsum_enn : ∑ a : A_cell, μ (cellOf ⁻¹' {a}) = 1 := by
    rw [← measure_biUnion_finset hdisj (fun a _ => hcell a), huniv, measure_univ]
  unfold pushCellMeasure
  rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top μ _), hsum_enn, ENNReal.toReal_one]

/-- Continuous `L²(μ)` intra-cell logit variance `E_intra_μ = ∫ x, ‖f x - f_bar (cellOf x)‖₂² ∂μ`. -/
def intraCellEnergyMeasure {X A_cell : Type*} [MeasurableSpace X] {C : ℕ}
    (μ : Measure X) (cellOf : X → A_cell) (f : X → Fin C → ℝ) (f_bar : A_cell → Fin C → ℝ) : ℝ :=
  ∫ x, vecSq (fun c => f x c - f_bar (cellOf x) c) ∂μ

lemma intraCellEnergyMeasure_nonneg {X A_cell : Type*} [MeasurableSpace X] {C : ℕ}
    (μ : Measure X) (cellOf : X → A_cell) (f : X → Fin C → ℝ) (f_bar : A_cell → Fin C → ℝ) :
    0 ≤ intraCellEnergyMeasure μ cellOf f f_bar :=
  integral_nonneg fun _ => vecSq_nonneg _

/-! ## Section 2 — Continuous-Measure Cell-Markov Risk Decomposition (`ZERO [Fintype X]`) -/

/-- **Continuous-Measure Cell-Markov Risk Decomposition**:
For **any** measurable space `(X, MeasurableSpace X)`, **any** probability measure `μ`, **any**
finite cell partition `cellOf : X → A_cell`, and **any** `Δ_cell > 0` with integrable intra-cell
squared logit deviation `E_intra_μ := ∫ x, ‖f x - f_bar (cellOf x)‖₂² ∂μ`, both the non-strict
and strict continuous population margin-error probabilities are bounded by the finite-cell
`(γ_test + Δ_cell)`-margin risk plus the Chebyshev–Markov tail `(2 / Δ_cell ^ 2) * E_intra_μ`. -/
theorem continuous_measure_cell_markov_risk_decomposition
    {X A_cell : Type*} [MeasurableSpace X] [Fintype A_cell] {C : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ] (cellOf : X → A_cell)
    (f : X → Fin C → ℝ) (f_bar : A_cell → Fin C → ℝ) (c₀ : Fin C)
    {γ_test Δ_cell : ℝ} (hΔ : 0 < Δ_cell)
    (hint : Integrable (fun x => vecSq (fun c => f x c - f_bar (cellOf x) c)) μ) :
    let π_cell := pushCellMeasure μ cellOf
    let E_intra_μ := intraCellEnergyMeasure μ cellOf f f_bar
    μ.real {x : X | ¬ HasClassMargin (f x) c₀ γ_test} ≤
      (∑ a : A_cell, π_cell a * marginErrInd (f_bar a) c₀ (γ_test + Δ_cell)) +
        (2 / Δ_cell ^ 2) * E_intra_μ ∧
    μ.real {x : X | ¬ HasStrictClassMargin (f x) c₀ γ_test} ≤
      (∑ a : A_cell, π_cell a * marginErrInd (f_bar a) c₀ (γ_test + Δ_cell)) +
        (2 / Δ_cell ^ 2) * E_intra_μ := by
  intro π_cell E_intra_μ
  let g : X → ℝ := fun x => vecSq (fun c => f x c - f_bar (cellOf x) c)
  let ε : ℝ := Δ_cell ^ 2 / 2
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let Bad : Finset A_cell :=
    Finset.univ.filter (fun a : A_cell => ¬ HasStrictClassMargin (f_bar a) c₀ (γ_test + Δ_cell))
  let S_ns : Set X := {x : X | ¬ HasClassMargin (f x) c₀ γ_test}
  let S_err : Set X := {x : X | ¬ HasStrictClassMargin (f x) c₀ γ_test}
  let S_bad : Set X := ⋃ a ∈ Bad, cellOf ⁻¹' {a}
  let S_tail : Set X := {x : X | ε ≤ g x}
  have hns_sub : S_ns ⊆ S_err := fun x hx hstrict => hx fun c hc => (hstrict c hc).le
  have herr_sub : S_err ⊆ S_bad ∪ S_tail := fun x hx => by
    by_cases hs : HasStrictClassMargin (f_bar (cellOf x)) c₀ (γ_test + Δ_cell)
    · right; show ε ≤ g x; by_contra hlt
      have hlt' : g x < ε := lt_of_not_ge hlt
      have hbd : 2 * vecSq (f x - f_bar (cellOf x)) ≤ Δ_cell ^ 2 := by
        change 2 * g x ≤ Δ_cell ^ 2; dsimp [ε] at hlt'; linarith
      exact hx (strictMargin_transfer_of_l2 (f_bar (cellOf x)) (f x) c₀ hΔ.le hbd hs)
    · left; exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (cellOf x), hs⟩) rfl
  have hmeas_err : μ S_err ≤ (∑ a ∈ Bad, μ (cellOf ⁻¹' {a})) + μ S_tail :=
    (measure_mono herr_sub).trans
      ((measure_union_le S_bad S_tail).trans (add_le_add (measure_biUnion_finset_le Bad _) le_rfl))
  have hreal_err : μ.real S_err ≤ (∑ a ∈ Bad, π_cell a) + μ.real S_tail := by
    have hfin_sum : (∑ a ∈ Bad, μ (cellOf ⁻¹' {a})) ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun a _ => measure_lt_top μ _).ne
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_sum, measure_ne_top μ _⟩) hmeas_err
    rw [ENNReal.toReal_add hfin_sum (measure_ne_top μ _),
      ENNReal.toReal_sum fun a _ => measure_ne_top μ _] at hto
    exact hto
  have hbad_eq : ∑ a ∈ Bad, π_cell a =
      ∑ a : A_cell, π_cell a * marginErrInd (f_bar a) c₀ (γ_test + Δ_cell) := by
    dsimp [Bad]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ => ?_
    unfold marginErrInd
    by_cases hs : HasStrictClassMargin (f_bar a) c₀ (γ_test + Δ_cell) <;> simp [hs]
  have hmarkov_raw : ε * μ.real S_tail ≤ E_intra_μ :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ => vecSq_nonneg _) hint ε
  have htail_le : μ.real S_tail ≤ (2 / Δ_cell ^ 2) * E_intra_μ :=
    ((le_div_iff₀' hε_pos).mpr hmarkov_raw).trans_eq (by dsimp [ε]; field_simp [hΔ.ne'])
  have hstrict_le : μ.real S_err ≤
      (∑ a : A_cell, π_cell a * marginErrInd (f_bar a) c₀ (γ_test + Δ_cell)) +
        (2 / Δ_cell ^ 2) * E_intra_μ := by rw [← hbad_eq]; linarith
  have hns_le : μ.real S_ns ≤ μ.real S_err :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hns_sub)
  exact ⟨hns_le.trans hstrict_le, hstrict_le⟩

/-! ## Section 3 — General Measure-Space Valley Test-Risk Enclosure -/

/-- **General Probability-Measure Wall-2 Valley Test-Risk Enclosure**:
Composes `continuous_measure_cell_markov_risk_decomposition` directly with the finite-cell
`InGoodCellCoverage` operator transfer (`pre_training_cell_chebyshev_and_operator_transfer`) and
Poincaré valley bound (`density_laplacian_valley_test_risk_bound`) on `A_cell`, proving the exact
Chapter 16 Wall-2 population risk ceiling on **any** measurable space `(X, MeasurableSpace X)` and
**any** probability measure `μ : Measure X` (`ZERO [Fintype X]`). -/
theorem continuous_measure_valley_test_risk_enclosure
    {X A_cell : Type*} [MeasurableSpace X] [Fintype A_cell] [DecidableEq A_cell] {C N : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ] (cellOf : X → A_cell)
    (hcell : ∀ a : A_cell, MeasurableSet (cellOf ⁻¹' {a}))
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellMeasure μ cellOf a) (hN : 0 < N) (ω : Fin N → X)
    (f : X → Fin C → ℝ) (f_bar : A_cell → Fin C → ℝ) (K : A_cell → A_cell → ℝ) (c₀ : Fin C)
    {κ_pop K_max lam_pop γ_tr γ_test Δ_cell : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hΔ : 0 < Δ_cell) (hγ : γ_test + Δ_cell < γ_tr)
    (hgood : InGoodCellCoverage (pushCellMeasure μ cellOf) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellMeasure μ cellOf a * K a b)
    (hPoinc_pop :
      let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellMeasure μ cellOf a * f_bar a c
      lam_pop * (∑ a : A_cell, pushCellMeasure μ cellOf a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
        kernelSelfDirichlet K (pushCellMeasure μ cellOf) f_bar)
    (hMargin :
      let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, empMeasure (cellOf ∘ ω) a * f_bar a c
      HasClassMargin f_mean_μ c₀ γ_tr)
    (hint : Integrable (fun x => vecSq (fun c => f x c - f_bar (cellOf x) c)) μ) :
    let μ_cell := empMeasure (cellOf ∘ ω)
    let E_intra_μ := intraCellEnergyMeasure μ cellOf f f_bar
    let R_bound := (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
      ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) +
      (2 / Δ_cell ^ 2) * E_intra_μ
    μ.real {x : X | ¬ HasClassMargin (f x) c₀ γ_test} ≤ R_bound ∧
    μ.real {x : X | ¬ HasStrictClassMargin (f x) c₀ γ_test} ≤ R_bound := by
  intro μ_cell E_intra_μ R_bound
  set π_cell := pushCellMeasure μ cellOf
  have hπc_sum : ∑ a : A_cell, π_cell a = 1 := pushCellMeasure_sum_eq_one μ cellOf hcell
  have hμc_sum : ∑ a : A_cell, μ_cell a = 1 := empMeasure_sum_eq_one hN (cellOf ∘ ω)
  have hμc_nn : ∀ a : A_cell, 0 ≤ μ_cell a :=
    fun a => (mul_nonneg (by norm_num) (hπ_cell_pos a).le).trans (hgood a).1
  obtain ⟨hcov_tr, hcross4, hpoinc_tr⟩ :=
    (pre_training_cell_chebyshev_and_operator_transfer (C := Fin C) π_cell hπ_cell_pos hπc_sum hN).2.2
      μ_cell K f_bar hgood hK_nn
  have hcell_ceil := (density_laplacian_valley_test_risk_bound K μ_cell π_cell f_bar
    (fun c => ∑ a : A_cell, μ_cell a * f_bar a c) c₀ hK_nn hKmax_nn hK_max hμc_nn
    (fun a => (hπ_cell_pos a).le) (mul_pos (by norm_num) hκ) (div_pos hlam (by norm_num))
    (hcov_tr hcov_pop) (hpoinc_tr hμc_sum hlam.le hPoinc_pop) hMargin hγ).2 hπc_sum.le
  have hgap_pos : 0 < (γ_tr - Δ_cell - γ_test) ^ 2 := sq_pos_of_pos (by linarith)
  have hcell_le : ∑ a : A_cell, π_cell a * marginErrInd (f_bar a) c₀ (γ_test + Δ_cell) ≤
      (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
        ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) := by
    refine hcell_ceil.trans ?_
    have h1 : 4 / ((1 / 2 : ℝ) * κ_pop * (γ_tr - (γ_test + Δ_cell)) ^ 2) =
        8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2) := by
      rw [show γ_tr - (γ_test + Δ_cell) = γ_tr - Δ_cell - γ_test by ring]
      field_simp [hκ.ne', hgap_pos.ne']; ring
    have h2 : K_max / (lam_pop / 6) = 6 * K_max / lam_pop := by field_simp [hlam.ne']
    rw [h1, h2]
    exact (mul_le_mul_of_nonneg_left (add_le_add hcross4 le_rfl) (by positivity)).trans_eq (by ring)
  obtain ⟨hns_dec, hstr_dec⟩ :=
    continuous_measure_cell_markov_risk_decomposition μ cellOf f f_bar c₀ hΔ hint
  exact ⟨hns_dec.trans (add_le_add hcell_le le_rfl), hstr_dec.trans (add_le_add hcell_le le_rfl)⟩

/-! ## Section 4 — Concrete Continuous Specialization on `ℝ^d` (`Fin d → ℝ`) with Borel `μ` -/

private lemma continuous_of_vecNorm_lipschitz {d C : ℕ}
    (f : (Fin d → ℝ) → Fin C → ℝ) {L_eff : ℝ} (hL : 0 ≤ L_eff)
    (hlip : ∀ x x' : Fin d → ℝ, vecNorm (f x - f x') ≤ L_eff * vecNorm (x - x')) :
    Continuous f := by
  refine continuous_pi fun c => Metric.continuous_iff.mpr fun x ε hε => ?_
  have hden_pos : 0 < (L_eff + 1) * (Real.sqrt (d : ℝ) + 1) := by positivity
  refine ⟨ε / ((L_eff + 1) * (Real.sqrt (d : ℝ) + 1)), div_pos hε hden_pos, fun y hy => ?_⟩
  set δ : ℝ := ε / ((L_eff + 1) * (Real.sqrt (d : ℝ) + 1))
  have hδ_pos : 0 < δ := div_pos hε hden_pos
  have hnorm_in_sq : vecNormSq (y - x) ≤ (d : ℝ) * δ ^ 2 := by
    unfold vecNormSq
    calc ∑ j : Fin d, (y j - x j) ^ 2
        ≤ ∑ _j : Fin d, δ ^ 2 := Finset.sum_le_sum fun j _ => by
          have hj : |y j - x j| ≤ δ := by
            simpa [Real.dist_eq] using (dist_le_pi_dist y x j).trans hy.le
          exact (sq_abs (y j - x j)) ▸ pow_le_pow_left₀ (abs_nonneg _) hj 2
      _ = (d : ℝ) * δ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnorm_in : vecNorm (y - x) ≤ Real.sqrt (d : ℝ) * δ := by
    unfold vecNorm
    calc Real.sqrt (vecNormSq (y - x))
        ≤ Real.sqrt ((d : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hnorm_in_sq
      _ = Real.sqrt (d : ℝ) * δ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hδ_pos.le]
  have hcoord : |f y c - f x c| ≤ vecNorm (f y - f x) := by
    have hsq : (f y c - f x c) ^ 2 ≤ vecNormSq (f y - f x) :=
      Finset.single_le_sum (f := fun k : Fin C => (f y k - f x k) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hchain : |f y c - f x c| ≤ L_eff * Real.sqrt (d : ℝ) * δ :=
    hcoord.trans ((hlip y x).trans ((mul_le_mul_of_nonneg_left hnorm_in hL).trans_eq (by ring)))
  have hstrict : L_eff * Real.sqrt (d : ℝ) * δ < ε := by
    have hlt_fac : L_eff * Real.sqrt (d : ℝ) < (L_eff + 1) * (Real.sqrt (d : ℝ) + 1) := by
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    have hm := mul_lt_mul_of_pos_right hlt_fac hδ_pos
    have hcancel : (L_eff + 1) * (Real.sqrt (d : ℝ) + 1) * δ = ε := by
      dsimp [δ]; field_simp [hden_pos.ne']
    linarith
  simpa [Real.dist_eq] using lt_of_le_of_lt hchain hstrict

private lemma measurable_comp_finite_cell {X A_cell Y : Type*}
    [MeasurableSpace X] [Fintype A_cell] [MeasurableSpace Y]
    (cellOf : X → A_cell) (hcell : ∀ a : A_cell, MeasurableSet (cellOf ⁻¹' {a}))
    (g : A_cell → Y) :
    Measurable (fun x : X => g (cellOf x)) := by
  intro s _
  have heq : (fun x : X => g (cellOf x)) ⁻¹' s =
      ⋃ a ∈ Finset.univ.filter (fun a : A_cell => g a ∈ s), cellOf ⁻¹' {a} := by
    ext x; simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun a _ => hcell a

private lemma measurable_intraCell_vecSq {d C : ℕ} {A_cell : Type*} [Fintype A_cell]
    (cellOf : (Fin d → ℝ) → A_cell) (hcell : ∀ a : A_cell, MeasurableSet (cellOf ⁻¹' {a}))
    (f : (Fin d → ℝ) → Fin C → ℝ) {L_eff : ℝ} (hL : 0 ≤ L_eff)
    (hlip : ∀ x x' : Fin d → ℝ, vecNorm (f x - f x') ≤ L_eff * vecNorm (x - x'))
    (f_bar : A_cell → Fin C → ℝ) :
    Measurable (fun x : Fin d → ℝ => vecSq (fun c => f x c - f_bar (cellOf x) c)) := by
  have hf_meas : Measurable f := (continuous_of_vecNorm_lipschitz f hL hlip).measurable
  have hfbar_meas : Measurable (fun x : Fin d → ℝ => f_bar (cellOf x)) :=
    measurable_comp_finite_cell cellOf hcell f_bar
  unfold vecSq
  refine Finset.measurable_sum Finset.univ fun c _ => ?_
  exact (((measurable_pi_apply c).comp hf_meas).sub
    ((measurable_pi_apply c).comp hfbar_meas)).pow_const 2

/-- **Concrete Continuous `ℝ^d` Borel Wall-2 Valley Enclosure (General `L_eff`-Lipschitz Predictor)**:
For **any** dimension `d : ℕ`, **any** Borel probability measure `μ : Measure (Fin d → ℝ)`
`[IsProbabilityMeasure μ]`, **any** finite Borel-measurable cell partition `cellOf : (Fin d → ℝ) → A_cell`,
and **any** `L_eff`-Lipschitz predictor `f : (Fin d → ℝ) → Fin C → ℝ` with cell representatives
`f_bar a := f (x_rep a)`:
1. **(a) `L²(μ)` intra-cell variance** `∫ x, ‖x - x_rep (cellOf x)‖₂² ∂μ ≤ δ_cell_sq` automatically
   discharges `Integrable` and bounds `E_intra_μ ≤ L_eff ^ 2 * δ_cell_sq` and continuous population
   margin risk by the exact Chapter 16 ceiling `R_lip`.
2. **(b) Bounded cell radius** `∀ x, ‖x - x_rep (cellOf x)‖₂ ≤ δ_cell` needs **zero** `Integrable`
   hypothesis and proves `E_intra_μ ≤ L_eff ^ 2 * δ_cell ^ 2` and the exact `R_lip` ceiling. -/
theorem borel_rd_lipschitz_valley_test_risk_enclosure
    {A_cell : Type*} [Fintype A_cell] [DecidableEq A_cell] {d C N : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (cellOf : (Fin d → ℝ) → A_cell)
    (hcell : ∀ a : A_cell, MeasurableSet (cellOf ⁻¹' {a}))
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellMeasure μ cellOf a) (hN : 0 < N)
    (ω : Fin N → (Fin d → ℝ)) (f : (Fin d → ℝ) → Fin C → ℝ) (x_rep : A_cell → (Fin d → ℝ))
    {L_eff : ℝ} (hL : 0 ≤ L_eff)
    (hlip : ∀ x x' : Fin d → ℝ, vecNorm (f x - f x') ≤ L_eff * vecNorm (x - x'))
    (K : A_cell → A_cell → ℝ) (c₀ : Fin C) {κ_pop K_max lam_pop γ_tr γ_test Δ_cell : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hΔ : 0 < Δ_cell) (hγ : γ_test + Δ_cell < γ_tr)
    (hgood : InGoodCellCoverage (pushCellMeasure μ cellOf) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellMeasure μ cellOf a * K a b)
    (hPoinc_pop :
      let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a)
      let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellMeasure μ cellOf a * f_bar a c
      lam_pop * (∑ a : A_cell, pushCellMeasure μ cellOf a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
        kernelSelfDirichlet K (pushCellMeasure μ cellOf) f_bar)
    (hMargin :
      let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a)
      let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, empMeasure (cellOf ∘ ω) a * f_bar a c
      HasClassMargin f_mean_μ c₀ γ_tr) :
    let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a)
    let μ_cell := empMeasure (cellOf ∘ ω)
    (∀ {δ_cell_sq : ℝ},
      Integrable (fun x : Fin d → ℝ => vecNormSq (x - x_rep (cellOf x))) μ →
      (∫ x, vecNormSq (x - x_rep (cellOf x)) ∂μ ≤ δ_cell_sq) →
      let R_lip := (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
          ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) +
        (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell_sq)
      intraCellEnergyMeasure μ cellOf f f_bar ≤ L_eff ^ 2 * δ_cell_sq ∧
      μ.real {x : Fin d → ℝ | ¬ HasClassMargin (f x) c₀ γ_test} ≤ R_lip ∧
      μ.real {x : Fin d → ℝ | ¬ HasStrictClassMargin (f x) c₀ γ_test} ≤ R_lip) ∧
    (∀ {δ_cell : ℝ},
      (∀ x : Fin d → ℝ, vecNorm (x - x_rep (cellOf x)) ≤ δ_cell) →
      let R_lip := (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
          ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) +
        (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell ^ 2)
      intraCellEnergyMeasure μ cellOf f f_bar ≤ L_eff ^ 2 * δ_cell ^ 2 ∧
      μ.real {x : Fin d → ℝ | ¬ HasClassMargin (f x) c₀ γ_test} ≤ R_lip ∧
      μ.real {x : Fin d → ℝ | ¬ HasStrictClassMargin (f x) c₀ γ_test} ≤ R_lip) := by
  intro f_bar μ_cell
  have hmeas_g : Measurable (fun x : Fin d → ℝ => vecSq (fun c => f x c - f_bar (cellOf x) c)) :=
    measurable_intraCell_vecSq cellOf hcell f hL hlip f_bar
  have hpt_sq : ∀ x : Fin d → ℝ,
      vecSq (fun c => f x c - f_bar (cellOf x) c) ≤ L_eff ^ 2 * vecNormSq (x - x_rep (cellOf x)) :=
    fun x => by
      have hsq := pow_le_pow_left₀ (vecNorm_nonneg _) (hlip x (x_rep (cellOf x))) 2
      rw [sq_vecNorm, mul_pow, sq_vecNorm] at hsq
      simpa [f_bar, vecSq, vecNormSq, Pi.sub_apply] using hsq
  refine ⟨fun {δ_cell_sq} hint_x hvar_x => ?_, fun {δ_cell} hrad => ?_⟩
  · have hdom : Integrable (fun x : Fin d → ℝ => L_eff ^ 2 * vecNormSq (x - x_rep (cellOf x))) μ :=
      hint_x.const_mul (L_eff ^ 2)
    have hint_g : Integrable (fun x : Fin d → ℝ => vecSq (fun c => f x c - f_bar (cellOf x) c)) μ :=
      hdom.mono' hmeas_g.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (vecSq_nonneg _)]; exact hpt_sq x)
    have hE : intraCellEnergyMeasure μ cellOf f f_bar ≤ L_eff ^ 2 * δ_cell_sq := by
      unfold intraCellEnergyMeasure
      calc ∫ x, vecSq (fun c => f x c - f_bar (cellOf x) c) ∂μ
          ≤ ∫ x, L_eff ^ 2 * vecNormSq (x - x_rep (cellOf x)) ∂μ :=
            integral_mono hint_g hdom hpt_sq
        _ = L_eff ^ 2 * ∫ x, vecNormSq (x - x_rep (cellOf x)) ∂μ := integral_const_mul _ _
        _ ≤ L_eff ^ 2 * δ_cell_sq := mul_le_mul_of_nonneg_left hvar_x (sq_nonneg L_eff)
    obtain ⟨hns, hstr⟩ := continuous_measure_valley_test_risk_enclosure μ cellOf hcell hπ_cell_pos
      hN ω f f_bar K c₀ hK_nn hKmax_nn hK_max hκ hlam hΔ hγ hgood hcov_pop hPoinc_pop hMargin hint_g
    exact ⟨hE,
      hns.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by positivity))),
      hstr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by positivity)))⟩
  · have hpt_const : ∀ x : Fin d → ℝ,
        vecSq (fun c => f x c - f_bar (cellOf x) c) ≤ L_eff ^ 2 * δ_cell ^ 2 := fun x =>
      (hpt_sq x).trans (mul_le_mul_of_nonneg_left
        (by rw [← sq_vecNorm]; exact pow_le_pow_left₀ (vecNorm_nonneg _) (hrad x) 2)
        (sq_nonneg L_eff))
    have hdom : Integrable (fun _ : Fin d → ℝ => L_eff ^ 2 * δ_cell ^ 2) μ := integrable_const _
    have hint_g : Integrable (fun x : Fin d → ℝ => vecSq (fun c => f x c - f_bar (cellOf x) c)) μ :=
      hdom.mono' hmeas_g.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (vecSq_nonneg _)]; exact hpt_const x)
    have hE : intraCellEnergyMeasure μ cellOf f f_bar ≤ L_eff ^ 2 * δ_cell ^ 2 := by
      unfold intraCellEnergyMeasure
      calc ∫ x, vecSq (fun c => f x c - f_bar (cellOf x) c) ∂μ
          ≤ ∫ _x, L_eff ^ 2 * δ_cell ^ 2 ∂μ := integral_mono hint_g hdom hpt_const
        _ = L_eff ^ 2 * δ_cell ^ 2 := by simp
    obtain ⟨hns, hstr⟩ := continuous_measure_valley_test_risk_enclosure μ cellOf hcell hπ_cell_pos
      hN ω f f_bar K c₀ hK_nn hKmax_nn hK_max hκ hlam hΔ hγ hgood hcov_pop hPoinc_pop hMargin hint_g
    exact ⟨hE,
      hns.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by positivity))),
      hstr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by positivity)))⟩

/-- **Continuous `ℝ^{m 0}` Borel Specialization for `(M1)+(M2)` Multi-Stage Networks (`R_lip`)**:
Instantiates `borel_rd_lipschitz_valley_test_risk_enclosure` directly on `stageNetworkEval` with
operator displacement budget `B_disp` (`L_eff := (G_out0 + B_disp) * ∏_{ℓ < L} W.L_σ * (G_0 ℓ + B_disp)`),
recovering the exact Chapter 16 Wall-2 population risk ceiling `R_lip` from `BregmanLipschitzCell`
for **any** Borel probability measure `μ` on continuous `Fin (m 0) → ℝ` (`ZERO [Fintype X]`). -/
theorem borel_rd_bregman_stage_network_valley_enclosure
    {A_cell : Type*} [Fintype A_cell] [DecidableEq A_cell] {m : ℕ → ℕ} {C N : ℕ}
    (L τ : ℕ) (W : OrderKJetMotherWavelet) (μ : Measure (Fin (m 0) → ℝ)) [IsProbabilityMeasure μ]
    (cellOf : (Fin (m 0) → ℝ) → A_cell) (hcell : ∀ a : A_cell, MeasurableSet (cellOf ⁻¹' {a}))
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellMeasure μ cellOf a) (hN : 0 < N)
    (ω : Fin N → (Fin (m 0) → ℝ))
    (A_lay : ∀ ℓ : ℕ, ℕ → Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) (W_out : ℕ → Matrix (Fin C) (Fin (m L)) ℝ)
    (b_out : Fin C → ℝ) {G_0 : ℕ → ℝ} {G_out0 B_disp δ_cell_sq : ℝ}
    (hG0 : ∀ ℓ, ℓ < L → 0 ≤ G_0 ℓ) (hGout0 : 0 ≤ G_out0) (hBdisp : 0 ≤ B_disp)
    (hW0_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_lay ℓ 0 *ᵥ u) ≤ G_0 ℓ * vecNorm u)
    (hΔ_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm ((A_lay ℓ τ - A_lay ℓ 0) *ᵥ u) ≤ B_disp * vecNorm u)
    (hWout0_op : ∀ u : Fin (m L) → ℝ, vecNorm (W_out 0 *ᵥ u) ≤ G_out0 * vecNorm u)
    (hΔout_op : ∀ u : Fin (m L) → ℝ, vecNorm ((W_out τ - W_out 0) *ᵥ u) ≤ B_disp * vecNorm u)
    (x_rep : A_cell → (Fin (m 0) → ℝ))
    (hint_x : Integrable (fun x : Fin (m 0) → ℝ => vecNormSq (x - x_rep (cellOf x))) μ)
    (hvar_x : ∫ x, vecNormSq (x - x_rep (cellOf x)) ∂μ ≤ δ_cell_sq)
    (K : A_cell → A_cell → ℝ) (c₀ : Fin C) {κ_pop K_max lam_pop γ_tr γ_test Δ_cell : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hΔ : 0 < Δ_cell) (hγ : γ_test + Δ_cell < γ_tr)
    (hgood : InGoodCellCoverage (pushCellMeasure μ cellOf) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellMeasure μ cellOf a * K a b)
    (hPoinc_pop :
      let f := stageNetworkEval W L (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out
      let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a)
      let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellMeasure μ cellOf a * f_bar a c
      lam_pop * (∑ a : A_cell, pushCellMeasure μ cellOf a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
        kernelSelfDirichlet K (pushCellMeasure μ cellOf) f_bar)
    (hMargin :
      let f := stageNetworkEval W L (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out
      let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a)
      let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, empMeasure (cellOf ∘ ω) a * f_bar a c
      HasClassMargin f_mean_μ c₀ γ_tr) :
    let L_eff : ℝ := (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_0 ℓ + B_disp))
    let f := stageNetworkEval W L (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out
    let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a)
    let μ_cell := empMeasure (cellOf ∘ ω)
    let R_lip := (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
        ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) +
      (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell_sq)
    (∀ x x' : Fin (m 0) → ℝ, vecNorm (f x - f x') ≤ L_eff * vecNorm (x - x')) ∧
    intraCellEnergyMeasure μ cellOf f f_bar ≤ L_eff ^ 2 * δ_cell_sq ∧
    μ.real {x : Fin (m 0) → ℝ | ¬ HasClassMargin (f x) c₀ γ_test} ≤ R_lip ∧
    μ.real {x : Fin (m 0) → ℝ | ¬ HasStrictClassMargin (f x) c₀ γ_test} ≤ R_lip := by
  intro L_eff f f_bar μ_cell R_lip
  have hL_nn : 0 ≤ L_eff :=
    mul_nonneg (add_nonneg hGout0 hBdisp)
      (Finset.prod_nonneg fun ℓ hℓ =>
        mul_nonneg W.hL_pos.le (add_nonneg (hG0 ℓ (Finset.mem_range.mp hℓ)) hBdisp))
  have hlip : ∀ x x' : Fin (m 0) → ℝ, vecNorm (f x - f x') ≤ L_eff * vecNorm (x - x') :=
    fun x x' => by
      have h := skipStageNetwork_lipschitz_of_op W L τ (fun _ => 0) (fun _ => 0) A_lay b_lay
        W_out b_out (S_op := fun _ => 0) (fun _ _ => le_rfl) hG0 (fun _ _ => hBdisp) hGout0 hBdisp
        (fun _ _ u => by simp [vecNorm, vecNormSq]) hW0_op hΔ_op hWout0_op hΔout_op x x'
      have heq : ∀ z, skipStageNetworkEval W L (fun _ => 0) (fun _ => 0)
          (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out z = f z := fun z => by
        ext c; simp [f, skipStageNetworkEval, stageNetworkEval, skipStageHiddenEval_zero_skip]
      have hL_eq : (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L,
          (|(0 : ℝ)| * 0 + W.L_σ * (G_0 ℓ + B_disp)) = L_eff := by
        dsimp [L_eff]; congr 1; exact Finset.prod_congr rfl fun _ _ => by simp
      simpa only [heq, hL_eq] using h
  obtain ⟨hE, hns, hstr⟩ := (borel_rd_lipschitz_valley_test_risk_enclosure μ cellOf hcell
    hπ_cell_pos hN ω f x_rep hL_nn hlip K c₀ hK_nn hKmax_nn hK_max hκ hlam hΔ hγ hgood
    hcov_pop hPoinc_pop hMargin).1 hint_x hvar_x
  exact ⟨hlip, hE, hns, hstr⟩

end
end Paper.Chapters.Ch16_RatchetEnclosure.ContinuousMeasureValleyEnclosure
