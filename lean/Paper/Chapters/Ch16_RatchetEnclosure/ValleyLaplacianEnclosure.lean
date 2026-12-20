module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
public import Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.ValleyLaplacianEnclosure`

Chapter 16 (`\label{thm:ch10-unseen-test-generalization}`):
Measure-Weighted Valley-Laplacian Unseen Test-Risk Enclosure (Finite Ratchet Enclosure).
-/

namespace Paper.Chapters.Ch16_RatchetEnclosure.ValleyLaplacianEnclosure

open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open scoped BigOperators
export Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
  (stopped_predictor_scale_invariant_snr_risk_ceiling
   bregman_effective_lipschitz_intra_cell_enclosure
   bregman_effective_lipschitz_intra_cell_enclosure_l2_cell
   ratchet_flow_spatial_filtering_anisotropic_enclosure
   ratchet_flow_spatial_filtering_anisotropic_enclosure_l2_cell)

@[expose] public section
noncomputable section
set_option autoImplicit false

section DensityValley
section DensityValley
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open scoped BigOperators
open Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization

/-- **Theorem 3B (`density_laplacian_valley_test_risk_ceiling`)**. -/
theorem density_laplacian_valley_test_risk_ceiling
    {X C : Type*} [Fintype X] [Fintype C] [DecidableEq C]
    (K : X → X → ℝ) (μ ν : X → ℝ) (f : X → C → ℝ) (f_bar : C → ℝ) (y : C)
    {κ_cov K_max lam_tr γ_tr γ_test : ℝ}
    (hK_nn : ∀ x x' : X, 0 ≤ K x x') (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ x x' : X, K x x' ≤ K_max)
    (hμ_nn : ∀ x : X, 0 ≤ μ x) (hν_nn : ∀ x' : X, 0 ≤ ν x') (hκ : 0 < κ_cov) (hlam : 0 < lam_tr)
    (hcov : ∀ x' : X, κ_cov ≤ ∑ x : X, μ x * K x x')
    (hPoincare : lam_tr * (∑ x : X, μ x * vecSq (fun c => f x c - f_bar c)) ≤ kernelSelfDirichlet K μ f)
    (hMargin : HasClassMargin f_bar y γ_tr) (hγ : γ_test < γ_tr) :
    (∑ x' : X, ν x' * marginErrInd (f x') y γ_test ≤
      (4 / (κ_cov * (γ_tr - γ_test) ^ 2)) * (kernelCrossDirichlet K μ ν f +
        ((∑ x' : X, ν x') * K_max / lam_tr) * kernelSelfDirichlet K μ f)) ∧
    ((∑ x' : X, ν x' ≤ 1) → ∑ x' : X, ν x' * marginErrInd (f x') y γ_test ≤
      (4 / (κ_cov * (γ_tr - γ_test) ^ 2)) * (kernelCrossDirichlet K μ ν f +
        (K_max / lam_tr) * kernelSelfDirichlet K μ f)) := by
  have hDisp := wide_dense_valley_two_scale_dispersion_le K μ ν f f_bar
    hK_nn hK_max hμ_nn hν_nn hκ hlam hcov hPoincare
  have hgap_pos : 0 < (γ_tr - γ_test) ^ 2 := sq_pos_of_pos (sub_pos.mpr hγ)
  have hRiskDisp : ((γ_tr - γ_test) ^ 2 / 2) * (∑ x' : X, ν x' * marginErrInd (f x') y γ_test) ≤
      ∑ x' : X, ν x' * vecSq (fun c => f x' c - f_bar c) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x' _ => ?_
    have hm := mul_le_mul_of_nonneg_left
      ((l2_logit_perturbation_sqrt_two_margin_transfer f_bar (f x') y).2 hMargin hγ) (hν_nn x')
    exact (show ((γ_tr - γ_test) ^ 2 / 2) * (ν x' * marginErrInd (f x') y γ_test) =
      ν x' * (((γ_tr - γ_test) ^ 2 / 2) * marginErrInd (f x') y γ_test) by ring).le.trans
      (hm.trans_eq (by simp [vecSq, Pi.sub_apply]))
  have hHomog : ∑ x' : X, ν x' * marginErrInd (f x') y γ_test ≤
      (4 / (κ_cov * (γ_tr - γ_test) ^ 2)) * (kernelCrossDirichlet K μ ν f +
        ((∑ x' : X, ν x') * K_max / lam_tr) * kernelSelfDirichlet K μ f) := by
    have hmul := mul_le_mul_of_nonneg_left (hRiskDisp.trans hDisp) (div_nonneg two_pos.le hgap_pos.le)
    refine (hmul.trans_eq' (by field_simp [hgap_pos.ne'])).trans_eq ?_
    field_simp [hgap_pos.ne', hκ.ne', hlam.ne']; ring
  refine ⟨hHomog, fun hν_le1 => hHomog.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))⟩
  have h1 : (∑ x' : X, ν x') * K_max / lam_tr ≤ K_max / lam_tr :=
    div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right hν_le1 hKmax_nn).trans_eq (one_mul _)) hlam.le
  exact mul_le_mul_of_nonneg_right h1 (kernelSelfDirichlet_nonneg K μ f hK_nn hμ_nn)

end DensityValley

section StoppedPredictor
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open scoped BigOperators
open Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk

/-- **End-to-End Stopped-Predictor Population & Expected Unseen Test Margin Risk Ceiling**:
Couples pre-training good cell coverage `InGoodCellCoverage`, deterministic cell operator transfer
(`(1/2) κ_pop` coverage, sharp factor-`4` cross-to-self Dirichlet, `lam_pop / 6` Poincaré), cell-level
`density_laplacian_valley_test_risk_ceiling`, factor-`√2` intra-cell perturbation `Δ_cell` via
`l2_logit_perturbation_sqrt_two_margin_transfer`, and zero-adaptivity test expectation to bound
population and expected `N'`-sample test margin risk of **any** adaptive stopped predictor `A ω` in
terms of `kernelSelfDirichlet K (empMeasure (cellOf ∘ ω)) f_bar` (**zero** depth-`L` weight product!). -/
theorem stopped_predictor_end_to_end_population_and_test_risk
    {X A_cell C : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell] [Fintype C] [DecidableEq C]
    (cellOf : X → A_cell) (π_X : X → ℝ)
    (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1)
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a)
    {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N')
    (A : (Fin N → X) → (X → C → ℝ)) (ω : Fin N → X)
    (f_bar : A_cell → C → ℝ) (K : A_cell → A_cell → ℝ) (y_val : C)
    {κ_pop K_max lam_pop γ_tr γ_test Δ_cell : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max)
    (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hΔ : 0 ≤ Δ_cell) (hγ : γ_test + Δ_cell < γ_tr)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellDist cellOf π_X a * K a b)
    (hPoinc_pop :
      let f_mean_π : C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
      lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
        kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar)
    (hMargin :
      let f_mean_μ : C → ℝ := fun c => ∑ a : A_cell, empMeasure (cellOf ∘ ω) a * f_bar a c
      HasClassMargin f_mean_μ y_val γ_tr)
    (hintra : ∀ x : X, 2 * vecSq (fun c => A ω x c - f_bar (cellOf x) c) ≤ Δ_cell ^ 2) :
    let μ_cell := empMeasure (cellOf ∘ ω)
    let R_bound := (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
      ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar)
    ∑ x : X, π_X x * marginErrInd (A ω x) y_val γ_test ≤ R_bound ∧
      ∑ ω' : Fin N' → X,
        prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (A ω x') y_val γ_test) ≤
          R_bound := by
  intro μ_cell R_bound
  set π_cell := pushCellDist cellOf π_X
  have hπc_sum : ∑ a : A_cell, π_cell a = 1 := (pushCellDist_sum cellOf π_X).trans hπX_sum
  have hμc_sum : ∑ a : A_cell, μ_cell a = 1 := empMeasure_sum_eq_one hN (cellOf ∘ ω)
  have hμc_nn : ∀ a : A_cell, 0 ≤ μ_cell a :=
    fun a => (mul_nonneg (by norm_num) (hπ_cell_pos a).le).trans (hgood a).1
  obtain ⟨hcov_tr, hcross4, hpoinc_tr⟩ :=
    (pre_training_cell_chebyshev_and_operator_transfer (C := C) π_cell hπ_cell_pos hπc_sum hN).2.2
      μ_cell K f_bar hgood hK_nn
  have hcov_emp : ∀ b : A_cell, (1 / 2 : ℝ) * κ_pop ≤ ∑ a : A_cell, μ_cell a * K a b :=
    hcov_tr hcov_pop
  have hpoinc_emp := hpoinc_tr hμc_sum hlam.le hPoinc_pop
  have hcell_ceil := (density_laplacian_valley_test_risk_ceiling K μ_cell π_cell f_bar
    (fun c => ∑ a : A_cell, μ_cell a * f_bar a c) y_val
    hK_nn hKmax_nn hK_max hμc_nn (fun a => (hπ_cell_pos a).le)
    (mul_pos (by norm_num) hκ) (div_pos hlam (by norm_num))
    hcov_emp hpoinc_emp hMargin hγ).2 hπc_sum.le
  have hpt_err : ∀ x : X, marginErrInd (A ω x) y_val γ_test ≤
      marginErrInd (f_bar (cellOf x)) y_val (γ_test + Δ_cell) := fun x => by
    classical
    unfold marginErrInd
    by_cases hs : HasStrictClassMargin (f_bar (cellOf x)) y_val (γ_test + Δ_cell)
    · have hs' := strictMargin_transfer_of_l2 (f_bar (cellOf x)) (A ω x) y_val hΔ (hintra x) hs
      rw [ite_eq_left_iff.mpr fun h => (h hs').elim, ite_eq_left_iff.mpr fun h => (h hs).elim]
    · rw [ite_eq_right_iff.mpr fun h => (hs h).elim]
      by_cases hs' : HasStrictClassMargin (A ω x) y_val γ_test
      · rw [ite_eq_left_iff.mpr fun h => (h hs').elim]; exact zero_le_one
      · rw [ite_eq_right_iff.mpr fun h => (hs' h).elim]
  have hpop_le_cell : ∑ x : X, π_X x * marginErrInd (A ω x) y_val γ_test ≤
      ∑ a : A_cell, π_cell a * marginErrInd (f_bar a) y_val (γ_test + Δ_cell) := by
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt_err x) (hπX_nn x)).trans_eq ?_
    rw [← Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (cellOf x))]
    exact Finset.sum_congr rfl fun a _ =>
      (Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]).trans
        (Finset.sum_mul _ _ _).symm
  have hgap_pos : 0 < (γ_tr - Δ_cell - γ_test) ^ 2 := sq_pos_of_pos (by linarith)
  have hcell_le_R : ∑ a : A_cell, π_cell a * marginErrInd (f_bar a) y_val (γ_test + Δ_cell) ≤ R_bound := by
    refine hcell_ceil.trans ?_
    have h1 : 4 / ((1 / 2 : ℝ) * κ_pop * (γ_tr - (γ_test + Δ_cell)) ^ 2) =
        8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2) := by
      rw [show γ_tr - (γ_test + Δ_cell) = γ_tr - Δ_cell - γ_test by ring]
      field_simp [hκ.ne', hgap_pos.ne']; ring
    have h2 : K_max / (lam_pop / 6) = 6 * K_max / lam_pop := by field_simp [hlam.ne']
    rw [h1, h2]
    have hcoeff_nn : 0 ≤ 8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2) := by positivity
    refine (mul_le_mul_of_nonneg_left (add_le_add hcross4 le_rfl) hcoeff_nn).trans_eq ?_
    dsimp [R_bound]; ring
  have hpop : ∑ x : X, π_X x * marginErrInd (A ω x) y_val γ_test ≤ R_bound :=
    hpop_le_cell.trans hcell_le_R
  have htest_eq := (test_side_zero_adaptivity_dirichlet_and_risk_identities
    π_X hπX_sum hN' A ω (fun _ _ => 0) (fun _ => y_val) γ_test).2.2
  exact ⟨hpop, htest_eq.le.trans hpop⟩

/-- **`L^∞`-Free (`L²`-Markov) End-to-End Stopped-Predictor Population & Test Margin Risk Ceiling**:
Relaxes the all-point `L^∞` intra-cell hypothesis `hintra` in
`stopped_predictor_end_to_end_population_and_test_risk` to the population `L²(π_X)` intra-cell
energy `E_intra := ∑ x, π_X x * ‖A ω x - f_bar (cellOf x)‖₂²`, tolerating arbitrary cell-boundary
or outlier points via Markov's inequality while remaining completely free of covering numbers and
depth-`L` weight products. -/
theorem stopped_predictor_end_to_end_population_and_test_risk_l2
    {X A_cell C : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell] [Fintype C] [DecidableEq C]
    (cellOf : X → A_cell) (π_X : X → ℝ)
    (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1)
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a)
    {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N')
    (A : (Fin N → X) → (X → C → ℝ)) (ω : Fin N → X)
    (f_bar : A_cell → C → ℝ) (K : A_cell → A_cell → ℝ) (y_val : C)
    {κ_pop K_max lam_pop γ_tr γ_test Δ_cell : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max)
    (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hΔ : 0 < Δ_cell) (hγ : γ_test + Δ_cell < γ_tr)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellDist cellOf π_X a * K a b)
    (hPoinc_pop :
      let f_mean_π : C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
      lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
        kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar)
    (hMargin :
      let f_mean_μ : C → ℝ := fun c => ∑ a : A_cell, empMeasure (cellOf ∘ ω) a * f_bar a c
      HasClassMargin f_mean_μ y_val γ_tr) :
    let μ_cell := empMeasure (cellOf ∘ ω)
    let E_intra := ∑ x : X, π_X x * vecSq (fun c => A ω x c - f_bar (cellOf x) c)
    let R_bound := (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
      ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) +
      (2 / Δ_cell ^ 2) * E_intra
    ∑ x : X, π_X x * marginErrInd (A ω x) y_val γ_test ≤ R_bound ∧
      ∑ ω' : Fin N' → X,
        prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (A ω x') y_val γ_test) ≤
          R_bound := by
  intro μ_cell E_intra R_bound
  set π_cell := pushCellDist cellOf π_X
  have hπc_sum : ∑ a : A_cell, π_cell a = 1 := (pushCellDist_sum cellOf π_X).trans hπX_sum
  have hμc_sum : ∑ a : A_cell, μ_cell a = 1 := empMeasure_sum_eq_one hN (cellOf ∘ ω)
  have hμc_nn : ∀ a : A_cell, 0 ≤ μ_cell a :=
    fun a => (mul_nonneg (by norm_num) (hπ_cell_pos a).le).trans (hgood a).1
  obtain ⟨hcov_tr, hcross4, hpoinc_tr⟩ :=
    (pre_training_cell_chebyshev_and_operator_transfer (C := C) π_cell hπ_cell_pos hπc_sum hN).2.2
      μ_cell K f_bar hgood hK_nn
  have hcell_ceil := (density_laplacian_valley_test_risk_ceiling K μ_cell π_cell f_bar
    (fun c => ∑ a : A_cell, μ_cell a * f_bar a c) y_val
    hK_nn hKmax_nn hK_max hμc_nn (fun a => (hπ_cell_pos a).le)
    (mul_pos (by norm_num) hκ) (div_pos hlam (by norm_num))
    (hcov_tr hcov_pop) (hpoinc_tr hμc_sum hlam.le hPoinc_pop) hMargin hγ).2 hπc_sum.le
  have hpt_err : ∀ x : X, marginErrInd (A ω x) y_val γ_test ≤
      marginErrInd (f_bar (cellOf x)) y_val (γ_test + Δ_cell) +
        (2 / Δ_cell ^ 2) * vecSq (fun c => A ω x c - f_bar (cellOf x) c) := fun x => by
    classical
    by_cases hok : 2 * vecSq (fun c => A ω x c - f_bar (cellOf x) c) ≤ Δ_cell ^ 2
    · have hm : marginErrInd (A ω x) y_val γ_test ≤
          marginErrInd (f_bar (cellOf x)) y_val (γ_test + Δ_cell) := by
        unfold marginErrInd
        by_cases hs : HasStrictClassMargin (f_bar (cellOf x)) y_val (γ_test + Δ_cell)
        · have hs' := strictMargin_transfer_of_l2 (f_bar (cellOf x)) (A ω x) y_val hΔ.le hok hs
          rw [ite_eq_left_iff.mpr fun h => (h hs').elim, ite_eq_left_iff.mpr fun h => (h hs).elim]
        · rw [ite_eq_right_iff.mpr fun h => (hs h).elim]
          by_cases hs' : HasStrictClassMargin (A ω x) y_val γ_test
          · rw [ite_eq_left_iff.mpr fun h => (h hs').elim]; exact zero_le_one
          · rw [ite_eq_right_iff.mpr fun h => (hs' h).elim]
      have hnn : 0 ≤ (2 / Δ_cell ^ 2) * vecSq (fun c => A ω x c - f_bar (cellOf x) c) :=
        mul_nonneg (by positivity) (vecSq_nonneg _)
      linarith
    · have hgt : Δ_cell ^ 2 < 2 * vecSq (fun c => A ω x c - f_bar (cellOf x) c) := lt_of_not_ge hok
      have hone_le : (1 : ℝ) ≤ (2 / Δ_cell ^ 2) * vecSq (fun c => A ω x c - f_bar (cellOf x) c) := by
        rw [div_mul_eq_mul_div, one_le_div (sq_pos_of_pos hΔ)]; linarith
      have herr_le1 : marginErrInd (A ω x) y_val γ_test ≤ 1 := by
        unfold marginErrInd; split_ifs <;> norm_num
      have hbar_nn : 0 ≤ marginErrInd (f_bar (cellOf x)) y_val (γ_test + Δ_cell) := by
        unfold marginErrInd; split_ifs <;> norm_num
      linarith
  have hpop_le_split : ∑ x : X, π_X x * marginErrInd (A ω x) y_val γ_test ≤
      (∑ a : A_cell, π_cell a * marginErrInd (f_bar a) y_val (γ_test + Δ_cell)) +
        (2 / Δ_cell ^ 2) * E_intra := by
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt_err x) (hπX_nn x)
    refine hsum.trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (cellOf x))]
      exact Finset.sum_congr rfl fun a _ =>
        (Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]).trans
          (Finset.sum_mul _ _ _).symm
    · dsimp [E_intra]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
  have hgap_pos : 0 < (γ_tr - Δ_cell - γ_test) ^ 2 := sq_pos_of_pos (by linarith)
  have hcell_le_R : ∑ a : A_cell, π_cell a * marginErrInd (f_bar a) y_val (γ_test + Δ_cell) ≤
      (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
        ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) := by
    refine hcell_ceil.trans ?_
    have h1 : 4 / ((1 / 2 : ℝ) * κ_pop * (γ_tr - (γ_test + Δ_cell)) ^ 2) =
        8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2) := by
      rw [show γ_tr - (γ_test + Δ_cell) = γ_tr - Δ_cell - γ_test by ring]
      field_simp [hκ.ne', hgap_pos.ne']; ring
    have h2 : K_max / (lam_pop / 6) = 6 * K_max / lam_pop := by field_simp [hlam.ne']
    rw [h1, h2]
    have hcoeff_nn : 0 ≤ 8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2) := by positivity
    exact (mul_le_mul_of_nonneg_left (add_le_add hcross4 le_rfl) hcoeff_nn).trans_eq (by ring)
  have hpop : ∑ x : X, π_X x * marginErrInd (A ω x) y_val γ_test ≤ R_bound :=
    hpop_le_split.trans (add_le_add hcell_le_R le_rfl)
  have htest_eq := (test_side_zero_adaptivity_dirichlet_and_risk_identities
    π_X hπX_sum hN' A ω (fun _ _ => 0) (fun _ => y_val) γ_test).2.2
  exact ⟨hpop, htest_eq.le.trans hpop⟩

end StoppedPredictor
end DensityValley

end
end
end Paper.Chapters.Ch16_RatchetEnclosure.ValleyLaplacianEnclosure
