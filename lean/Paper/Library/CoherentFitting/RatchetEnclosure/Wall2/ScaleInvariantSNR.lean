module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.GramLoewner
public import Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle
public import Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
public import Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.ScaleInvariantSNR`

Shared L² end-to-end core, cell-mean intra-cell energy lemmas, and `(A1)` scale-invariant
`‖W_out‖_F`-free stopped-predictor population & unseen test risk ceilings.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (gram pairing quadForm gram_isHermitian quadForm_gram_eq_sum_sq quadForm_gram_nonneg)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (grassmannAlign_le_one)
open Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_add_le)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
  (spatialLayerAct spatialChainEval)

noncomputable section
set_option autoImplicit false

/-! ## Section 0 — Shared Linear-Algebra, Jensen, and L² End-to-End Helpers -/

theorem stopped_predictor_end_to_end_l2_core
    {X A_cell C : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell] [Fintype C] [DecidableEq C]
    (cellOf : X → A_cell) (π_X : X → ℝ)
    (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1)
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a)
    {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N')
    (A : (Fin N → X) → (X → C → ℝ)) (ω : Fin N → X)
    (f_bar : A_cell → C → ℝ) (K : A_cell → A_cell → ℝ) (y_val : C)
    {κ_pop K_max lam_pop γ_tr γ_test Δ_cell : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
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
      ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) + (2 / Δ_cell ^ 2) * E_intra
    ∑ x : X, π_X x * marginErrInd (A ω x) y_val γ_test ≤ R_bound ∧
      ∑ ω' : Fin N' → X,
        prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (A ω x') y_val γ_test) ≤ R_bound := by
  intro μ_cell E_intra R_bound
  set π_cell := pushCellDist cellOf π_X
  have hπc_sum : ∑ a : A_cell, π_cell a = 1 := (pushCellDist_sum cellOf π_X).trans hπX_sum
  have hμc_sum : ∑ a : A_cell, μ_cell a = 1 := empMeasure_sum_eq_one hN (cellOf ∘ ω)
  have hμc_nn : ∀ a : A_cell, 0 ≤ μ_cell a :=
    fun a => (mul_nonneg (by norm_num) (hπ_cell_pos a).le).trans (hgood a).1
  obtain ⟨hcov_tr, hcross4, hpoinc_tr⟩ := (pre_training_cell_chebyshev_and_operator_transfer
    (C := C) π_cell hπ_cell_pos hπc_sum hN).2.2 μ_cell K f_bar hgood hK_nn
  have hcell_ceil := (density_laplacian_valley_test_risk_bound K μ_cell π_cell f_bar
    (fun c => ∑ a : A_cell, μ_cell a * f_bar a c) y_val hK_nn hKmax_nn hK_max hμc_nn
    (fun a => (hπ_cell_pos a).le) (mul_pos (by norm_num) hκ) (div_pos hlam (by norm_num))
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
      linarith [mul_nonneg (by positivity : 0 ≤ 2 / Δ_cell ^ 2)
        (vecSq_nonneg (fun c => A ω x c - f_bar (cellOf x) c))]
    · have hgt : Δ_cell ^ 2 < 2 * vecSq (fun c => A ω x c - f_bar (cellOf x) c) := lt_of_not_ge hok
      have hone_le : (1 : ℝ) ≤ (2 / Δ_cell ^ 2) * vecSq (fun c => A ω x c - f_bar (cellOf x) c) := by
        rw [div_mul_eq_mul_div, one_le_div (sq_pos_of_pos hΔ)]; linarith
      have herr_le1 : marginErrInd (A ω x) y_val γ_test ≤ 1 := by unfold marginErrInd; split_ifs <;> norm_num
      have hbar_nn : 0 ≤ marginErrInd (f_bar (cellOf x)) y_val (γ_test + Δ_cell) := by
        unfold marginErrInd; split_ifs <;> norm_num
      linarith
  have hpop_le_split : ∑ x : X, π_X x * marginErrInd (A ω x) y_val γ_test ≤
      (∑ a : A_cell, π_cell a * marginErrInd (f_bar a) y_val (γ_test + Δ_cell)) +
        (2 / Δ_cell ^ 2) * E_intra := by
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt_err x) (hπX_nn x)).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (cellOf x))]
      exact Finset.sum_congr rfl fun a _ =>
        (Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]).trans (Finset.sum_mul _ _ _).symm
    · dsimp [E_intra]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have hgap_pos : 0 < (γ_tr - Δ_cell - γ_test) ^ 2 := sq_pos_of_pos (by linarith)
  have hcell_le_R : ∑ a : A_cell, π_cell a * marginErrInd (f_bar a) y_val (γ_test + Δ_cell) ≤
      (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
        ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) := by
    refine hcell_ceil.trans ?_
    have h1 : 4 / ((1 / 2 : ℝ) * κ_pop * (γ_tr - (γ_test + Δ_cell)) ^ 2) =
        8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2) := by
      rw [show γ_tr - (γ_test + Δ_cell) = γ_tr - Δ_cell - γ_test by ring]; field_simp [hκ.ne', hgap_pos.ne']; ring
    have h2 : K_max / (lam_pop / 6) = 6 * K_max / lam_pop := by field_simp [hlam.ne']
    rw [h1, h2]
    exact (mul_le_mul_of_nonneg_left (add_le_add hcross4 le_rfl) (by positivity)).trans_eq (by ring)
  have hpop : ∑ x : X, π_X x * marginErrInd (A ω x) y_val γ_test ≤ R_bound :=
    hpop_le_split.trans (add_le_add hcell_le_R le_rfl)
  have htest_eq := (test_side_zero_adaptivity_dirichlet_and_risk_identities
    π_X hπX_sum hN' A ω (fun _ _ => 0) (fun _ => y_val) γ_test).2.2
  exact ⟨hpop, htest_eq.le.trans hpop⟩

private lemma finset_jensen_sq_le {X : Type*} (S : Finset X) (α u : X → ℝ)
    (hα_nn : ∀ x ∈ S, 0 ≤ α x) (hα_sum : ∑ x ∈ S, α x = 1) :
    (∑ x ∈ S, α x * u x) ^ 2 ≤ ∑ x ∈ S, α x * (u x) ^ 2 := by
  let m : ℝ := ∑ x ∈ S, α x * u x
  have hvar : 0 ≤ ∑ x ∈ S, α x * (u x - m) ^ 2 := Finset.sum_nonneg fun x hx => mul_nonneg (hα_nn x hx) (sq_nonneg _)
  have hexp : ∑ x ∈ S, α x * (u x - m) ^ 2 = (∑ x ∈ S, α x * (u x) ^ 2) - m ^ 2 := by
    simp_rw [show ∀ x : X, α x * (u x - m) ^ 2 = α x * (u x) ^ 2 - 2 * m * (α x * u x) + m ^ 2 * α x
      from fun _ => by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hα_sum]
    dsimp [m]; ring
  dsimp [m] at hexp; linarith

lemma frobSq_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma mat_mulVec_vecSq_le_frobSq {C m : ℕ} (W_out : Matrix (Fin C) (Fin m) ℝ) (u : Fin m → ℝ) :
    vecSq (W_out *ᵥ u) ≤ frobSq W_out * vecNormSq u := by
  unfold vecSq frobSq vecNormSq; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun c _ => ?_
  simpa [Matrix.mulVec, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (W_out c) u

lemma opNorm_le_of_frobSq_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hF : frobSq M ≤ B ^ 2) (v : Fin n → ℝ) : vecNorm (M *ᵥ v) ≤ B * vecNorm v :=
  (mat_mulVec_norm_le_frob M v).trans
    (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hF).trans_eq (Real.sqrt_sq hB)) (vecNorm_nonneg v))

/-- Population cell mean vector `φ_bar a j = (1 / pushCellDist cellOf π_X a) * ∑_{cellOf x = a} π_X x * φ x j`. -/
def cellMeanVec {X A_cell : Type*} [Fintype X] [DecidableEq A_cell] {D : ℕ}
    (cellOf : X → A_cell) (π_X : X → ℝ) (φ : X → Fin D → ℝ) (a : A_cell) (j : Fin D) : ℝ :=
  (1 / pushCellDist cellOf π_X a) * ∑ x ∈ Finset.univ.filter (fun x : X => cellOf x = a), π_X x * φ x j

/-- `L²(π_X)` intra-cell dispersion ceiling from cell representatives `x_rep`. -/
lemma intraCellEnergy_le_of_rep_bound {X A_cell : Type*} [Fintype X] [DecidableEq A_cell] {D : ℕ}
    (cellOf : X → A_cell) (π_X : X → ℝ) (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1)
    (φ : X → Fin D → ℝ) (x_rep : A_cell → X) {E_bound : ℝ}
    (hbound : ∀ x : X, vecNormSq (φ x - φ (x_rep (cellOf x))) ≤ E_bound) :
    ∑ x : X, π_X x * vecNormSq (φ x - φ (x_rep (cellOf x))) ≤ E_bound :=
  (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hbound x) (hπX_nn x)).trans_eq
    ((Finset.sum_mul _ _ _).symm.trans (by rw [hπX_sum, one_mul]))

/-- Pointwise and `L²(π_X)` intra-cell dispersion ceiling from pairwise diameter via population cell means. -/
lemma intraCellEnergy_le_of_cellMean_bound {X A_cell : Type*} [Fintype X] [DecidableEq A_cell] {D : ℕ}
    (cellOf : X → A_cell) (π_X : X → ℝ) (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1)
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a) (φ : X → Fin D → ℝ) {E_bound : ℝ}
    (hbound : ∀ x x' : X, cellOf x = cellOf x' → vecNormSq (φ x - φ x') ≤ E_bound) :
    (∀ x : X, vecNormSq (φ x - cellMeanVec cellOf π_X φ (cellOf x)) ≤ E_bound) ∧
    ∑ x : X, π_X x * vecNormSq (φ x - cellMeanVec cellOf π_X φ (cellOf x)) ≤ E_bound := by
  have hpt : ∀ x : X, vecNormSq (φ x - cellMeanVec cellOf π_X φ (cellOf x)) ≤ E_bound := fun x => by
    let a : A_cell := cellOf x
    let S : Finset X := Finset.univ.filter (fun x' : X => cellOf x' = a)
    let π_a : ℝ := pushCellDist cellOf π_X a
    have hπa_pos : 0 < π_a := hπ_cell_pos a
    let α : X → ℝ := fun x' => π_X x' / π_a
    have hα_nn : ∀ x' ∈ S, 0 ≤ α x' := fun x' _ => div_nonneg (hπX_nn x') hπa_pos.le
    have hα_sum : ∑ x' ∈ S, α x' = 1 := by dsimp [α]; rw [← Finset.sum_div]; exact div_self hπa_pos.ne'
    have hcoord : ∀ j : Fin D,
        (φ x j - cellMeanVec cellOf π_X φ a j) ^ 2 ≤ ∑ x' ∈ S, α x' * (φ x j - φ x' j) ^ 2 := fun j => by
      have hdiff : φ x j - cellMeanVec cellOf π_X φ a j = ∑ x' ∈ S, α x' * (φ x j - φ x' j) := by
        unfold cellMeanVec; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα_sum, one_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        dsimp [α, π_a]
        ring
      rw [hdiff]; exact finset_jensen_sq_le S α (fun x' => φ x j - φ x' j) hα_nn hα_sum
    have hsum_vec : vecNormSq (φ x - cellMeanVec cellOf π_X φ a) ≤ ∑ x' ∈ S, α x' * vecNormSq (φ x - φ x') := by
      unfold vecNormSq; refine (Finset.sum_le_sum fun j _ => hcoord j).trans_eq ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x' _ => (Finset.mul_sum _ _ _).symm
    have hcell_le : ∑ x' ∈ S, α x' * vecNormSq (φ x - φ x') ≤ E_bound :=
      (Finset.sum_le_sum fun x' hx' => mul_le_mul_of_nonneg_left
        (hbound x x' (Finset.mem_filter.mp hx').2.symm) (hα_nn x' hx')).trans_eq
        ((Finset.sum_mul _ _ _).symm.trans (by rw [hα_sum, one_mul]))
    exact hsum_vec.trans hcell_le
  exact ⟨hpt, (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hπX_nn x)).trans_eq
    ((Finset.sum_mul _ _ _).symm.trans (by rw [hπX_sum, one_mul]))⟩

/-! ## Section 1 — (A1) Scale-Invariant SNR Population & Unseen Test Risk Ceiling -/

/-- Exact `frobSq W_out` cancellation for linear readouts `x ↦ W_out *ᵥ h_L x + b_out`. -/
lemma scale_invariant_readout_frob_cancellation
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] {m C : ℕ}
    (cellOf : X → A_cell) (W_out : Matrix (Fin C) (Fin m) ℝ) (b_out : Fin C → ℝ)
    (h_L : X → Fin m → ℝ) (h_bar : A_cell → Fin m → ℝ) (K : A_cell → A_cell → ℝ) (μ_cell : A_cell → ℝ)
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hμ_nn : ∀ a : A_cell, 0 ≤ μ_cell a) :
    let f_bar : A_cell → Fin C → ℝ := fun a c => (W_out *ᵥ h_bar a) c + b_out c
    (∀ x : X, vecSq (fun c => ((W_out *ᵥ h_L x) c + b_out c) - f_bar (cellOf x) c) ≤
        frobSq W_out * vecNormSq (h_L x - h_bar (cellOf x))) ∧
    kernelSelfDirichlet K μ_cell f_bar ≤ frobSq W_out * kernelSelfDirichlet K μ_cell h_bar := by
  intro f_bar
  have hpt : ∀ x : X, vecSq (fun c => ((W_out *ᵥ h_L x) c + b_out c) - f_bar (cellOf x) c) ≤
      frobSq W_out * vecNormSq (h_L x - h_bar (cellOf x)) := fun x => by
    have hdiff : (fun c : Fin C => ((W_out *ᵥ h_L x) c + b_out c) - f_bar (cellOf x) c) =
        W_out *ᵥ (h_L x - h_bar (cellOf x)) := by
      ext c
      dsimp [f_bar]
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      ring
    rw [hdiff]; exact mat_mulVec_vecSq_le_frobSq W_out (h_L x - h_bar (cellOf x))
  have hpt_dir : ∀ a b : A_cell, μ_cell a * μ_cell b * K a b * vecSq (fun c => f_bar a c - f_bar b c) ≤
      frobSq W_out * (μ_cell a * μ_cell b * K a b * vecSq (fun j => h_bar a j - h_bar b j)) := fun a b => by
    have hdiff : (fun c : Fin C => f_bar a c - f_bar b c) = W_out *ᵥ (h_bar a - h_bar b) := by
      ext c
      dsimp [f_bar]
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      ring
    have hbd : vecSq (fun c => f_bar a c - f_bar b c) ≤ frobSq W_out * vecSq (fun j => h_bar a j - h_bar b j) := by
      rw [hdiff]; exact mat_mulVec_vecSq_le_frobSq W_out (h_bar a - h_bar b)
    exact (mul_le_mul_of_nonneg_left hbd (mul_nonneg (mul_nonneg (hμ_nn a) (hμ_nn b)) (hK_nn a b))).trans_eq (by ring)
  refine ⟨hpt, ?_⟩; unfold kernelSelfDirichlet kernelCrossDirichlet
  calc (1 / 2 : ℝ) * ∑ a, ∑ b, μ_cell a * μ_cell b * K a b * vecSq (fun c => f_bar a c - f_bar b c)
      ≤ (1 / 2 : ℝ) * ∑ a, ∑ b, frobSq W_out * (μ_cell a * μ_cell b * K a b * vecSq (fun j => h_bar a j - h_bar b j)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt_dir a b) (by norm_num)
    _ = frobSq W_out * kernelSelfDirichlet K μ_cell h_bar := by
        unfold kernelSelfDirichlet kernelCrossDirichlet; simp only [← Finset.mul_sum]; ring

/-- Exact `0`-homogeneity of the hidden Dirichlet-to-Gram and intra-cell-to-Gram SNR quotients. -/
lemma snr_ratios_zero_homogeneous
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] {m : ℕ}
    (cellOf : X → A_cell) (π_X : X → ℝ) (h_L : X → Fin m → ℝ) (h_bar : A_cell → Fin m → ℝ)
    (K : A_cell → A_cell → ℝ) (μ_cell : A_cell → ℝ) {G_coh β : ℝ} (hβ : β ≠ 0) :
    kernelSelfDirichlet K μ_cell (fun a => β • h_bar a) / (β ^ 2 * G_coh) =
      kernelSelfDirichlet K μ_cell h_bar / G_coh ∧
    (∑ x : X, π_X x * vecNormSq (β • h_L x - β • h_bar (cellOf x))) / (β ^ 2 * G_coh) =
      (∑ x : X, π_X x * vecNormSq (h_L x - h_bar (cellOf x))) / G_coh := by
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  have hdir_pt : ∀ a b : A_cell, μ_cell a * μ_cell b * K a b * vecSq (fun j => (β • h_bar a) j - (β • h_bar b) j) =
      β ^ 2 * (μ_cell a * μ_cell b * K a b * vecSq (fun j => h_bar a j - h_bar b j)) := fun a b => by
    have hv : vecSq (fun j => (β • h_bar a) j - (β • h_bar b) j) = β ^ 2 * vecSq (fun j => h_bar a j - h_bar b j) := by
      unfold vecSq
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hv]; ring
  have hdir : kernelSelfDirichlet K μ_cell (fun a => β • h_bar a) = β ^ 2 * kernelSelfDirichlet K μ_cell h_bar := by
    unfold kernelSelfDirichlet kernelCrossDirichlet; simp_rw [hdir_pt, ← Finset.mul_sum]; ring
  have hintra_pt : ∀ x : X, π_X x * vecNormSq (β • h_L x - β • h_bar (cellOf x)) =
      β ^ 2 * (π_X x * vecNormSq (h_L x - h_bar (cellOf x))) := fun x => by
    have hv : vecNormSq (β • h_L x - β • h_bar (cellOf x)) = β ^ 2 * vecNormSq (h_L x - h_bar (cellOf x)) := by
      unfold vecNormSq; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hv]; ring
  have hintra : ∑ x : X, π_X x * vecNormSq (β • h_L x - β • h_bar (cellOf x)) =
      β ^ 2 * ∑ x : X, π_X x * vecNormSq (h_L x - h_bar (cellOf x)) := by simp_rw [hintra_pt, ← Finset.mul_sum]
  rw [hdir, hintra, mul_div_mul_left _ _ hβ2, mul_div_mul_left _ _ hβ2]; exact ⟨rfl, rfl⟩

/-- **(A1) Scale-Invariant, `‖W_out‖_F`-Free Stopped-Predictor Population & Unseen Test Risk Ceiling**:
For any linear readout `A ω x c = (W_out *ᵥ h_L x) c + b_out c` and cell representative
`f_bar a c = (W_out *ᵥ h_bar a) c + b_out c` with `0 < frobSq W_out`, coherent Gram `0 < G_coh`,
alignment `0 < ρ_align`, split ratio `0 < θ_split < 1`, and margin `γ_test < γ_tr` satisfying
`ρ_align * frobSq W_out * G_coh ≤ (γ_tr - γ_test) ^ 2`:
cancels `frobSq W_out` identically via `stopped_predictor_end_to_end_l2_core` (the core of
`stopped_predictor_end_to_end_population_and_test_risk_l2`) with `Δ_cell = θ_split * (γ_tr - γ_test)`
to yield a `0`-homogeneous, `‖W_out‖_F`-free ceiling. -/
theorem stopped_predictor_scale_invariant_snr_risk_ceiling
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell] {m C : ℕ}
    (cellOf : X → A_cell) (π_X : X → ℝ)
    (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1)
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a)
    {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N')
    (A : (Fin N → X) → (X → Fin C → ℝ)) (ω : Fin N → X)
    (W_out : Matrix (Fin C) (Fin m) ℝ) (b_out : Fin C → ℝ)
    (h_L : X → Fin m → ℝ) (h_bar : A_cell → Fin m → ℝ)
    (hA_lin : ∀ x : X, ∀ c : Fin C, A ω x c = (W_out *ᵥ h_L x) c + b_out c)
    (K : A_cell → A_cell → ℝ) (y_val : Fin C)
    {κ_pop K_max lam_pop G_coh ρ_align θ_split γ_tr γ_test : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hfrob_pos : 0 < frobSq W_out) (hGcoh : 0 < G_coh)
    (hρ : 0 < ρ_align) (hθ0 : 0 < θ_split) (hθ1 : θ_split < 1) (hγ : γ_test < γ_tr)
    (halign : ρ_align * frobSq W_out * G_coh ≤ (γ_tr - γ_test) ^ 2)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellDist cellOf π_X a * K a b)
    (hPoinc_pop :
      let f_bar : A_cell → Fin C → ℝ := fun a c => (W_out *ᵥ h_bar a) c + b_out c
      let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
      lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
        kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar)
    (hMargin :
      let f_bar : A_cell → Fin C → ℝ := fun a c => (W_out *ᵥ h_bar a) c + b_out c
      let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, empMeasure (cellOf ∘ ω) a * f_bar a c
      HasClassMargin f_mean_μ y_val γ_tr) :
    let f_bar : A_cell → Fin C → ℝ := fun a c => (W_out *ᵥ h_bar a) c + b_out c
    let μ_cell := empMeasure (cellOf ∘ ω)
    let E_intra_h := ∑ x : X, π_X x * vecNormSq (h_L x - h_bar (cellOf x))
    let R_snr := (8 / (κ_pop * (1 - θ_split) ^ 2 * ρ_align)) *
        ((4 + 6 * K_max / lam_pop) * (kernelSelfDirichlet K μ_cell h_bar / G_coh)) +
      (2 / (θ_split ^ 2 * ρ_align)) * (E_intra_h / G_coh)
    (∀ x : X, vecSq (fun c => A ω x c - f_bar (cellOf x) c) ≤ frobSq W_out * vecNormSq (h_L x - h_bar (cellOf x))) ∧
    kernelSelfDirichlet K μ_cell f_bar ≤ frobSq W_out * kernelSelfDirichlet K μ_cell h_bar ∧
    ∑ x : X, π_X x * marginErrInd (A ω x) y_val γ_test ≤ R_snr ∧
    ∑ ω' : Fin N' → X,
      prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (A ω x') y_val γ_test) ≤ R_snr := by
  intro f_bar μ_cell E_intra_h R_snr
  have hμc_nn : ∀ a : A_cell, 0 ≤ μ_cell a := fun a => (mul_nonneg (by norm_num) (hπ_cell_pos a).le).trans (hgood a).1
  obtain ⟨hpt_raw, hdir_cancel⟩ := scale_invariant_readout_frob_cancellation cellOf W_out b_out h_L h_bar K μ_cell hK_nn hμc_nn
  have hpt_cancel : ∀ x : X,
      vecSq (fun c => A ω x c - f_bar (cellOf x) c) ≤ frobSq W_out * vecNormSq (h_L x - h_bar (cellOf x)) := fun x => by
    have heq : (fun c : Fin C => A ω x c - f_bar (cellOf x) c) =
        fun c : Fin C => ((W_out *ᵥ h_L x) c + b_out c) - f_bar (cellOf x) c := by ext c; rw [hA_lin x c]
    rw [heq]; exact hpt_raw x
  have hgap_pos : 0 < γ_tr - γ_test := sub_pos.mpr hγ
  have h1mθ : 0 < 1 - θ_split := sub_pos.mpr hθ1
  set Δ_cell : ℝ := θ_split * (γ_tr - γ_test)
  have hΔ : 0 < Δ_cell := mul_pos hθ0 hgap_pos
  have hγ_split : γ_test + Δ_cell < γ_tr := by dsimp [Δ_cell]; nlinarith
  obtain ⟨hpop_raw, htest_raw⟩ := stopped_predictor_end_to_end_l2_core
    cellOf π_X hπX_nn hπX_sum hπ_cell_pos hN hN' A ω f_bar K y_val
    hK_nn hKmax_nn hK_max hκ hlam hΔ hγ_split hgood hcov_pop hPoinc_pop hMargin
  set E_intra := ∑ x : X, π_X x * vecSq (fun c => A ω x c - f_bar (cellOf x) c)
  have hE_intra_le : E_intra ≤ frobSq W_out * E_intra_h := by
    dsimp [E_intra, E_intra_h]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left (hpt_cancel x) (hπX_nn x)).trans_eq (by ring)
  have hdir_f_nn : 0 ≤ kernelSelfDirichlet K μ_cell f_bar := kernelSelfDirichlet_nonneg K μ_cell f_bar hK_nn hμc_nn
  have hD1_pos : 0 < (1 - θ_split) ^ 2 * (ρ_align * frobSq W_out * G_coh) := by positivity
  have hden1_ge : (1 - θ_split) ^ 2 * (ρ_align * frobSq W_out * G_coh) ≤ (γ_tr - Δ_cell - γ_test) ^ 2 := by
    rw [show γ_tr - Δ_cell - γ_test = (1 - θ_split) * (γ_tr - γ_test) by dsimp [Δ_cell]; ring, mul_pow]
    exact mul_le_mul_of_nonneg_left halign (sq_nonneg _)
  have hterm1 : (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
        ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) ≤
      (8 / (κ_pop * (1 - θ_split) ^ 2 * ρ_align)) *
        ((4 + 6 * K_max / lam_pop) * (kernelSelfDirichlet K μ_cell h_bar / G_coh)) := by
    have hcoeff1 : 8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2) ≤
        8 / (κ_pop * ((1 - θ_split) ^ 2 * (ρ_align * frobSq W_out * G_coh))) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hκ hD1_pos) (mul_le_mul_of_nonneg_left hden1_ge hκ.le)
    have hk_nn : 0 ≤ 4 + 6 * K_max / lam_pop := by positivity
    calc (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) * ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar)
        ≤ (8 / (κ_pop * ((1 - θ_split) ^ 2 * (ρ_align * frobSq W_out * G_coh)))) *
            ((4 + 6 * K_max / lam_pop) * (frobSq W_out * kernelSelfDirichlet K μ_cell h_bar)) :=
          mul_le_mul hcoeff1 (mul_le_mul_of_nonneg_left hdir_cancel hk_nn) (mul_nonneg hk_nn hdir_f_nn) (by positivity)
      _ = (8 / (κ_pop * (1 - θ_split) ^ 2 * ρ_align)) *
            ((4 + 6 * K_max / lam_pop) * (kernelSelfDirichlet K μ_cell h_bar / G_coh)) := by
          field_simp [hfrob_pos.ne', hGcoh.ne', hρ.ne', hκ.ne', hlam.ne', h1mθ.ne']
  have hD2_pos : 0 < θ_split ^ 2 * (ρ_align * frobSq W_out * G_coh) := by positivity
  have hden2_ge : θ_split ^ 2 * (ρ_align * frobSq W_out * G_coh) ≤ Δ_cell ^ 2 := by
    dsimp [Δ_cell]; rw [mul_pow]; exact mul_le_mul_of_nonneg_left halign (sq_nonneg _)
  have hterm2 : (2 / Δ_cell ^ 2) * E_intra ≤ (2 / (θ_split ^ 2 * ρ_align)) * (E_intra_h / G_coh) := by
    have hcoeff2 : 2 / Δ_cell ^ 2 ≤ 2 / (θ_split ^ 2 * (ρ_align * frobSq W_out * G_coh)) :=
      div_le_div_of_nonneg_left (by norm_num) hD2_pos hden2_ge
    have hE_nn : 0 ≤ E_intra := Finset.sum_nonneg fun x _ => mul_nonneg (hπX_nn x) (vecSq_nonneg _)
    calc (2 / Δ_cell ^ 2) * E_intra
        ≤ (2 / (θ_split ^ 2 * (ρ_align * frobSq W_out * G_coh))) * (frobSq W_out * E_intra_h) :=
          mul_le_mul hcoeff2 hE_intra_le hE_nn (by positivity)
      _ = (2 / (θ_split ^ 2 * ρ_align)) * (E_intra_h / G_coh) := by field_simp [hfrob_pos.ne', hGcoh.ne', hρ.ne', hθ0.ne']
  have hR_le := add_le_add hterm1 hterm2
  exact ⟨hpt_cancel, hdir_cancel, hpop_raw.trans hR_le, htest_raw.trans hR_le⟩

/-- `0–1` (`γ_test = 0`) corollary of `stopped_predictor_scale_invariant_snr_risk_ceiling`
with `Δ_cell = θ_split * γ_tr` and `ρ_align * frobSq W_out * G_coh ≤ γ_tr ^ 2`. -/
theorem stopped_predictor_scale_invariant_snr_zero_margin_risk_ceiling
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell] {m C : ℕ}
    (cellOf : X → A_cell) (π_X : X → ℝ) (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1)
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a) {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N')
    (A : (Fin N → X) → (X → Fin C → ℝ)) (ω : Fin N → X) (W_out : Matrix (Fin C) (Fin m) ℝ)
    (b_out : Fin C → ℝ) (h_L : X → Fin m → ℝ) (h_bar : A_cell → Fin m → ℝ)
    (hA_lin : ∀ x : X, ∀ c : Fin C, A ω x c = (W_out *ᵥ h_L x) c + b_out c)
    (K : A_cell → A_cell → ℝ) (y_val : Fin C) {κ_pop K_max lam_pop G_coh ρ_align θ_split γ_tr : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hfrob_pos : 0 < frobSq W_out) (hGcoh : 0 < G_coh)
    (hρ : 0 < ρ_align) (hθ0 : 0 < θ_split) (hθ1 : θ_split < 1) (hγ : 0 < γ_tr)
    (halign : ρ_align * frobSq W_out * G_coh ≤ γ_tr ^ 2)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellDist cellOf π_X a * K a b)
    (hPoinc_pop :
      let f_bar : A_cell → Fin C → ℝ := fun a c => (W_out *ᵥ h_bar a) c + b_out c
      let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
      lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
        kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar)
    (hMargin :
      let f_bar : A_cell → Fin C → ℝ := fun a c => (W_out *ᵥ h_bar a) c + b_out c
      let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, empMeasure (cellOf ∘ ω) a * f_bar a c
      HasClassMargin f_mean_μ y_val γ_tr) :
    let f_bar : A_cell → Fin C → ℝ := fun a c => (W_out *ᵥ h_bar a) c + b_out c
    let μ_cell := empMeasure (cellOf ∘ ω)
    let E_intra_h := ∑ x : X, π_X x * vecNormSq (h_L x - h_bar (cellOf x))
    let R_snr := (8 / (κ_pop * (1 - θ_split) ^ 2 * ρ_align)) *
        ((4 + 6 * K_max / lam_pop) * (kernelSelfDirichlet K μ_cell h_bar / G_coh)) +
      (2 / (θ_split ^ 2 * ρ_align)) * (E_intra_h / G_coh)
    (∀ x : X, vecSq (fun c => A ω x c - f_bar (cellOf x) c) ≤ frobSq W_out * vecNormSq (h_L x - h_bar (cellOf x))) ∧
    kernelSelfDirichlet K μ_cell f_bar ≤ frobSq W_out * kernelSelfDirichlet K μ_cell h_bar ∧
    ∑ x : X, π_X x * marginErrInd (A ω x) y_val 0 ≤ R_snr ∧
    ∑ ω' : Fin N' → X,
      prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (A ω x') y_val 0) ≤ R_snr :=
  stopped_predictor_scale_invariant_snr_risk_ceiling cellOf π_X hπX_nn hπX_sum hπ_cell_pos hN hN' A ω
    W_out b_out h_L h_bar hA_lin K y_val hK_nn hKmax_nn hK_max hκ hlam hfrob_pos hGcoh hρ hθ0 hθ1 hγ
    (by simpa [sub_zero] using halign) hgood hcov_pop hPoinc_pop hMargin


lemma end_to_end_l2_of_intra_bound
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell] {C : ℕ}
    (cellOf : X → A_cell) (π_X : X → ℝ) (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1)
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a)
    {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N') (ω : Fin N → X)
    (f : X → Fin C → ℝ) (f_bar : A_cell → Fin C → ℝ) (K : A_cell → A_cell → ℝ) (y_val : Fin C)
    {κ_pop K_max lam_pop γ_tr γ_test Δ_cell E_ub : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hΔ : 0 < Δ_cell) (hγ : γ_test + Δ_cell < γ_tr)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellDist cellOf π_X a * K a b)
    (hPoinc_pop :
      let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
      lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
        kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar)
    (hMargin :
      let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, empMeasure (cellOf ∘ ω) a * f_bar a c
      HasClassMargin f_mean_μ y_val γ_tr)
    (hE : ∑ x : X, π_X x * vecSq (fun c => f x c - f_bar (cellOf x) c) ≤ E_ub) :
    let R_ub := (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
        ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K (empMeasure (cellOf ∘ ω)) f_bar) +
      (2 / Δ_cell ^ 2) * E_ub
    ∑ x : X, π_X x * marginErrInd (f x) y_val γ_test ≤ R_ub ∧
    ∑ ω' : Fin N' → X,
      prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (f x') y_val γ_test) ≤ R_ub := by
  obtain ⟨hpop, htest⟩ := stopped_predictor_end_to_end_l2_core cellOf π_X hπX_nn hπX_sum hπ_cell_pos
    hN hN' (fun _ => f) ω f_bar K y_val hK_nn hKmax_nn hK_max hκ hlam hΔ hγ hgood hcov_pop hPoinc_pop hMargin
  have hR := add_le_add (le_refl ((8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
      ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K (empMeasure (cellOf ∘ ω)) f_bar)))
    (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2 / Δ_cell ^ 2))
  exact ⟨hpop.trans hR, htest.trans hR⟩


lemma intraCellEnergy_cellMean_le_rep
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell] {D : ℕ}
    (cellOf : X → A_cell) (π_X : X → ℝ)
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a)
    (φ : X → Fin D → ℝ) (φ_bar : A_cell → Fin D → ℝ) :
    ∑ x : X, π_X x * vecSq (fun j => φ x j - cellMeanVec cellOf π_X φ (cellOf x) j) ≤
      ∑ x : X, π_X x * vecSq (fun j => φ x j - φ_bar (cellOf x) j) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := cellOf) (fun x _ => Finset.mem_univ (cellOf x)),
    ← Finset.sum_fiberwise_of_maps_to (g := cellOf) (fun x _ => Finset.mem_univ (cellOf x))]
  refine Finset.sum_le_sum fun a _ => ?_
  let S : Finset X := Finset.univ.filter (fun x : X => cellOf x = a)
  let π_a : ℝ := pushCellDist cellOf π_X a
  have hπa_pos : 0 < π_a := hπ_cell_pos a
  have hsum_eq : ∑ x ∈ S, π_X x = π_a := rfl
  have hcoord : ∀ j : Fin D,
      ∑ x ∈ S, π_X x * (φ x j - cellMeanVec cellOf π_X φ a j) ^ 2 ≤
        ∑ x ∈ S, π_X x * (φ x j - φ_bar a j) ^ 2 := fun j => by
    let m : ℝ := cellMeanVec cellOf π_X φ a j
    let v : ℝ := φ_bar a j
    have hmean_zero : ∑ x ∈ S, π_X x * (φ x j - m) = 0 := by
      have hπa_ne : pushCellDist cellOf π_X a ≠ 0 := hπa_pos.ne'
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_eq]
      dsimp [m, cellMeanVec, π_a, S]
      field_simp [hπa_ne]
      ring
    have hexp : ∑ x ∈ S, π_X x * (φ x j - v) ^ 2 =
        (∑ x ∈ S, π_X x * (φ x j - m) ^ 2) + 2 * (m - v) * (∑ x ∈ S, π_X x * (φ x j - m)) +
          π_a * (m - v) ^ 2 := by
      have hpt : ∀ x ∈ S, π_X x * (φ x j - v) ^ 2 =
          π_X x * (φ x j - m) ^ 2 + 2 * (m - v) * (π_X x * (φ x j - m)) + (m - v) ^ 2 * π_X x :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hsum_eq]
      ring
    have hnn : 0 ≤ π_a * (m - v) ^ 2 := mul_nonneg hπa_pos.le (sq_nonneg _)
    rw [hmean_zero, mul_zero, add_zero] at hexp
    dsimp [m, v] at hexp hnn
    linarith
  have hL : ∑ x ∈ S, π_X x * vecSq (fun j => φ x j - cellMeanVec cellOf π_X φ (cellOf x) j) =
      ∑ j : Fin D, ∑ x ∈ S, π_X x * (φ x j - cellMeanVec cellOf π_X φ a j) ^ 2 := by
    calc ∑ x ∈ S, π_X x * vecSq (fun j => φ x j - cellMeanVec cellOf π_X φ (cellOf x) j)
        = ∑ x ∈ S, ∑ j : Fin D, π_X x * (φ x j - cellMeanVec cellOf π_X φ a j) ^ 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2]
          unfold vecSq
          rw [Finset.mul_sum]
      _ = ∑ j : Fin D, ∑ x ∈ S, π_X x * (φ x j - cellMeanVec cellOf π_X φ a j) ^ 2 := Finset.sum_comm
  have hR : ∑ x ∈ S, π_X x * vecSq (fun j => φ x j - φ_bar (cellOf x) j) =
      ∑ j : Fin D, ∑ x ∈ S, π_X x * (φ x j - φ_bar a j) ^ 2 := by
    calc ∑ x ∈ S, π_X x * vecSq (fun j => φ x j - φ_bar (cellOf x) j)
        = ∑ x ∈ S, ∑ j : Fin D, π_X x * (φ x j - φ_bar a j) ^ 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2]
          unfold vecSq
          rw [Finset.mul_sum]
      _ = ∑ j : Fin D, ∑ x ∈ S, π_X x * (φ x j - φ_bar a j) ^ 2 := Finset.sum_comm
  rw [hL, hR]
  exact Finset.sum_le_sum fun j _ => hcoord j


end
end Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
