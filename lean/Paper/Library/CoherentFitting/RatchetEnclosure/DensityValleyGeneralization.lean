module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.KernelDirichletIdentities

/-! # `Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization` — Measure-Weighted Valley-Laplacian Theory
Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0 admit`, zero calculus / limits, zero concrete
activations) formalization of the depth-`L`-free, weight-product-free **Measure-Weighted
Valley-Laplacian Generalization Theory** (`Target 3`). -/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open scoped BigOperators
noncomputable section
set_option autoImplicit false

/-! ## Section 3 — Wide-Dense Valley Dispersion & Weight-Product-Free Test-Risk Ceiling -/
private lemma discrete_jensen_sq_le {X : Type*} [Fintype X] (α u : X → ℝ)
    (hα_nn : ∀ x : X, 0 ≤ α x) (hα_sum : ∑ x : X, α x = 1) :
    (∑ x : X, α x * u x) ^ 2 ≤ ∑ x : X, α x * (u x) ^ 2 := by
  let m : ℝ := ∑ x : X, α x * u x
  have hvar : 0 ≤ ∑ x : X, α x * (u x - m) ^ 2 := Finset.sum_nonneg fun x _ => mul_nonneg (hα_nn x) (sq_nonneg _)
  have hexp : ∑ x : X, α x * (u x - m) ^ 2 = (∑ x : X, α x * (u x) ^ 2) - m ^ 2 := by
    simp_rw [show ∀ x : X, α x * (u x - m) ^ 2 = α x * (u x) ^ 2 - 2 * m * (α x * u x) + m ^ 2 * α x from
      fun _ => by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hα_sum]; dsimp [m]; ring
  dsimp [m] at hexp; linarith

/-- **Theorem 3A (`wide_dense_valley_two_scale_dispersion_le`)**. -/
theorem wide_dense_valley_two_scale_dispersion_le {X C : Type*} [Fintype X] [Fintype C]
    (K : X → X → ℝ) (μ ν : X → ℝ) (f : X → C → ℝ) (f_bar : C → ℝ) {κ_cov K_max lam_tr : ℝ}
    (hK_nn : ∀ x x' : X, 0 ≤ K x x') (hK_max : ∀ x x' : X, K x x' ≤ K_max)
    (hμ_nn : ∀ x : X, 0 ≤ μ x) (hν_nn : ∀ x' : X, 0 ≤ ν x') (hκ : 0 < κ_cov) (hlam : 0 < lam_tr)
    (hcov : ∀ x' : X, κ_cov ≤ ∑ x : X, μ x * K x x')
    (hPoincare : lam_tr * (∑ x : X, μ x * vecSq (fun c => f x c - f_bar c)) ≤ kernelSelfDirichlet K μ f) :
    ∑ x' : X, ν x' * vecSq (fun c => f x' c - f_bar c) ≤
      (2 / κ_cov) * kernelCrossDirichlet K μ ν f +
        (2 * (∑ x' : X, ν x') * K_max / (κ_cov * lam_tr)) * kernelSelfDirichlet K μ f := by
  have hPoint : ∀ x' : X, vecSq (fun c => f x' c - f_bar c) ≤
      (2 / κ_cov) * (∑ x : X, μ x * K x x' * vecSq (fun c => f x c - f x' c)) +
        (2 * K_max / κ_cov) * (∑ x : X, μ x * vecSq (fun c => f x c - f_bar c)) := fun x' => by
    let d : ℝ := ∑ x : X, μ x * K x x'; have hd_ge : κ_cov ≤ d := hcov x'
    have hd_pos : 0 < d := lt_of_lt_of_le hκ hd_ge
    let α : X → ℝ := fun x => (μ x * K x x') / d
    have hα_nn : ∀ x : X, 0 ≤ α x := fun x => div_nonneg (mul_nonneg (hμ_nn x) (hK_nn x x')) hd_pos.le
    have hα_sum : ∑ x : X, α x = 1 := by dsimp [α]; rw [← Finset.sum_div]; exact div_self hd_pos.ne'
    have hCoord : ∀ c : C, (f x' c - f_bar c) ^ 2 ≤
        (2 / d) * (∑ x : X, μ x * K x x' * (f x c - f x' c) ^ 2) +
          (2 / d) * (∑ x : X, μ x * K x x' * (f x c - f_bar c) ^ 2) := fun c => by
      have hterm : ∀ x : X, α x * ((f x' c - f x c) + (f x c - f_bar c)) ^ 2 ≤
          (2 / d) * (μ x * K x x' * (f x c - f x' c) ^ 2) +
            (2 / d) * (μ x * K x x' * (f x c - f_bar c) ^ 2) := fun x => by
        have hsq : ((f x' c - f x c) + (f x c - f_bar c)) ^ 2 ≤
            2 * (f x c - f x' c) ^ 2 + 2 * (f x c - f_bar c) ^ 2 := by
          nlinarith [sq_nonneg ((f x' c - f x c) - (f x c - f_bar c))]
        exact (mul_le_mul_of_nonneg_left hsq (hα_nn x)).trans_eq (by dsimp [α]; ring)
      rw [show f x' c - f_bar c = ∑ x : X, α x * ((f x' c - f x c) + (f x c - f_bar c)) by
        simp_rw [show ∀ x : X, (f x' c - f x c) + (f x c - f_bar c) = f x' c - f_bar c from fun _ => by ring,
          ← Finset.sum_mul, hα_sum, one_mul]]
      exact (discrete_jensen_sq_le α _ hα_nn hα_sum).trans ((Finset.sum_le_sum fun x _ => hterm x).trans_eq
        (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]))
    have hSumC : vecSq (fun c => f x' c - f_bar c) ≤
        (2 / d) * (∑ x : X, μ x * K x x' * vecSq (fun c => f x c - f x' c)) +
          (2 / d) * (∑ x : X, μ x * K x x' * vecSq (fun c => f x c - f_bar c)) := by
      unfold vecSq; refine (Finset.sum_le_sum fun c _ => hCoord c).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 2 <;> (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm)
    have hinv_le : 2 / d ≤ 2 / κ_cov := div_le_div_of_nonneg_left (by norm_num) hκ hd_ge
    have hnn_sum : ∀ g : X → ℝ, (∀ x, 0 ≤ g x) → 0 ≤ ∑ x : X, μ x * K x x' * g x :=
      fun g hg => Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hμ_nn x) (hK_nn x x')) (hg x)
    have hK_le : ∑ x : X, μ x * K x x' * vecSq (fun c => f x c - f_bar c) ≤
        K_max * ∑ x : X, μ x * vecSq (fun c => f x c - f_bar c) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ => ?_
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK_max x x') (hμ_nn x))
        (vecSq_nonneg (fun c => f x c - f_bar c))
      linarith
    exact hSumC.trans (add_le_add (mul_le_mul_of_nonneg_right hinv_le (hnn_sum _ fun _ => vecSq_nonneg _))
      (((mul_le_mul_of_nonneg_right hinv_le (hnn_sum _ fun _ => vecSq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hK_le (by positivity))).trans_eq (by ring)))
  have hWeighted : ∑ x' : X, ν x' * vecSq (fun c => f x' c - f_bar c) ≤
      (2 / κ_cov) * kernelCrossDirichlet K μ ν f +
        (2 * (∑ x' : X, ν x') * K_max / κ_cov) * (∑ x : X, μ x * vecSq (fun c => f x c - f_bar c)) := by
    refine (Finset.sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (hPoint x') (hν_nn x')).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
    · unfold kernelCrossDirichlet; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp_rw [← Finset.sum_mul]; ring
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne; have hKmax_nn : 0 ≤ K_max := (hK_nn x₀ x₀).trans (hK_max x₀ x₀)
    have hP_div : ∑ x : X, μ x * vecSq (fun c => f x c - f_bar c) ≤ kernelSelfDirichlet K μ f / lam_tr :=
      (le_div_iff₀ hlam).mpr (by linarith)
    have hcoeff_nn : 0 ≤ 2 * (∑ x' : X, ν x') * K_max / κ_cov :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun x' _ => hν_nn x')) hKmax_nn) hκ.le
    refine hWeighted.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hP_div hcoeff_nn).trans_eq ?_))
    rw [div_mul_div_comm, mul_div_right_comm]
  · have h0 : ∀ g : X → ℝ, ∑ x : X, g x = 0 := fun g => Finset.sum_eq_zero fun x _ => (hne ⟨x⟩).elim
    simp only [kernelCrossDirichlet, kernelSelfDirichlet, h0, mul_zero, add_zero, le_rfl]

/-- **Theorem 3B (`density_laplacian_valley_test_risk_bound`)**. -/
lemma density_laplacian_valley_test_risk_bound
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

/-- **Theorem 3C (`multi_valley_hierarchy_population_test_risk`)**: multi-valley risk aggregation. -/
theorem multi_valley_hierarchy_population_test_risk
    {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (Valley : V → Type*) [∀ v : V, Fintype (Valley v)]
    (K : (v : V) → Valley v → Valley v → ℝ) (μ ν : (v : V) → Valley v → ℝ)
    (f : (v : V) → Valley v → C → ℝ) (f_bar : V → C → ℝ) (y : V → C)
    (κ_cov K_max lam_tr γ_tr : V → ℝ) {γ_test : ℝ}
    (hK_nn : ∀ (v : V) (x x' : Valley v), 0 ≤ K v x x') (hKmax_nn : ∀ v : V, 0 ≤ K_max v)
    (hK_max : ∀ (v : V) (x x' : Valley v), K v x x' ≤ K_max v)
    (hμ_nn : ∀ (v : V) (x : Valley v), 0 ≤ μ v x) (hν_nn : ∀ (v : V) (x' : Valley v), 0 ≤ ν v x')
    (hκ : ∀ v : V, 0 < κ_cov v) (hlam : ∀ v : V, 0 < lam_tr v)
    (hcov : ∀ (v : V) (x' : Valley v), κ_cov v ≤ ∑ x : Valley v, μ v x * K v x x')
    (hPoincare : ∀ v : V, lam_tr v * (∑ x : Valley v, μ v x * vecSq (fun c => f v x c - f_bar v c)) ≤
      kernelSelfDirichlet (K v) (μ v) (f v))
    (hMargin : ∀ v : V, HasClassMargin (f_bar v) (y v) (γ_tr v)) (hγ : ∀ v : V, γ_test < γ_tr v) :
    ∑ v : V, ∑ x' : Valley v, ν v x' * marginErrInd (f v x') (y v) γ_test ≤
      ∑ v : V, (4 / (κ_cov v * (γ_tr v - γ_test) ^ 2)) *
        (kernelCrossDirichlet (K v) (μ v) (ν v) (f v) +
          ((∑ x' : Valley v, ν v x') * K_max v / lam_tr v) * kernelSelfDirichlet (K v) (μ v) (f v)) :=
  Finset.sum_le_sum fun v _ =>
    (density_laplacian_valley_test_risk_bound (K v) (μ v) (ν v) (f v) (f_bar v) (y v)
      (hK_nn v) (hKmax_nn v) (hK_max v) (hμ_nn v) (hν_nn v) (hκ v) (hlam v)
      (hcov v) (hPoincare v) (hMargin v) (hγ v)).1

/-! ## Section 4 — Three Sharp Converses: Disjoint Draws, Hollow Valleys, & Unseparated Clusters -/
/-- **Converse 4A (`disjoint_draw_pointwise_ratio_impossibility_witness`)**. -/
theorem disjoint_draw_pointwise_ratio_impossibility_witness
    {C : Type*} [Fintype C] (f : Bool → C → ℝ) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    let π : Bool → ℝ := fun _ => 1 / 2
    let μ : Bool → ℝ := fun b => if b = false then 1 else 0
    let ν : Bool → ℝ := fun b => if b = true then 1 else 0
    let K : Bool → Bool → ℝ := fun _ _ => k₀
    (∀ b : Bool, μ b * ν b = 0) ∧ (∀ c_tr : ℝ, 0 < c_tr → ¬(∀ b : Bool, c_tr * π b ≤ μ b)) ∧
      (∀ b : Bool, k₀ ≤ ∑ x : Bool, μ x * K x b) ∧
      (∑ x' : Bool, ν x' * vecSq (fun c => f x' c - f false c) ≤
        (2 / k₀) * kernelCrossDirichlet K μ ν f +
          (2 * (∑ x' : Bool, ν x') * k₀ / (k₀ * k₀)) * kernelSelfDirichlet K μ f) := by
  intro π μ ν K
  have hPoinc : k₀ * (∑ x : Bool, μ x * vecSq (fun c => f x c - f false c)) ≤
      kernelSelfDirichlet K μ f := by
    rw [show ∑ x : Bool, μ x * vecSq (fun c => f x c - f false c) = 0 by simp [μ, vecSq], mul_zero]
    exact kernelSelfDirichlet_nonneg K μ f (fun _ _ => hk₀.le) (fun b => by cases b <;> simp [μ])
  exact ⟨fun b => by cases b <;> simp [μ, ν],
    fun c_tr hc h => by have ht := h true; simp [π, μ] at ht; linarith, fun _ => by simp [μ, K],
    wide_dense_valley_two_scale_dispersion_le K μ ν f (f false) (fun _ _ => hk₀.le)
      (fun _ _ => le_rfl) (fun b => by cases b <;> simp [μ]) (fun b => by cases b <;> simp [ν])
      hk₀ hk₀ (fun _ => by simp [μ, K]) hPoinc⟩

/-- **Converse 4B (`hollow_valley_starved_pocket_non_transfer_witness`)**. -/
theorem hollow_valley_starved_pocket_non_transfer_witness {γ_tr : ℝ} (hγ : 0 < γ_tr) :
    let μ : Bool → ℝ := fun b => if b = false then 1 else 0
    let ν : Bool → ℝ := fun b => if b = true then 1 else 0
    let K : Bool → Bool → ℝ := fun b₁ b₂ => if b₁ = b₂ then 1 else 0
    let f : Bool → Bool → ℝ := fun x c =>
      if x = false then (if c = false then γ_tr else 0) else (if c = true then γ_tr else 0)
    K false true = 0 ∧ (∑ x : Bool, μ x * K x true) = 0 ∧
      kernelSelfDirichlet K μ f = 0 ∧ kernelSelfDirichlet K ν f = 0 ∧
      kernelCrossDirichlet K μ ν f = 0 ∧ HasClassMargin (f false) false γ_tr ∧
      ∑ x' : Bool, ν x' * marginErrInd (f x') false 0 = 1 := by
  intro μ ν K f
  have hTr : HasClassMargin (f false) false γ_tr := fun c hc => by
    cases c with | false => exact (hc rfl).elim | true => simp [f]
  have hErrTrue : marginErrInd (f true) false 0 = 1 := by
    classical
    unfold marginErrInd
    have hnot : ¬HasStrictClassMargin (f true) false 0 := fun hs => by
      have ht := hs true (by decide); simp [f] at ht; linarith
    simp [hnot]
  exact ⟨by simp [K], by simp [μ, K], by simp [kernelSelfDirichlet, kernelCrossDirichlet, μ, vecSq],
    by simp [kernelSelfDirichlet, kernelCrossDirichlet, ν, vecSq],
    by simp [kernelCrossDirichlet, μ, ν, K], hTr, by simp [ν, hErrTrue]⟩

/-- **Converse 4C (`unseparated_valley_high_conductance_converse`)**. -/
theorem unseparated_valley_high_conductance_converse
    {X C : Type*} [Fintype X] [Fintype C] [DecidableEq C]
    (K : X → X → ℝ) (ν₁ ν₂ ν : X → ℝ) (f : X → C → ℝ)
    (y₁ y₂ : C) (hy_ne : y₁ ≠ y₂) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hK_nn : ∀ x x' : X, 0 ≤ K x x') (hK_symm : ∀ x x' : X, K x x' = K x' x)
    (hν₁_nn : ∀ x : X, 0 ≤ ν₁ x) (hν₂_nn : ∀ x' : X, 0 ≤ ν₂ x')
    (hν_dom : ∀ x : X, ν₁ x + ν₂ x ≤ ν x)
    (hM₁ : ∀ x : X, 0 < ν₁ x → HasClassMargin (f x) y₁ γ₁)
    (hM₂ : ∀ x' : X, 0 < ν₂ x' → HasClassMargin (f x') y₂ γ₂) :
    ((γ₁ + γ₂) ^ 2 / 2) * (∑ x : X, ∑ x' : X, ν₁ x * ν₂ x' * K x x') ≤
        kernelCrossDirichlet K ν₁ ν₂ f ∧
      kernelCrossDirichlet K ν₁ ν₂ f ≤ kernelSelfDirichlet K ν f := by
  have hCross : ((γ₁ + γ₂) ^ 2 / 2) * (∑ x : X, ∑ x' : X, ν₁ x * ν₂ x' * K x x') ≤
      kernelCrossDirichlet K ν₁ ν₂ f := by
    unfold kernelCrossDirichlet; simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_
    rcases eq_or_lt_of_le (hν₁_nn x) with h0₁ | hpos₁
    · simp [← h0₁]
    · rcases eq_or_lt_of_le (hν₂_nn x') with h0₂ | hpos₂
      · simp [← h0₂]
      · have hm1 := hM₁ x hpos₁ y₂ hy_ne.symm; have hm2 := hM₂ x' hpos₂ y₁ hy_ne
        have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({y₁, y₂} : Finset C))
          (f := fun c => (f x c - f x' c) ^ 2) (fun _ _ _ => sq_nonneg _)
        rw [Finset.sum_pair hy_ne] at hs
        have hpair : (f x y₁ - f x' y₁) ^ 2 + (f x y₂ - f x' y₂) ^ 2 ≤ vecSq (fun c => f x c - f x' c) := hs
        have hsq1 := pow_le_pow_left₀ (add_nonneg hγ₁ hγ₂)
          (by linarith : γ₁ + γ₂ ≤ (f x y₁ - f x' y₁) - (f x y₂ - f x' y₂)) 2
        have hgap : (γ₁ + γ₂) ^ 2 / 2 ≤ vecSq (fun c => f x c - f x' c) := by
          nlinarith [sq_nonneg ((f x y₁ - f x' y₁) + (f x y₂ - f x' y₂))]
        exact (show ((γ₁ + γ₂) ^ 2 / 2) * (ν₁ x * ν₂ x' * K x x') =
          (ν₁ x * ν₂ x' * K x x') * ((γ₁ + γ₂) ^ 2 / 2) by ring).le.trans
          (mul_le_mul_of_nonneg_left hgap (mul_nonneg (mul_nonneg hpos₁.le hpos₂.le) (hK_nn x x')))
  have hsymm := (kernelDirichlet_symm_and_mixture_polarization K hK_symm ν₁ ν₂ f).1
  have hsum2 : 2 * kernelCrossDirichlet K ν₁ ν₂ f ≤ kernelCrossDirichlet K ν ν f := by
    rw [show 2 * kernelCrossDirichlet K ν₁ ν₂ f =
      kernelCrossDirichlet K ν₁ ν₂ f + kernelCrossDirichlet K ν₂ ν₁ f by rw [← hsymm]; ring]
    unfold kernelCrossDirichlet; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_; rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun x' _ => ?_
    have hprod : ν₁ x * ν₂ x' + ν₂ x * ν₁ x' ≤ ν x * ν x' :=
      (by nlinarith [mul_nonneg (hν₁_nn x) (hν₁_nn x'), mul_nonneg (hν₂_nn x) (hν₂_nn x')] :
        ν₁ x * ν₂ x' + ν₂ x * ν₁ x' ≤ (ν₁ x + ν₂ x) * (ν₁ x' + ν₂ x')).trans
        (mul_le_mul (hν_dom x) (hν_dom x') (add_nonneg (hν₁_nn x') (hν₂_nn x'))
          ((add_nonneg (hν₁_nn x) (hν₂_nn x)).trans (hν_dom x)))
    exact (show ν₁ x * ν₂ x' * K x x' * vecSq (fun c => f x c - f x' c) +
        ν₂ x * ν₁ x' * K x x' * vecSq (fun c => f x c - f x' c) =
      (ν₁ x * ν₂ x' + ν₂ x * ν₁ x') * (K x x' * vecSq (fun c => f x c - f x' c)) by ring).le.trans
      ((mul_le_mul_of_nonneg_right hprod (mul_nonneg (hK_nn x x') (vecSq_nonneg (fun c => f x c - f x' c)))).trans_eq (by ring))
  exact ⟨hCross, by unfold kernelSelfDirichlet; linarith⟩

end
end Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
