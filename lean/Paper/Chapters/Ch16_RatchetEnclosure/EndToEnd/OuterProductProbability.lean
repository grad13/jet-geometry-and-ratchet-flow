module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.CoherentFitting.RandomEnsemble.UniformFiniteProb
public import Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition
public import Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra
public import Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
public import Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BalancedScaleRegime

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.OuterProductProbability`

Multi-class Design Law 2 pure `L^2(π)` second-moment Markov bound
(`multiclass_emp_l2_moment_markov_prob`) and Design Law 5 outer product probability union bound
(`outer_product_probability_union_bound`).
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix Classical RealInnerProductSpace
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame (unifProb)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (BareRandomEnsemble)
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra (multihopPullbackGram)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition
  (multihopMultiClassGoodEvent multihopMultiClassGoodEvent_prob
    multihopMultiClassGoodEvent_gram_coercive_and_posDef)
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
  (prodWeight empMeasure pushCellDist pushCellDist_sum InGoodCellCoverage
    pre_training_cell_chebyshev_and_operator_transfer)

noncomputable section
set_option autoImplicit false

/-- Product weight over `C` independent class-conditioned i.i.d. datasets `ω : Fin C → Fin N_val → X`. -/
def prodClassWeight {X : Type*} {C N_val : ℕ} (π_X : Fin C → X → ℝ)
    (ω : Fin C → Fin N_val → X) : ℝ :=
  ∏ c : Fin C, prodWeight (π_X c) (ω c)

lemma prodClassWeight_nonneg {X : Type*} {C N_val : ℕ} (π_X : Fin C → X → ℝ)
    (hπ_nn : ∀ c : Fin C, ∀ x : X, 0 ≤ π_X c x) (ω : Fin C → Fin N_val → X) :
    0 ≤ prodClassWeight π_X ω :=
  Finset.prod_nonneg fun c _ => prodWeight_nonneg (π_X c) (hπ_nn c) (ω c)

lemma prodClassWeight_sum_one {X : Type*} [Fintype X] {C N_val : ℕ} (π_X : Fin C → X → ℝ)
    (hπ_sum : ∀ c : Fin C, ∑ x : X, π_X c x = 1) :
    ∑ ω : Fin C → Fin N_val → X, prodClassWeight π_X ω = 1 := by
  unfold prodClassWeight
  rw [(Fintype.prod_sum (fun c ω_c => prodWeight (π_X c) ω_c)).symm]
  exact Finset.prod_eq_one fun c _ => prodWeight_sum_one (π_X c) (hπ_sum c)

private lemma sum_prodClassWeight_marginal {X : Type*} [Fintype X] {C N_val : ℕ}
    (π_X : Fin C → X → ℝ) (hπ_sum : ∀ c : Fin C, ∑ x : X, π_X c x = 1)
    (c₀ : Fin C) (F_c : (Fin N_val → X) → ℝ) :
    ∑ ω : Fin C → Fin N_val → X, prodClassWeight π_X ω * F_c (ω c₀) =
      ∑ ω_c : Fin N_val → X, prodWeight (π_X c₀) ω_c * F_c ω_c := by
  let G : Fin C → (Fin N_val → X) → ℝ := fun c ω_c =>
    if c = c₀ then prodWeight (π_X c) ω_c * F_c ω_c else prodWeight (π_X c) ω_c
  have hterm : ∀ ω : Fin C → Fin N_val → X,
      prodClassWeight π_X ω * F_c (ω c₀) = ∏ c : Fin C, G c (ω c) := fun ω => by
    unfold prodClassWeight
    rw [← Finset.mul_prod_erase Finset.univ (fun c => prodWeight (π_X c) (ω c)) (Finset.mem_univ c₀),
      ← Finset.mul_prod_erase Finset.univ (fun c => G c (ω c)) (Finset.mem_univ c₀)]
    have hrest : ∏ c ∈ Finset.univ.erase c₀, G c (ω c) =
        ∏ c ∈ Finset.univ.erase c₀, prodWeight (π_X c) (ω c) := by
      refine Finset.prod_congr rfl fun c hc => ?_
      have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
      dsimp [G]
      exact ite_eq_right_iff.mpr fun heq => absurd heq hne
    have hself : G c₀ (ω c₀) = prodWeight (π_X c₀) (ω c₀) * F_c (ω c₀) := by
      dsimp [G]
      exact ite_eq_left_iff.mpr fun hne => absurd rfl hne
    rw [hrest, hself]
    ring
  simp_rw [hterm]
  rw [(Fintype.prod_sum G).symm,
    ← Finset.mul_prod_erase Finset.univ (fun c => ∑ ω_c : Fin N_val → X, G c ω_c) (Finset.mem_univ c₀)]
  have hones : ∏ c ∈ Finset.univ.erase c₀, ∑ ω_c : Fin N_val → X, G c ω_c = 1 := by
    refine Finset.prod_eq_one fun c hc => ?_
    have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
    have hpt : ∀ ω_c : Fin N_val → X, G c ω_c = prodWeight (π_X c) ω_c := fun ω_c => by
      dsimp [G]
      exact ite_eq_right_iff.mpr fun heq => absurd heq hne
    simp_rw [hpt]
    exact prodWeight_sum_one (π_X c) (hπ_sum c)
  have hlead : ∑ ω_c : Fin N_val → X, G c₀ ω_c =
      ∑ ω_c : Fin N_val → X, prodWeight (π_X c₀) ω_c * F_c ω_c := by
    refine Finset.sum_congr rfl fun ω_c _ => ?_
    dsimp [G]
    exact ite_eq_left_iff.mpr fun hne => absurd rfl hne
  rw [hones, mul_one, hlead]

/-- **Multi-Class Design Law 2 (`multiclass_emp_l2_moment_markov_prob`)**: Pure `L^2(π)`
second-moment Markov bound across all `C` classes (ZERO 4th-moment assumption!). -/
theorem multiclass_emp_l2_moment_markov_prob {X : Type*} [Fintype X] {C d N_val : ℕ}
    (hNv : 1 ≤ N_val) (π_cls : Fin C → ℝ) (π_X : Fin C → X → ℝ) (embed : X → Fin d → ℝ)
    {R_X_pi δ_data : ℝ}
    (hπcls_nn : ∀ c : Fin C, 0 ≤ π_cls c)
    (hπ_nn : ∀ c : Fin C, ∀ x : X, 0 ≤ π_X c x)
    (hπ_sum : ∀ c : Fin C, ∑ x : X, π_X c x = 1)
    (hδ : 0 < δ_data)
    (hMom2 : ∑ c : Fin C, π_cls c * (∑ x : X, π_X c x * vecNormSq (embed x)) ≤ R_X_pi ^ 2) :
    1 - δ_data / 6 ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin C → Fin N_val → X =>
          ∑ c : Fin C, π_cls c * ((1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (embed (ω c s))) ≤
            (6 / δ_data) * R_X_pi ^ 2),
        prodClassWeight π_X ω := by
  let Z : (Fin C → Fin N_val → X) → ℝ := fun ω =>
    ∑ c : Fin C, π_cls c * ((1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (embed (ω c s)))
  let T : ℝ := (6 / δ_data) * R_X_pi ^ 2
  have hNv_pos : (0 : ℝ) < (N_val : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω =>
    Finset.sum_nonneg fun c _ => mul_nonneg (hπcls_nn c)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => vecNormSq_nonneg _))
  have hEZ : ∑ ω : Fin C → Fin N_val → X, prodClassWeight π_X ω * Z ω =
      ∑ c : Fin C, π_cls c * (∑ x : X, π_X c x * vecNormSq (embed x)) := by
    have hsplit : ∀ ω, prodClassWeight π_X ω * Z ω =
        ∑ c : Fin C, π_cls c * (prodClassWeight π_X ω *
          ((1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (embed (ω c s)))) := fun ω => by
      dsimp [Z]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [sum_prodClassWeight_marginal π_X hπ_sum c
      (fun ω_c => (1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (embed (ω_c s)))]
    have hrew : ∀ ω_c : Fin N_val → X,
        prodWeight (π_X c) ω_c * ((1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (embed (ω_c s))) =
          (1 / (N_val : ℝ)) * ∑ s : Fin N_val, prodWeight (π_X c) ω_c * vecNormSq (embed (ω_c s)) :=
      fun ω_c => by rw [← mul_assoc, mul_comm (prodWeight (π_X c) ω_c), mul_assoc, Finset.mul_sum]
    simp_rw [hrew]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [sum_prodWeight_coord_eval (π_X c) (hπ_sum c) (fun x => vecNormSq (embed x))]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNv_pos.ne']
  have hR2_nn : 0 ≤ R_X_pi ^ 2 := sq_nonneg R_X_pi
  by_cases hR0 : R_X_pi ^ 2 = 0
  · have hEZ0 : ∑ ω : Fin C → Fin N_val → X, prodClassWeight π_X ω * Z ω = 0 :=
      le_antisymm (hEZ.le.trans (hMom2.trans_eq hR0))
        (Finset.sum_nonneg fun ω _ => mul_nonneg (prodClassWeight_nonneg π_X hπ_nn ω) (hZ_nn ω))
    have hbad0 : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Z ω ≤ T), prodClassWeight π_X ω = 0 := by
      refine Finset.sum_eq_zero fun ω hω => ?_
      have hgt : 0 < Z ω := by
        have hnot : ¬ Z ω ≤ T := (Finset.mem_filter.mp hω).2
        have hT0 : T = 0 := by dsimp [T]; rw [hR0, mul_zero]
        linarith
      have hterm0 : prodClassWeight π_X ω * Z ω = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ =>
          mul_nonneg (prodClassWeight_nonneg π_X hπ_nn ω') (hZ_nn ω')).mp hEZ0 ω (Finset.mem_univ ω)
      exact (mul_eq_zero.mp hterm0).resolve_right hgt.ne'
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin C → Fin N_val → X)))
      (p := fun ω => Z ω ≤ T) (f := fun ω => prodClassWeight π_X ω)
    rw [prodClassWeight_sum_one π_X hπ_sum, hbad0, add_zero] at hpart
    rw [hpart]
    linarith [show (0 : ℝ) < δ_data / 6 by positivity]
  · have hR2_pos : 0 < R_X_pi ^ 2 := lt_of_le_of_ne hR2_nn (Ne.symm hR0)
    have hT_pos : 0 < T := by dsimp [T]; positivity
    have hMarkov : T * ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Z ω ≤ T), prodClassWeight π_X ω ≤
        ∑ ω : Fin C → Fin N_val → X, prodClassWeight π_X ω * Z ω := by
      rw [Finset.mul_sum]
      calc ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Z ω ≤ T), T * prodClassWeight π_X ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Z ω ≤ T), prodClassWeight π_X ω * Z ω := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hlt : T < Z ω := not_le.mp (Finset.mem_filter.mp hω).2
            nlinarith [prodClassWeight_nonneg π_X hπ_nn ω]
        _ ≤ ∑ ω : Fin C → Fin N_val → X, prodClassWeight π_X ω * Z ω :=
            Finset.sum_le_univ_sum_of_nonneg fun ω =>
              mul_nonneg (prodClassWeight_nonneg π_X hπ_nn ω) (hZ_nn ω)
    have hbad : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Z ω ≤ T), prodClassWeight π_X ω ≤
        δ_data / 6 := by
      have h1 : T * ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Z ω ≤ T), prodClassWeight π_X ω ≤
          R_X_pi ^ 2 := hMarkov.trans (hEZ.le.trans hMom2)
      have h2 : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ Z ω ≤ T), prodClassWeight π_X ω ≤
          R_X_pi ^ 2 / T := (le_div_iff₀' hT_pos).mpr h1
      have hR_ne : R_X_pi ≠ 0 := fun h => hR0 (by rw [h, zero_pow two_ne_zero])
      exact h2.trans_eq (by dsimp [T]; field_simp [hδ.ne', hR_ne])
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin C → Fin N_val → X)))
      (p := fun ω => Z ω ≤ T) (f := fun ω => prodClassWeight π_X ω)
    rw [prodClassWeight_sum_one π_X hπ_sum] at hpart
    linarith

/-- **Design Law 5 + Lock 2 + Multi-Class Ignition Outer Product Probability Union Bound
(`outer_product_probability_union_bound`)**:
Combines:
1. The `1 - δ_init` multi-class arbitrary-depth `$t = 0$` initialization event
   `multihopMultiClassGoodEvent` on `BareRandomEnsemble k m d r_task` at the `(N, d, ε_goal)`-free
   critical width `m_star k r_task ρ_out δ_init ≤ m` (together with Gershgorin multi-class Gram
   coercivity, `.PosDef`, and determinant floor from `multihopMultiClassGoodEvent_gram_coercive_and_posDef`),
2. The `1 - δ_data` multi-class data event combining all-class Chernoff cell coverage
   `∀ c : Fin C, InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω c))`
   (`pre_training_cell_chebyshev_and_operator_transfer`) and pure `L^2(π)` second-moment Markov
   bound (`multiclass_emp_l2_moment_markov_prob`, zero 4th moment),
into ONE outer product probability bound `1 - δ_init - δ_data`. -/
theorem outer_product_probability_union_bound
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell]
    {k m d r_task C N_val : ℕ} (hd : 0 < d) (hr_task : 1 ≤ r_task) (hNv : 1 ≤ N_val)
    (μ : Fin r_task → Fin d → ℝ) {R_mu σ_1 σ_hid σ_out ρ_out δ_init δ_data R_X_pi : ℝ}
    (hR_mu : 0 ≤ R_mu) (hσ_1 : 0 < σ_1) (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1)
    (hδi : 0 < δ_init) (hδd : 0 < δ_data) (hδsum : δ_init + δ_data < 1)
    (hμ : ∀ a : Fin r_task, vecNormSq (μ a) ≤ R_mu ^ 2)
    (hm_star : m_star k r_task ρ_out δ_init ≤ m)
    (cellOf : X → A_cell) (π_cls : Fin C → ℝ) (π_X : Fin C → X → ℝ) (embed : X → Fin d → ℝ)
    (hπcls_nn : ∀ c : Fin C, 0 ≤ π_cls c)
    (hπX_nn : ∀ c : Fin C, ∀ x : X, 0 ≤ π_X c x)
    (hπX_sum : ∀ c : Fin C, ∑ x : X, π_X c x = 1)
    (hπ_cell_pos : ∀ c : Fin C, ∀ a : A_cell, 0 < pushCellDist cellOf (π_X c) a)
    (hChernoff_all : ∑ c : Fin C, 2 * ∑ a : A_cell,
        Real.exp (-((N_val : ℝ) * pushCellDist cellOf (π_X c) a) / 12) ≤ (5 / 6 : ℝ) * δ_data)
    (hMom2 : ∑ c : Fin C, π_cls c * (∑ x : X, π_X c x * vecNormSq (embed x)) ≤ R_X_pi ^ 2) :
    let E_init : BareRandomEnsemble k m d r_task → Prop :=
      fun ω_init => multihopMultiClassGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω_init
    let E_cov : (Fin C → Fin N_val → X) → Prop :=
      fun ω_data => ∀ c : Fin C, InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω_data c))
    let E_mom : (Fin C → Fin N_val → X) → Prop :=
      fun ω_data => ∑ c : Fin C, π_cls c * ((1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (embed (ω_data c s))) ≤
        (6 / δ_data) * R_X_pi ^ 2
    let E_data : (Fin C → Fin N_val → X) → Prop := fun ω_data => E_cov ω_data ∧ E_mom ω_data
    let w_outer : BareRandomEnsemble k m d r_task × (Fin C → Fin N_val → X) → ℝ :=
      fun p => (1 / (Fintype.card (BareRandomEnsemble k m d r_task) : ℝ)) * prodClassWeight π_X p.2
    (1 - δ_init ≤ unifProb E_init) ∧
    (∀ ω_init, E_init ω_init → ∀ ℓ : Fin (k + 2),
      let G_ℓ := multihopPullbackGram
        σ_hid σ_out ω_init ℓ
      G_ℓ.PosDef ∧ ((1 / 3 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2) ^ r_task ≤ G_ℓ.det) ∧
    (1 - (5 / 6 : ℝ) * δ_data ≤ ∑ ω ∈ Finset.univ.filter E_cov, prodClassWeight π_X ω) ∧
    (1 - δ_data / 6 ≤ ∑ ω ∈ Finset.univ.filter E_mom, prodClassWeight π_X ω) ∧
    (1 - δ_data ≤ ∑ ω ∈ Finset.univ.filter E_data, prodClassWeight π_X ω) ∧
    (1 - δ_init - δ_data ≤
      ∑ p ∈ Finset.univ.filter (fun p => E_init p.1 ∧ E_data p.2), w_outer p) := by
  intro E_init E_cov E_mom E_data w_outer
  have hδi1 : δ_init < 1 := by linarith
  have hP_init : 1 - δ_init ≤ unifProb E_init :=
    multihopMultiClassGoodEvent_prob hd hr_task μ hR_mu hσ_1.le hσ_hid hσ_out hρ0 hρ1
      hδi hδi1 hμ hm_star
  have hGram_good : ∀ ω_init, E_init ω_init → ∀ ℓ : Fin (k + 2),
      let G_ℓ := multihopPullbackGram
        σ_hid σ_out ω_init ℓ
      G_ℓ.PosDef ∧ ((1 / 3 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2) ^ r_task ≤ G_ℓ.det :=
    fun ω_init hω ℓ => by
      have hg := multihopMultiClassGoodEvent_gram_coercive_and_posDef hr_task μ hσ_hid hσ_out hω ℓ
      exact ⟨hg.2.2.1, hg.2.2.2⟩
  -- Per-class Chernoff union bound across all `c : Fin C`
  have hP_cov : 1 - (5 / 6 : ℝ) * δ_data ≤ ∑ ω ∈ Finset.univ.filter E_cov, prodClassWeight π_X ω := by
    have hbad_c : ∀ c : Fin C,
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin C → Fin N_val → X =>
            ¬ InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω c))),
          prodClassWeight π_X ω ≤
          2 * ∑ a : A_cell, Real.exp (-((N_val : ℝ) * pushCellDist cellOf (π_X c) a) / 12) := fun c => by
      have hch := (pre_training_cell_chebyshev_and_operator_transfer (A_cell := A_cell) (C := Fin 1)
        (pushCellDist cellOf (π_X c)) (hπ_cell_pos c)
        ((pushCellDist_sum cellOf (π_X c)).trans (hπX_sum c)) (by omega : 0 < N_val)).2.1.2
      -- Rewrite `prodWeight (π_X c)` pushforward to `prodWeight (pushCellDist cellOf (π_X c))` via indicator marginal
      have hbad_single :
          ∑ ω_c ∈ Finset.univ.filter (fun ω_c : Fin N_val → X =>
              ¬ InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω_c))),
            prodWeight (π_X c) ω_c ≤
            2 * ∑ a : A_cell, Real.exp (-((N_val : ℝ) * pushCellDist cellOf (π_X c) a) / 12) := by
        let G_cell : (Fin N_val → A_cell) → ℝ := fun u =>
          if InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure u) then 1 else 0
        have hpush : ∑ ω_c : Fin N_val → X, prodWeight (π_X c) ω_c * G_cell (cellOf ∘ ω_c) =
            ∑ u : Fin N_val → A_cell, prodWeight (pushCellDist cellOf (π_X c)) u * G_cell u := by
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := (Finset.univ : Finset (Fin N_val → X)))
            (t := (Finset.univ : Finset (Fin N_val → A_cell)))
            (g := fun ω_c : Fin N_val → X => cellOf ∘ ω_c)
            (fun _ _ => Finset.mem_univ _)
            (fun ω_c => prodWeight (π_X c) ω_c * G_cell (cellOf ∘ ω_c))
          rw [← hfib]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hpull : ∑ ω_c ∈ Finset.univ.filter (fun ω_c : Fin N_val → X => cellOf ∘ ω_c = u),
              prodWeight (π_X c) ω_c * G_cell (cellOf ∘ ω_c) =
              (∑ ω_c ∈ Finset.univ.filter (fun ω_c : Fin N_val → X => cellOf ∘ ω_c = u),
                prodWeight (π_X c) ω_c) * G_cell u := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ω_c hω => ?_
            rw [(Finset.mem_filter.mp hω).2]
          rw [hpull]
          congr 1
          have hprod_fib : ∑ ω_c ∈ Finset.univ.filter (fun ω_c : Fin N_val → X => cellOf ∘ ω_c = u),
              ∏ s : Fin N_val, π_X c (ω_c s) =
              ∏ s : Fin N_val, ∑ x ∈ Finset.univ.filter (fun x : X => cellOf x = u s), π_X c x := by
            have hrhs : ∏ s : Fin N_val, ∑ x ∈ Finset.univ.filter (fun x : X => cellOf x = u s), π_X c x =
                ∏ s : Fin N_val, ∑ x : { x : X // cellOf x = u s }, π_X c x.1 := by
              refine Finset.prod_congr rfl fun s _ => ?_
              rw [← Finset.sum_coe_sort (Finset.univ.filter (fun x : X => cellOf x = u s))]
              let e_s : { x : X // x ∈ Finset.univ.filter (fun x : X => cellOf x = u s) } ≃
                  { x : X // cellOf x = u s } :=
                { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
                  invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
                  left_inv := fun _ => Subtype.ext rfl
                  right_inv := fun _ => Subtype.ext rfl }
              exact Equiv.sum_comp e_s (fun x => π_X c x.1)
            rw [hrhs, Fintype.prod_sum (fun s (x : { x : X // cellOf x = u s }) => π_X c x.1)]
            let e_fib : (∀ s : Fin N_val, { x : X // cellOf x = u s }) ≃
                { ω_c : Fin N_val → X // ω_c ∈ Finset.univ.filter (fun ω_c : Fin N_val → X => cellOf ∘ ω_c = u) } :=
              { toFun := fun f => ⟨fun s => (f s).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun s => (f s).2⟩⟩
                invFun := fun g s => ⟨g.1 s, congrFun (Finset.mem_filter.mp g.2).2 s⟩
                left_inv := fun f => funext fun s => Subtype.ext rfl
                right_inv := fun g => Subtype.ext rfl }
            rw [← Finset.sum_coe_sort (Finset.univ.filter (fun ω_c : Fin N_val → X => cellOf ∘ ω_c = u))]
            exact (Equiv.sum_comp e_fib (fun g => ∏ s : Fin N_val, π_X c (g.1 s))).symm
          calc ∑ ω_c ∈ Finset.univ.filter (fun ω_c : Fin N_val → X => cellOf ∘ ω_c = u), prodWeight (π_X c) ω_c
              = ∏ s : Fin N_val, ∑ x ∈ Finset.univ.filter (fun x : X => cellOf x = u s), π_X c x := hprod_fib
            _ = prodWeight (pushCellDist cellOf (π_X c)) u := rfl
        have hgood_eq : ∑ ω_c ∈ Finset.univ.filter (fun ω_c : Fin N_val → X =>
              InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω_c))),
              prodWeight (π_X c) ω_c =
            ∑ u ∈ Finset.univ.filter (fun u : Fin N_val → A_cell =>
              InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure u)),
              prodWeight (pushCellDist cellOf (π_X c)) u := by
          have hl : ∑ ω_c : Fin N_val → X, prodWeight (π_X c) ω_c * G_cell (cellOf ∘ ω_c) =
              ∑ ω_c ∈ Finset.univ.filter (fun ω_c : Fin N_val → X =>
                InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω_c))),
                prodWeight (π_X c) ω_c := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun ω_c _ => ?_
            dsimp [G_cell]
            split_ifs <;> ring
          have hr : ∑ u : Fin N_val → A_cell, prodWeight (pushCellDist cellOf (π_X c)) u * G_cell u =
              ∑ u ∈ Finset.univ.filter (fun u : Fin N_val → A_cell =>
                InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure u)),
                prodWeight (pushCellDist cellOf (π_X c)) u := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp [G_cell]
            split_ifs <;> ring
          rw [← hl, ← hr, hpush]
        have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N_val → X)))
          (p := fun ω_c => InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω_c)))
          (f := fun ω_c => prodWeight (π_X c) ω_c)
        rw [prodWeight_sum_one (π_X c) (hπX_sum c), hgood_eq] at hpart
        linarith
      have hmarg : ∑ ω ∈ Finset.univ.filter (fun ω : Fin C → Fin N_val → X =>
            ¬ InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω c))),
          prodClassWeight π_X ω =
          ∑ ω_c ∈ Finset.univ.filter (fun ω_c : Fin N_val → X =>
            ¬ InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω_c))),
          prodWeight (π_X c) ω_c := by
        let ind : (Fin N_val → X) → ℝ := fun ω_c =>
          if ¬ InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω_c)) then 1 else 0
        have hl : ∑ ω : Fin C → Fin N_val → X, prodClassWeight π_X ω * ind (ω c) =
            ∑ ω ∈ Finset.univ.filter (fun ω : Fin C → Fin N_val → X =>
              ¬ InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω c))),
              prodClassWeight π_X ω := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ω _ => by dsimp [ind]; split_ifs <;> ring
        have hr : ∑ ω_c : Fin N_val → X, prodWeight (π_X c) ω_c * ind ω_c =
            ∑ ω_c ∈ Finset.univ.filter (fun ω_c : Fin N_val → X =>
              ¬ InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω_c))),
              prodWeight (π_X c) ω_c := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ω_c _ => by dsimp [ind]; split_ifs <;> ring
        rw [← hl, ← hr, sum_prodClassWeight_marginal π_X hπX_sum c ind]
      rw [hmarg]
      exact hbad_single
    have hbad_union : ∑ ω ∈ Finset.univ.filter (fun ω : Fin C → Fin N_val → X => ¬ E_cov ω),
        prodClassWeight π_X ω ≤
        ∑ c : Fin C, ∑ ω ∈ Finset.univ.filter (fun ω : Fin C → Fin N_val → X =>
            ¬ InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω c))),
          prodClassWeight π_X ω := by
      have hsub : Finset.univ.filter (fun ω : Fin C → Fin N_val → X => ¬ E_cov ω) ⊆
          Finset.univ.biUnion (fun c : Fin C => Finset.univ.filter (fun ω : Fin C → Fin N_val → X =>
            ¬ InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω c)))) := by
        intro ω hω
        have hnot : ¬ ∀ c, InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω c)) :=
          (Finset.mem_filter.mp hω).2
        push Not at hnot
        obtain ⟨c, hc⟩ := hnot
        exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
      have hbi : ∀ (S : Finset (Fin C)) (F : Fin C → Finset (Fin C → Fin N_val → X)),
          ∑ ω ∈ S.biUnion F, prodClassWeight π_X ω ≤
            ∑ c ∈ S, ∑ ω ∈ F c, prodClassWeight π_X ω := fun S F => by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hu := Finset.sum_union_inter (s₁ := F a) (s₂ := S.biUnion F)
            (f := fun ω => prodClassWeight π_X ω)
          have hi : 0 ≤ ∑ ω ∈ F a ∩ S.biUnion F, prodClassWeight π_X ω :=
            Finset.sum_nonneg fun ω _ => prodClassWeight_nonneg π_X hπX_nn ω
          linarith
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ =>
        prodClassWeight_nonneg π_X hπX_nn ω).trans (hbi _ _)
    have hbad_le : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E_cov ω), prodClassWeight π_X ω ≤
        (5 / 6 : ℝ) * δ_data :=
      hbad_union.trans ((Finset.sum_le_sum fun c _ => hbad_c c).trans hChernoff_all)
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin C → Fin N_val → X)))
      (p := E_cov) (f := fun ω => prodClassWeight π_X ω)
    rw [prodClassWeight_sum_one π_X hπX_sum] at hpart
    linarith
  have hP_mom : 1 - δ_data / 6 ≤ ∑ ω ∈ Finset.univ.filter E_mom, prodClassWeight π_X ω :=
    multiclass_emp_l2_moment_markov_prob hNv π_cls π_X embed hπcls_nn hπX_nn hπX_sum hδd hMom2
  have hP_data : 1 - δ_data ≤ ∑ ω ∈ Finset.univ.filter E_data, prodClassWeight π_X ω := by
    have hsub : Finset.univ.filter (fun ω => ¬ E_data ω) ⊆
        Finset.univ.filter (fun ω => ¬ E_cov ω) ∪ Finset.univ.filter (fun ω => ¬ E_mom ω) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
      by_cases hc : E_cov ω
      · exact Or.inr fun hm => hω ⟨hc, hm⟩
      · exact Or.inl hc
    have hbad_data : ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E_data ω), prodClassWeight π_X ω ≤
        (∑ ω ∈ Finset.univ.filter (fun ω => ¬ E_cov ω), prodClassWeight π_X ω) +
        (∑ ω ∈ Finset.univ.filter (fun ω => ¬ E_mom ω), prodClassWeight π_X ω) := by
      calc ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E_data ω), prodClassWeight π_X ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E_cov ω) ∪ Finset.univ.filter (fun ω => ¬ E_mom ω),
              prodClassWeight π_X ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => prodClassWeight_nonneg π_X hπX_nn ω
        _ ≤ _ := by
            have hu := Finset.sum_union_inter
              (s₁ := Finset.univ.filter (fun ω => ¬ E_cov ω))
              (s₂ := Finset.univ.filter (fun ω => ¬ E_mom ω))
              (f := fun ω => prodClassWeight π_X ω)
            have hi : 0 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ¬ E_cov ω) ∩
                Finset.univ.filter (fun ω => ¬ E_mom ω), prodClassWeight π_X ω :=
              Finset.sum_nonneg fun ω _ => prodClassWeight_nonneg π_X hπX_nn ω
            linarith
    have hpc := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin C → Fin N_val → X)))
      (p := E_cov) (f := fun ω => prodClassWeight π_X ω)
    have hpm := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin C → Fin N_val → X)))
      (p := E_mom) (f := fun ω => prodClassWeight π_X ω)
    have hpd := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin C → Fin N_val → X)))
      (p := E_data) (f := fun ω => prodClassWeight π_X ω)
    rw [prodClassWeight_sum_one π_X hπX_sum] at hpc hpm hpd
    linarith
  have hP_joint : 1 - δ_init - δ_data ≤
      ∑ p ∈ Finset.univ.filter (fun p => E_init p.1 ∧ E_data p.2), w_outer p := by
    have hprod_eq :
        ∑ p ∈ Finset.univ.filter (fun p : BareRandomEnsemble k m d r_task × (Fin C → Fin N_val → X) =>
            E_init p.1 ∧ E_data p.2), w_outer p =
          unifProb E_init * (∑ ω ∈ Finset.univ.filter E_data, prodClassWeight π_X ω) := by
      have hfilt : Finset.univ.filter (fun p : BareRandomEnsemble k m d r_task × (Fin C → Fin N_val → X) =>
            E_init p.1 ∧ E_data p.2) =
          (Finset.univ.filter E_init) ×ˢ (Finset.univ.filter E_data) := by
        ext p
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
      rw [hfilt, Finset.sum_product]
      simp_rw [w_outer, ← Finset.mul_sum]
      rw [Finset.sum_const, nsmul_eq_mul]
      unfold unifProb
      ring
    rw [hprod_eq]
    have hinit_le1 : unifProb E_init ≤ 1 := by
      unfold unifProb
      have hcard : (Finset.univ.filter E_init).card ≤ Fintype.card (BareRandomEnsemble k m d r_task) :=
        Finset.card_le_univ _
      have hpos : (0 : ℝ) < (Fintype.card (BareRandomEnsemble k m d r_task) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      exact (div_le_one hpos).mpr (by exact_mod_cast hcard)
    have hdata_le1 : ∑ ω ∈ Finset.univ.filter E_data, prodClassWeight π_X ω ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun ω => prodClassWeight_nonneg π_X hπX_nn ω).trans_eq
        (prodClassWeight_sum_one π_X hπX_sum)
    have hinit_nn : 0 ≤ unifProb E_init := by unfold unifProb; positivity
    have hdata_nn : 0 ≤ ∑ ω ∈ Finset.univ.filter E_data, prodClassWeight π_X ω :=
      Finset.sum_nonneg fun ω _ => prodClassWeight_nonneg π_X hπX_nn ω
    nlinarith
  exact ⟨hP_init, hGram_good, hP_cov, hP_mom, hP_data, hP_joint⟩


end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
