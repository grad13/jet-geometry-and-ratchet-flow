module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.BregmanLipschitzCell

/-! # `PopulationMomentClosure` — Empirical Concentration & Closed Bulk-Tail Moments
Pure-Mathlib (`v4.35.0`), limit-free, measure-free module:
1. `LinearExpectation` interface instantiated by finite product weights (`prodWeightExpectation`).
2. **Part A1**: bounded-4th-moment Chebyshev concentration & `N = Ω(V_4 / (μ_2^2 δ))` `2×` bound.
3. **Part A2**: bounded-support MGF Chernoff tail & `N = Ω((R_val^2 / μ_2) log(1/δ))`.
4. **Part B**: closed multi-layer pre-activation moment recursion & `L^2`-Markov bulk-tail bounds. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.PopulationMomentClosure

open Matrix
open scoped BigOperators Classical Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk (prodWeight)
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure (stageHiddenEval)
noncomputable section
set_option autoImplicit false
lemma vecNormSq_nn {p : ℕ} (v : Fin p → ℝ) : 0 ≤ vecNormSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
private lemma vecNorm_nn {p : ℕ} (v : Fin p → ℝ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _
lemma vecNorm_sq {p : ℕ} (v : Fin p → ℝ) : vecNorm v ^ 2 = vecNormSq v := Real.sq_sqrt (vecNormSq_nn v)

/-! ## Section 1 — Minimal Probability-Expectation Interface -/

/-- Admissible probability-expectation functional (finite ensembles & Borel measures). -/
structure LinearExpectation (Ω : Type*) where
  adm : (Ω → ℝ) → Prop
  prob : (Ω → Prop) → ℝ
  exp : (Ω → ℝ) → ℝ
  adm_const : ∀ c : ℝ, adm (fun _ => c)
  adm_add : ∀ {f g : Ω → ℝ}, adm f → adm g → adm (fun ω => f ω + g ω)
  adm_smul : ∀ (c : ℝ) {f : Ω → ℝ}, adm f → adm (fun ω => c * f ω)
  adm_congr : ∀ {f g : Ω → ℝ}, adm f → (∀ ω, f ω = g ω) → adm g
  exp_const_one : exp (fun _ => 1) = 1
  exp_add : ∀ {f g : Ω → ℝ}, adm f → adm g → exp (fun ω => f ω + g ω) = exp f + exp g
  exp_smul : ∀ (c : ℝ) {f : Ω → ℝ}, adm f → exp (fun ω => c * f ω) = c * exp f
  exp_mono : ∀ {f g : Ω → ℝ}, adm f → adm g → (∀ ω, f ω ≤ g ω) → exp f ≤ exp g
  prob_compl_ge : ∀ P : Ω → Prop, 1 - prob (fun ω => ¬ P ω) ≤ prob P
  prob_le_exp_of_ind : ∀ (P : Ω → Prop) {f : Ω → ℝ},
    adm f → (∀ ω, 0 ≤ f ω) → (∀ ω, P ω → 1 ≤ f ω) → prob P ≤ exp f

namespace LinearExpectation
variable {Ω : Type*} (E : LinearExpectation Ω)

lemma exp_const (c : ℝ) : E.exp (fun _ => c) = c := by
  have h := E.exp_smul c (E.adm_const 1)
  rwa [show (fun _ : Ω => c * (1 : ℝ)) = fun _ => c by funext _; ring, E.exp_const_one, mul_one] at h

lemma exp_congr {f g : Ω → ℝ} (hf : E.adm f) (h : ∀ ω, f ω = g ω) : E.adm g ∧ E.exp f = E.exp g :=
  let hg := E.adm_congr hf h
  ⟨hg, le_antisymm (E.exp_mono hf hg fun ω => (h ω).le) (E.exp_mono hg hf fun ω => (h ω).ge)⟩

lemma exp_nonneg {f : Ω → ℝ} (hf : E.adm f) (hnn : ∀ ω, 0 ≤ f ω) : 0 ≤ E.exp f := by
  linarith [E.exp_mono (E.adm_const 0) hf hnn, E.exp_const 0]

lemma adm_exp_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, E.adm (f i)) :
    E.adm (fun ω => ∑ i ∈ s, f i ω) ∧ E.exp (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, E.exp (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨E.adm_congr (E.adm_const 0) fun _ => by simp,
      (E.exp_congr (E.adm_const 0) fun _ => by simp).2.symm.trans (E.exp_const 0)⟩
  | cons a s ha ih =>
    have hfa := hf a (Finset.mem_cons_self a s)
    obtain ⟨hs_adm, hs_eq⟩ := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    obtain ⟨hc_adm, hc_eq⟩ := E.exp_congr (g := fun ω => ∑ i ∈ Finset.cons a s ha, f i ω)
      (E.adm_add hfa hs_adm) fun ω => (Finset.sum_cons (f := fun i => f i ω) ha).symm
    exact ⟨hc_adm, by rw [← hc_eq, E.exp_add hfa hs_adm, hs_eq, Finset.sum_cons ha]⟩

lemma markov_of_imp {P : Ω → Prop} {f : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hf : E.adm f)
    (hnn : ∀ ω, 0 ≤ f ω) (himp : ∀ ω, P ω → a ≤ f ω) : E.prob P ≤ E.exp f / a := by
  have h := E.prob_le_exp_of_ind P (E.adm_smul (1 / a) hf) (fun ω => mul_nonneg (by positivity) (hnn ω))
    fun ω hω => by
      have hm := mul_le_mul_of_nonneg_left (himp ω hω) (by positivity : 0 ≤ 1 / a)
      rwa [one_div_mul_cancel ha.ne'] at hm
  rw [E.exp_smul (1 / a) hf] at h; exact h.trans_eq (by ring)
end LinearExpectation
private lemma sum_prod_pi {X : Type*} [Fintype X] {N : ℕ} (F : Fin N → X → ℝ) :
    (∑ ω : Fin N → X, ∏ s : Fin N, F s (ω s)) = ∏ s : Fin N, ∑ x : X, F s x := by
  simpa using (Fintype.prod_sum F).symm
lemma prodWeight_sum_one {X : Type*} [Fintype X] {N : ℕ} (π : X → ℝ) (hπ_sum : ∑ x : X, π x = 1) :
    ∑ ω : Fin N → X, prodWeight π ω = 1 := by
  unfold prodWeight; rw [sum_prod_pi (fun _ x => π x)]; simp [hπ_sum]
private lemma sum_prodWeight_one_slot {X : Type*} [Fintype X] {N : ℕ}
    (π : X → ℝ) (hπ_sum : ∑ x : X, π x = 1) (s₀ : Fin N) (g : X → ℝ) :
    ∑ ω : Fin N → X, prodWeight π ω * g (ω s₀) = ∑ x : X, π x * g x := by
  let F : Fin N → X → ℝ := fun s x => if s = s₀ then π x * g x else π x
  have hpt : ∀ ω : Fin N → X, prodWeight π ω * g (ω s₀) = ∏ s, F s (ω s) := fun ω => by
    unfold prodWeight
    have hrest : ∏ s ∈ Finset.univ.erase s₀, F s (ω s) = ∏ s ∈ Finset.univ.erase s₀, π (ω s) :=
      Finset.prod_congr rfl fun s hs => by simp only [F, Finset.ne_of_mem_erase hs, ↓reduceIte]
    rw [← Finset.mul_prod_erase Finset.univ (fun s => π (ω s)) (Finset.mem_univ s₀),
      ← Finset.mul_prod_erase Finset.univ (fun s => F s (ω s)) (Finset.mem_univ s₀), hrest]
    dsimp [F]; simp only [↓reduceIte]; ring
  simp_rw [hpt, sum_prod_pi F, ← Finset.mul_prod_erase Finset.univ (fun s => ∑ x, F s x) (Finset.mem_univ s₀)]
  rw [Finset.prod_eq_one fun s hs => by simp only [F, Finset.ne_of_mem_erase hs, ↓reduceIte, hπ_sum],
    mul_one]
  simp only [F, ↓reduceIte]
private lemma sum_prodWeight_two_slots {X : Type*} [Fintype X] {N : ℕ}
    (π : X → ℝ) (hπ_sum : ∑ x : X, π x = 1) {s₁ s₂ : Fin N} (hne : s₁ ≠ s₂) (g : X → ℝ) :
    ∑ ω : Fin N → X, prodWeight π ω * (g (ω s₁) * g (ω s₂)) =
      (∑ x : X, π x * g x) * (∑ x : X, π x * g x) := by
  let F : Fin N → X → ℝ := fun s x => if s = s₁ then π x * g x else if s = s₂ then π x * g x else π x
  have hm₂ : s₂ ∈ Finset.univ.erase s₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ s₂⟩
  have hpt : ∀ ω : Fin N → X, prodWeight π ω * (g (ω s₁) * g (ω s₂)) = ∏ s, F s (ω s) := fun ω => by
    unfold prodWeight
    have hrest : ∏ s ∈ (Finset.univ.erase s₁).erase s₂, F s (ω s) = ∏ s ∈ (Finset.univ.erase s₁).erase s₂, π (ω s) :=
      Finset.prod_congr rfl fun s hs => by
        simp only [F, (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1, (Finset.mem_erase.mp hs).1, ↓reduceIte]
    rw [← Finset.mul_prod_erase Finset.univ (fun s => π (ω s)) (Finset.mem_univ s₁),
      ← Finset.mul_prod_erase (Finset.univ.erase s₁) (fun s => π (ω s)) hm₂,
      ← Finset.mul_prod_erase Finset.univ (fun s => F s (ω s)) (Finset.mem_univ s₁),
      ← Finset.mul_prod_erase (Finset.univ.erase s₁) (fun s => F s (ω s)) hm₂, hrest]
    simp only [F, ↓reduceIte, hne.symm]; ring
  simp_rw [hpt, sum_prod_pi F, ← Finset.mul_prod_erase Finset.univ (fun s => ∑ x, F s x) (Finset.mem_univ s₁),
    ← Finset.mul_prod_erase (Finset.univ.erase s₁) (fun s => ∑ x, F s x) hm₂]
  rw [Finset.prod_eq_one fun s hs => by simp only [F, (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1,
    (Finset.mem_erase.mp hs).1, ↓reduceIte, hπ_sum], mul_one]; simp only [F, ↓reduceIte, hne.symm]

/-- Concrete finite product-measure instantiation of `LinearExpectation` on `Fin N → X`. -/
def prodWeightExpectation {X : Type*} [Fintype X] {N : ℕ}
    (π : X → ℝ) (hπ_nn : ∀ x : X, 0 ≤ π x) (hπ_sum : ∑ x : X, π x = 1) :
    LinearExpectation (Fin N → X) where
  adm := fun _ => True
  prob := fun P => ∑ ω ∈ Finset.univ.filter P, prodWeight π ω
  exp := fun f => ∑ ω : Fin N → X, prodWeight π ω * f ω
  adm_const := fun _ => trivial
  adm_add := fun _ _ => trivial
  adm_smul := fun _ {_} _ => trivial
  adm_congr := fun _ _ => trivial
  exp_const_one := by simp only [mul_one]; exact prodWeight_sum_one π hπ_sum
  exp_add := fun _ _ => by simp_rw [mul_add, Finset.sum_add_distrib]
  exp_smul := fun _ {_} _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  exp_mono := fun _ _ hle => Finset.sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (hle ω) (Finset.prod_nonneg fun s _ => hπ_nn (ω s))
  prob_compl_ge := fun P =>
    (sub_le_iff_le_add).mpr <|
      ((Finset.sum_filter_add_sum_filter_not Finset.univ P (prodWeight π)).trans
        (prodWeight_sum_one π hπ_sum)).symm.le.trans <|
      add_le_add
        (Finset.sum_congr (by ext ω; simp) fun _ _ => rfl).le
        (Finset.sum_congr (by ext ω; simp) fun _ _ => rfl).le
  prob_le_exp_of_ind := fun P f _ hf_nn hP => by
    have hpw : ∀ ω : Fin N → X, 0 ≤ prodWeight π ω := fun ω => Finset.prod_nonneg fun s _ => hπ_nn (ω s)
    exact (Finset.sum_le_sum fun ω hω => le_mul_of_one_le_right (hpw ω) (hP ω (Finset.mem_filter.mp hω).2)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (hpw ω) (hf_nn ω))

/-- Marginal mean, pairwise uncorrelatedness, and MGF factorization on `prodWeight π`. -/
theorem prodWeightExpectation_iid_laws {X : Type*} [Fintype X] {N : ℕ}
    (π : X → ℝ) (hπ_nn : ∀ x : X, 0 ≤ π x) (hπ_sum : ∑ x : X, π x = 1) (g : X → ℝ) :
    let E := prodWeightExpectation (N := N) π hπ_nn hπ_sum
    let μ := ∑ x : X, π x * g x
    (∀ i : Fin N, E.exp (fun ω => g (ω i)) = μ) ∧
      (∀ i j : Fin N, i ≠ j → E.exp (fun ω => (g (ω i) - μ) * (g (ω j) - μ)) = 0) ∧
      (∀ t : ℝ, E.exp (fun ω => ∏ i : Fin N, Real.exp (t * g (ω i))) =
        ∏ i : Fin N, E.exp (fun ω => Real.exp (t * g (ω i)))) := by
  intro E μ
  refine ⟨fun i => sum_prodWeight_one_slot π hπ_sum i g, fun i j hij => ?_, fun t => ?_⟩
  · have hz : ∑ x : X, π x * (g x - μ) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ_sum, one_mul]; dsimp [μ]; ring
    change ∑ ω : Fin N → X, prodWeight π ω * ((g (ω i) - μ) * (g (ω j) - μ)) = 0
    rw [sum_prodWeight_two_slots π hπ_sum hij (fun x => g x - μ), hz, zero_mul]
  · change (∑ ω : Fin N → X, prodWeight π ω * ∏ i, Real.exp (t * g (ω i))) =
      ∏ i, ∑ ω : Fin N → X, prodWeight π ω * Real.exp (t * g (ω i))
    have hpt : ∀ ω : Fin N → X, prodWeight π ω * ∏ i, Real.exp (t * g (ω i)) =
        ∏ i, (π (ω i) * Real.exp (t * g (ω i))) := fun _ => by unfold prodWeight; exact Finset.prod_mul_distrib.symm
    simp_rw [hpt, sum_prod_pi (fun _ x => π x * Real.exp (t * g x))]
    exact Finset.prod_congr rfl fun i _ => (sum_prodWeight_one_slot π hπ_sum i (fun x => Real.exp (t * g x))).symm

/-! ## Section 2 — Part A1: Bounded-4th-Moment Chebyshev Dispersion Concentration -/

/-- Sample average `(1 / N) ∑_{i < N} Z_i(ω)`. -/
def empAvg {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ) (ω : Ω) : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, Z i ω

/-- Variance bound from a 2nd moment bound on `Y` (e.g. 4th moment bound on `‖x - μ_c‖`). -/
lemma var_le_of_second_moment_bound {Ω : Type*} (E : LinearExpectation Ω) {Y : Ω → ℝ} {μ_2 M_4 : ℝ}
    (hadm_Y : E.adm Y) (hadm_Y2 : E.adm (fun ω => Y ω * Y ω)) (hmean : E.exp Y = μ_2)
    (hM4 : E.exp (fun ω => Y ω * Y ω) ≤ M_4) :
    E.adm (fun ω => (Y ω - μ_2) ^ 2) ∧ E.exp (fun ω => (Y ω - μ_2) ^ 2) ≤ M_4 - μ_2 ^ 2 := by
  have ht1 := E.adm_smul (-2 * μ_2) hadm_Y
  have ht2 := E.adm_add ht1 (E.adm_const (μ_2 ^ 2))
  obtain ⟨hv_adm, hv_eq⟩ := E.exp_congr (g := fun ω => (Y ω - μ_2) ^ 2)
    (E.adm_add hadm_Y2 ht2) fun _ => by ring
  exact ⟨hv_adm, by rw [← hv_eq, E.exp_add hadm_Y2 ht2, E.exp_add ht1 (E.adm_const _),
    E.exp_smul (-2 * μ_2) hadm_Y, E.exp_const, hmean]; linarith⟩

/-- Variance of the average of `N` pairwise uncorrelated variables is at most `V_4 / N`. -/
lemma empAvg_var_le_div_N {Ω : Type*} (E : LinearExpectation Ω) {N : ℕ} (hN : 0 < N)
    (Z : Fin N → Ω → ℝ) {μ_2 V_4 : ℝ} (hadm_Z : ∀ i, E.adm (Z i))
    (hadm_ZZ : ∀ i j, E.adm (fun ω => Z i ω * Z j ω))
    (hvar : ∀ i, E.exp (fun ω => (Z i ω - μ_2) ^ 2) ≤ V_4)
    (huncorr : ∀ i j, i ≠ j → E.exp (fun ω => (Z i ω - μ_2) * (Z j ω - μ_2)) = 0) :
    E.adm (fun ω => (empAvg Z ω - μ_2) ^ 2) ∧ E.exp (fun ω => (empAvg Z ω - μ_2) ^ 2) ≤ V_4 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpair : ∀ i j, E.adm (fun ω => (Z i ω - μ_2) * (Z j ω - μ_2)) := fun i j =>
    E.adm_congr (E.adm_add (hadm_ZZ i j) (E.adm_add (E.adm_smul (-μ_2) (hadm_Z i))
      (E.adm_add (E.adm_smul (-μ_2) (hadm_Z j)) (E.adm_const (μ_2 ^ 2))))) fun _ => by ring
  have hinner : ∀ i : Fin N, E.adm (fun ω => ∑ j, (Z i ω - μ_2) * (Z j ω - μ_2)) ∧
      E.exp (fun ω => ∑ j, (Z i ω - μ_2) * (Z j ω - μ_2)) ≤ V_4 := fun i => by
    obtain ⟨ha, he⟩ := E.adm_exp_sum Finset.univ (fun j ω => (Z i ω - μ_2) * (Z j ω - μ_2)) (fun j _ => hpair i j)
    refine ⟨ha, ?_⟩
    rw [he, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Finset.sum_eq_zero fun j hj => huncorr i j (Finset.ne_of_mem_erase hj).symm, add_zero,
      show (fun ω => (Z i ω - μ_2) * (Z i ω - μ_2)) = fun ω => (Z i ω - μ_2) ^ 2 by funext ω; ring]
    exact hvar i
  obtain ⟨hs_adm, hs_eq⟩ := E.adm_exp_sum Finset.univ (fun i ω => ∑ j, (Z i ω - μ_2) * (Z j ω - μ_2))
    fun i _ => (hinner i).1
  obtain ⟨hv_adm, hv_eq⟩ := E.exp_congr (g := fun ω => (empAvg Z ω - μ_2) ^ 2)
    (E.adm_smul ((1 / (N : ℝ)) ^ 2) hs_adm) fun ω => by
    have hd : empAvg Z ω - μ_2 = (1 / (N : ℝ)) * ∑ i : Fin N, (Z i ω - μ_2) := by
      unfold empAvg; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hN_pos.ne']
    rw [hd, mul_pow, sq (∑ i : Fin N, (Z i ω - μ_2)), Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have htot : ∑ i : Fin N, E.exp (fun ω => ∑ j, (Z i ω - μ_2) * (Z j ω - μ_2)) ≤ (N : ℝ) * V_4 :=
    (Finset.sum_le_sum fun i _ => (hinner i).2).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  exact ⟨hv_adm, by rw [← hv_eq, E.exp_smul _ hs_adm, hs_eq]; exact
    (mul_le_mul_of_nonneg_left htot (sq_nonneg _)).trans_eq (by field_simp [hN_pos.ne'])⟩

/-- **Part A1 — Bounded-4th-Moment Chebyshev Dispersion Concentration**:
`|empAvg Z - μ_2| ≤ √(V_4 / (N * δ_data))` holds with probability at least `1 - δ_data`. -/
theorem empirical_second_moment_chebyshev_concentration {Ω : Type*} (E : LinearExpectation Ω)
    {N : ℕ} (hN : 0 < N) (Z : Fin N → Ω → ℝ) {μ_2 V_4 δ_data : ℝ}
    (hV4_pos : 0 < V_4) (hδ0 : 0 < δ_data) (_hδ1 : δ_data < 1)
    (hadm_Z : ∀ i, E.adm (Z i)) (hadm_ZZ : ∀ i j, E.adm (fun ω => Z i ω * Z j ω))
    (hvar : ∀ i, E.exp (fun ω => (Z i ω - μ_2) ^ 2) ≤ V_4)
    (huncorr : ∀ i j, i ≠ j → E.exp (fun ω => (Z i ω - μ_2) * (Z j ω - μ_2)) = 0) :
    1 - δ_data ≤ E.prob (fun ω => |empAvg Z ω - μ_2| ≤ Real.sqrt (V_4 / ((N : ℝ) * δ_data))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set ε : ℝ := Real.sqrt (V_4 / ((N : ℝ) * δ_data))
  have hε_nn : 0 ≤ ε := Real.sqrt_nonneg _
  have hε_sq : ε ^ 2 = V_4 / ((N : ℝ) * δ_data) := Real.sq_sqrt (by positivity)
  obtain ⟨hva, hvl⟩ := empAvg_var_le_div_N E hN Z hadm_Z hadm_ZZ hvar huncorr
  have hbad := E.markov_of_imp (by rw [hε_sq]; positivity : 0 < ε ^ 2) hva (fun _ => sq_nonneg _)
    (P := fun ω => ¬ |empAvg Z ω - μ_2| ≤ ε)
    fun _ hω => (pow_le_pow_left₀ hε_nn (lt_of_not_ge hω).le 2).trans_eq (sq_abs _)
  have hbd : E.exp (fun ω => (empAvg Z ω - μ_2) ^ 2) / ε ^ 2 ≤ δ_data :=
    (div_le_div_of_nonneg_right hvl (by rw [hε_sq]; positivity)).trans_eq (by
      rw [hε_sq]; field_simp [hV4_pos.ne', hN_pos.ne', hδ0.ne'])
  linarith [E.prob_compl_ge (fun ω => |empAvg Z ω - μ_2| ≤ ε)]

/-- **Part A1 Corollary — Exact `2×` Dispersion Concentration (`N = Ω(V_4 / (μ_2^2 * δ_data))`)**:
Eliminates the `N`-free `10 / δ_data` blowup as `δ_data → 0` by absorbing `1 / δ_data` into `N`. -/
theorem empirical_dispersion_twice_mean_of_sample_size {Ω : Type*} (E : LinearExpectation Ω)
    {N : ℕ} (hN : 0 < N) (Z : Fin N → Ω → ℝ) {μ_2 V_4 δ_data : ℝ}
    (_hV4_nn : 0 ≤ V_4) (hμ_pos : 0 < μ_2) (hδ0 : 0 < δ_data) (_hδ1 : δ_data < 1)
    (hN_ge : V_4 / (μ_2 ^ 2 * δ_data) ≤ (N : ℝ))
    (hadm_Z : ∀ i, E.adm (Z i)) (hadm_ZZ : ∀ i j, E.adm (fun ω => Z i ω * Z j ω))
    (hvar : ∀ i, E.exp (fun ω => (Z i ω - μ_2) ^ 2) ≤ V_4)
    (huncorr : ∀ i j, i ≠ j → E.exp (fun ω => (Z i ω - μ_2) * (Z j ω - μ_2)) = 0) :
    1 - δ_data ≤ E.prob (fun ω => empAvg Z ω ≤ 2 * μ_2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hμ2 : 0 < μ_2 ^ 2 := sq_pos_of_pos hμ_pos
  obtain ⟨hva, hvl⟩ := empAvg_var_le_div_N E hN Z hadm_Z hadm_ZZ hvar huncorr
  have hbad := E.markov_of_imp hμ2 hva (fun _ => sq_nonneg _)
    (P := fun ω => ¬ empAvg Z ω ≤ 2 * μ_2) fun _ hω => by nlinarith [lt_of_not_ge hω]
  have hratio : V_4 / (N : ℝ) ≤ μ_2 ^ 2 * δ_data := by
    rw [div_le_iff₀ hN_pos]; linarith [(div_le_iff₀ (mul_pos hμ2 hδ0)).mp hN_ge]
  have hbd : E.exp (fun ω => (empAvg Z ω - μ_2) ^ 2) / μ_2 ^ 2 ≤ δ_data :=
    (div_le_div_of_nonneg_right (hvl.trans hratio) hμ2.le).trans_eq (by field_simp [hμ2.ne'])
  linarith [E.prob_compl_ge (fun ω => empAvg Z ω ≤ 2 * μ_2)]

/-! ## Section 3 — Part A2: Bounded-Valley-Support Exponential Concentration -/
lemma exp_mul_le_convex_comb {w s : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Real.exp (w * s) ≤ (1 - w) + w * Real.exp s := by
  have h1 : 1 ≤ (1 - w) * Real.exp (-(w * s)) + w * Real.exp (s - w * s) := by
    nlinarith [show (1 - w) * (1 - w * s) + w * (1 + (s - w * s)) = 1 by ring,
      Real.add_one_le_exp (-(w * s)), Real.add_one_le_exp (s - w * s)]
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (w * s)).le
  rwa [one_mul, add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
    neg_add_cancel, sub_add_cancel, Real.exp_zero, mul_one] at hmul
private lemma two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (2 / 3 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hlt : Real.exp (2 / 3 : ℝ) < 2 := by
    by_contra hge; linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (not_lt.mp hge) 3]
  have hlog := Real.log_lt_log (Real.exp_pos (2 / 3 : ℝ)) hlt
  rwa [Real.log_exp] at hlog

/-- **Part A2 — Bounded-Support Elementary MGF Chernoff Tail & Log Sample-Size Concentration**:
For `0 ≤ Z_i ≤ R_val^2` (e.g. `Z_i = ‖x_i - μ_c‖₂²` on `‖x - μ_c‖₂ ≤ R_val`) with `E[Z_i] ≤ μ_2`
and factorized MGF at `t = log 2 / R_val^2`, proves both the exponential tail bound
`exp(- N μ_2 / (3 R_val^2))` and the logarithmic corollary `N ≥ (3 R_val^2 / μ_2) log(1 / δ_data)`
(strictly sharper than `(3 R_val^4 / μ_2^2) log(2 / δ_data)` for all `μ_2 ≤ R_val^2`). -/
theorem bounded_support_empirical_dispersion_log_concentration {Ω : Type*} (E : LinearExpectation Ω)
    {N : ℕ} (hN : 0 < N) (Z : Fin N → Ω → ℝ) {R_val μ_2 δ_data : ℝ}
    (hR_pos : 0 < R_val) (hμ_pos : 0 < μ_2) (hδ0 : 0 < δ_data) (_hδ1 : δ_data < 1)
    (hZ_nn : ∀ i ω, 0 ≤ Z i ω) (hZ_le : ∀ i ω, Z i ω ≤ R_val ^ 2)
    (hadm_Z : ∀ i, E.adm (Z i))
    (hadm_exp : ∀ i, E.adm (fun ω => Real.exp ((Real.log 2 / R_val ^ 2) * Z i ω)))
    (hadm_prod : E.adm (fun ω => ∏ i : Fin N, Real.exp ((Real.log 2 / R_val ^ 2) * Z i ω)))
    (hmean : ∀ i, E.exp (Z i) ≤ μ_2)
    (hmgf_indep : E.exp (fun ω => ∏ i : Fin N, Real.exp ((Real.log 2 / R_val ^ 2) * Z i ω)) ≤
      ∏ i : Fin N, E.exp (fun ω => Real.exp ((Real.log 2 / R_val ^ 2) * Z i ω))) :
    E.prob (fun ω => 2 * μ_2 < empAvg Z ω) ≤ Real.exp (-((N : ℝ) * μ_2) / (3 * R_val ^ 2)) ∧
      ((3 * R_val ^ 2 / μ_2) * Real.log (1 / δ_data) ≤ (N : ℝ) →
        1 - δ_data ≤ E.prob (fun ω => empAvg Z ω ≤ 2 * μ_2)) := by
  set B : ℝ := R_val ^ 2
  set u : ℝ := Real.log 2
  set t : ℝ := u / B
  have hB_pos : 0 < B := sq_pos_of_pos hR_pos
  have ht_pos : 0 < t := div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hB_pos
  have hsingle : ∀ i : Fin N, 0 ≤ E.exp (fun ω => Real.exp (t * Z i ω)) ∧
      E.exp (fun ω => Real.exp (t * Z i ω)) ≤ Real.exp (μ_2 / B) := fun i => by
    refine ⟨E.exp_nonneg (hadm_exp i) fun _ => (Real.exp_pos _).le, ?_⟩
    have hsm := E.adm_smul (1 / B) (hadm_Z i)
    have hmono := E.exp_mono (hadm_exp i) (E.adm_add (E.adm_const 1) hsm) fun ω => by
      have hc := exp_mul_le_convex_comb (s := u) (div_nonneg (hZ_nn i ω) hB_pos.le)
        ((div_le_one hB_pos).mpr (hZ_le i ω))
      have heu : Real.exp u = 2 := Real.exp_log (by norm_num : (0 : ℝ) < 2)
      rw [show (Z i ω / B) * u = t * Z i ω by dsimp [t]; ring, heu] at hc
      linarith [show (1 - Z i ω / B) + Z i ω / B * 2 = 1 + (1 / B) * Z i ω by ring]
    rw [E.exp_add (E.adm_const 1) hsm, E.exp_const_one, E.exp_smul (1 / B) (hadm_Z i)] at hmono
    have hμs : (1 / B) * E.exp (Z i) ≤ μ_2 / B :=
      (mul_le_mul_of_nonneg_left (hmean i) (by positivity : 0 ≤ 1 / B)).trans_eq (by ring)
    exact hmono.trans ((by linarith : 1 + (1 / B) * E.exp (Z i) ≤ μ_2 / B + 1).trans (Real.add_one_le_exp (μ_2 / B)))
  have hprod_le : E.exp (fun ω => ∏ i, Real.exp (t * Z i ω)) ≤ Real.exp ((N : ℝ) * (μ_2 / B)) := by
    refine hmgf_indep.trans ?_
    calc ∏ i : Fin N, E.exp (fun ω => Real.exp (t * Z i ω))
        ≤ ∏ _i : Fin N, Real.exp (μ_2 / B) :=
            Finset.prod_le_prod₀
              (fun i _ => (hsingle i).1) (fun i _ => (hsingle i).2)
      _ = Real.exp ((N : ℝ) * (μ_2 / B)) := by
            rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]
  set c_sh : ℝ := Real.exp (-2 * t * (N : ℝ) * μ_2)
  have hprob := E.prob_le_exp_of_ind (fun ω => 2 * μ_2 < empAvg Z ω) (E.adm_smul c_sh hadm_prod)
    (fun _ => mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) fun ω hω => by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hm := mul_lt_mul_of_pos_left hω hN_pos
      unfold empAvg at hm
      field_simp [hN_pos.ne'] at hm
      rw [show c_sh * ∏ i, Real.exp (t * Z i ω) = Real.exp (t * ((∑ i, Z i ω) - 2 * (N : ℝ) * μ_2)) by
        dsimp [c_sh]; rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]; congr 1; ring]
      exact Real.one_le_exp (mul_nonneg ht_pos.le (by linarith))
  rw [E.exp_smul c_sh hadm_prod] at hprob
  have htail : E.prob (fun ω => 2 * μ_2 < empAvg Z ω) ≤ Real.exp (-((N : ℝ) * μ_2) / (3 * B)) := by
    have hstep := (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le).trans_eq
      (show c_sh * Real.exp ((N : ℝ) * (μ_2 / B)) = Real.exp (((N : ℝ) * μ_2 / B) * (1 - 2 * u)) by
        dsimp [c_sh, t]; rw [← Real.exp_add]; congr 1; ring)
    have hrate := mul_le_mul_of_nonneg_left (show 1 - 2 * u ≤ -(1 / 3 : ℝ) by
      linarith [two_thirds_lt_log_two]) (by positivity : 0 ≤ (N : ℝ) * μ_2 / B)
    exact hprob.trans (hstep.trans (Real.exp_le_exp.mpr (by
      linarith [show ((N : ℝ) * μ_2 / B) * (-(1 / 3 : ℝ)) = -((N : ℝ) * μ_2) / (3 * B) by ring])))
  refine ⟨htail, fun hN_ge => ?_⟩
  have hden : 0 < 3 * B := by positivity
  have hN_ge' : (3 * B / μ_2) * Real.log (1 / δ_data) ≤ (N : ℝ) := hN_ge
  have hm := mul_le_mul_of_nonneg_left hN_ge' (div_nonneg hμ_pos.le hden.le)
  have hlhs : (μ_2 / (3 * B)) * ((3 * B / μ_2) * Real.log (1 / δ_data)) = Real.log (1 / δ_data) := by
    field_simp [hμ_pos.ne', hden.ne']
  have hli : Real.log (1 / δ_data) = -Real.log δ_data := by rw [one_div, Real.log_inv]
  have hle_log : -((N : ℝ) * μ_2) / (3 * B) ≤ Real.log δ_data := by
    rw [hlhs, hli] at hm
    rw [show -((N : ℝ) * μ_2) / (3 * B) = -((μ_2 / (3 * B)) * (N : ℝ)) by ring]
    linarith
  have hexp_le : Real.exp (-((N : ℝ) * μ_2) / (3 * B)) ≤ δ_data :=
    (Real.exp_le_exp.mpr hle_log).trans_eq (Real.exp_log hδ0)
  have hcompl := E.prob_compl_ge (fun ω => empAvg Z ω ≤ 2 * μ_2)
  rw [show (fun ω => ¬ empAvg Z ω ≤ 2 * μ_2) = fun ω => 2 * μ_2 < empAvg Z ω by funext _; simp [not_le]] at hcompl
  linarith

/-! ## Section 4 — Part B: Closed Multi-Layer Pre-Activation Moment & Bulk-Tail Closure -/

/-- Layer-`ℓ` pre-activation `z_ℓ(x) = A_ℓ h_ℓ(x) + b_ℓ` matching `stageHiddenEval`. -/
def stagePreactEval (W : OrderKJetMotherWavelet) {m : ℕ → ℕ}
    (A_lay : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) (x : Fin (m 0) → ℝ) (ℓ : ℕ) : Fin (m (ℓ + 1)) → ℝ :=
  fun j => (A_lay ℓ *ᵥ stageHiddenEval W A_lay b_lay x ℓ) j + b_lay ℓ j

/-- Closed-form recursive upper bound on `E[‖z_ℓ(x)‖₂²]` from `R_{X,π}`, `Λ`, `B_b`, `L_σ`, `c_0`. -/
def closedPreactMomentBound (R_X_pi : ℝ) (Λ B_b : ℕ → ℝ) (m : ℕ → ℕ) (L_σ c_0 : ℝ) : ℕ → ℝ
  | 0 => 2 * (Λ 0) ^ 2 * R_X_pi ^ 2 + 2 * (B_b 0) ^ 2
  | ℓ + 1 => 2 * (Λ (ℓ + 1)) ^ 2 * (2 * L_σ ^ 2 *
      closedPreactMomentBound R_X_pi Λ B_b m L_σ c_0 ℓ + 2 * (m (ℓ + 1) : ℝ) * c_0 ^ 2) +
      2 * (B_b (ℓ + 1)) ^ 2
private lemma vecNormSq_affine_le {m_in m_out : ℕ}
    (A : Matrix (Fin m_out) (Fin m_in) ℝ) (b : Fin m_out → ℝ) (h : Fin m_in → ℝ) {Λ B_b : ℝ}
    (hΛ : ∀ u : Fin m_in → ℝ, vecNorm (A *ᵥ u) ≤ Λ * vecNorm u) (hb : vecNormSq b ≤ B_b ^ 2) :
    vecNormSq (fun j => (A *ᵥ h) j + b j) ≤ 2 * Λ ^ 2 * vecNormSq h + 2 * B_b ^ 2 := by
  have h1 : vecNormSq (fun j => (A *ᵥ h) j + b j) ≤ 2 * vecNormSq (A *ᵥ h) + 2 * vecNormSq b := by
    unfold vecNormSq; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((A *ᵥ h) j - b j)]
  have h2 : vecNormSq (A *ᵥ h) ≤ Λ ^ 2 * vecNormSq h := by
    have hp := pow_le_pow_left₀ (vecNorm_nn _) (hΛ h) 2
    rwa [vecNorm_sq, mul_pow, vecNorm_sq] at hp
  nlinarith [sq_nonneg Λ]

/-- Single-layer pre-activation squared-norm recursion using `|W.σ 0|` directly (pure `(M2)`). -/
lemma single_layer_preact_vecNormSq_bound (W : OrderKJetMotherWavelet) {m_in m_out : ℕ}
    (A : Matrix (Fin m_out) (Fin m_in) ℝ) (b : Fin m_out → ℝ) (z : Fin m_in → ℝ) {Λ B_b : ℝ}
    (hΛ : ∀ u : Fin m_in → ℝ, vecNorm (A *ᵥ u) ≤ Λ * vecNorm u)
    (hb : vecNormSq b ≤ B_b ^ 2) :
    vecNormSq (fun j => (A *ᵥ (fun i => W.σ (z i))) j + b j) ≤
      2 * Λ ^ 2 * (2 * W.L_σ ^ 2 * vecNormSq z + 2 * (m_in : ℝ) * |W.σ 0| ^ 2) + 2 * B_b ^ 2 := by
  have haff := vecNormSq_affine_le A b (fun i => W.σ (z i)) hΛ hb
  have hact : vecNormSq (fun i => W.σ (z i)) ≤ 2 * W.L_σ ^ 2 * vecNormSq z + 2 * (m_in : ℝ) * |W.σ 0| ^ 2 := by
    unfold vecNormSq
    have hle : ∑ i : Fin m_in, (W.σ (z i)) ^ 2 ≤
        ∑ i : Fin m_in, (2 * W.L_σ ^ 2 * (z i) ^ 2 + 2 * |W.σ 0| ^ 2) := Finset.sum_le_sum fun i _ => by
      have hl := W.hσ_lip (z i) 0
      rw [sub_zero] at hl
      have ht := abs_add_le (W.σ (z i) - W.σ 0) (W.σ 0)
      rw [sub_add_cancel] at ht
      have hp := pow_le_pow_left₀ (abs_nonneg _) (by linarith : |W.σ (z i)| ≤ W.L_σ * |z i| + |W.σ 0|) 2
      rw [sq_abs] at hp
      nlinarith [sq_nonneg (W.L_σ * |z i| - |W.σ 0|), sq_abs (z i)]
    refine hle.trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  nlinarith [sq_nonneg Λ]

/-- **Part B — Multi-Layer Closed-Form Pre-Activation Moment Bound** (`E[‖z_ℓ‖₂²] ≤ closedPreactMomentBound`). -/
theorem population_preact_second_moment_closed_bound {Ω : Type*} (E : LinearExpectation Ω)
    (W : OrderKJetMotherWavelet) {m : ℕ → ℕ} (L : ℕ)
    (A_lay : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) (X : Ω → Fin (m 0) → ℝ) {R_X_pi : ℝ} {Λ B_b : ℕ → ℝ}
    (hΛ : ∀ ℓ, ℓ ≤ L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_lay ℓ *ᵥ u) ≤ Λ ℓ * vecNorm u)
    (hb : ∀ ℓ, ℓ ≤ L → vecNormSq (b_lay ℓ) ≤ (B_b ℓ) ^ 2)
    (hadm_X : E.adm (fun ω => vecNormSq (X ω))) (hX_mom : E.exp (fun ω => vecNormSq (X ω)) ≤ R_X_pi ^ 2)
    (hadm_z : ∀ ℓ, ℓ ≤ L → E.adm (fun ω => vecNormSq (stagePreactEval W A_lay b_lay (X ω) ℓ))) :
    ∀ ℓ, ℓ ≤ L → E.exp (fun ω => vecNormSq (stagePreactEval W A_lay b_lay (X ω) ℓ)) ≤
      closedPreactMomentBound R_X_pi Λ B_b m W.L_σ |W.σ 0| ℓ := by
  intro ℓ; induction ℓ with
  | zero =>
    intro h0
    have hr := E.adm_add (E.adm_smul (2 * (Λ 0) ^ 2) hadm_X) (E.adm_const (2 * (B_b 0) ^ 2))
    have hm := E.exp_mono (hadm_z 0 h0) hr fun ω =>
      vecNormSq_affine_le (A_lay 0) (b_lay 0) (X ω) (hΛ 0 h0) (hb 0 h0)
    rw [E.exp_add (E.adm_smul _ hadm_X) (E.adm_const _), E.exp_smul _ hadm_X, E.exp_const] at hm
    dsimp [closedPreactMomentBound]; nlinarith [sq_nonneg (Λ 0)]
  | succ ℓ ih =>
    intro hℓ1; have hℓ : ℓ ≤ L := Nat.le_of_succ_le hℓ1
    set a : ℝ := 4 * (Λ (ℓ + 1)) ^ 2 * W.L_σ ^ 2
    set c : ℝ := 4 * (Λ (ℓ + 1)) ^ 2 * (m (ℓ + 1) : ℝ) * |W.σ 0| ^ 2 + 2 * (B_b (ℓ + 1)) ^ 2
    have hm := E.exp_mono (hadm_z (ℓ + 1) hℓ1) (E.adm_add (E.adm_smul a (hadm_z ℓ hℓ)) (E.adm_const c))
      fun ω => (single_layer_preact_vecNormSq_bound W (A_lay (ℓ + 1)) (b_lay (ℓ + 1))
        (stagePreactEval W A_lay b_lay (X ω) ℓ) (hΛ (ℓ + 1) hℓ1) (hb (ℓ + 1) hℓ1)).trans_eq
        (by dsimp [a, c]; ring)
    rw [E.exp_add (E.adm_smul _ (hadm_z ℓ hℓ)) (E.adm_const _), E.exp_smul _ (hadm_z ℓ hℓ), E.exp_const] at hm
    have hstep := mul_le_mul_of_nonneg_left (ih hℓ) (by dsimp [a]; positivity : 0 ≤ a)
    exact hm.trans ((add_le_add hstep (le_refl c)).trans_eq (by dsimp [a, c, closedPreactMomentBound]; ring))

/-- **Part B — Closed Bulk-Tail Moment Closure & `L^2`-Markov Bounds** (centered, single & all-layer). -/
theorem closed_population_bulk_tail_moment_bound {Ω : Type*} (E : LinearExpectation Ω)
    (W : OrderKJetMotherWavelet) {m : ℕ → ℕ} (L : ℕ)
    (A_lay : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) (X : Ω → Fin (m 0) → ℝ)
    {R_X_pi R_tail : ℝ} {Λ B_b : ℕ → ℝ} (z_2 : ℝ) (hR_tail : 0 < R_tail)
    (hΛ : ∀ ℓ, ℓ ≤ L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_lay ℓ *ᵥ u) ≤ Λ ℓ * vecNorm u)
    (hb : ∀ ℓ, ℓ ≤ L → vecNormSq (b_lay ℓ) ≤ (B_b ℓ) ^ 2)
    (hadm_X : E.adm (fun ω => vecNormSq (X ω))) (hX_mom : E.exp (fun ω => vecNormSq (X ω)) ≤ R_X_pi ^ 2)
    (hadm_z : ∀ ℓ, ℓ ≤ L → E.adm (fun ω => vecNormSq (stagePreactEval W A_lay b_lay (X ω) ℓ)))
    (hadm_zc : ∀ ℓ, ℓ ≤ L →
      E.adm (fun ω => vecNormSq (fun i => stagePreactEval W A_lay b_lay (X ω) ℓ i - z_2))) :
    (∀ ℓ, ℓ ≤ L → let M_ℓ := closedPreactMomentBound R_X_pi Λ B_b m W.L_σ |W.σ 0| ℓ
      E.exp (fun ω => vecNormSq (fun i => stagePreactEval W A_lay b_lay (X ω) ℓ i - z_2)) ≤
        2 * M_ℓ + 2 * (m (ℓ + 1) : ℝ) * z_2 ^ 2 ∧
      E.prob (fun ω => R_tail ≤ vecNorm (stagePreactEval W A_lay b_lay (X ω) ℓ)) ≤ M_ℓ / R_tail ^ 2) ∧
    E.prob (fun ω => ∃ ℓ ∈ Finset.range (L + 1), R_tail ≤ vecNorm (stagePreactEval W A_lay b_lay (X ω) ℓ)) ≤
      (∑ ℓ ∈ Finset.range (L + 1), closedPreactMomentBound R_X_pi Λ B_b m W.L_σ |W.σ 0| ℓ) / R_tail ^ 2 := by
  have hmom := population_preact_second_moment_closed_bound E W L A_lay b_lay X hΛ hb hadm_X hX_mom hadm_z
  refine ⟨fun ℓ hℓ => ⟨?_, ?_⟩, ?_⟩
  · have hr := E.adm_add (E.adm_smul 2 (hadm_z ℓ hℓ)) (E.adm_const (2 * (m (ℓ + 1) : ℝ) * z_2 ^ 2))
    have hm := E.exp_mono (hadm_zc ℓ hℓ) hr fun ω => by
      unfold vecNormSq
      have hle : ∑ i : Fin (m (ℓ + 1)), (stagePreactEval W A_lay b_lay (X ω) ℓ i - z_2) ^ 2 ≤
          ∑ i : Fin (m (ℓ + 1)), (2 * (stagePreactEval W A_lay b_lay (X ω) ℓ i) ^ 2 + 2 * z_2 ^ 2) :=
        Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (stagePreactEval W A_lay b_lay (X ω) ℓ i + z_2)]
      refine hle.trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    rw [E.exp_add (E.adm_smul 2 (hadm_z ℓ hℓ)) (E.adm_const _), E.exp_smul 2 (hadm_z ℓ hℓ),
      E.exp_const] at hm
    linarith [hmom ℓ hℓ]
  · exact (E.markov_of_imp (sq_pos_of_pos hR_tail) (hadm_z ℓ hℓ) (fun _ => vecNormSq_nn _)
      fun _ hge => (pow_le_pow_left₀ hR_tail.le hge 2).trans_eq (vecNorm_sq _)).trans
      (div_le_div_of_nonneg_right (hmom ℓ hℓ) (sq_nonneg R_tail))
  · obtain ⟨hs_adm, hs_eq⟩ := E.adm_exp_sum (Finset.range (L + 1))
      (fun ℓ ω => vecNormSq (stagePreactEval W A_lay b_lay (X ω) ℓ))
      fun ℓ hℓ => hadm_z ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))
    refine (E.markov_of_imp (sq_pos_of_pos hR_tail) hs_adm
      (fun _ => Finset.sum_nonneg fun _ _ => vecNormSq_nn _)
      fun _ ⟨_, hℓ, hge⟩ => ((pow_le_pow_left₀ hR_tail.le hge 2).trans_eq (vecNorm_sq _)).trans
        (Finset.single_le_sum (fun _ _ => vecNormSq_nn _) hℓ)).trans ?_
    rw [hs_eq]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun ℓ hℓ => hmom ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))) (sq_nonneg R_tail)

/-- **Part B — Closed Single-Layer `L^2`-Markov Bulk-Tail Corollary** (`0` unclosed `B_{z,ℓ,π}`). -/
theorem closed_population_l2_markov_bulk_tail {Ω : Type*} (E : LinearExpectation Ω)
    (W : OrderKJetMotherWavelet) {m : ℕ → ℕ} (L : ℕ)
    (A_lay : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) (X : Ω → Fin (m 0) → ℝ)
    {R_X_pi R_tail : ℝ} {Λ B_b : ℕ → ℝ} (hR_tail : 0 < R_tail)
    (hΛ : ∀ ℓ, ℓ ≤ L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_lay ℓ *ᵥ u) ≤ Λ ℓ * vecNorm u)
    (hb : ∀ ℓ, ℓ ≤ L → vecNormSq (b_lay ℓ) ≤ (B_b ℓ) ^ 2)
    (hadm_X : E.adm (fun ω => vecNormSq (X ω))) (hX_mom : E.exp (fun ω => vecNormSq (X ω)) ≤ R_X_pi ^ 2)
    (hadm_z : ∀ ℓ, ℓ ≤ L → E.adm (fun ω => vecNormSq (stagePreactEval W A_lay b_lay (X ω) ℓ))) :
    ∀ ℓ, ℓ ≤ L → E.prob (fun ω => R_tail ≤ vecNorm (stagePreactEval W A_lay b_lay (X ω) ℓ)) ≤
      closedPreactMomentBound R_X_pi Λ B_b m W.L_σ |W.σ 0| ℓ / R_tail ^ 2 := fun ℓ hℓ =>
  (E.markov_of_imp (sq_pos_of_pos hR_tail) (hadm_z ℓ hℓ) (fun _ => vecNormSq_nn _)
    fun _ hge => (pow_le_pow_left₀ hR_tail.le hge 2).trans_eq (vecNorm_sq _)).trans
    (div_le_div_of_nonneg_right
      (population_preact_second_moment_closed_bound E W L A_lay b_lay X hΛ hb hadm_X hX_mom hadm_z ℓ hℓ)
      (sq_nonneg R_tail))

end
end Paper.Library.CoherentFitting.RatchetEnclosure.PopulationMomentClosure
