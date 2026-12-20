module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame

/-!
# BareRandomInit.Core: Rademacher Khintchine Fourth Moment & Signed Cone Hit
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.KhintchineConeGram

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le dotProduct_le_vecNorm_mul)
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Linear Khintchine `L⁴` & Single/Multi-Row Universal Cone-Hit (`≥ 1 / 24`) -/

lemma sum_pull_four {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (c : ι → ι → ι → ι → ℝ) (g : Ω → ι → ι → ι → ι → ℝ) :
    (∑ ω : Ω, ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, c i j k l * g ω i j k l) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, c i j k l * ∑ ω : Ω, g ω i j k l := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum]

lemma radSign_not (b : Bool) : radSign (!b) = -radSign b := by cases b <;> norm_num [radSign]

lemma sum_radSign_prod_four {p : ℕ} (i j k l : Fin p)
    (hi : i ≠ j ∧ i ≠ k ∧ i ≠ l) :
    (∑ ω : RadVec p, radSign (ω i) * radSign (ω j) * radSign (ω k) * radSign (ω l)) = 0 := by
  obtain ⟨hij, hik, hil⟩ := hi
  let fl : RadVec p → RadVec p := fun ω => Function.update ω i (!ω i)
  have hbij := Fintype.sum_bijective fl
    (Function.Involutive.bijective (fun ω => by ext r; by_cases h : r = i <;> simp [fl, Function.update, h]))
    (fun ω => radSign (fl ω i) * radSign (fl ω j) * radSign (fl ω k) * radSign (fl ω l))
    (fun ω => radSign (ω i) * radSign (ω j) * radSign (ω k) * radSign (ω l)) (fun _ => rfl)
  have hneg : ∀ ω : RadVec p, radSign (fl ω i) * radSign (fl ω j) * radSign (fl ω k) * radSign (fl ω l) =
      -(radSign (ω i) * radSign (ω j) * radSign (ω k) * radSign (ω l)) := fun ω => by
    simp only [fl, Function.update_self, Function.update_of_ne (Ne.symm hij),
      Function.update_of_ne (Ne.symm hik), Function.update_of_ne (Ne.symm hil), radSign_not]; ring
  simp_rw [hneg, Finset.sum_neg_distrib] at hbij; linarith

lemma radVec_second_moment_dot {p : ℕ} (a : Fin p → ℝ) :
    unifExpect (fun ω : RadVec p => (∑ j : Fin p, radSign (ω j) * a j) ^ 2) = vecNormSq a := by
  have hN : (0 : ℝ) < (Fintype.card (RadVec p) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold unifExpect vecNormSq
  have hexp : ∀ ω : RadVec p, (∑ j : Fin p, radSign (ω j) * a j) ^ 2 =
      ∑ j : Fin p, ∑ k : Fin p, (a j * a k) * (radSign (ω j) * radSign (ω k)) := fun ω => by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hexp]
  have hp2 : (∑ ω : RadVec p, ∑ j : Fin p, ∑ k : Fin p,
      (a j * a k) * (radSign (ω j) * radSign (ω k))) =
      ∑ j : Fin p, ∑ k : Fin p, (a j * a k) * ∑ ω : RadVec p, (radSign (ω j) * radSign (ω k)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
  rw [hp2]
  have hpair : ∀ j k : Fin p,
      (∑ ω : RadVec p, radSign (ω j) * radSign (ω k)) =
        if j = k then (Fintype.card (RadVec p) : ℝ) else 0 := fun j k => by
    by_cases hjk : j = k
    · subst hjk; simp [← sq, radSign_sq]
    · simp only [hjk, ↓reduceIte]
      let fl : RadVec p → RadVec p := fun ω => Function.update ω j (!ω j)
      have hbij := Fintype.sum_bijective fl
        (Function.Involutive.bijective (fun ω => by ext r; by_cases h : r = j <;> simp [fl, Function.update, h]))
        (fun ω => radSign (fl ω j) * radSign (fl ω k)) (fun ω => radSign (ω j) * radSign (ω k)) (fun _ => rfl)
      have hneg : ∀ ω : RadVec p, radSign (fl ω j) * radSign (fl ω k) = -(radSign (ω j) * radSign (ω k)) := fun ω => by
        simp only [fl, Function.update_self, Function.update_of_ne (Ne.symm hjk), radSign_not]; ring
      simp_rw [hneg, Finset.sum_neg_distrib] at hbij; linarith
  simp only [hpair, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_mul, mul_div_cancel_right₀ _ hN.ne']
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Rademacher Khintchine `L⁴` Inequality**:
`𝔼[(∑_j ε_j a_j)⁴] ≤ 3 (‖a‖₂²)² = 3 (𝔼[(∑_j ε_j a_j)²])²`. -/
theorem radVec_khintchine_fourth_moment_le {p : ℕ} (a : Fin p → ℝ) :
    unifExpect (fun ω : RadVec p => (∑ j : Fin p, radSign (ω j) * a j) ^ 4) ≤
      3 * (vecNormSq a) ^ 2 := by
  have hN : (0 : ℝ) < (Fintype.card (RadVec p) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold unifExpect; rw [div_le_iff₀ hN]
  have hexp4 : ∀ ω : RadVec p, (∑ j : Fin p, radSign (ω j) * a j) ^ 4 =
      ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin p, ∑ l : Fin p,
        (a i * a j * a k * a l) *
          (radSign (ω i) * radSign (ω j) * radSign (ω k) * radSign (ω l)) := fun ω => by
    have h2 : (∑ j : Fin p, radSign (ω j) * a j) ^ 2 =
        ∑ i : Fin p, ∑ j : Fin p, (radSign (ω i) * a i) * (radSign (ω j) * a j) := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [show (∑ j : Fin p, radSign (ω j) * a j) ^ 4 =
      ((∑ j : Fin p, radSign (ω j) * a j) ^ 2) * ((∑ j : Fin p, radSign (ω j) * a j) ^ 2) by ring,
      h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hexp4]; rw [sum_pull_four]
  have h4one : ∀ ω : RadVec p, ∀ u v : Fin p,
      radSign (ω u) * radSign (ω u) * radSign (ω v) * radSign (ω v) = 1 := fun ω u v => by
    have hu := radSign_sq (ω u); have hv := radSign_sq (ω v); nlinarith
  have hterm : ∀ i j k l : Fin p,
      (a i * a j * a k * a l) *
        (∑ ω : RadVec p, radSign (ω i) * radSign (ω j) * radSign (ω k) * radSign (ω l)) ≤
      ((if i = j ∧ k = l then (a i) ^ 2 * (a k) ^ 2 else 0) +
       (if i = k ∧ j = l then (a i) ^ 2 * (a j) ^ 2 else 0) +
       (if i = l ∧ j = k then (a i) ^ 2 * (a j) ^ 2 else 0)) *
        (Fintype.card (RadVec p) : ℝ) := fun i j k l => by
    by_cases hij : i = j
    · subst hij
      by_cases hkl : i = k
      · subst hkl
        by_cases hil : i = l
        · subst hil
          have hs : (∑ ω : RadVec p, radSign (ω i) * radSign (ω i) * radSign (ω i) * radSign (ω i)) =
              (Fintype.card (RadVec p) : ℝ) := by simp [h4one _ i i]
          rw [hs]; simp; nlinarith [sq_nonneg ((a i) ^ 2)]
        · have hs0 : (∑ ω : RadVec p, radSign (ω i) * radSign (ω i) * radSign (ω i) * radSign (ω l)) = 0 :=
            (Finset.sum_congr rfl fun _ _ => by ring).trans (sum_radSign_prod_four l i i i ⟨Ne.symm hil, Ne.symm hil, Ne.symm hil⟩)
          rw [hs0]; simp [hil]
      · by_cases hkl2 : k = l
        · subst hkl2
          have hs : (∑ ω : RadVec p, radSign (ω i) * radSign (ω i) * radSign (ω k) * radSign (ω k)) =
              (Fintype.card (RadVec p) : ℝ) := by simp [h4one _ i k]
          rw [hs]; simp [hkl]; nlinarith
        · have hs0 : (∑ ω : RadVec p, radSign (ω i) * radSign (ω i) * radSign (ω k) * radSign (ω l)) = 0 :=
            (Finset.sum_congr rfl fun _ _ => by ring).trans (sum_radSign_prod_four k i i l ⟨Ne.symm hkl, Ne.symm hkl, hkl2⟩)
          rw [hs0]; simp [hkl, hkl2]
    · by_cases hik : i = k
      · subst hik
        by_cases hjl : j = l
        · subst hjl
          have hs : (∑ ω : RadVec p, radSign (ω i) * radSign (ω j) * radSign (ω i) * radSign (ω j)) =
              (Fintype.card (RadVec p) : ℝ) := by
            simp [show ∀ ω : RadVec p, radSign (ω i) * radSign (ω j) * radSign (ω i) * radSign (ω j) = 1 from
              fun ω => by linear_combination h4one ω i j]
          rw [hs]; simp [hij]; nlinarith
        · have hs0 : (∑ ω : RadVec p, radSign (ω i) * radSign (ω j) * radSign (ω i) * radSign (ω l)) = 0 :=
            (Finset.sum_congr rfl fun _ _ => by ring).trans (sum_radSign_prod_four j i i l ⟨Ne.symm hij, Ne.symm hij, hjl⟩)
          rw [hs0]; simp [hij, Ne.symm hij, hjl]
      · by_cases hil : i = l
        · subst hil
          by_cases hjk : j = k
          · subst hjk
            have hs : (∑ ω : RadVec p, radSign (ω i) * radSign (ω j) * radSign (ω j) * radSign (ω i)) =
                (Fintype.card (RadVec p) : ℝ) := by
              simp [show ∀ ω : RadVec p, radSign (ω i) * radSign (ω j) * radSign (ω j) * radSign (ω i) = 1 from
                fun ω => by linear_combination h4one ω i j]
            rw [hs]; simp [hij]; nlinarith
          · have hs0 : (∑ ω : RadVec p, radSign (ω i) * radSign (ω j) * radSign (ω k) * radSign (ω i)) = 0 :=
              (Finset.sum_congr rfl fun _ _ => by ring).trans (sum_radSign_prod_four j i k i ⟨Ne.symm hij, hjk, Ne.symm hij⟩)
            rw [hs0]; simp [hij, hik, hjk]
        · rw [sum_radSign_prod_four i j k l ⟨hij, hik, hil⟩]; simp [hij, hik, hil]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm i j k l).trans_eq ?_
  simp_rw [← Finset.sum_mul]; congr 1; simp only [Finset.sum_add_distrib, ite_and]
  have hvn2 : (vecNormSq a) ^ 2 = ∑ x : Fin p, ∑ y : Fin p, (a x) ^ 2 * (a y) ^ 2 := by
    unfold vecNormSq; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  have h1 : (∑ x : Fin p, ∑ x_1 : Fin p, ∑ x_2 : Fin p, ∑ x_3 : Fin p,
      if x = x_1 then if x_2 = x_3 then (a x) ^ 2 * (a x_2) ^ 2 else 0 else 0) = (vecNormSq a) ^ 2 := by rw [hvn2]; simp
  have h2 : (∑ x : Fin p, ∑ x_1 : Fin p, ∑ x_2 : Fin p, ∑ x_3 : Fin p,
      if x = x_2 then if x_1 = x_3 then (a x) ^ 2 * (a x_1) ^ 2 else 0 else 0) = (vecNormSq a) ^ 2 := by rw [hvn2]; simp
  have h3 : (∑ x : Fin p, ∑ x_1 : Fin p, ∑ x_2 : Fin p, ∑ x_3 : Fin p,
      if x = x_3 then if x_1 = x_2 then (a x) ^ 2 * (a x_1) ^ 2 else 0 else 0) = (vecNormSq a) ^ 2 := by rw [hvn2]; simp
  rw [h1, h2, h3]; ring

/-- **Universal Single-Neuron Signed Rademacher Cone-Hit Probability (`≥ 1 / 24`)**:
For every nonzero `u ∈ ℝ^p` (`σ > 0`), a single scaled Rademacher row `w = radRow σ ω` satisfies
`ℙ[⟨w, u⟩ ≥ (σ / √(2 p)) ‖u‖₂] ≥ 1 / 24`. -/
theorem radRow_signed_cone_hit_ge_inv_24 {p : ℕ} (hp : 0 < p) {σ : ℝ} (hσ : 0 < σ)
    (u : Fin p → ℝ) (hu : 0 < vecNormSq u) :
    (1 / 24 : ℝ) ≤ unifProb (fun ω : RadVec p =>
      (σ / Real.sqrt (2 * (p : ℝ))) * vecNorm u ≤ radRow σ ω ⬝ᵥ u) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  let a : Fin p → ℝ := fun j => (σ / Real.sqrt (p : ℝ)) * u j
  have ha_sq : vecNormSq a = (σ ^ 2 / (p : ℝ)) * vecNormSq u := by
    unfold vecNormSq a; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [mul_pow, div_pow, Real.sq_sqrt hp_pos.le]
  have ha_pos : 0 < vecNormSq a := by rw [ha_sq]; positivity
  let Z : RadVec p → ℝ := fun ω => (∑ j : Fin p, radSign (ω j) * a j) ^ 2
  have hdot : ∀ ω : RadVec p, radRow σ ω ⬝ᵥ u = ∑ j : Fin p, radSign (ω j) * a j := fun _ => by
    simp only [dotProduct, radRow, a]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hpz := unifProb_paley_zygmund_half Z ha_pos (by norm_num : (0 : ℝ) < 3)
    (fun _ => sq_nonneg _) (radVec_second_moment_dot a)
    (by simpa [Z, ← pow_mul] using radVec_khintchine_fourth_moment_le a)
  set thr : ℝ := (σ / Real.sqrt (2 * (p : ℝ))) * vecNorm u
  have hthr_nn : 0 ≤ thr := mul_nonneg (div_nonneg hσ.le (Real.sqrt_nonneg _)) (vecNorm_nonneg u)
  have hthr_sq : thr ^ 2 = vecNormSq a / 2 := by
    dsimp [thr]; rw [mul_pow, sq_vecNorm, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * (p : ℝ)), ha_sq]; ring
  let P_pos : RadVec p → Prop := fun ω => thr ≤ radRow σ ω ⬝ᵥ u
  let P_neg : RadVec p → Prop := fun ω => thr ≤ -(radRow σ ω ⬝ᵥ u)
  have hfl : ∀ ω : RadVec p, radRow σ (fun j => !ω j) ⬝ᵥ u = -(radRow σ ω ⬝ᵥ u) := fun ω => by
    simp only [dotProduct, radRow, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by cases ω j <;> norm_num [radSign]
  have hsym : unifProb P_neg = unifProb P_pos := by
    rw [unifProb_eq_card_filter, unifProb_eq_card_filter]; congr 2
    refine Finset.card_bij (fun ω _ => fun j => !ω j)
      (fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp [P_pos]; rw [hfl]; exact (Finset.mem_filter.mp hω).2⟩)
      (fun ω₁ _ ω₂ _ h => by ext j; simpa using congrFun h j)
      (fun ω hω => ⟨fun j => !ω j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp [P_neg]; rw [hfl, neg_neg]; exact (Finset.mem_filter.mp hω).2⟩, by ext j; simp⟩)
  have hcov : ∀ ω : RadVec p, vecNormSq a / 2 ≤ Z ω → P_pos ω ∨ P_neg ω := fun ω hZ => by
    rw [← hthr_sq] at hZ; dsimp [Z] at hZ; rw [← hdot ω] at hZ
    have habs : thr ≤ |radRow σ ω ⬝ᵥ u| := by have := sq_le_sq.mp hZ; rwa [abs_of_nonneg hthr_nn] at this
    exact le_abs.mp habs
  have h12 : (1 / 12 : ℝ) ≤ unifProb P_pos + unifProb P_neg :=
    (show (1 / 12 : ℝ) = 1 / (4 * (3 : ℝ)) by norm_num).le.trans
      (hpz.trans ((unifProb_mono hcov).trans (unifProb_or_le P_pos P_neg)))
  rw [hsym] at h12; linarith

/-- **Multi-Row Independent Cone-Hit Probability (`exp(- m / 24)` Miss Tail & `1 - δ` Hit)**:
Across `m` independent Rademacher rows `W_0 = radMatrix m p σ ω`, missing the signed cone
`⟨w_i, u⟩ ≥ (σ / √(2 p)) ‖u‖₂` on all `m` rows has probability `≤ exp (- (m : ℝ) / 24)`,
guaranteeing hit probability `≥ 1 - δ` whenever `24 * log (1 / δ) ≤ m` (`0 < δ < 1`). -/
theorem radMatrix_exists_cone_hit_prob {m p : ℕ} (hp : 0 < p) {σ δ : ℝ}
    (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (u : Fin p → ℝ) (hu : 0 < vecNormSq u) :
    let Hit : (Fin m → RadVec p) → Prop := fun ω =>
      ∃ i : Fin m, (σ / Real.sqrt (2 * (p : ℝ))) * vecNorm u ≤ (radMatrix m p σ ω *ᵥ u) i
    unifProb (fun ω => ¬ Hit ω) ≤ Real.exp (-((m : ℝ) / 24)) ∧
      (24 * Real.log (1 / δ) ≤ (m : ℝ) → 1 - δ ≤ unifProb Hit) := by
  classical
  have _ := hδ1
  intro Hit
  set thr : ℝ := (σ / Real.sqrt (2 * (p : ℝ))) * vecNorm u
  let RowHit : RadVec p → Prop := fun w => thr ≤ radRow σ w ⬝ᵥ u
  let MissAll : (Fin m → RadVec p) → Prop := fun ω => ¬ Hit ω
  have hmiss_card : ((Finset.univ.filter MissAll).card : ℝ) =
      ((Finset.univ.filter (fun w : RadVec p => ¬ RowHit w)).card : ℝ) ^ m := by
    have heq : Finset.univ.filter MissAll =
        Fintype.piFinset (fun _ : Fin m => Finset.univ.filter (fun w : RadVec p => ¬ RowHit w)) := by
      ext ω; simp [MissAll, Hit, RowHit, thr, radMatrix, Matrix.mulVec, dotProduct]
    rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast rfl
  have hmiss_prob : unifProb MissAll = (unifProb (fun w : RadVec p => ¬ RowHit w)) ^ m := by
    rw [unifProb_eq_card_filter, unifProb_eq_card_filter, hmiss_card,
      show (Fintype.card (Fin m → RadVec p) : ℝ) = (Fintype.card (RadVec p) : ℝ) ^ m by simp, ← div_pow]
  have hrow_miss : unifProb (fun w : RadVec p => ¬ RowHit w) ≤ Real.exp (-(1 / 24 : ℝ)) := by
    rw [unifProb_compl]
    linarith [radRow_signed_cone_hit_ge_inv_24 hp hσ u hu, Real.add_one_le_exp (-(1 / 24 : ℝ))]
  have hmiss_ub : unifProb MissAll ≤ Real.exp (-((m : ℝ) / 24)) := by
    rw [hmiss_prob]
    refine (pow_le_pow_left₀ (unifProb_nonneg _) hrow_miss m).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  refine ⟨hmiss_ub, fun hm_δ => ?_⟩
  have hexp_δ : Real.exp (-((m : ℝ) / 24)) ≤ δ :=
    (Real.exp_le_exp.mpr (by linarith : -((m : ℝ) / 24) ≤ -Real.log (1 / δ))).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (div_pos one_pos hδ0), one_div, inv_inv])
  have hcompl := unifProb_compl Hit; change unifProb MissAll = _ at hcompl; linarith

end
end Paper.Library.CoherentFitting.RandomEnsemble.KhintchineConeGram
