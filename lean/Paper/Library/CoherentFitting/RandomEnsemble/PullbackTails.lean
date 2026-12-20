module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.ElementaryExpBounds
public import Paper.Library.CoherentFitting.RandomEnsemble.KhintchineConeGram
public import Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle

/-!
# `Paper.Library.CoherentFitting.RandomEnsemble.PullbackTails` — `P_⊥`, Gershgorin & Rademacher Tails

Pure-Mathlib (`v4.35.0`), limit-free `$t = 0$` primitives: zero-mean projection `meanZeroProj`,
finite product conditioning, single-row Rademacher tails, Khintchine `L⁴` lower-tail Chernoff
bound (`radMatrix_transpose_mulVec_normSq_lower_tail_le`), and Gershgorin `.PosDef` transfer.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg
  sq_vecNorm vecNorm_smul vecNorm_add_le vecNorm_sub_le dotProduct_le_vecNorm_mul)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
open Paper.Library.CoherentFitting.RandomEnsemble.KhintchineConeGram
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (quadForm RelLower posDef_of_quad_pos
  relLower_det_transfer isHermitian_of_transpose_eq dot_self_eq_zero_iff)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Static Linear Mean-Centering Operator `meanZeroProj` (`P_⊥`) -/

/-- Static linear zero-mean projection `P_⊥ v := v - ((1 / m) ∑_j v_j) 1_m`. -/
def meanZeroProj {m : ℕ} (v : Fin m → ℝ) : Fin m → ℝ :=
  fun i => v i - (∑ j : Fin m, v j) / (m : ℝ)

lemma meanZeroProj_const {m : ℕ} (c : ℝ) : meanZeroProj (fun _ : Fin m => c) = 0 := by
  by_cases hm : m = 0
  · subst hm; ext i; exact Fin.elim0 i
  · ext i; simp only [meanZeroProj, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Pi.zero_apply]
    rw [mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr hm), sub_self]

lemma meanZeroProj_zero {m : ℕ} : meanZeroProj (0 : Fin m → ℝ) = 0 := by ext i; simp [meanZeroProj]

lemma meanZeroProj_add {m : ℕ} (u v : Fin m → ℝ) :
    meanZeroProj (u + v) = meanZeroProj u + meanZeroProj v := by
  ext i; simp only [meanZeroProj, Pi.add_apply, Finset.sum_add_distrib, add_div]; ring

lemma meanZeroProj_sub {m : ℕ} (u v : Fin m → ℝ) :
    meanZeroProj (u - v) = meanZeroProj u - meanZeroProj v := by
  ext i; simp only [meanZeroProj, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]; ring

lemma meanZeroProj_neg {m : ℕ} (v : Fin m → ℝ) : meanZeroProj (-v) = -meanZeroProj v := by
  ext i; simp only [meanZeroProj, Pi.neg_apply, Finset.sum_neg_distrib, neg_div]; ring

lemma meanZeroProj_smul {m : ℕ} (c : ℝ) (v : Fin m → ℝ) :
    meanZeroProj (c • v) = c • meanZeroProj v := by
  ext i; simp only [meanZeroProj, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]; ring

lemma meanZeroProj_sum_eq_zero {m : ℕ} (v : Fin m → ℝ) : ∑ i : Fin m, meanZeroProj v i = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [meanZeroProj, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm : (m : ℝ) ≠ 0), sub_self]

lemma meanZeroProj_idem {m : ℕ} (v : Fin m → ℝ) :
    meanZeroProj (meanZeroProj v) = meanZeroProj v := by
  ext i; change meanZeroProj v i - (∑ j : Fin m, meanZeroProj v j) / (m : ℝ) = meanZeroProj v i
  rw [meanZeroProj_sum_eq_zero v, zero_div, sub_zero]

lemma meanZeroProj_selfAdjoint {m : ℕ} (u v : Fin m → ℝ) :
    meanZeroProj u ⬝ᵥ v = u ⬝ᵥ meanZeroProj v := by
  by_cases hm : m = 0
  · subst hm; simp [dotProduct]
  · simp only [dotProduct, meanZeroProj, sub_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]; ring

lemma meanZeroProj_dot_both {m : ℕ} (u v : Fin m → ℝ) :
    meanZeroProj u ⬝ᵥ v = meanZeroProj u ⬝ᵥ meanZeroProj v :=
  (by rw [meanZeroProj_idem] : meanZeroProj u ⬝ᵥ v = meanZeroProj (meanZeroProj u) ⬝ᵥ v).trans
    (meanZeroProj_selfAdjoint _ _)

lemma meanZeroProj_dot_const {m : ℕ} (v : Fin m → ℝ) (c : ℝ) :
    meanZeroProj v ⬝ᵥ (fun _ => c) = 0 := by
  rw [meanZeroProj_selfAdjoint, meanZeroProj_const, dotProduct_zero]

theorem meanZeroProj_dot_meanZeroProj_eq {m : ℕ} (u v : Fin m → ℝ) :
    meanZeroProj u ⬝ᵥ meanZeroProj v =
      u ⬝ᵥ v - (∑ i : Fin m, u i) * (∑ j : Fin m, v j) / (m : ℝ) := by
  by_cases hm : m = 0
  · subst hm; simp [dotProduct]
  · rw [← meanZeroProj_dot_both, meanZeroProj_selfAdjoint]
    simp only [dotProduct, meanZeroProj, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring

theorem vecNormSq_meanZeroProj_eq {m : ℕ} (v : Fin m → ℝ) :
    vecNormSq (meanZeroProj v) = vecNormSq v - (∑ i : Fin m, v i) ^ 2 / (m : ℝ) := by
  by_cases hm : m = 0
  · subst hm; simp [vecNormSq]
  · set S : ℝ := ∑ i : Fin m, v i
    unfold vecNormSq meanZeroProj
    change ∑ i : Fin m, (v i - S / (m : ℝ)) ^ 2 = (∑ i : Fin m, (v i) ^ 2) - S ^ 2 / (m : ℝ)
    simp_rw [show ∀ i : Fin m, (v i - S / (m : ℝ)) ^ 2 =
        (v i) ^ 2 - 2 * (S / (m : ℝ)) * v i + (S / (m : ℝ)) ^ 2 from fun _ => by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(Nat.cast_ne_zero.mpr hm : (m : ℝ) ≠ 0)]; ring

lemma vecNormSq_meanZeroProj_le {m : ℕ} (v : Fin m → ℝ) :
    vecNormSq (meanZeroProj v) ≤ vecNormSq v := by
  rw [vecNormSq_meanZeroProj_eq]; exact sub_le_self _ (div_nonneg (sq_nonneg _) (Nat.cast_nonneg m))

lemma vecNorm_meanZeroProj_le {m : ℕ} (v : Fin m → ℝ) :
    vecNorm (meanZeroProj v) ≤ vecNorm v :=
  Real.sqrt_le_sqrt (vecNormSq_meanZeroProj_le v)

/-! ## Section 2 — Finite Rademacher Conditioning & Exponential Tail Primitives -/

lemma abs_dot_le_vecNorm_mul {m : ℕ} (x y : Fin m → ℝ) :
    |x ⬝ᵥ y| ≤ vecNorm x * vecNorm y := by
  refine abs_le.mpr ⟨?_, dotProduct_le_vecNorm_mul x y⟩
  have hn := dotProduct_le_vecNorm_mul (-x) y
  have hvn : vecNorm (-x) = vecNorm x := by unfold vecNorm vecNormSq; simp
  rw [neg_dotProduct, hvn] at hn; linarith

lemma unifProb_equiv_prod_cond_le {Ω Α Β : Type*} [Fintype Ω] [Fintype Α] [Fintype Β]
    [Nonempty Α] [Nonempty Β] (eqv : Ω ≃ Α × Β) (P : Β → Prop) (Q : Α → Β → Prop)
    {bound : ℝ} (hbd_nn : 0 ≤ bound)
    (hcond : ∀ b : Β, P b → unifProb (fun a : Α => Q a b) ≤ bound) :
    unifProb (fun ω : Ω => P (eqv ω).2 ∧ Q (eqv ω).1 (eqv ω).2) ≤ bound := by
  classical
  have : Nonempty Ω := ⟨eqv.symm (Classical.arbitrary Α, Classical.arbitrary Β)⟩
  rw [unifProb_eq_card_filter]
  have hA_pos : (0 : ℝ) < (Fintype.card Α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hbij : (Finset.univ.filter (fun ω : Ω => P (eqv ω).2 ∧ Q (eqv ω).1 (eqv ω).2)).card =
      (Finset.univ.filter (fun p : Α × Β => P p.2 ∧ Q p.1 p.2)).card :=
    Finset.card_bij (fun ω _ => eqv ω)
      (fun ω hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩)
      (fun _ _ _ _ h => eqv.injective h)
      (fun p hp => ⟨eqv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hp).2⟩, eqv.apply_symm_apply p⟩)
  have hsum_le : ((Finset.univ.filter (fun p : Α × Β => P p.2 ∧ Q p.1 p.2)).card : ℝ) ≤
      (Fintype.card Β : ℝ) * ((Fintype.card Α : ℝ) * bound) := by
    have hsum_nat : (Finset.univ.filter (fun p : Α × Β => P p.2 ∧ Q p.1 p.2)).card =
        ∑ b : Β, if P b then (Finset.univ.filter (fun a : Α => Q a b)).card else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : P b
      · simp only [hb, true_and, ↓reduceIte]; exact (Finset.card_filter _ _).symm
      · simp only [hb, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hsum_nat]; push_cast
    refine (Finset.sum_le_sum fun b _ => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    split_ifs with hb
    · have hc := hcond b hb
      rw [unifProb_eq_card_filter, div_le_iff₀ hA_pos] at hc
      exact (by simpa using hc.trans_eq (mul_comm _ _))
    · simpa using mul_nonneg hA_pos.le hbd_nn
  rw [hbij, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),
    show (Fintype.card Ω : ℝ) = (Fintype.card Α : ℝ) * (Fintype.card Β : ℝ) by
      exact_mod_cast (Fintype.card_congr eqv).trans (Fintype.card_prod Α Β)]
  exact hsum_le.trans_eq (by ring)

lemma unifExpect_pi_prod {m : ℕ} {Α : Type*} [Fintype Α] [Nonempty Α] (f : Α → ℝ) :
    unifExpect (fun ω : Fin m → Α => ∏ i : Fin m, f (ω i)) = (unifExpect f) ^ m := by
  unfold unifExpect
  have hprod : (∑ ω : Fin m → Α, ∏ i : Fin m, f (ω i)) = (∑ a : Α, f a) ^ m := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (f := fun (_ : Fin m) (a : Α) => f a)).symm
  rw [hprod, show (Fintype.card (Fin m → Α) : ℝ) = (Fintype.card Α : ℝ) ^ m by simp, ← div_pow]

lemma unifProb_exists_fin_mul_le {Ω : Type*} [Fintype Ω] {r : ℕ}
    (P : Fin r → Ω → Prop) {c : ℝ} (hP : ∀ a : Fin r, unifProb (P a) ≤ c) :
    unifProb (fun ω => ∃ a : Fin r, P a ω) ≤ (r : ℝ) * c :=
  (unifProb_exists_fin_le P).trans
    ((Finset.sum_le_sum fun a _ => hP a).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))

lemma unifProb_exists_pair_mul_le {Ω : Type*} [Fintype Ω] {r : ℕ}
    (P : Fin r → Fin r → Ω → Prop) {c : ℝ} (hP : ∀ a b : Fin r, unifProb (P a b) ≤ c) :
    unifProb (fun ω => ∃ a b : Fin r, P a b ω) ≤ (r : ℝ) ^ 2 * c :=
  (unifProb_exists_fin_mul_le (fun a ω => ∃ b : Fin r, P a b ω)
    fun a => unifProb_exists_fin_mul_le (P a) (hP a)).trans_eq (by ring)

lemma unifProb_or6_le {Ω : Type*} [Fintype Ω] (A B C D E F : Ω → Prop) :
    unifProb (fun ω => A ω ∨ B ω ∨ C ω ∨ D ω ∨ E ω ∨ F ω) ≤
      unifProb A + unifProb B + unifProb C + unifProb D + unifProb E + unifProb F := by
  linarith [unifProb_or_le A (fun ω => B ω ∨ C ω ∨ D ω ∨ E ω ∨ F ω), unifProb_or_le B
      (fun ω => C ω ∨ D ω ∨ E ω ∨ F ω), unifProb_or_le C (fun ω => D ω ∨ E ω ∨ F ω),
    unifProb_or_le D (fun ω => E ω ∨ F ω), unifProb_or_le E F]

lemma unifProb_or7_le {Ω : Type*} [Fintype Ω] (A B C D E F G : Ω → Prop) :
    unifProb (fun ω => A ω ∨ B ω ∨ C ω ∨ D ω ∨ E ω ∨ F ω ∨ G ω) ≤
      unifProb A + unifProb B + unifProb C + unifProb D +
        unifProb E + unifProb F + unifProb G := by
  linarith [unifProb_or_le A (fun ω => B ω ∨ C ω ∨ D ω ∨ E ω ∨ F ω ∨ G ω),
    unifProb_or6_le B C D E F G]

/-- Two-sided sub-Gaussian tail for a single scaled Rademacher row `radRow σ w ⬝ᵥ v`. -/
theorem radRow_dot_tail_le {p : ℕ} (hp : 0 < p) {σ B τ : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (hτ : 0 ≤ τ) (v : Fin p → ℝ) (hv : vecNormSq v ≤ B) :
    unifProb (fun w : RadVec p => τ ≤ |radRow σ w ⬝ᵥ v|) ≤
      2 * Real.exp (-((p : ℝ) * τ ^ 2 / (2 * σ ^ 2 * B))) := by
  classical
  let eqv : RadVec p ≃ (Fin 1 → RadVec p) × Unit :=
    { toFun := fun w => (fun _ => w, ()), invFun := fun q => q.1 0,
      left_inv := fun _ => rfl, right_inv := fun ⟨_, ()⟩ => by ext i; fin_cases i; rfl }
  have htail := radMatrix_bilinear_tail_le hp hσ hB hτ (fun _ : Fin 1 => (1 : ℝ)) v
    (by simpa [vecNormSq] using hv)
  simp_rw [show ∀ ω : Fin 1 → RadVec p, (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ
      (radMatrix 1 p σ ω *ᵥ v) = radRow σ (ω 0) ⬝ᵥ v
    from fun ω => by simp [dotProduct, Matrix.mulVec, radMatrix]] at htail
  exact (unifProb_mono fun w hw => ⟨trivial, hw⟩).trans (unifProb_equiv_prod_cond_le eqv
    (fun _ => True) (fun ω _ => τ ≤ |radRow σ (ω 0) ⬝ᵥ v|) (by positivity) (fun _ _ => htail))

lemma radRow_sum_tail_le {m : ℕ} (hm : 0 < m) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 ≤ τ) :
    unifProb (fun w : RadVec m => τ ≤ |∑ i : Fin m, radRow σ w i|) ≤
      2 * Real.exp (-(τ ^ 2 / (2 * σ ^ 2))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  simpa [dotProduct, show (m : ℝ) * τ ^ 2 / (2 * σ ^ 2 * (m : ℝ)) = τ ^ 2 / (2 * σ ^ 2) by
    field_simp [hm_pos.ne', hσ.ne']] using
    radRow_dot_tail_le hm hσ hm_pos hτ (fun _ => 1) (by unfold vecNormSq; simp)

lemma radRow_equiv_prod_tail_le {m : ℕ} {Ω Rest : Type*} [Fintype Ω] [Fintype Rest]
    [Nonempty Rest] (hm : 0 < m) (eqv : Ω ≃ RadVec m × Rest)
    {σ : ℝ} (B_v τ C_exp : ℝ) (hσ : 0 < σ) (hBv : 0 < B_v) (hτ : 0 ≤ τ)
    (P : Rest → Prop) (v : Rest → Fin m → ℝ) (hv_le : ∀ p, P p → vecNormSq (v p) ≤ B_v)
    (hC : C_exp ≤ (m : ℝ) * τ ^ 2 / (2 * σ ^ 2 * B_v)) :
    unifProb (fun ω : Ω => P (eqv ω).2 ∧ τ ≤ |radRow σ (eqv ω).1 ⬝ᵥ v (eqv ω).2|) ≤
      2 * Real.exp (-C_exp) :=
  unifProb_equiv_prod_cond_le eqv P (fun w p => τ ≤ |radRow σ w ⬝ᵥ v p|) (by positivity)
    fun p hp => (radRow_dot_tail_le hm hσ hBv hτ (v p) (hv_le p hp)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hC)) zero_le_two)

lemma radRow_equiv_pair_tail_le {m r : ℕ} {Ω : Type*} [Fintype Ω]
    (Rest : Fin r → Type*) [∀ a, Fintype (Rest a)] [∀ a, Nonempty (Rest a)]
    (hm : 0 < m) (split : ∀ a : Fin r, Ω ≃ RadVec m × Rest a)
    {σ : ℝ} (B_v τ C_exp : ℝ) (hσ : 0 < σ) (hBv : 0 < B_v) (hτ : 0 ≤ τ)
    (Q : Fin r → Fin r → Ω → Prop) (P : ∀ a, Rest a → Prop)
    (v : ∀ a b, a ≠ b → Rest a → Fin m → ℝ) (hQ_ne : ∀ a b ω, Q a b ω → a ≠ b)
    (hQ_sub : ∀ a b (hab : a ≠ b) ω, Q a b ω →
      P a (split a ω).2 ∧ τ ≤ |radRow σ (split a ω).1 ⬝ᵥ v a b hab (split a ω).2|)
    (hv_le : ∀ a b (hab : a ≠ b) p, P a p → vecNormSq (v a b hab p) ≤ B_v)
    (hC : C_exp ≤ (m : ℝ) * τ ^ 2 / (2 * σ ^ 2 * B_v)) :
    unifProb (fun ω => ∃ a b : Fin r, Q a b ω) ≤ (r : ℝ) ^ 2 * (2 * Real.exp (-C_exp)) :=
  unifProb_exists_pair_mul_le Q fun a b => by
    by_cases hab : a = b
    · exact (unifProb_mono fun _ h => hQ_ne a b _ h hab).trans
        (by rw [unifProb_eq_card_filter]; simp; positivity)
    · exact (unifProb_mono (hQ_sub a b hab)).trans
        (radRow_equiv_prod_tail_le hm (split a) B_v τ C_exp hσ hBv hτ (P a) (v a b hab)
          (hv_le a b hab) hC)

/-- Elementary series proof of `exp(-x) ≤ 1 - x + x² / 2` for `0 ≤ x`. -/
lemma real_exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 :=
  Paper.Library.Common.ElementaryExpBounds.real_exp_neg_le_one_sub_add_half_sq hx

lemma unifProb_transp_eq {m : ℕ} (P : (Fin m → RadVec m) → Prop) :
    unifProb (fun w : Fin m → RadVec m => P (fun j i => w i j)) = unifProb P := by
  classical
  let transp : (Fin m → RadVec m) ≃ (Fin m → RadVec m) :=
    { toFun := fun w j i => w i j, invFun := fun w i j => w j i,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [unifProb_eq_card_filter, unifProb_eq_card_filter]; congr 1
  exact_mod_cast Finset.card_bij (fun w _ => transp w)
    (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
    (fun _ _ _ _ h => transp.injective h)
    (fun w' hw' => ⟨transp.symm w', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hw').2⟩, transp.apply_symm_apply w'⟩)

/-- Lower-tail exponential Chernoff bound for `vecNormSq ((radMatrix m m σ w)ᵀ *ᵥ v)`. -/
theorem radMatrix_transpose_mulVec_normSq_lower_tail_le {m : ℕ} (hm : 0 < m)
    {σ : ℝ} (hσ : 0 < σ) (v : Fin m → ℝ) (hv : 0 < vecNormSq v) :
    unifProb (fun w : Fin m → RadVec m =>
      vecNormSq ((radMatrix m m σ w)ᵀ *ᵥ v) ≤ (1 / 2 : ℝ) * σ ^ 2 * vecNormSq v) ≤
        Real.exp (-((m : ℝ) / 24)) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnorm_eq : ∀ w : Fin m → RadVec m, vecNormSq ((radMatrix m m σ w)ᵀ *ᵥ v) =
      ∑ j : Fin m, (radRow σ (fun i => w i j) ⬝ᵥ v) ^ 2 :=
    fun _ => Finset.sum_congr rfl fun _ _ => rfl
  simp_rw [hnorm_eq]
  rw [unifProb_transp_eq (fun w' : Fin m → RadVec m =>
    ∑ j : Fin m, (radRow σ (w' j) ⬝ᵥ v) ^ 2 ≤ (1 / 2 : ℝ) * σ ^ 2 * vecNormSq v)]
  let a : Fin m → ℝ := fun i => (σ / Real.sqrt (m : ℝ)) * v i
  have ha_norm : vecNormSq a = σ ^ 2 / (m : ℝ) * vecNormSq v := by
    unfold vecNormSq a; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, div_pow, Real.sq_sqrt hm_pos.le]
  set μ_0 : ℝ := vecNormSq a; have hμ0_pos : 0 < μ_0 := by rw [ha_norm]; positivity
  let X : RadVec m → ℝ := fun u => (∑ i : Fin m, radSign (u i) * a i) ^ 2
  have hdot_X : ∀ u : RadVec m, (radRow σ u ⬝ᵥ v) ^ 2 = X u := fun u => by
    dsimp [X]; congr 1; simp only [dotProduct, radRow, a]
    exact Finset.sum_congr rfl fun i _ => by ring
  set l : ℝ := 1 / (6 * μ_0); have hl_pos : 0 < l := by dsimp [l]; positivity
  have hone_mgf : unifExpect (fun u : RadVec m => Real.exp (-(l * X u))) ≤
      Real.exp (-(l * μ_0) + (3 / 2 : ℝ) * l ^ 2 * μ_0 ^ 2) := by
    have hN : (0 : ℝ) < (Fintype.card (RadVec m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hexp_le : unifExpect (fun u : RadVec m => Real.exp (-(l * X u))) ≤
        1 - l * unifExpect X + (l ^ 2 / 2) * unifExpect (fun u => (X u) ^ 2) := by
      unfold unifExpect
      have hs := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
        (real_exp_neg_le_one_sub_add_half_sq (mul_nonneg hl_pos.le (sq_nonneg _))).trans_eq
          (by ring : 1 - l * X u + (l * X u) ^ 2 / 2 = 1 - l * X u + (l ^ 2 / 2) * (X u) ^ 2)
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hs
      have hd := div_le_div_of_nonneg_right hs hN.le
      rwa [add_div, sub_div, div_self hN.ne', mul_div_assoc, mul_div_assoc] at hd
    have hX_m2 : unifExpect (fun u => (X u) ^ 2) ≤ 3 * μ_0 ^ 2 := by
      simpa [X, ← pow_mul] using radVec_khintchine_fourth_moment_le a
    have hquad : 1 - l * unifExpect X + (l ^ 2 / 2) * unifExpect (fun u => (X u) ^ 2) ≤
        1 + (-(l * μ_0) + (3 / 2 : ℝ) * l ^ 2 * μ_0 ^ 2) := by
      rw [radVec_second_moment_dot a]
      linarith [mul_le_mul_of_nonneg_left hX_m2 (by positivity : 0 ≤ l ^ 2 / 2)]
    exact hexp_le.trans (hquad.trans (by
      linarith [Real.add_one_le_exp (-(l * μ_0) + (3 / 2 : ℝ) * l ^ 2 * μ_0 ^ 2)]))
  have hprod_mgf : unifExpect (fun w' : Fin m → RadVec m =>
      Real.exp (l * (-∑ j : Fin m, (radRow σ (w' j) ⬝ᵥ v) ^ 2))) ≤
      Real.exp ((m : ℝ) * (-(l * μ_0) + (3 / 2 : ℝ) * l ^ 2 * μ_0 ^ 2)) := by
    simp_rw [show ∀ w' : Fin m → RadVec m,
        Real.exp (l * (-∑ j : Fin m, (radRow σ (w' j) ⬝ᵥ v) ^ 2)) =
          ∏ j : Fin m, Real.exp (-(l * X (w' j))) from fun w' => by
      rw [← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
      exact congrArg Real.exp (Finset.sum_congr rfl fun j _ => by rw [hdot_X]; ring),
      unifExpect_pi_prod (fun u => Real.exp (-(l * X u)))]
    exact (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      (Nat.cast_nonneg _)) hone_mgf m).trans_eq (Real.exp_nat_mul _ m).symm
  simp_rw [show ∀ w' : Fin m → RadVec m,
      (∑ j : Fin m, (radRow σ (w' j) ⬝ᵥ v) ^ 2 ≤ (1 / 2 : ℝ) * σ ^ 2 * vecNormSq v) ↔
      (-((1 / 2 : ℝ) * σ ^ 2 * vecNormSq v) ≤ -∑ j : Fin m, (radRow σ (w' j) ⬝ᵥ v) ^ 2)
    from fun _ => neg_le_neg_iff.symm]
  refine (unifProb_chernoff_exp_le _ hl_pos.le).trans
    ((mul_le_mul_of_nonneg_left hprod_mgf (Real.exp_pos _).le).trans_eq ?_)
  have hσv : σ ^ 2 * vecNormSq v = (m : ℝ) * vecNormSq a := by
    rw [show vecNormSq a = σ ^ 2 / (m : ℝ) * vecNormSq v from ha_norm]; field_simp [hm_pos.ne']
  rw [← Real.exp_add]; congr 1
  rw [show -(l * -((1 / 2 : ℝ) * σ ^ 2 * vecNormSq v)) = (1 / 2 : ℝ) * l * (σ ^ 2 * vecNormSq v)
    by ring, hσv, show (1 / 2 : ℝ) * l * ((m : ℝ) * vecNormSq a) +
      (m : ℝ) * (-(l * μ_0) + (3 / 2 : ℝ) * l ^ 2 * μ_0 ^ 2) =
      (m : ℝ) * (-(1 / 2 : ℝ) * l * μ_0 + (3 / 2 : ℝ) * l ^ 2 * μ_0 ^ 2) from by
        change (1 / 2 : ℝ) * l * ((m : ℝ) * μ_0) + _ = _; ring]
  dsimp [l]; field_simp [hμ0_pos.ne']; ring

/-! ## Section 3 — Gershgorin Diagonal-Dominance Coercivity, `.PosDef` & Determinant Transfer -/

/-- Symmetric Gershgorin coercivity, `.PosDef`, and determinant floor. -/
lemma gershgorin_gram_coercive_and_posDef {r_task : ℕ} (hr_task : 1 ≤ r_task)
    (G : Matrix (Fin r_task) (Fin r_task) ℝ) (hG_sym : Gᵀ = G)
    {c_diag c_off : ℝ} (hc_off : 0 ≤ c_off) (hgap : 0 < c_diag - c_off)
    (hdiag : ∀ a : Fin r_task, c_diag ≤ G a a)
    (hoff : ∀ a b : Fin r_task, a ≠ b → |G a b| ≤ c_off / (r_task : ℝ)) :
    G.IsHermitian ∧ (∀ z : Fin r_task → ℝ,
      (c_diag - c_off) * (z ⬝ᵥ z) ≤ z ⬝ᵥ (G *ᵥ z)) ∧
    G.PosDef ∧ (c_diag - c_off) ^ r_task ≤ G.det := by
  have hr_pos : (0 : ℝ) < (r_task : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr_task)
  have hG_herm : G.IsHermitian := isHermitian_of_transpose_eq hG_sym
  have hcoerc : ∀ z : Fin r_task → ℝ,
      (c_diag - c_off) * (z ⬝ᵥ z) ≤ z ⬝ᵥ (G *ᵥ z) := fun z => by
    have hsplit : z ⬝ᵥ (G *ᵥ z) = (∑ a, (z a) ^ 2 * G a a) +
        ∑ a : Fin r_task, ∑ b : Fin r_task, if a = b then 0 else z a * G a b * z b := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.add_sum_erase Finset.univ (fun b => z a * (G a b * z b)) (Finset.mem_univ a)]
      symm
      rw [← Finset.add_sum_erase Finset.univ (fun b => if a = b then 0 else z a * G a b * z b)
        (Finset.mem_univ a), show (if a = a then (0 : ℝ) else z a * G a a * z a) = 0 by simp,
        zero_add]
      refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun b hb => ?_)
      have hne : a ≠ b := (Finset.ne_of_mem_erase hb).symm; simp [hne]; ring
    have hdiag_lb : c_diag * (z ⬝ᵥ z) ≤ ∑ a : Fin r_task, (z a) ^ 2 * G a a := by
      rw [show c_diag * (z ⬝ᵥ z) = ∑ a : Fin r_task, (z a) ^ 2 * c_diag by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hdiag a) (sq_nonneg _)
    have hoff_lb : -(c_off * (z ⬝ᵥ z)) ≤
        ∑ a : Fin r_task, ∑ b : Fin r_task, if a = b then 0 else z a * G a b * z b := by
      have hpt : ∀ a b : Fin r_task, -((c_off / (r_task : ℝ)) * (((z a) ^ 2 + (z b) ^ 2) / 2)) ≤
          if a = b then 0 else z a * G a b * z b := fun a b => by
        by_cases hab : a = b
        · simp [hab]; exact mul_nonneg (div_nonneg hc_off hr_pos.le) (by positivity)
        · simp only [hab, ↓reduceIte]
          have hzab : |z a * z b| ≤ ((z a) ^ 2 + (z b) ^ 2) / 2 := abs_le.mpr
            ⟨by nlinarith [sq_nonneg (z a + z b)], by nlinarith [sq_nonneg (z a - z b)]⟩
          have h1 : |z a * G a b * z b| ≤
              (c_off / (r_task : ℝ)) * (((z a) ^ 2 + (z b) ^ 2) / 2) := by
            rw [show z a * G a b * z b = G a b * (z a * z b) by ring, abs_mul]
            exact mul_le_mul (hoff a b hab) hzab (abs_nonneg _) (div_nonneg hc_off hr_pos.le)
          exact (abs_le.mp h1).1
      have hsum_rhs : (∑ a : Fin r_task, ∑ b : Fin r_task,
          -((c_off / (r_task : ℝ)) * (((z a) ^ 2 + (z b) ^ 2) / 2))) = -(c_off * (z ⬝ᵥ z)) := by
        simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        rw [show (∑ a : Fin r_task, ∑ b : Fin r_task, (((z a) ^ 2 + (z b) ^ 2) / 2)) =
            (r_task : ℝ) * (z ⬝ᵥ z) by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
            ← show z ⬝ᵥ z = ∑ a : Fin r_task, (z a) ^ 2 by simp [dotProduct, sq]]; ring]
        field_simp [hr_pos.ne']
      linarith [Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
        Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hpt a b]
    rw [hsplit]; linarith
  have hz_pos : ∀ z : Fin r_task → ℝ, z ≠ 0 → 0 < z ⬝ᵥ z := fun z hz => lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (fun h => hz ((dot_self_eq_zero_iff z).mp h.symm))
  exact ⟨hG_herm, hcoerc,
    posDef_of_quad_pos hG_herm fun z hz => lt_of_lt_of_le (mul_pos hgap (hz_pos z hz)) (hcoerc z),
    by
      have h1_pd : (1 : Matrix (Fin r_task) (Fin r_task) ℝ).PosDef := posDef_of_quad_pos
        Matrix.isHermitian_one fun z hz => by simpa [Matrix.one_mulVec] using hz_pos z hz
      have hrel : RelLower (1 : Matrix (Fin r_task) (Fin r_task) ℝ) G (c_diag - c_off) :=
        fun z => by simpa [quadForm, Matrix.one_mulVec] using hcoerc z
      simpa [Matrix.det_one, mul_one] using relLower_det_transfer h1_pd hG_herm hgap.le hrel⟩

/-! ## Section 5 — Operator-Norm & Single-`P_⊥` Raw Centered Pullback Gram Helpers -/

abbrev isOpNormLeFour {m : ℕ} (σ : ℝ) (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ u : Fin m → ℝ, vecNorm (M *ᵥ u) ≤ 4 * σ * vecNorm u) ∧
  (∀ v : Fin m → ℝ, vecNorm (Mᵀ *ᵥ v) ≤ 4 * σ * vecNorm v)

lemma isOpNormLeFour_normSq_le {m : ℕ} {σ : ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : isOpNormLeFour σ M) (v : Fin m → ℝ) :
    vecNormSq (M *ᵥ v) ≤ 16 * σ ^ 2 * vecNormSq v ∧
    vecNormSq (Mᵀ *ᵥ v) ≤ 16 * σ ^ 2 * vecNormSq v := by
  have bound : ∀ {u : Fin m → ℝ}, vecNorm u ≤ 4 * σ * vecNorm v →
      vecNormSq u ≤ 16 * σ ^ 2 * vecNormSq v := fun {u} hu => by
    rw [← sq_vecNorm u, ← sq_vecNorm v]
    exact (pow_le_pow_left₀ (vecNorm_nonneg u) hu 2).trans_eq (by ring)
  exact ⟨bound (hM.1 v), bound (hM.2 v)⟩

lemma isOpNormLeFour_W2TW2_normSq_le {m : ℕ} {σ : ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : isOpNormLeFour σ M) (v : Fin m → ℝ) :
    vecNormSq (M *ᵥ (Mᵀ *ᵥ v)) ≤ 256 * σ ^ 4 * vecNormSq v := by
  have h1 := (isOpNormLeFour_normSq_le hM (Mᵀ *ᵥ v)).1
  have h2 := (isOpNormLeFour_normSq_le hM v).2
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))

lemma rawCenteredPullbackGram_coercive_of_bounds {m r_task : ℕ} (hm : 0 < m)
    (hr_task : 1 ≤ r_task) {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    (pb : Fin r_task → Fin m → ℝ)
    (hdiag_pb : ∀ a : Fin r_task, (1 / 2 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 ≤ pb a ⬝ᵥ pb a)
    (hoff_pb : ∀ a b : Fin r_task, a ≠ b →
      |pb a ⬝ᵥ pb b| ≤ σ_hid ^ 2 * σ_out ^ 2 / (6 * (r_task : ℝ)))
    (hsum_pb : ∀ a : Fin r_task,
      |∑ j : Fin m, pb a j| ≤ (1 / (24 * (r_task : ℝ))) * σ_hid * σ_out * Real.sqrt (m : ℝ)) :
    let G := Matrix.of fun a b => meanZeroProj (pb a) ⬝ᵥ meanZeroProj (pb b)
    G.IsHermitian ∧
    (∀ z : Fin r_task → ℝ, (1 / 4 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 * (z ⬝ᵥ z) ≤ z ⬝ᵥ (G *ᵥ z)) ∧
    G.PosDef ∧ ((1 / 4 : ℝ) * σ_hid ^ 2 * σ_out ^ 2) ^ r_task ≤ G.det := by
  intro G
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < (r_task : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr_task)
  have hr_ge1 : (1 : ℝ) ≤ (r_task : ℝ) := by exact_mod_cast hr_task
  have herr : ∀ a b : Fin r_task, |(∑ j : Fin m, pb a j) * (∑ j : Fin m, pb b j) / (m : ℝ)| ≤
      (1 / (576 * (r_task : ℝ))) * σ_hid ^ 2 * σ_out ^ 2 := fun a b => by
    rw [abs_div, abs_mul, abs_of_pos hm_pos]
    refine (div_le_div_of_nonneg_right (mul_le_mul (hsum_pb a) (hsum_pb b) (abs_nonneg _)
      (by positivity)) hm_pos.le).trans ?_
    rw [show (1 / (24 * (r_task : ℝ)) * σ_hid * σ_out * Real.sqrt (m : ℝ)) *
        (1 / (24 * (r_task : ℝ)) * σ_hid * σ_out * Real.sqrt (m : ℝ)) / (m : ℝ) =
        (1 / (576 * (r_task : ℝ) ^ 2)) * σ_hid ^ 2 * σ_out ^ 2 by
      rw [mul_assoc, mul_left_comm (Real.sqrt (m : ℝ)), ← sq, Real.sq_sqrt hm_pos.le]
      field_simp [hm_pos.ne', hr_pos.ne']; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith))
      (sq_nonneg σ_hid)) (sq_nonneg σ_out)
  have hdiag : ∀ a : Fin r_task, (99 / 200 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 ≤ G a a := fun a => by
    have h1 := (abs_le.mp (herr a a)).2
    change meanZeroProj (pb a) ⬝ᵥ meanZeroProj (pb a) ≥ _
    rw [meanZeroProj_dot_meanZeroProj_eq]
    have hsub : 1 / (576 * (r_task : ℝ)) * σ_hid ^ 2 * σ_out ^ 2 ≤
        1 / 576 * σ_hid ^ 2 * σ_out ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith))
        (sq_nonneg σ_hid)) (sq_nonneg σ_out)
    linarith [hdiag_pb a, mul_nonneg (sq_nonneg σ_hid) (sq_nonneg σ_out)]
  have hoff : ∀ a b : Fin r_task, a ≠ b →
      |G a b| ≤ ((1 / 5 : ℝ) * σ_hid ^ 2 * σ_out ^ 2) / (r_task : ℝ) := fun a b hab => by
    change |meanZeroProj (pb a) ⬝ᵥ meanZeroProj (pb b)| ≤ _
    rw [meanZeroProj_dot_meanZeroProj_eq]
    refine ((abs_sub _ _).trans (add_le_add (hoff_pb a b hab) (herr a b))).trans ?_
    rw [show σ_hid ^ 2 * σ_out ^ 2 / (6 * (r_task : ℝ)) +
        1 / (576 * (r_task : ℝ)) * σ_hid ^ 2 * σ_out ^ 2 =
        (97 / 576 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 / (r_task : ℝ) by
      field_simp [hr_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sq_nonneg σ_hid) (sq_nonneg σ_out)])
      hr_pos.le
  have hres := gershgorin_gram_coercive_and_posDef hr_task G
    (by ext a b; simp [G, dotProduct_comm])
    (c_diag := (99 / 200 : ℝ) * σ_hid ^ 2 * σ_out ^ 2) (c_off := (1 / 5 : ℝ) * σ_hid ^ 2 * σ_out ^ 2)
    (by positivity) (by nlinarith [mul_pos (sq_pos_of_pos hσ_hid) (sq_pos_of_pos hσ_out)]) hdiag hoff
  have hgap : (1 / 4 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 ≤
      (99 / 200 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 - (1 / 5 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 := by nlinarith
  exact ⟨hres.1, fun z => (mul_le_mul_of_nonneg_right hgap
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).trans (hres.2.1 z), hres.2.2.1,
    (pow_le_pow_left₀ (by positivity) hgap r_task).trans hres.2.2.2⟩

end
end Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
