module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.ElementaryExpBounds
public import Paper.Library.CoherentFitting.RandomEnsemble.PullbackTails
/-! # `MultihopMGFPrimitives` — Tight Rademacher Quadratic & Clamped-Log MGF Primitives (`MeasureTheory`-free) -/
@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.MultihopMGFPrimitives

open Matrix Paper.Library.Common.LinearAlgebra Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
  Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration Paper.Library.CoherentFitting.RandomEnsemble.KhintchineConeGram
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet (exp_sub_one_sub_le_sq)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg sq_vecNorm)
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Elementary Exponential/Log & Uniform Expectation Helpers -/
lemma real_exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  linarith [(mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-x)] : 1 - x ≤ Real.exp (-x)) (Real.exp_pos x).le).trans_eq
    (by rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'])]
lemma real_exp_le_one_add_sq_of_le_one {x : ℝ} (hx : x ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  rcases le_or_gt x 0 with hx0 | hx0
  · have h1 := real_exp_sub_one_le_mul_exp x; have h3 : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
    exact le_of_mul_le_mul_left (by linarith [show (1 - x) * Real.exp x = Real.exp x - x * Real.exp x by ring,
      show (1 - x) * (1 + x + x ^ 2) = 1 - x ^ 3 by ring] : (1 - x) * Real.exp x ≤ (1 - x) * (1 + x + x ^ 2)) (by linarith)
  · linarith [exp_sub_one_sub_le_sq (abs_le.mpr ⟨by linarith, hx⟩)]
lemma real_exp_sub_two_sq_le_one_add {t : ℝ} (ht0 : -1 / 2 ≤ t) (ht1 : t ≤ 1) : Real.exp (t - 2 * t ^ 2) ≤ 1 + t := by
  rcases le_or_gt 0 t with ht | ht
  · have := real_exp_le_one_add_sq_of_le_one (by nlinarith [sq_nonneg t] : t - 2 * t ^ 2 ≤ 1)
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)] : 4 * t * (t - 1) - 1 ≤ 0); linarith
  · have h1 := real_exp_neg_le_one_sub_add_half_sq (by nlinarith [sq_nonneg t] : 0 ≤ -(t - 2 * t ^ 2)); rw [neg_neg] at h1
    linarith [mul_nonneg (sq_nonneg t) (mul_nonneg (by linarith : 0 ≤ 2 * t + 1) (by linarith : 0 ≤ 3 - 2 * t))]
lemma neg_log_le_of_mem_half_two {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 2) : -Real.log x ≤ -(x - 1) + 2 * (x - 1) ^ 2 := by
  have h := Real.log_le_log (Real.exp_pos _) ((real_exp_sub_two_sq_le_one_add (by linarith) (by linarith)).trans_eq (by ring : 1 + (x - 1) = x)); rw [Real.log_exp] at h; linarith
lemma one_div_three_le_log_three_half : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((real_exp_le_one_add_sq_of_le_one (by norm_num)).trans (by norm_num))
lemma one_div_four_le_log_four_third : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((real_exp_le_one_add_sq_of_le_one (by norm_num)).trans (by norm_num))
private lemma geom_weighted_id (r : ℝ) : ∀ m : ℕ, (1 - r) * ∑ s ∈ Finset.range (m + 1), ((s : ℝ) + 1) * r ^ s =
    (∑ s ∈ Finset.range (m + 1), r ^ s) - ((m : ℝ) + 1) * r ^ (m + 1)
  | 0 => by simp
  | m + 1 => by rw [Finset.sum_range_succ, mul_add, geom_weighted_id r m, Finset.sum_range_succ (n := m + 1)]; push_cast; ring
lemma geom_weighted_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) : (1 - r) ^ 2 * ∑ s ∈ Finset.range (m + 1), ((s : ℝ) + 1) * r ^ s ≤ 1 := by
  have h1 := (geom_weighted_id r m).le.trans (sub_le_self _ (mul_nonneg (by positivity) (pow_nonneg hr0 _)))
  nlinarith [h1, show (1 - r) * ∑ s ∈ Finset.range (m + 1), r ^ s = 1 - r ^ (m + 1) by linarith [mul_geom_sum r (m + 1)], sub_nonneg.mpr hr1.le, pow_nonneg hr0 (m + 1)]
lemma unifExpect_mono {Ω : Type*} [Fintype Ω] {X Y : Ω → ℝ} (hXY : ∀ ω, X ω ≤ Y ω) :
    unifExpect X ≤ unifExpect Y := div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => hXY ω) (Nat.cast_nonneg _)
lemma unifExpect_add {Ω : Type*} [Fintype Ω] (X Y : Ω → ℝ) :
    unifExpect (fun ω => X ω + Y ω) = unifExpect X + unifExpect Y := (congrArg (· / (Fintype.card Ω : ℝ)) Finset.sum_add_distrib).trans (add_div _ _ _)
lemma unifExpect_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (X : Ω → ℝ) :
    unifExpect (fun ω => c * X ω) = c * unifExpect X := (congrArg (· / (Fintype.card Ω : ℝ)) (Finset.mul_sum Finset.univ X c).symm).trans (mul_div_assoc _ _ _)
lemma unifExpect_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) : unifExpect (fun _ : Ω => c) = c := by
  unfold unifExpect; simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
private lemma unifExpect_ite_one {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    unifExpect (fun ω => if P ω then (1 : ℝ) else 0) = unifProb P := by
  unfold unifExpect; rw [unifProb_eq_card_filter, Finset.card_filter]; simp
lemma unifProb_eq_zero_of_false {Ω : Type*} [Fintype Ω] {P : Ω → Prop} (h : ∀ ω, ¬ P ω) : unifProb P = 0 := by
  classical
  simp [unifProb_eq_card_filter, Finset.filter_eq_empty_iff.mpr fun ω _ => h ω]
lemma unifExpect_cauchy_schwarz {Ω : Type*} [Fintype Ω] (X Y : Ω → ℝ) :
    (unifExpect (fun ω => X ω * Y ω)) ^ 2 ≤ unifExpect (fun ω => (X ω) ^ 2) * unifExpect (fun ω => (Y ω) ^ 2) := by
  unfold unifExpect; rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ X Y) (sq_nonneg _)
lemma unifExpect_transp_eq {m : ℕ} (X : (Fin m → RadVec m) → ℝ) :
    unifExpect (fun w : Fin m → RadVec m => X (fun j i => w i j)) = unifExpect X := by
  let t : (Fin m → RadVec m) ≃ (Fin m → RadVec m) := ⟨fun w j i => w i j, fun w i j => w j i, fun _ => rfl, fun _ => rfl⟩
  unfold unifExpect; exact congrArg (· / (Fintype.card (Fin m → RadVec m) : ℝ)) (Fintype.sum_bijective t t.bijective _ _ fun _ => rfl)
lemma unifExpect_equiv_prod_cond_mul_le {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (eqv : Ω ≃ A × B) (f : A → B → ℝ) (g : B → ℝ) (hg : ∀ b : B, 0 ≤ g b) {c : ℝ} (hcond : ∀ b : B, unifExpect (fun a : A => f a b) ≤ c) :
    unifExpect (fun ω : Ω => f (eqv ω).1 (eqv ω).2 * g (eqv ω).2) ≤ c * unifExpect g := by
  unfold unifExpect
  have hc : (Fintype.card Ω : ℝ) = Fintype.card A * Fintype.card B := by exact_mod_cast (Fintype.card_congr eqv).trans (Fintype.card_prod A B)
  rw [Fintype.sum_equiv eqv _ (fun p => f p.1 p.2 * g p.2) fun _ => rfl, Fintype.sum_prod_type, Finset.sum_comm, hc, ← div_div, Finset.sum_div, mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ => ?_) (Nat.cast_nonneg _)
  dsimp only; rw [← Finset.sum_mul, ← div_mul_eq_mul_div]; exact mul_le_mul_of_nonneg_right (hcond b) (hg b)
lemma unifProb_equiv_fst_eq {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (eqv : Ω ≃ A × B) (P : A → Prop) :
    unifProb (fun ω : Ω => P (eqv ω).1) = unifProb P := by
  classical
  rw [← unifExpect_ite_one, ← unifExpect_ite_one]; unfold unifExpect
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : (Fintype.card Ω : ℝ) = Fintype.card A * Fintype.card B := by exact_mod_cast (Fintype.card_congr eqv).trans (Fintype.card_prod A B)
  rw [Fintype.sum_equiv eqv _ (fun p : A × B => if P p.1 then (1 : ℝ) else 0) fun _ => rfl, Fintype.sum_prod_type, hc]; dsimp only
  have hnum : (∑ a : A, ∑ _ : B, if P a then (1 : ℝ) else 0) = (Fintype.card B : ℝ) * ∑ a : A, if P a then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hnum, mul_comm (Fintype.card A : ℝ), mul_div_mul_left _ _ hB]
lemma unifProb_equiv_snd_eq {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (eqv : Ω ≃ A × B) (P : B → Prop) :
    unifProb (fun ω : Ω => P (eqv ω).2) = unifProb P := unifProb_equiv_fst_eq (eqv.trans (Equiv.prodComm A B)) P

/-! ## Section 2 — Tight Single-Matrix Quadratic MGFs -/
private lemma two_pow_mul_fac_le : ∀ k : ℕ, 2 ^ k * k.factorial ≤ (2 * k).factorial
  | 0 => by decide
  | k + 1 => by
      have hk := two_pow_mul_fac_le k; have h1 : 2 * k + 2 ≤ (2 * k + 1 + 1) * (2 * k + 1) := by nlinarith
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ', Nat.factorial_succ]; nlinarith
private lemma sum_range_even (g : ℕ → ℝ) (hg : ∀ k : ℕ, Odd k → g k = 0) :
    ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n + 1), g k = ∑ j ∈ Finset.range (n + 1), g (2 * j)
  | 0 => by simp
  | n + 1 => by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, hg _ ⟨n, rfl⟩,
        add_zero, sum_range_even g hg n, Finset.sum_range_succ (n := n + 1), show 2 * n + 2 = 2 * (n + 1) by omega]
private lemma choose_two_mul_ratio_le {n j : ℕ} (hj : j ≤ n) : ((2 * n).choose (2 * j) : ℝ) * (((2 * (n - j)).factorial : ℝ) / ((2 : ℝ) ^ (n - j) * ((n - j).factorial : ℝ))) ≤
    (((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ))) * (n.choose j : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * j ≤ 2 * n); rw [show 2 * n - 2 * j = 2 * (n - j) by omega] at h1
  have hnat : (2 * n).choose (2 * j) * (2 * (n - j)).factorial * (2 ^ j * n.factorial) ≤ (2 * n).factorial * n.choose j * (n - j).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hj, ← h1]
    nlinarith [Nat.mul_le_mul_left ((2 * n).choose (2 * j) * (2 * (n - j)).factorial * n.choose j * (n - j).factorial) (two_pow_mul_fac_le j)]
  have hR : ((2 * n).choose (2 * j) : ℝ) * ((2 * (n - j)).factorial : ℝ) * ((2 : ℝ) ^ j * n.factorial) ≤ (2 * n).factorial * n.choose j * (n - j).factorial := by exact_mod_cast hnat
  rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), show (2 : ℝ) ^ n = (2 : ℝ) ^ j * (2 : ℝ) ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hj]]
  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (n - j) from by positivity]
theorem radVec_even_moment_le : ∀ {m : ℕ} (a : Fin m → ℝ) (n : ℕ), unifExpect (fun w : RadVec m => (∑ i : Fin m, radSign (w i) * a i) ^ (2 * n)) ≤
    (((2 * n).factorial : ℝ) / ((2 : ℝ) ^ n * (n.factorial : ℝ))) * (vecNormSq a) ^ n
  | 0, _, n => by cases n <;> simp [unifExpect, vecNormSq]
  | m + 1, a, n => by
      let a' : Fin m → ℝ := fun j => a j.succ; let eqv : RadVec (m + 1) ≃ Bool × RadVec m :=
        ⟨fun w => (w 0, fun j => w j.succ), fun p => Fin.cases p.1 p.2, fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i, fun _ => rfl⟩
      have hbin : ∀ S : ℝ, ((a 0 + S) ^ (2 * n) + (-a 0 + S) ^ (2 * n)) / 2 =
          ∑ j ∈ Finset.range (n + 1), ((a 0 ^ 2) ^ j * ((2 * n).choose (2 * j) : ℝ)) * S ^ (2 * (n - j)) := fun S => by
        rw [add_pow, add_pow, ← Finset.sum_add_distrib, Finset.sum_div, sum_range_even _ (fun k hk => by rw [hk.neg_pow]; ring) n]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [pow_mul, neg_sq]
        rw [show 2 * n - 2 * j = 2 * (n - j) by omega]; ring
      have hsum : unifExpect (fun w : RadVec (m + 1) => (∑ i, radSign (w i) * a i) ^ (2 * n)) =
          ∑ j ∈ Finset.range (n + 1), ((a 0 ^ 2) ^ j * ((2 * n).choose (2 * j) : ℝ)) * unifExpect (fun w' : RadVec m => (∑ i, radSign (w' i) * a' i) ^ (2 * (n - j))) := by
        unfold unifExpect; rw [Fintype.sum_equiv eqv _ (fun p => (radSign p.1 * a 0 + ∑ j : Fin m, radSign (p.2 j) * a' j) ^ (2 * n))
          fun _ => by rw [Fin.sum_univ_succ]; rfl, Fintype.sum_prod_type, show (Finset.univ : Finset Bool) = {true, false} by decide, Finset.sum_pair (by decide)]
        simp only [radSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
        rw [← Finset.sum_add_distrib, show (Fintype.card (RadVec (m + 1)) : ℝ) = 2 * (Fintype.card (RadVec m) : ℝ) by simp [RadVec]; ring, ← div_div, Finset.sum_div]
        simp_rw [hbin]; rw [Finset.sum_comm, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, mul_div_assoc]
      rw [hsum]; refine (Finset.sum_le_sum fun j hj => ?_).trans_eq (by
        rw [← Finset.mul_sum, show vecNormSq a = a 0 ^ 2 + vecNormSq a' by unfold vecNormSq; rw [Fin.sum_univ_succ], add_pow])
      have h1 := mul_le_mul_of_nonneg_left (radVec_even_moment_le a' (n - j)) (by positivity : 0 ≤ (a 0 ^ 2) ^ j * ((2 * n).choose (2 * j) : ℝ))
      have h2 := mul_le_mul_of_nonneg_right (choose_two_mul_ratio_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (mul_nonneg (pow_nonneg (sq_nonneg (a 0)) j) (pow_nonneg (vecNormSq_nonneg a') (n - j)))
      exact h1.trans ((le_of_eq_of_le (by ring) h2).trans_eq (by ring))
private lemma radRow_scaled_dot_eq {p : ℕ} (hp : 0 < p) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) (r : RadVec p) (v : Fin p → ℝ) :
    (Real.sqrt (p : ℝ) / (σ * Real.sqrt B)) * (radRow σ r ⬝ᵥ v) = ∑ i : Fin p, radSign (r i) * (v i / Real.sqrt B) := by
  simp only [dotProduct, radRow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp [hσ.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)).ne', (Real.sqrt_pos.mpr hB).ne']
theorem radRow_sq_exp_mgf_step_le {p : ℕ} (hp : 0 < p) {σ B lam : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 4) (v : Fin p → ℝ) (hv : vecNormSq v ≤ B) :
    unifExpect (fun u : RadVec p => Real.exp (lam * ((Real.sqrt (p : ℝ) / (σ * Real.sqrt B)) * (radRow σ u ⬝ᵥ v)) ^ 2)) ≤ Real.exp (lam + 3 * lam ^ 2) := by
  let a : Fin p → ℝ := fun j => v j / Real.sqrt B
  have ha : vecNormSq a ≤ 1 := by unfold vecNormSq a; simp_rw [div_pow, Real.sq_sqrt hB.le, ← Finset.sum_div]; exact (div_le_one hB).mpr hv
  let Z : RadVec p → ℝ := fun u => ∑ j : Fin p, radSign (u j) * a j
  simp_rw [radRow_scaled_dot_eq hp hσ hB]
  unfold unifExpect
  exact Paper.Library.Common.ElementaryExpBounds.finset_avg_exp_sq_le_of_even_moments Z hlam0 hlam1
    ((radVec_even_moment_le a 1).trans (by simpa [Nat.factorial] using ha))
    (fun k => (radVec_even_moment_le a (k + 2)).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (vecNormSq_nonneg a) ha)))
def stepNormRatio (m : ℕ) (σ : ℝ) (w : Fin m → RadVec m) (u : Fin m → ℝ) : ℝ :=
  if vecNormSq u = 0 then 1 else vecNormSq ((radMatrix m m σ w)ᵀ *ᵥ u) / (σ ^ 2 * vecNormSq u)
def clampRatio (x : ℝ) : ℝ := max (1 / 2) (min x 2)
lemma stepNormRatio_nonneg (m : ℕ) (σ : ℝ) (w : Fin m → RadVec m) (u : Fin m → ℝ) : 0 ≤ stepNormRatio m σ w u := by
  unfold stepNormRatio; split_ifs; exacts [zero_le_one, div_nonneg (vecNormSq_nonneg _) (mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _))]
lemma clampRatio_mem (x : ℝ) : 1 / 2 ≤ clampRatio x ∧ clampRatio x ≤ 2 := ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
private lemma abs_clampRatio_sub_one_le (x : ℝ) : |clampRatio x - 1| ≤ |x - 1| := by
  unfold clampRatio; rcases le_or_gt x (1 / 2) with hx | hx
  · rw [min_eq_left (by linarith), max_eq_left hx, abs_of_nonpos (by norm_num), abs_of_nonpos (by linarith)]; linarith
  · rcases le_or_gt x 2 with hx2 | hx2
    · rw [min_eq_left hx2, max_eq_right hx.le]
    · rw [min_eq_right hx2.le, max_eq_right (by norm_num), abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]; linarith
private lemma stepNormRatio_mgf_reduce {m : ℕ} {σ t C : ℝ} (hσ : 0 < σ) (htC : t ≤ C) (hrow : 0 < m → ∀ (u : Fin m → ℝ), vecNormSq u ≠ 0 →
    unifExpect (fun r : RadVec m => Real.exp (t * ((Real.sqrt (m : ℝ) / (σ * Real.sqrt (vecNormSq u))) * (radRow σ r ⬝ᵥ u)) ^ 2)) ≤ Real.exp C) (u : Fin m → ℝ) :
    unifExpect (fun w : Fin m → RadVec m => Real.exp (t * (m : ℝ) * stepNormRatio m σ w u)) ≤ Real.exp ((m : ℝ) * C) := by
  by_cases hm : m = 0
  · subst hm; simp [unifExpect_const]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    by_cases hu : vecNormSq u = 0
    · simp only [stepNormRatio, hu, ↓reduceIte, mul_one, unifExpect_const]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right htC (Nat.cast_nonneg m)).trans_eq (mul_comm _ _))
    · have hu_pos : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu)
      have hsum : ∀ w : Fin m → RadVec m, t * (m : ℝ) * stepNormRatio m σ (fun j i => w i j) u =
          ∑ j : Fin m, t * ((Real.sqrt (m : ℝ) / (σ * Real.sqrt (vecNormSq u))) * (radRow σ (w j) ⬝ᵥ u)) ^ 2 := fun w => by
        unfold stepNormRatio; simp only [hu, ↓reduceIte]
        rw [show vecNormSq ((radMatrix m m σ fun j i => w i j)ᵀ *ᵥ u) = ∑ j : Fin m, (radRow σ (w j) ⬝ᵥ u) ^ 2 by
          unfold vecNormSq; exact Finset.sum_congr rfl fun j _ => by simp [Matrix.mulVec, dotProduct, radMatrix, radRow]]
        simp_rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hu_pos.le, ← Finset.mul_sum]; field_simp [hσ.ne', hu]
      rw [← unifExpect_transp_eq (fun w => Real.exp (t * (m : ℝ) * stepNormRatio m σ w u))]
      simp_rw [hsum, Real.exp_sum, unifExpect_pi_prod (fun r : RadVec m => Real.exp (t * ((Real.sqrt (m : ℝ) / (σ * Real.sqrt (vecNormSq u))) * (radRow σ r ⬝ᵥ u)) ^ 2))]
      exact (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Nat.cast_nonneg _)) (hrow hm_pos u hu) m).trans_eq (Real.exp_nat_mul C m).symm
theorem radMatrix_normRatio_upper_mgf_le {m : ℕ} {σ lam : ℝ} (hσ : 0 < σ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 4) (u : Fin m → ℝ) :
    unifExpect (fun w : Fin m → RadVec m => Real.exp (lam * (m : ℝ) * stepNormRatio m σ w u)) ≤ (Real.exp (lam + 3 * lam ^ 2)) ^ m :=
  (stepNormRatio_mgf_reduce hσ (by nlinarith [sq_nonneg lam]) (fun hm v hv =>
    radRow_sq_exp_mgf_step_le hm hσ (lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm hv)) hlam0 hlam1 v le_rfl) u).trans_eq
    (Real.exp_nat_mul _ m)
theorem radMatrix_normRatio_neg_mgf_le {m : ℕ} {σ lam : ℝ} (hσ : 0 < σ) (hlam0 : 0 ≤ lam) (u : Fin m → ℝ) :
    unifExpect (fun w : Fin m → RadVec m => Real.exp (-(lam * (m : ℝ) * stepNormRatio m σ w u))) ≤ (Real.exp (-lam + (3 / 2 : ℝ) * lam ^ 2)) ^ m := by
  simp_rw [show ∀ w : Fin m → RadVec m, -(lam * (m : ℝ) * stepNormRatio m σ w u) = (-lam) * (m : ℝ) * stepNormRatio m σ w u from fun _ => by ring]
  refine (stepNormRatio_mgf_reduce hσ (by nlinarith [sq_nonneg lam]) (fun hm v hv => ?_) u).trans_eq (Real.exp_nat_mul _ m)
  have hv_pos : 0 < vecNormSq v := lt_of_le_of_ne (vecNormSq_nonneg v) (Ne.symm hv); let a : Fin m → ℝ := fun i => v i / Real.sqrt (vecNormSq v)
  have ha : vecNormSq a = 1 := by unfold vecNormSq a; simp_rw [div_pow, Real.sq_sqrt hv_pos.le, ← Finset.sum_div]; exact div_self hv
  let X : RadVec m → ℝ := fun r => (∑ i : Fin m, radSign (r i) * a i) ^ 2; simp_rw [radRow_scaled_dot_eq hm hσ hv_pos]
  have hsum_le : unifExpect (fun r : RadVec m => Real.exp ((-lam) * X r)) ≤ 1 + (-lam) * unifExpect X + (lam ^ 2 / 2) * unifExpect (fun r => (X r) ^ 2) := by
    refine (unifExpect_mono fun r => (by rw [neg_mul]; exact (real_exp_neg_le_one_sub_add_half_sq (mul_nonneg hlam0 (sq_nonneg _))).trans_eq (by ring) :
      Real.exp ((-lam) * X r) ≤ 1 + (-lam) * X r + (lam ^ 2 / 2) * (X r) ^ 2)).trans_eq ?_
    rw [unifExpect_add, unifExpect_add, unifExpect_const, unifExpect_const_mul, unifExpect_const_mul]
  have hX1 : unifExpect X = 1 := (radVec_second_moment_dot a).trans ha
  have hX2 : unifExpect (fun r => (X r) ^ 2) ≤ 3 := by simpa [X, ← pow_mul, ha] using radVec_khintchine_fourth_moment_le a
  exact hsum_le.trans ((by rw [hX1]; nlinarith [sq_nonneg lam] : 1 + (-lam) * unifExpect X + (lam ^ 2 / 2) * unifExpect (fun r => (X r) ^ 2) ≤
    (-lam + (3 / 2 : ℝ) * lam ^ 2) + 1).trans (Real.add_one_le_exp _))
theorem radMatrix_normRatio_twoSided_tail_le {m : ℕ} {σ ε : ℝ} (hσ : 0 < σ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (u : Fin m → ℝ) :
    unifProb (fun w : Fin m → RadVec m => 1 + ε ≤ stepNormRatio m σ w u) ≤ Real.exp (-((m : ℝ) * ε ^ 2 / 12)) ∧
    unifProb (fun w : Fin m → RadVec m => stepNormRatio m σ w u ≤ 1 - ε) ≤ Real.exp (-((m : ℝ) * ε ^ 2 / 6)) := by
  refine ⟨?_, ?_⟩
  · refine (unifProb_chernoff_exp_le (fun w => stepNormRatio m σ w u) (mul_nonneg (by linarith : 0 ≤ ε / 6) (Nat.cast_nonneg m))).trans ?_
    have h1 := ((radMatrix_normRatio_upper_mgf_le hσ (by linarith : 0 ≤ ε / 6) (by linarith) u).trans_eq (Real.exp_nat_mul _ m).symm)
    refine (mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using h1)
      (Real.exp_pos _).le).trans ?_; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (le_of_eq (by ring))
  · simp_rw [show ∀ w : Fin m → RadVec m, (stepNormRatio m σ w u ≤ 1 - ε) ↔ (-(1 - ε) ≤ -stepNormRatio m σ w u) from fun _ => neg_le_neg_iff.symm]
    refine (unifProb_chernoff_exp_le (fun w => -stepNormRatio m σ w u) (mul_nonneg (by linarith : 0 ≤ ε / 3) (Nat.cast_nonneg m))).trans ?_
    have h2 := ((radMatrix_normRatio_neg_mgf_le hσ (by linarith : 0 ≤ ε / 3) u).trans_eq (Real.exp_nat_mul _ m).symm)
    refine (mul_le_mul_of_nonneg_left (by simpa [mul_neg, neg_mul, mul_assoc] using h2)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (le_of_eq (by ring))
private lemma clamped_sq_exp_mgf_le {m : ℕ} {σ α : ℝ} (hσ : 0 < σ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 192) (u : Fin m → ℝ) :
    unifExpect (fun w : Fin m → RadVec m => Real.exp (4 * α * (m : ℝ) * (clampRatio (stepNormRatio m σ w u) - 1) ^ 2)) ≤ Real.exp (576 * α) := by
  classical
  let R := fun w => stepNormRatio m σ w u; let T := fun w => clampRatio (R w); let c : ℝ := 48 * α
  let U := fun w => (m : ℝ) * (T w - 1) ^ 2 / 12; let g : ℕ → ℝ := fun s => c * Real.exp c * Real.exp (c * (s : ℝ))
  have hU_bdd : ∀ w, 0 ≤ U w ∧ U w ≤ (m : ℝ) := fun w => ⟨by dsimp [U]; positivity, by
    have := clampRatio_mem (R w); have : (T w - 1) ^ 2 ≤ 1 := (by nlinarith); dsimp [U]; nlinarith⟩
  have hslice : ∀ w, Real.exp (4 * α * (m : ℝ) * (T w - 1) ^ 2) ≤ 1 + ∑ s ∈ Finset.range (m + 1), g s * (if (s : ℝ) ≤ U w then (1 : ℝ) else 0) := fun w => by
    rw [show 4 * α * (m : ℝ) * (T w - 1) ^ 2 = c * U w by dsimp [c, U]; ring]
    let k0 := Nat.floor (U w); let F : ℕ → ℝ := fun s => g s * (if (s : ℝ) ≤ U w then (1 : ℝ) else 0)
    have htele := Finset.sum_range_sub (fun s : ℕ => Real.exp (c * (s : ℝ))) (k0 + 1)
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, Nat.cast_add, Nat.cast_one] at htele
    have hs1 : ∑ s ∈ Finset.range (k0 + 1), (Real.exp (c * ((s : ℝ) + 1)) - Real.exp (c * (s : ℝ))) ≤ ∑ s ∈ Finset.range (k0 + 1), F s :=
      Finset.sum_le_sum fun s hs => by
        have hsU : (s : ℝ) ≤ U w := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))).trans (Nat.floor_le (hU_bdd w).1)
        simp only [F, hsU, ↓reduceIte, mul_one, g, show c * ((s : ℝ) + 1) = c * (s : ℝ) + c by ring, Real.exp_add]
        nlinarith [real_exp_sub_one_le_mul_exp c, Real.exp_pos (c * (s : ℝ))]
    have hs2 := Finset.sum_le_sum_of_subset_of_nonneg (f := F) (Finset.range_mono (Nat.succ_le_succ (Nat.floor_le_of_le (hU_bdd w).2))) fun _ _ _ => by dsimp [F, g]; positivity
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (U w)).le (by dsimp [c]; linarith))).trans (by linarith)
  have hprob_U : ∀ s : ℕ, unifProb (fun w => (s : ℝ) ≤ U w) ≤ 2 * Real.exp (-(s : ℝ)) := fun s => by
    rcases eq_or_ne s 0 with rfl | hs0
    · simp; exact (unifProb_le_one _).trans (by norm_num)
    · by_cases hsm : (m : ℝ) < 12 * (s : ℝ)
      · have hfal : ∀ w, ¬ ((s : ℝ) ≤ U w) := fun w hw => by
          have := clampRatio_mem (R w); have hsq : (T w - 1) ^ 2 ≤ 1 := (by nlinarith); dsimp [U] at hw; nlinarith
        rw [unifProb_eq_zero_of_false hfal]; positivity
      · have hm_pos : (0 : ℝ) < m := by have : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0); linarith [not_lt.mp hsm]
        set ε := Real.sqrt (12 * (s : ℝ) / (m : ℝ)); have hε_sq : ε ^ 2 = 12 * (s : ℝ) / (m : ℝ) := Real.sq_sqrt (by positivity)
        have hcov : ∀ w, (s : ℝ) ≤ U w → 1 + ε ≤ R w ∨ R w ≤ 1 - ε := fun w hw => by
          have hsq : ε ^ 2 ≤ (T w - 1) ^ 2 := by rw [hε_sq, div_le_iff₀ hm_pos]; dsimp [U] at hw; linarith
          have habs : ε ≤ |T w - 1| := (Real.sqrt_sq (Real.sqrt_nonneg _)).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq_eq_abs _))
          rcases le_abs.mp (habs.trans (abs_clampRatio_sub_one_le (R w))) with hp | hn; exacts [Or.inl (by linarith), Or.inr (by linarith)]
        have h2s := radMatrix_normRatio_twoSided_tail_le hσ (Real.sqrt_nonneg _) ((Real.sqrt_le_sqrt ((div_le_one hm_pos).mpr (not_lt.mp hsm))).trans_eq (by simp)) u
        have h12 : -((m : ℝ) * ε ^ 2 / 12) = -(s : ℝ) := by rw [hε_sq]; field_simp [hm_pos.ne']
        have h6 : -((m : ℝ) * ε ^ 2 / 6) ≤ -(s : ℝ) := by linarith
        exact (unifProb_mono hcov).trans ((unifProb_or_le _ _).trans (by linarith [h2s.1.trans_eq (congrArg Real.exp h12), h2s.2.trans (Real.exp_le_exp.mpr h6)]))
  set r := Real.exp (c - 1); have hr_le : r ≤ 4 / 7 := by
    have h := (by dsimp [c]; linarith : (7 / 4 : ℝ) ≤ (1 - c) + 1).trans (Real.add_one_le_exp (1 - c))
    rw [show r = (Real.exp (1 - c))⁻¹ by dsimp [r]; rw [← Real.exp_neg, show -(1 - c) = c - 1 by ring], inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]; linarith
  have hgeom : ∑ s ∈ Finset.range (m + 1), r ^ s ≤ 7 / 3 := by
    have hs : (1 - r) * ∑ s ∈ Finset.range (m + 1), r ^ s = 1 - r ^ (m + 1) := by linarith [mul_geom_sum r (m + 1)]
    nlinarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.range (m + 1)) => pow_nonneg (Real.exp_pos (c - 1)).le s, pow_nonneg (Real.exp_pos (c - 1)).le (m + 1)]
  have hexp_c : Real.exp c ≤ 4 / 3 := by dsimp [c] at *; have := real_exp_le_one_add_sq_of_le_one (by linarith : 48 * α ≤ 1); nlinarith [sq_nonneg α]
  have h1 : unifExpect (fun w => Real.exp (4 * α * (m : ℝ) * (T w - 1) ^ 2)) ≤ 1 + 2 * c * Real.exp c * ∑ s ∈ Finset.range (m + 1), r ^ s := by
    refine (unifExpect_mono hslice).trans ?_; rw [unifExpect_add, unifExpect_const]; refine add_le_add le_rfl ?_
    unfold unifExpect; rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc, show (∑ w : Fin m → RadVec m, if (s : ℝ) ≤ U w then (1 : ℝ) else 0) /
        (Fintype.card (Fin m → RadVec m) : ℝ) = unifProb (fun w => (s : ℝ) ≤ U w) from unifExpect_ite_one _]
    refine (mul_le_mul_of_nonneg_left (hprob_U s) (by dsimp [g]; positivity)).trans_eq ?_
    dsimp [g, r]; rw [← Real.exp_nat_mul, show (s : ℝ) * (c - 1) = c * (s : ℝ) + -(s : ℝ) by ring, Real.exp_add]; ring
  have h2c := mul_le_mul (mul_le_mul_of_nonneg_left hexp_c (by dsimp [c]; positivity : 0 ≤ 2 * c)) hgeom
    (Finset.sum_nonneg fun _ _ => pow_nonneg (Real.exp_pos _).le _) (by positivity)
  exact h1.trans ((by dsimp [c] at h2c; linarith : 1 + 2 * c * Real.exp c * ∑ s ∈ Finset.range (m + 1), r ^ s ≤ 576 * α + 1).trans (Real.add_one_le_exp _))
theorem radMatrix_clampedLog_mgf_le {m : ℕ} {σ α : ℝ} (hσ : 0 < σ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 192) (u : Fin m → ℝ) :
    unifExpect (fun w : Fin m → RadVec m => Real.exp (α * (m : ℝ) * (-Real.log (clampRatio (stepNormRatio m σ w u))))) ≤
      (Real.exp (3 * α ^ 2)) ^ m * Real.exp (288 * α) * (1 + (1 / 2 : ℝ) * Real.exp (-((m : ℝ) / 12))) := by
  let R := fun w => stepNormRatio m σ w u; let T := fun w => clampRatio (R w)
  let X := fun w => Real.exp (-(α * (m : ℝ) * (T w - 1))); let Y := fun w => Real.exp (2 * α * (m : ℝ) * (T w - 1) ^ 2)
  have hpt_XY : ∀ w, Real.exp (α * (m : ℝ) * (-Real.log (T w))) ≤ X w * Y w := fun w => by
    have hTm := clampRatio_mem (R w); exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_log_le_of_mem_half_two hTm.1 hTm.2) (mul_nonneg hα0 (Nat.cast_nonneg m)))).trans_eq
      (by dsimp [X, Y]; rw [← Real.exp_add]; exact congrArg Real.exp (by ring))
  have hF1_pt : ∀ w, (X w) ^ 2 ≤ Real.exp (2 * α * (m : ℝ)) * Real.exp (-(2 * α * (m : ℝ) * R w)) + (if 2 < R w then (1 : ℝ) else 0) := fun w => by
    rw [show (X w) ^ 2 = Real.exp (-(2 * α * (m : ℝ) * (T w - 1))) by dsimp [X]; rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by push_cast; ring)]
    rw [show Real.exp (2 * α * (m : ℝ)) * Real.exp (-(2 * α * (m : ℝ) * R w)) = Real.exp (-(2 * α * (m : ℝ) * (R w - 1))) by rw [← Real.exp_add]; exact congrArg Real.exp (by ring)]
    by_cases h2 : 2 < R w
    · have hT2 : T w = 2 := by dsimp [T, clampRatio]; rw [min_eq_right h2.le, max_eq_right (by norm_num)]
      simp only [h2, ↓reduceIte, hT2]; linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(2 * α * (m : ℝ) * (2 - 1)) ≤ 0), Real.exp_pos (-(2 * α * (m : ℝ) * (R w - 1)))]
    · push Not at h2; simp only [not_lt.mpr h2, ↓reduceIte, add_zero]
      have hTR : R w ≤ T w := by dsimp [T, clampRatio]; rw [min_eq_left h2]; exact le_max_right _ _
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (sub_le_sub_right hTR 1) (by positivity)))
  have hF1 : unifExpect (fun w => (X w) ^ 2) ≤ Real.exp (6 * (m : ℝ) * α ^ 2) * (1 + Real.exp (-((m : ℝ) / 12))) := by
    have h1 := unifExpect_mono hF1_pt; rw [unifExpect_add, unifExpect_const_mul, unifExpect_ite_one] at h1
    have hterm1 := (mul_le_mul_of_nonneg_left ((radMatrix_normRatio_neg_mgf_le hσ (by linarith : 0 ≤ 2 * α) u).trans_eq (Real.exp_nat_mul _ m).symm) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; exact congrArg Real.exp (by ring) : Real.exp (2 * α * (m : ℝ)) * Real.exp ((m : ℝ) * (-(2 * α) + (3 / 2 : ℝ) * (2 * α) ^ 2)) = Real.exp (6 * (m : ℝ) * α ^ 2))
    have hterm2 := (unifProb_mono fun w (hw : 2 < R w) => by linarith : unifProb (fun w => 2 < R w) ≤ unifProb (fun w => 1 + 1 ≤ R w)).trans
      (by simpa using (radMatrix_normRatio_twoSided_tail_le hσ zero_le_one le_rfl u).1)
    nlinarith [Real.one_le_exp (by positivity : 0 ≤ 6 * (m : ℝ) * α ^ 2), Real.exp_pos (-((m : ℝ) / 12))]
  have hF2 : unifExpect (fun w => (Y w) ^ 2) ≤ Real.exp (576 * α) := by
    simpa [Y, ← Real.exp_nat_mul, show (2 : ℝ) * (2 * α * (m : ℝ) * (T _ - 1) ^ 2) = 4 * α * (m : ℝ) * (T _ - 1) ^ 2 by ring] using clamped_sq_exp_mgf_le hσ hα0 hα1 u
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  calc (unifExpect (fun w => Real.exp (α * (m : ℝ) * (-Real.log (T w))))) ^ 2
      ≤ (unifExpect (fun w => X w * Y w)) ^ 2 := pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Nat.cast_nonneg _)) (unifExpect_mono hpt_XY) 2
    _ ≤ unifExpect (fun w => (X w) ^ 2) * unifExpect (fun w => (Y w) ^ 2) := unifExpect_cauchy_schwarz X Y
    _ ≤ Real.exp (6 * (m : ℝ) * α ^ 2) * (1 + Real.exp (-((m : ℝ) / 12))) * Real.exp (576 * α) :=
        mul_le_mul hF1 hF2 (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    _ ≤ ((Real.exp (3 * α ^ 2)) ^ m * Real.exp (288 * α) * (1 + (1 / 2 : ℝ) * Real.exp (-((m : ℝ) / 12)))) ^ 2 := by
        have hsq : Real.exp (6 * (m : ℝ) * α ^ 2) * Real.exp (576 * α) =
            ((Real.exp (3 * α ^ 2)) ^ m * Real.exp (288 * α)) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1 <;> exact congrArg Real.exp (by push_cast; ring)
        rw [mul_right_comm (Real.exp (6 * (m : ℝ) * α ^ 2)), mul_pow, ← hsq]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (Real.exp (-((m : ℝ) / 12)))]) (by positivity)
end
end Paper.Library.CoherentFitting.RandomEnsemble.MultihopMGFPrimitives
