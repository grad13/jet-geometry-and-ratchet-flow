module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
public import Paper.Library.CoherentFitting.RandomEnsemble.EpsilonNetQuantization

/-!
# `Paper.Library.CoherentFitting.RandomEnsemble.SharpOpNormFour` — Sharp `4 σ` Square Rademacher Operator Norm

Pure-Mathlib (`v4.35.0`), limit-free and elementary proof that an `m × m`
i.i.d. Rademacher matrix `W = radMatrix m m σ ω` satisfies `‖W‖_op ≤ 4 σ` and `‖Wᵀ‖_op ≤ 4 σ`
simultaneously with failure probability at most `exp (-m / 2)` (`radMatrix_opNorm_le_four_prob`).

Proof structure:
1. One-sided `1/16`-contraction on the finite integer grid `gridSet16 m` (`∑ q_i² ≤ 256 m`),
   giving `‖W‖_op, ‖Wᵀ‖_op ≤ (16/15) M + σ / 16 = 4 σ` for `M = (945/256) σ`.
2. Sharp `ℓ₂`-tilted cardinality bound (`β = 1/512`) reducing `|gridSet16 m|` to the
   one-dimensional Gaussian sum `∑_{k ∈ ℤ} exp (-k² / 512) ≤ 47`, proved elementarily via the
   cubic Taylor lower bound `1 + x + x²/2 + x³/6 ≤ exp x`.
3. Union bound with the elementary quadratic Rademacher MGF at `α = 4/9` (`1 / √(1 - 2α) = 3`),
   yielding failure probability `≤ (exp (1/2) * 141)^m * exp (-(99225/16384) m) ≤ exp (-m / 2)`.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm frobSq)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le dotProduct_le_vecNorm_mul)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Finite `g = 16` Integer Grid & One-Sided `1/16`-Contraction -/

private def tZero (x : ℝ) : ℤ := if 0 ≤ x then Int.floor x else -Int.floor (-x)
private lemma tZero_bounds (x : ℝ) : |(tZero x : ℝ)| ≤ |x| ∧ |x - (tZero x : ℝ)| ≤ 1 := by
  unfold tZero; by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte]
    have hf : (0 : ℝ) ≤ (Int.floor x : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hx
    rw [abs_of_nonneg hf, abs_of_nonneg hx, abs_of_nonneg (by linarith [Int.floor_le x])]
    exact ⟨Int.floor_le x, by linarith [Int.lt_floor_add_one x]⟩
  · simp only [hx, ↓reduceIte, Int.cast_neg]
    have hf : (0 : ℝ) ≤ (Int.floor (-x) : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (by linarith)
    rw [abs_neg, abs_of_nonneg hf, abs_of_neg (lt_of_not_ge hx),
      show x - -(Int.floor (-x) : ℝ) = -((-x) - (Int.floor (-x) : ℝ)) by ring,
      abs_neg, abs_of_nonneg (by linarith [Int.floor_le (-x)])]
    exact ⟨Int.floor_le (-x), by linarith [Int.lt_floor_add_one (-x)]⟩

private def gridSet16 (m : ℕ) : Finset (Fin m → ℤ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.Icc (-(16 * (m : ℤ))) (16 * (m : ℤ))).filter
    (fun q => (∑ i : Fin m, (q i) ^ 2) ≤ 256 * (m : ℤ))
private def gridVec16 {m : ℕ} (q : Fin m → ℤ) : Fin m → ℝ :=
  fun i => (q i : ℝ) / (16 * Real.sqrt (m : ℝ))

private lemma grid_quantize_mem_and_err16 {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ)
    (hu : vecNormSq u ≤ 1) : ∃ q ∈ gridSet16 m, vecNorm (u - gridVec16 q) ≤ 1 / 16 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  let q : Fin m → ℤ := fun i => tZero (16 * Real.sqrt (m : ℝ) * u i)
  have hq_abs : ∀ i : Fin m, |(q i : ℝ)| ≤ 16 * Real.sqrt (m : ℝ) * |u i| := fun i => by
    have h1 := (tZero_bounds (16 * Real.sqrt (m : ℝ) * u i)).1
    rwa [abs_mul, abs_of_pos (by positivity : 0 < 16 * Real.sqrt (m : ℝ))] at h1
  have hq_sq_sum : ∑ i : Fin m, (q i : ℝ) ^ 2 ≤ 256 * (m : ℝ) :=
    calc ∑ i : Fin m, (q i : ℝ) ^ 2 = ∑ i : Fin m, |(q i : ℝ)| ^ 2 := Finset.sum_congr rfl fun _ _ => (sq_abs _).symm
      _ ≤ ∑ i : Fin m, (16 * Real.sqrt (m : ℝ) * |u i|) ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hq_abs i) 2
      _ = 256 * (m : ℝ) * vecNormSq u := by
            unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le, sq_abs]; ring
      _ ≤ 256 * (m : ℝ) := mul_le_of_le_one_right (by positivity) hu
  have hq_mem : q ∈ gridSet16 m := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_,
      by exact_mod_cast hq_sq_sum⟩
    have hi_sq : |(q i : ℝ)| ^ 2 ≤ (16 * (m : ℝ)) ^ 2 := by
      rw [sq_abs]
      nlinarith [hm_ge1, (Finset.single_le_sum (fun k _ => sq_nonneg (q k : ℝ)) (Finset.mem_univ i)).trans hq_sq_sum]
    exact abs_le.mp (by exact_mod_cast (by nlinarith [abs_nonneg (q i : ℝ)] : |(q i : ℝ)| ≤ 16 * (m : ℝ)) : |q i| ≤ 16 * (m : ℤ))
  have hsq : vecNormSq (u - gridVec16 q) ≤ (1 / 16 : ℝ) ^ 2 := by
    unfold vecNormSq gridVec16
    have hpt : ∀ i : Fin m, (u i - (q i : ℝ) / (16 * Real.sqrt (m : ℝ))) ^ 2 ≤ 1 / (256 * (m : ℝ)) := fun i => by
      have hb := (tZero_bounds (16 * Real.sqrt (m : ℝ) * u i)).2
      rw [show u i - (q i : ℝ) / (16 * Real.sqrt (m : ℝ)) =
          (16 * Real.sqrt (m : ℝ) * u i - (q i : ℝ)) / (16 * Real.sqrt (m : ℝ)) by field_simp [hsqrt_pos.ne'],
        div_pow, mul_pow, Real.sq_sqrt hm_pos.le]
      have hsq1 : (16 * Real.sqrt (m : ℝ) * u i - (q i : ℝ)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq (by norm_num)
      exact (div_le_div_of_nonneg_right hsq1 (by positivity)).trans_eq (by norm_num)
    exact (Finset.sum_le_sum fun i _ => hpt i).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hm_pos.ne']; ring)
  exact ⟨q, hq_mem, (Real.sqrt_le_sqrt hsq).trans_eq (by norm_num)⟩

private lemma opNorm_of_one_sided_grid_bound16 {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hgrid : ∀ q ∈ gridSet16 m, vecNorm (A *ᵥ gridVec16 q) ≤ M) :
    (∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ ((16 / 15 : ℝ) * M + Real.sqrt (frobSq A) / (16 : ℝ) ^ m) * vecNorm u) ∧
      (∀ v : Fin m → ℝ, vecNorm (Aᵀ *ᵥ v) ≤ ((16 / 15 : ℝ) * M + Real.sqrt (frobSq A) / (16 : ℝ) ^ m) * vecNorm v) := by
  have dual_of_primal : ∀ {B : ℝ}, 0 ≤ B → (∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ B * vecNorm u) →
      ∀ v : Fin m → ℝ, vecNorm (Aᵀ *ᵥ v) ≤ B * vecNorm v := fun {B} hB hBu v => by
    by_cases hv0 : vecNorm (Aᵀ *ᵥ v) = 0
    · rw [hv0]; exact mul_nonneg hB (vecNorm_nonneg v)
    · have hpos : 0 < vecNorm (Aᵀ *ᵥ v) := lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm hv0)
      have hdot : vecNormSq (Aᵀ *ᵥ v) = v ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ v)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; simp [vecNormSq, dotProduct, sq]
      have hle : vecNorm (Aᵀ *ᵥ v) ^ 2 ≤ (B * vecNorm v) * vecNorm (Aᵀ *ᵥ v) := by
        rw [sq_vecNorm, hdot]; refine (dotProduct_le_vecNorm_mul v _).trans ?_
        linarith [mul_le_mul_of_nonneg_left (hBu (Aᵀ *ᵥ v)) (vecNorm_nonneg v)]
      exact le_of_mul_le_mul_right (by simpa [sq] using hle) hpos
  have hfrob : ∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ Real.sqrt (frobSq A) * vecNorm u := fun u => by
    have hsq : vecNormSq (A *ᵥ u) ≤ frobSq A * vecNormSq u := by
      unfold vecNormSq frobSq; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ => ?_
      simpa [Matrix.mulVec, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) u
    have hrt := Real.sqrt_le_sqrt hsq
    have hnn : 0 ≤ frobSq A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rwa [Real.sqrt_mul hnn, ← sq_vecNorm u, Real.sqrt_sq (vecNorm_nonneg u)] at hrt
  have hstep : ∀ {B : ℝ}, 0 ≤ B → (∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ B * vecNorm u) →
      ∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ (M + B / 16) * vecNorm u := fun {B} hB hBu u => by
    by_cases hu0 : vecNorm u = 0
    · have hu_eq : u = 0 := funext fun i => sq_eq_zero_iff.mp (le_antisymm
        ((Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i)).trans_eq
          (by change vecNormSq u = 0; rw [← sq_vecNorm, hu0, zero_pow (by decide)])) (sq_nonneg _))
      subst hu_eq; simp [Matrix.mulVec_zero, vecNorm, vecNormSq]
    · have hu_pos : 0 < vecNorm u := lt_of_le_of_ne (vecNorm_nonneg u) (Ne.symm hu0)
      let u₁ : Fin m → ℝ := (1 / vecNorm u) • u
      have hu1_norm : vecNormSq u₁ ≤ 1 := by
        rw [← sq_vecNorm, vecNorm_smul, abs_of_pos (one_div_pos.mpr hu_pos), one_div_mul_cancel hu_pos.ne', one_pow]
      obtain ⟨q, hq_mem, hq_err⟩ := grid_quantize_mem_and_err16 hm u₁ hu1_norm
      have htri : vecNorm (A *ᵥ u₁) ≤ vecNorm (A *ᵥ gridVec16 q) + vecNorm (A *ᵥ (u₁ - gridVec16 q)) := by
        rw [show A *ᵥ u₁ = A *ᵥ gridVec16 q + A *ᵥ (u₁ - gridVec16 q) by rw [← Matrix.mulVec_add, add_sub_cancel]]
        exact vecNorm_add_le _ _
      have hrem : vecNorm (A *ᵥ (u₁ - gridVec16 q)) ≤ B / 16 :=
        (hBu (u₁ - gridVec16 q)).trans (by nlinarith [vecNorm_nonneg (u₁ - gridVec16 q)])
      have hu1_ub : vecNorm (A *ᵥ u₁) ≤ M + B / 16 := by linarith [hgrid q hq_mem]
      rw [show A *ᵥ u₁ = (1 / vecNorm u) • (A *ᵥ u) from Matrix.mulVec_smul A _ u,
        vecNorm_smul, abs_of_pos (one_div_pos.mpr hu_pos), one_div_mul_eq_div] at hu1_ub
      exact (div_le_iff₀ hu_pos).mp hu1_ub
  let Bseq : ℕ → ℝ := fun k => (16 / 15 : ℝ) * M * (1 - 1 / (16 : ℝ) ^ k) + Real.sqrt (frobSq A) / (16 : ℝ) ^ k
  have hB_ind : ∀ k : ℕ, 0 ≤ Bseq k ∧ ∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ Bseq k * vecNorm u := fun k => by
    induction k with
    | zero => exact ⟨by dsimp [Bseq]; simp [Real.sqrt_nonneg], fun u => by simpa [Bseq] using hfrob u⟩
    | succ k ih =>
      rw [show Bseq (k + 1) = M + Bseq k / 16 by dsimp [Bseq]; rw [pow_succ]; ring]
      exact ⟨by linarith [ih.1], hstep ih.1 ih.2⟩
  have hle_B : Bseq m ≤ (16 / 15 : ℝ) * M + Real.sqrt (frobSq A) / (16 : ℝ) ^ m := by
    dsimp [Bseq]; linarith [show 0 ≤ (16 / 15 : ℝ) * M * (1 / (16 : ℝ) ^ m) by positivity]
  have hprimal : ∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ ((16 / 15 : ℝ) * M + Real.sqrt (frobSq A) / (16 : ℝ) ^ m) * vecNorm u :=
    fun u => ((hB_ind m).2 u).trans (mul_le_mul_of_nonneg_right hle_B (vecNorm_nonneg u))
  exact ⟨hprimal, dual_of_primal (by positivity) hprimal⟩

private lemma sqrt_nat_div_sixteen_pow_le_sixteenth {m : ℕ} (hm : 0 < m) :
    Real.sqrt (m : ℝ) / (16 : ℝ) ^ m ≤ 1 / 16 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hnat : k + 1 ≤ 256 ^ k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; have := Nat.one_le_pow k 256 (by decide); omega
  have hreal : ((k + 1 : ℕ) : ℝ) ≤ ((16 : ℝ) ^ k) ^ 2 := by
    calc ((k + 1 : ℕ) : ℝ) ≤ (256 : ℝ) ^ k := by exact_mod_cast hnat
      _ = ((16 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hrt : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ (16 : ℝ) ^ k := (Real.sqrt_le_sqrt hreal).trans_eq (Real.sqrt_sq (by positivity))
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-! ## Section 2 — Elementary Cubic Taylor Bound & `ℓ₂`-Tilted Grid Cardinality -/

private lemma exp_ge_deg3 {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have hsum : ∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ) = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  linarith [Real.sum_le_exp_of_nonneg hx 4]

private lemma exp_neg_le_of_deg3 {x r : ℝ} (hx : 0 ≤ x)
    (hr : 1 ≤ r * (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) : Real.exp (-x) ≤ r := by
  have hr_nn : 0 ≤ r := by nlinarith [show 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 by positivity]
  have h2 := mul_le_mul_of_nonneg_right (hr.trans (mul_le_mul_of_nonneg_left (exp_ge_deg3 hx) hr_nn)) (Real.exp_pos (-x)).le
  rwa [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2

private lemma sum_Icc_split {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc a c, f n = (∑ n ∈ Finset.Icc a b, f n) + ∑ n ∈ Finset.Icc (b + 1) c, f n := by
  have hunion : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega)]

private lemma sum_block5_le (a b : ℕ) (hab : b = a + 4) {r : ℝ}
    (hr : 1 ≤ r * (1 + (a : ℝ) ^ 2 / 512 + ((a : ℝ) ^ 2 / 512) ^ 2 / 2 + ((a : ℝ) ^ 2 / 512) ^ 3 / 6)) :
    ∑ n ∈ Finset.Icc a b, Real.exp (-((n : ℝ) ^ 2 / 512)) ≤ 5 * r := by
  subst hab
  have ha : Real.exp (-((a : ℝ) ^ 2 / 512)) ≤ r := exp_neg_le_of_deg3 (by positivity) hr
  calc ∑ n ∈ Finset.Icc a (a + 4), Real.exp (-((n : ℝ) ^ 2 / 512))
      ≤ ∑ _n ∈ Finset.Icc a (a + 4), r := Finset.sum_le_sum fun n hn => by
        have hsq : (a : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg a)
          (by exact_mod_cast (Finset.mem_Icc.mp hn).1) 2
        exact (Real.exp_le_exp.mpr (by linarith)).trans ha
    _ = 5 * r := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show a + 4 + 1 - a = 5 by omega]; norm_num

private lemma sum_Icc_tail61_le (M : ℕ) : ∑ n ∈ Finset.Icc 61 M, Real.exp (-((n : ℝ) ^ 2 / 512)) ≤ 3 / 40 := by
  have he7 : Real.exp (-7 : ℝ) ≤ 1 / 80 := exp_neg_le_of_deg3 (by norm_num) (by norm_num)
  have he15 : Real.exp (-(1 / 5 : ℝ)) ≤ 5 / 6 := by
    have h := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (1 / 5 : ℝ)] : (6 / 5 : ℝ) ≤ Real.exp (1 / 5 : ℝ)) (Real.exp_pos (-(1 / 5 : ℝ))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h; linarith
  have hgeom : ∀ N : ℕ, ∑ j ∈ Finset.range N, (5 / 6 : ℝ) ^ j = 6 * (1 - (5 / 6 : ℝ) ^ N) := by
    intro N; induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hshift : ∀ N : ℕ, ∑ n ∈ Finset.Icc 61 (60 + N), Real.exp (-((n : ℝ) ^ 2 / 512)) =
      ∑ j ∈ Finset.range N, Real.exp (-(((61 + j : ℕ) : ℝ) ^ 2 / 512)) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [show 60 + (N + 1) = (60 + N) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_range_succ, ih, show 61 + N = 60 + N + 1 by omega]
  by_cases hM : M < 61
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · set N := M - 60; have hMN : M = 60 + N := by omega
    rw [hMN, hshift N]
    calc ∑ j ∈ Finset.range N, Real.exp (-(((61 + j : ℕ) : ℝ) ^ 2 / 512))
        ≤ ∑ j ∈ Finset.range N, (1 / 80 : ℝ) * (5 / 6 : ℝ) ^ j := Finset.sum_le_sum fun j _ => by
            have hexp : -(((61 + j : ℕ) : ℝ) ^ 2 / 512) ≤ -7 + (j : ℝ) * (-(1 / 5 : ℝ)) := by
              push_cast; nlinarith [sq_nonneg (j : ℝ), Nat.cast_nonneg (α := ℝ) j]
            exact (Real.exp_le_exp.mpr hexp).trans <| by
              rw [Real.exp_add, Real.exp_nat_mul]
              exact mul_le_mul he7 (pow_le_pow_left₀ (Real.exp_pos _).le he15 j) (pow_nonneg (Real.exp_pos _).le j) (by norm_num)
      _ = (1 / 80 : ℝ) * (6 * (1 - (5 / 6 : ℝ) ^ N)) := by rw [← Finset.mul_sum, hgeom N]
      _ ≤ 3 / 40 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 6) N]

private lemma gaussian_sum_512_le (K : ℕ) :
    ∑ z ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), Real.exp (-((z : ℝ) ^ 2 / 512)) ≤ 47 := by
  let f : ℕ → ℝ := fun n => Real.exp (-((n : ℝ) ^ 2 / 512))
  have hsym : ∀ N : ℕ, ∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-((z : ℝ) ^ 2 / 512)) =
      1 + 2 * ∑ n ∈ Finset.Icc 1 N, f n := by
    intro N; induction N with
    | zero => simp [f]
    | succ N ih =>
      have h1 : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih, Finset.sum_Icc_succ_top (Nat.succ_pos N)]
      simp only [Int.cast_neg, Int.cast_natCast, neg_sq, f]; ring
  have h1_60 : ∑ n ∈ Finset.Icc 1 60, f n ≤ 45 / 2 := by
    rw [sum_Icc_split (a := 1) (b := 55) (c := 60) (by decide) (by decide),
      sum_Icc_split (a := 1) (b := 50) (c := 55) (by decide) (by decide),
      sum_Icc_split (a := 1) (b := 45) (c := 50) (by decide) (by decide),
      sum_Icc_split (a := 1) (b := 40) (c := 45) (by decide) (by decide),
      sum_Icc_split (a := 1) (b := 35) (c := 40) (by decide) (by decide),
      sum_Icc_split (a := 1) (b := 30) (c := 35) (by decide) (by decide),
      sum_Icc_split (a := 1) (b := 25) (c := 30) (by decide) (by decide),
      sum_Icc_split (a := 1) (b := 20) (c := 25) (by decide) (by decide),
      sum_Icc_split (a := 1) (b := 15) (c := 20) (by decide) (by decide),
      sum_Icc_split (a := 1) (b := 10) (c := 15) (by decide) (by decide),
      sum_Icc_split (a := 1) (b := 5) (c := 10) (by decide) (by decide)]
    simp only [Nat.reduceAdd]; dsimp only [f]
    linarith [sum_block5_le 1 5 rfl (r := 1) (by norm_num), sum_block5_le 6 10 rfl (r := 47 / 50) (by norm_num),
      sum_block5_le 11 15 rfl (r := 79 / 100) (by norm_num), sum_block5_le 16 20 rfl (r := 61 / 100) (by norm_num),
      sum_block5_le 21 25 rfl (r := 43 / 100) (by norm_num), sum_block5_le 26 30 rfl (r := 7 / 25) (by norm_num),
      sum_block5_le 31 35 rfl (r := 9 / 50) (by norm_num), sum_block5_le 36 40 rfl (r := 11 / 100) (by norm_num),
      sum_block5_le 41 45 rfl (r := 7 / 100) (by norm_num), sum_block5_le 46 50 rfl (r := 1 / 25) (by norm_num),
      sum_block5_le 51 55 rfl (r := 3 / 100) (by norm_num), sum_block5_le 56 60 rfl (r := 1 / 50) (by norm_num)]
  have hsub : ∑ n ∈ Finset.Icc 1 K, f n ≤ ∑ n ∈ Finset.Icc 1 (max K 60), f n :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
      (Finset.mem_Icc.mp hn).2.trans (le_max_left K 60)⟩) (fun _ _ _ => (Real.exp_pos _).le)
  have ht : ∑ n ∈ Finset.Icc 61 (max K 60), f n ≤ 3 / 40 := sum_Icc_tail61_le (max K 60)
  have hsp := hsub.trans_eq (sum_Icc_split (by omega) (le_max_right K 60) f)
  simp only [Nat.reduceAdd] at hsp; rw [hsym K]; linarith [h1_60, ht, hsp]

private lemma gridSet16_card_le (m : ℕ) : ((gridSet16 m).card : ℝ) ≤ (Real.exp (1 / 2 : ℝ) * 47) ^ m := by
  let Box := Fintype.piFinset fun _ : Fin m => Finset.Icc (-(16 * (m : ℤ))) (16 * (m : ℤ))
  have hpt : ∀ q ∈ gridSet16 m, (1 : ℝ) ≤ Real.exp ((m : ℝ) / 2) * ∏ i : Fin m, Real.exp (-((q i : ℝ) ^ 2 / 512)) :=
    fun q hq => by
      have hsq : ∑ i : Fin m, (q i : ℝ) ^ 2 ≤ 256 * (m : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp ((m : ℝ) / 2 + ∑ i : Fin m, -((q i : ℝ) ^ 2 / 512)) :=
              Real.exp_le_exp.mpr (by rw [Finset.sum_neg_distrib, ← Finset.sum_div]; linarith)
        _ = Real.exp ((m : ℝ) / 2) * ∏ i : Fin m, Real.exp (-((q i : ℝ) ^ 2 / 512)) := by rw [Real.exp_add, Real.exp_sum]
  calc ((gridSet16 m).card : ℝ) = ∑ _q ∈ gridSet16 m, (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ Box, (Real.exp ((m : ℝ) / 2) * ∏ i : Fin m, Real.exp (-((q i : ℝ) ^ 2 / 512))) :=
          (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Box) (fun _ _ _ => by positivity))
    _ = Real.exp ((m : ℝ) / 2) * ∏ _i : Fin m, ∑ z ∈ Finset.Icc (-(16 * (m : ℤ))) (16 * (m : ℤ)), Real.exp (-((z : ℝ) ^ 2 / 512)) := by
          rw [← Finset.mul_sum]; congr 1
          exact (Finset.prod_univ_sum (t := fun _ : Fin m => Finset.Icc (-(16 * (m : ℤ))) (16 * (m : ℤ)))
            (f := fun _ z => Real.exp (-((z : ℝ) ^ 2 / 512)))).symm
    _ ≤ Real.exp ((m : ℝ) / 2) * (47 : ℝ) ^ m := mul_le_mul_of_nonneg_left (by
          rw [show (47 : ℝ) ^ m = ∏ _i : Fin m, (47 : ℝ) by simp]
          exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
            fun _ _ => by simpa only [Nat.cast_mul, Nat.cast_ofNat] using gaussian_sum_512_le (16 * m)) (Real.exp_pos _).le
    _ = (Real.exp (1 / 2 : ℝ) * 47) ^ m := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring

/-! ## Section 3 — Quadratic Rademacher MGF & Sharp `4 σ` Operator-Norm Theorem -/

private lemma rad_quad_step {β c z : ℝ} (hβ : 0 ≤ β) (hbc : 2 * β * c ^ 2 < 1) :
    (Real.exp (β * (z + c) ^ 2) + Real.exp (β * (z - c) ^ 2)) / 2 ≤
      Real.exp (β / (1 - 2 * β * c ^ 2) * z ^ 2) / Real.sqrt (1 - 2 * β * c ^ 2) := by
  set u : ℝ := 2 * β * c ^ 2; have h1u_pos : 0 < 1 - u := by linarith
  have hfac : (Real.exp (β * (z + c) ^ 2) + Real.exp (β * (z - c) ^ 2)) / 2 =
      Real.exp (β * z ^ 2 + β * c ^ 2) * ((Real.exp (2 * β * c * z) + Real.exp (-(2 * β * c * z))) / 2) := by
    rw [show β * (z + c) ^ 2 = (β * z ^ 2 + β * c ^ 2) + 2 * β * c * z by ring,
      show β * (z - c) ^ 2 = (β * z ^ 2 + β * c ^ 2) + -(2 * β * c * z) by ring,
      Real.exp_add (β * z ^ 2 + β * c ^ 2), Real.exp_add (β * z ^ 2 + β * c ^ 2)]; ring
  have hstep1 : (Real.exp (β * (z + c) ^ 2) + Real.exp (β * (z - c) ^ 2)) / 2 ≤
      Real.exp (β * (1 + u) * z ^ 2) * Real.exp (β * c ^ 2) := by
    rw [hfac]; refine (mul_le_mul_of_nonneg_left (rademacher_exp_avg_le_exp_half_sq (2 * β * c * z)) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [u]; ring
  have hcoeff : β * (1 + u) * z ^ 2 ≤ β / (1 - u) * z ^ 2 := mul_le_mul_of_nonneg_right
    (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by rw [le_div_iff₀ h1u_pos]; linarith [sq_nonneg u]) hβ) (sq_nonneg z)
  have hexp_c : Real.exp (β * c ^ 2) ≤ 1 / Real.sqrt (1 - u) := by
    have h2 : (1 - u) * Real.exp u ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)] : 1 - u ≤ Real.exp (-u)) (Real.exp_pos u).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    have h4 := Real.sqrt_le_sqrt (by rw [show 2 * (β * c ^ 2) = u by dsimp [u]; ring, le_div_iff₀ h1u_pos]; linarith :
      Real.exp (2 * (β * c ^ 2)) ≤ 1 / (1 - u))
    rwa [show 2 * (β * c ^ 2) = β * c ^ 2 + β * c ^ 2 by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le, one_div, Real.sqrt_inv, ← one_div] at h4
  exact hstep1.trans ((mul_le_mul (Real.exp_le_exp.mpr hcoeff) hexp_c (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq (by ring))

private lemma radVec_sq_exp_mgf_shift_le :
    ∀ (n : ℕ) (a : Fin n → ℝ) (α z : ℝ), 0 ≤ α → 2 * α * vecNormSq a < 1 →
      unifExpect (fun ω : RadVec n => Real.exp (α * (z + ∑ j : Fin n, radSign (ω j) * a j) ^ 2)) ≤
      Real.exp (α / (1 - 2 * α * vecNormSq a) * z ^ 2) / Real.sqrt (1 - 2 * α * vecNormSq a)
  | 0, a, α, z, _, _ => by
      have ha0 : vecNormSq a = 0 := by simp [vecNormSq]
      unfold unifExpect; simp_rw [Fin.sum_univ_zero, add_zero]
      rw [ha0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne']; simp
  | n + 1, a, α, z, hα, hαa => by
      let c : ℝ := a 0; let a' : Fin n → ℝ := fun j => a j.succ
      have hnorm : vecNormSq a = c ^ 2 + vecNormSq a' := by unfold vecNormSq; rw [Fin.sum_univ_succ]
      have hS'_lt : 2 * α * vecNormSq a' < 1 := by
        linarith [show 2 * α * vecNormSq a = 2 * α * c ^ 2 + 2 * α * vecNormSq a' by rw [hnorm]; ring,
          show 0 ≤ 2 * α * c ^ 2 by positivity]
      have hd_pos : 0 < 1 - 2 * α * vecNormSq a' := by linarith
      let β : ℝ := α / (1 - 2 * α * vecNormSq a')
      have h1bc : 1 - 2 * β * c ^ 2 = (1 - 2 * α * vecNormSq a) / (1 - 2 * α * vecNormSq a') := by
        dsimp [β]; rw [hnorm]; field_simp [hd_pos.ne']; ring
      let e : (Bool × RadVec n) ≃ RadVec (n + 1) :=
        { toFun := fun p => Fin.cons p.1 p.2, invFun := fun ω => (ω 0, Fin.tail ω),
          left_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (by funext j; simp [Fin.tail]),
          right_inv := fun ω => funext fun i => Fin.cases rfl (fun _ => rfl) i }
      let F : RadVec (n + 1) → ℝ := fun ω => Real.exp (α * (z + ∑ j : Fin (n + 1), radSign (ω j) * a j) ^ 2)
      have hsplit : unifExpect F = (unifExpect (fun ω' : RadVec n => F (Fin.cons true ω')) +
          unifExpect (fun ω' : RadVec n => F (Fin.cons false ω'))) / 2 := by
        unfold unifExpect
        have hsum_eq : ∑ ω : RadVec (n + 1), F ω =
            (∑ ω' : RadVec n, F (Fin.cons true ω')) + (∑ ω' : RadVec n, F (Fin.cons false ω')) := by
          rw [← e.sum_comp, Fintype.sum_prod_type,
            show (Finset.univ : Finset Bool) = {true, false} by ext b; cases b <;> simp, Finset.sum_pair (by decide)]; rfl
        rw [hsum_eq, show (Fintype.card (RadVec (n + 1)) : ℝ) = (2 : ℝ) ^ (n + 1) by simp [RadVec],
          show (Fintype.card (RadVec n) : ℝ) = (2 : ℝ) ^ n by simp [RadVec], pow_succ']; ring
      have hF_true : ∀ ω' : RadVec n, F (Fin.cons true ω') =
          Real.exp (α * ((z + c) + ∑ j : Fin n, radSign (ω' j) * a' j) ^ 2) := fun ω' => by
        dsimp [F, c, a']; rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, show radSign true = 1 by simp [radSign], one_mul]; congr 2; ring
      have hF_false : ∀ ω' : RadVec n, F (Fin.cons false ω') =
          Real.exp (α * ((z - c) + ∑ j : Fin n, radSign (ω' j) * a' j) ^ 2) := fun ω' => by
        dsimp [F, c, a']; rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, show radSign false = -1 by simp [radSign], neg_one_mul]; congr 2; ring
      change unifExpect F ≤ _; rw [hsplit]; simp_rw [hF_true, hF_false]
      have havg : (unifExpect (fun ω' : RadVec n => Real.exp (α * ((z + c) + ∑ j : Fin n, radSign (ω' j) * a' j) ^ 2)) +
          unifExpect (fun ω' : RadVec n => Real.exp (α * ((z - c) + ∑ j : Fin n, radSign (ω' j) * a' j) ^ 2))) / 2 ≤
          (1 / Real.sqrt (1 - 2 * α * vecNormSq a')) * ((Real.exp (β * (z + c) ^ 2) + Real.exp (β * (z - c) ^ 2)) / 2) :=
        (div_le_div_of_nonneg_right (add_le_add (radVec_sq_exp_mgf_shift_le n a' α (z + c) hα hS'_lt)
          (radVec_sq_exp_mgf_shift_le n a' α (z - c) hα hS'_lt)) zero_le_two).trans_eq (by dsimp [β]; ring)
      have hbc_lt : 2 * β * c ^ 2 < 1 := by linarith [div_pos (by linarith : 0 < 1 - 2 * α * vecNormSq a) hd_pos]
      refine havg.trans ((mul_le_mul_of_nonneg_left (rad_quad_step (div_nonneg hα hd_pos.le) hbc_lt) (by positivity)).trans_eq ?_)
      have hβ_div : β / (1 - 2 * β * c ^ 2) = α / (1 - 2 * α * vecNormSq a) := by
        rw [h1bc]; dsimp [β]; rw [div_div_div_cancel_right₀ hd_pos.ne']
      have hsqrt_mul : Real.sqrt (1 - 2 * α * vecNormSq a') * Real.sqrt (1 - 2 * β * c ^ 2) = Real.sqrt (1 - 2 * α * vecNormSq a) := by
        rw [← Real.sqrt_mul hd_pos.le, h1bc, mul_div_cancel₀ _ hd_pos.ne']
      rw [hβ_div, show (1 / Real.sqrt (1 - 2 * α * vecNormSq a')) *
          (Real.exp (α / (1 - 2 * α * vecNormSq a) * z ^ 2) / Real.sqrt (1 - 2 * β * c ^ 2)) =
          Real.exp (α / (1 - 2 * α * vecNormSq a) * z ^ 2) /
            (Real.sqrt (1 - 2 * α * vecNormSq a') * Real.sqrt (1 - 2 * β * c ^ 2)) by ring, hsqrt_mul]

private lemma radMatrix_mulVec_normSq_mgf_le {m : ℕ} (hm : 0 < m) {σ α : ℝ}
    (hσ : 0 < σ) (hα0 : 0 ≤ α) (hα1 : 2 * α < 1) (q : Fin m → ℝ) (hq : vecNormSq q ≤ 1) :
    unifExpect (fun ω : Fin m → RadVec m => Real.exp (α * ((m : ℝ) / σ ^ 2) * vecNormSq (radMatrix m m σ ω *ᵥ q))) ≤
      (1 / Real.sqrt (1 - 2 * α)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrow_mgf : unifExpect (fun w : RadVec m => Real.exp (α * (∑ j : Fin m, radSign (w j) * q j) ^ 2)) ≤
      1 / Real.sqrt (1 - 2 * α) := by
    have h0 := radVec_sq_exp_mgf_shift_le m q α 0 hα0 (by nlinarith)
    simp only [zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero] at h0
    exact h0.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by nlinarith)))
  have hfact : ∀ ω : Fin m → RadVec m,
      Real.exp (α * ((m : ℝ) / σ ^ 2) * vecNormSq (radMatrix m m σ ω *ᵥ q)) =
        ∏ i : Fin m, Real.exp (α * (∑ j : Fin m, radSign (ω i j) * q j) ^ 2) := fun ω => by
    rw [← Real.exp_sum]; congr 1; unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    have hent : (radMatrix m m σ ω *ᵥ q) i = (σ / Real.sqrt (m : ℝ)) * ∑ j : Fin m, radSign (ω i j) * q j := by
      simp only [Matrix.mulVec, dotProduct, radMatrix, Matrix.of_apply, radRow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hent, mul_pow, div_pow, Real.sq_sqrt hm_pos.le]; field_simp [hm_pos.ne', hσ.ne']
  unfold unifExpect at hrow_mgf ⊢; simp_rw [hfact]
  rw [(Fintype.prod_sum (fun (_ : Fin m) (w : RadVec m) => Real.exp (α * (∑ j : Fin m, radSign (w j) * q j) ^ 2))).symm,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show (Fintype.card (Fin m → RadVec m) : ℝ) = (Fintype.card (RadVec m) : ℝ) ^ m by simp, ← div_pow]
  exact pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Nat.cast_nonneg _)) hrow_mgf m

/-- **Sharp `4 σ` Square Rademacher Matrix Operator-Norm Ceiling**:
On the finite Rademacher ensemble `Fin m → RadVec m`, the event that either `W_0` or `W_0ᵀ`
exceeds Euclidean operator norm `4 * σ` has probability at most `exp (-m / 2)`, proved via a
one-sided `gridSet16 m` `1/16`-contraction net, an elementary cubic-Taylor `ℓ₂`-tilted cardinality
bound, and the quadratic Rademacher MGF at `α = 4/9`. -/
theorem radMatrix_opNorm_le_four_prob {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 ≤ σ) :
    let Good : (Fin m → RadVec m) → Prop := fun ω =>
      (∀ u : Fin m → ℝ, vecNorm (radMatrix m m σ ω *ᵥ u) ≤ 4 * σ * vecNorm u) ∧
      (∀ v : Fin m → ℝ, vecNorm ((radMatrix m m σ ω)ᵀ *ᵥ v) ≤ 4 * σ * vecNorm v)
    unifProb (fun ω => ¬ Good ω) ≤ Real.exp (-(m : ℝ) / 2) := by
  classical
  intro Good; by_cases hσ0 : σ = 0
  · subst hσ0
    have hzero : ∀ ω : Fin m → RadVec m, radMatrix m m 0 ω = 0 := fun ω => by ext i j; simp [radMatrix, radRow]
    have hall : ∀ ω : Fin m → RadVec m, Good ω := fun ω =>
      ⟨fun u => by simp [hzero ω, Matrix.zero_mulVec, vecNorm, vecNormSq],
       fun v => by simp [hzero ω, Matrix.transpose_zero, Matrix.zero_mulVec, vecNorm, vecNormSq]⟩
    have hemp : Finset.univ.filter (fun ω : Fin m → RadVec m => ¬ Good ω) = ∅ := by ext ω; simp [hall ω]
    rw [unifProb_eq_card_filter, hemp]; simp [(Real.exp_pos _).le]
  · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    set M : ℝ := (945 / 256 : ℝ) * σ; set α : ℝ := (4 / 9 : ℝ)
    let BadQ : (Fin m → ℤ) → (Fin m → RadVec m) → Prop := fun q ω => M ^ 2 ≤ vecNormSq (radMatrix m m σ ω *ᵥ gridVec16 q)
    have hbad_imp : ∀ ω : Fin m → RadVec m, ¬ Good ω → ∃ q ∈ gridSet16 m, BadQ q ω := by
      intro ω hng; by_contra hno; push Not at hno
      have hop := opNorm_of_one_sided_grid_bound16 hm (radMatrix m m σ ω) (by dsimp [M]; positivity) fun q hq =>
        (Real.sqrt_le_sqrt (not_le.mp (hno q hq)).le).trans_eq (Real.sqrt_sq (by dsimp [M]; positivity))
      have hfrob : Real.sqrt (frobSq (radMatrix m m σ ω)) / (16 : ℝ) ^ m ≤ σ / 16 := by
        rw [radMatrix_frobSq hm σ ω, Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hσ, mul_div_right_comm]
        exact (mul_le_mul_of_nonneg_right (sqrt_nat_div_sixteen_pow_le_sixteenth hm) hσ).trans_eq (by ring)
      have h4 : (16 / 15 : ℝ) * M + Real.sqrt (frobSq (radMatrix m m σ ω)) / (16 : ℝ) ^ m ≤ 4 * σ := by dsimp [M]; linarith
      exact hng ⟨fun u => (hop.1 u).trans (mul_le_mul_of_nonneg_right h4 (vecNorm_nonneg u)),
        fun v => (hop.2 v).trans (mul_le_mul_of_nonneg_right h4 (vecNorm_nonneg v))⟩
    have hgv_le1 : ∀ q ∈ gridSet16 m, vecNormSq (gridVec16 q) ≤ 1 := fun q hq => by
      have h1 : ∑ i : Fin m, (q i : ℝ) ^ 2 ≤ 256 * (m : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2
      unfold vecNormSq gridVec16
      rw [show ∑ i : Fin m, ((q i : ℝ) / (16 * Real.sqrt (m : ℝ))) ^ 2 = (∑ i : Fin m, (q i : ℝ) ^ 2) / (256 * (m : ℝ)) by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by rw [div_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring,
        div_le_one (by positivity)]; exact h1
    have hq_prob : ∀ q ∈ gridSet16 m, unifProb (BadQ q) ≤ (3 : ℝ) ^ m * Real.exp (-((99225 / 16384 : ℝ) * (m : ℝ))) :=
      fun q hq => by
        set l : ℝ := α * ((m : ℝ) / σ ^ 2)
        have hmgf := radMatrix_mulVec_normSq_mgf_le hm hσ_pos (α := α) (by dsimp only [α]; norm_num) (by dsimp only [α]; norm_num) (gridVec16 q) (hgv_le1 q hq)
        rw [show 1 / Real.sqrt (1 - 2 * α) = 3 by
          dsimp only [α]; rw [show (1 : ℝ) - 2 * (4 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num] at hmgf
        have hch := unifProb_chernoff_exp_le (fun ω : Fin m → RadVec m => vecNormSq (radMatrix m m σ ω *ᵥ gridVec16 q))
          (τ := M ^ 2) (by dsimp [l, α]; positivity : 0 ≤ l)
        exact hch.trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans_eq
          (by rw [mul_comm, show l * M ^ 2 = (99225 / 16384 : ℝ) * (m : ℝ) by dsimp [l, α, M]; field_simp [hσ_pos.ne']; ring]))
    have hunion : unifProb (fun ω => ¬ Good ω) ≤
        ((gridSet16 m).card : ℝ) * ((3 : ℝ) ^ m * Real.exp (-((99225 / 16384 : ℝ) * (m : ℝ)))) := by
      have hsub : Finset.univ.filter (fun ω => ¬ Good ω) ⊆ (gridSet16 m).biUnion (fun q => Finset.univ.filter (BadQ q)) :=
        fun ω hω => by obtain ⟨q, hq, hb⟩ := hbad_imp ω (Finset.mem_filter.mp hω).2; exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hb⟩⟩
      rw [unifProb_eq_card_filter]
      refine (div_le_div_of_nonneg_right ((Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans_eq
        (Nat.cast_sum (R := ℝ) _ _)) (Nat.cast_nonneg _)).trans ?_; rw [Finset.sum_div]
      exact (Finset.sum_le_sum fun q hq => (unifProb_eq_card_filter (BadQ q)).symm.trans_le (hq_prob q hq)).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have he_half : (79 / 48 : ℝ) ≤ Real.exp (1 / 2 : ℝ) :=
      (by norm_num : (79 / 48 : ℝ) ≤ 1 + 1 / 2 + (1 / 2) ^ 2 / 2 + (1 / 2) ^ 3 / 6).trans (exp_ge_deg3 (by norm_num))
    have he_one : (27 / 10 : ℝ) ≤ Real.exp 1 :=
      (by norm_num : (27 / 10 : ℝ) ≤ (79 / 48 : ℝ) ^ 2).trans
        ((pow_le_pow_left₀ (by norm_num) he_half 2).trans_eq (by rw [← Real.exp_nat_mul]; norm_num))
    have h141_exp : (141 : ℝ) ≤ Real.exp 5 :=
      (by norm_num : (141 : ℝ) ≤ (27 / 10 : ℝ) ^ 5).trans
        ((pow_le_pow_left₀ (by norm_num) he_one 5).trans_eq (by rw [← Real.exp_nat_mul]; norm_num))
    have hcard_mul : ((gridSet16 m).card : ℝ) * (3 : ℝ) ^ m ≤ Real.exp ((11 / 2 : ℝ) * (m : ℝ)) :=
      calc ((gridSet16 m).card : ℝ) * (3 : ℝ) ^ m
          ≤ (Real.exp (1 / 2 : ℝ) * 47) ^ m * (3 : ℝ) ^ m := mul_le_mul_of_nonneg_right (gridSet16_card_le m) (by positivity)
        _ = (Real.exp (1 / 2 : ℝ) * 141) ^ m := by rw [← mul_pow]; ring
        _ ≤ (Real.exp (1 / 2 : ℝ) * Real.exp 5) ^ m :=
              pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h141_exp (Real.exp_pos _).le) m
        _ = Real.exp ((11 / 2 : ℝ) * (m : ℝ)) := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
    refine hunion.trans ?_
    calc ((gridSet16 m).card : ℝ) * ((3 : ℝ) ^ m * Real.exp (-((99225 / 16384 : ℝ) * (m : ℝ))))
        = (((gridSet16 m).card : ℝ) * (3 : ℝ) ^ m) * Real.exp (-((99225 / 16384 : ℝ) * (m : ℝ))) := by ring
      _ ≤ Real.exp ((11 / 2 : ℝ) * (m : ℝ)) * Real.exp (-((99225 / 16384 : ℝ) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_mul (Real.exp_pos _).le
      _ = Real.exp ((11 / 2 : ℝ) * (m : ℝ) + -((99225 / 16384 : ℝ) * (m : ℝ))) := by rw [← Real.exp_add]
      _ ≤ Real.exp (-(m : ℝ) / 2) := Real.exp_le_exp.mpr (by linarith [hm_pos])

/-- High-probability corollary of `radMatrix_opNorm_le_four_prob` at failure budget `δ ∈ (0, 1)`. -/
theorem radMatrix_opNorm_le_four_delta_prob {m : ℕ} (hm : 0 < m) {σ δ : ℝ}
    (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm_δ : 2 * Real.log (1 / δ) ≤ (m : ℝ)) :
    let Good : (Fin m → RadVec m) → Prop := fun ω =>
      (∀ u : Fin m → ℝ, vecNorm (radMatrix m m σ ω *ᵥ u) ≤ 4 * σ * vecNorm u) ∧
      (∀ v : Fin m → ℝ, vecNorm ((radMatrix m m σ ω)ᵀ *ᵥ v) ≤ 4 * σ * vecNorm v)
    1 - δ ≤ unifProb Good := by
  have _ := hδ1; intro Good
  have hnot := radMatrix_opNorm_le_four_prob hm hσ.le
  have hexp : Real.exp (-(m : ℝ) / 2) ≤ δ :=
    (Real.exp_le_exp.mpr (by linarith : -(m : ℝ) / 2 ≤ -Real.log (1 / δ))).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv])
  have hnot_δ : unifProb (fun ω => ¬ Good ω) ≤ δ := hnot.trans hexp
  rw [unifProb_compl] at hnot_δ; linarith

end
end Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
