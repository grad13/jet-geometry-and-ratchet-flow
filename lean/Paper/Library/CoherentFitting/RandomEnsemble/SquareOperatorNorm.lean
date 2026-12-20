module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.EpsilonNetQuantization

/-!
# `Paper.Library.CoherentFitting.RandomEnsemble.SquareOperatorNorm` — limit-purged Square Rademacher Operator Norm & Bulk Control

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0 admit`, `0` `sSup`/limits/compactness, `0`
concrete activation tokens) formalization of:
1. Finite integer-grid `1/4`-contraction bound and elementary quadratic Rademacher MGF proving
   `‖W_ℓ(0)‖_op ≤ 5 σ_ℓ` on `m × m` i.i.d. Rademacher square matrices with probability
   `≥ 1 - exp (-m)` (`radMatrix_opNorm_le_five_prob`), and as a direct corollary
   `‖W_ℓ(0)‖_op ≤ 10 σ_ℓ` with probability `≥ 1 - 2 exp (-m)` (`radMatrix_opNorm_le_ten_prob`).
2. Deterministic `(M2)` active-bulk pre-activation & `symSecant ≥ w_min > 0` preservation across
   arbitrary correlated inputs under `‖W_ℓ(0)‖_op ≤ 4 σ_ℓ`.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.SquareOperatorNorm

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet (OrderKJetMotherWavelet symSecant)
open Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le dotProduct_le_vecNorm_mul)
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
noncomputable section
set_option autoImplicit false
private def tZero (x : ℝ) : ℤ := if 0 ≤ x then Int.floor x else -Int.floor (-x)

private lemma tZero_bounds (x : ℝ) : |(tZero x : ℝ)| ≤ |x| ∧ |x - (tZero x : ℝ)| ≤ 1 := by
  unfold tZero
  by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte]
    have hf : (0 : ℝ) ≤ (Int.floor x : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hx
    have h1 := Int.floor_le x; have h2 := Int.lt_floor_add_one x
    rw [abs_of_nonneg hf, abs_of_nonneg hx, abs_of_nonneg (by linarith)]; exact ⟨h1, by linarith⟩
  · simp only [hx, ↓reduceIte, Int.cast_neg]
    have hnx : 0 ≤ -x := by linarith
    have hf : (0 : ℝ) ≤ (Int.floor (-x) : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hnx
    have h1 := Int.floor_le (-x); have h2 := Int.lt_floor_add_one (-x)
    rw [abs_neg, abs_of_nonneg hf, abs_of_neg (lt_of_not_ge hx),
      show x - -(Int.floor (-x) : ℝ) = -((-x) - (Int.floor (-x) : ℝ)) by ring,
      abs_neg, abs_of_nonneg (by linarith)]; exact ⟨h1, by linarith⟩

private lemma grid_quantize_mem_and_err' {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ)
    (hu : vecNormSq u ≤ 1) : ∃ q ∈ gridSet m, vecNorm (u - gridVec q) ≤ 1 / 4 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  let q : Fin m → ℤ := fun i => tZero (4 * Real.sqrt (m : ℝ) * u i)
  have hq_abs : ∀ i : Fin m, |(q i : ℝ)| ≤ 4 * Real.sqrt (m : ℝ) * |u i| := fun i => by
    have h1 := (tZero_bounds (4 * Real.sqrt (m : ℝ) * u i)).1
    rwa [abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.sqrt (m : ℝ))] at h1
  have hq_sq_sum : ∑ i : Fin m, (q i : ℝ) ^ 2 ≤ 16 * (m : ℝ) := by
    calc ∑ i : Fin m, (q i : ℝ) ^ 2 = ∑ i : Fin m, |(q i : ℝ)| ^ 2 :=
            Finset.sum_congr rfl fun _ _ => (sq_abs _).symm
      _ ≤ ∑ i : Fin m, (4 * Real.sqrt (m : ℝ) * |u i|) ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hq_abs i) 2
      _ = 16 * (m : ℝ) * vecNormSq u := by
            unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le, sq_abs]; ring
      _ ≤ 16 * (m : ℝ) := mul_le_of_le_one_right (by positivity) hu
  have hq_l1 : ∑ i : Fin m, |(q i : ℝ)| ≤ 4 * (m : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m => (1 : ℝ)) (fun i => |(q i : ℝ)|)
    simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsum_nn : 0 ≤ ∑ i : Fin m, |(q i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h4m_nn : 0 ≤ 4 * (m : ℝ) := by positivity
    nlinarith
  have hq_mem : q ∈ gridSet m := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_,
      by exact_mod_cast hq_l1, by exact_mod_cast hq_sq_sum⟩
    have hi : |(q i : ℝ)| ≤ 4 * (m : ℝ) :=
      (Finset.single_le_sum (fun k _ => abs_nonneg (q k : ℝ)) (Finset.mem_univ i)).trans hq_l1
    exact abs_le.mp (by exact_mod_cast hi : |q i| ≤ 4 * (m : ℤ))
  have herr : vecNorm (u - gridVec q) ≤ 1 / 4 := by
    have hsq : vecNormSq (u - gridVec q) ≤ (1 / 4 : ℝ) ^ 2 := by
      unfold vecNormSq gridVec
      have hpt : ∀ i : Fin m, (u i - (q i : ℝ) / (4 * Real.sqrt (m : ℝ))) ^ 2 ≤ 1 / (16 * (m : ℝ)) := fun i => by
        have hb := (tZero_bounds (4 * Real.sqrt (m : ℝ) * u i)).2
        rw [show u i - (q i : ℝ) / (4 * Real.sqrt (m : ℝ)) =
            (4 * Real.sqrt (m : ℝ) * u i - (q i : ℝ)) / (4 * Real.sqrt (m : ℝ)) by field_simp [hsqrt_pos.ne'],
          div_pow, mul_pow, Real.sq_sqrt hm_pos.le]
        have hsq1 : (4 * Real.sqrt (m : ℝ) * u i - (q i : ℝ)) ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq (by norm_num)
        exact (div_le_div_of_nonneg_right hsq1 (by positivity)).trans_eq (by norm_num)
      calc ∑ i : Fin m, ((u - fun i => (q i : ℝ) / (4 * Real.sqrt (m : ℝ))) i) ^ 2
          ≤ ∑ _i : Fin m, (1 / (16 * (m : ℝ))) := Finset.sum_le_sum fun i _ => hpt i
        _ = (1 / 4 : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hm_pos.ne']; ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by norm_num)
  exact ⟨q, hq_mem, herr⟩

private lemma opNorm_of_one_sided_grid_bound {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hgrid : ∀ q ∈ gridSet m, vecNorm (A *ᵥ gridVec q) ≤ M) :
    (∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ ((4 / 3 : ℝ) * M + Real.sqrt (frobSq A) / (4 : ℝ) ^ m) * vecNorm u) ∧
      (∀ v : Fin m → ℝ, vecNorm (Aᵀ *ᵥ v) ≤ ((4 / 3 : ℝ) * M + Real.sqrt (frobSq A) / (4 : ℝ) ^ m) * vecNorm v) := by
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
    have hnn : 0 ≤ frobSq A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul hnn, ← sq_vecNorm u, Real.sqrt_sq (vecNorm_nonneg u)] at hrt
  have hstep : ∀ {B : ℝ}, 0 ≤ B → (∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ B * vecNorm u) →
      ∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ (M + B / 4) * vecNorm u := fun {B} hB hBu u => by
    by_cases hu0 : vecNorm u = 0
    · have hu_eq : u = 0 := funext fun i => by
        have h0 : vecNormSq u = 0 := by rw [← sq_vecNorm, hu0, zero_pow (by decide)]
        exact sq_eq_zero_iff.mp (le_antisymm
          ((Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i)).trans_eq h0) (sq_nonneg _))
      subst hu_eq; simp [Matrix.mulVec_zero, vecNorm, vecNormSq]
    · have hu_pos : 0 < vecNorm u := lt_of_le_of_ne (vecNorm_nonneg u) (Ne.symm hu0)
      let u₁ : Fin m → ℝ := (1 / vecNorm u) • u
      have hAu1_eq : A *ᵥ u₁ = (1 / vecNorm u) • (A *ᵥ u) := Matrix.mulVec_smul A _ u
      have hu1_norm : vecNormSq u₁ ≤ 1 := by
        rw [← sq_vecNorm, vecNorm_smul, abs_of_pos (one_div_pos.mpr hu_pos),
          one_div_mul_cancel hu_pos.ne', one_pow]
      obtain ⟨q, hq_mem, hq_err⟩ := grid_quantize_mem_and_err' hm u₁ hu1_norm
      have htri : vecNorm (A *ᵥ u₁) ≤ vecNorm (A *ᵥ gridVec q) + vecNorm (A *ᵥ (u₁ - gridVec q)) := by
        rw [show A *ᵥ u₁ = A *ᵥ gridVec q + A *ᵥ (u₁ - gridVec q) by
          rw [← Matrix.mulVec_add, add_sub_cancel]]; exact vecNorm_add_le _ _
      have hrem : vecNorm (A *ᵥ (u₁ - gridVec q)) ≤ B / 4 :=
        (hBu (u₁ - gridVec q)).trans (by nlinarith [vecNorm_nonneg (u₁ - gridVec q)])
      have hu1_ub : vecNorm (A *ᵥ u₁) ≤ M + B / 4 := by linarith [hgrid q hq_mem]
      rw [hAu1_eq, vecNorm_smul, abs_of_pos (one_div_pos.mpr hu_pos), one_div_mul_eq_div] at hu1_ub
      exact (div_le_iff₀ hu_pos).mp hu1_ub
  let Bseq : ℕ → ℝ := fun k => (4 / 3 : ℝ) * M * (1 - 1 / (4 : ℝ) ^ k) + Real.sqrt (frobSq A) / (4 : ℝ) ^ k
  have hB_ind : ∀ k : ℕ, 0 ≤ Bseq k ∧ ∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ Bseq k * vecNorm u := fun k => by
    induction k with
    | zero => exact ⟨by dsimp [Bseq]; simp [Real.sqrt_nonneg], fun u => by simpa [Bseq] using hfrob u⟩
    | succ k ih =>
      rw [show Bseq (k + 1) = M + Bseq k / 4 by dsimp [Bseq]; rw [pow_succ]; ring]
      exact ⟨by linarith [ih.1], hstep ih.1 ih.2⟩
  have hle_B : Bseq m ≤ (4 / 3 : ℝ) * M + Real.sqrt (frobSq A) / (4 : ℝ) ^ m := by
    dsimp [Bseq]; linarith [show 0 ≤ (4 / 3 : ℝ) * M * (1 / (4 : ℝ) ^ m) by positivity]
  have hprimal : ∀ u : Fin m → ℝ,
      vecNorm (A *ᵥ u) ≤ ((4 / 3 : ℝ) * M + Real.sqrt (frobSq A) / (4 : ℝ) ^ m) * vecNorm u :=
    fun u => ((hB_ind m).2 u).trans (mul_le_mul_of_nonneg_right hle_B (vecNorm_nonneg u))
  exact ⟨hprimal, dual_of_primal (by positivity) hprimal⟩

private lemma sqrt_nat_div_four_pow_le_quarter {m : ℕ} (hm : 0 < m) :
    Real.sqrt (m : ℝ) / (4 : ℝ) ^ m ≤ 1 / 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hnat : k + 1 ≤ 16 ^ k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have hreal : ((k + 1 : ℕ) : ℝ) ≤ ((4 : ℝ) ^ k) ^ 2 := by
    calc ((k + 1 : ℕ) : ℝ) ≤ (16 : ℝ) ^ k := by exact_mod_cast hnat
      _ = ((4 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hrt : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ k :=
    (Real.sqrt_le_sqrt hreal).trans_eq (Real.sqrt_sq (by positivity))
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma rad_quad_step {β c z : ℝ} (hβ : 0 ≤ β) (hbc : 2 * β * c ^ 2 < 1) :
    (Real.exp (β * (z + c) ^ 2) + Real.exp (β * (z - c) ^ 2)) / 2 ≤
      Real.exp (β / (1 - 2 * β * c ^ 2) * z ^ 2) / Real.sqrt (1 - 2 * β * c ^ 2) := by
  set u : ℝ := 2 * β * c ^ 2
  have h1u_pos : 0 < 1 - u := by linarith
  have hfac : (Real.exp (β * (z + c) ^ 2) + Real.exp (β * (z - c) ^ 2)) / 2 =
      Real.exp (β * z ^ 2 + β * c ^ 2) *
        ((Real.exp (2 * β * c * z) + Real.exp (-(2 * β * c * z))) / 2) := by
    rw [show β * (z + c) ^ 2 = (β * z ^ 2 + β * c ^ 2) + 2 * β * c * z by ring,
      show β * (z - c) ^ 2 = (β * z ^ 2 + β * c ^ 2) + -(2 * β * c * z) by ring,
      Real.exp_add (β * z ^ 2 + β * c ^ 2), Real.exp_add (β * z ^ 2 + β * c ^ 2)]
    ring
  have hcosh := rademacher_exp_avg_le_exp_half_sq (2 * β * c * z)
  have hstep1 : (Real.exp (β * (z + c) ^ 2) + Real.exp (β * (z - c) ^ 2)) / 2 ≤
      Real.exp (β * (1 + u) * z ^ 2) * Real.exp (β * c ^ 2) := by
    rw [hfac]
    refine (mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [u]; ring
  have hcoeff : β * (1 + u) * z ^ 2 ≤ β / (1 - u) * z ^ 2 := by
    have h1 : 1 + u ≤ 1 / (1 - u) := by
      rw [le_div_iff₀ h1u_pos]
      calc (1 + u) * (1 - u) = 1 - u ^ 2 := by ring
        _ ≤ 1 := by linarith [sq_nonneg u]
    have h2 : β * (1 + u) ≤ β / (1 - u) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1 hβ
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg z)
  have hexp_c : Real.exp (β * c ^ 2) ≤ 1 / Real.sqrt (1 - u) := by
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h2 : (1 - u) * Real.exp u ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    have h3 : Real.exp (2 * (β * c ^ 2)) ≤ 1 / (1 - u) := by
      rw [show 2 * (β * c ^ 2) = u by dsimp [u]; ring, le_div_iff₀ h1u_pos]; linarith
    have h4 := Real.sqrt_le_sqrt h3
    have hl : Real.sqrt (Real.exp (2 * (β * c ^ 2))) = Real.exp (β * c ^ 2) := by
      rw [show 2 * (β * c ^ 2) = β * c ^ 2 + β * c ^ 2 by ring, Real.exp_add,
        Real.sqrt_mul_self (Real.exp_pos _).le]
    have hr : Real.sqrt (1 / (1 - u)) = 1 / Real.sqrt (1 - u) := by
      rw [one_div, Real.sqrt_inv, one_div]
    rwa [hl, hr] at h4
  exact hstep1.trans ((mul_le_mul (Real.exp_le_exp.mpr hcoeff) hexp_c
    (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq (by ring))

private lemma radVec_sq_exp_mgf_shift_le :
    ∀ (n : ℕ) (a : Fin n → ℝ) (α z : ℝ),
      0 ≤ α → 2 * α * vecNormSq a < 1 →
      unifExpect (fun ω : RadVec n =>
        Real.exp (α * (z + ∑ j : Fin n, radSign (ω j) * a j) ^ 2)) ≤
      Real.exp (α / (1 - 2 * α * vecNormSq a) * z ^ 2) /
        Real.sqrt (1 - 2 * α * vecNormSq a)
  | 0, a, α, z, _, _ => by
      have ha0 : vecNormSq a = 0 := by simp [vecNormSq]
      have hN : (Fintype.card (RadVec 0) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
      unfold unifExpect; simp_rw [Fin.sum_univ_zero, add_zero]
      rw [ha0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hN]; simp
  | n + 1, a, α, z, hα, hαa => by
      let c : ℝ := a 0; let a' : Fin n → ℝ := fun j => a j.succ
      have hnorm : vecNormSq a = c ^ 2 + vecNormSq a' := by unfold vecNormSq; rw [Fin.sum_univ_succ]
      have hS'_lt : 2 * α * vecNormSq a' < 1 := by
        have hlin : 2 * α * vecNormSq a = 2 * α * c ^ 2 + 2 * α * vecNormSq a' := by rw [hnorm]; ring
        linarith [show 0 ≤ 2 * α * c ^ 2 by positivity]
      have hd_pos : 0 < 1 - 2 * α * vecNormSq a' := by linarith
      let β : ℝ := α / (1 - 2 * α * vecNormSq a')
      have hβ_nn : 0 ≤ β := div_nonneg hα hd_pos.le
      have h1bc : 1 - 2 * β * c ^ 2 = (1 - 2 * α * vecNormSq a) / (1 - 2 * α * vecNormSq a') := by
        dsimp [β]; rw [hnorm]; field_simp [hd_pos.ne']; ring
      have hbc_lt : 2 * β * c ^ 2 < 1 := by
        linarith [div_pos (by linarith : 0 < 1 - 2 * α * vecNormSq a) hd_pos]
      let e : (Bool × RadVec n) ≃ RadVec (n + 1) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun ω => (ω 0, Fin.tail ω)
          left_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (by funext j; simp [Fin.tail])
          right_inv := fun ω => funext fun i => Fin.cases rfl (fun _ => rfl) i }
      let F : RadVec (n + 1) → ℝ := fun ω =>
        Real.exp (α * (z + ∑ j : Fin (n + 1), radSign (ω j) * a j) ^ 2)
      have hsplit : unifExpect F =
          (unifExpect (fun ω' : RadVec n => F (Fin.cons true ω')) +
           unifExpect (fun ω' : RadVec n => F (Fin.cons false ω'))) / 2 := by
        unfold unifExpect
        have hsum_eq : ∑ ω : RadVec (n + 1), F ω =
            (∑ ω' : RadVec n, F (Fin.cons true ω')) + (∑ ω' : RadVec n, F (Fin.cons false ω')) := by
          rw [← e.sum_comp, Fintype.sum_prod_type,
            show (Finset.univ : Finset Bool) = {true, false} by ext b; cases b <;> simp,
            Finset.sum_pair (by decide)]; rfl
        have hc1 : (Fintype.card (RadVec (n + 1)) : ℝ) = (2 : ℝ) ^ (n + 1) := by simp [RadVec]
        have hc0 : (Fintype.card (RadVec n) : ℝ) = (2 : ℝ) ^ n := by simp [RadVec]
        rw [hsum_eq, hc1, hc0, pow_succ']; ring
      have hF_true : ∀ ω' : RadVec n, F (Fin.cons true ω') =
          Real.exp (α * ((z + c) + ∑ j : Fin n, radSign (ω' j) * a' j) ^ 2) := fun ω' => by
        dsimp [F, c, a']; rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, show radSign true = 1 by simp [radSign], one_mul]
        congr 2; ring
      have hF_false : ∀ ω' : RadVec n, F (Fin.cons false ω') =
          Real.exp (α * ((z - c) + ∑ j : Fin n, radSign (ω' j) * a' j) ^ 2) := fun ω' => by
        dsimp [F, c, a']; rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, show radSign false = -1 by simp [radSign],
          neg_one_mul]
        congr 2; ring
      have hih_true := radVec_sq_exp_mgf_shift_le n a' α (z + c) hα hS'_lt
      have hih_false := radVec_sq_exp_mgf_shift_le n a' α (z - c) hα hS'_lt
      change unifExpect F ≤ _; rw [hsplit]; simp_rw [hF_true, hF_false]
      have havg : (unifExpect (fun ω' : RadVec n =>
            Real.exp (α * ((z + c) + ∑ j : Fin n, radSign (ω' j) * a' j) ^ 2)) +
          unifExpect (fun ω' : RadVec n =>
            Real.exp (α * ((z - c) + ∑ j : Fin n, radSign (ω' j) * a' j) ^ 2))) / 2 ≤
          (1 / Real.sqrt (1 - 2 * α * vecNormSq a')) *
            ((Real.exp (β * (z + c) ^ 2) + Real.exp (β * (z - c) ^ 2)) / 2) :=
        (div_le_div_of_nonneg_right (add_le_add hih_true hih_false) zero_le_two).trans_eq
          (by dsimp [β]; ring)
      refine havg.trans ((mul_le_mul_of_nonneg_left (rad_quad_step hβ_nn hbc_lt)
        (by positivity)).trans_eq ?_)
      have hβ_div : β / (1 - 2 * β * c ^ 2) = α / (1 - 2 * α * vecNormSq a) := by
        rw [h1bc]; dsimp [β]; rw [div_div_div_cancel_right₀ hd_pos.ne']
      have hsqrt_mul : Real.sqrt (1 - 2 * α * vecNormSq a') * Real.sqrt (1 - 2 * β * c ^ 2) =
          Real.sqrt (1 - 2 * α * vecNormSq a) := by
        rw [← Real.sqrt_mul hd_pos.le, h1bc, mul_div_cancel₀ _ hd_pos.ne']
      rw [hβ_div, show (1 / Real.sqrt (1 - 2 * α * vecNormSq a')) *
          (Real.exp (α / (1 - 2 * α * vecNormSq a) * z ^ 2) / Real.sqrt (1 - 2 * β * c ^ 2)) =
          Real.exp (α / (1 - 2 * α * vecNormSq a) * z ^ 2) /
            (Real.sqrt (1 - 2 * α * vecNormSq a') * Real.sqrt (1 - 2 * β * c ^ 2)) by ring,
        hsqrt_mul]

private lemma radMatrix_mulVec_normSq_mgf_le {m : ℕ} (hm : 0 < m) {σ α : ℝ}
    (hσ : 0 < σ) (hα0 : 0 ≤ α) (hα1 : 2 * α < 1)
    (q : Fin m → ℝ) (hq : vecNormSq q ≤ 1) :
    unifExpect (fun ω : Fin m → RadVec m =>
      Real.exp (α * ((m : ℝ) / σ ^ 2) * vecNormSq (radMatrix m m σ ω *ᵥ q))) ≤
        (1 / Real.sqrt (1 - 2 * α)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hαq : 2 * α * vecNormSq q < 1 := by
    calc 2 * α * vecNormSq q ≤ 2 * α * 1 := mul_le_mul_of_nonneg_left hq (by linarith)
      _ = 2 * α := mul_one _
      _ < 1 := hα1
  have hrow_mgf : unifExpect (fun w : RadVec m =>
      Real.exp (α * (∑ j : Fin m, radSign (w j) * q j) ^ 2)) ≤
      1 / Real.sqrt (1 - 2 * α) := by
    have h0 := radVec_sq_exp_mgf_shift_le m q α 0 hα0 hαq
    simp only [zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero] at h0
    refine h0.trans ?_
    have hsub : 1 - 2 * α ≤ 1 - 2 * α * vecNormSq q := by nlinarith
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hsub)
  have hfact : ∀ ω : Fin m → RadVec m,
      Real.exp (α * ((m : ℝ) / σ ^ 2) * vecNormSq (radMatrix m m σ ω *ᵥ q)) =
        ∏ i : Fin m, Real.exp (α * (∑ j : Fin m, radSign (ω i j) * q j) ^ 2) := fun ω => by
    rw [← Real.exp_sum]; congr 1
    unfold vecNormSq; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hent : (radMatrix m m σ ω *ᵥ q) i =
        (σ / Real.sqrt (m : ℝ)) * ∑ j : Fin m, radSign (ω i j) * q j := by
      simp only [Matrix.mulVec, dotProduct, radMatrix, Matrix.of_apply, radRow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hent, mul_pow, div_pow, Real.sq_sqrt hm_pos.le]
    field_simp [hm_pos.ne', hσ.ne']
  unfold unifExpect at hrow_mgf ⊢
  simp_rw [hfact]
  have hsum_prod : (∑ ω : Fin m → RadVec m,
      ∏ i : Fin m, Real.exp (α * (∑ j : Fin m, radSign (ω i j) * q j) ^ 2)) =
      (∑ w : RadVec m, Real.exp (α * (∑ j : Fin m, radSign (w j) * q j) ^ 2)) ^ m := by
    calc (∑ ω : Fin m → RadVec m,
          ∏ i : Fin m, Real.exp (α * (∑ j : Fin m, radSign (ω i j) * q j) ^ 2))
        = ∏ _i : Fin m, ∑ w : RadVec m, Real.exp (α * (∑ j : Fin m, radSign (w j) * q j) ^ 2) :=
          (Fintype.prod_sum (fun (_ : Fin m) (w : RadVec m) =>
            Real.exp (α * (∑ j : Fin m, radSign (w j) * q j) ^ 2))).symm
      _ = (∑ w : RadVec m, Real.exp (α * (∑ j : Fin m, radSign (w j) * q j) ^ 2)) ^ m := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard : (Fintype.card (Fin m → RadVec m) : ℝ) = (Fintype.card (RadVec m) : ℝ) ^ m := by simp
  rw [hsum_prod, hcard, ← div_pow]
  exact pow_le_pow_left₀
    (div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Nat.cast_nonneg _))
    hrow_mgf m

/-- **limit-purged Square Rademacher Matrix Operator-Norm Ceiling (`‖W_ℓ(0)‖_op ≤ 5 σ`)**:
On the finite Rademacher ensemble `Fin m → RadVec m`, the event that either `W_0` or `W_0ᵀ`
exceeds Euclidean operator norm `5 * σ` has probability at most `exp (-m)`, proved via a 1-sided
`gridSet m` `1/4`-contraction net and an elementary calculus-free quadratic Rademacher MGF. -/
theorem radMatrix_opNorm_le_five_prob {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 ≤ σ) :
    let Good : (Fin m → RadVec m) → Prop := fun ω =>
      (∀ u : Fin m → ℝ, vecNorm (radMatrix m m σ ω *ᵥ u) ≤ 5 * σ * vecNorm u) ∧
      (∀ v : Fin m → ℝ, vecNorm ((radMatrix m m σ ω)ᵀ *ᵥ v) ≤ 5 * σ * vecNorm v)
    unifProb (fun ω => ¬ Good ω) ≤ Real.exp (-(m : ℝ)) := by
  classical
  intro Good
  by_cases hσ0 : σ = 0
  · subst hσ0
    have hall : ∀ ω : Fin m → RadVec m, Good ω := fun ω => by
      have hzero : radMatrix m m 0 ω = 0 := by ext i j; simp [radMatrix, radRow]
      refine ⟨fun u => by simp [hzero, Matrix.zero_mulVec, vecNorm, vecNormSq],
        fun v => by simp [hzero, Matrix.transpose_zero, Matrix.zero_mulVec, vecNorm, vecNormSq]⟩
    have hemp : Finset.univ.filter (fun ω : Fin m → RadVec m => ¬ Good ω) = ∅ := by
      ext ω; simp [hall ω]
    rw [unifProb_eq_card_filter, hemp]; simp [(Real.exp_pos _).le]
  · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    set M : ℝ := (57 / 16 : ℝ) * σ
    set α : ℝ := (4 / 9 : ℝ)
    let BadQ : (Fin m → ℤ) → (Fin m → RadVec m) → Prop :=
      fun q ω => M ^ 2 ≤ vecNormSq (radMatrix m m σ ω *ᵥ gridVec q)
    have hbad_imp : ∀ ω : Fin m → RadVec m, ¬ Good ω → ∃ q ∈ gridSet m, BadQ q ω := by
      intro ω hng; by_contra hno; push Not at hno
      have hgrid : ∀ q ∈ gridSet m, vecNorm (radMatrix m m σ ω *ᵥ gridVec q) ≤ M := fun q hq =>
        (Real.sqrt_le_sqrt (not_le.mp (hno q hq)).le).trans_eq
          (Real.sqrt_sq (by dsimp [M]; positivity))
      have hop := opNorm_of_one_sided_grid_bound hm (radMatrix m m σ ω)
        (by dsimp [M]; positivity) hgrid
      have hfrob : Real.sqrt (frobSq (radMatrix m m σ ω)) / (4 : ℝ) ^ m ≤ σ / 4 := by
        rw [radMatrix_frobSq hm σ ω, Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hσ,
          mul_div_right_comm]
        exact (mul_le_mul_of_nonneg_right (sqrt_nat_div_four_pow_le_quarter hm) hσ).trans_eq
          (by ring)
      have h5 : (4 / 3 : ℝ) * M + Real.sqrt (frobSq (radMatrix m m σ ω)) / (4 : ℝ) ^ m ≤ 5 * σ := by
        dsimp [M]; linarith
      exact hng ⟨fun u => (hop.1 u).trans (mul_le_mul_of_nonneg_right h5 (vecNorm_nonneg u)),
        fun v => (hop.2 v).trans (mul_le_mul_of_nonneg_right h5 (vecNorm_nonneg v))⟩
    have hgv_le1 : ∀ q ∈ gridSet m, vecNormSq (gridVec q) ≤ 1 := fun q hq => by
      have h1 : (∑ i : Fin m, (q i : ℝ) ^ 2) ≤ 16 * (m : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hq).2.2
      unfold vecNormSq gridVec
      have hrew : ∑ i : Fin m, ((q i : ℝ) / (4 * Real.sqrt (m : ℝ))) ^ 2 =
          (∑ i : Fin m, (q i : ℝ) ^ 2) / (16 * (m : ℝ)) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [div_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
      rw [hrew, div_le_one (by positivity)]; exact h1
    have hq_prob : ∀ q ∈ gridSet m,
        unifProb (BadQ q) ≤ (3 : ℝ) ^ m * Real.exp (-((361 / 64 : ℝ) * (m : ℝ))) := fun q hq => by
      set l : ℝ := α * ((m : ℝ) / σ ^ 2)
      have hl_nn : 0 ≤ l := by dsimp [l, α]; positivity
      have hmgf := radMatrix_mulVec_normSq_mgf_le hm hσ_pos (α := α)
        (by dsimp only [α]; norm_num) (by dsimp only [α]; norm_num) (gridVec q) (hgv_le1 q hq)
      rw [show 1 / Real.sqrt (1 - 2 * α) = 3 by
        dsimp only [α]; rw [show (1 : ℝ) - 2 * (4 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]; norm_num] at hmgf
      have hch := unifProb_chernoff_exp_le
        (fun ω : Fin m → RadVec m => vecNormSq (radMatrix m m σ ω *ᵥ gridVec q)) (τ := M ^ 2) hl_nn
      have hM_eq : l * M ^ 2 = (361 / 64 : ℝ) * (m : ℝ) := by
        dsimp only [l, α, M]; field_simp [hσ_pos.ne']; ring
      exact hch.trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans_eq
        (by rw [mul_comm, hM_eq]))
    have hunion : unifProb (fun ω => ¬ Good ω) ≤
        ((gridSet m).card : ℝ) * ((3 : ℝ) ^ m * Real.exp (-((361 / 64 : ℝ) * (m : ℝ)))) := by
      have hsub : Finset.univ.filter (fun ω => ¬ Good ω) ⊆
          (gridSet m).biUnion (fun q => Finset.univ.filter (BadQ q)) := fun ω hω => by
        obtain ⟨q, hq, hb⟩ := hbad_imp ω (Finset.mem_filter.mp hω).2
        exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hb⟩⟩
      rw [unifProb_eq_card_filter]
      have hcard_le : ((Finset.univ.filter (fun ω => ¬ Good ω)).card : ℝ) ≤
          ∑ q ∈ gridSet m, ((Finset.univ.filter (BadQ q)).card : ℝ) :=
        (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans_eq
          (Nat.cast_sum (R := ℝ) _ _)
      refine (div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)).trans ?_
      rw [Finset.sum_div]
      exact (Finset.sum_le_sum fun q hq => (unifProb_eq_card_filter (BadQ q)).symm.trans_le
        (hq_prob q hq)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    have h66_exp : (66 : ℝ) ≤ Real.exp (9 / 2 : ℝ) := by
      have h98 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
      calc (66 : ℝ) ≤ (288 / 100 : ℝ) ^ 4 := by norm_num
        _ ≤ ((9 / 8 : ℝ) ^ 9) ^ 4 := pow_le_pow_left₀ (by norm_num) (by norm_num) 4
        _ = (9 / 8 : ℝ) ^ 36 := by rw [← pow_mul]
        _ ≤ (Real.exp (1 / 8 : ℝ)) ^ 36 := pow_le_pow_left₀ (by norm_num) h98 36
        _ = Real.exp (9 / 2 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
    have hcard_mul : ((gridSet m).card : ℝ) * (3 : ℝ) ^ m ≤ Real.exp ((9 / 2 : ℝ) * (m : ℝ)) := by
      calc ((gridSet m).card : ℝ) * (3 : ℝ) ^ m
          ≤ (22 : ℝ) ^ m * (3 : ℝ) ^ m := mul_le_mul_of_nonneg_right (gridSet_card_le m) (by positivity)
        _ = (66 : ℝ) ^ m := by rw [← mul_pow]; norm_num
        _ ≤ (Real.exp (9 / 2 : ℝ)) ^ m := pow_le_pow_left₀ (by norm_num) h66_exp m
        _ = Real.exp ((9 / 2 : ℝ) * (m : ℝ)) := by rw [← Real.exp_nat_mul, mul_comm]
    refine hunion.trans ?_
    calc ((gridSet m).card : ℝ) * ((3 : ℝ) ^ m * Real.exp (-((361 / 64 : ℝ) * (m : ℝ))))
        = (((gridSet m).card : ℝ) * (3 : ℝ) ^ m) * Real.exp (-((361 / 64 : ℝ) * (m : ℝ))) := by ring
      _ ≤ Real.exp ((9 / 2 : ℝ) * (m : ℝ)) * Real.exp (-((361 / 64 : ℝ) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_mul (Real.exp_pos _).le
      _ = Real.exp ((9 / 2 : ℝ) * (m : ℝ) + -((361 / 64 : ℝ) * (m : ℝ))) := by rw [← Real.exp_add]
      _ ≤ Real.exp (-(m : ℝ)) := Real.exp_le_exp.mpr (by linarith [hm_pos])

/-- **limit-purged Square Rademacher Matrix Operator-Norm Ceiling (`‖W_ℓ(0)‖_op ≤ 10 σ`)**:
On the finite Rademacher ensemble `Fin m → RadVec m`, the event that either `W_0` or `W_0ᵀ`
exceeds Euclidean operator norm `10 * σ` has probability at most `2 exp (-m)`, yielding certified
confidence `≥ 1 - δ` whenever `log (2 / δ) ≤ m` (`0 < δ < 1`). Derived directly from
`radMatrix_opNorm_le_five_prob`. -/
theorem radMatrix_opNorm_le_ten_prob {m : ℕ} (hm : 0 < m) {σ δ : ℝ}
    (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let Good : (Fin m → RadVec m) → Prop := fun ω =>
      (∀ u : Fin m → ℝ, vecNorm (radMatrix m m σ ω *ᵥ u) ≤ 10 * σ * vecNorm u) ∧
      (∀ v : Fin m → ℝ, vecNorm ((radMatrix m m σ ω)ᵀ *ᵥ v) ≤ 10 * σ * vecNorm v)
    unifProb (fun ω => ¬ Good ω) ≤ 2 * Real.exp (-(m : ℝ)) ∧
      (Real.log (2 / δ) ≤ (m : ℝ) → 1 - δ ≤ unifProb Good) := by
  have _ := hδ1
  intro Good
  have h5 := radMatrix_opNorm_le_five_prob hm hσ.le
  have hnot_ub : unifProb (fun ω => ¬ Good ω) ≤ 2 * Real.exp (-(m : ℝ)) := by
    have hmono : unifProb (fun ω => ¬ Good ω) ≤ Real.exp (-(m : ℝ)) :=
      (unifProb_mono fun ω hng hgood5 => hng
        ⟨fun u => (hgood5.1 u).trans (mul_le_mul_of_nonneg_right (by linarith) (vecNorm_nonneg u)),
         fun v => (hgood5.2 v).trans (mul_le_mul_of_nonneg_right (by linarith) (vecNorm_nonneg v))⟩).trans h5
    linarith [Real.exp_pos (-(m : ℝ))]
  refine ⟨hnot_ub, fun hm_δ => ?_⟩
  have hexp_le : Real.exp (-(m : ℝ)) ≤ δ / 2 :=
    (Real.exp_le_exp.mpr (neg_le_neg hm_δ)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ0), inv_div])
  have hnot_δ : unifProb (fun ω => ¬ Good ω) ≤ δ := hnot_ub.trans (by linarith)
  rw [unifProb_compl] at hnot_δ; linarith

/-! ## Section 2 — Deterministic `(M2)` Active-Bulk Unsaturation Under Operator-Norm Control -/

/-- **Deterministic `(M2)` Active-Bulk Unsaturation Under Static Operator-Norm Control**:
From `(W : OrderKJetMotherWavelet)` and `hz_star : z_star ∈ W.S_active` alone (`0` extra hypotheses
on `W.σ`), whenever a matrix `A : Matrix (Fin m) (Fin m) ℝ` satisfies `‖A u‖₂ ≤ 4 σ ‖u‖₂`, then
for **every** (even arbitrarily correlated `t ≥ 1`) vector `h_prev : Fin m → ℝ` with
`vecNormSq h_prev ≤ m * B_h²` and `(4 * σ * B_h / r_act)² ≤ ρ_out`, at least `(1 - ρ_out) m` bulk
coordinates of `z := A *ᵥ h_prev + const z_2` lie inside the active wavelet ball `|z_i - z_2| ≤ r_act`
and enjoy `symSecant W.σ W.h (z_i) ≥ w_min > 0`. -/
theorem OrderKJetMotherWavelet.opNorm_preserves_active_bulk_unsaturation
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℝ) (h_prev : Fin m → ℝ)
    {σ B_h ρ_out : ℝ}
    (hop : ∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ 4 * σ * vecNorm u)
    (hh : vecNormSq h_prev ≤ (m : ℝ) * B_h ^ 2) :
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    ∃ r ≤ W.k_star - 2,
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      let z : Fin m → ℝ := fun i => (A *ᵥ h_prev) i + z_2
      let U : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => |z i - z_2| ≤ r_act)
      0 < w_min ∧ 0 < r_act ∧
      ((4 * σ * B_h / r_act) ^ 2 ≤ ρ_out →
        (1 - ρ_out) * (m : ℝ) ≤ (U.card : ℝ) ∧
        (∀ i ∈ U, w_min ≤ symSecant W.σ W.h (z i)) ∧
        w_min * (1 - ρ_out) ≤ (1 / (m : ℝ)) * ∑ i : Fin m, symSecant W.σ W.h (z i)) := by
  intro w_min r_act
  obtain ⟨hw_pos, hr_pos, r, hr_le, _, _, hball⟩ := W.derived_active_ball_secant_floor hz_star
  refine ⟨r, hr_le, ?_⟩
  intro z_2 z U
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨hw_pos, hr_pos, fun hε => ?_⟩
  let S : Finset (Fin m) := Finset.univ \ U
  have hdev_sq : vecNormSq (A *ᵥ h_prev) ≤ (4 * σ * B_h) ^ 2 * (m : ℝ) := by
    have h1 := pow_le_pow_left₀ (vecNorm_nonneg _) (hop h_prev) 2
    rw [sq_vecNorm, mul_pow, sq_vecNorm] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring))
  have hS_mul : (S.card : ℝ) * r_act ^ 2 ≤ vecNormSq (A *ᵥ h_prev) := by
    calc (S.card : ℝ) * r_act ^ 2 = ∑ _i ∈ S, r_act ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, ((A *ᵥ h_prev) i) ^ 2 := Finset.sum_le_sum fun i hi => by
          have hnot : ¬ (|z i - z_2| ≤ r_act) := (Finset.mem_sdiff.mp hi).2 ∘
            fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
          have hgt : r_act < |(A *ᵥ h_prev) i| := by dsimp [z] at hnot; rw [add_sub_cancel_right] at hnot; linarith
          exact (pow_le_pow_left₀ hr_pos.le hgt.le 2).trans_eq (sq_abs _)
      _ ≤ vecNormSq (A *ᵥ h_prev) := Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
  have hS_le : (S.card : ℝ) ≤ ρ_out * (m : ℝ) := by
    have hr2_pos : 0 < r_act ^ 2 := sq_pos_of_pos hr_pos
    have hdiv : (S.card : ℝ) ≤ ((4 * σ * B_h) ^ 2 * (m : ℝ)) / r_act ^ 2 :=
      (le_div_iff₀ hr2_pos).mpr (hS_mul.trans hdev_sq)
    refine hdiv.trans ?_
    rw [show ((4 * σ * B_h) ^ 2 * (m : ℝ)) / r_act ^ 2 = (4 * σ * B_h / r_act) ^ 2 * (m : ℝ) by
      rw [div_pow]; ring]
    exact mul_le_mul_of_nonneg_right hε hm_pos.le
  have hUS : (U.card : ℝ) + (S.card : ℝ) = (m : ℝ) := by
    exact_mod_cast (by simpa [S, Finset.compl_eq_univ_sdiff, Fintype.card_fin] using Finset.card_add_card_compl U :
      U.card + S.card = m)
  have hU_lb : (1 - ρ_out) * (m : ℝ) ≤ (U.card : ℝ) := by linarith
  have hU_sec : ∀ i ∈ U, w_min ≤ symSecant W.σ W.h (z i) := fun i hi =>
    hball (z i) (Finset.mem_filter.mp hi).2
  have havg : w_min * (1 - ρ_out) ≤ (1 / (m : ℝ)) * ∑ i : Fin m, symSecant W.σ W.h (z i) := by
    have hsumU : (U.card : ℝ) * w_min ≤ ∑ i : Fin m, symSecant W.σ W.h (z i) :=
      ((show (U.card : ℝ) * w_min = ∑ _i ∈ U, w_min by simp [Finset.sum_const, nsmul_eq_mul]).le.trans
        (Finset.sum_le_sum hU_sec)).trans
        (Finset.sum_le_univ_sum_of_nonneg fun i => (W.symSecant_regularity (z i) 0).1.1)
    have hm1 := mul_le_mul_of_nonneg_right hU_lb hw_pos.le
    calc w_min * (1 - ρ_out) = (1 / (m : ℝ)) * (((1 - ρ_out) * (m : ℝ)) * w_min) := by
            field_simp [hm_pos.ne']
      _ ≤ (1 / (m : ℝ)) * ((U.card : ℝ) * w_min) := mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ ≤ (1 / (m : ℝ)) * ∑ i : Fin m, symSecant W.σ W.h (z i) :=
            mul_le_mul_of_nonneg_left hsumU (by positivity)
  exact ⟨hU_lb, hU_sec, havg⟩

end
end Paper.Library.CoherentFitting.RandomEnsemble.SquareOperatorNorm
