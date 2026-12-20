module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.LargeStepCatapult

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear` — Macro-`η` Catapult & Low-Rank Valley Shear

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0 admit`, `0` calculus/limits/`MeasureTheory`,
`0` concrete activation tokens, `0` Leave-One-Out, `0` Gronwall) formalization of:
1. Macro-step (`η > 2 / λ_lazy`) lazy linearized surrogate divergence paired with Cross-Entropy
   `(1 - p_y) ≤ (C - 1) e^{-γ}` self-attenuated Bregman descent and `(η, T)`-free macroscopic
   non-lazy two-jet Layer-1 Frobenius movement lower bound across arbitrary bare depth `L = k + 2`.
2. `t ≥ 1` low-rank coherent valley shear decomposition `W_t = W_0 + U_coh * Qᵀ + Δ_res` (`Qᵀ Q = 1`)
   proving exact annihilation on the `(m - r_task)`-dimensional complement, deterministic active-bulk
   unsaturation for arbitrarily correlated `h_prev(t)`, and exact row-delocalization preservation.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le dotProduct_le_vecNorm_mul)
open Paper.Library.Common.LinearAlgebra (frobSq)
noncomputable section
set_option autoImplicit false
/-! ## Section 2 — `t ≥ 1` Low-Rank Coherent Valley Shear Decoupling (`0` LOO, `0` Gronwall) -/

/-- **Low-Rank Coherent Valley Shear Decoupling (`t ≥ 1`, Zero Leave-One-Out, Zero Gronwall)**:
Let `W_t = W_0 + U_coh * Qᵀ + Δ_res` on an `m × m` square hidden layer (`0 < m`), where `W_0`
satisfies `‖W_0 u‖₂ ≤ 4 σ ‖u‖₂` and `Q : Matrix (Fin m) (Fin r_task) ℝ` has orthonormal columns
`Qᵀ * Q = 1`:
1. **(Exact Orthogonal-Complement Annihilation)**: On the `(m - r_task)`-dimensional bulk complement
   `Qᵀ *ᵥ v_perp = 0`, `(U_coh * Qᵀ) *ᵥ v_perp = 0` identically and
   `‖W_t v_perp - W_0 v_perp‖₂ ≤ √(frobSq Δ_res) ‖v_perp‖₂`.
2. **(Deterministic Active-Bulk Unsaturation for Arbitrarily Correlated `h_prev(t)`)**: From
   `(W : OrderKJetMotherWavelet)` and `hz_star : z_star ∈ W.S_active` alone, for **every** vector
   `h_prev : Fin m → ℝ` with `vecNormSq h_prev ≤ m * B_h²` and `vecNorm (Qᵀ *ᵥ h_prev) ≤ B_val`,
   if `((4 * σ + B_res) * B_h + √(frobSq U_coh) * B_val / √m)² / r_act² ≤ ε_out` (`frobSq Δ_res ≤ B_res²`),
   at least `(1 - ε_out) m` neurons remain inside `|z_i - z_2| ≤ r_act` with `symSecant ≥ w_min > 0`
   and bulk-average secant `≥ w_min (1 - ε_out)`.
3. **(Exact Row-Delocalization Preservation)**: For every row `i : Fin m`,
   `vecNormSq ((U_coh * Qᵀ) i) = vecNormSq (U_coh i)` and
   `vecNormSq (W_t i) ≤ 3 * (vecNormSq (W_0 i) + vecNormSq (U_coh i) + vecNormSq (Δ_res i))`. -/
theorem OrderKJetMotherWavelet.low_rank_valley_shear_decouples_t_ge_one
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {m r_task : ℕ} (hm : 0 < m)
    (W_0 Δ_res : Matrix (Fin m) (Fin m) ℝ)
    (U_coh Q : Matrix (Fin m) (Fin r_task) ℝ)
    {σ B_res B_h B_val ρ_out : ℝ} (hBres : 0 ≤ B_res) (hBh : 0 ≤ B_h)
    (hop : ∀ u : Fin m → ℝ, vecNorm (W_0 *ᵥ u) ≤ 4 * σ * vecNorm u)
    (hQ : Qᵀ * Q = 1)
    (hres : frobSq Δ_res ≤ B_res ^ 2) :
    let W_t : Matrix (Fin m) (Fin m) ℝ := W_0 + U_coh * Qᵀ + Δ_res
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    (∀ v_perp : Fin m → ℝ, Qᵀ *ᵥ v_perp = 0 →
      (U_coh * Qᵀ) *ᵥ v_perp = 0 ∧
        vecNorm (W_t *ᵥ v_perp - W_0 *ᵥ v_perp) ≤ B_res * vecNorm v_perp) ∧
    (∃ r ≤ W.k_star - 2,
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      0 < w_min ∧ 0 < r_act ∧
      ∀ h_prev : Fin m → ℝ,
        vecNormSq h_prev ≤ (m : ℝ) * B_h ^ 2 →
        vecNorm (Qᵀ *ᵥ h_prev) ≤ B_val →
        (((4 * σ + B_res) * B_h + Real.sqrt (frobSq U_coh) * B_val / Real.sqrt (m : ℝ)) / r_act) ^ 2 ≤ ρ_out →
        let z : Fin m → ℝ := fun i => (W_t *ᵥ h_prev) i + z_2
        let U_act : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => |z i - z_2| ≤ r_act)
        (1 - ρ_out) * (m : ℝ) ≤ (U_act.card : ℝ) ∧
        (∀ i ∈ U_act, w_min ≤ symSecant W.σ W.h (z i)) ∧
        w_min * (1 - ρ_out) ≤ (1 / (m : ℝ)) * ∑ i : Fin m, symSecant W.σ W.h (z i)) ∧
    (∀ i : Fin m,
      vecNormSq ((U_coh * Qᵀ) i) = vecNormSq (U_coh i) ∧
        vecNormSq (W_t i) ≤ 3 * (vecNormSq (W_0 i) + vecNormSq (U_coh i) + vecNormSq (Δ_res i))) := by
  intro W_t w_min r_act
  have hres_sqrt : Real.sqrt (frobSq Δ_res) ≤ B_res :=
    (Real.sqrt_le_sqrt hres).trans_eq (Real.sqrt_sq hBres)
  have hres_op : ∀ v : Fin m → ℝ, vecNorm (Δ_res *ᵥ v) ≤ B_res * vecNorm v := fun v =>
    (mat_mulVec_norm_le_frob Δ_res v).trans (mul_le_mul_of_nonneg_right hres_sqrt (vecNorm_nonneg v))
  refine ⟨?_, ?_, ?_⟩
  · intro v_perp hv
    have h0 : (U_coh * Qᵀ) *ᵥ v_perp = 0 := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    refine ⟨h0, ?_⟩
    have hdiff : W_t *ᵥ v_perp - W_0 *ᵥ v_perp = Δ_res *ᵥ v_perp := by
      dsimp [W_t]; rw [Matrix.add_mulVec, Matrix.add_mulVec, h0, add_zero, add_sub_cancel_left]
    rw [hdiff]; exact hres_op v_perp
  · obtain ⟨hw_pos, hr_pos, r, hr_le, _, _, hball⟩ := W.derived_active_ball_secant_floor hz_star
    refine ⟨r, hr_le, ?_⟩
    intro z_2
    refine ⟨hw_pos, hr_pos, fun h_prev hh hQv hε => ?_⟩
    intro z U_act
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hh_vn : vecNorm h_prev ≤ Real.sqrt (m : ℝ) * B_h := by
      have hrt := Real.sqrt_le_sqrt hh
      rwa [Real.sqrt_mul hm_pos.le, Real.sqrt_sq hBh] at hrt
    have h4σ_nn : 0 ≤ 4 * σ := by
      have hv_pos : 0 < vecNorm (1 : Fin m → ℝ) := by
        have hsq : vecNormSq (1 : Fin m → ℝ) = (m : ℝ) := by simp [vecNormSq]
        unfold vecNorm; rw [hsq]; exact hsqrt_m
      exact nonneg_of_mul_nonneg_left ((vecNorm_nonneg _).trans (hop 1)) hv_pos
    have hWt_vn : vecNorm (W_t *ᵥ h_prev) ≤
        ((4 * σ + B_res) * B_h + Real.sqrt (frobSq U_coh) * B_val / Real.sqrt (m : ℝ)) *
          Real.sqrt (m : ℝ) := by
      dsimp [W_t]
      rw [Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
      have ht12 := vecNorm_add_le (W_0 *ᵥ h_prev + U_coh *ᵥ (Qᵀ *ᵥ h_prev)) (Δ_res *ᵥ h_prev)
      have ht1 := vecNorm_add_le (W_0 *ᵥ h_prev) (U_coh *ᵥ (Qᵀ *ᵥ h_prev))
      have hb0 : vecNorm (W_0 *ᵥ h_prev) ≤ 4 * σ * (Real.sqrt (m : ℝ) * B_h) :=
        (hop h_prev).trans (mul_le_mul_of_nonneg_left hh_vn h4σ_nn)
      have hbc : vecNorm (U_coh *ᵥ (Qᵀ *ᵥ h_prev)) ≤ Real.sqrt (frobSq U_coh) * B_val :=
        (mat_mulVec_norm_le_frob U_coh (Qᵀ *ᵥ h_prev)).trans
          (mul_le_mul_of_nonneg_left hQv (Real.sqrt_nonneg _))
      have hbr : vecNorm (Δ_res *ᵥ h_prev) ≤ B_res * (Real.sqrt (m : ℝ) * B_h) :=
        (hres_op h_prev).trans (mul_le_mul_of_nonneg_left hh_vn hBres)
      have hrew : 4 * σ * (Real.sqrt (m : ℝ) * B_h) + Real.sqrt (frobSq U_coh) * B_val +
          B_res * (Real.sqrt (m : ℝ) * B_h) =
          ((4 * σ + B_res) * B_h + Real.sqrt (frobSq U_coh) * B_val / Real.sqrt (m : ℝ)) *
            Real.sqrt (m : ℝ) := by field_simp [hsqrt_m.ne']; ring
      linarith
    set B_eff : ℝ := (4 * σ + B_res) * B_h + Real.sqrt (frobSq U_coh) * B_val / Real.sqrt (m : ℝ)
    have hWt_sq : vecNormSq (W_t *ᵥ h_prev) ≤ B_eff ^ 2 * (m : ℝ) := by
      rw [← sq_vecNorm]
      refine (pow_le_pow_left₀ (vecNorm_nonneg _) hWt_vn 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt hm_pos.le]
    let S : Finset (Fin m) := Finset.univ \ U_act
    have hS_mul : (S.card : ℝ) * r_act ^ 2 ≤ vecNormSq (W_t *ᵥ h_prev) := by
      calc (S.card : ℝ) * r_act ^ 2 = ∑ _i ∈ S, r_act ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, ((W_t *ᵥ h_prev) i) ^ 2 := Finset.sum_le_sum fun i hi => by
            have hnot : ¬ (|z i - z_2| ≤ r_act) := (Finset.mem_sdiff.mp hi).2 ∘
              fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
            have hgt : r_act < |(W_t *ᵥ h_prev) i| := by
              dsimp [z] at hnot; rw [add_sub_cancel_right] at hnot; linarith
            exact (pow_le_pow_left₀ hr_pos.le hgt.le 2).trans_eq (sq_abs _)
        _ ≤ vecNormSq (W_t *ᵥ h_prev) := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hS_le : (S.card : ℝ) ≤ ρ_out * (m : ℝ) := by
      have hdiv : (S.card : ℝ) ≤ (B_eff / r_act) ^ 2 * (m : ℝ) := by
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr_pos)]
        exact hS_mul.trans hWt_sq
      exact hdiv.trans (mul_le_mul_of_nonneg_right hε hm_pos.le)
    have hUS : (U_act.card : ℝ) + (S.card : ℝ) = (m : ℝ) := by
      exact_mod_cast (by simpa [S, Finset.compl_eq_univ_sdiff, Fintype.card_fin] using
        Finset.card_add_card_compl U_act : U_act.card + S.card = m)
    have hU_lb : (1 - ρ_out) * (m : ℝ) ≤ (U_act.card : ℝ) := by linarith
    have hU_sec : ∀ i ∈ U_act, w_min ≤ symSecant W.σ W.h (z i) := fun i hi =>
      hball (z i) (Finset.mem_filter.mp hi).2
    have havg : w_min * (1 - ρ_out) ≤ (1 / (m : ℝ)) * ∑ i : Fin m, symSecant W.σ W.h (z i) := by
      have hsumU : (U_act.card : ℝ) * w_min ≤ ∑ i : Fin m, symSecant W.σ W.h (z i) :=
        ((show (U_act.card : ℝ) * w_min = ∑ _i ∈ U_act, w_min by
            simp [Finset.sum_const, nsmul_eq_mul]).le.trans
          (Finset.sum_le_sum hU_sec)).trans
          (Finset.sum_le_univ_sum_of_nonneg fun i => (W.symSecant_regularity (z i) 0).1.1)
      have hm1 := mul_le_mul_of_nonneg_right hU_lb hw_pos.le
      calc w_min * (1 - ρ_out) = (1 / (m : ℝ)) * (((1 - ρ_out) * (m : ℝ)) * w_min) := by
              field_simp [hm_pos.ne']
        _ ≤ (1 / (m : ℝ)) * ((U_act.card : ℝ) * w_min) := mul_le_mul_of_nonneg_left hm1 (by positivity)
        _ ≤ (1 / (m : ℝ)) * ∑ i : Fin m, symSecant W.σ W.h (z i) :=
              mul_le_mul_of_nonneg_left hsumU (by positivity)
    exact ⟨hU_lb, hU_sec, havg⟩
  · intro i
    have hrow_eq : (U_coh * Qᵀ) i = Q *ᵥ (U_coh i) := by
      ext j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    let u_i : Fin r_task → ℝ := fun a => U_coh i a
    have hrow_u : (U_coh * Qᵀ) i = Q *ᵥ u_i := hrow_eq
    have hiso : vecNormSq ((U_coh * Qᵀ) i) = vecNormSq (U_coh i) := by
      rw [hrow_u]
      have hdot : (Q *ᵥ u_i) ⬝ᵥ (Q *ᵥ u_i) = u_i ⬝ᵥ u_i := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          hQ, Matrix.one_mulVec]
      simpa [u_i, vecNormSq, dotProduct, sq] using hdot
    refine ⟨hiso, ?_⟩
    rw [← hiso]
    unfold vecNormSq
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    change (W_0 i j + (U_coh * Qᵀ) i j + Δ_res i j) ^ 2 ≤
      3 * ((W_0 i j) ^ 2 + ((U_coh * Qᵀ) i j) ^ 2 + (Δ_res i j) ^ 2)
    nlinarith [sq_nonneg (W_0 i j - (U_coh * Qᵀ) i j),
      sq_nonneg (W_0 i j - Δ_res i j),
      sq_nonneg ((U_coh * Qᵀ) i j - Δ_res i j)]

/-! ## Section 3 — Disjoint Antipodal Valley Cohort Frame & `(M2)` Peeling Contrast Floor -/

/-- Canonical equivalence `Bool ≃ Fin 2` (`true ↦ 0`, `false ↦ 1`). -/
def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 0 else 1
  invFun i := decide (i.val = 0)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical collision-free embedding `(a, q_blk, ±) ∈ Fin r_task × Fin K × Bool ↪ Fin m`. -/
def cohortEmb {m r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m) :
    (Fin r_task × Fin K × Bool) ↪ Fin m :=
  (((Equiv.prodCongrRight fun _ : Fin r_task =>
      (Equiv.prodCongrRight fun _ : Fin K => boolEquivFin2).trans finProdFinEquiv).trans
    finProdFinEquiv).toEmbedding).trans
    ⟨Fin.castLE hKm, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Total active cohort index set `Finset (Fin m)` across all `r_task` valleys (`card = 2 * r_task * K`). -/
def cohortFinset {m r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m) : Finset (Fin m) :=
  Finset.univ.map (cohortEmb hKm)

/-- Per-valley active cohort index set `Finset (Fin m)` for valley `a` (`card = 2 * K`). -/
def cohortValleyFinset {m r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m) (a : Fin r_task) :
    Finset (Fin m) :=
  (Finset.univ : Finset (Fin K × Bool)).map
    ⟨fun qb => cohortEmb hKm (a, qb.1, qb.2),
      fun p₁ p₂ h => by have hi := (cohortEmb hKm).injective h; cases p₁; cases p₂; cases hi; rfl⟩

lemma cohortFinset_card {m r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m) :
    (cohortFinset hKm).card = r_task * (K * 2) := by simp [cohortFinset]

lemma cohortValleyFinset_card {m r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m) (a : Fin r_task) :
    (cohortValleyFinset hKm a).card = 2 * K := by simp [cohortValleyFinset, Nat.mul_comm]

/-- Antipodal valley cohort frame vector `s_a ∈ {-1, 0, +1}^m` spanning `K` random-signed pairs. -/
def antipodalCohortVec {m r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m)
    (s_pair : Fin r_task → Fin K → ℝ) (a : Fin r_task) (i : Fin m) : ℝ :=
  ∑ q_blk : Fin K,
    ((if i = cohortEmb hKm (a, q_blk, true) then s_pair a q_blk else 0) +
     (if i = cohortEmb hKm (a, q_blk, false) then -s_pair a q_blk else 0))

lemma antipodalCohortVec_sum_mul {m r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m)
    (s_pair : Fin r_task → Fin K → ℝ) (a : Fin r_task) (v : Fin m → ℝ) :
    ∑ i : Fin m, antipodalCohortVec hKm s_pair a i * v i =
      ∑ q_blk : Fin K, s_pair a q_blk *
        (v (cohortEmb hKm (a, q_blk, true)) - v (cohortEmb hKm (a, q_blk, false))) := by
  unfold antipodalCohortVec; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q_blk _ => ?_
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]; ring

lemma antipodalCohortVec_apply_emb {m r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m)
    (s_pair : Fin r_task → Fin K → ℝ) (a a' : Fin r_task) (q_blk : Fin K) (b : Bool) :
    antipodalCohortVec hKm s_pair a' (cohortEmb hKm (a, q_blk, b)) =
      if a = a' then (if b then s_pair a q_blk else -s_pair a q_blk) else 0 := by
  unfold antipodalCohortVec
  have hinj : ∀ (q : Fin K) (b' : Bool),
      (cohortEmb hKm (a, q_blk, b) = cohortEmb hKm (a', q, b')) ↔ (a = a' ∧ q_blk = q ∧ b = b') :=
    fun _ _ => by simp [(cohortEmb hKm).injective.eq_iff]
  simp only [hinj]; by_cases ha : a = a' <;> [ (subst ha; cases b <;> simp); simp [ha] ]

lemma antipodalCohortVec_eq_zero_of_not_mem {m r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m)
    (s_pair : Fin r_task → Fin K → ℝ) (a : Fin r_task) {i : Fin m}
    (hi : i ∉ cohortFinset hKm) : antipodalCohortVec hKm s_pair a i = 0 := by
  unfold antipodalCohortVec; refine Finset.sum_eq_zero fun q_blk _ => ?_
  have h1 : i ≠ cohortEmb hKm (a, q_blk, true) := fun h =>
    hi (Finset.mem_map.mpr ⟨(a, q_blk, true), Finset.mem_univ _, h.symm⟩)
  have h2 : i ≠ cohortEmb hKm (a, q_blk, false) := fun h =>
    hi (Finset.mem_map.mpr ⟨(a, q_blk, false), Finset.mem_univ _, h.symm⟩)
  simp [h1, h2]

lemma antipodalCohortVec_dot {m r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m)
    (s_pair : Fin r_task → Fin K → ℝ) (hs : ∀ a q, (s_pair a q) ^ 2 = 1) (a a' : Fin r_task) :
    antipodalCohortVec hKm s_pair a ⬝ᵥ antipodalCohortVec hKm s_pair a' =
      if a = a' then 2 * (K : ℝ) else 0 := by
  change ∑ i : Fin m, antipodalCohortVec hKm s_pair a i * antipodalCohortVec hKm s_pair a' i = _
  rw [antipodalCohortVec_sum_mul]
  by_cases ha : a = a'
  · subst ha; simp only [antipodalCohortVec_apply_emb, ↓reduceIte, Bool.false_eq_true]
    have hpt : ∀ q_blk : Fin K, s_pair a q_blk * (s_pair a q_blk - -s_pair a q_blk) = 2 :=
      fun q_blk => by linear_combination 2 * hs a q_blk
    refine (Finset.sum_congr rfl fun q_blk _ => hpt q_blk).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · simp [antipodalCohortVec_apply_emb, ha]

/-- **Universal `(M2)` Antipodal Cohort Peeling Contrast Lower Bound** (`0` extra `W.σ` hypotheses). -/
theorem antipodalCohortVec_contrast_lb (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    {m r_task K : ℕ} (hKm : r_task * (K * 2) ≤ m) (hK : 1 ≤ K)
    (s_pair : Fin r_task → Fin K → ℝ) (hs : ∀ a q, (s_pair a q) ^ 2 = 1)
    (a : Fin r_task) {u : ℝ} (hu : W.h ≤ u) (ξ : Fin m → ℝ) :
    let s_vec := antipodalCohortVec hKm s_pair a
    let Δh : Fin m → ℝ := fun i =>
      (W.σ (z_2 + (u * s_vec i + ξ i)) - W.σ (z_2 - (u * s_vec i + ξ i))) / 2
    (W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) / 2 -
      (W.L_σ / Real.sqrt (2 * (K : ℝ))) * Real.sqrt (∑ i ∈ cohortValleyFinset hKm a, (ξ i) ^ 2) ≤
      (1 / (2 * (K : ℝ))) * ∑ i : Fin m, s_vec i * Δh i := by
  intro s_vec Δh
  have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK); linarith
  set Δ0 : ℝ := (W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) / 2
  have hΔu_ge : Δ0 ≤ (W.σ (z_2 + u) - W.σ (z_2 - u)) / 2 := by
    dsimp [Δ0]; linarith [W.hσ_mono (z_2 + W.h) (z_2 + u) (by linarith),
      W.hσ_mono (z_2 - u) (z_2 - W.h) (by linarith)]
  have hunit_pt : ∀ (s e : ℝ), s ^ 2 = 1 →
      Δ0 - W.L_σ * |e| ≤ s * ((W.σ (z_2 + (u * s + e)) - W.σ (z_2 - (u * s + e))) / 2) :=
    fun s e hs1 => by
      rcases sq_eq_one_iff.mp hs1 with rfl | rfl
      · simp only [mul_one, one_mul]
        have hl1 := W.hσ_lip (z_2 + (u + e)) (z_2 + u)
        have hl2 := W.hσ_lip (z_2 - (u + e)) (z_2 - u)
        rw [show (z_2 + (u + e)) - (z_2 + u) = e by ring] at hl1
        rw [show (z_2 - (u + e)) - (z_2 - u) = -e by ring, abs_neg] at hl2
        linarith [(abs_le.mp hl1).1, (abs_le.mp hl2).2]
      · simp only [mul_neg, mul_one, neg_one_mul]
        have hl1 := W.hσ_lip (z_2 + (-u + e)) (z_2 - u)
        have hl2 := W.hσ_lip (z_2 - (-u + e)) (z_2 + u)
        rw [show (z_2 + (-u + e)) - (z_2 - u) = e by ring] at hl1
        rw [show (z_2 - (-u + e)) - (z_2 + u) = -e by ring, abs_neg] at hl2
        linarith [(abs_le.mp hl1).2, (abs_le.mp hl2).1]
  rw [antipodalCohortVec_sum_mul]
  have hpair_lb : ∀ q_blk : Fin K,
      2 * Δ0 - W.L_σ * (|ξ (cohortEmb hKm (a, q_blk, true))| +
        |ξ (cohortEmb hKm (a, q_blk, false))|) ≤
      s_pair a q_blk * (Δh (cohortEmb hKm (a, q_blk, true)) -
        Δh (cohortEmb hKm (a, q_blk, false))) := fun q_blk => by
    have hp := hunit_pt (s_pair a q_blk) (ξ (cohortEmb hKm (a, q_blk, true))) (hs a q_blk)
    have hm := hunit_pt (-s_pair a q_blk) (ξ (cohortEmb hKm (a, q_blk, false)))
      (by rw [neg_sq]; exact hs a q_blk)
    have hep : s_vec (cohortEmb hKm (a, q_blk, true)) = s_pair a q_blk := by
      simp [s_vec, antipodalCohortVec_apply_emb]
    have hem : s_vec (cohortEmb hKm (a, q_blk, false)) = -s_pair a q_blk := by
      simp [s_vec, antipodalCohortVec_apply_emb]
    dsimp [Δh]; rw [hep, hem]; linarith
  have hsum_lb := Finset.sum_le_sum fun q_blk (_ : q_blk ∈ Finset.univ) => hpair_lb q_blk
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum_lb
  have hl1_eq : ∑ q_blk : Fin K, (|ξ (cohortEmb hKm (a, q_blk, true))| +
      |ξ (cohortEmb hKm (a, q_blk, false))|) = ∑ i ∈ cohortValleyFinset hKm a, |ξ i| := by
    unfold cohortValleyFinset; rw [Finset.sum_map, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => by simp
  rw [hl1_eq] at hsum_lb
  have hcs : ∑ i ∈ cohortValleyFinset hKm a, |ξ i| ≤
      Real.sqrt (2 * (K : ℝ)) * Real.sqrt (∑ i ∈ cohortValleyFinset hKm a, (ξ i) ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (cohortValleyFinset hKm a) (fun _ => (1 : ℝ)) (|ξ ·|)
    simp only [one_mul, one_pow, sq_abs, Finset.sum_const, cohortValleyFinset_card,
      nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat] at hsq
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _), Real.sqrt_mul h2K_pos.le] at hrt
  have hmul_cs := mul_le_mul_of_nonneg_left hcs W.hL_pos.le
  have hsqrt_pos : 0 < Real.sqrt (2 * (K : ℝ)) := Real.sqrt_pos.mpr h2K_pos
  have hdiv_eq : (1 / (2 * (K : ℝ))) * ((K : ℝ) * (2 * Δ0) -
      W.L_σ * (Real.sqrt (2 * (K : ℝ)) * Real.sqrt (∑ i ∈ cohortValleyFinset hKm a, (ξ i) ^ 2))) =
      Δ0 - (W.L_σ / Real.sqrt (2 * (K : ℝ))) * Real.sqrt (∑ i ∈ cohortValleyFinset hKm a, (ξ i) ^ 2) := by
    have hsq2K : Real.sqrt (2 * (K : ℝ)) ^ 2 = 2 * (K : ℝ) := Real.sq_sqrt h2K_pos.le
    field_simp [h2K_pos.ne', hsqrt_pos.ne']
    linear_combination -W.L_σ * Real.sqrt (∑ i ∈ cohortValleyFinset hKm a, (ξ i) ^ 2) * hsq2K
  rw [← hdiv_eq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end
end Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear
