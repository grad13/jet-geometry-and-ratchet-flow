module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.LinearAlgebra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic
public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity

/-!
# JetWaveletClosure.Core: Gauss-Newton Contraction & CE Harmonic Decay
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
open Matrix
open scoped BigOperators
open Paper.Library.Common.LinearAlgebra Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Euclidean Vector Norm & Factorized Gauss–Newton Contraction -/

/-- Squared Euclidean norm `∑ i, (v i)²` on `Fin p → ℝ`. -/

lemma vecNormSq_nonneg {p : ℕ} (v : Fin p → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)
lemma vecNorm_nonneg {p : ℕ} (v : Fin p → ℝ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _
lemma sq_vecNorm {p : ℕ} (v : Fin p → ℝ) : vecNorm v ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)
lemma vecNorm_zero {p : ℕ} : vecNorm (0 : Fin p → ℝ) = 0 := by simp [vecNorm, vecNormSq]

lemma vecNorm_smul {p : ℕ} (c : ℝ) (v : Fin p → ℝ) : vecNorm (c • v) = |c| * vecNorm v := by
  have hsq : vecNormSq (c • v) = c ^ 2 * vecNormSq v := by
    unfold vecNormSq; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  unfold vecNorm
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma dotProduct_le_vecNorm_mul {p : ℕ} (u v : Fin p → ℝ) : u ⬝ᵥ v ≤ vecNorm u * vecNorm v := by
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
    rw [mul_pow, sq_vecNorm, sq_vecNorm]
    simpa [dotProduct, vecNormSq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have habs : |u ⬝ᵥ v| ≤ |vecNorm u * vecNorm v| := sq_le_sq.mp hcs
  rw [abs_of_nonneg (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))] at habs
  exact (le_abs_self _).trans habs

lemma vecNorm_add_le {p : ℕ} (u v : Fin p → ℝ) : vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hexp : vecNormSq (u + v) = vecNormSq u + 2 * (u ⬝ᵥ v) + vecNormSq v := by
    simp only [vecNormSq, dotProduct, Pi.add_apply]
    have hpt : ∀ i : Fin p, (u i + v i) ^ 2 = (u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2 :=
      fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hle : vecNormSq (u + v) ≤ (vecNorm u + vecNorm v) ^ 2 := by
    have hcs := dotProduct_le_vecNorm_mul u v
    have hsq : (vecNorm u + vecNorm v) ^ 2 =
        vecNormSq u + 2 * (vecNorm u * vecNorm v) + vecNormSq v := by
      rw [← sq_vecNorm u, ← sq_vecNorm v]; ring
    linarith
  have hnn : 0 ≤ vecNorm u + vecNorm v := add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)
  have hsqrt := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq hnn] at hsqrt
  exact hsqrt

lemma vecNorm_sub_le {p : ℕ} (u v : Fin p → ℝ) : vecNorm (u - v) ≤ vecNorm u + vecNorm v := by
  have hneg : vecNorm (-v) = vecNorm v := by simpa using vecNorm_smul (-1 : ℝ) v
  simpa [sub_eq_add_neg, hneg] using vecNorm_add_le u (-v)

lemma vecNorm_sum_le {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin p → ℝ)) :
    vecNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, vecNorm (f a) := by
  classical
  refine Finset.induction_on s (by simp [vecNorm_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (vecNorm_add_le (f a) (∑ b ∈ s, f b)).trans (add_le_add_right ih _)

/-- **Theorem 1A (limit-purged Spectral-Theorem-Free Factorized Gauss–Newton Contraction)**:
Whenever `0 ≤ η`, `0 ≤ lam_max`, `∀ w, ‖Jᵀ w‖₂² ≤ lam_max ‖w‖₂²`, and `η * lam_max ≤ 2`,
`vecNorm (v - η • ((Jᵀ * J) *ᵥ v)) ≤ vecNorm v`. -/
theorem gauss_newton_contraction_le_self {n p : ℕ} (J : Matrix (Fin n) (Fin p) ℝ)
    {η lam_max : ℝ} (hη : 0 ≤ η) (hlam : 0 ≤ lam_max)
    (hJ : ∀ w : Fin n → ℝ, vecNormSq (Jᵀ *ᵥ w) ≤ lam_max * vecNormSq w)
    (hstep : η * lam_max ≤ 2) (v : Fin p → ℝ) :
    vecNorm (v - η • ((Jᵀ * J) *ᵥ v)) ≤ vecNorm v := by
  have _ := hlam
  set w : Fin n → ℝ := J *ᵥ v
  set u : Fin p → ℝ := Jᵀ *ᵥ w
  have hu_eq : (Jᵀ * J) *ᵥ v = u := by dsimp [u, w]; rw [Matrix.mulVec_mulVec]
  have hdot : v ⬝ᵥ u = vecNormSq w := by
    have h1 : v ⬝ᵥ (Jᵀ *ᵥ w) = (J *ᵥ v) ⬝ᵥ w := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    dsimp [u, w] at h1 ⊢; rw [h1]; simp [dotProduct, vecNormSq, sq]
  have hexp : vecNormSq (v - η • u) =
      vecNormSq v - 2 * η * (v ⬝ᵥ u) + η ^ 2 * vecNormSq u := by
    simp only [vecNormSq, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hpt : ∀ i : Fin p, (v i - η * u i) ^ 2 =
        (v i) ^ 2 - 2 * η * (v i * u i) + η ^ 2 * (u i) ^ 2 := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hub : η ^ 2 * vecNormSq u ≤ η ^ 2 * (lam_max * vecNormSq w) :=
    mul_le_mul_of_nonneg_left (hJ w) (sq_nonneg η)
  have hdrop : 0 ≤ η * (2 - η * lam_max) * vecNormSq w :=
    mul_nonneg (mul_nonneg hη (by linarith)) (vecNormSq_nonneg w)
  have hsq_le : vecNormSq (v - η • ((Jᵀ * J) *ᵥ v)) ≤ vecNormSq v := by
    rw [hu_eq, hexp, hdot]; nlinarith
  exact Real.sqrt_le_sqrt hsq_le

/-- **Theorem 1B (limit-purged Coupled Gauss–Newton Contraction & Residual Product Envelope)**. -/
theorem coupled_gn_residual_step_and_product {n p : ℕ}
    (J : ℕ → Matrix (Fin n) (Fin p) ℝ) (H_res : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Δ ξ : ℕ → (Fin p → ℝ)) (lam_max r_ce : ℕ → ℝ) {η C_H C_src e_0 : ℝ} (τ : ℕ)
    (hη : 0 ≤ η) (hCH : 0 ≤ C_H) (hCsrc : 0 ≤ C_src) (he0 : 0 ≤ e_0) (hΔ0 : Δ 0 = 0)
    (hlam : ∀ t < τ, 0 ≤ lam_max t) (hr_nn : ∀ t < τ, 0 ≤ r_ce t)
    (hJ : ∀ t < τ, ∀ w : Fin n → ℝ, vecNormSq ((J t)ᵀ *ᵥ w) ≤ lam_max t * vecNormSq w)
    (hstep_gn : ∀ t < τ, η * lam_max t ≤ 2)
    (hH : ∀ t < τ, ∀ v : Fin p → ℝ, vecNorm (H_res t *ᵥ v) ≤ C_H * r_ce t * vecNorm v)
    (hξ : ∀ t < τ, vecNorm (ξ t) ≤ η * C_src * r_ce t * e_0)
    (hrec : ∀ t < τ,
      Δ (t + 1) = (Δ t - η • (((J t)ᵀ * J t) *ᵥ Δ t)) + η • (H_res t *ᵥ Δ t) + ξ t) :
    vecNorm (Δ τ) ≤ Real.exp (C_H * ∑ t ∈ Finset.range τ, η * r_ce t) *
      (C_src * (∑ t ∈ Finset.range τ, η * r_ce t) * e_0) := by
  have hind : ∀ k : ℕ, k ≤ τ →
      vecNorm (Δ k) ≤
        Real.exp (C_H * ∑ t ∈ Finset.range k, η * r_ce t) *
          (C_src * (∑ t ∈ Finset.range k, η * r_ce t) * e_0) := by
    intro k
    induction k with
    | zero => intro _; simp [hΔ0, vecNorm_zero]
    | succ k ih =>
      intro hk_le
      have hk : k < τ := Nat.lt_of_succ_le hk_le
      have hih := ih (Nat.le_of_lt hk)
      set S_k : ℝ := ∑ t ∈ Finset.range k, η * r_ce t
      set δ : ℝ := η * r_ce k
      have hSk_nn : 0 ≤ S_k := Finset.sum_nonneg fun t ht =>
        mul_nonneg hη (hr_nn t (lt_trans (Finset.mem_range.mp ht) hk))
      have hδ_nn : 0 ≤ δ := mul_nonneg hη (hr_nn k hk)
      have hone : vecNorm (Δ (k + 1)) ≤ (1 + C_H * δ) * vecNorm (Δ k) + C_src * δ * e_0 := by
        rw [hrec k hk]
        have h1 := vecNorm_add_le
          ((Δ k - η • (((J k)ᵀ * J k) *ᵥ Δ k)) + η • (H_res k *ᵥ Δ k)) (ξ k)
        have h2 := vecNorm_add_le
          (Δ k - η • (((J k)ᵀ * J k) *ᵥ Δ k)) (η • (H_res k *ᵥ Δ k))
        have hgn := gauss_newton_contraction_le_self (J k) hη (hlam k hk)
          (hJ k hk) (hstep_gn k hk) (Δ k)
        have hsmul : vecNorm (η • (H_res k *ᵥ Δ k)) ≤ η * (C_H * r_ce k * vecNorm (Δ k)) := by
          rw [vecNorm_smul, abs_of_nonneg hη]
          exact mul_le_mul_of_nonneg_left (hH k hk (Δ k)) hη
        have hxi := hξ k hk
        dsimp [δ]; linarith
      have hterm1 : (1 + C_H * δ) * vecNorm (Δ k) ≤
          Real.exp (C_H * (S_k + δ)) * (C_src * S_k * e_0) := by
        have ha : (1 + C_H * δ) * vecNorm (Δ k) ≤ Real.exp (C_H * δ) * vecNorm (Δ k) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (C_H * δ)])
            (vecNorm_nonneg _)
        have hb := mul_le_mul_of_nonneg_left hih (Real.exp_pos (C_H * δ)).le
        have hc : Real.exp (C_H * δ) * (Real.exp (C_H * S_k) * (C_src * S_k * e_0)) =
            Real.exp (C_H * (S_k + δ)) * (C_src * S_k * e_0) := by
          have hexp : Real.exp (C_H * δ) * Real.exp (C_H * S_k) =
              Real.exp (C_H * (S_k + δ)) := by rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (C_H * δ) * (Real.exp (C_H * S_k) * (C_src * S_k * e_0))
              = (Real.exp (C_H * δ) * Real.exp (C_H * S_k)) * (C_src * S_k * e_0) := by ring
            _ = Real.exp (C_H * (S_k + δ)) * (C_src * S_k * e_0) := by rw [hexp]
        exact ha.trans (hb.trans_eq hc)
      have hterm2 : C_src * δ * e_0 ≤ Real.exp (C_H * (S_k + δ)) * (C_src * δ * e_0) := by
        have hge1 : (1 : ℝ) ≤ Real.exp (C_H * (S_k + δ)) :=
          Real.one_le_exp (mul_nonneg hCH (add_nonneg hSk_nn hδ_nn))
        simpa [one_mul] using
          mul_le_mul_of_nonneg_right hge1 (mul_nonneg (mul_nonneg hCsrc hδ_nn) he0)
      rw [Finset.sum_range_succ]
      change vecNorm (Δ (k + 1)) ≤
        Real.exp (C_H * (S_k + δ)) * (C_src * (S_k + δ) * e_0)
      linarith
  exact hind τ le_rfl

/-! ## Section 2 — Cross-Entropy Harmonic Telescoping & `(T, η)`-Free Polynomial Goal Bound -/

/-- **Theorem 2A (limit-purged Cross-Entropy Harmonic Residual Telescoping Log Bound)**:
Under active Cross-Entropy harmonic decay `r_ce t ≤ L_0 / (1 + η * μ_act * t)` (`η * μ_act ≤ 1`)
up to target tolerance `ε_goal` (`1 + η * μ_act * τ_hit ≤ L_0 / ε_goal`), pure limit-purged logarithmic
telescoping proves `∑_{t < τ_hit} η * r_ce t ≤ (2 * L_0 / μ_act) * log (L_0 / ε_goal)` with **zero**
dependence on `η` or `τ_hit`. -/
theorem ce_harmonic_residual_telescoping_log_bound (r_ce : ℕ → ℝ) (τ_hit : ℕ)
    {η μ_act L_0 ε_goal : ℝ}
    (hη : 0 < η) (hμ : 0 < μ_act) (hημ : η * μ_act ≤ 1)
    (hε : 0 < ε_goal) (hεL : ε_goal ≤ L_0)
    (hr_nn : ∀ t < τ_hit, 0 ≤ r_ce t)
    (hr_harm : ∀ t < τ_hit, r_ce t ≤ L_0 / (1 + η * μ_act * (t : ℝ)))
    (hhit : 1 + η * μ_act * (τ_hit : ℝ) ≤ L_0 / ε_goal) :
    ∑ t ∈ Finset.range τ_hit, η * r_ce t ≤ (2 * L_0 / μ_act) * Real.log (L_0 / ε_goal) := by
  have _ := hr_nn
  have hL0_pos : 0 < L_0 := lt_of_lt_of_le hε hεL
  have hημ_pos : 0 < η * μ_act := mul_pos hη hμ
  let a : ℕ → ℝ := fun t => 1 + η * μ_act * (t : ℝ)
  have ha_ge1 : ∀ t : ℕ, 1 ≤ a t := fun t => by
    dsimp [a]; linarith [mul_nonneg hημ_pos.le (Nat.cast_nonneg t)]
  have ha_pos : ∀ t : ℕ, 0 < a t := fun t => lt_of_lt_of_le one_pos (ha_ge1 t)
  have ha_succ : ∀ t : ℕ, a (t + 1) = a t + η * μ_act := fun t => by
    dsimp [a]; push_cast; ring
  have hstep_log : ∀ t : ℕ, (η * μ_act) / a t ≤ 2 * (Real.log (a (t + 1)) - Real.log (a t)) := by
    intro t
    have h1 : a t / a (t + 1) ≤ Real.exp (-((η * μ_act) / a (t + 1))) := by
      have ha1_ne : a (t + 1) ≠ 0 := (ha_pos (t + 1)).ne'
      have heq : a t / a (t + 1) = -((η * μ_act) / a (t + 1)) + 1 := by
        field_simp [ha1_ne]; rw [ha_succ t]; ring
      rw [heq]; exact Real.add_one_le_exp _
    have hlog := Real.log_le_log (div_pos (ha_pos t) (ha_pos (t + 1))) h1
    rw [Real.log_div (ha_pos t).ne' (ha_pos (t + 1)).ne', Real.log_exp] at hlog
    have h2 : (η * μ_act) / a t ≤ 2 * ((η * μ_act) / a (t + 1)) := by
      have ha_2 : a (t + 1) ≤ 2 * a t := by rw [ha_succ t]; linarith [ha_ge1 t]
      rw [mul_div_assoc', div_le_div_iff₀ (ha_pos t) (ha_pos (t + 1))]
      nlinarith
    linarith
  have htel : ∀ n : ℕ, ∑ t ∈ Finset.range n, (Real.log (a (t + 1)) - Real.log (a t)) =
      Real.log (a n) := by
    intro n
    induction n with
    | zero => simp [a]
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_le : ∑ t ∈ Finset.range τ_hit, η * r_ce t ≤
      (2 * L_0 / μ_act) *
        ∑ t ∈ Finset.range τ_hit, (Real.log (a (t + 1)) - Real.log (a t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht_lt : t < τ_hit := Finset.mem_range.mp ht
    have hrt : η * r_ce t ≤ (L_0 / μ_act) * ((η * μ_act) / a t) := by
      calc η * r_ce t
          ≤ η * (L_0 / a t) := mul_le_mul_of_nonneg_left (hr_harm t ht_lt) hη.le
        _ = (L_0 / μ_act) * ((η * μ_act) / a t) := by
              field_simp [hμ.ne', (ha_pos t).ne']
    have h2 := mul_le_mul_of_nonneg_left (hstep_log t) (div_pos hL0_pos hμ).le
    exact (hrt.trans h2).trans_eq (by ring)
  rw [htel τ_hit] at hsum_le
  have hlog_hit : Real.log (a τ_hit) ≤ Real.log (L_0 / ε_goal) :=
    Real.log_le_log (ha_pos τ_hit) hhit
  exact hsum_le.trans
    (mul_le_mul_of_nonneg_left hlog_hit (div_nonneg (by linarith) hμ.le))

/-- **Theorem 2B (limit-purged `(T, η)`-Free Polynomial Goal Amplification Bound)**:
Under the hypotheses of `ce_harmonic_residual_telescoping_log_bound`, the Cross-Hessian cumulative
amplification factor up to `ε_goal` is bounded by the **`(T, η)`-free polynomial power**
`exp(C_H ∑_{t < τ_hit} η r_ce t) ≤ (L_0 / ε_goal) ^ (2 * C_H * L_0 / μ_act)`. -/
theorem ce_polynomial_goal_amplification_bound (r_ce : ℕ → ℝ) (τ_hit : ℕ)
    {η μ_act C_H L_0 ε_goal : ℝ}
    (hη : 0 < η) (hμ : 0 < μ_act) (hημ : η * μ_act ≤ 1) (hCH : 0 ≤ C_H)
    (hε : 0 < ε_goal) (hεL : ε_goal ≤ L_0)
    (hr_nn : ∀ t < τ_hit, 0 ≤ r_ce t)
    (hr_harm : ∀ t < τ_hit, r_ce t ≤ L_0 / (1 + η * μ_act * (t : ℝ)))
    (hhit : 1 + η * μ_act * (τ_hit : ℝ) ≤ L_0 / ε_goal) :
    Real.exp (C_H * ∑ t ∈ Finset.range τ_hit, η * r_ce t) ≤
      (L_0 / ε_goal) ^ (2 * C_H * L_0 / μ_act) := by
  have hL0_pos : 0 < L_0 := lt_of_lt_of_le hε hεL
  have hratio_pos : 0 < L_0 / ε_goal := div_pos hL0_pos hε
  have hbud := ce_harmonic_residual_telescoping_log_bound r_ce τ_hit
    hη hμ hημ hε hεL hr_nn hr_harm hhit
  have hmul := mul_le_mul_of_nonneg_left hbud hCH
  rw [Real.rpow_def_of_pos hratio_pos]
  apply Real.exp_le_exp.mpr
  linarith [show C_H * ((2 * L_0 / μ_act) * Real.log (L_0 / ε_goal)) =
    Real.log (L_0 / ε_goal) * (2 * C_H * L_0 / μ_act) by ring]

end
end Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
