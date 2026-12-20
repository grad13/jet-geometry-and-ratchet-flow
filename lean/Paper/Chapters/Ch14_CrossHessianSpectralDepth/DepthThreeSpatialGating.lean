module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_HingePrimitives
public import Paper.Library.Common.ElementaryExpBounds
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch14_CrossHessianSpectralDepth.DepthThreeSpatialGating

Chapter 14 (`\label{thm:hinge-depth}` and `\label{thm:hinge-spatial-gating}`):
1. `shallow_leakage_vs_deep_clamp`: Discrete finite-step recurrence
   `u (t + 1) = u t + η * c * (u t) ^ (D - 1)` contrasting `D = 2` geometric leakage
   above `Γ^ρ u_init^{1-ρ}` with `D = p + 2 ≥ 3` monotone inverse-power telescoping
   and uniform `O(u_init)` clamp `u_init (1 - ρ)^{-1/p}`.
2. `head_block_gating_compression`: Head-block compact-support spatial gating and
   low-rank trunk compression with strict joint factor `p_U (d_U / d) < 1`.
-/

namespace Paper.Chapters.Ch14_CrossHessianSpectralDepth.DepthThreeSpatialGating

open Real
export Paper.Library.Common.ElementaryExpBounds (zero_of_exp_decay_on_nonpos)

@[expose] public section
noncomputable section
set_option autoImplicit false

private lemma one_add_pow_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    ∀ p : ℕ, (1 + x) ^ p - 1 ≤ (p : ℝ) * x * (1 + x) ^ p
  | 0 => by simp
  | k + 1 => by
    have ih := one_add_pow_sub_one_le hx k
    have h1x_nn : 0 ≤ 1 + x := by linarith
    have hpow_ge : 1 ≤ (1 + x) ^ (k + 1) := one_le_pow₀ (by linarith)
    have hmul : (1 + x) * ((1 + x) ^ k - 1) ≤ (1 + x) * ((k : ℝ) * x * (1 + x) ^ k) :=
      mul_le_mul_of_nonneg_left ih h1x_nn
    have hsplit : (1 + x) ^ (k + 1) - 1 = (1 + x) * ((1 + x) ^ k - 1) + x := by
      rw [pow_succ']
      ring
    have hrhs : (1 + x) * ((k : ℝ) * x * (1 + x) ^ k) =
        (k : ℝ) * x * (1 + x) ^ (k + 1) := by
      rw [pow_succ']
      ring
    have hpush : ((k + 1 : ℕ) : ℝ) * x * (1 + x) ^ (k + 1) =
        (k : ℝ) * x * (1 + x) ^ (k + 1) + x * (1 + x) ^ (k + 1) := by
      push_cast
      ring
    have hx_le : x ≤ x * (1 + x) ^ (k + 1) := by nlinarith
    linarith

private lemma rho_lt_disc_ratio {c0 c1 η : ℝ}
    (hc1 : 0 < c1) (hc01 : c1 < c0) (hη : 0 < η) :
    c1 / c0 < Real.log (1 + η * c1) / Real.log (1 + η * c0) := by
  have hc0 : 0 < c0 := lt_trans hc1 hc01
  set ρ := c1 / c0
  set x := 1 + η * c0
  set μ := 1 + η * c1
  have hρ_pos : 0 < ρ := div_pos hc1 hc0
  have hρ_lt : ρ < 1 := (div_lt_one hc0).mpr hc01
  have hμ_gt : 1 < μ := by dsimp [μ]; nlinarith
  have hμ_pos : 0 < μ := lt_trans zero_lt_one hμ_gt
  have hx_gt_μ : μ < x := by dsimp [μ, x]; nlinarith
  have hx_pos : 0 < x := lt_trans hμ_pos hx_gt_μ
  have hlog_x_pos : 0 < Real.log x := Real.log_pos (lt_trans hμ_gt hx_gt_μ)
  have hx_div_ne : x / μ - 1 ≠ 0 := by
    have hgt : 1 < x / μ := (one_lt_div hμ_pos).mpr hx_gt_μ
    linarith
  have h1_div_ne : 1 / μ - 1 ≠ 0 := by
    have hlt : 1 / μ < 1 := (div_lt_one hμ_pos).mpr hμ_gt
    linarith
  have hx_exp : x / μ < Real.exp (x / μ - 1) := by
    have h := Real.add_one_lt_exp hx_div_ne
    linarith
  have h1_exp : 1 / μ < Real.exp (1 / μ - 1) := by
    have h := Real.add_one_lt_exp h1_div_ne
    linarith
  have hx_log : Real.log x - Real.log μ < x / μ - 1 := by
    have h := Real.log_lt_log (div_pos hx_pos hμ_pos) hx_exp
    rwa [Real.log_div hx_pos.ne' hμ_pos.ne', Real.log_exp] at h
  have h1_log : -Real.log μ < 1 / μ - 1 := by
    have h := Real.log_lt_log (div_pos zero_lt_one hμ_pos) h1_exp
    rwa [Real.log_div one_ne_zero hμ_pos.ne', Real.log_one, zero_sub, Real.log_exp] at h
  have hcomb : ρ * (Real.log x - Real.log μ) + (1 - ρ) * (-Real.log μ) <
      ρ * (x / μ - 1) + (1 - ρ) * (1 / μ - 1) := by
    have ha := mul_lt_mul_of_pos_left hx_log hρ_pos
    have hb := mul_lt_mul_of_pos_left h1_log (sub_pos.mpr hρ_lt)
    linarith
  have hrhs : ρ * (x / μ - 1) + (1 - ρ) * (1 / μ - 1) = 0 := by
    dsimp [ρ, x, μ]
    field_simp [hc0.ne', hμ_pos.ne']
    ring
  have hlog_ineq : ρ * Real.log x < Real.log μ := by linarith
  exact (lt_div_iff₀ hlog_x_pos).mpr hlog_ineq

private lemma gated_head_row_energy_le {E_in E_out : Type*}
    [NormedAddCommGroup E_in] [NormedSpace ℝ E_in]
    [NormedAddCommGroup E_out] [NormedSpace ℝ E_out]
    {d_U : ℕ} {M_head : ℝ} (J : E_in →L[ℝ] E_out) (v : Fin d_U → E_in)
    (hJ_op : ‖J‖ ≤ 1) (hv_bd : ∀ k, ‖v k‖ ≤ M_head) :
    ∑ k : Fin d_U, ‖J (v k)‖ ^ 2 ≤ (d_U : ℝ) * M_head ^ 2 := by
  have hle : ∑ k : Fin d_U, ‖J (v k)‖ ^ 2 ≤ ∑ _k : Fin d_U, M_head ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : ‖J (v k)‖ ≤ ‖J‖ * ‖v k‖ := J.le_opNorm (v k)
    have h2 : ‖J‖ * ‖v k‖ ≤ 1 * M_head :=
      mul_le_mul hJ_op (hv_bd k) (norm_nonneg _) zero_le_one
    have h3 : ‖J (v k)‖ ≤ M_head := by linarith
    have h0 : 0 ≤ ‖J (v k)‖ := norm_nonneg _
    nlinarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  exact hle

/-- **Theorem 14.3 (Discrete Shallow `D = 2` Leakage vs. Deep `D = p + 2 ≥ 3` Clamp)**:
For `0 < c₁ < c₀`, `ρ := c₁ / c₀`, `0 < u_init < Γ`, step size `η > 0`, and `p := D - 2 ≥ 1`:
1. Discrete rate ratio `ρ_disc := log(1 + η c₁) / log(1 + η c₀)` obeys `0 < ρ < ρ_disc < 1`.
2. For `D = 2`, `u (t + 1) = u t + η c u t` yields exact geometric growth `(1 + η c)^t * u_init`.
3. At any step `t₀` with `Γ ≤ u₀ t₀`, `u₁ t₀ ≥ Γ^{ρ_disc} u_init^{1-ρ_disc} > Γ^ρ u_init^{1-ρ}`.
4. For `D = p + 2 ≥ 3`, `u₁ (t + 1) = u₁ t + η c₁ (u₁ t)^{p+1}` stays positive, obeys
   `0 < (u₁ t)^{-p} - (u₁ (t + 1))^{-p} ≤ p η c₁`, and stays clamped to `u_init (1 - ρ)^{-1/p}`
   for every step `t : ℕ` with `p c₀ u_init^p (η t) < 1`. -/
theorem shallow_leakage_vs_deep_clamp
    (c0 c1 u_init Gamma η : ℝ) (p : ℕ)
    (hc1 : 0 < c1) (hc01 : c1 < c0) (hu : 0 < u_init) (hG : u_init < Gamma)
    (hη : 0 < η) (hp : 1 ≤ p) :
    let rho := c1 / c0
    let rho_disc := Real.log (1 + η * c1) / Real.log (1 + η * c0)
    (0 < rho ∧ rho < rho_disc ∧ rho_disc < 1) ∧
    (∀ (c : ℝ) (u : ℕ → ℝ),
      u 0 = u_init → (∀ t : ℕ, u (t + 1) = u t + η * c * u t) →
      ∀ t : ℕ, u t = (1 + η * c) ^ t * u_init) ∧
    (∀ u0 u1 : ℕ → ℝ,
      u0 0 = u_init → (∀ t : ℕ, u0 (t + 1) = u0 t + η * c0 * u0 t) →
      u1 0 = u_init → (∀ t : ℕ, u1 (t + 1) = u1 t + η * c1 * u1 t) →
      ∀ t0 : ℕ, Gamma ≤ u0 t0 →
        Gamma ^ rho * u_init ^ (1 - rho) < Gamma ^ rho_disc * u_init ^ (1 - rho_disc) ∧
        Gamma ^ rho_disc * u_init ^ (1 - rho_disc) ≤ u1 t0) ∧
    (∀ u1 : ℕ → ℝ,
      u1 0 = u_init → (∀ t : ℕ, u1 (t + 1) = u1 t + η * c1 * (u1 t) ^ (p + 1)) →
      (∀ t : ℕ, 0 < u1 t) ∧
      (∀ t : ℕ,
        0 < ((u1 t) ^ p)⁻¹ - ((u1 (t + 1)) ^ p)⁻¹ ∧
        ((u1 t) ^ p)⁻¹ - ((u1 (t + 1)) ^ p)⁻¹ ≤ (p : ℝ) * η * c1) ∧
      (∀ t : ℕ, (p : ℝ) * c0 * u_init ^ p * (η * (t : ℝ)) < 1 →
        0 < (1 - rho) * (u_init ^ p)⁻¹ ∧
        (1 - rho) * (u_init ^ p)⁻¹ < ((u1 t) ^ p)⁻¹ ∧
        u1 t ≤ u_init * (1 - rho) ^ (-(1 / (p : ℝ))))) := by
  intro rho rho_disc
  have hc0 : 0 < c0 := lt_trans hc1 hc01
  have hGamma : 0 < Gamma := lt_trans hu hG
  have hρ_pos : 0 < rho := div_pos hc1 hc0
  have hρ_lt_disc : rho < rho_disc := rho_lt_disc_ratio hc1 hc01 hη
  have h1c0_gt : 1 < 1 + η * c0 := by nlinarith
  have h1c0_pos : 0 < 1 + η * c0 := lt_trans zero_lt_one h1c0_gt
  have h1c1_gt : 1 < 1 + η * c1 := by nlinarith
  have h1c1_pos : 0 < 1 + η * c1 := lt_trans zero_lt_one h1c1_gt
  have h1c1_lt : 1 + η * c1 < 1 + η * c0 := by nlinarith
  have hlog0_pos : 0 < Real.log (1 + η * c0) := Real.log_pos h1c0_gt
  have hρd_lt : rho_disc < 1 :=
    (div_lt_one hlog0_pos).mpr (Real.log_lt_log h1c1_pos h1c1_lt)
  have hρd_pos : 0 < rho_disc := lt_trans hρ_pos hρ_lt_disc
  have hρ_lt : rho < 1 := lt_trans hρ_lt_disc hρd_lt
  have hgeom : ∀ (c : ℝ) (u : ℕ → ℝ),
      u 0 = u_init → (∀ t : ℕ, u (t + 1) = u t + η * c * u t) →
      ∀ t : ℕ, u t = (1 + η * c) ^ t * u_init := by
    intro c u hu0 hstep t
    induction t with
    | zero => simp [hu0]
    | succ k ih =>
      rw [hstep k, ih, pow_succ']
      ring
  refine ⟨⟨hρ_pos, hρ_lt_disc, hρd_lt⟩, hgeom, ?_, ?_⟩
  · intro u0 u1 hu0 hstep0 hu1 hstep1 t0 hcross
    have hu0_eq : u0 t0 = (1 + η * c0) ^ t0 * u_init := hgeom c0 u0 hu0 hstep0 t0
    have hu1_eq : u1 t0 = (1 + η * c1) ^ t0 * u_init := hgeom c1 u1 hu1 hstep1 t0
    have hrat_gt : 1 < Gamma / u_init := (one_lt_div hu).mpr hG
    have hrat_pos : 0 < Gamma / u_init := lt_trans zero_lt_one hrat_gt
    have hlog_rat_pos : 0 < Real.log (Gamma / u_init) := Real.log_pos hrat_gt
    have hrpow_id : ∀ r : ℝ,
        u_init * (Gamma / u_init) ^ r = Gamma ^ r * u_init ^ (1 - r) := by
      intro r
      rw [Real.div_rpow hGamma.le hu.le]
      have h1 : u_init * (Gamma ^ r / u_init ^ r) =
          Gamma ^ r * (u_init / u_init ^ r) := by ring
      rw [h1]
      congr 1
      rw [Real.rpow_sub hu, Real.rpow_one]
    have hstrict_pow : (Gamma / u_init) ^ rho < (Gamma / u_init) ^ rho_disc := by
      rw [Real.rpow_def_of_pos hrat_pos, Real.rpow_def_of_pos hrat_pos]
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hρ_lt_disc hlog_rat_pos)
    have hstrict : Gamma ^ rho * u_init ^ (1 - rho) <
        Gamma ^ rho_disc * u_init ^ (1 - rho_disc) := by
      rw [← hrpow_id rho, ← hrpow_id rho_disc]
      exact mul_lt_mul_of_pos_left hstrict_pow hu
    have hrat_le : Gamma / u_init ≤ (1 + η * c0) ^ t0 := by
      rw [div_le_iff₀ hu]
      linarith
    have hpow_le : (Gamma / u_init) ^ rho_disc ≤ ((1 + η * c0) ^ t0) ^ rho_disc :=
      Real.rpow_le_rpow hrat_pos.le hrat_le hρd_pos.le
    have hbase_eq : (1 + η * c0) ^ rho_disc = 1 + η * c1 := by
      rw [Real.rpow_def_of_pos h1c0_pos]
      have hmul : Real.log (1 + η * c0) * rho_disc = Real.log (1 + η * c1) := by
        dsimp [rho_disc]
        field_simp [hlog0_pos.ne']
      rw [hmul, Real.exp_log h1c1_pos]
    have hpow_eq : ((1 + η * c0) ^ t0) ^ rho_disc = (1 + η * c1) ^ t0 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1c0_pos.le,
        mul_comm (t0 : ℝ) rho_disc, Real.rpow_mul h1c0_pos.le,
        hbase_eq, Real.rpow_natCast]
    rw [hpow_eq] at hpow_le
    have hleak : Gamma ^ rho_disc * u_init ^ (1 - rho_disc) ≤ u1 t0 := by
      rw [← hrpow_id rho_disc, hu1_eq, mul_comm ((1 + η * c1) ^ t0) u_init]
      exact mul_le_mul_of_nonneg_left hpow_le hu.le
    exact ⟨hstrict, hleak⟩
  · intro u1 hu1 hstep1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
    have hu1_pos : ∀ t : ℕ, 0 < u1 t := by
      intro t
      induction t with
      | zero => rwa [hu1]
      | succ k ih =>
        rw [hstep1 k]
        have hinc : 0 < η * c1 * (u1 k) ^ (p + 1) :=
          mul_pos (mul_pos hη hc1) (pow_pos ih (p + 1))
        linarith
    have htele : ∀ t : ℕ,
        0 < ((u1 t) ^ p)⁻¹ - ((u1 (t + 1)) ^ p)⁻¹ ∧
        ((u1 t) ^ p)⁻¹ - ((u1 (t + 1)) ^ p)⁻¹ ≤ (p : ℝ) * η * c1 := by
      intro t
      set x := η * c1 * (u1 t) ^ p
      have hup_pos : 0 < (u1 t) ^ p := pow_pos (hu1_pos t) p
      have hx_pos : 0 < x := mul_pos (mul_pos hη hc1) hup_pos
      have hstep_fac : u1 (t + 1) = u1 t * (1 + x) := by
        rw [hstep1 t]
        dsimp [x]
        rw [pow_succ']
        ring
      have hpow_fac : (u1 (t + 1)) ^ p = (u1 t) ^ p * (1 + x) ^ p := by
        rw [hstep_fac, mul_pow]
      have h1x_pos : 0 < (1 + x) ^ p := pow_pos (by linarith) p
      have h1x_gt : 1 < (1 + x) ^ p := by
        have h := pow_lt_pow_left₀ (by linarith : (1 : ℝ) < 1 + x)
          zero_le_one (by omega : p ≠ 0)
        simpa using h
      have hdiff : ((u1 t) ^ p)⁻¹ - ((u1 (t + 1)) ^ p)⁻¹ =
          ((u1 t) ^ p)⁻¹ * (((1 + x) ^ p - 1) / (1 + x) ^ p) := by
        rw [hpow_fac]
        field_simp [hup_pos.ne', h1x_pos.ne']
      have hpos_step : 0 < ((u1 t) ^ p)⁻¹ - ((u1 (t + 1)) ^ p)⁻¹ := by
        rw [hdiff]
        exact mul_pos (inv_pos.mpr hup_pos) (div_pos (by linarith) h1x_pos)
      have hnum_le : (1 + x) ^ p - 1 ≤ (p : ℝ) * x * (1 + x) ^ p :=
        one_add_pow_sub_one_le hx_pos.le p
      have hfrac_le : ((1 + x) ^ p - 1) / (1 + x) ^ p ≤ (p : ℝ) * x :=
        (div_le_iff₀ h1x_pos).mpr hnum_le
      have hup_step : ((u1 t) ^ p)⁻¹ - ((u1 (t + 1)) ^ p)⁻¹ ≤ (p : ℝ) * η * c1 := by
        rw [hdiff]
        calc ((u1 t) ^ p)⁻¹ * (((1 + x) ^ p - 1) / (1 + x) ^ p)
            ≤ ((u1 t) ^ p)⁻¹ * ((p : ℝ) * x) :=
              mul_le_mul_of_nonneg_left hfrac_le (inv_nonneg.mpr hup_pos.le)
          _ = (p : ℝ) * η * c1 := by
              dsimp [x]
              field_simp [hup_pos.ne']
      exact ⟨hpos_step, hup_step⟩
    have hsum_lb : ∀ t : ℕ,
        (u_init ^ p)⁻¹ - (p : ℝ) * c1 * (η * (t : ℝ)) ≤ ((u1 t) ^ p)⁻¹ := by
      intro t
      induction t with
      | zero => simp [hu1]
      | succ k ih =>
        have hst := (htele k).2
        push_cast
        linarith
    refine ⟨hu1_pos, htele, fun t hlt => ?_⟩
    have h1m_pos : 0 < 1 - rho := sub_pos.mpr hρ_lt
    have hu_p_pos : 0 < u_init ^ p := pow_pos hu p
    have hu_inv_pos : 0 < (u_init ^ p)⁻¹ := inv_pos.mpr hu_p_pos
    have hpc0t : (p : ℝ) * c0 * (η * (t : ℝ)) < (u_init ^ p)⁻¹ := by
      have h1 := mul_lt_mul_of_pos_right hlt hu_inv_pos
      have h2 : ((p : ℝ) * c0 * u_init ^ p * (η * (t : ℝ))) * (u_init ^ p)⁻¹ =
          (p : ℝ) * c0 * (η * (t : ℝ)) := by
        field_simp [hu_p_pos.ne']
      rwa [h2, one_mul] at h1
    have hpc1t : (p : ℝ) * c1 * (η * (t : ℝ)) < rho * (u_init ^ p)⁻¹ := by
      have h1 : (p : ℝ) * c1 * (η * (t : ℝ)) =
          rho * ((p : ℝ) * c0 * (η * (t : ℝ))) := by
        dsimp [rho]
        field_simp [hc0.ne']
      rw [h1]
      exact mul_lt_mul_of_pos_left hpc0t hρ_pos
    have hlhs_pos : 0 < (1 - rho) * (u_init ^ p)⁻¹ := mul_pos h1m_pos hu_inv_pos
    have hinv_gt : (1 - rho) * (u_init ^ p)⁻¹ < ((u1 t) ^ p)⁻¹ := by
      have hlin := hsum_lb t
      linarith
    have hut_p_pos : 0 < (u1 t) ^ p := pow_pos (hu1_pos t) p
    have hpow_le : (u1 t) ^ p ≤ u_init ^ p / (1 - rho) := by
      have hinv_le := (inv_le_inv₀ (inv_pos.mpr hut_p_pos) hlhs_pos).mpr hinv_gt.le
      rw [inv_inv] at hinv_le
      have heq : ((1 - rho) * (u_init ^ p)⁻¹)⁻¹ = u_init ^ p / (1 - rho) := by
        field_simp [h1m_pos.ne', hu_p_pos.ne']
      rwa [heq] at hinv_le
    have hrpow_le : ((u1 t) ^ p) ^ (1 / (p : ℝ)) ≤
        (u_init ^ p / (1 - rho)) ^ (1 / (p : ℝ)) :=
      Real.rpow_le_rpow hut_p_pos.le hpow_le (by positivity)
    have hsimp_lhs : ((u1 t) ^ p) ^ (1 / (p : ℝ)) = u1 t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hu1_pos t).le,
        mul_one_div_cancel hp_ne, Real.rpow_one]
    have hsimp_rhs : (u_init ^ p / (1 - rho)) ^ (1 / (p : ℝ)) =
        u_init * (1 - rho) ^ (-(1 / (p : ℝ))) := by
      rw [Real.div_rpow hu_p_pos.le h1m_pos.le,
        ← Real.rpow_natCast u_init p, ← Real.rpow_mul hu.le,
        mul_one_div_cancel hp_ne, Real.rpow_one,
        div_eq_mul_inv, ← Real.rpow_neg h1m_pos.le]
    rw [hsimp_lhs, hsimp_rhs] at hrpow_le
    exact ⟨hlhs_pos, hinv_gt, hrpow_le⟩

/-- **Theorem 4.2 (Head-Block Compact-Support Spatial Gating & Low-Rank Trunk Compression)**:
For a composite network `Φ = g ∘ h` on ambient input space (`dim = d ≥ 2`) with rank-`d_U`
contractive spatially gated trunk (`1 ≤ d_U < d`, `‖J_h i‖ ≤ 1` on `i ∈ U`, `J_h i = 0` on `i ∉ U`,
valley mass `p_U = ∑_{i ∈ U} p_i < 1`) and head columns bounded by `M_head`:
expected head-block Frobenius energy obeys `≤ p_U (d_U / d) (d M_head²) < d M_head²`. -/
theorem head_block_gating_compression
    {n : ℕ} {E_in E_out : Type*}
    [NormedAddCommGroup E_in] [NormedSpace ℝ E_in]
    [NormedAddCommGroup E_out] [NormedSpace ℝ E_out]
    (d d_U : ℕ) (M_head : ℝ)
    (U : Finset (Fin n)) (p : Fin n → ℝ)
    (J_h : Fin n → E_in →L[ℝ] E_out)
    (v : Fin n → Fin d_U → E_in)
    (hdU_pos : 1 ≤ d_U) (hdU_lt : d_U < d) (hM : 0 < M_head)
    (hp_nonneg : ∀ i, 0 ≤ p i)
    (hJ_op : ∀ i ∈ U, ‖J_h i‖ ≤ 1)
    (hJ_supp : ∀ i ∉ U, J_h i = 0)
    (hv_bd : ∀ i k, ‖v i k‖ ≤ M_head)
    (hpU_lt : ∑ i ∈ U, p i < 1) :
    let p_U := ∑ i ∈ U, p i
    let E_head_gated := ∑ i : Fin n, p i * ∑ k : Fin d_U, ‖(J_h i) (v i k)‖ ^ 2
    let E_ambient := (d : ℝ) * M_head ^ 2
    (∀ i ∉ U, ∑ k : Fin d_U, ‖(J_h i) (v i k)‖ ^ 2 = 0) ∧
    (∀ i ∈ U, ∑ k : Fin d_U, ‖(J_h i) (v i k)‖ ^ 2 ≤ (d_U : ℝ) * M_head ^ 2) ∧
    E_head_gated ≤ p_U * ((d_U : ℝ) / (d : ℝ)) * E_ambient ∧
    p_U * ((d_U : ℝ) / (d : ℝ)) * E_ambient < E_ambient := by
  intro p_U E_head_gated E_ambient
  have hdU_r : (0 : ℝ) < (d_U : ℝ) := by exact_mod_cast (by omega : 0 < d_U)
  have hd_r : (d_U : ℝ) < (d : ℝ) := by exact_mod_cast hdU_lt
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_trans hdU_r hd_r
  have hM_sq : 0 < M_head ^ 2 := sq_pos_of_pos hM
  have hpU_nonneg : 0 ≤ p_U := Finset.sum_nonneg fun i _ => hp_nonneg i
  have hzero : ∀ i ∉ U, ∑ k : Fin d_U, ‖(J_h i) (v i k)‖ ^ 2 = 0 := by
    intro i hi
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hJ_supp i hi]
  have hin : ∀ i ∈ U, ∑ k : Fin d_U, ‖(J_h i) (v i k)‖ ^ 2 ≤ (d_U : ℝ) * M_head ^ 2 :=
    fun i hi => gated_head_row_energy_le (J_h i) (v i) (hJ_op i hi) (hv_bd i)
  have hgated_le : E_head_gated ≤ p_U * ((d_U : ℝ) * M_head ^ 2) := by
    dsimp [E_head_gated, p_U]
    rw [Finset.sum_mul]
    calc ∑ i : Fin n, p i * ∑ k : Fin d_U, ‖(J_h i) (v i k)‖ ^ 2
        = ∑ i ∈ U, p i * ∑ k : Fin d_U, ‖(J_h i) (v i k)‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ U) fun i _ hi => ?_
          rw [hzero i hi, mul_zero]
      _ ≤ ∑ i ∈ U, p i * ((d_U : ℝ) * M_head ^ 2) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hin i hi) (hp_nonneg i)
  have heq_fac : p_U * ((d_U : ℝ) * M_head ^ 2) = p_U * ((d_U : ℝ) / (d : ℝ)) * E_ambient := by
    dsimp [E_ambient]; field_simp [ne_of_gt hd_pos]
  have hstrict : p_U * ((d_U : ℝ) / (d : ℝ)) * E_ambient < E_ambient := by
    have hAmb_pos : 0 < E_ambient := mul_pos hd_pos hM_sq
    have hrat_lt1 : (d_U : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr hd_r
    have hrat_pos : 0 < (d_U : ℝ) / (d : ℝ) := div_pos hdU_r hd_pos
    have hprod_lt1 : p_U * ((d_U : ℝ) / (d : ℝ)) < 1 := by nlinarith
    nlinarith
  exact ⟨hzero, hin, by linarith, hstrict⟩

private lemma choose_succ_mul_eq :
    ∀ n k : ℕ, n.choose (k + 1) * (k + 1) = n.choose k * (n - k)
  | 0, _ => by simp
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    have ih1 := choose_succ_mul_eq n k
    have ih2 := choose_succ_mul_eq n (k + 1)
    rw [Nat.choose_succ_succ n (k + 1), Nat.choose_succ_succ n k]
    by_cases hkn : k + 1 ≤ n
    · simp only [Nat.succ_sub_succ_eq_sub]
      have hs : n - k = (n - (k + 1)) + 1 := by omega
      rw [Nat.add_mul,
        show n.choose (k + 1) * (k + 2) =
          n.choose (k + 1) * (k + 1) + n.choose (k + 1) by ring,
        ih1, ih2, hs]
      ring
    · have hzero : n.choose (k + 2) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      by_cases hkeq : k = n
      · subst hkeq
        simp [hzero]
      · have h1 : n.choose (k + 1) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        have h2 : n.choose k = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        simp [hzero, h1, h2]

private lemma choose_mul_pow_le {p q : ℕ} (hpq : p < q) :
    ∀ k : ℕ, k ≤ p → p.choose k * q ^ k ≤ q.choose k * p ^ k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := choose_mul_pow_le hpq k (Nat.le_of_succ_le hk)
    have hsp := choose_succ_mul_eq p k
    have hsq := choose_succ_mul_eq q k
    have hfac : (p - k) * q ≤ (q - k) * p := by
      have h1 : (p - k) * q + k * q = p * q := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_succ_le hk)]
      have h2 : (q - k) * p + k * p = q * p := by
        rw [← Nat.add_mul,
          Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_succ_le hk) hpq.le)]
      have h3 : k * p ≤ k * q := Nat.mul_le_mul_left k hpq.le
      have h4 : p * q = q * p := Nat.mul_comm p q
      omega
    have hmul : (k + 1) * (p.choose (k + 1) * q ^ (k + 1)) ≤
        (k + 1) * (q.choose (k + 1) * p ^ (k + 1)) := by
      calc (k + 1) * (p.choose (k + 1) * q ^ (k + 1))
          = (p.choose (k + 1) * (k + 1)) * (q ^ k * q) := by
              rw [pow_succ]; ring
        _ = (p.choose k * q ^ k) * ((p - k) * q) := by
              rw [hsp]; ring
        _ ≤ (q.choose k * p ^ k) * ((q - k) * p) :=
              Nat.mul_le_mul ih hfac
        _ = (q.choose (k + 1) * (k + 1)) * (p ^ k * p) := by
              rw [hsq]; ring
        _ = (k + 1) * (q.choose (k + 1) * p ^ (k + 1)) := by
              rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)

/-- **Pure-Polynomial Rational Binomial Dominance** (`\label{thm:hinge-depth}` (1)):
for integers `1 ≤ p < q` and any `x > 0`, termwise binomial comparison yields
`(1 + x) ^ p < (1 + ((p : ℝ) / (q : ℝ)) * x) ^ q` with zero `Real.log` or `Real.rpow`. -/
theorem rational_binomial_dominance (p q : ℕ) (hp : 1 ≤ p) (hpq : p < q)
    (x : ℝ) (hx : 0 < x) :
    (1 + x) ^ p < (1 + ((p : ℝ) / (q : ℝ)) * x) ^ q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < (p : ℝ) / (q : ℝ) := div_pos hp_pos hq_pos
  let f : ℕ → ℝ := fun k => x ^ k * (p.choose k : ℝ)
  let g : ℕ → ℝ := fun k => ((p : ℝ) / (q : ℝ) * x) ^ k * (q.choose k : ℝ)
  have hlhs : (1 + x) ^ p = ∑ k ∈ Finset.range (p + 1), f k := by
    rw [add_comm 1 x, add_pow]
    exact Finset.sum_congr rfl fun k _ => by simp [f]
  have hrhs : (1 + ((p : ℝ) / (q : ℝ)) * x) ^ q =
      ∑ k ∈ Finset.range (q + 1), g k := by
    rw [add_comm 1 (((p : ℝ) / (q : ℝ)) * x), add_pow]
    exact Finset.sum_congr rfl fun k _ => by simp [g]
  have hsum_le : ∑ k ∈ Finset.range (p + 1), f k ≤
      ∑ k ∈ Finset.range (p + 1), g k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcast : (p.choose k : ℝ) * (q : ℝ) ^ k ≤
        (q.choose k : ℝ) * (p : ℝ) ^ k := by
      exact_mod_cast choose_mul_pow_le hpq k hkp
    have hcoeff : (p.choose k : ℝ) ≤
        ((p : ℝ) / (q : ℝ)) ^ k * (q.choose k : ℝ) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hq_pos k)]
      linarith
    have heq_g : g k =
        x ^ k * (((p : ℝ) / (q : ℝ)) ^ k * (q.choose k : ℝ)) := by
      dsimp [g]; rw [mul_pow]; ring
    rw [heq_g]
    exact mul_le_mul_of_nonneg_left hcoeff (pow_nonneg hx.le k)
  have hsub : Finset.range (p + 1) ⊆ Finset.range (q + 1) :=
    Finset.range_mono (Nat.succ_le_succ hpq.le)
  have hsplit := Finset.sum_sdiff (f := g) hsub
  have hq_mem : q ∈ Finset.range (q + 1) \ Finset.range (p + 1) := by
    simp only [Finset.mem_sdiff, Finset.mem_range]; omega
  have hq_pos_term : 0 < g q := by
    dsimp [g]
    rw [Nat.choose_self, Nat.cast_one, mul_one]
    exact pow_pos (mul_pos hr_pos hx) q
  have htail_pos :
      0 < ∑ k ∈ Finset.range (q + 1) \ Finset.range (p + 1), g k :=
    lt_of_lt_of_le hq_pos_term
      (Finset.single_le_sum
        (fun k _ => mul_nonneg (pow_nonneg (mul_pos hr_pos hx).le k)
          (Nat.cast_nonneg _)) hq_mem)
  rw [hlhs, hrhs]
  linarith

/-- **Rational `D = 2` Leakage Corollary** (`\label{thm:hinge-depth}` (1)):
for `ρ = p / q ∈ (0, 1) ∩ ℚ` (`1 ≤ p < q`), `c1 = (p / q) * c0`, `0 < η`,
`0 < c0`, and `0 < u_init < Gamma`, pure polynomial dominance yields
`(1 + η * c0) ^ p < (1 + η * c1) ^ q` and `Gamma ^ p * u_init ^ (q - p) < (u1 t0) ^ q`
at every step `t0` with `Gamma ≤ u0 t0`, with zero `Real.log` or `Real.rpow`. -/
theorem shallow_leakage_rational
    (c0 u_init Gamma η : ℝ) (p q : ℕ)
    (hp : 1 ≤ p) (hpq : p < q) (hc0 : 0 < c0)
    (hu : 0 < u_init) (hG : u_init < Gamma) (hη : 0 < η) :
    let c1 := ((p : ℝ) / (q : ℝ)) * c0
    (1 + η * c0) ^ p < (1 + η * c1) ^ q ∧
    (∀ u0 u1 : ℕ → ℝ,
      u0 0 = u_init → (∀ t : ℕ, u0 (t + 1) = u0 t + η * c0 * u0 t) →
      u1 0 = u_init → (∀ t : ℕ, u1 (t + 1) = u1 t + η * c1 * u1 t) →
      ∀ t0 : ℕ, Gamma ≤ u0 t0 →
        Gamma ^ p * u_init ^ (q - p) < (u1 t0) ^ q) := by
  intro c1
  have hbin : (1 + η * c0) ^ p < (1 + η * c1) ^ q := by
    have h := rational_binomial_dominance p q hp hpq (η * c0) (mul_pos hη hc0)
    have hrate : 1 + ((p : ℝ) / (q : ℝ)) * (η * c0) = 1 + η * c1 := by
      dsimp [c1]; ring
    rwa [hrate] at h
  refine ⟨hbin, fun u0 u1 hu0 hstep0 hu1 hstep1 t0 hcross => ?_⟩
  have hgeom : ∀ (c : ℝ) (u : ℕ → ℝ),
      u 0 = u_init → (∀ t : ℕ, u (t + 1) = u t + η * c * u t) →
      ∀ t : ℕ, u t = (1 + η * c) ^ t * u_init := by
    intro c u h0 hs t
    induction t with
    | zero => simp [h0]
    | succ k ih => rw [hs k, ih, pow_succ']; ring
  have hu0_eq : u0 t0 = (1 + η * c0) ^ t0 * u_init := hgeom c0 u0 hu0 hstep0 t0
  have hu1_eq : u1 t0 = (1 + η * c1) ^ t0 * u_init := hgeom c1 u1 hu1 hstep1 t0
  have ht0_ne : t0 ≠ 0 := fun h0 => by
    subst h0; simp at hu0_eq; linarith
  have hpow_lt : ((1 + η * c0) ^ p) ^ t0 < ((1 + η * c1) ^ q) ^ t0 :=
    pow_lt_pow_left₀ hbin (pow_nonneg (by nlinarith) p) ht0_ne
  rw [← pow_mul, ← pow_mul, Nat.mul_comm p t0, Nat.mul_comm q t0,
    pow_mul, pow_mul] at hpow_lt
  have hmul_lt := mul_lt_mul_of_pos_right hpow_lt (pow_pos hu q)
  have hG_le : Gamma ^ p ≤ ((1 + η * c0) ^ t0 * u_init) ^ p :=
    pow_le_pow_left₀ (lt_trans hu hG).le (hu0_eq ▸ hcross) p
  have hG_mul := mul_le_mul_of_nonneg_right hG_le (pow_nonneg hu.le (q - p))
  have hlhs_eq : ((1 + η * c0) ^ t0 * u_init) ^ p * u_init ^ (q - p) =
      ((1 + η * c0) ^ t0) ^ p * u_init ^ q := by
    rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hpq.le]
  have hrhs_eq : (u1 t0) ^ q = ((1 + η * c1) ^ t0) ^ q * u_init ^ q := by
    rw [hu1_eq, mul_pow]
  linarith

end
end
end Paper.Chapters.Ch14_CrossHessianSpectralDepth.DepthThreeSpatialGating
