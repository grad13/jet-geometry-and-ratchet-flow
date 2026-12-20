module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# `Paper.Library.Common.RationalLyapunovCone`
Pure-rational `2×2` coupled Lyapunov cone replacing quadratic-radical Perron roots and
fractional-power coupling bounds with ordered-field polynomial inequalities.
1. `rationalLyapunovCone`, nonnegativity, and coordinate bounds.
2. `rationalLyapunovCone_one_step`, `rationalLyapunovCone_depth_le`, ratio and squared-ratio bounds.
3. `rational_quartic_coupling_le`, `rational_quartic_majorant_transfer`,
   `rational_quartic_direct_transfer`, and `rational_quartic_active_shell_fallback`.
4. `rationalLyapunovCone_nine_tenths_le` and `rationalLyapunovCone_nine_tenths_witness`.
-/

@[expose] public section
namespace Paper.Library.Common.RationalLyapunovCone

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Cone Definition & Coordinate Bounds -/

/-- Pure-rational `2×2` Lyapunov cone `δ_par + (η_c / (lam_ub - c_eff)) * δ_perp` for
`δ_par' ≤ a * δ_par + η_c * δ_perp`, `δ_perp' ≤ b * δ_par + c_eff * δ_perp`. For systems written
`x' ≤ a * x + b * y`, `y' ≤ η_c * x + c_eff * y`, pass `(lam_ub, c_eff, b, x, y)` or
`(lam_ub, a, η_c, y, x)`. -/
def rationalLyapunovCone (lam_ub c_eff η_c δ_par δ_perp : ℝ) : ℝ :=
  δ_par + (η_c / (lam_ub - c_eff)) * δ_perp

/-- Decoupling identity at zero cross-coupling `η_c = 0`. -/
theorem rationalLyapunovCone_zero_coupling (lam_ub c_eff δ_par δ_perp : ℝ) :
    rationalLyapunovCone lam_ub c_eff 0 δ_par δ_perp = δ_par := by unfold rationalLyapunovCone; simp

/-- Nonnegativity of `rationalLyapunovCone` on the nonnegative orthant. -/
theorem rationalLyapunovCone_nonneg {lam_ub c_eff η_c δ_par δ_perp : ℝ}
    (hη : 0 ≤ η_c) (hc_lt : c_eff < lam_ub) (hδ_par : 0 ≤ δ_par) (hδ_perp : 0 ≤ δ_perp) :
    0 ≤ rationalLyapunovCone lam_ub c_eff η_c δ_par δ_perp := by
  unfold rationalLyapunovCone; exact add_nonneg hδ_par (mul_nonneg (div_nonneg hη (sub_pos.mpr hc_lt).le) hδ_perp)

/-- Parallel coordinate bound `δ_par ≤ Φ`. -/
theorem par_le_rationalLyapunovCone {lam_ub c_eff η_c δ_par δ_perp : ℝ}
    (hη : 0 ≤ η_c) (hc_lt : c_eff < lam_ub) (hδ_perp : 0 ≤ δ_perp) :
    δ_par ≤ rationalLyapunovCone lam_ub c_eff η_c δ_par δ_perp := by
  unfold rationalLyapunovCone; linarith [mul_nonneg (div_nonneg hη (sub_pos.mpr hc_lt).le) hδ_perp]

/-- Transverse coordinate bound `δ_perp ≤ ((lam_ub - c_eff) / η_c) * Φ` when `0 < η_c`. -/
theorem perp_le_of_rationalLyapunovCone {lam_ub c_eff η_c δ_par δ_perp : ℝ}
    (hη : 0 < η_c) (hc_lt : c_eff < lam_ub) (hδ_par : 0 ≤ δ_par) :
    δ_perp ≤ ((lam_ub - c_eff) / η_c) * rationalLyapunovCone lam_ub c_eff η_c δ_par δ_perp := by
  unfold rationalLyapunovCone
  have hgap : 0 < lam_ub - c_eff := sub_pos.mpr hc_lt
  have hcancel : (lam_ub - c_eff) / η_c * (η_c / (lam_ub - c_eff)) = 1 := by field_simp [hη.ne', hgap.ne']
  have hexpand : ((lam_ub - c_eff) / η_c) * (δ_par + (η_c / (lam_ub - c_eff)) * δ_perp) =
      ((lam_ub - c_eff) / η_c) * δ_par + δ_perp := by
    calc ((lam_ub - c_eff) / η_c) * (δ_par + (η_c / (lam_ub - c_eff)) * δ_perp)
        = ((lam_ub - c_eff) / η_c) * δ_par + ((lam_ub - c_eff) / η_c * (η_c / (lam_ub - c_eff))) * δ_perp := by ring
      _ = ((lam_ub - c_eff) / η_c) * δ_par + δ_perp := by rw [hcancel, one_mul]
  rw [hexpand]; linarith [mul_nonneg (div_nonneg hgap.le hη.le) hδ_par]

/-! ## Section 2 — One-Step & Depth-`L` Rational Contraction -/

/-- One-step contraction under `b * η_c ≤ (lam_ub - a) * (lam_ub - c_eff)` and `c_eff < lam_ub`. -/
theorem rationalLyapunovCone_one_step {lam_ub a b c_eff η_c δ_par δ_perp δ_par' δ_perp' : ℝ}
    (hη : 0 ≤ η_c) (hc_lt : c_eff < lam_ub) (hcouple : b * η_c ≤ (lam_ub - a) * (lam_ub - c_eff))
    (hδ_par : 0 ≤ δ_par) (hstep_par : δ_par' ≤ a * δ_par + η_c * δ_perp)
    (hstep_perp : δ_perp' ≤ b * δ_par + c_eff * δ_perp) :
    rationalLyapunovCone lam_ub c_eff η_c δ_par' δ_perp' ≤
      lam_ub * rationalLyapunovCone lam_ub c_eff η_c δ_par δ_perp := by
  unfold rationalLyapunovCone
  have hgap : 0 < lam_ub - c_eff := sub_pos.mpr hc_lt
  have hperp_mul := mul_le_mul_of_nonneg_left hstep_perp (div_nonneg hη hgap.le)
  have hc_par : a + (η_c / (lam_ub - c_eff)) * b ≤ lam_ub := by
    have hdiv : b * η_c / (lam_ub - c_eff) ≤ lam_ub - a := (div_le_iff₀ hgap).mpr hcouple
    have heq : (η_c / (lam_ub - c_eff)) * b = b * η_c / (lam_ub - c_eff) := by ring
    linarith
  have hc_perp : η_c + (η_c / (lam_ub - c_eff)) * c_eff = lam_ub * (η_c / (lam_ub - c_eff)) := by
    field_simp [hgap.ne']; ring
  calc δ_par' + (η_c / (lam_ub - c_eff)) * δ_perp'
      ≤ (a * δ_par + η_c * δ_perp) + (η_c / (lam_ub - c_eff)) * (b * δ_par + c_eff * δ_perp) :=
        add_le_add hstep_par hperp_mul
    _ = (a + (η_c / (lam_ub - c_eff)) * b) * δ_par + (η_c + (η_c / (lam_ub - c_eff)) * c_eff) * δ_perp := by ring
    _ = (a + (η_c / (lam_ub - c_eff)) * b) * δ_par + lam_ub * (η_c / (lam_ub - c_eff)) * δ_perp := by rw [hc_perp]
    _ ≤ lam_ub * δ_par + lam_ub * (η_c / (lam_ub - c_eff)) * δ_perp :=
        add_le_add (mul_le_mul_of_nonneg_right hc_par hδ_par) le_rfl
    _ = lam_ub * (δ_par + (η_c / (lam_ub - c_eff)) * δ_perp) := by ring

/-- Depth-`L` geometric envelope with direct `δ_par L` and `δ_perp L` extraction. -/
theorem rationalLyapunovCone_depth_le {L : ℕ} {lam_ub a b c_eff η_c : ℝ} {δ_par δ_perp : ℕ → ℝ}
    (hlam_nn : 0 ≤ lam_ub) (hη : 0 ≤ η_c) (hc_lt : c_eff < lam_ub)
    (hcouple : b * η_c ≤ (lam_ub - a) * (lam_ub - c_eff))
    (hδ_par_nn : ∀ ℓ, ℓ ≤ L → 0 ≤ δ_par ℓ) (hδ_perp_nn : ∀ ℓ, ℓ ≤ L → 0 ≤ δ_perp ℓ)
    (hstep_par : ∀ ℓ, ℓ < L → δ_par (ℓ + 1) ≤ a * δ_par ℓ + η_c * δ_perp ℓ)
    (hstep_perp : ∀ ℓ, ℓ < L → δ_perp (ℓ + 1) ≤ b * δ_par ℓ + c_eff * δ_perp ℓ) :
    let Φ : ℕ → ℝ := fun ℓ => rationalLyapunovCone lam_ub c_eff η_c (δ_par ℓ) (δ_perp ℓ)
    Φ L ≤ lam_ub ^ L * Φ 0 ∧ δ_par L ≤ lam_ub ^ L * Φ 0 ∧
    (0 < η_c → δ_perp L ≤ ((lam_ub - c_eff) / η_c) * lam_ub ^ L * Φ 0) := by
  intro Φ
  have hind : ∀ k : ℕ, k ≤ L → Φ k ≤ lam_ub ^ k * Φ 0 := fun k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hst := rationalLyapunovCone_one_step hη hc_lt hcouple
        (hδ_par_nn k (Nat.le_of_lt hk)) (hstep_par k hk) (hstep_perp k hk)
      exact hst.trans ((mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hk)) hlam_nn).trans_eq
        (by rw [pow_succ']; ring))
  have hΦL : Φ L ≤ lam_ub ^ L * Φ 0 := hind L le_rfl
  refine ⟨hΦL, (par_le_rationalLyapunovCone hη hc_lt (hδ_perp_nn L le_rfl)).trans hΦL, fun hηp => ?_⟩
  calc δ_perp L ≤ ((lam_ub - c_eff) / η_c) * Φ L := perp_le_of_rationalLyapunovCone hηp hc_lt (hδ_par_nn L le_rfl)
    _ ≤ ((lam_ub - c_eff) / η_c) * (lam_ub ^ L * Φ 0) :=
        mul_le_mul_of_nonneg_left hΦL (div_nonneg (sub_pos.mpr hc_lt).le hηp.le)
    _ = ((lam_ub - c_eff) / η_c) * lam_ub ^ L * Φ 0 := by ring

/-- Depth-`L` ratio contraction against `lam_coh * z ℓ ≤ z (ℓ + 1)`. -/
theorem rationalLyapunovCone_ratio_depth_le {L : ℕ} {lam_ub lam_coh a b c_eff η_c : ℝ}
    {δ_par δ_perp z : ℕ → ℝ}
    (hlam_nn : 0 ≤ lam_ub) (hlam_pos : 0 < lam_coh) (hη : 0 ≤ η_c) (hc_lt : c_eff < lam_ub)
    (hcouple : b * η_c ≤ (lam_ub - a) * (lam_ub - c_eff))
    (hδ_par_nn : ∀ ℓ, ℓ ≤ L → 0 ≤ δ_par ℓ) (hδ_perp_nn : ∀ ℓ, ℓ ≤ L → 0 ≤ δ_perp ℓ)
    (hstep_par : ∀ ℓ, ℓ < L → δ_par (ℓ + 1) ≤ a * δ_par ℓ + η_c * δ_perp ℓ)
    (hstep_perp : ∀ ℓ, ℓ < L → δ_perp (ℓ + 1) ≤ b * δ_par ℓ + c_eff * δ_perp ℓ)
    (hz_step : ∀ ℓ, ℓ < L → lam_coh * z ℓ ≤ z (ℓ + 1)) (hz0_pos : 0 < z 0) :
    let Φ : ℕ → ℝ := fun ℓ => rationalLyapunovCone lam_ub c_eff η_c (δ_par ℓ) (δ_perp ℓ)
    lam_coh ^ L * z 0 ≤ z L ∧ Φ L / z L ≤ (lam_ub / lam_coh) ^ L * (Φ 0 / z 0) := by
  intro Φ
  have hΦL := (rationalLyapunovCone_depth_le hlam_nn hη hc_lt hcouple hδ_par_nn hδ_perp_nn hstep_par hstep_perp).1
  have hz_ind : ∀ k : ℕ, k ≤ L → lam_coh ^ k * z 0 ≤ z k := fun k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      calc lam_coh ^ (k + 1) * z 0 = lam_coh * (lam_coh ^ k * z 0) := by rw [pow_succ']; ring
        _ ≤ lam_coh * z k := mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hk)) hlam_pos.le
        _ ≤ z (k + 1) := hz_step k hk
  have hzL : lam_coh ^ L * z 0 ≤ z L := hz_ind L le_rfl
  have hlam_p : 0 < lam_coh ^ L := pow_pos hlam_pos L
  have hden_pos : 0 < lam_coh ^ L * z 0 := mul_pos hlam_p hz0_pos
  have hΦ0_nn : 0 ≤ Φ 0 :=
    rationalLyapunovCone_nonneg hη hc_lt (hδ_par_nn 0 (Nat.zero_le L)) (hδ_perp_nn 0 (Nat.zero_le L))
  refine ⟨hzL, ?_⟩
  calc Φ L / z L ≤ (lam_ub ^ L * Φ 0) / z L := div_le_div_of_nonneg_right hΦL (lt_of_lt_of_le hden_pos hzL).le
    _ ≤ (lam_ub ^ L * Φ 0) / (lam_coh ^ L * z 0) :=
        div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hlam_nn L) hΦ0_nn) hden_pos hzL
    _ = (lam_ub / lam_coh) ^ L * (Φ 0 / z 0) := by rw [div_pow]; field_simp [hlam_p.ne', hz0_pos.ne']

/-- Depth-`L` squared ratio bound `(Φ L / lam_coh ^ L) ^ 2 ≤ (lam_ub / lam_coh) ^ (2 * L) * D_0`. -/
theorem rationalLyapunovCone_sq_ratio_depth_le {L : ℕ} {lam_ub lam_coh a b c_eff η_c D_0 : ℝ}
    {δ_par δ_perp : ℕ → ℝ}
    (hlam_nn : 0 ≤ lam_ub) (hlam_pos : 0 < lam_coh) (hη : 0 ≤ η_c) (hc_lt : c_eff < lam_ub)
    (hcouple : b * η_c ≤ (lam_ub - a) * (lam_ub - c_eff))
    (hδ_par_nn : ∀ ℓ, ℓ ≤ L → 0 ≤ δ_par ℓ) (hδ_perp_nn : ∀ ℓ, ℓ ≤ L → 0 ≤ δ_perp ℓ)
    (hstep_par : ∀ ℓ, ℓ < L → δ_par (ℓ + 1) ≤ a * δ_par ℓ + η_c * δ_perp ℓ)
    (hstep_perp : ∀ ℓ, ℓ < L → δ_perp (ℓ + 1) ≤ b * δ_par ℓ + c_eff * δ_perp ℓ)
    (hΦ0_sq : (rationalLyapunovCone lam_ub c_eff η_c (δ_par 0) (δ_perp 0)) ^ 2 ≤ D_0) :
    let Φ : ℕ → ℝ := fun ℓ => rationalLyapunovCone lam_ub c_eff η_c (δ_par ℓ) (δ_perp ℓ)
    (Φ L / lam_coh ^ L) ^ 2 ≤ (lam_ub / lam_coh) ^ (2 * L) * D_0 := by
  intro Φ
  have hΦL := (rationalLyapunovCone_depth_le hlam_nn hη hc_lt hcouple hδ_par_nn hδ_perp_nn hstep_par hstep_perp).1
  have hΦL_nn : 0 ≤ Φ L := rationalLyapunovCone_nonneg hη hc_lt (hδ_par_nn L le_rfl) (hδ_perp_nn L le_rfl)
  have hlam_p : 0 < lam_coh ^ L := pow_pos hlam_pos L
  have hdiv : Φ L / lam_coh ^ L ≤ (lam_ub / lam_coh) ^ L * Φ 0 := by
    rw [div_le_iff₀ hlam_p]
    exact hΦL.trans_eq (by dsimp [Φ]; rw [div_pow]; field_simp [hlam_p.ne'])
  calc (Φ L / lam_coh ^ L) ^ 2 ≤ ((lam_ub / lam_coh) ^ L * Φ 0) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hΦL_nn hlam_p.le) hdiv 2
    _ = (lam_ub / lam_coh) ^ (2 * L) * Φ 0 ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm L 2]
    _ ≤ (lam_ub / lam_coh) ^ (2 * L) * D_0 :=
        mul_le_mul_of_nonneg_left hΦ0_sq (pow_nonneg (div_nonneg hlam_nn hlam_pos.le) _)

/-! ## Section 3 — Pure-Rational Quartic Majorant Bridge -/

/-- Order reflection for squares: `x ^ 2 ≤ y ^ 2` with `0 ≤ y` implies `x ≤ y`. -/
theorem le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hgt
  have hlt : y < x := lt_of_not_ge hgt
  have hp := mul_pos (sub_pos.mpr hlt) (by linarith : 0 < x + y)
  nlinarith

/-- Order reflection for fourth powers: `x ^ 4 ≤ y ^ 4` with `0 ≤ y` implies `x ≤ y`. -/
theorem le_of_pow_four_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 4 ≤ y ^ 4) : x ≤ y := by
  by_contra hgt
  have hlt : y < x := lt_of_not_ge hgt
  have hsq : y ^ 2 < x ^ 2 := by
    have hp := mul_pos (sub_pos.mpr hlt) (by linarith : 0 < x + y)
    nlinarith
  have h4 : y ^ 4 < x ^ 4 := by
    have hp := mul_pos (sub_pos.mpr hsq) (add_pos_of_pos_of_nonneg (pow_pos (lt_of_le_of_lt hy hlt) 2) (sq_nonneg y))
    nlinarith
  linarith

/-- Transfers `ρ_out ≤ q_rad ^ 4` and `η_c ^ 4 ≤ C_pair ^ 4 * ρ_out` to coupling bounds. -/
theorem rational_quartic_coupling_le {lam_ub a b c_eff η_c C_pair ρ_out q_rad : ℝ}
    (hb : 0 ≤ b) (hC : 0 ≤ C_pair) (hq : 0 < q_rad)
    (hρ_maj : ρ_out ≤ q_rad ^ 4) (hη_pow : η_c ^ 4 ≤ C_pair ^ 4 * ρ_out)
    (hpair : b * (C_pair * q_rad) ≤ (lam_ub - a) * (lam_ub - c_eff)) :
    η_c ≤ C_pair * q_rad ∧ b * η_c ≤ (lam_ub - a) * (lam_ub - c_eff) ∧
    b ^ 4 * C_pair ^ 4 * ρ_out ≤ ((lam_ub - a) * (lam_ub - c_eff)) ^ 4 := by
  have hC4 : 0 ≤ C_pair ^ 4 := pow_nonneg hC 4
  have hη_le : η_c ≤ C_pair * q_rad := le_of_pow_four_le (mul_nonneg hC hq.le)
    (hη_pow.trans ((mul_le_mul_of_nonneg_left hρ_maj hC4).trans_eq (by ring)))
  have hpair4 : b ^ 4 * C_pair ^ 4 * ρ_out ≤ ((lam_ub - a) * (lam_ub - c_eff)) ^ 4 := by
    calc b ^ 4 * C_pair ^ 4 * ρ_out ≤ b ^ 4 * C_pair ^ 4 * q_rad ^ 4 :=
          mul_le_mul_of_nonneg_left hρ_maj (mul_nonneg (pow_nonneg hb 4) hC4)
      _ = (b * (C_pair * q_rad)) ^ 4 := by ring
      _ ≤ ((lam_ub - a) * (lam_ub - c_eff)) ^ 4 := pow_le_pow_left₀ (mul_nonneg hb (mul_nonneg hC hq.le)) hpair 4
  exact ⟨hη_le, (mul_le_mul_of_nonneg_left hη_le hb).trans hpair, hpair4⟩

/-- Pure-rational quartic majorant bridge to depth-`L` contraction for `η_c` and `C_pair * q_rad`. -/
theorem rational_quartic_majorant_transfer {L : ℕ}
    {lam_ub a b c_eff η_c C_pair ρ_out q_rad : ℝ} {δ_par δ_perp : ℕ → ℝ}
    (hlam_nn : 0 ≤ lam_ub) (hb : 0 ≤ b) (hη : 0 ≤ η_c) (hC : 0 ≤ C_pair) (hq : 0 < q_rad)
    (hc_lt : c_eff < lam_ub) (hρ_maj : ρ_out ≤ q_rad ^ 4) (hη_pow : η_c ^ 4 ≤ C_pair ^ 4 * ρ_out)
    (hpair : b * (C_pair * q_rad) ≤ (lam_ub - a) * (lam_ub - c_eff))
    (hδ_par_nn : ∀ ℓ, ℓ ≤ L → 0 ≤ δ_par ℓ) (hδ_perp_nn : ∀ ℓ, ℓ ≤ L → 0 ≤ δ_perp ℓ)
    (hstep_par : ∀ ℓ, ℓ < L → δ_par (ℓ + 1) ≤ a * δ_par ℓ + η_c * δ_perp ℓ)
    (hstep_perp : ∀ ℓ, ℓ < L → δ_perp (ℓ + 1) ≤ b * δ_par ℓ + c_eff * δ_perp ℓ) :
    let η_maj : ℝ := C_pair * q_rad
    let Φ : ℕ → ℝ := fun ℓ => rationalLyapunovCone lam_ub c_eff η_c (δ_par ℓ) (δ_perp ℓ)
    let Φ_maj : ℕ → ℝ := fun ℓ => rationalLyapunovCone lam_ub c_eff η_maj (δ_par ℓ) (δ_perp ℓ)
    η_c ≤ η_maj ∧ b * η_c ≤ (lam_ub - a) * (lam_ub - c_eff) ∧
    b ^ 4 * C_pair ^ 4 * ρ_out ≤ ((lam_ub - a) * (lam_ub - c_eff)) ^ 4 ∧
    Φ L ≤ lam_ub ^ L * Φ 0 ∧ δ_par L ≤ lam_ub ^ L * Φ 0 ∧
    (0 < η_c → δ_perp L ≤ ((lam_ub - c_eff) / η_c) * lam_ub ^ L * Φ 0) ∧
    Φ_maj L ≤ lam_ub ^ L * Φ_maj 0 ∧ δ_par L ≤ lam_ub ^ L * Φ_maj 0 ∧
    (0 < C_pair → δ_perp L ≤ ((lam_ub - c_eff) / η_maj) * lam_ub ^ L * Φ_maj 0) := by
  intro η_maj Φ Φ_maj
  obtain ⟨hη_le, hcouple, hpair4⟩ := rational_quartic_coupling_le hb hC hq hρ_maj hη_pow hpair
  have hcone := rationalLyapunovCone_depth_le hlam_nn hη hc_lt hcouple hδ_par_nn hδ_perp_nn hstep_par hstep_perp
  have hstep_par_maj : ∀ ℓ, ℓ < L → δ_par (ℓ + 1) ≤ a * δ_par ℓ + η_maj * δ_perp ℓ := fun ℓ hℓ =>
    (hstep_par ℓ hℓ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hη_le (hδ_perp_nn ℓ (Nat.le_of_lt hℓ))))
  have hcone_maj := rationalLyapunovCone_depth_le hlam_nn (mul_nonneg hC hq.le) hc_lt hpair
    hδ_par_nn hδ_perp_nn hstep_par_maj hstep_perp
  exact ⟨hη_le, hcouple, hpair4, hcone.1, hcone.2.1, hcone.2.2, hcone_maj.1, hcone_maj.2.1,
    fun hCp => hcone_maj.2.2 (mul_pos hCp hq)⟩

/-- Direct quartic coupling transfer bypassing an intermediate majorant `q_rad`. -/
theorem rational_quartic_direct_transfer {L : ℕ}
    {lam_ub a b c_eff η_c C_pair ρ_out : ℝ} {δ_par δ_perp : ℕ → ℝ}
    (hlam_nn : 0 ≤ lam_ub) (hb : 0 ≤ b) (hη : 0 ≤ η_c) (ha : a ≤ lam_ub) (hc_lt : c_eff < lam_ub)
    (hη_pow : η_c ^ 4 ≤ C_pair ^ 4 * ρ_out)
    (hpair4 : b ^ 4 * C_pair ^ 4 * ρ_out ≤ ((lam_ub - a) * (lam_ub - c_eff)) ^ 4)
    (hδ_par_nn : ∀ ℓ, ℓ ≤ L → 0 ≤ δ_par ℓ) (hδ_perp_nn : ∀ ℓ, ℓ ≤ L → 0 ≤ δ_perp ℓ)
    (hstep_par : ∀ ℓ, ℓ < L → δ_par (ℓ + 1) ≤ a * δ_par ℓ + η_c * δ_perp ℓ)
    (hstep_perp : ∀ ℓ, ℓ < L → δ_perp (ℓ + 1) ≤ b * δ_par ℓ + c_eff * δ_perp ℓ) :
    let Φ : ℕ → ℝ := fun ℓ => rationalLyapunovCone lam_ub c_eff η_c (δ_par ℓ) (δ_perp ℓ)
    b * η_c ≤ (lam_ub - a) * (lam_ub - c_eff) ∧ Φ L ≤ lam_ub ^ L * Φ 0 ∧
    δ_par L ≤ lam_ub ^ L * Φ 0 ∧
    (0 < η_c → δ_perp L ≤ ((lam_ub - c_eff) / η_c) * lam_ub ^ L * Φ 0) := by
  intro Φ
  have hprod4 : (b * η_c) ^ 4 ≤ ((lam_ub - a) * (lam_ub - c_eff)) ^ 4 := by
    calc (b * η_c) ^ 4 = b ^ 4 * η_c ^ 4 := by ring
      _ ≤ b ^ 4 * (C_pair ^ 4 * ρ_out) := mul_le_mul_of_nonneg_left hη_pow (pow_nonneg hb 4)
      _ = b ^ 4 * C_pair ^ 4 * ρ_out := by ring
      _ ≤ ((lam_ub - a) * (lam_ub - c_eff)) ^ 4 := hpair4
  have hcouple : b * η_c ≤ (lam_ub - a) * (lam_ub - c_eff) :=
    le_of_pow_four_le (mul_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr hc_lt).le) hprod4
  exact ⟨hcouple, rationalLyapunovCone_depth_le hlam_nn hη hc_lt hcouple hδ_par_nn hδ_perp_nn hstep_par hstep_perp⟩

/-- Pure-rational active-shell fallback replacing fractional-power bounds on `ρ_out`. -/
theorem rational_quartic_active_shell_fallback
    {r_task : ℕ} {ρ_out s_out q_rad E_out E_tot η_pair C_pair : ℝ}
    (hE_tot_pos : 0 < E_tot) (hs_nn : 0 ≤ s_out) (hC : 0 ≤ C_pair) (hq : 0 < q_rad)
    (hs_sq : s_out ^ 2 ≤ ρ_out) (hρ_maj : ρ_out ≤ q_rad ^ 4)
    (hE_out_le : E_out ≤ (333 * (r_task : ℝ) * s_out) * E_tot)
    (hη_sq : η_pair ^ 2 ≤ E_out / E_tot) (hC_sq : 333 * (r_task : ℝ) ≤ C_pair ^ 2) :
    s_out ≤ q_rad ^ 2 ∧ η_pair ^ 4 ≤ C_pair ^ 4 * ρ_out ∧ η_pair ≤ C_pair * q_rad ∧
    (333 * (r_task : ℝ) * q_rad ^ 2 < 1 → η_pair < 1) := by
  have hs_le : s_out ≤ q_rad ^ 2 := le_of_sq_le (sq_nonneg q_rad) (hs_sq.trans (hρ_maj.trans_eq (by ring)))
  have hfrac_le : E_out / E_tot ≤ 333 * (r_task : ℝ) * s_out := (div_le_iff₀ hE_tot_pos).mpr hE_out_le
  have hη2_s : η_pair ^ 2 ≤ C_pair ^ 2 * s_out :=
    hη_sq.trans (hfrac_le.trans (mul_le_mul_of_nonneg_right hC_sq hs_nn))
  have hη4 : η_pair ^ 4 ≤ C_pair ^ 4 * ρ_out := by
    calc η_pair ^ 4 = (η_pair ^ 2) ^ 2 := by ring
      _ ≤ (C_pair ^ 2 * s_out) ^ 2 := pow_le_pow_left₀ (sq_nonneg η_pair) hη2_s 2
      _ = C_pair ^ 4 * s_out ^ 2 := by ring
      _ ≤ C_pair ^ 4 * ρ_out := mul_le_mul_of_nonneg_left hs_sq (pow_nonneg hC 4)
  have hη_le : η_pair ≤ C_pair * q_rad := le_of_sq_le (mul_nonneg hC hq.le)
    (hη2_s.trans ((mul_le_mul_of_nonneg_left hs_le (sq_nonneg C_pair)).trans_eq (by ring)))
  refine ⟨hs_le, hη4, hη_le, fun hsmall => ?_⟩
  have hfrac_q := hfrac_le.trans
    (mul_le_mul_of_nonneg_left hs_le (mul_nonneg (by norm_num) (Nat.cast_nonneg r_task)))
  by_contra hge
  have h1_le : 1 ≤ η_pair := le_of_not_gt hge
  nlinarith

/-! ## Section 4 — Explicit `lam_ub = 9 / 10` Specialization -/

/-- Explicit `lam_ub = 9 / 10` depth-`L` and ratio corollary. -/
theorem rationalLyapunovCone_nine_tenths_le {L : ℕ} {a b c_eff η_c lam_coh : ℝ}
    {δ_par δ_perp z : ℕ → ℝ}
    (hlam_pos : 0 < lam_coh) (hη : 0 ≤ η_c) (hc_lt : c_eff < 9 / 10)
    (hcouple : b * η_c ≤ (9 / 10 - a) * (9 / 10 - c_eff))
    (hδ_par_nn : ∀ ℓ, ℓ ≤ L → 0 ≤ δ_par ℓ) (hδ_perp_nn : ∀ ℓ, ℓ ≤ L → 0 ≤ δ_perp ℓ)
    (hstep_par : ∀ ℓ, ℓ < L → δ_par (ℓ + 1) ≤ a * δ_par ℓ + η_c * δ_perp ℓ)
    (hstep_perp : ∀ ℓ, ℓ < L → δ_perp (ℓ + 1) ≤ b * δ_par ℓ + c_eff * δ_perp ℓ)
    (hz_step : ∀ ℓ, ℓ < L → lam_coh * z ℓ ≤ z (ℓ + 1)) (hz0_pos : 0 < z 0) :
    let Φ : ℕ → ℝ := fun ℓ => rationalLyapunovCone (9 / 10) c_eff η_c (δ_par ℓ) (δ_perp ℓ)
    Φ L ≤ (9 / 10 : ℝ) ^ L * Φ 0 ∧ δ_par L ≤ (9 / 10 : ℝ) ^ L * Φ 0 ∧
    (0 < η_c → δ_perp L ≤ ((9 / 10 - c_eff) / η_c) * (9 / 10 : ℝ) ^ L * Φ 0) ∧
    Φ L / z L ≤ ((9 / 10 : ℝ) / lam_coh) ^ L * (Φ 0 / z 0) := by
  have hlam_nn : (0 : ℝ) ≤ 9 / 10 := by norm_num
  have hdep := rationalLyapunovCone_depth_le hlam_nn hη hc_lt hcouple hδ_par_nn hδ_perp_nn hstep_par hstep_perp
  have hrat := rationalLyapunovCone_ratio_depth_le hlam_nn hlam_pos hη hc_lt hcouple
    hδ_par_nn hδ_perp_nn hstep_par hstep_perp hz_step hz0_pos
  exact ⟨hdep.1, hdep.2.1, hdep.2.2, hrat.2⟩

/-- Concrete `lam_ub = 9 / 10` witness at `(a, b, η_c, c_eff, lam_coh) = (4/5, 1/5, 1/5, 1/2, 9/5)`
attaining exact `(1 / 2) ^ L` ratio contraction. -/
theorem rationalLyapunovCone_nine_tenths_witness (L : ℕ) :
    let Φ : ℝ → ℝ → ℝ := fun u v => rationalLyapunovCone (9 / 10) (1 / 2) (1 / 5) u v
    (∀ u v : ℝ, Φ u v = u + (1 / 2) * v) ∧
    ((1 / 5 : ℝ) * (1 / 5) = (9 / 10 - 4 / 5) * (9 / 10 - 1 / 2)) ∧
    ((9 / 10 : ℝ) / (9 / 5) = 1 / 2) ∧
    (∃ δ_par δ_perp z : ℕ → ℝ,
      (∀ ℓ, ℓ ≤ L → 0 < δ_par ℓ ∧ 0 < δ_perp ℓ ∧ 0 < z ℓ) ∧
      (∀ ℓ, ℓ < L → δ_par (ℓ + 1) ≤ (4 / 5) * δ_par ℓ + (1 / 5) * δ_perp ℓ ∧
        δ_perp (ℓ + 1) ≤ (1 / 5) * δ_par ℓ + (1 / 2) * δ_perp ℓ ∧ (9 / 5) * z ℓ ≤ z (ℓ + 1)) ∧
      Φ (δ_par L) (δ_perp L) ≤ (9 / 10 : ℝ) ^ L * Φ (δ_par 0) (δ_perp 0) ∧
      Φ (δ_par L) (δ_perp L) / z L = (1 / 2 : ℝ) ^ L * (Φ (δ_par 0) (δ_perp 0) / z 0)) := by
  intro Φ
  have hΦ_eq : ∀ u v : ℝ, Φ u v = u + (1 / 2) * v := fun u v => by
    dsimp [Φ, rationalLyapunovCone]; norm_num
  refine ⟨hΦ_eq, by norm_num, by norm_num, ?_⟩
  let δ_par : ℕ → ℝ := fun ℓ => (9 / 10 : ℝ) ^ ℓ
  let δ_perp : ℕ → ℝ := fun ℓ => (1 / 2 : ℝ) * (9 / 10 : ℝ) ^ ℓ
  let z : ℕ → ℝ := fun ℓ => (9 / 5 : ℝ) ^ ℓ
  have hpos : ∀ ℓ, ℓ ≤ L → 0 < δ_par ℓ ∧ 0 < δ_perp ℓ ∧ 0 < z ℓ := fun ℓ _ =>
    ⟨pow_pos (by norm_num) _, mul_pos (by norm_num) (pow_pos (by norm_num) _), pow_pos (by norm_num) _⟩
  have hstep : ∀ ℓ, ℓ < L → δ_par (ℓ + 1) ≤ (4 / 5) * δ_par ℓ + (1 / 5) * δ_perp ℓ ∧
      δ_perp (ℓ + 1) ≤ (1 / 5) * δ_par ℓ + (1 / 2) * δ_perp ℓ ∧ (9 / 5) * z ℓ ≤ z (ℓ + 1) := fun ℓ _ => by
    dsimp [δ_par, δ_perp, z]
    exact ⟨by rw [pow_succ]; linarith, by rw [pow_succ]; linarith, by rw [pow_succ]; linarith⟩
  have hbound := rationalLyapunovCone_nine_tenths_le (L := L)
    (a := 4 / 5) (b := 1 / 5) (c_eff := 1 / 2) (η_c := 1 / 5) (lam_coh := 9 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun ℓ hℓ => (hpos ℓ hℓ).1.le) (fun ℓ hℓ => (hpos ℓ hℓ).2.1.le)
    (fun ℓ hℓ => (hstep ℓ hℓ).1) (fun ℓ hℓ => (hstep ℓ hℓ).2.1)
    (fun ℓ hℓ => (hstep ℓ hℓ).2.2) (hpos 0 (Nat.zero_le L)).2.2
  refine ⟨δ_par, δ_perp, z, hpos, hstep, hbound.1, ?_⟩
  rw [hΦ_eq, hΦ_eq]; dsimp [δ_par, δ_perp, z]; rw [pow_zero, pow_zero]
  have hnum : (9 / 10 : ℝ) ^ L + (1 / 2) * ((1 / 2) * (9 / 10) ^ L) =
      (1 + (1 / 2) * ((1 / 2) * 1)) * (9 / 10 : ℝ) ^ L := by ring
  rw [hnum, mul_div_assoc, ← div_pow, div_one, show (9 / 10 : ℝ) / (9 / 5 : ℝ) = 1 / 2 by norm_num]; ring

end
end Paper.Library.Common.RationalLyapunovCone
