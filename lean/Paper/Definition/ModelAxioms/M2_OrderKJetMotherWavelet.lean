module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic
/-! # `Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet` — Single-Axiom `(M2)` Mother-Wavelet & Bregman Core
Pure-Mathlib (`v4.35.0`), limit-free (zero micro-step `N, M → ∞` subdivision) and strictly
single-axiom formalization of `OrderKJetMotherWavelet` discrete-jet geometry and dual Bregman bounds. -/
@[expose] public section
namespace Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! ## Part 1: Finite-Scale Discrete Jets & Single-Axiom `OrderKJetMotherWavelet` (`(M2)`) -/
/-- Symmetric finite-scale discrete 1-jet secant `(σ(z + h) - σ(z - h)) / (2 h)`. -/
def symSecant (σ : ℝ → ℝ) (h z : ℝ) : ℝ := (σ (z + h) - σ (z - h)) / (2 * h)
/-- Centered finite-scale discrete 2-jet `σ(z + h) - 2 σ(z) + σ(z - h)`. -/
def jet2 (σ : ℝ → ℝ) (h z : ℝ) : ℝ := σ (z + h) - 2 * σ z + σ (z - h)
/-- Forward discrete `k`-th jet operator `Δ_h^(k) σ(z)` at finite step scale `h`. -/
def jetK (σ : ℝ → ℝ) (h : ℝ) : ℕ → ℝ → ℝ
  | 0, z => σ z
  | k + 1, z => jetK σ h k (z + h) - jetK σ h k z

/-- Exact finite-difference wavelet identity linking `symSecant` at scale `h / 2` to `jet2` at `h`. -/
theorem symSecant_diff_eq_jet2_div (σ : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0) (z : ℝ) :
    symSecant σ (h / 2) (z + h / 2) - symSecant σ (h / 2) (z - h / 2) = jet2 σ h z / h := by
  unfold symSecant jet2
  rw [show z + h / 2 + h / 2 = z + h by ring, show z + h / 2 - h / 2 = z by ring,
    show z - h / 2 + h / 2 = z by ring, show z - h / 2 - h / 2 = z - h by ring]
  field_simp [hh]; ring

private theorem symSecant_bounds_of_mono_lip {σ : ℝ → ℝ} {L_σ h : ℝ}
    (hMono : ∀ u v : ℝ, u ≤ v → σ u ≤ σ v)
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|) (hh : 0 < h) (z : ℝ) :
    0 ≤ symSecant σ h z ∧ symSecant σ h z ≤ L_σ := by
  have h2h : 0 < 2 * h := by linarith
  unfold symSecant
  refine ⟨div_nonneg (sub_nonneg.mpr (hMono _ _ (by linarith))) h2h.le, (div_le_iff₀ h2h).mpr ?_⟩
  have habs := hLip (z + h) (z - h)
  rw [show (z + h) - (z - h) = 2 * h by ring, abs_of_pos h2h] at habs
  exact (le_abs_self _).trans habs

private theorem symSecant_lipschitz_of_lipschitz {σ : ℝ → ℝ} {L_σ h : ℝ}
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|) (hh : 0 < h) (z z' : ℝ) :
    |symSecant σ h z' - symSecant σ h z| ≤ (L_σ / h) * |z' - z| := by
  have h2h : 0 < 2 * h := by linarith
  rw [show symSecant σ h z' - symSecant σ h z =
      ((σ (z' + h) - σ (z + h)) - (σ (z' - h) - σ (z - h))) / (2 * h) by unfold symSecant; ring,
    abs_div, abs_of_pos h2h, div_le_iff₀ h2h]
  have h1 : |σ (z' + h) - σ (z + h)| ≤ L_σ * |z' - z| := by
    simpa [add_sub_add_right_eq_sub] using hLip (z' + h) (z + h)
  have h2 : |σ (z' - h) - σ (z - h)| ≤ L_σ * |z' - z| := by
    simpa [sub_sub_sub_cancel_right] using hLip (z' - h) (z - h)
  have htri := abs_sub (σ (z' + h) - σ (z + h)) (σ (z' - h) - σ (z - h))
  have hmul : (L_σ / h) * |z' - z| * (2 * h) = 2 * (L_σ * |z' - z|) := by field_simp [hh.ne']
  linarith

/-- Unified single-axiom Order-`k_*` (`k_* ≥ 2`) Jet Mother-Wavelet structure `(M2)`. -/
structure OrderKJetMotherWavelet where
  σ : ℝ → ℝ
  k_star : ℕ
  hk_ge_two : 2 ≤ k_star
  h : ℝ
  hh_pos : 0 < h
  L_σ : ℝ
  hL_pos : 0 < L_σ
  hσ_mono : ∀ u v : ℝ, u ≤ v → σ u ≤ σ v
  hσ_lip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|
  κ_wave : ℝ
  hκ_pos : 0 < κ_wave
  Z_tail : ℝ
  hZ_tail_nonneg : 0 ≤ Z_tail
  S_active : Set ℝ
  hS_active_nonempty : S_active.Nonempty
  φ_tail : ℝ → ℝ
  hφ_nonneg : ∀ r : ℝ, 0 ≤ φ_tail r
  hφ_anti : ∀ ⦃a b : ℝ⦄, Z_tail ≤ a → a ≤ b → φ_tail b ≤ φ_tail a
  hactive_floor : ∀ z ∈ S_active, κ_wave ≤ |jetK σ h k_star z|
  htail_localized : ∀ z : ℝ, Z_tail ≤ |z| → |jetK σ h k_star z| ≤ φ_tail |z|

/-- **Theorem 1A**: Pointwise `[0, L_σ]` range and `(L_σ / h)`-Lipschitz regularity of `symSecant` on `(M2)`. -/
theorem OrderKJetMotherWavelet.symSecant_regularity (W : OrderKJetMotherWavelet) (z z' : ℝ) :
    (0 ≤ symSecant W.σ W.h z ∧ symSecant W.σ W.h z ≤ W.L_σ) ∧
      |symSecant W.σ W.h z' - symSecant W.σ W.h z| ≤ (W.L_σ / W.h) * |z' - z| :=
  ⟨symSecant_bounds_of_mono_lip W.hσ_mono W.hσ_lip W.hh_pos z,
    symSecant_lipschitz_of_lipschitz W.hσ_lip W.hh_pos z z'⟩

/-- **Theorem 1B**: `OrderKJetMotherWavelet` active-bulk quantile floor and outlier-tail envelope
derived purely from `W.S_active` and `W.Z_tail` (`0` extra assumptions on `W.σ`). -/
theorem OrderKJetMotherWavelet.active_quantile_and_tail_bounds (W : OrderKJetMotherWavelet) {m : ℕ}
    (z : Fin m → ℝ) (A B : Finset (Fin m)) {c_act R_tail : ℝ} (_hc : 0 ≤ c_act)
    (hR : W.Z_tail ≤ R_tail)
    (hA : ∀ i ∈ A, z i ∈ W.S_active) (hcardA : c_act * (m : ℝ) ≤ (A.card : ℝ))
    (hB : ∀ i ∈ B, R_tail ≤ |z i|) :
    c_act * W.κ_wave * (m : ℝ) ≤ ∑ i : Fin m, |jetK W.σ W.h W.k_star (z i)| ∧
      (0 ≤ ∑ i ∈ B, |jetK W.σ W.h W.k_star (z i)| ∧
        ∑ i ∈ B, |jetK W.σ W.h W.k_star (z i)| ≤ (B.card : ℝ) * W.φ_tail R_tail) := by
  have hnn : ∀ i : Fin m, 0 ≤ |jetK W.σ W.h W.k_star (z i)| := fun _ => abs_nonneg _
  refine ⟨?_, ⟨Finset.sum_nonneg fun i _ => hnn i, ?_⟩⟩
  · calc c_act * W.κ_wave * (m : ℝ) = (c_act * (m : ℝ)) * W.κ_wave := by ring
      _ ≤ (A.card : ℝ) * W.κ_wave := mul_le_mul_of_nonneg_right hcardA W.hκ_pos.le
      _ ≤ ∑ i ∈ A, |jetK W.σ W.h W.k_star (z i)| := by
            simpa using Finset.sum_le_sum fun i hi => W.hactive_floor (z i) (hA i hi)
      _ ≤ ∑ i : Fin m, |jetK W.σ W.h W.k_star (z i)| := Finset.sum_le_univ_sum_of_nonneg hnn
  · simpa using Finset.sum_le_sum fun i hi =>
      (W.htail_localized (z i) (hR.trans (hB i hi))).trans (W.hφ_anti hR (hB i hi))

/-! ## Part 2: Universal Factor-`1/6` Discrete-2-Jet Affine Nonlinearity Floor -/
/-- Affine baseline activation `α * z + β` (zero wavelet curvature). -/
def affineAct (α β z : ℝ) : ℝ := α * z + β

/-- **Theorem 2A**: Universal factor-`1/6` discrete-2-jet affine nonlinearity floor. -/
theorem universal_two_jet_affine_floor (σ : ℝ → ℝ) (h z α β : ℝ) :
    (jet2 σ h z) ^ 2 / 6 ≤
      (σ (z - h) - (α * (z - h) + β)) ^ 2 + (σ z - (α * z + β)) ^ 2 + (σ (z + h) - (α * (z + h) + β)) ^ 2 := by
  let rm1 := σ (z - h) - (α * (z - h) + β)
  let r0 := σ z - (α * z + β)
  let r1 := σ (z + h) - (α * (z + h) + β)
  rw [show jet2 σ h z = r1 - 2 * r0 + rm1 by dsimp [jet2, rm1, r0, r1]; ring]
  nlinarith [sq_nonneg (r1 - rm1), sq_nonneg (r1 + r0 + rm1)]

/-- Converse vanishing property: every affine activation `affineAct α β` has identically zero 2-jet. -/
theorem jet2_affineAct_eq_zero (α β h z : ℝ) : jet2 (affineAct α β) h z = 0 := by
  unfold jet2 affineAct; ring

private lemma jetK_affineAct_add_two_eq_zero (α β h : ℝ) :
    ∀ (n : ℕ) (z : ℝ), jetK (affineAct α β) h (n + 2) z = 0
  | 0, z => by simp only [jetK, affineAct]; ring
  | n + 1, z => by
      change jetK (affineAct α β) h (n + 2) (z + h) - jetK (affineAct α β) h (n + 2) z = 0
      rw [jetK_affineAct_add_two_eq_zero α β h n (z + h),
        jetK_affineAct_add_two_eq_zero α β h n z, sub_self]

private lemma jetK_affineAct_eq_zero_of_two_le (α β h : ℝ) {k : ℕ} (hk : 2 ≤ k) (z : ℝ) :
    jetK (affineAct α β) h k z = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 2 := ⟨k - 2, by omega⟩
  exact jetK_affineAct_add_two_eq_zero α β h n z

/-- **Theorem 2A' (Non-Vacuity, Affine/Zero Exclusion & Finite-Window Outlier Tail Bound)**:
Every `W : OrderKJetMotherWavelet` has a nonempty active locus `W.S_active`, excludes all affine
(and zero) maps `affineAct α β`, and caps `|jetK W.σ W.h W.k_star z| ≤ W.φ_tail R` for `|z| ≥ R`. -/
theorem OrderKJetMotherWavelet.active_nonempty_not_affine_and_tail_vanishing
    (W : OrderKJetMotherWavelet) :
    W.S_active.Nonempty ∧
      (∀ α β : ℝ, W.σ ≠ affineAct α β) ∧
      (∀ R : ℝ, W.Z_tail ≤ R → ∀ z : ℝ, R ≤ |z| →
        |jetK W.σ W.h W.k_star z| ≤ W.φ_tail R) := by
  refine ⟨W.hS_active_nonempty, fun α β hEq => ?_, fun R hZR z hz => ?_⟩
  · obtain ⟨z₀, hz₀⟩ := W.hS_active_nonempty
    have hfl := W.hactive_floor z₀ hz₀
    rw [hEq, jetK_affineAct_eq_zero_of_two_le α β W.h W.hk_ge_two z₀, abs_zero] at hfl
    linarith [W.hκ_pos]
  · exact (W.htail_localized z (hZR.trans hz)).trans (W.hφ_anti hZR hz)

private theorem vector_active_bulk_affine_floor {m : ℕ} (hm : 0 < m) (σ : ℝ → ℝ) (h : ℝ)
    (z α β : Fin m → ℝ) (A : Finset (Fin m)) {κ₂ c_act : ℝ} (hκ : 0 ≤ κ₂) (_hc : 0 ≤ c_act)
    (hA : ∀ i ∈ A, κ₂ ≤ |jet2 σ h (z i)|) (hcard : c_act * (m : ℝ) ≤ (A.card : ℝ)) :
    c_act * κ₂ ^ 2 / 18 ≤ (1 / (3 * (m : ℝ))) * ∑ i : Fin m,
      ((σ (z i - h) - (α i * (z i - h) + β i)) ^ 2 + (σ (z i) - (α i * z i + β i)) ^ 2 +
       (σ (z i + h) - (α i * (z i + h) + β i)) ^ 2) := by
  let S : Fin m → ℝ := fun i =>
    (σ (z i - h) - (α i * (z i - h) + β i)) ^ 2 + (σ (z i) - (α i * z i + β i)) ^ 2 +
    (σ (z i + h) - (α i * (z i + h) + β i)) ^ 2
  have hS_A : ∀ i ∈ A, κ₂ ^ 2 / 6 ≤ S i := fun i hi =>
    (div_le_div_of_nonneg_right
      (by simpa [sq, abs_mul_abs_self] using mul_self_le_mul_self hκ (hA i hi)) (by norm_num)).trans
      (universal_two_jet_affine_floor σ h (z i) (α i) (β i))
  have hsumA : (c_act * (m : ℝ)) * (κ₂ ^ 2 / 6) ≤ ∑ i : Fin m, S i := by
    calc (c_act * (m : ℝ)) * (κ₂ ^ 2 / 6)
        ≤ (A.card : ℝ) * (κ₂ ^ 2 / 6) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ ∑ i ∈ A, S i := by simpa using Finset.sum_le_sum hS_A
      _ ≤ ∑ i : Fin m, S i := Finset.sum_le_univ_sum_of_nonneg fun i => by dsimp [S]; positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  calc c_act * κ₂ ^ 2 / 18
      = (1 / (3 * (m : ℝ))) * ((c_act * (m : ℝ)) * (κ₂ ^ 2 / 6)) := by field_simp [hm_pos.ne']; ring
    _ ≤ (1 / (3 * (m : ℝ))) * ∑ i : Fin m, S i := mul_le_mul_of_nonneg_left hsumA (by positivity)

/-- **Theorem 2B**: Order-`2` (`k_star = 2`) active-support vector-affine nonlinearity floor on `(M2)`. -/
theorem OrderKJetMotherWavelet.active_support_affine_floor (W : OrderKJetMotherWavelet)
    (hk2 : W.k_star = 2) {m : ℕ} (hm : 0 < m)
    (z α β : Fin m → ℝ) (A : Finset (Fin m)) {c_act : ℝ} (hc : 0 < c_act)
    (hA : ∀ i ∈ A, z i - W.h ∈ W.S_active) (hcard : c_act * (m : ℝ) ≤ (A.card : ℝ)) :
    0 < c_act * W.κ_wave ^ 2 / 18 ∧ c_act * W.κ_wave ^ 2 / 18 ≤ (1 / (3 * (m : ℝ))) * ∑ i : Fin m,
      ((W.σ (z i - W.h) - (α i * (z i - W.h) + β i)) ^ 2 + (W.σ (z i) - (α i * z i + β i)) ^ 2 +
       (W.σ (z i + W.h) - (α i * (z i + W.h) + β i)) ^ 2) := by
  refine ⟨by have := W.hκ_pos; positivity,
    vector_active_bulk_affine_floor hm W.σ W.h z α β A W.hκ_pos.le hc.le (fun i hi => ?_) hcard⟩
  have hfl := W.hactive_floor (z i - W.h) (hA i hi)
  rw [hk2] at hfl
  have heq : jetK W.σ W.h 2 (z i - W.h) = jet2 W.σ W.h (z i) := by
    simp only [jetK, jet2, sub_add_cancel]; ring
  rwa [heq] at hfl

/-! ## Part 3: Zero-Subdivision Finite-Step Dual Secant & `LSE` Bregman Envelopes -/
/-- Canonical zero-subdivision dual secant divergence `(1/2) Δ (W.σ(z + Δ) - W.σ(z))` on `OrderKJetMotherWavelet`. -/
def OrderKJetMotherWavelet.secantDiv (W : OrderKJetMotherWavelet) (z Δ : ℝ) : ℝ :=
  (1 / 2) * Δ * (W.σ (z + Δ) - W.σ z)

/-- Global two-sided secant-divergence sandwich `0 ≤ D_W(z, Δ) ≤ (L_σ / 2) Δ²` derived strictly from `W`. -/
theorem OrderKJetMotherWavelet.secantDiv_bounds (W : OrderKJetMotherWavelet) (z Δ : ℝ) :
    0 ≤ W.secantDiv z Δ ∧ W.secantDiv z Δ ≤ (W.L_σ / 2) * Δ ^ 2 := by
  unfold secantDiv
  have hnn : 0 ≤ (1 / 2) * Δ * (W.σ (z + Δ) - W.σ z) := by
    rcases le_or_gt 0 Δ with hΔ | hΔ
    · exact mul_nonneg (mul_nonneg (by norm_num) hΔ) (sub_nonneg.mpr (W.hσ_mono z (z + Δ) (by linarith)))
    · have hle : W.σ (z + Δ) - W.σ z ≤ 0 := sub_nonpos.mpr (W.hσ_mono (z + Δ) z (by linarith))
      nlinarith
  have hub : (1 / 2) * Δ * (W.σ (z + Δ) - W.σ z) ≤ (W.L_σ / 2) * Δ ^ 2 := by
    have hprod : Δ * (W.σ (z + Δ) - W.σ z) ≤ |Δ| * |W.σ (z + Δ) - W.σ z| := by
      rw [← abs_mul]; exact le_abs_self _
    have hlip := W.hσ_lip (z + Δ) z
    rw [add_sub_cancel_left] at hlip
    have hmul := mul_le_mul_of_nonneg_left hlip (abs_nonneg Δ)
    rw [show |Δ| * (W.L_σ * |Δ|) = W.L_σ * |Δ| ^ 2 by ring, sq_abs] at hmul
    linarith
  exact ⟨hnn, hub⟩

/-- **Micro-Step Basepoint-Dependent Local Slope Bound** (`|Δ| ≤ W.h`, zero `N → ∞` subdivision). -/
theorem OrderKJetMotherWavelet.secantDiv_micro_curv_bounds (W : OrderKJetMotherWavelet)
    (z Δ : ℝ) (hΔ : |Δ| ≤ W.h) :
    (0 ≤ W.secantDiv z Δ ∧ W.secantDiv z Δ ≤ W.h * symSecant W.σ W.h z * |Δ|) ∧
      (0 ≤ symSecant W.σ W.h z ∧ symSecant W.σ W.h z ≤ W.L_σ) := by
  obtain ⟨hloΔ, hhiΔ⟩ := abs_le.mp hΔ
  have hh0 := W.hh_pos.le
  have h1 : W.σ (z - W.h) ≤ W.σ (z + Δ) := W.hσ_mono _ _ (by linarith)
  have h2 : W.σ (z + Δ) ≤ W.σ (z + W.h) := W.hσ_mono _ _ (by linarith)
  have h3 : W.σ (z - W.h) ≤ W.σ z := W.hσ_mono _ _ (by linarith)
  have h4 : W.σ z ≤ W.σ (z + W.h) := W.hσ_mono _ _ (by linarith)
  have hdiff : |W.σ (z + Δ) - W.σ z| ≤ 2 * W.h * symSecant W.σ W.h z := by
    have hsec : 2 * W.h * symSecant W.σ W.h z = W.σ (z + W.h) - W.σ (z - W.h) := by
      unfold symSecant; field_simp [W.hh_pos.ne']
    rw [hsec, abs_le]; constructor <;> linarith
  have hub : W.secantDiv z Δ ≤ W.h * symSecant W.σ W.h z * |Δ| := by
    unfold secantDiv
    have hp : Δ * (W.σ (z + Δ) - W.σ z) ≤ |Δ| * |W.σ (z + Δ) - W.σ z| := by
      rw [← abs_mul]; exact le_abs_self _
    have hm := mul_le_mul_of_nonneg_left hdiff (abs_nonneg Δ)
    linarith
  exact ⟨⟨(W.secantDiv_bounds z Δ).1, hub⟩, (W.symSecant_regularity z z).1⟩

/-- **Macro-Step Asymmetric Basepoint-Saturated Linear Bound** (unconditional for all `k_* ≥ 2`, zero `N → ∞`). -/
theorem OrderKJetMotherWavelet.secantDiv_macro_asymmetric_linear (W : OrderKJetMotherWavelet) (z Δ : ℝ) :
    let B_loc : ℝ := max |W.σ z| |W.σ (z + Δ)|
    W.secantDiv z Δ ≤ (1 / 2) * |Δ| * (B_loc - (if 0 ≤ Δ then 1 else -1) * W.σ z) ∧
      0 ≤ B_loc - (if 0 ≤ Δ then 1 else -1) * W.σ z := by
  intro B_loc
  have hz := abs_le.mp (le_max_left |W.σ z| |W.σ (z + Δ)|)
  have hzd := abs_le.mp (le_max_right |W.σ z| |W.σ (z + Δ)|)
  unfold secantDiv
  by_cases hΔ : 0 ≤ Δ
  · rw [abs_of_nonneg hΔ]; simp only [hΔ, ↓reduceIte, one_mul]
    exact ⟨by dsimp [B_loc] at hz hzd ⊢; nlinarith, by dsimp [B_loc] at hz ⊢; linarith⟩
  · rw [abs_of_neg (lt_of_not_ge hΔ)]; simp only [hΔ, ↓reduceIte, neg_one_mul, sub_neg_eq_add]
    exact ⟨by dsimp [B_loc] at hz hzd ⊢; nlinarith, by dsimp [B_loc] at hz ⊢; linarith⟩

/-- Layerwise `(M2)` secant energy sandwich and `ℓ₂`-Markov outlier cardinality bound. -/
theorem OrderKJetMotherWavelet.layer_secantDiv_and_markov_tail (W : OrderKJetMotherWavelet) {m : ℕ}
    (z : Fin m → ℝ) {Z_0 : ℝ} (hZ : 0 < Z_0) :
    (0 ≤ ∑ j : Fin m, W.secantDiv 0 (z j) ∧ ∑ j : Fin m, W.secantDiv 0 (z j) ≤ (W.L_σ / 2) * ∑ j : Fin m, (z j) ^ 2) ∧
      ((Finset.univ.filter (fun j : Fin m => Z_0 ≤ |z j|)).card : ℝ) ≤ (∑ j : Fin m, (z j) ^ 2) / Z_0 ^ 2 := by
  refine ⟨⟨Finset.sum_nonneg fun j _ => (W.secantDiv_bounds 0 (z j)).1, ?_⟩, ?_⟩
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (W.secantDiv_bounds 0 (z j)).2
  · let S := Finset.univ.filter (fun j : Fin m => Z_0 ≤ |z j|)
    rw [le_div_iff₀ (sq_pos_of_pos hZ)]
    calc (S.card : ℝ) * Z_0 ^ 2 = ∑ _j ∈ S, Z_0 ^ 2 := by simp
      _ ≤ ∑ j ∈ S, (z j) ^ 2 := Finset.sum_le_sum fun j hj => by
          simpa [sq, abs_mul_abs_self] using mul_self_le_mul_self hZ.le (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j : Fin m, (z j) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg (z j)

/-- Elementary limit-free quadratic exponential remainder bound
`exp δ - 1 - δ ≤ δ²` for `|δ| ≤ 1`, proved purely from `Real.add_one_le_exp (-δ / 6)`. -/
theorem exp_sub_one_sub_le_sq {δ : ℝ} (hδ : |δ| ≤ 1) : Real.exp δ - 1 - δ ≤ δ ^ 2 := by
  have hδ1 : δ ≤ 1 := (abs_le.mp hδ).2
  let t : ℝ := 1 - δ
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hs : 0 < 1 - δ / 6 := by linarith
  have hle : 1 - δ / 6 ≤ Real.exp (-δ / 6) := by linarith [Real.add_one_le_exp (-δ / 6)]
  have hpow : (1 - δ / 6) ^ 6 ≤ Real.exp (-δ) := by
    have h6 := pow_le_pow_left₀ hs.le hle 6
    rw [← Real.exp_nat_mul, show ((6 : ℕ) : ℝ) * (-δ / 6) = -δ by push_cast; ring] at h6
    exact h6
  have hexp : (1 - δ / 6) ^ 6 * Real.exp δ ≤ 1 := by
    calc (1 - δ / 6) ^ 6 * Real.exp δ
        ≤ Real.exp (-δ) * Real.exp δ := mul_le_mul_of_nonneg_right hpow (Real.exp_pos δ).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hdiff : (1 - δ / 6) ^ 6 * (1 + δ + δ ^ 2) - 1 =
      δ ^ 2 / 46656 * (219 + 9813 * t + 6907 * t ^ 2 + 2126 * t ^ 3 +
        345 * t ^ 4 + 29 * t ^ 5 + t ^ 6) := by
    dsimp [t]; ring
  have hnn : 0 ≤ δ ^ 2 / 46656 * (219 + 9813 * t + 6907 * t ^ 2 + 2126 * t ^ 3 +
      345 * t ^ 4 + 29 * t ^ 5 + t ^ 6) := by positivity
  have hpoly : 1 ≤ (1 - δ / 6) ^ 6 * (1 + δ + δ ^ 2) := by linarith
  linarith [le_of_mul_le_mul_left (hexp.trans hpoly) (pow_pos hs 6)]

/-- Multiclass log-sum-exp potential `log (∑_c exp(z_c))`. -/
def lse {C : ℕ} (z : Fin C → ℝ) : ℝ := Real.log (∑ c : Fin C, Real.exp (z c))
/-- Softmax probability vector `exp(z_c) / ∑_k exp(z_k)`. -/
def softmaxProb {C : ℕ} (z : Fin C → ℝ) (c : Fin C) : ℝ := Real.exp (z c) / ∑ k : Fin C, Real.exp (z k)
/-- Finite-step `LSE` Bregman divergence `lse(z + u) - lse(z) - ⟨softmaxProb z, u⟩`. -/
def lseBregman {C : ℕ} (z u : Fin C → ℝ) : ℝ := lse (fun c => z c + u c) - lse z - ∑ c : Fin C, softmaxProb z c * u c

private lemma sum_exp_pos {C : ℕ} [NeZero C] (z : Fin C → ℝ) : 0 < ∑ c : Fin C, Real.exp (z c) :=
  Finset.sum_pos (fun c _ => Real.exp_pos (z c)) Finset.univ_nonempty
private lemma softmaxProb_nonneg {C : ℕ} (z : Fin C → ℝ) (c : Fin C) : 0 ≤ softmaxProb z c :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
private lemma sum_softmaxProb {C : ℕ} [NeZero C] (z : Fin C → ℝ) : ∑ c : Fin C, softmaxProb z c = 1 := by
  unfold softmaxProb; rw [← Finset.sum_div, div_self (sum_exp_pos z).ne']
private lemma lse_add_sub_lse {C : ℕ} [NeZero C] (z u : Fin C → ℝ) :
    lse (fun c => z c + u c) - lse z = Real.log (∑ c : Fin C, softmaxProb z c * Real.exp (u c)) := by
  have hrew : (∑ c : Fin C, softmaxProb z c * Real.exp (u c)) =
      (∑ c : Fin C, Real.exp (z c + u c)) / (∑ k : Fin C, Real.exp (z k)) := by
    unfold softmaxProb; simp_rw [div_mul_eq_mul_div, ← Real.exp_add]; rw [← Finset.sum_div]
  rw [hrew, lse, lse, Real.log_div (sum_exp_pos _).ne' (sum_exp_pos _).ne']

/-- Limit-free non-negativity `0 ≤ lseBregman z u`. -/
theorem lseBregman_nonneg {C : ℕ} [NeZero C] (z u : Fin C → ℝ) : 0 ≤ lseBregman z u := by
  let μ := ∑ c : Fin C, softmaxProb z c * u c
  have h1 : 1 ≤ ∑ c : Fin C, softmaxProb z c * Real.exp (u c - μ) := by
    have hlin : ∑ c : Fin C, softmaxProb z c * (1 + (u c - μ)) = 1 := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_softmaxProb z]
      dsimp [μ]; ring
    exact hlin ▸ Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u c - μ)]) (softmaxProb_nonneg z c)
  have hmul : Real.exp μ ≤ ∑ c : Fin C, softmaxProb z c * Real.exp (u c) :=
    (le_mul_of_one_le_left (Real.exp_pos μ).le h1).trans_eq <| by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by rw [mul_assoc, ← Real.exp_add, sub_add_cancel]
  have hlog := Real.log_le_log (Real.exp_pos μ) hmul
  rw [Real.log_exp, ← lse_add_sub_lse] at hlog; unfold lseBregman; dsimp [μ] at hlog; linarith

/-- **Macro-Step Linear Growth**: `lseBregman z u ≤ u_max - u_min` (zero `M → ∞` subdivision). -/
theorem lseBregman_le_spread {C : ℕ} [NeZero C] (z u : Fin C → ℝ) {u_min u_max : ℝ}
    (hu : ∀ c : Fin C, u_min ≤ u c ∧ u c ≤ u_max) : lseBregman z u ≤ u_max - u_min := by
  have hpos : 0 < ∑ c : Fin C, softmaxProb z c * Real.exp (u c) :=
    Finset.sum_pos
      (fun c _ => mul_pos (div_pos (Real.exp_pos _) (sum_exp_pos z)) (Real.exp_pos _))
      Finset.univ_nonempty
  have hup : ∑ c : Fin C, softmaxProb z c * Real.exp (u c) ≤ Real.exp u_max :=
    (Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu c).2) (softmaxProb_nonneg z c)).trans_eq
      (by rw [← Finset.sum_mul, sum_softmaxProb z, one_mul])
  have hlo : u_min ≤ ∑ c : Fin C, softmaxProb z c * u c := by
    simpa [← Finset.sum_mul, sum_softmaxProb z] using
      Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hu c).1 (softmaxProb_nonneg z c)
  have hlog := Real.log_le_log hpos hup
  rw [Real.log_exp, ← lse_add_sub_lse] at hlog; unfold lseBregman; linarith

/-- **Basepoint-Saturation Self-Attenuation**: `lseBregman z u` scales with `c ≠ y` probabilities. -/
theorem lseBregman_le_target_residual_attenuated {C : ℕ} (z u : Fin C → ℝ) (y : Fin C) :
    lseBregman z u ≤ ∑ c ∈ Finset.univ.erase y, softmaxProb z c * (Real.exp (u c - u y) - 1 - (u c - u y)) := by
  have : NeZero C := ⟨y.pos.ne'⟩
  have hinner_pos : 0 < ∑ c : Fin C, softmaxProb z c * Real.exp (u c - u y) :=
    Finset.sum_pos
      (fun c _ => mul_pos (div_pos (Real.exp_pos _) (sum_exp_pos z)) (Real.exp_pos _))
      Finset.univ_nonempty
  have hfac : (∑ c : Fin C, softmaxProb z c * Real.exp (u c)) =
      Real.exp (u y) * ∑ c : Fin C, softmaxProb z c * Real.exp (u c - u y) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_assoc, mul_comm (Real.exp (u y)), mul_assoc, ← Real.exp_add, add_sub_cancel]
  have hlog_le : Real.log (∑ c : Fin C, softmaxProb z c * Real.exp (u c - u y)) ≤
      (∑ c : Fin C, softmaxProb z c * Real.exp (u c - u y)) - 1 := by
    have := Real.add_one_le_exp (Real.log (∑ c : Fin C, softmaxProb z c * Real.exp (u c - u y)))
    rwa [Real.exp_log hinner_pos, ← le_sub_iff_add_le] at this
  have hfull : lseBregman z u ≤ ∑ c : Fin C, softmaxProb z c * (Real.exp (u c - u y) - 1 - (u c - u y)) := by
    unfold lseBregman; rw [lse_add_sub_lse, hfac, Real.log_mul (Real.exp_pos _).ne' hinner_pos.ne', Real.log_exp]
    have hid : (∑ c : Fin C, softmaxProb z c * Real.exp (u c - u y)) - 1 + u y - ∑ c : Fin C, softmaxProb z c * u c =
        ∑ c : Fin C, softmaxProb z c * (Real.exp (u c - u y) - 1 - (u c - u y)) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_softmaxProb z]; ring
    linarith
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)] at hfull; simpa using hfull

/-- **Micro-Step Basepoint-Attenuated Quadratic `LSE` Bound**:
`lseBregman z u ≤ (1 - softmaxProb z y) * R²` for `|u_c - u_y| ≤ R ≤ 1` (zero `M → ∞`). -/
theorem lseBregman_micro_attenuated_sq {C : ℕ} (z u : Fin C → ℝ) (y : Fin C) {R : ℝ}
    (_hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hu : ∀ c : Fin C, |u c - u y| ≤ R) :
    lseBregman z u ≤ (1 - softmaxProb z y) * R ^ 2 := by
  have : NeZero C := ⟨y.pos.ne'⟩
  refine (lseBregman_le_target_residual_attenuated z u y).trans ?_
  have herase : ∑ c ∈ Finset.univ.erase y, softmaxProb z c = 1 - softmaxProb z y := by
    linarith [Finset.add_sum_erase Finset.univ (softmaxProb z) (Finset.mem_univ y), sum_softmaxProb z]
  rw [← herase, Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (softmaxProb_nonneg z c)
  exact (exp_sub_one_sub_le_sq ((hu c).trans hR1)).trans
    (by simpa [sq, abs_mul_abs_self] using mul_self_le_mul_self (abs_nonneg _) (hu c))

/-! ## Part 4: Universal `(M2)` Non-Vanishing Jet Escape Across Arbitrary Depth `L ≥ 1` -/
/-- 4-point `{±1}²` parity / XOR benchmark inputs. -/
def parityInput (k : Fin 4) : Fin 2 → ℝ :=
  match k.val with | 0 => ![1, 1] | 1 => ![1, -1] | 2 => ![-1, 1] | _ => ![-1, -1]
/-- Parity target sign `s₁ * s₂ ∈ {+1, -1}` on the 4-point XOR benchmark. -/
def paritySign (k : Fin 4) : ℝ := parityInput k 0 * parityInput k 1
/-- Mean 4-point binary logistic risk `(1/4) ∑_k log(1 + exp(-y_k f(x_k)))`. -/
def parityLogisticRisk (f : (Fin 2 → ℝ) → ℝ) : ℝ :=
  (1 / 4) * ∑ k : Fin 4, Real.log (1 + Real.exp (-paritySign k * f (parityInput k)))
/-- Inductive stack of `(W, b)` affine hidden layers of hidden depth `stackDepth ≥ 1`. -/
inductive AffineHiddenStack : ℕ → ℕ → Type
  | single {d_in d_out : ℕ} (W : Matrix (Fin d_out) (Fin d_in) ℝ) (b : Fin d_out → ℝ) : AffineHiddenStack d_in d_out
  | cons {d_in d_mid d_out : ℕ} (W : Matrix (Fin d_mid) (Fin d_in) ℝ) (b : Fin d_mid → ℝ)
      (rest : AffineHiddenStack d_mid d_out) : AffineHiddenStack d_in d_out

/-- Number of hidden layers (`≥ 1`) in an `AffineHiddenStack`. -/
def AffineHiddenStack.stackDepth : {d_in d_out : ℕ} → AffineHiddenStack d_in d_out → ℕ
  | _, _, .single _ _ => 1 | _, _, .cons _ _ rest => rest.stackDepth + 1
/-- Forward hidden-feature evaluator for an arbitrary activation `σ : ℝ → ℝ`. -/
def evalM2Hidden (σ : ℝ → ℝ) : {d_in d_out : ℕ} → AffineHiddenStack d_in d_out → (Fin d_in → ℝ) → (Fin d_out → ℝ)
  | _, _, .single W b, x => fun j => σ ((W.mulVec x) j + b j)
  | _, _, .cons W b rest, x => evalM2Hidden σ rest (fun j => σ ((W.mulVec x) j + b j))
/-- Scalar readout `∑_j w_out_j h_L(x)_j + b_out` of an arbitrary-depth `σ`-MLP. -/
def evalM2MLP (σ : ℝ → ℝ) {d_in d_hid : ℕ} (layers : AffineHiddenStack d_in d_hid)
    (w_out : Fin d_hid → ℝ) (b_out : ℝ) (x : Fin d_in → ℝ) : ℝ :=
  (∑ j : Fin d_hid, w_out j * evalM2Hidden σ layers x j) + b_out
/-- Forward-pass domain containment predicate: every hidden preactivation lies in `S_lin`. -/
def PreactivationsIn (σ : ℝ → ℝ) (S_lin : Set ℝ) :
    {d_in d_out : ℕ} → AffineHiddenStack d_in d_out → (Fin d_in → ℝ) → Prop
  | _, _, .single W b, x => ∀ j, (W.mulVec x) j + b j ∈ S_lin
  | _, _, .cons W b rest, x =>
      (∀ j, (W.mulVec x) j + b j ∈ S_lin) ∧ PreactivationsIn σ S_lin rest (fun j => σ ((W.mulVec x) j + b j))

/-- **Theorem 4A (Affine Parity Risk Barrier)**: Every predictor agreeing with an affine
map on `{±1}²` has 4-point parity logistic risk locked at `≥ log 2`. -/
theorem affine_parity_risk_ge_log_two {f : (Fin 2 → ℝ) → ℝ} (w0 w1 w2 : ℝ)
    (hf : ∀ k : Fin 4, f (parityInput k) = w0 + w1 * parityInput k 0 + w2 * parityInput k 1) :
    Real.log 2 ≤ parityLogisticRisk f := by
  have hpoint : ∀ u : ℝ, Real.log 2 + u / 2 ≤ Real.log (1 + Real.exp u) := fun u => by
    have hsq : 2 * Real.exp (u / 2) ≤ 1 + Real.exp u := by
      have hexp2 : Real.exp u = Real.exp (u / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
      nlinarith [sq_nonneg (1 - Real.exp (u / 2)), hexp2]
    have hlog := Real.log_le_log (by positivity) hsq
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at hlog
  unfold parityLogisticRisk
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpoint (-paritySign k * f (parityInput k))
  have hzero : ∑ k : Fin 4, (Real.log 2 + (-paritySign k * f (parityInput k)) / 2) = 4 * Real.log 2 := by
    simp_rw [hf]; simp [Fin.sum_univ_four, paritySign, parityInput]; ring
  rw [hzero] at hsum; linarith

private lemma evalM2Hidden_affine_on_domain {σ : ℝ → ℝ} {S_lin : Set ℝ} {α_0 β_0 : ℝ}
    (hlin : ∀ z ∈ S_lin, σ z = α_0 * z + β_0) :
    ∀ {d_in d_out : ℕ} (layers : AffineHiddenStack d_in d_out),
      ∃ (A : Matrix (Fin d_out) (Fin d_in) ℝ) (c : Fin d_out → ℝ),
        ∀ x : Fin d_in → ℝ, PreactivationsIn σ S_lin layers x →
          evalM2Hidden σ layers x = fun j => (A.mulVec x) j + c j
  | _, _, .single W b =>
      ⟨α_0 • W, fun j => α_0 * b j + β_0, fun x hx => by
        ext j; simp [evalM2Hidden, hlin _ (hx j), Matrix.smul_mulVec, mul_add, add_assoc]⟩
  | _, _, .cons W b rest => by
      obtain ⟨A, c, ih⟩ := evalM2Hidden_affine_on_domain hlin rest
      refine ⟨A * (α_0 • W), fun i => (A.mulVec (fun j => α_0 * b j + β_0)) i + c i, fun x hx => ?_⟩
      have h1 : (fun j => σ ((W.mulVec x) j + b j)) = (α_0 • W).mulVec x + fun j => α_0 * b j + β_0 := by
        ext j; simp [hlin _ (hx.1 j), Matrix.smul_mulVec, mul_add, add_assoc]
      change evalM2Hidden σ rest (fun j => σ ((W.mulVec x) j + b j)) = _
      rw [ih _ hx.2, h1]; ext i; simp [Matrix.mulVec_add, Matrix.mulVec_mulVec]; ring

private theorem interior_affine_mlp_parity_risk_ge_log_two_aux {σ : ℝ → ℝ} {S_lin : Set ℝ} {α_0 β_0 : ℝ}
    (hlin : ∀ z ∈ S_lin, σ z = α_0 * z + β_0) {d_hid : ℕ}
    (layers : AffineHiddenStack 2 d_hid) (w_out : Fin d_hid → ℝ) (b_out : ℝ)
    (hacc : ∀ k : Fin 4, PreactivationsIn σ S_lin layers (parityInput k)) :
    Real.log 2 ≤ parityLogisticRisk (evalM2MLP σ layers w_out b_out) := by
  obtain ⟨A, c, haff⟩ := evalM2Hidden_affine_on_domain hlin layers
  let a0 := A.mulVec ![1, 0]
  let a1 := A.mulVec ![0, 1]
  refine affine_parity_risk_ge_log_two ((∑ j : Fin d_hid, w_out j * c j) + b_out)
    (∑ j : Fin d_hid, w_out j * a0 j) (∑ j : Fin d_hid, w_out j * a1 j) fun k => ?_
  have hx : parityInput k = parityInput k 0 • (![1, 0] : Fin 2 → ℝ) + parityInput k 1 • (![0, 1] : Fin 2 → ℝ) := by
    ext l; fin_cases l <;> simp
  rw [evalM2MLP, haff _ (hacc k)]
  have hmv : ∀ j : Fin d_hid,
      (A.mulVec (parityInput k)) j = parityInput k 0 * a0 j + parityInput k 1 * a1 j := fun j => by
    nth_rw 1 [hx]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl
  have hsum : (∑ j : Fin d_hid, w_out j * ((A.mulVec (parityInput k)) j + c j)) =
      (∑ j : Fin d_hid, w_out j * c j) + (∑ j : Fin d_hid, w_out j * a0 j) * parityInput k 0 +
      (∑ j : Fin d_hid, w_out j * a1 j) * parityInput k 1 := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [hmv j]; ring
  linarith

private lemma preactivationsIn_univ (σ : ℝ → ℝ) :
    ∀ {d_in d_out : ℕ} (st : AffineHiddenStack d_in d_out) (v : Fin d_in → ℝ),
      PreactivationsIn σ Set.univ st v
  | _, _, .single _ _, _ => fun _ => Set.mem_univ _
  | _, _, .cons _ _ rest, _ => ⟨fun _ => Set.mem_univ _, preactivationsIn_univ σ rest _⟩

/-- **Theorem 4A' (Arbitrary-Depth Zero-Wavelet Affine MLP Lock)**:
Every arbitrary-depth MLP with affine activation `affineAct α_0 β_0` has `parityLogisticRisk ≥ log 2`. -/
theorem affineAct_mlp_parity_risk_ge_log_two (α_0 β_0 : ℝ) {d_hid : ℕ}
    (layers : AffineHiddenStack 2 d_hid) (w_out : Fin d_hid → ℝ) (b_out : ℝ) :
    Real.log 2 ≤ parityLogisticRisk (evalM2MLP (affineAct α_0 β_0) layers w_out b_out) :=
  interior_affine_mlp_parity_risk_ge_log_two_aux (S_lin := Set.univ) (fun _ _ => rfl)
    layers w_out b_out (fun k => preactivationsIn_univ (affineAct α_0 β_0) layers (parityInput k))

/-! ## Section 5: Cardinal Degree-1 B-Spline Order-`2` `OrderKJetMotherWavelet` Witness -/
/-- Unit-interval degree-1 cardinal B-spline cumulative scaling function (`[0, 1]` ramp). -/
def bSpline1Scaling (z : ℝ) : ℝ := if z ≤ 0 then 0 else if z ≤ 1 then z else 1

/-- Order-`2` `OrderKJetMotherWavelet` witness (`k_star = 2`, `h = 1/2`, compact tail `φ_tail ≡ 0`). -/
def bSpline1Order2Witness : OrderKJetMotherWavelet where
  σ := bSpline1Scaling; k_star := 2; hk_ge_two := le_rfl; h := 1 / 2; hh_pos := (by norm_num)
  L_σ := 1; hL_pos := zero_lt_one; κ_wave := 1 / 4; hκ_pos := (by norm_num)
  Z_tail := 3 / 2; hZ_tail_nonneg := (by norm_num); S_active := Set.Icc (-3 / 4) (-1 / 4)
  hS_active_nonempty := ⟨-1 / 2, by norm_num⟩
  φ_tail := fun _ => 0; hφ_nonneg := fun _ => le_rfl; hφ_anti := fun _ _ _ _ => le_rfl
  hσ_mono := fun u v _ => by unfold bSpline1Scaling; split_ifs <;> linarith
  hσ_lip := fun u v => by
    unfold bSpline1Scaling; rw [one_mul, abs_le]; constructor <;>
      split_ifs <;> rcases le_total (u - v) 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, *] <;> linarith
  hactive_floor := fun z ⟨_, _⟩ => by
    simp only [jetK, bSpline1Scaling]; refine le_trans ?_ (le_abs_self _); split_ifs <;> linarith
  htail_localized := fun z hz => by
    have h0 : jetK bSpline1Scaling (1 / 2) 2 z = 0 := by
      rcases le_abs.mp hz with _ | _
      · simp only [jetK, bSpline1Scaling]; split_ifs <;> linarith
      · simp only [jetK, bSpline1Scaling]; split_ifs <;> linarith
    rw [h0, abs_zero]

/-- Concrete non-vacuity check: `-1/2 ∈ S_active` and tail slope vanishes (`symSecant ... 2 = 0`). -/
theorem bSpline1_m2_nonvacuity_witness :
    (-1 / 2 : ℝ) ∈ bSpline1Order2Witness.S_active ∧
      symSecant bSpline1Order2Witness.σ bSpline1Order2Witness.h 2 = 0 ∧
      (∀ u : ℝ, |bSpline1Order2Witness.σ u| ≤ 1) := by
  refine ⟨by simp [bSpline1Order2Witness]; norm_num,
    by simp [bSpline1Order2Witness, symSecant, bSpline1Scaling]; norm_num, fun u => ?_⟩
  dsimp [bSpline1Order2Witness, bSpline1Scaling]; rw [abs_le]; split_ifs <;> constructor <;> linarith

end
end Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
