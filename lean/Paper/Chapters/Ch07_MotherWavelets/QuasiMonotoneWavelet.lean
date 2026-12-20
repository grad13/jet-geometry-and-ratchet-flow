module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetKFiniteDifference
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# `Paper.Chapters.Ch07_MotherWavelets.QuasiMonotoneWavelet` —
Quasi-Monotone Mother-Wavelet Structure, Embedding & `silu` Witness

Defines `QuasiMonotoneJetMotherWavelet` (replacing global `hσ_mono` with bounded dip `ε_dip ≥ 0`),
the canonical `OrderKJetMotherWavelet.toQuasiMonotone` embedding (`ε_dip = 0`), and the concrete
limit-free `siluQuasiMonotoneWavelet` witness (`k_star = 2`, `h = 1`, `ε_dip = 1/2`). Secant-floor,
`HasSlopeDip`, and tail-silencing bridges live in `QuasiMonotoneSecantBridge`.
-/

@[expose] public section
namespace Paper.Chapters.Ch07_MotherWavelets.QuasiMonotoneWavelet

open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet

noncomputable section
set_option autoImplicit false

/-! ## Section 1: `QuasiMonotoneJetMotherWavelet` & Canonical `ε_dip = 0` Embedding -/

/-- Order-`k_*` (`k_* ≥ 2`) Jet Mother-Wavelet with bounded negative dip `ε_dip ≥ 0`,
strictly generalizing `OrderKJetMotherWavelet` by dropping global monotonicity `hσ_mono`. -/
structure QuasiMonotoneJetMotherWavelet where
  σ : ℝ → ℝ
  k_star : ℕ
  hk_ge_two : 2 ≤ k_star
  h : ℝ
  hh_pos : 0 < h
  L_σ : ℝ
  hL_pos : 0 < L_σ
  ε_dip : ℝ
  hε_dip_nonneg : 0 ≤ ε_dip
  hσ_quasi_mono : ∀ u v : ℝ, u ≤ v → σ u - ε_dip ≤ σ v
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

/-- Canonical embedding of every globally monotone `OrderKJetMotherWavelet` into
`QuasiMonotoneJetMotherWavelet` with zero negative dip (`ε_dip = 0`). -/
def OrderKJetMotherWavelet.toQuasiMonotone (W : OrderKJetMotherWavelet) :
    QuasiMonotoneJetMotherWavelet where
  σ := W.σ; k_star := W.k_star; hk_ge_two := W.hk_ge_two; h := W.h; hh_pos := W.hh_pos
  L_σ := W.L_σ; hL_pos := W.hL_pos; ε_dip := 0; hε_dip_nonneg := le_rfl
  hσ_quasi_mono := fun u v huv => by rw [sub_zero]; exact W.hσ_mono u v huv
  hσ_lip := W.hσ_lip; κ_wave := W.κ_wave; hκ_pos := W.hκ_pos
  Z_tail := W.Z_tail; hZ_tail_nonneg := W.hZ_tail_nonneg
  S_active := W.S_active; hS_active_nonempty := W.hS_active_nonempty
  φ_tail := W.φ_tail; hφ_nonneg := W.hφ_nonneg; hφ_anti := W.hφ_anti
  hactive_floor := W.hactive_floor; htail_localized := W.htail_localized

/-- Exact field preservation and zero dip (`ε_dip = 0`) under `OrderKJetMotherWavelet.toQuasiMonotone`. -/
theorem OrderKJetMotherWavelet.toQuasiMonotone_spec (W : OrderKJetMotherWavelet) :
    (OrderKJetMotherWavelet.toQuasiMonotone W).ε_dip = 0 ∧
      (OrderKJetMotherWavelet.toQuasiMonotone W).σ = W.σ ∧
      (OrderKJetMotherWavelet.toQuasiMonotone W).k_star = W.k_star ∧
      (OrderKJetMotherWavelet.toQuasiMonotone W).κ_wave = W.κ_wave :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 2: Concrete `silu` (Swish) Witness — Non-Monotone Yet `QuasiMonotoneJetMotherWavelet` -/

/-- Standard SiLU / Swish activation `silu z = z / (1 + exp (-z))`. -/
def silu (z : ℝ) : ℝ := z / (1 + Real.exp (-z))

private lemma silu_zero : silu 0 = 0 := by unfold silu; norm_num

private lemma silu_sub_id (z : ℝ) : silu z - z = -z / (1 + Real.exp z) := by
  unfold silu
  have hd1 : 1 + Real.exp (-z) ≠ 0 := by positivity
  have hd2 : 1 + Real.exp z ≠ 0 := by positivity
  have hinv : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
  field_simp [hd1, hd2]; linear_combination -z * hinv

lemma sigmoid_sub_bounds {u v : ℝ} (huv : u ≤ v) :
    0 ≤ 1 / (1 + Real.exp (-v)) - 1 / (1 + Real.exp (-u)) ∧
      1 / (1 + Real.exp (-v)) - 1 / (1 + Real.exp (-u)) ≤ (v - u) / (1 + Real.exp u) ∧
      1 / (1 + Real.exp (-v)) - 1 / (1 + Real.exp (-u)) ≤ (v - u) / (1 + Real.exp (-v)) := by
  have hd1 : 0 < 1 + Real.exp (-v) := by positivity
  have hd2 : 0 < 1 + Real.exp (-u) := by positivity
  have hd3 : 0 < 1 + Real.exp u := by positivity
  have hd4 : 0 < 1 + Real.exp v := by positivity
  have hexp_le : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  have hdiff : 1 / (1 + Real.exp (-v)) - 1 / (1 + Real.exp (-u)) =
      (Real.exp (-u) - Real.exp (-v)) / ((1 + Real.exp (-v)) * (1 + Real.exp (-u))) := by
    field_simp [hd1.ne', hd2.ne']; ring
  have h1m : 1 - (v - u) ≤ Real.exp (-(v - u)) := by linarith [Real.add_one_le_exp (-(v - u))]
  have hrew : ∀ x : ℝ, 1 / (1 + Real.exp (-x)) = Real.exp x / (1 + Real.exp x) := fun x => by
    have h1 : 1 + Real.exp (-x) ≠ 0 := by positivity
    have h2 : 1 + Real.exp x ≠ 0 := by positivity
    have hinv : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    field_simp [h1, h2]; linear_combination -hinv
  refine ⟨by rw [hdiff]; exact div_nonneg (by linarith) (mul_pos hd1 hd2).le, ?_, ?_⟩
  · have hstep : Real.exp (-u) - Real.exp (-v) ≤ (v - u) * Real.exp (-u) := by
      have hm := mul_le_mul_of_nonneg_right h1m (Real.exp_pos (-u)).le
      have he : Real.exp (-(v - u)) * Real.exp (-u) = Real.exp (-v) := by rw [← Real.exp_add]; congr 1; ring
      linarith
    have hinv : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have hfrac : Real.exp (-u) / (1 + Real.exp (-u)) = 1 / (1 + Real.exp u) := by
      field_simp [hd2.ne', hd3.ne']; linear_combination hinv
    calc 1 / (1 + Real.exp (-v)) - 1 / (1 + Real.exp (-u))
        ≤ ((v - u) * Real.exp (-u)) / ((1 + Real.exp (-v)) * (1 + Real.exp (-u))) := by
          rw [hdiff]; exact div_le_div_of_nonneg_right hstep (mul_pos hd1 hd2).le
      _ ≤ ((v - u) * Real.exp (-u)) / (1 + Real.exp (-u)) :=
          div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr huv) (Real.exp_pos _).le) hd2
            (le_mul_of_one_le_left hd2.le (by linarith [Real.exp_pos (-v)]))
      _ = (v - u) / (1 + Real.exp u) := by rw [mul_div_assoc, hfrac]; ring
  · have hdiff2 : 1 / (1 + Real.exp (-v)) - 1 / (1 + Real.exp (-u)) =
        (Real.exp v - Real.exp u) / ((1 + Real.exp v) * (1 + Real.exp u)) := by
      rw [hrew v, hrew u]; field_simp [hd3.ne', hd4.ne']; ring
    have hstep : Real.exp v - Real.exp u ≤ (v - u) * Real.exp v := by
      have hm := mul_le_mul_of_nonneg_right h1m (Real.exp_pos v).le
      have he : Real.exp (-(v - u)) * Real.exp v = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
      linarith
    calc 1 / (1 + Real.exp (-v)) - 1 / (1 + Real.exp (-u))
        ≤ ((v - u) * Real.exp v) / ((1 + Real.exp v) * (1 + Real.exp u)) := by
          rw [hdiff2]; exact div_le_div_of_nonneg_right hstep (mul_pos hd4 hd3).le
      _ ≤ ((v - u) * Real.exp v) / (1 + Real.exp v) :=
          div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr huv) (Real.exp_pos _).le) hd4
            (le_mul_of_one_le_right hd4.le (by linarith [Real.exp_pos u]))
      _ = (v - u) / (1 + Real.exp (-v)) := by rw [mul_div_assoc, ← hrew v]; ring

private lemma silu_nonneg_bounds {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    0 ≤ silu v - silu u ∧ silu v - silu u ≤ 2 * (v - u) := by
  obtain ⟨hs0, hs1, _⟩ := sigmoid_sub_bounds huv
  have hsig_pos : 0 < 1 / (1 + Real.exp (-v)) := by positivity
  have hsig_le : 1 / (1 + Real.exp (-v)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos (-v)])
  have hdecomp : silu v - silu u = (v - u) * (1 / (1 + Real.exp (-v))) +
      u * (1 / (1 + Real.exp (-v)) - 1 / (1 + Real.exp (-u))) := by unfold silu; ring
  have hu_div : u / (1 + Real.exp u) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.add_one_le_exp u])
  have h4 : u * (1 / (1 + Real.exp (-v)) - 1 / (1 + Real.exp (-u))) ≤ v - u :=
    (mul_le_mul_of_nonneg_left hs1 hu).trans
      ((by ring : u * ((v - u) / (1 + Real.exp u)) = (v - u) * (u / (1 + Real.exp u))) ▸
        (mul_le_mul_of_nonneg_left hu_div (sub_nonneg.mpr huv)).trans_eq (mul_one _))
  rw [hdecomp]; exact ⟨by nlinarith [mul_nonneg hu hs0], by nlinarith⟩

private lemma silu_nonpos_lip {u v : ℝ} (huv : u ≤ v) (hv : v ≤ 0) :
    |silu v - silu u| ≤ 2 * (v - u) := by
  obtain ⟨hs0, _, hs2⟩ := sigmoid_sub_bounds huv
  have hsig_pos : 0 < 1 / (1 + Real.exp (-u)) := by positivity
  have hsig_le : 1 / (1 + Real.exp (-u)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos (-u)])
  have hdecomp : silu v - silu u = (v - u) * (1 / (1 + Real.exp (-u))) +
      v * (1 / (1 + Real.exp (-v)) - 1 / (1 + Real.exp (-u))) := by unfold silu; ring
  have h1 : |(v - u) * (1 / (1 + Real.exp (-u)))| ≤ v - u := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr huv) hsig_pos.le)]; nlinarith
  have hmv_div : (-v) / (1 + Real.exp (-v)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Real.add_one_le_exp (-v)])
  have h2 : |v * (1 / (1 + Real.exp (-v)) - 1 / (1 + Real.exp (-u)))| ≤ v - u := by
    rw [show v * (1 / (1 + Real.exp (-v)) - 1 / (1 + Real.exp (-u))) =
        -((-v) * (1 / (1 + Real.exp (-v)) - 1 / (1 + Real.exp (-u)))) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hs0)]
    exact (mul_le_mul_of_nonneg_left hs2 (by linarith)).trans
      ((by ring : (-v) * ((v - u) / (1 + Real.exp (-v))) = (v - u) * ((-v) / (1 + Real.exp (-v)))) ▸
        (mul_le_mul_of_nonneg_left hmv_div (sub_nonneg.mpr huv)).trans_eq (mul_one _))
  rw [hdecomp]; exact (abs_add_le _ _).trans (by linarith)

/-- Global `2`-Lipschitz continuity of `silu` (proved without calculus). -/
theorem silu_lipschitz (u v : ℝ) : |silu u - silu v| ≤ 2 * |u - v| := by
  suffices hord : ∀ a b : ℝ, a ≤ b → |silu b - silu a| ≤ 2 * (b - a) by
    rcases le_total u v with huv | hvu
    · rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]; exact hord u v huv
    · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]; exact hord v u hvu
  intro a b hab
  rcases le_total 0 a with ha | ha
  · have h := silu_nonneg_bounds ha hab
    rw [abs_of_nonneg h.1]
    exact h.2
  · rcases le_total b 0 with hb | hb
    · exact silu_nonpos_lip hab hb
    · have h1 := silu_nonpos_lip ha le_rfl
      have h2 := silu_nonneg_bounds le_rfl hb
      rw [silu_zero, zero_sub] at h1; rw [silu_zero, sub_zero] at h2
      have htri : |silu b - silu a| ≤ |silu b| + |-silu a| := by
        simpa [sub_eq_add_neg] using abs_add_le (silu b) (-silu a)
      rw [abs_of_nonneg h2.1] at htri; linarith

/-- Uniform negative dip bound `-1/2 ≤ silu z` on `z ≤ 0` and quasi-monotonicity of `silu` with `ε_dip = 1/2`. -/
theorem silu_quasi_mono (u v : ℝ) (huv : u ≤ v) : silu u - (1 / 2 : ℝ) ≤ silu v := by
  have hneg_dip : ∀ z : ℝ, z ≤ 0 → -(1 / 2 : ℝ) ≤ silu z ∧ silu z ≤ 0 := fun z hz => by
    have hexp_sq : (1 + (-z) / 2) ^ 2 ≤ Real.exp (-z) := by
      have hsq := pow_le_pow_left₀ (by linarith)
        (by linarith [Real.add_one_le_exp ((-z) / 2)] :
          1 + (-z) / 2 ≤ Real.exp ((-z) / 2)) 2
      have hexp_eq : Real.exp ((-z) / 2) ^ 2 = Real.exp (-z) := by rw [sq, ← Real.exp_add]; congr 1; ring
      rwa [hexp_eq] at hsq
    have h2t : 2 * (-z) ≤ 1 + Real.exp (-z) := by nlinarith [sq_nonneg ((-z) / 2 - 1)]
    unfold silu
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith), div_nonpos_of_nonpos_of_nonneg hz (by positivity)⟩
  rcases le_total 0 u with hu | hu
  · linarith [(silu_nonneg_bounds hu huv).1]
  · rcases le_total 0 v with hv | hv
    · have hv0 : 0 ≤ silu v := div_nonneg hv (by positivity)
      linarith [(hneg_dip u hu).2, hv0]
    · linarith [(hneg_dip u hu).2, (hneg_dip v hv).1]

/-- Concrete proof that `silu` violates global monotonicity (`-2 ≤ -1` yet `silu (-1) < silu (-2)`). -/
theorem silu_not_monotone :
    silu (-1) < silu (-2) ∧ ¬ (∀ u v : ℝ, u ≤ v → silu u ≤ silu v) := by
  have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hd1 : 0 < 1 + Real.exp 1 := by positivity
  have hd2 : 0 < 1 + Real.exp 2 := by positivity
  have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have hlt : silu (-1) < silu (-2) := by
    rw [show silu (-1) = -1 / (1 + Real.exp 1) by unfold silu; norm_num,
      show silu (-2) = -2 / (1 + Real.exp 2) by unfold silu; norm_num]
    rw [← sub_pos]
    have hrew : -2 / (1 + Real.exp 2) - -1 / (1 + Real.exp 1) =
        (Real.exp 1 ^ 2 - 2 * Real.exp 1 - 1) / ((1 + Real.exp 1) * (1 + Real.exp 2)) := by
      rw [he2]; field_simp [hd1.ne', (by positivity : 1 + Real.exp 1 ^ 2 ≠ 0)]; ring
    rw [hrew]; exact div_pos (by nlinarith) (mul_pos hd1 hd2)
  exact ⟨hlt, fun hmono => by linarith [hmono (-2) (-1) (by norm_num)]⟩

lemma div_one_add_exp_le_two_exp_neg_half {t : ℝ} (ht : 0 ≤ t) :
    t / (1 + Real.exp t) ≤ 2 * Real.exp (-t / 2) := by
  have h1 : t / (1 + Real.exp t) ≤ t * Real.exp (-t) := by
    simpa [div_eq_mul_inv, Real.exp_neg] using div_le_div_of_nonneg_left ht (Real.exp_pos t) (by linarith)
  have h2 : t ≤ 2 * Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-t)).le).trans_eq ?_)
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Two-sided exponential tail localization `|jetK silu 1 2 z| ≤ 8 exp(-(|z| - 2) / 2)` for `|z| ≥ 2`. -/
theorem abs_jetK_silu_one_le_tail {z : ℝ} (hz : 2 ≤ |z|) :
    |jetK silu 1 2 z| ≤ 8 * Real.exp (-(|z| - 2) / 2) := by
  rw [show jetK silu 1 2 z = silu (z + 2) - 2 * silu (z + 1) + silu z by simp only [jetK]; ring_nf]
  rcases le_abs.mp hz with hpos | hneg
  · rw [abs_of_nonneg (by linarith : 0 ≤ z),
      show silu (z + 2) - 2 * silu (z + 1) + silu z =
        (silu (z + 2) - (z + 2)) - 2 * (silu (z + 1) - (z + 1)) + (silu z - z) by ring]
    have hrem : ∀ u : ℝ, z ≤ u → 0 ≤ -(silu u - u) ∧ -(silu u - u) ≤ 2 * Real.exp (-(z - 2) / 2) := fun u hu => by
      rw [silu_sub_id, neg_div, neg_neg]
      exact ⟨div_nonneg (by linarith) (by positivity), (div_one_add_exp_le_two_exp_neg_half (by linarith)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))⟩
    have h0 := hrem z le_rfl
    have h1 := hrem (z + 1) (by linarith)
    have h2 := hrem (z + 2) (by linarith)
    rw [abs_le]; constructor <;> linarith
  · rw [abs_of_nonpos (by linarith : z ≤ 0)]
    have hneg_bd : ∀ u : ℝ, u ≤ z + 2 → 0 ≤ -silu u ∧ -silu u ≤ 2 * Real.exp (-(-z - 2) / 2) := fun u hu => by
      rw [show -silu u = (-u) / (1 + Real.exp (-u)) by unfold silu; ring]
      exact ⟨div_nonneg (by linarith) (by positivity), (div_one_add_exp_le_two_exp_neg_half (by linarith)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))⟩
    have h0 := hneg_bd z (by linarith)
    have h1 := hneg_bd (z + 1) (by linarith)
    have h2 := hneg_bd (z + 2) le_rfl
    rw [abs_le]; constructor <;> linarith

/-- Exact algebraic 2-jet evaluations of `silu` at `z = -1` (centered at `0`) and `z = 0`. -/
theorem silu_jetK_two_exact_values :
    jetK silu 1 2 (-1) = (Real.exp 1 - 1) / (Real.exp 1 + 1) ∧
      jet2 silu 1 0 = (Real.exp 1 - 1) / (Real.exp 1 + 1) ∧
      jetK silu 1 2 0 =
        2 * Real.exp 1 * (Real.exp 1 - 1) / ((Real.exp 1 ^ 2 + 1) * (Real.exp 1 + 1)) := by
  have hinv1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have hinv2 : Real.exp 1 ^ 2 * Real.exp (-2) = 1 := by rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
  have hs1 : silu 1 = Real.exp 1 / (Real.exp 1 + 1) := by
    unfold silu; field_simp [(by positivity : 1 + Real.exp (-1) ≠ 0), (by positivity : Real.exp 1 + 1 ≠ 0)]
    linear_combination -hinv1
  have hsm1 : silu (-1) = -1 / (Real.exp 1 + 1) := by unfold silu; norm_num; ring
  have hs2 : silu 2 = 2 * Real.exp 1 ^ 2 / (Real.exp 1 ^ 2 + 1) := by
    unfold silu; field_simp [(by positivity : 1 + Real.exp (-2) ≠ 0), (by positivity : Real.exp 1 ^ 2 + 1 ≠ 0)]
    linear_combination -hinv2
  have hm1 : jetK silu 1 2 (-1) = (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
    rw [show jetK silu 1 2 (-1) = silu 1 - 2 * silu 0 + silu (-1) by simp only [jetK]; norm_num; ring,
      silu_zero, hs1, hsm1]; ring
  have hcent : jet2 silu 1 0 = (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
    rw [← hm1, jetK_two_eq_jet2_shifted]; norm_num
  have h0 : jetK silu 1 2 0 =
      2 * Real.exp 1 * (Real.exp 1 - 1) / ((Real.exp 1 ^ 2 + 1) * (Real.exp 1 + 1)) := by
    rw [show jetK silu 1 2 0 = silu 2 - 2 * silu 1 + silu 0 by simp only [jetK]; norm_num; ring,
      silu_zero, hs2, hs1]
    field_simp [(by positivity : Real.exp 1 + 1 ≠ 0), (by positivity : Real.exp 1 ^ 2 + 1 ≠ 0)]; ring
  exact ⟨hm1, hcent, h0⟩

/-- Concrete `QuasiMonotoneJetMotherWavelet` witness for `silu` (`k_star = 2`, `h = 1`, `L_σ = 2`,
`ε_dip = 1/2`, `S_active = {-1, 0}`, exponential tail envelope `8 * exp(-(r - 2) / 2)`). -/
def siluQuasiMonotoneWavelet : QuasiMonotoneJetMotherWavelet where
  σ := silu; k_star := 2; hk_ge_two := le_rfl; h := 1; hh_pos := zero_lt_one
  L_σ := 2; hL_pos := (by norm_num); ε_dip := 1 / 2; hε_dip_nonneg := (by norm_num)
  hσ_quasi_mono := silu_quasi_mono; hσ_lip := silu_lipschitz
  κ_wave := 2 * Real.exp 1 * (Real.exp 1 - 1) / ((Real.exp 1 ^ 2 + 1) * (Real.exp 1 + 1))
  hκ_pos := by
    have hsub : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
    positivity
  Z_tail := 2; hZ_tail_nonneg := (by norm_num); S_active := {-1, 0}
  hS_active_nonempty := ⟨0, Set.mem_insert_of_mem (-1) (Set.mem_singleton 0)⟩
  φ_tail := fun r => 8 * Real.exp (-(r - 2) / 2); hφ_nonneg := fun _ => by positivity
  hφ_anti := fun _ _ _ hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  hactive_floor := fun z hz => by
    have hsub : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
    obtain ⟨hm1, _, h0⟩ := silu_jetK_two_exact_values
    rcases Set.mem_insert_iff.mp hz with rfl | hz0
    · rw [hm1, abs_of_pos (div_pos hsub (by positivity))]
      have hdiv : 2 * Real.exp 1 / (Real.exp 1 ^ 2 + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (Real.exp 1 - 1)])
      rw [show 2 * Real.exp 1 * (Real.exp 1 - 1) / ((Real.exp 1 ^ 2 + 1) * (Real.exp 1 + 1)) =
          (2 * Real.exp 1 / (Real.exp 1 ^ 2 + 1)) * ((Real.exp 1 - 1) / (Real.exp 1 + 1)) by
        field_simp]
      exact mul_le_of_le_one_left (div_nonneg hsub.le (by positivity)) hdiv
    · rw [Set.mem_singleton_iff.mp hz0, h0, abs_of_pos (by positivity)]
  htail_localized := fun _ hz => abs_jetK_silu_one_le_tail hz

/-- **Main Separation & Witness Theorem (`silu_is_quasiMonotoneJetMotherWavelet`)**:
`silu` fails global monotonicity (`silu (-1) < silu (-2)`), yet `siluQuasiMonotoneWavelet`
establishes `QuasiMonotoneJetMotherWavelet` with `k_star = 2`, `h = 1`, `L_σ = 2`, `ε_dip = 1/2`,
`0 ∈ S_active`, `-1 ∈ S_active`, exact positive `κ_wave > 0`, and vanishing exponential tail. -/
theorem silu_is_quasiMonotoneJetMotherWavelet :
    siluQuasiMonotoneWavelet.σ = silu ∧
      siluQuasiMonotoneWavelet.k_star = 2 ∧
      siluQuasiMonotoneWavelet.h = 1 ∧
      siluQuasiMonotoneWavelet.L_σ = 2 ∧
      siluQuasiMonotoneWavelet.ε_dip = 1 / 2 ∧
      (0 : ℝ) ∈ siluQuasiMonotoneWavelet.S_active ∧
      (-1 : ℝ) ∈ siluQuasiMonotoneWavelet.S_active ∧
      0 < siluQuasiMonotoneWavelet.κ_wave ∧
      jet2 silu 1 0 = (Real.exp 1 - 1) / (Real.exp 1 + 1) ∧
      silu (-1) < silu (-2) ∧
      ¬ (∀ u v : ℝ, u ≤ v → silu u ≤ silu v) :=
  ⟨rfl, rfl, rfl, rfl, rfl,
    Set.mem_insert_of_mem (-1 : ℝ) (Set.mem_singleton (0 : ℝ)),
    Set.mem_insert (-1 : ℝ) {(0 : ℝ)},
    siluQuasiMonotoneWavelet.hκ_pos,
    silu_jetK_two_exact_values.2.1,
    silu_not_monotone.1,
    silu_not_monotone.2⟩

end
end Paper.Chapters.Ch07_MotherWavelets.QuasiMonotoneWavelet
