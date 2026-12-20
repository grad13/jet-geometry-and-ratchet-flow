module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Chapters.Ch07_MotherWavelets.QuasiMonotoneWavelet
public import Paper.Chapters.Ch07_MotherWavelets.QuasiMonotoneSecantBridge
public import Paper.Chapters.Ch07_MotherWavelets.GeluMishActivations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# `Paper.Chapters.Ch07_MotherWavelets.GeluMishScaleThreeWitness` — Scale-`3` Order-`3` Witnesses

Elementary, limit-free, calculus-free `h = 3`, `k_star = 3` witnesses for `silu`, `mish`, and
`geluTanh` as `QuasiMonotoneJetMotherWavelet` instances satisfying the strict scale-normalized
slope-dip ignition gap `0 ≤ W.ε_dip / W.h < w_min` (`w_min = W.κ_wave / (2 ^ W.k_star * W.h)`),
`HasSlopeDip σ 3 (W.ε_dip / 3)`, and strictly positive signed secant floors on the active ball:
- `silu`: `ε_dip = 29/100`, `ε_dip / 3 = 29/300 < 1/10 = w_min` (`κ_wave = 12/5`, margin `1/300`).
- `mish`: `ε_dip = 8/25`, `ε_dip / 3 = 8/75 < 7/60 = w_min` (`κ_wave = 14/5`, margin `1/100`).
- `geluTanh`: `ε_dip = 21/100`, `ε_dip / 3 = 7/100 < 29/240 = w_min` (`κ_wave = 29/10`, margin `61/1200`).
-/

@[expose] public section
namespace Paper.Chapters.Ch07_MotherWavelets.GeluMishScaleThreeWitness

open scoped BigOperators
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Chapters.Ch07_MotherWavelets.QuasiMonotoneWavelet
open Paper.Chapters.Ch07_MotherWavelets.QuasiMonotoneSecantBridge
open Paper.Chapters.Ch07_MotherWavelets.GeluMishActivations

noncomputable section
set_option autoImplicit false

/-! ## Section 1: Shared Scale-`3` Helpers & Generic Ignition Bridge -/

private lemma taylor3_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 4
  have hval : ∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma exp_pow_gt {n : ℕ} (hn : n ≠ 0) {B : ℝ} (hB : B < (2718 / 1000 : ℝ) ^ n) :
    B < Real.exp (n : ℝ) := by
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := pow_lt_pow_left₀ he (by norm_num : (0 : ℝ) ≤ 2718 / 1000) hn
  rw [← Real.exp_nat_mul, mul_one] at hp
  linarith

private lemma jetK_scale3_eq (σ : ℝ → ℝ) (z : ℝ) :
    jetK σ 3 3 z = σ (z + 9) - 3 * σ (z + 6) + 3 * σ (z + 3) - σ z := by
  simp only [jetK]
  ring_nf

private lemma jetK_scale3_tail_of_exp {σ : ℝ → ℝ} {z : ℝ} (hz : 9 ≤ |z|)
    (hpos : ∀ u : ℝ, 0 ≤ u → 0 ≤ -(σ u - u) ∧ -(σ u - u) ≤ 2 * Real.exp (-u / 2))
    (hneg : ∀ u : ℝ, u ≤ 0 → 0 ≤ -σ u ∧ -σ u ≤ 2 * Real.exp (u / 2)) :
    |jetK σ 3 3 z| ≤ 8 * Real.exp (-(|z| - 9) / 2) := by
  rcases le_abs.mp hz with hp | hn
  · rw [abs_of_nonneg (by linarith : 0 ≤ z), jetK_scale3_eq,
      show σ (z + 9) - 3 * σ (z + 6) + 3 * σ (z + 3) - σ z =
        -(-(σ (z + 9) - (z + 9))) + 3 * (-(σ (z + 6) - (z + 6))) -
          3 * (-(σ (z + 3) - (z + 3))) + (-(σ z - z)) by ring]
    have hb : ∀ u : ℝ, z ≤ u → 0 ≤ -(σ u - u) ∧ -(σ u - u) ≤ 2 * Real.exp (-(z - 9) / 2) :=
      fun u hu => ⟨(hpos u (by linarith)).1, (hpos u (by linarith)).2.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))⟩
    have h0 := hb z le_rfl
    have h1 := hb (z + 3) (by linarith)
    have h2 := hb (z + 6) (by linarith)
    have h3 := hb (z + 9) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_of_nonpos (by linarith : z ≤ 0), jetK_scale3_eq,
      show σ (z + 9) - 3 * σ (z + 6) + 3 * σ (z + 3) - σ z =
        -(-σ (z + 9)) + 3 * (-σ (z + 6)) - 3 * (-σ (z + 3)) + (-σ z) by ring]
    have hb : ∀ u : ℝ, u ≤ z + 9 → 0 ≤ -σ u ∧ -σ u ≤ 2 * Real.exp (-(-z - 9) / 2) :=
      fun u hu => ⟨(hneg u (by linarith)).1, (hneg u (by linarith)).2.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))⟩
    have h0 := hb z (by linarith)
    have h1 := hb (z + 3) (by linarith)
    have h2 := hb (z + 6) (by linarith)
    have h3 := hb (z + 9) le_rfl
    rw [abs_le]
    constructor <;> linarith

private lemma quasi_mono_and_slope_dip_three {σ : ℝ → ℝ} {ε : ℝ}
    (hpos_mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → 0 ≤ σ b - σ a)
    (hnn : ∀ z : ℝ, 0 ≤ z → 0 ≤ σ z) (hneg_bd : ∀ z : ℝ, z ≤ 0 → -ε ≤ σ z ∧ σ z ≤ 0) :
    (∀ u v : ℝ, u ≤ v → σ u - ε ≤ σ v) ∧ HasSlopeDip σ 3 (ε / 3) := by
  have hε : 0 ≤ ε := by linarith [(hneg_bd 0 le_rfl).1, (hneg_bd 0 le_rfl).2]
  have hlb : ∀ u : ℝ, -ε ≤ σ u := fun u => by
    rcases le_total 0 u with hu | hu
    · linarith [hnn u hu, hε]
    · exact (hneg_bd u hu).1
  have hqm : ∀ u v : ℝ, u ≤ v → σ u - ε ≤ σ v := fun u v huv => by
    rcases le_total 0 u with hu | hu
    · linarith [hpos_mono u v hu huv, hε]
    · linarith [(hneg_bd u hu).2, hlb v]
  exact ⟨hqm, fun z => by linarith [hqm z (z + 3) (by norm_num)]⟩

/-- Shared scale-`3`, order-`3` `QuasiMonotoneJetMotherWavelet` constructor
(`h = 3`, `k_star = 3`, `Z_tail = 9`, `S_active = {-3}`, tail envelope `8 * exp(-(r - 9) / 2)`). -/
def mkScaleThreeWavelet (σ : ℝ → ℝ) (L κ ε : ℝ) (hL : 0 < L) (hκ : 0 < κ) (hε : 0 ≤ ε)
    (hQM : ∀ u v : ℝ, u ≤ v → σ u - ε ≤ σ v) (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L * |u - v|)
    (hAct : κ ≤ |jetK σ 3 3 (-3)|)
    (hTail : ∀ z : ℝ, 9 ≤ |z| → |jetK σ 3 3 z| ≤ 8 * Real.exp (-(|z| - 9) / 2)) :
    QuasiMonotoneJetMotherWavelet where
  σ := σ; k_star := 3; hk_ge_two := (by omega); h := 3; hh_pos := (by norm_num)
  L_σ := L; hL_pos := hL; ε_dip := ε; hε_dip_nonneg := hε
  hσ_quasi_mono := hQM; hσ_lip := hLip; κ_wave := κ; hκ_pos := hκ
  Z_tail := 9; hZ_tail_nonneg := (by norm_num); S_active := {-3}
  hS_active_nonempty := ⟨-3, Set.mem_singleton (-3)⟩
  φ_tail := fun r => 8 * Real.exp (-(r - 9) / 2); hφ_nonneg := fun _ => by positivity
  hφ_anti := fun _ _ _ hab => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  hactive_floor := fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hAct
  htail_localized := hTail

/-- Generic scale-`3` ignition bridge: whenever `W.ε_dip / W.h < w_min`, `W` satisfies
`HasSlopeDip W.σ 3 (W.ε_dip / 3)`, positive active-span gap, strictly positive signed
`symSecant W.σ 3 z` on `|z - z_2| ≤ r_act`, and the half-scale floor from
`quasiMonotone_active_window_secant_bridge`. -/
theorem scaleThree_quasi_monotone_ignition_bridge
    (W : QuasiMonotoneJetMotherWavelet) (hh : W.h = 3) (hk : W.k_star = 3)
    {z_star : ℝ} (hz : z_star ∈ W.S_active)
    (hlt : W.ε_dip / W.h < W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)) :
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    HasSlopeDip W.σ 3 (W.ε_dip / 3) ∧ 0 ≤ W.ε_dip / W.h ∧ W.ε_dip / W.h < w_min ∧
      0 < w_min - W.ε_dip / W.h ∧ 0 < W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) - 2 * W.ε_dip ∧
      ∃ r ≤ 1,
        let z_2 : ℝ := z_star + ((r : ℝ) + 1) * 3
        (∀ z : ℝ, |z - z_2| ≤ r_act →
          w_min - W.ε_dip / W.h ≤ symSecant W.σ 3 z ∧ 0 < symSecant W.σ 3 z) ∧
        (∃ z_half : ℝ, ∀ z : ℝ, |z - z_half| ≤ r_act / 2 → w_min ≤ |symSecant W.σ (3 / 2) z|) := by
  intro w_min r_act
  have hdip : HasSlopeDip W.σ 3 (W.ε_dip / 3) := fun z => by
    linarith [W.hσ_quasi_mono z (z + 3) (by norm_num)]
  have hε_nn : 0 ≤ W.ε_dip / W.h := div_nonneg W.hε_dip_nonneg W.hh_pos.le
  have hmargin : 0 < w_min - W.ε_dip / W.h := sub_pos.mpr hlt
  have hgap_pos : 0 < W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) - 2 * W.ε_dip := by
    have hlt' : W.ε_dip / 3 < W.κ_wave / 24 := by
      rw [hh, hk] at hlt
      norm_num at hlt
      exact hlt
    have hκ := W.hκ_pos
    rw [hk]
    norm_num
    linarith
  obtain ⟨_, _, r, hr, _, _, _, hball⟩ := quasiMonotone_active_ball_secant_floor W hz
  obtain ⟨_, _, z_half, hhalf⟩ := quasiMonotone_active_window_secant_bridge W hz
  refine ⟨hdip, hε_nn, hlt, hmargin, hgap_pos, r, by simpa [hk] using hr, ?_, ?_⟩
  · intro z hzb
    have hs := hball z (by rw [hh]; exact hzb)
    have hpos : 0 < symSecant W.σ W.h z := hmargin.trans_le hs
    exact ⟨by dsimp only [w_min]; rw [hh]; rwa [hh] at hs, by rwa [hh] at hpos⟩
  · refine ⟨z_half, fun z hzb => ?_⟩
    have hs := hhalf z hzb
    dsimp only [w_min]
    rw [hh]
    rwa [hh] at hs

/-! ## Section 2: SiLU (`silu`) — Scale-`3` Ignition Witness (`ε_dip = 29/100`, `κ_3 = 12/5`) -/

private lemma silu_neg_le_29_div_100 {t : ℝ} (ht : 0 ≤ t) : t / (1 + Real.exp t) ≤ 29 / 100 := by
  rw [div_le_iff₀ (by positivity)]
  have hexp := taylor3_le_exp ht
  have hid : 29 * (2 + t + t ^ 2 / 2 + t ^ 3 / 6) - 100 * t =
      (29 * t * (t - 10 / 7) ^ 2 + (1182 / 7) * (t - 10 / 7) ^ 2 +
        (t - 67 / 49) ^ 2 + 3659 / 2401) / 6 := by ring
  have hnn : 0 ≤ 29 * t * (t - 10 / 7) ^ 2 + (1182 / 7) * (t - 10 / 7) ^ 2 +
      (t - 67 / 49) ^ 2 + 3659 / 2401 := by positivity
  linarith

lemma silu_qm_and_dip :
    (∀ u v : ℝ, u ≤ v → silu u - (29 / 100 : ℝ) ≤ silu v) ∧ HasSlopeDip silu 3 (29 / 300) := by
  have h := quasi_mono_and_slope_dip_three (σ := silu) (ε := 29 / 100)
    (fun a b ha hab => by
      rw [show silu b - silu a = (b - a) * sig b + a * (sig b - sig a) by unfold silu sig; ring]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sig_pos b).le)
        (mul_nonneg ha (sub_nonneg.mpr (sig_mono hab))))
    (fun z hz => div_nonneg hz (by positivity))
    (fun z hz => by
      have hb := silu_neg_le_29_div_100 (show 0 ≤ -z by linarith)
      have hrew : silu z = -((-z) / (1 + Real.exp (-z))) := by unfold silu; ring
      exact ⟨by linarith, div_nonpos_of_nonpos_of_nonneg hz (by positivity)⟩)
  rw [show (29 / 100 : ℝ) / 3 = 29 / 300 by norm_num] at h
  exact h

/-- Tight scale-`3` slope-dip bound `HasSlopeDip silu 3 (29 / 300)`. -/
theorem silu_scale_three_slope_dip : HasSlopeDip silu 3 (29 / 300) := silu_qm_and_dip.2

/-- Two-sided exponential tail decay `|jetK silu 3 3 z| ≤ 8 * exp(-(|z| - 9) / 2)` for `|z| ≥ 9`. -/
theorem abs_jetK_silu_scale_three_le_tail {z : ℝ} (hz : 9 ≤ |z|) :
    |jetK silu 3 3 z| ≤ 8 * Real.exp (-(|z| - 9) / 2) :=
  jetK_scale3_tail_of_exp hz
    (fun u hu => by
      rw [show -(silu u - u) = u / (1 + Real.exp u) by
        unfold silu
        rw [show u / (1 + Real.exp (-u)) = u * (1 / (1 + Real.exp (-u))) by ring,
          one_div_one_add_exp_neg_eq]
        ring]
      exact ⟨div_nonneg hu (by positivity), div_one_add_exp_le_two_exp_neg_half hu⟩)
    (fun u hu => by
      have hnn : 0 ≤ -u := by linarith
      rw [show -silu u = (-u) / (1 + Real.exp (-u)) by unfold silu; ring]
      exact ⟨div_nonneg hnn (by positivity),
        by simpa [neg_neg] using div_one_add_exp_le_two_exp_neg_half hnn⟩)

/-- Concrete scale-`3` 3-jet lower bound `12 / 5 ≤ |jetK silu 3 3 (-3)|`. -/
theorem silu_jetK_scale_three_lower : (12 / 5 : ℝ) ≤ |jetK silu 3 3 (-3)| := by
  have hs0 : silu 0 = 0 := by unfold silu; norm_num
  have hs6 : silu 6 ≤ 6 := by
    unfold silu
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [Real.exp_pos (-6)])
  have hs3 : silu 3 = 3 - 3 / (1 + Real.exp 3) := by
    unfold silu
    rw [show (3 : ℝ) / (1 + Real.exp (-3)) = 3 * (1 / (1 + Real.exp (-3))) by ring,
      one_div_one_add_exp_neg_eq]
    ring
  have hsm3 : silu (-3) = -3 / (1 + Real.exp 3) := by unfold silu; norm_num
  have he3 : (20 : ℝ) < Real.exp 3 := by
    simpa using exp_pow_gt (n := 3) (by decide) (B := 20) (by norm_num)
  have hfrac : 12 / (1 + Real.exp 3) ≤ 12 / 21 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  rw [jetK_scale3_eq]
  norm_num [hs0]
  rw [hs3, hsm3, ← abs_neg]
  have halg : -(silu 6 - 3 * (3 - 3 / (1 + Real.exp 3)) - -3 / (1 + Real.exp 3)) =
      9 - silu 6 - 12 / (1 + Real.exp 3) := by ring
  exact (show (12 / 5 : ℝ) ≤ -(silu 6 - 3 * (3 - 3 / (1 + Real.exp 3)) - -3 / (1 + Real.exp 3))
    by linarith [halg, hs6, hfrac]).trans (le_abs_self _)

/-- Concrete scale-`3`, order-`3` `QuasiMonotoneJetMotherWavelet` witness for `silu`. -/
def siluScaleThreeWavelet : QuasiMonotoneJetMotherWavelet :=
  mkScaleThreeWavelet silu 2 (12 / 5) (29 / 100) (by norm_num) (by norm_num) (by norm_num)
    silu_qm_and_dip.1 silu_lipschitz silu_jetK_scale_three_lower
    (fun _ hz => abs_jetK_silu_scale_three_le_tail hz)

/-- **SiLU Scale-`3` Ignition Witness**: `ε_dip / h = 29/300 < 1/10 = w_min` (margin `1/300`). -/
theorem silu_scale_three_quasi_monotone_ignition_witness :
    let W := siluScaleThreeWavelet
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    W.σ = silu ∧ W.k_star = 3 ∧ W.h = 3 ∧ W.L_σ = 2 ∧ W.ε_dip = 29 / 100 ∧ W.κ_wave = 12 / 5 ∧
      w_min = 1 / 10 ∧ (-3 : ℝ) ∈ W.S_active ∧ HasSlopeDip silu 3 (29 / 300) ∧
      0 ≤ W.ε_dip / W.h ∧ W.ε_dip / W.h < w_min ∧ w_min - W.ε_dip / W.h = 1 / 300 ∧
      0 < W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) - 2 * W.ε_dip ∧
      (∃ r ≤ 1,
        let z_2 : ℝ := -3 + ((r : ℝ) + 1) * 3
        (∀ z : ℝ, |z - z_2| ≤ r_act →
          w_min - W.ε_dip / W.h ≤ symSecant silu 3 z ∧ 0 < symSecant silu 3 z) ∧
        (∃ z_half : ℝ, ∀ z : ℝ, |z - z_half| ≤ r_act / 2 → w_min ≤ |symSecant silu (3 / 2) z|)) ∧
      silu (-1) < silu (-2) ∧ ¬ (∀ u v : ℝ, u ≤ v → silu u ≤ silu v) := by
  intro W w_min r_act
  have hlt : W.ε_dip / W.h < W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h) := by
    change (29 / 100 : ℝ) / 3 < (12 / 5 : ℝ) / ((2 : ℝ) ^ 3 * 3)
    norm_num
  obtain ⟨_, hε_nn, hε_lt, _, hgap, hact⟩ :=
    scaleThree_quasi_monotone_ignition_bridge W rfl rfl (Set.mem_singleton (-3 : ℝ)) hlt
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, Set.mem_singleton (-3 : ℝ), silu_scale_three_slope_dip,
    hε_nn, hε_lt, ?_, hgap, hact, silu_not_monotone.1, silu_not_monotone.2⟩
  · change (12 / 5 : ℝ) / ((2 : ℝ) ^ 3 * 3) = 1 / 10
    norm_num
  · change (12 / 5 : ℝ) / ((2 : ℝ) ^ 3 * 3) - (29 / 100 : ℝ) / 3 = 1 / 300
    norm_num

/-! ## Section 3: Mish (`mish`) — Scale-`3` Ignition Witness (`ε_dip = 8/25`, `κ_3 = 14/5`) -/

private lemma mish_neg_le_8_div_25 {t : ℝ} (ht : 0 ≤ t) :
    t * (1 + 2 * Real.exp t) / (1 + 2 * Real.exp t + 2 * Real.exp t ^ 2) ≤ 8 / 25 := by
  set u := Real.exp t
  set q := 1 + t + t ^ 2 / 2 + t ^ 3 / 6
  have hqu : q ≤ u := taylor3_le_exp ht
  rw [div_le_iff₀ (by positivity : 0 < 1 + 2 * u + 2 * u ^ 2)]
  have hderiv : 0 ≤ 16 * (1 + u + q) - 50 * t := by
    have h1 : 16 * (1 + 2 * q) - 50 * t = 16 * (t - 9 / 16) ^ 2 + (16 / 3) * t ^ 3 + 687 / 16 := by
      dsimp [q]
      ring
    linarith [show 0 ≤ 16 * (t - 9 / 16) ^ 2 + (16 / 3) * t ^ 3 + 687 / 16 by positivity]
  have hstep : 8 * (1 + 2 * q + 2 * q ^ 2) - 25 * t * (1 + 2 * q) ≤
      8 * (1 + 2 * u + 2 * u ^ 2) - 25 * t * (1 + 2 * u) := by
    have hfac : (8 * (1 + 2 * u + 2 * u ^ 2) - 25 * t * (1 + 2 * u)) -
        (8 * (1 + 2 * q + 2 * q ^ 2) - 25 * t * (1 + 2 * q)) =
        (u - q) * (16 * (1 + u + q) - 50 * t) := by ring
    nlinarith
  have hpoly : 0 ≤ 8 * (1 + 2 * q + 2 * q ^ 2) - 25 * t * (1 + 2 * q) := by
    have hid : 18 * (8 * (1 + 2 * q + 2 * q ^ 2) - 25 * t * (1 + 2 * q)) =
        (t - 4 / 3) ^ 2 * (8 * t ^ 4 + (208 / 3) * t ^ 3 + (566 / 3) * t ^ 2 +
          (9770 / 27) * t + 2483 / 9) +
        (14065 / 81) * (t - 17 / 15) ^ 2 + 23683 / 3645 := by
      dsimp [q]
      ring
    linarith [show 0 ≤ (t - 4 / 3) ^ 2 * (8 * t ^ 4 + (208 / 3) * t ^ 3 + (566 / 3) * t ^ 2 +
        (9770 / 27) * t + 2483 / 9) + (14065 / 81) * (t - 17 / 15) ^ 2 + 23683 / 3645 by positivity]
  linarith

lemma mish_qm_and_dip :
    (∀ u v : ℝ, u ≤ v → mish u - (8 / 25 : ℝ) ≤ mish v) ∧ HasSlopeDip mish 3 (8 / 75) := by
  have h := quasi_mono_and_slope_dip_three (σ := mish) (ε := 8 / 25)
    (fun _ _ ha hab => mish_pos_mono ha hab)
    (fun z hz => by rw [mish_eq_mul_w]; exact mul_nonneg hz (mishW_bounds z).1.le)
    (fun z hz => by
      have hm := mish_neg_eq (-z)
      rw [neg_neg] at hm
      have hrew : mish z = -((-z) * (1 + 2 * Real.exp (-z)) /
          (1 + 2 * Real.exp (-z) + 2 * Real.exp (-z) ^ 2)) := by rw [hm]; ring
      have hb := mish_neg_le_8_div_25 (show 0 ≤ -z by linarith)
      exact ⟨by linarith,
        by rw [mish_eq_mul_w]; exact mul_nonpos_of_nonpos_of_nonneg hz (mishW_bounds z).1.le⟩)
  rw [show (8 / 25 : ℝ) / 3 = 8 / 75 by norm_num] at h
  exact h

/-- Tight scale-`3` slope-dip bound `HasSlopeDip mish 3 (8 / 75)`. -/
theorem mish_scale_three_slope_dip : HasSlopeDip mish 3 (8 / 75) := mish_qm_and_dip.2

/-- Two-sided exponential tail decay `|jetK mish 3 3 z| ≤ 8 * exp(-(|z| - 9) / 2)` for `|z| ≥ 9`. -/
theorem abs_jetK_mish_scale_three_le_tail {z : ℝ} (hz : 9 ≤ |z|) :
    |jetK mish 3 3 z| ≤ 8 * Real.exp (-(|z| - 9) / 2) :=
  jetK_scale3_tail_of_exp hz
    (fun u hu => by
      rw [show -(mish u - u) = 2 * u / (Real.exp u ^ 2 + 2 * Real.exp u + 2) by
        rw [mish_eq_exp_rat]
        field_simp [(by positivity : Real.exp u ^ 2 + 2 * Real.exp u + 2 ≠ 0)]
        ring]
      have h1 : 2 * u / (Real.exp u ^ 2 + 2 * Real.exp u + 2) ≤ u / (1 + Real.exp u) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (Real.exp u), Real.exp_pos u]
      exact ⟨by positivity, h1.trans (div_one_add_exp_le_two_exp_neg_half hu)⟩)
    (fun u hu => by
      rw [mish_eq_mul_w, show -(u * mishW u) = (-u) * mishW u by ring]
      have hlin : -u ≤ 2 * Real.exp (-u / 2) := by linarith [Real.add_one_le_exp (-u / 2)]
      have h2 : (-u) * Real.exp u ≤ 2 * Real.exp (u / 2) :=
        (mul_le_mul_of_nonneg_right hlin (Real.exp_pos u).le).trans_eq
          (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
      exact ⟨mul_nonneg (by linarith) (mishW_bounds u).1.le,
        (mul_le_mul_of_nonneg_left (mishW_bounds u).2.2 (by linarith)).trans h2⟩)

/-- Concrete scale-`3` 3-jet lower bound `14 / 5 ≤ |jetK mish 3 3 (-3)|`. -/
theorem mish_jetK_scale_three_lower : (14 / 5 : ℝ) ≤ |jetK mish 3 3 (-3)| := by
  set u := Real.exp 3
  have hu : (20 : ℝ) < u := by
    simpa using exp_pow_gt (n := 3) (by decide) (B := 20) (by norm_num)
  have hm0 : mish 0 = 0 := by rw [mish_eq_mul_w, zero_mul]
  have hm6 : mish 6 ≤ 6 := by
    rw [mish_eq_exp_rat]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hm3 : (3 - 3 / 221 : ℝ) ≤ mish 3 := by
    have hsub : mish 3 = 3 - 6 / (u ^ 2 + 2 * u + 2) := by
      rw [mish_eq_exp_rat]
      field_simp [(by positivity : u ^ 2 + 2 * u + 2 ≠ 0)]
      ring
    have hfrac : 6 / (u ^ 2 + 2 * u + 2) ≤ 3 / 221 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hmm3 : -(123 / 841 : ℝ) ≤ mish (-3) := by
    rw [mish_neg_eq, le_div_iff₀ (by positivity)]
    nlinarith
  rw [jetK_scale3_eq]
  norm_num [hm0]
  rw [← abs_neg]
  exact (show (14 / 5 : ℝ) ≤ -(mish 6 - 3 * mish 3 - mish (-3)) by linarith).trans (le_abs_self _)

/-- Concrete scale-`3`, order-`3` `QuasiMonotoneJetMotherWavelet` witness for `mish`. -/
def mishScaleThreeWavelet : QuasiMonotoneJetMotherWavelet :=
  mkScaleThreeWavelet mish 2 (14 / 5) (8 / 25) (by norm_num) (by norm_num) (by norm_num)
    mish_qm_and_dip.1 mish_lipschitz mish_jetK_scale_three_lower
    (fun _ hz => abs_jetK_mish_scale_three_le_tail hz)

/-- **Mish Scale-`3` Ignition Witness**: `ε_dip / h = 8/75 < 7/60 = w_min` (margin `1/100`). -/
theorem mish_scale_three_quasi_monotone_ignition_witness :
    let W := mishScaleThreeWavelet
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    W.σ = mish ∧ W.k_star = 3 ∧ W.h = 3 ∧ W.L_σ = 2 ∧ W.ε_dip = 8 / 25 ∧ W.κ_wave = 14 / 5 ∧
      w_min = 7 / 60 ∧ (-3 : ℝ) ∈ W.S_active ∧ HasSlopeDip mish 3 (8 / 75) ∧
      0 ≤ W.ε_dip / W.h ∧ W.ε_dip / W.h < w_min ∧ w_min - W.ε_dip / W.h = 1 / 100 ∧
      0 < W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) - 2 * W.ε_dip ∧
      (∃ r ≤ 1,
        let z_2 : ℝ := -3 + ((r : ℝ) + 1) * 3
        (∀ z : ℝ, |z - z_2| ≤ r_act →
          w_min - W.ε_dip / W.h ≤ symSecant mish 3 z ∧ 0 < symSecant mish 3 z) ∧
        (∃ z_half : ℝ, ∀ z : ℝ, |z - z_half| ≤ r_act / 2 → w_min ≤ |symSecant mish (3 / 2) z|)) ∧
      mish (-1) < mish (-2) ∧ ¬ (∀ u v : ℝ, u ≤ v → mish u ≤ mish v) := by
  intro W w_min r_act
  have hlt : W.ε_dip / W.h < W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h) := by
    change (8 / 25 : ℝ) / 3 < (14 / 5 : ℝ) / ((2 : ℝ) ^ 3 * 3)
    norm_num
  obtain ⟨_, hε_nn, hε_lt, _, hgap, hact⟩ :=
    scaleThree_quasi_monotone_ignition_bridge W rfl rfl (Set.mem_singleton (-3 : ℝ)) hlt
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, Set.mem_singleton (-3 : ℝ), mish_scale_three_slope_dip,
    hε_nn, hε_lt, ?_, hgap, hact, mish_not_monotone.1, mish_not_monotone.2⟩
  · change (14 / 5 : ℝ) / ((2 : ℝ) ^ 3 * 3) = 7 / 60
    norm_num
  · change (14 / 5 : ℝ) / ((2 : ℝ) ^ 3 * 3) - (8 / 25 : ℝ) / 3 = 1 / 100
    norm_num

/-! ## Section 4: Tanh-GELU (`geluTanh`) — Scale-`3` Ignition Witness (`ε_dip = 21/100`, `κ_3 = 29/10`) -/

private lemma gelu_neg_le_21_div_100 {t : ℝ} (ht : 0 ≤ t) :
    t / (1 + Real.exp ((7 / 5 : ℝ) * t)) ≤ 21 / 100 := by
  rw [div_le_iff₀ (by positivity)]
  have hexp := taylor3_le_exp (by linarith : 0 ≤ (7 / 5 : ℝ) * t)
  have hid : 250 * (21 * (1 + (1 + (7 / 5 : ℝ) * t + ((7 / 5 : ℝ) * t) ^ 2 / 2 +
        ((7 / 5 : ℝ) * t) ^ 3 / 6)) - 100 * t) =
      2401 * t * (t - 1) ^ 2 + 9790 * (t - 1) ^ 2 + 157 * (t - 3 / 2) ^ 2 + 1427 / 4 := by ring
  linarith [show 0 ≤ 2401 * t * (t - 1) ^ 2 + 9790 * (t - 1) ^ 2 +
      157 * (t - 3 / 2) ^ 2 + 1427 / 4 by positivity]

lemma geluTanh_qm_and_dip :
    (∀ u v : ℝ, u ≤ v → geluTanh u - (21 / 100 : ℝ) ≤ geluTanh v) ∧ HasSlopeDip geluTanh 3 (7 / 100) := by
  have h := quasi_mono_and_slope_dip_three (σ := geluTanh) (ε := 21 / 100)
    (fun _ _ ha hab => geluTanh_pos_mono ha hab)
    (fun z hz => by rw [geluTanh_eq_sig]; exact div_nonneg hz (by positivity))
    (fun z hz => by
      have hnn : 0 ≤ -z := by linarith
      have hge : (7 / 5 : ℝ) * (-z) ≤ -(2 * geluArg z) := by
        have hlin := geluArg_ge_linear hnn
        rw [geluArg_neg] at hlin
        linarith
      have hbd := (div_le_div_of_nonneg_left hnn
        (by positivity : 0 < 1 + Real.exp ((7 / 5 : ℝ) * (-z)))
        (by linarith [Real.exp_le_exp.mpr hge] :
          1 + Real.exp ((7 / 5 : ℝ) * (-z)) ≤ 1 + Real.exp (-(2 * geluArg z)))).trans
        (gelu_neg_le_21_div_100 hnn)
      rw [geluTanh_eq_sig]
      have hneg_eq : z / (1 + Real.exp (-(2 * geluArg z))) =
          -((-z) / (1 + Real.exp (-(2 * geluArg z)))) := by ring
      exact ⟨by linarith, div_nonpos_of_nonpos_of_nonneg hz (by positivity)⟩)
  rw [show (21 / 100 : ℝ) / 3 = 7 / 100 by norm_num] at h
  exact h

/-- Tight scale-`3` slope-dip bound `HasSlopeDip geluTanh 3 (7 / 100)`. -/
theorem geluTanh_scale_three_slope_dip : HasSlopeDip geluTanh 3 (7 / 100) := geluTanh_qm_and_dip.2

/-- Two-sided exponential tail decay `|jetK geluTanh 3 3 z| ≤ 8 * exp(-(|z| - 9) / 2)` for `|z| ≥ 9`. -/
theorem abs_jetK_geluTanh_scale_three_le_tail {z : ℝ} (hz : 9 ≤ |z|) :
    |jetK geluTanh 3 3 z| ≤ 8 * Real.exp (-(|z| - 9) / 2) :=
  jetK_scale3_tail_of_exp hz
    (fun u hu => by
      rw [show -(geluTanh u - u) = u / (1 + Real.exp (2 * geluArg u)) by
        rw [geluTanh_eq_sig, show u / (1 + Real.exp (-(2 * geluArg u))) =
          u * (1 / (1 + Real.exp (-(2 * geluArg u)))) by ring, one_div_one_add_exp_neg_eq]
        ring]
      have hle := div_le_div_of_nonneg_left hu (by positivity : 0 < 1 + Real.exp u)
        (by linarith [Real.exp_le_exp.mpr (by linarith [geluArg_ge_linear hu] : u ≤ 2 * geluArg u)] :
          1 + Real.exp u ≤ 1 + Real.exp (2 * geluArg u))
      exact ⟨div_nonneg hu (by positivity), hle.trans (div_one_add_exp_le_two_exp_neg_half hu)⟩)
    (fun u hu => by
      have hnn : 0 ≤ -u := by linarith
      have hge : -u ≤ -(2 * geluArg u) := by
        have hlin := geluArg_ge_linear hnn
        rw [geluArg_neg] at hlin
        linarith
      rw [geluTanh_eq_sig, show -(u / (1 + Real.exp (-(2 * geluArg u)))) =
          (-u) / (1 + Real.exp (-(2 * geluArg u))) by ring]
      have hle := div_le_div_of_nonneg_left hnn (by positivity : 0 < 1 + Real.exp (-u))
        (by linarith [Real.exp_le_exp.mpr hge] :
          1 + Real.exp (-u) ≤ 1 + Real.exp (-(2 * geluArg u)))
      exact ⟨div_nonneg hnn (by positivity),
        hle.trans (by simpa [neg_neg] using div_one_add_exp_le_two_exp_neg_half hnn)⟩)

/-- Concrete scale-`3` 3-jet lower bound `29 / 10 ≤ |jetK geluTanh 3 3 (-3)|`. -/
theorem geluTanh_jetK_scale_three_lower : (29 / 10 : ℝ) ≤ |jetK geluTanh 3 3 (-3)| := by
  have hg0 : geluTanh 0 = 0 := by rw [geluTanh_eq_sig, zero_div]
  have hg6 : geluTanh 6 ≤ 6 := by
    rw [geluTanh_eq_sig]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [Real.exp_pos (-(2 * geluArg 6))])
  have hg3 : geluTanh 3 = 3 - 3 / (1 + Real.exp (2 * geluArg 3)) := by
    rw [geluTanh_eq_sig, show (3 : ℝ) / (1 + Real.exp (-(2 * geluArg 3))) =
      3 * (1 / (1 + Real.exp (-(2 * geluArg 3)))) by ring, one_div_one_add_exp_neg_eq]
    ring
  have hgm3 : geluTanh (-3) = -3 / (1 + Real.exp (2 * geluArg 3)) := by
    rw [geluTanh_eq_sig, geluArg_neg, show -(2 * -geluArg 3) = 2 * geluArg 3 by ring]
  have h5 : (5 : ℝ) ≤ 2 * geluArg 3 := by unfold geluArg; nlinarith [geluAlpha_bounds.1]
  have he5 : (148 : ℝ) < Real.exp 5 := by
    simpa using exp_pow_gt (n := 5) (by decide) (B := 148) (by norm_num)
  have he : (148 : ℝ) < Real.exp (2 * geluArg 3) := he5.trans_le (Real.exp_le_exp.mpr h5)
  have hfrac : 12 / (1 + Real.exp (2 * geluArg 3)) ≤ 12 / 149 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  rw [jetK_scale3_eq]
  norm_num [hg0]
  rw [hg3, hgm3, ← abs_neg]
  have halg : -(geluTanh 6 - 3 * (3 - 3 / (1 + Real.exp (2 * geluArg 3))) -
      -3 / (1 + Real.exp (2 * geluArg 3))) =
      9 - geluTanh 6 - 12 / (1 + Real.exp (2 * geluArg 3)) := by ring
  exact (show (29 / 10 : ℝ) ≤ -(geluTanh 6 - 3 * (3 - 3 / (1 + Real.exp (2 * geluArg 3))) -
    -3 / (1 + Real.exp (2 * geluArg 3))) by linarith [halg, hg6, hfrac]).trans (le_abs_self _)

/-- Concrete scale-`3`, order-`3` `QuasiMonotoneJetMotherWavelet` witness for `geluTanh`. -/
def geluTanhScaleThreeWavelet : QuasiMonotoneJetMotherWavelet :=
  mkScaleThreeWavelet geluTanh 3 (29 / 10) (21 / 100) (by norm_num) (by norm_num) (by norm_num)
    geluTanh_qm_and_dip.1 geluTanh_lipschitz geluTanh_jetK_scale_three_lower
    (fun _ hz => abs_jetK_geluTanh_scale_three_le_tail hz)

/-- **Tanh-GELU Scale-`3` Ignition Witness**: `ε_dip / h = 7/100 < 29/240 = w_min` (margin `61/1200`). -/
theorem geluTanh_scale_three_quasi_monotone_ignition_witness :
    let W := geluTanhScaleThreeWavelet
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    W.σ = geluTanh ∧ W.k_star = 3 ∧ W.h = 3 ∧ W.L_σ = 3 ∧ W.ε_dip = 21 / 100 ∧ W.κ_wave = 29 / 10 ∧
      w_min = 29 / 240 ∧ (-3 : ℝ) ∈ W.S_active ∧ HasSlopeDip geluTanh 3 (7 / 100) ∧
      0 ≤ W.ε_dip / W.h ∧ W.ε_dip / W.h < w_min ∧ w_min - W.ε_dip / W.h = 61 / 1200 ∧
      0 < W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) - 2 * W.ε_dip ∧
      (∃ r ≤ 1,
        let z_2 : ℝ := -3 + ((r : ℝ) + 1) * 3
        (∀ z : ℝ, |z - z_2| ≤ r_act →
          w_min - W.ε_dip / W.h ≤ symSecant geluTanh 3 z ∧ 0 < symSecant geluTanh 3 z) ∧
        (∃ z_half : ℝ, ∀ z : ℝ, |z - z_half| ≤ r_act / 2 → w_min ≤ |symSecant geluTanh (3 / 2) z|)) ∧
      geluTanh (-1) < geluTanh (-2) ∧ ¬ (∀ u v : ℝ, u ≤ v → geluTanh u ≤ geluTanh v) := by
  intro W w_min r_act
  have hlt : W.ε_dip / W.h < W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h) := by
    change (21 / 100 : ℝ) / 3 < (29 / 10 : ℝ) / ((2 : ℝ) ^ 3 * 3)
    norm_num
  obtain ⟨_, hε_nn, hε_lt, _, hgap, hact⟩ :=
    scaleThree_quasi_monotone_ignition_bridge W rfl rfl (Set.mem_singleton (-3 : ℝ)) hlt
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, Set.mem_singleton (-3 : ℝ), geluTanh_scale_three_slope_dip,
    hε_nn, hε_lt, ?_, hgap, hact, geluTanh_not_monotone.1, geluTanh_not_monotone.2⟩
  · change (29 / 10 : ℝ) / ((2 : ℝ) ^ 3 * 3) = 29 / 240
    norm_num
  · change (29 / 10 : ℝ) / ((2 : ℝ) ^ 3 * 3) - (21 / 100 : ℝ) / 3 = 61 / 1200
    norm_num

end
end Paper.Chapters.Ch07_MotherWavelets.GeluMishScaleThreeWitness
