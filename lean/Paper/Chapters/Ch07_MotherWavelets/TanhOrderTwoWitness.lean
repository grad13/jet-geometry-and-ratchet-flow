module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.HarmonicLaplacian.Uncertainty.ActivationFiniteDiffBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# `Paper.Chapters.Ch07_MotherWavelets.TanhOrderTwoWitness`
General-scale `OrderKJetMotherWavelet` witnesses for `Real.tanh` (`k_* = 2`) and `relu` (`k_* = 3`).

Limit-free constructions for arbitrary finite step scale `h > 0`:
1. `tanhOrderTwoWaveletOfScale h hh : OrderKJetMotherWavelet` (`σ := Real.tanh`, `k_* = 2`,
   `S_active = {0, -2 * h}`, `κ_wave = 2 tanh h - tanh (2 h) = 2 tanh³ h / (1 + tanh² h) > 0`,
   `Z_tail = 2 * h`, `φ_tail r = 8 exp(-2 (r - 2 h))`), with specialization
   `tanhOrderTwoWavelet := tanhOrderTwoWaveletOfScale 1 one_pos`.
2. Exact odd-symmetry `z_2 = 0` cancellation `jetK Real.tanh h 2 (-h) = jet2 Real.tanh h 0 = 0`
   and positive origin secant `symSecant Real.tanh h 0 = Real.tanh h / h > 0`.
3. `reluOrderThreeWaveletOfScale h hh : OrderKJetMotherWavelet` (`σ := relu`, `k_* = 3`,
   `S_active = {-2 * h, -h}`, `κ_wave = h`, `Z_tail = 3 * h`, `φ_tail := fun _ => 0`).
-/

@[expose] public section
namespace Paper.Chapters.Ch07_MotherWavelets.TanhOrderTwoWitness

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber (relu)
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.HarmonicLaplacian.Uncertainty.ActivationFiniteDiffBounds
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Pure-Exponential Regularity & Tail Bounds for `Real.tanh` -/

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [tanh_eq_exp_ratio]
  exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))) (by positivity)

private lemma one_sub_tanh_bounds (u : ℝ) :
    0 < 1 - Real.tanh u ∧ 1 - Real.tanh u ≤ 2 * Real.exp (-2 * u) := by
  have hd : 0 < Real.exp (2 * u) + 1 := by positivity
  have heq : 1 - Real.tanh u = 2 / (Real.exp (2 * u) + 1) := by
    rw [tanh_eq_exp_ratio]; field_simp [hd.ne']; ring
  rw [heq]
  refine ⟨by positivity, ?_⟩
  have hdiv : 2 / (Real.exp (2 * u) + 1) ≤ 2 / Real.exp (2 * u) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos (2 * u)) (by linarith)
  simpa [div_eq_mul_inv, Real.exp_neg] using hdiv

private lemma one_add_tanh_bounds (u : ℝ) :
    0 < 1 + Real.tanh u ∧ 1 + Real.tanh u ≤ 2 * Real.exp (2 * u) := by
  have h := one_sub_tanh_bounds (-u)
  rw [tanh_neg_eq, sub_neg_eq_add, show -2 * -u = 2 * u by ring] at h
  exact h

private lemma jetK_two_expand (σ : ℝ → ℝ) (h z : ℝ) :
    jetK σ h 2 z = σ (z + 2 * h) - 2 * σ (z + h) + σ z := by
  simp only [jetK]
  rw [show z + h + h = z + 2 * h by ring]
  ring

private lemma jetK_three_expand (σ : ℝ → ℝ) (h z : ℝ) :
    jetK σ h 3 z = σ (z + 3 * h) - 3 * σ (z + 2 * h) + 3 * σ (z + h) - σ z := by
  simp only [jetK]
  rw [show z + h + h + h = z + 3 * h by ring, show z + h + h = z + 2 * h by ring]
  ring

/-- Global monotonicity of `Real.tanh`. -/
theorem tanh_mono (u v : ℝ) (huv : u ≤ v) : Real.tanh u ≤ Real.tanh v := by
  linarith [(tanh_sub_bounds huv).1]

/-- Global `1`-Lipschitz continuity of `Real.tanh`. -/
theorem tanh_lipschitz (u v : ℝ) : |Real.tanh u - Real.tanh v| ≤ 1 * |u - v| :=
  tanh_one_lipschitz u v

/-! ## Section 2: Double-Angle 2-Jet Positivity, Odd-Symmetry Cancellation & Tail Envelope -/

/-- Exact double-angle identity `tanh(2x) = 2 tanh x / (1 + tanh² x)`. -/
theorem tanh_two_mul (x : ℝ) :
    Real.tanh (2 * x) = 2 * Real.tanh x / (1 + Real.tanh x ^ 2) :=
  tanh_two_mul_eq x

/-- Exact algebraic 2-jet deficit `2 tanh x - tanh(2x) = 2 tanh³ x / (1 + tanh² x)`. -/
theorem two_mul_tanh_sub_tanh_two_mul (x : ℝ) :
    2 * Real.tanh x - Real.tanh (2 * x) = 2 * Real.tanh x ^ 3 / (1 + Real.tanh x ^ 2) := by
  rw [tanh_two_mul x]
  have hd : (1 : ℝ) + Real.tanh x ^ 2 ≠ 0 := by positivity
  field_simp [hd]; ring

/-- Shift identity linking forward 2-jet `jetK σ h 2 z` to centered 2-jet `jet2 σ h (z + h)`. -/
theorem jetK_two_eq_jet2_shift (σ : ℝ → ℝ) (h z : ℝ) :
    jetK σ h 2 z = jet2 σ h (z + h) := by
  simp only [jetK, jet2, add_sub_cancel_right]; ring

/-- **Odd-Symmetry `z_2 = 0` Cancellation**: For every `h : ℝ`, the forward 2-jet of `Real.tanh`
vanishes identically at `z_* = -h`, corresponding to the centered 2-jet at `z_2 = -h + h = 0`. -/
theorem tanh_jet2_zero_at_neg_h (h : ℝ) :
    jetK Real.tanh h 2 (-h) = 0 ∧ jet2 Real.tanh h 0 = 0 := by
  have hcenter : jet2 Real.tanh h 0 = 0 := by
    unfold jet2
    rw [zero_add, zero_sub, Real.tanh_zero, tanh_neg_eq]
    ring
  refine ⟨?_, hcenter⟩
  rw [jetK_two_eq_jet2_shift, neg_add_cancel, hcenter]

/-- General-scale two-sided tail bound `|jetK Real.tanh h 2 z| ≤ 8 exp(-2 (|z| - 2 h))`. -/
theorem abs_jetK_tanh_le_tail (h : ℝ) (hh : 0 < h) (z : ℝ) :
    |jetK Real.tanh h 2 z| ≤ 8 * Real.exp (-2 * (|z| - 2 * h)) := by
  rw [jetK_two_expand]
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    have hrew : Real.tanh (z + 2 * h) - 2 * Real.tanh (z + h) + Real.tanh z =
        -(1 - Real.tanh (z + 2 * h)) + 2 * (1 - Real.tanh (z + h)) - (1 - Real.tanh z) := by ring
    rw [hrew]
    have h0 := one_sub_tanh_bounds z
    have h1 := one_sub_tanh_bounds (z + h)
    have h2 := one_sub_tanh_bounds (z + 2 * h)
    have he0 : Real.exp (-2 * z) ≤ Real.exp (-2 * (z - 2 * h)) :=
      Real.exp_le_exp.mpr (by linarith)
    have he1 : Real.exp (-2 * (z + h)) ≤ Real.exp (-2 * (z - 2 * h)) :=
      Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (-2 * (z + 2 * h)) ≤ Real.exp (-2 * (z - 2 * h)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_of_nonpos hz]
    have hrew : Real.tanh (z + 2 * h) - 2 * Real.tanh (z + h) + Real.tanh z =
        (1 + Real.tanh (z + 2 * h)) - 2 * (1 + Real.tanh (z + h)) + (1 + Real.tanh z) := by ring
    rw [hrew]
    have h0 := one_add_tanh_bounds z
    have h1 := one_add_tanh_bounds (z + h)
    have h2 := one_add_tanh_bounds (z + 2 * h)
    have he0 : Real.exp (2 * z) ≤ Real.exp (-2 * (-z - 2 * h)) :=
      Real.exp_le_exp.mpr (by linarith)
    have he1 : Real.exp (2 * (z + h)) ≤ Real.exp (-2 * (-z - 2 * h)) :=
      Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (2 * (z + 2 * h)) ≤ Real.exp (-2 * (-z - 2 * h)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [abs_le]
    constructor <;> linarith

/-- Unit-scale two-sided tail localization `|jetK Real.tanh 1 2 z| ≤ 8 exp(-2 (|z| - 2))`. -/
theorem abs_jetK_tanh_one_le_tail (z : ℝ) :
    |jetK Real.tanh 1 2 z| ≤ 8 * Real.exp (-2 * (|z| - 2)) := by
  simpa using abs_jetK_tanh_le_tail 1 one_pos z

/-! ## Section 3: General-`h` `OrderKJetMotherWavelet` Instance for `Real.tanh` (`k_* = 2`) -/

/-- Positivity of the general-scale 2-jet contrast `2 tanh h - tanh (2 h) > 0` for any `h > 0`. -/
theorem tanh_kappa_pos_of_scale {h : ℝ} (hh : 0 < h) :
    0 < 2 * Real.tanh h - Real.tanh (2 * h) := by
  rw [two_mul_tanh_sub_tanh_two_mul h]
  have ht : 0 < Real.tanh h := tanh_pos_of_pos hh
  positivity

/-- Positivity of the unit-scale 2-jet contrast `2 tanh 1 - tanh 2 > 0`. -/
theorem tanh_kappa_pos : 0 < 2 * Real.tanh 1 - Real.tanh 2 := by
  simpa using tanh_kappa_pos_of_scale one_pos

/-- General-scale Order-`2` (`k_* = 2`, arbitrary `h > 0`, `L_σ = 1`) `OrderKJetMotherWavelet`
instance for `Real.tanh`, with symmetric active locus `S_active = {0, -2 * h}`, exact contrast
`κ_wave = 2 tanh h - tanh (2 h) > 0`, and exponential tail `φ_tail r = 8 exp(-2 (r - 2 h))`. -/
def tanhOrderTwoWaveletOfScale (h : ℝ) (hh : 0 < h) : OrderKJetMotherWavelet where
  σ := Real.tanh
  k_star := 2
  hk_ge_two := le_rfl
  h := h
  hh_pos := hh
  L_σ := 1
  hL_pos := zero_lt_one
  hσ_mono := tanh_mono
  hσ_lip := tanh_lipschitz
  κ_wave := 2 * Real.tanh h - Real.tanh (2 * h)
  hκ_pos := tanh_kappa_pos_of_scale hh
  Z_tail := 2 * h
  hZ_tail_nonneg := by linarith
  S_active := {0, -2 * h}
  hS_active_nonempty := ⟨0, Set.mem_insert 0 {-2 * h}⟩
  φ_tail := fun r => 8 * Real.exp (-2 * (r - 2 * h))
  hφ_nonneg := fun _ => by positivity
  hφ_anti := fun _ _ _ hab =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  hactive_floor := fun z hz => by
    have hpos := tanh_kappa_pos_of_scale hh
    rcases Set.mem_insert_iff.mp hz with rfl | hz2
    · have h0 : jetK Real.tanh h 2 0 = -(2 * Real.tanh h - Real.tanh (2 * h)) := by
        rw [jetK_two_expand, zero_add, zero_add, Real.tanh_zero]
        ring
      rw [h0, abs_neg, abs_of_pos hpos]
    · rw [Set.mem_singleton_iff.mp hz2]
      have hm2 : jetK Real.tanh h 2 (-2 * h) = 2 * Real.tanh h - Real.tanh (2 * h) := by
        rw [jetK_two_expand, show -2 * h + 2 * h = 0 by ring, show -2 * h + h = -h by ring,
          show (-2 * h : ℝ) = -(2 * h) by ring, Real.tanh_zero, tanh_neg_eq h, tanh_neg_eq (2 * h)]
        ring
      rw [hm2, abs_of_pos hpos]
  htail_localized := fun z _ => abs_jetK_tanh_le_tail h hh z

/-- Unit-scale specialization `tanhOrderTwoWavelet := tanhOrderTwoWaveletOfScale 1 one_pos`. -/
def tanhOrderTwoWavelet : OrderKJetMotherWavelet := tanhOrderTwoWaveletOfScale 1 one_pos

/-- General-scale active-support, odd-symmetry exclusion, and positive origin-secant witness. -/
theorem tanh_orderTwo_active_witness_of_scale {h : ℝ} (hh : 0 < h) :
    let W := tanhOrderTwoWaveletOfScale h hh
    (0 : ℝ) ∈ W.S_active ∧
      (-2 * h) ∈ W.S_active ∧
      (-h) ∉ W.S_active ∧
      W.κ_wave = 2 * Real.tanh h ^ 3 / (1 + Real.tanh h ^ 2) ∧
      |jet2 Real.tanh h h| = W.κ_wave ∧
      |jet2 Real.tanh h (-h)| = W.κ_wave ∧
      (symSecant Real.tanh h 0 = Real.tanh h / h ∧ 0 < symSecant Real.tanh h 0) := by
  intro W
  have hpos := tanh_kappa_pos_of_scale hh
  have hκ : W.κ_wave = 2 * Real.tanh h ^ 3 / (1 + Real.tanh h ^ 2) :=
    two_mul_tanh_sub_tanh_two_mul h
  have hj1 : |jet2 Real.tanh h h| = W.κ_wave := by
    have heq : jet2 Real.tanh h h = -(2 * Real.tanh h - Real.tanh (2 * h)) := by
      unfold jet2
      rw [show h + h = 2 * h by ring, sub_self, Real.tanh_zero]
      ring
    change |jet2 Real.tanh h h| = 2 * Real.tanh h - Real.tanh (2 * h)
    rw [heq, abs_neg, abs_of_pos hpos]
  have hjm1 : |jet2 Real.tanh h (-h)| = W.κ_wave := by
    have heq : jet2 Real.tanh h (-h) = 2 * Real.tanh h - Real.tanh (2 * h) := by
      unfold jet2
      rw [neg_add_cancel, show -h - h = -(2 * h) by ring,
        Real.tanh_zero, tanh_neg_eq h, tanh_neg_eq (2 * h)]
      ring
    change |jet2 Real.tanh h (-h)| = 2 * Real.tanh h - Real.tanh (2 * h)
    rw [heq, abs_of_pos hpos]
  have hsec : symSecant Real.tanh h 0 = Real.tanh h / h := by
    unfold symSecant
    rw [zero_add, zero_sub, tanh_neg_eq]
    field_simp [hh.ne']; ring
  refine ⟨Set.mem_insert 0 {-2 * h}, Set.mem_insert_of_mem 0 (Set.mem_singleton (-2 * h)), ?_,
    hκ, hj1, hjm1, hsec, by rw [hsec]; exact div_pos (tanh_pos_of_pos hh) hh⟩
  intro hmem
  rcases Set.mem_insert_iff.mp hmem with h1 | h2
  · linarith
  · have h3 := Set.mem_singleton_iff.mp h2
    linarith

/-- **Active-Support & Origin-Secant Witness (`tanh_orderTwo_active_witness`)** at `h = 1`. -/
theorem tanh_orderTwo_active_witness :
    (0 : ℝ) ∈ tanhOrderTwoWavelet.S_active ∧
      (-2 : ℝ) ∈ tanhOrderTwoWavelet.S_active ∧
      (-1 : ℝ) ∉ tanhOrderTwoWavelet.S_active ∧
      tanhOrderTwoWavelet.κ_wave = 2 * Real.tanh 1 ^ 3 / (1 + Real.tanh 1 ^ 2) ∧
      |jet2 Real.tanh 1 1| = tanhOrderTwoWavelet.κ_wave ∧
      |jet2 Real.tanh 1 (-1)| = tanhOrderTwoWavelet.κ_wave ∧
      (∀ {h : ℝ}, 0 < h → symSecant Real.tanh h 0 = Real.tanh h / h ∧
        0 < symSecant Real.tanh h 0) := by
  obtain ⟨h0, hm2, hm1, hκ, hj1, hjm1, _⟩ := tanh_orderTwo_active_witness_of_scale one_pos
  refine ⟨h0, by simpa [tanhOrderTwoWavelet] using hm2, by simpa [tanhOrderTwoWavelet] using hm1,
    hκ, hj1, hjm1, fun {h} hh => (tanh_orderTwo_active_witness_of_scale hh).2.2.2.2.2.2⟩

/-! ## Section 4: General-`h` `OrderKJetMotherWavelet` Instance for `relu` (`k_* = 3`) -/

/-- Exact active 3-jet contrast `|jetK relu h 3 (-2 * h)| = h` for every `h > 0`. -/
theorem jetK_relu_three_neg_two_h {h : ℝ} (hh : 0 < h) : |jetK relu h 3 (-2 * h)| = h := by
  have heq : jetK relu h 3 (-2 * h) = h := by
    rw [jetK_three_expand, show -2 * h + 3 * h = h by ring,
      show -2 * h + 2 * h = 0 by ring, show -2 * h + h = -h by ring]
    unfold relu
    rw [max_eq_left hh.le, max_eq_right le_rfl,
      max_eq_right (by linarith : -h ≤ 0), max_eq_right (by linarith : -2 * h ≤ 0)]
    ring
  rw [heq, abs_of_pos hh]

/-- Exact active 3-jet contrast `|jetK relu h 3 (-h)| = h` for every `h > 0`. -/
theorem jetK_relu_three_neg_h {h : ℝ} (hh : 0 < h) : |jetK relu h 3 (-h)| = h := by
  have heq : jetK relu h 3 (-h) = -h := by
    rw [jetK_three_expand, show -h + 3 * h = 2 * h by ring,
      show -h + 2 * h = h by ring, show -h + h = 0 by ring]
    unfold relu
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ 2 * h), max_eq_left hh.le,
      max_eq_right le_rfl, max_eq_right (by linarith : -h ≤ 0)]
    ring
  rw [heq, abs_neg, abs_of_pos hh]

/-- Compactly supported 3-jet vanishing `jetK relu h 3 z = 0` on both tails `|z| ≥ 3 * h`. -/
theorem jetK_relu_three_eq_zero_of_abs_ge {h z : ℝ} (hh : 0 < h) (hz : 3 * h ≤ |z|) :
    jetK relu h 3 z = 0 := by
  rw [jetK_three_expand]
  rcases le_abs.mp hz with hpos | hneg
  · unfold relu
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ z + 3 * h),
      max_eq_left (by linarith : (0 : ℝ) ≤ z + 2 * h),
      max_eq_left (by linarith : (0 : ℝ) ≤ z + h),
      max_eq_left (by linarith : (0 : ℝ) ≤ z)]
    ring
  · unfold relu
    rw [max_eq_right (by linarith : z + 3 * h ≤ 0),
      max_eq_right (by linarith : z + 2 * h ≤ 0),
      max_eq_right (by linarith : z + h ≤ 0),
      max_eq_right (by linarith : z ≤ 0)]
    ring

/-- General-scale Order-`3` (`k_* = 3`, arbitrary `h > 0`, `L_σ = 1`) `OrderKJetMotherWavelet`
instance for `relu`, with active locus `S_active = {-2 * h, -h}`, exact contrast `κ_wave = h`,
tail threshold `Z_tail = 3 * h`, and identically zero tail envelope `φ_tail ≡ 0`. -/
def reluOrderThreeWaveletOfScale (h : ℝ) (hh : 0 < h) : OrderKJetMotherWavelet where
  σ := relu
  k_star := 3
  hk_ge_two := by decide
  h := h
  hh_pos := hh
  L_σ := 1
  hL_pos := zero_lt_one
  hσ_mono := fun _ _ huv => max_le_max_right 0 huv
  hσ_lip := relu_one_lipschitz
  κ_wave := h
  hκ_pos := hh
  Z_tail := 3 * h
  hZ_tail_nonneg := by linarith
  S_active := {-2 * h, -h}
  hS_active_nonempty := ⟨-2 * h, Set.mem_insert (-2 * h) {-h}⟩
  φ_tail := fun _ => 0
  hφ_nonneg := fun _ => le_rfl
  hφ_anti := fun _ _ _ _ => le_rfl
  hactive_floor := fun z hz => by
    rcases Set.mem_insert_iff.mp hz with rfl | hzm
    · exact (jetK_relu_three_neg_two_h hh).ge
    · rw [Set.mem_singleton_iff.mp hzm]
      exact (jetK_relu_three_neg_h hh).ge
  htail_localized := fun z hz => by
    rw [jetK_relu_three_eq_zero_of_abs_ge hh hz, abs_zero]

/-- General-scale active-support and compact-tail summary for `reluOrderThreeWaveletOfScale`. -/
theorem relu_orderThree_active_witness_of_scale {h : ℝ} (hh : 0 < h) :
    let W := reluOrderThreeWaveletOfScale h hh
    W.σ = relu ∧ W.k_star = 3 ∧ W.h = h ∧ W.κ_wave = h ∧ W.Z_tail = 3 * h ∧
      (-2 * h) ∈ W.S_active ∧ (-h) ∈ W.S_active ∧
      |jetK relu h 3 (-2 * h)| = h ∧ |jetK relu h 3 (-h)| = h ∧
      (∀ z : ℝ, 3 * h ≤ |z| → jetK relu h 3 z = 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl,
    Set.mem_insert (-2 * h) {-h},
    Set.mem_insert_of_mem (-2 * h) (Set.mem_singleton (-h)),
    jetK_relu_three_neg_two_h hh,
    jetK_relu_three_neg_h hh,
    fun _ hz => jetK_relu_three_eq_zero_of_abs_ge hh hz⟩

end
end Paper.Chapters.Ch07_MotherWavelets.TanhOrderTwoWitness
