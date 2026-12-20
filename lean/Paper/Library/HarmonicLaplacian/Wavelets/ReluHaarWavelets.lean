module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Paper.Library.HarmonicLaplacian.Wavelets.ReluHaarWavelets

ReLU ramp/hat wavelets, ridge gradients, Dirichlet `H¹` inner product, dyadic Haar wavelets, and interval-integral orthogonality helpers.
-/

namespace Paper.Library.HarmonicLaplacian.Wavelets.ReluHaarWavelets

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open scoped BigOperators InnerProductSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

export Paper.Definition.ModelAxioms.M1_RedundantJetFiber
  (reluRampWavelet reluHatWavelet reluHatWavelet_eq_max reluHatWavelet_eq_zero_of_le_abs)

/-- Ridge gradient `∇_x ψ(⟨w, x⟩ - b) = ψ'(⟨w, x⟩ - b) • w` in a real inner-product space `X`. -/
def ridgeGrad {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (ψ' : ℝ → ℝ) (w : X) (b : ℝ) (x : X) : X :=
  ψ' (inner ℝ w x - b) • w

/-- Empirical Dirichlet `H^1` inner product `⟨∇f, ∇g⟩_{Dir,p} = ∑_i p_i ⟨g₁(x_i), g₂(x_i)⟩`
for arbitrary finite weights `p : Fin N → ℝ` and samples `x : Fin N → X`. -/
def dirichletInner {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {N : ℕ} (p : Fin N → ℝ) (x : Fin N → X) (g₁ g₂ : X → X) : ℝ :=
  ∑ i : Fin N, p i * inner ℝ (g₁ (x i)) (g₂ (x i))

/-- Exact pointwise inner product of two ridge gradients factors through `⟨w₁, w₂⟩`. -/
lemma inner_ridgeGrad {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (ψ₁' ψ₂' : ℝ → ℝ) (w₁ w₂ : X) (b₁ b₂ : ℝ) (x : X) :
    inner ℝ (ridgeGrad ψ₁' w₁ b₁ x) (ridgeGrad ψ₂' w₂ b₂ x) =
      ψ₁' (inner ℝ w₁ x - b₁) * ψ₂' (inner ℝ w₂ x - b₂) * inner ℝ w₁ w₂ := by
  unfold ridgeGrad
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  ring

/-- Orthogonal parent directions `⟨w₁, w₂⟩ = 0` induce exact empirical Dirichlet `H^1`
orthogonality for **any** finite weights `p` (zero Gaussianity or independence assumption)
and **any** scalar slopes `ψ₁', ψ₂'` (`ReLU` or `tanh`). -/
lemma dirichletInner_ridgeGrad_eq_zero_of_orth
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {N : ℕ} (p : Fin N → ℝ) (x : Fin N → X)
    (ψ₁' ψ₂' : ℝ → ℝ) {w₁ w₂ : X} (horth : inner ℝ w₁ w₂ = 0) (b₁ b₂ : ℝ) :
    dirichletInner p x (ridgeGrad ψ₁' w₁ b₁) (ridgeGrad ψ₂' w₂ b₂) = 0 := by
  unfold dirichletInner
  apply Finset.sum_eq_zero
  intro i _
  rw [inner_ridgeGrad, horth]
  ring

/-- Piecewise-constant Haar mother wavelet at half-width `δ > 0`:
`+1` on `(-δ, 0)`, `-1` on `(0, δ)`, and `0` elsewhere. -/
def haarMotherWavelet (δ z : ℝ) : ℝ :=
  if -δ < z ∧ z < 0 then 1
  else if 0 < z ∧ z < δ then -1
  else 0

/-- Dyadic / interval Haar wavelet supported on `(a, b)` with midpoint `(a + b) / 2`:
`+1` on `(a, (a + b) / 2)`, `-1` on `((a + b) / 2, b)`, and `0` elsewhere. -/
def dyadicHaar (a b z : ℝ) : ℝ :=
  if a < z ∧ z < (a + b) / 2 then 1
  else if (a + b) / 2 < z ∧ z < b then -1
  else 0

lemma haarMotherWavelet_eq_dyadicHaar (δ z : ℝ) :
    haarMotherWavelet δ z = dyadicHaar (-δ) δ z := by
  unfold haarMotherWavelet dyadicHaar
  have hmid : (-δ + δ) / 2 = 0 := by ring
  rw [hmid]

lemma hasDerivAt_reluHatWavelet_left {δ z : ℝ} (hδ : 0 < δ) (hz1 : -δ < z) (hz2 : z < 0) :
    HasDerivAt (reluHatWavelet δ) 1 z := by
  have h_eq : ∀ᶠ y in nhds z, reluHatWavelet δ y = y + δ := by
    have hmem : Set.Ioo (-δ) 0 ∈ nhds z := Ioo_mem_nhds hz1 hz2
    filter_upwards [hmem] with y hy
    have hhat := reluHatWavelet_eq_max hδ y
    rw [hhat, abs_of_neg hy.2, max_eq_left (by linarith [hy.1])]
    ring
  have hd : HasDerivAt (fun y : ℝ => y + δ) 1 z := (hasDerivAt_id z).add_const δ
  exact hd.congr_of_eventuallyEq h_eq

lemma hasDerivAt_reluHatWavelet_right {δ z : ℝ} (hδ : 0 < δ) (hz1 : 0 < z) (hz2 : z < δ) :
    HasDerivAt (reluHatWavelet δ) (-1) z := by
  have h_eq : ∀ᶠ y in nhds z, reluHatWavelet δ y = δ - y := by
    have hmem : Set.Ioo 0 δ ∈ nhds z := Ioo_mem_nhds hz1 hz2
    filter_upwards [hmem] with y hy
    have hhat := reluHatWavelet_eq_max hδ y
    rw [hhat, abs_of_pos hy.1, max_eq_left (by linarith [hy.2])]
  have hd : HasDerivAt (fun y : ℝ => δ - y) (-1) z := (hasDerivAt_id z).const_sub δ
  exact hd.congr_of_eventuallyEq h_eq

lemma hasDerivAt_reluHatWavelet_out {δ z : ℝ} (hδ : 0 < δ) (hz : δ < |z|) :
    HasDerivAt (reluHatWavelet δ) 0 z := by
  have h_eq : ∀ᶠ y in nhds z, reluHatWavelet δ y = 0 := by
    rcases lt_or_gt_of_ne (show z ≠ 0 by
      intro h0; rw [h0, abs_zero] at hz; linarith) with hneg | hpos
    · have hz' : z < -δ := by
        rw [abs_of_neg hneg] at hz; linarith
      have hmem : Set.Iio (-δ) ∈ nhds z := Iio_mem_nhds hz'
      filter_upwards [hmem] with y hy
      have hy' : y < -δ := hy
      apply reluHatWavelet_eq_zero_of_le_abs hδ
      rw [abs_of_neg (by linarith)]
      linarith
    · have hz' : δ < z := by
        rw [abs_of_pos hpos] at hz; exact hz
      have hmem : Set.Ioi δ ∈ nhds z := Ioi_mem_nhds hz'
      filter_upwards [hmem] with y hy
      have hy' : δ < y := hy
      apply reluHatWavelet_eq_zero_of_le_abs hδ
      rw [abs_of_pos (by linarith)]
      linarith
  exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq h_eq

lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Set.Ioo a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hfg

lemma intervalIntegrable_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (hfg : ∀ x ∈ Set.Ioo a b, f x = g x) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hg ⊢
  exact hg.congr_fun (fun x hx => (hfg x hx).symm) measurableSet_Ioo

lemma dyadicHaar_eq_one_on_left {a b z : ℝ} (hz : z ∈ Set.Ioo a ((a + b) / 2)) :
    dyadicHaar a b z = 1 := by
  simp only [dyadicHaar, hz.1, hz.2, and_self, ↓reduceIte]

lemma dyadicHaar_eq_neg_one_on_right {a b z : ℝ} (hz : z ∈ Set.Ioo ((a + b) / 2) b) :
    dyadicHaar a b z = -1 := by
  have hnot : ¬ (a < z ∧ z < (a + b) / 2) := fun h => by linarith [hz.1, h.2]
  simp only [dyadicHaar, hnot, hz.1, hz.2, and_self, ↓reduceIte]

lemma dyadicHaar_eq_zero_of_le_left {a b z : ℝ} (hz : z ≤ a) : dyadicHaar a b z = 0 := by
  rcases le_or_gt a b with hab | hab
  · have h1 : ¬ (a < z ∧ z < (a + b) / 2) := fun h => by linarith [h.1]
    have h2 : ¬ ((a + b) / 2 < z ∧ z < b) := fun h => by linarith [h.1]
    simp only [dyadicHaar, h1, h2, ↓reduceIte]
  · have h1 : ¬ (a < z ∧ z < (a + b) / 2) := fun h => by linarith [h.1]
    have h2 : ¬ ((a + b) / 2 < z ∧ z < b) := fun h => by linarith [h.1, h.2]
    simp only [dyadicHaar, h1, h2, ↓reduceIte]

lemma dyadicHaar_eq_zero_of_ge_right {a b z : ℝ} (hz : b ≤ z) : dyadicHaar a b z = 0 := by
  rcases le_or_gt a b with hab | hab
  · have h1 : ¬ (a < z ∧ z < (a + b) / 2) := fun h => by linarith [h.2]
    have h2 : ¬ ((a + b) / 2 < z ∧ z < b) := fun h => by linarith [h.2]
    simp only [dyadicHaar, h1, h2, ↓reduceIte]
  · have h1 : ¬ (a < z ∧ z < (a + b) / 2) := fun h => by linarith [h.1, h.2]
    have h2 : ¬ ((a + b) / 2 < z ∧ z < b) := fun h => by linarith [h.2]
    simp only [dyadicHaar, h1, h2, ↓reduceIte]

lemma intervalIntegrable_dyadicHaar {a b L R : ℝ} (hLa : L ≤ a) (hab : a ≤ b) (hbR : b ≤ R) :
    IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume L R := by
  have hm1 : a ≤ (a + b) / 2 := by linarith
  have hm2 : (a + b) / 2 ≤ b := by linarith
  have h1 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume L a :=
    intervalIntegrable_congr_Ioo hLa (intervalIntegrable_const) (fun z hz =>
      dyadicHaar_eq_zero_of_le_left hz.2.le)
  have h2 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume a ((a + b) / 2) :=
    intervalIntegrable_congr_Ioo hm1 (intervalIntegrable_const) (fun z hz =>
      dyadicHaar_eq_one_on_left hz)
  have h3 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume ((a + b) / 2) b :=
    intervalIntegrable_congr_Ioo hm2 (intervalIntegrable_const) (fun z hz =>
      dyadicHaar_eq_neg_one_on_right hz)
  have h4 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume b R :=
    intervalIntegrable_congr_Ioo hbR (intervalIntegrable_const) (fun z hz =>
      dyadicHaar_eq_zero_of_ge_right hz.1.le)
  exact ((h1.trans h2).trans h3).trans h4

lemma integral_dyadicHaar_eq_zero {a b : ℝ} (hab : a ≤ b) :
    ∫ z in a..b, dyadicHaar a b z = 0 := by
  have hm1 : a ≤ (a + b) / 2 := by linarith
  have hm2 : (a + b) / 2 ≤ b := by linarith
  have h1 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume a ((a + b) / 2) :=
    intervalIntegrable_congr_Ioo hm1 intervalIntegrable_const (fun z hz =>
      dyadicHaar_eq_one_on_left hz)
  have h2 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume ((a + b) / 2) b :=
    intervalIntegrable_congr_Ioo hm2 intervalIntegrable_const (fun z hz =>
      dyadicHaar_eq_neg_one_on_right hz)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [intervalIntegral_congr_Ioo hm1 (fun z hz => dyadicHaar_eq_one_on_left hz),
      intervalIntegral_congr_Ioo hm2 (fun z hz => dyadicHaar_eq_neg_one_on_right hz)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma integral_dyadicHaar_enclosing_eq_zero {a b L R : ℝ}
    (hLa : L ≤ a) (hab : a ≤ b) (hbR : b ≤ R) :
    ∫ z in L..R, dyadicHaar a b z = 0 := by
  have h1 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume L a :=
    intervalIntegrable_congr_Ioo hLa intervalIntegrable_const (fun z hz =>
      dyadicHaar_eq_zero_of_le_left hz.2.le)
  have h2 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume a b :=
    intervalIntegrable_dyadicHaar le_rfl hab le_rfl
  have h3 : IntervalIntegrable (dyadicHaar a b) MeasureTheory.volume b R :=
    intervalIntegrable_congr_Ioo hbR intervalIntegrable_const (fun z hz =>
      dyadicHaar_eq_zero_of_ge_right hz.1.le)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [intervalIntegral_congr_Ioo hLa (fun z hz => dyadicHaar_eq_zero_of_le_left hz.2.le),
      integral_dyadicHaar_eq_zero hab,
      intervalIntegral_congr_Ioo hbR (fun z hz => dyadicHaar_eq_zero_of_ge_right hz.1.le)]
  simp

lemma integral_dyadicHaar_sq {a b : ℝ} (hab : a ≤ b) :
    ∫ z in a..b, (dyadicHaar a b z) ^ 2 = b - a := by
  have hm1 : a ≤ (a + b) / 2 := by linarith
  have hm2 : (a + b) / 2 ≤ b := by linarith
  have h1 : IntervalIntegrable (fun z => (dyadicHaar a b z) ^ 2) MeasureTheory.volume a ((a + b) / 2) :=
    intervalIntegrable_congr_Ioo hm1 (g := fun _ => (1 : ℝ)) intervalIntegrable_const (fun z hz => by
      rw [dyadicHaar_eq_one_on_left hz]; norm_num)
  have h2 : IntervalIntegrable (fun z => (dyadicHaar a b z) ^ 2) MeasureTheory.volume ((a + b) / 2) b :=
    intervalIntegrable_congr_Ioo hm2 (g := fun _ => (1 : ℝ)) intervalIntegrable_const (fun z hz => by
      rw [dyadicHaar_eq_neg_one_on_right hz]; norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [intervalIntegral_congr_Ioo hm1 (g := fun _ => (1 : ℝ)) (fun z hz => by
        rw [dyadicHaar_eq_one_on_left hz]; norm_num),
      intervalIntegral_congr_Ioo hm2 (g := fun _ => (1 : ℝ)) (fun z hz => by
        rw [dyadicHaar_eq_neg_one_on_right hz]; norm_num)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

end
end
end Paper.Library.HarmonicLaplacian.Wavelets.ReluHaarWavelets
