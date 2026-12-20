module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomySecondJetAlly

/-! # `EpochHolonomyMultiLayerBounds` — Multi-Layer `relu` Defs, Bregman Smoothness & Cube-Root Bounds
Pure `(M2)` definitions and limit-free analytic bounds for the concrete `N = 8, K = 2, B_sz = 4, L = 2`
multiplicative two-hidden-layer `relu` neural network witness over `witnessPartition8`: forward map,
exact backprop gradient, `y = f^(1/3)` DPO Bregman smoothness (`L_breg = 5`), and cube-root Taylor bounds. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerBounds

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (logisticResidual)
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss (dpoLoss)
open Paper.Library.Common.LinearAlgebra (vecNormSq)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Multi-Layer `relu` Architecture & Cone Definitions -/

def wVec (a b c d : ℝ) : Fin 4 → ℝ
  | 0 => a | 1 => b | 2 => c | 3 => d

def vec2 (a b : ℝ) : Fin 2 → ℝ
  | 0 => a | 1 => b

def relu (z : ℝ) : ℝ := max 0 z

def reluSlope (z : ℝ) : ℝ := if 0 < z then 1 else 0

def xInp (i : Fin 8) : Fin 2 → ℝ :=
  if i.val < 4 then vec2 (3 / 2) (1 / 2) else vec2 (1 / 2) (3 / 2)

def z1Net (θ : Fin 4 → ℝ) (i : Fin 8) : ℝ := θ 2 * xInp i 0 + θ 3 * xInp i 1

def h1Net (θ : Fin 4 → ℝ) (i : Fin 8) : ℝ := relu (z1Net θ i)

def z2Net (θ : Fin 4 → ℝ) (i : Fin 8) : ℝ := θ 1 * h1Net θ i

def h2Net (θ : Fin 4 → ℝ) (i : Fin 8) : ℝ := relu (z2Net θ i)

def fNet (θ : Fin 4 → ℝ) (i : Fin 8) : ℝ := θ 0 * h2Net θ i

def gRaw (i : Fin 8) (θ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let s1 := reluSlope (z1Net θ i)
  let s2 := reluSlope (z2Net θ i)
  (-(logisticResidual (fNet θ i))) •
    wVec (h2Net θ i) (θ 0 * s2 * h1Net θ i)
      (θ 0 * s2 * θ 1 * s1 * xInp i 0) (θ 0 * s2 * θ 1 * s1 * xInp i 1)

def StateInv (θ : Fin 4 → ℝ) : Prop :=
  θ 0 = θ 1 ∧ 1 ≤ θ 0 ∧ 1 ≤ θ 2 ∧ 1 ≤ θ 3 ∧ |θ 2 - θ 3| ≤ 1 / 2 ∧
  (1 / 2 : ℝ) * (θ 0) ^ 2 ≤ (θ 2) ^ 2 + (θ 3) ^ 2 ∧ (θ 2) ^ 2 + (θ 3) ^ 2 ≤ 2 * (θ 0) ^ 2

def InCone (θ : Fin 4 → ℝ) : Prop :=
  θ 0 = θ 1 ∧ 1 ≤ θ 0 ∧ 1 ≤ θ 2 ∧ 1 ≤ θ 3 ∧
  θ 0 / 4 ≤ θ 2 ∧ θ 2 ≤ 2 * θ 0 ∧ θ 0 / 4 ≤ θ 3 ∧ θ 3 ≤ 2 * θ 0

def piCone (θ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let w := max 1 ((θ 0 + θ 1) / 2)
  let lo := max 1 (w / 4)
  let u := min (2 * w) (max lo (θ 2))
  let v := min (2 * w) (max lo (θ 3))
  wVec w w u v

def cbrtLoss (y : ℝ) : ℝ := dpoLoss 1 ((max 0 y) ^ 3)

def cbrtGrad (y : ℝ) : ℝ := -3 * (max 0 y) ^ 2 * logisticResidual ((max 0 y) ^ 3)

lemma vecNormSq_four (v : Fin 4 → ℝ) :
    vecNormSq v = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
  simp only [vecNormSq, Fin.sum_univ_four]

lemma frobSq_col8_le (f : Fin 8 → ℝ) {B : ℝ} (h : ∀ i : Fin 8, |f i| ≤ B) :
    ∑ i : Fin 8, (f i) ^ 2 ≤ 8 * B ^ 2 := by
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => by
    have hi := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    rwa [sq_abs] at hi
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] using hs

/-! ## Section 2 — Elementary Exponential, Logistic & Cube-Root Bounds -/

lemma logisticResidual_bounds (x : ℝ) : 0 < logisticResidual x ∧ logisticResidual x < 1 :=
  ⟨div_pos zero_lt_one (by positivity),
   (div_lt_one (by positivity)).mpr (by linarith only [Real.exp_pos x])⟩

lemma logisticResidual_antitone {a b : ℝ} (hab : a ≤ b) :
    logisticResidual b ≤ logisticResidual a :=
  div_le_div_of_nonneg_left zero_le_one (by positivity)
    (by linarith only [Real.exp_le_exp.mpr hab])

lemma logisticResidual_strictAnti {a b : ℝ} (hab : a < b) :
    logisticResidual b < logisticResidual a :=
  div_lt_div_of_pos_left zero_lt_one (by positivity)
    (by linarith only [Real.exp_lt_exp.mpr hab])

lemma logisticResidual_sub_le {a b : ℝ} (hab : a ≤ b) :
    logisticResidual a - logisticResidual b ≤ logisticResidual a * (b - a) := by
  have hda : 0 < 1 + Real.exp a := by positivity
  have hdb : 0 < 1 + Real.exp b := by positivity
  have hba : Real.exp (-(b - a)) * Real.exp b = Real.exp a := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hdiff : logisticResidual a - logisticResidual b =
      logisticResidual a * (1 - Real.exp (-(b - a))) * (Real.exp b / (1 + Real.exp b)) := by
    unfold logisticResidual
    field_simp [hda.ne', hdb.ne']
    linarith only [hba]
  have h1 : 1 - Real.exp (-(b - a)) ≤ b - a := by
    linarith only [Real.add_one_le_exp (-(b - a))]
  have h1n : 0 ≤ 1 - Real.exp (-(b - a)) := by
    linarith only [Real.exp_le_one_iff.mpr (show -(b - a) ≤ 0 by linarith only [hab])]
  have h2 : Real.exp b / (1 + Real.exp b) ≤ 1 := (div_le_one hdb).mpr (by linarith only [])
  have ha0 : 0 ≤ logisticResidual a := (logisticResidual_bounds a).1.le
  rw [hdiff]
  calc logisticResidual a * (1 - Real.exp (-(b - a))) * (Real.exp b / (1 + Real.exp b))
      ≤ logisticResidual a * (1 - Real.exp (-(b - a))) * 1 :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg ha0 h1n)
    _ ≤ logisticResidual a * (b - a) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left h1 ha0

lemma exp_ge_quad {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

lemma exp_ge_cubic {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

lemma mul_logisticResidual_le_third {f : ℝ} (hf : 0 ≤ f) : f * logisticResidual f ≤ 1 / 3 := by
  have hd : 0 < 1 + Real.exp f := by positivity
  unfold logisticResidual
  rw [mul_one_div, div_le_iff₀ hd]
  nlinarith only [exp_ge_quad hf, sq_nonneg (f - 2)]

lemma sq_mul_logisticResidual_le_one {f : ℝ} (hf : 0 ≤ f) : f ^ 2 * logisticResidual f ≤ 1 := by
  have hd : 0 < 1 + Real.exp f := by positivity
  unfold logisticResidual
  rw [mul_one_div, div_le_iff₀ hd, one_mul]
  have hcub := exp_ge_cubic hf
  have hq : 0 ≤ f * (1 - f / 2 + f ^ 2 / 6) :=
    mul_nonneg hf (by nlinarith only [sq_nonneg (f - 3 / 2)])
  ring_nf at hq ⊢
  linarith only [hcub, hq]

lemma pow4_mul_logisticResidual_cube_le {z : ℝ} (hz : 0 ≤ z) :
    z ^ 4 * logisticResidual (z ^ 3) ≤ 2 / 3 := by
  have hd : 0 < 1 + Real.exp (z ^ 3) := by positivity
  have hq := exp_ge_quad (pow_nonneg hz 3)
  rw [← pow_mul] at hq
  have hfac : z ^ 6 - 3 * z ^ 4 + 4 = (z ^ 2 - 2) ^ 2 * (z ^ 2 + 1) := by ring
  have ham : 3 * z ^ 4 ≤ 4 + z ^ 6 := by
    nlinarith only [hfac, mul_nonneg (sq_nonneg (z ^ 2 - 2)) (show 0 ≤ z ^ 2 + 1 by positivity)]
  unfold logisticResidual
  rw [mul_one_div, div_le_iff₀ hd]
  nlinarith only [hq, ham, pow_nonneg hz 3]

lemma dpoLoss_one_nonneg (x : ℝ) : 0 ≤ dpoLoss 1 x :=
  Real.log_nonneg (by linarith only [Real.exp_pos (-1 * x)])

lemma dpoLoss_one_sub_le_mul_residual {a b : ℝ} (_hab : a ≤ b) :
    dpoLoss 1 a - dpoLoss 1 b ≤ logisticResidual a * (b - a) := by
  let r := logisticResidual a
  let u := b - a
  have hr0 : 0 < r := (logisticResidual_bounds a).1
  have hr1 : r < 1 := (logisticResidual_bounds a).2
  have hd : 0 < 1 + Real.exp a := by positivity
  have hZa : 0 < 1 + Real.exp (-a) := by positivity
  have hZb : 0 < 1 + Real.exp (-b) := by positivity
  have h1 : 1 + r * u ≤ Real.exp (r * u) := by
    linarith only [Real.add_one_le_exp (r * u)]
  have h2 : 1 - (1 - r) * u ≤ Real.exp (-(1 - r) * u) := by
    linarith only [Real.add_one_le_exp (-(1 - r) * u)]
  have hcv : 1 ≤ (1 - r) * Real.exp (r * u) + r * Real.exp (-(1 - r) * u) := by
    nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - r by linarith only [hr1]),
      mul_le_mul_of_nonneg_left h2 hr0.le]
  have hmul := mul_le_mul_of_nonneg_left hcv (Real.exp_pos (-r * u)).le
  have hrw : Real.exp (-r * u) * ((1 - r) * Real.exp (r * u) + r * Real.exp (-(1 - r) * u)) =
      1 - r + r * Real.exp (-u) := by
    rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-r * u)) (1 - r), mul_assoc, ← Real.exp_add,
      show -r * u + r * u = 0 by ring, Real.exp_zero, mul_one, ← mul_assoc,
      mul_comm (Real.exp (-r * u)) r, mul_assoc, ← Real.exp_add,
      show -r * u + -(1 - r) * u = -u by ring]
  rw [mul_one, hrw] at hmul
  have hr_eq : Real.exp (-a) / (1 + Real.exp (-a)) = r := by
    dsimp only [r, logisticResidual]
    rw [div_eq_div_iff hZa.ne' hd.ne', mul_add, mul_one, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero]
    ring
  have hrat : (1 + Real.exp (-b)) / (1 + Real.exp (-a)) = 1 - r + r * Real.exp (-u) := by
    rw [← hr_eq, show -b = -a + -u by dsimp only [u]; ring, Real.exp_add]
    field_simp [hZa.ne']
    ring
  have hlog : -r * u ≤ dpoLoss 1 b - dpoLoss 1 a := by
    have hle := Real.log_le_log (Real.exp_pos (-r * u)) (hrat ▸ hmul)
    rw [Real.log_exp, Real.log_div hZb.ne' hZa.ne'] at hle
    unfold dpoLoss
    rw [show (-1 : ℝ) * b = -b by ring, show (-1 : ℝ) * a = -a by ring]
    exact hle
  linarith only [hlog]

lemma dpoLoss_one_add_le_quad_residual (a : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    dpoLoss 1 (a + u) ≤
      dpoLoss 1 a - logisticResidual a * u + (1 / 2 : ℝ) * logisticResidual a * u ^ 2 := by
  let r := logisticResidual a
  have hr0 : 0 < r := (logisticResidual_bounds a).1
  have hd : 0 < 1 + Real.exp a := by positivity
  have hZa : 0 < 1 + Real.exp (-a) := by positivity
  have hZu : 0 < 1 + Real.exp (-(a + u)) := by positivity
  have hr_eq : Real.exp (-a) / (1 + Real.exp (-a)) = r := by
    dsimp only [r, logisticResidual]
    rw [div_eq_div_iff hZa.ne' hd.ne', mul_add, mul_one, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero]
    ring
  have hrat : (1 + Real.exp (-(a + u))) / (1 + Real.exp (-a)) = 1 - r * (1 - Real.exp (-u)) := by
    rw [← hr_eq, show -(a + u) = -a + -u by ring, Real.exp_add]
    field_simp [hZa.ne']
    ring
  have hlog : dpoLoss 1 (a + u) - dpoLoss 1 a ≤ -r * (1 - Real.exp (-u)) := by
    unfold dpoLoss
    rw [show (-1 : ℝ) * (a + u) = -(a + u) by ring, show (-1 : ℝ) * a = -a by ring,
      ← Real.log_div hZu.ne' hZa.ne', hrat]
    linarith only [Real.log_le_sub_one_of_pos (hrat ▸ div_pos hZu hZa)]
  have h1 : Real.exp (-u) ≤ (1 + u + u ^ 2 / 2)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by nlinarith only [hu, sq_nonneg u]) (exp_ge_quad hu)
  have h2 : (1 + u + u ^ 2 / 2)⁻¹ ≤ 1 - u + u ^ 2 / 2 :=
    (inv_le_iff_one_le_mul₀ (by nlinarith only [hu, sq_nonneg u])).mpr
      (by nlinarith only [pow_nonneg hu 4,
        show (1 + u + u ^ 2 / 2) * (1 - u + u ^ 2 / 2) = 1 + u ^ 4 / 4 by ring])
  nlinarith only [hlog, mul_le_mul_of_nonneg_left (h1.trans h2) hr0.le]

lemma dpoLoss_one_zero_le_one : dpoLoss 1 0 ≤ 1 := by
  unfold dpoLoss
  rw [show (-1 : ℝ) * 0 = 0 by ring, Real.exp_zero]
  linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 by norm_num)]

lemma cbrtLoss_quad_upper (y Δ : ℝ) :
    cbrtLoss (y + Δ) ≤ cbrtLoss y + cbrtGrad y * Δ + 20 * Δ ^ 2 := by
  by_cases hy : 0 ≤ y
  · unfold cbrtLoss cbrtGrad
    rw [max_eq_right hy]
    by_cases hyd : 0 ≤ y + Δ
    · rw [max_eq_right hyd]
      by_cases hΔ : 0 ≤ Δ
      · by_cases hdy : Δ ≤ y
        · let u := (y + Δ) ^ 3 - y ^ 3
          have hu_eq : u = 3 * y ^ 2 * Δ + 3 * y * Δ ^ 2 + Δ ^ 3 := by dsimp only [u]; ring
          have hu_nn : 0 ≤ u := by rw [hu_eq]; positivity
          have hu_le : u ≤ 7 * y ^ 2 * Δ := by
            rw [hu_eq]
            have h1 : y * Δ ^ 2 ≤ y ^ 2 * Δ := by
              nlinarith only [mul_nonneg (sub_nonneg.mpr hdy) (mul_nonneg hy hΔ)]
            have h2 : Δ ^ 3 ≤ y * Δ ^ 2 := by
              nlinarith only [mul_nonneg (sub_nonneg.mpr hdy) (sq_nonneg Δ)]
            linarith only [h1, h2]
          have hq := dpoLoss_one_add_le_quad_residual (y ^ 3) hu_nn
          rw [show y ^ 3 + u = (y + Δ) ^ 3 by dsimp only [u]; ring] at hq
          have hr0 := (logisticResidual_bounds (y ^ 3)).1.le
          have hlin : -logisticResidual (y ^ 3) * u ≤
              -3 * y ^ 2 * logisticResidual (y ^ 3) * Δ := by
            have hge : 3 * y ^ 2 * Δ ≤ u := by
              rw [hu_eq]
              linarith only [mul_nonneg hy (sq_nonneg Δ), pow_nonneg hΔ 3]
            nlinarith only [mul_le_mul_of_nonneg_left hge hr0]
          have hu2 : u ^ 2 ≤ 49 * y ^ 4 * Δ ^ 2 := by
            have hp := pow_le_pow_left₀ hu_nn hu_le 2
            ring_nf at hp ⊢
            exact hp
          have hquad : (1 / 2 : ℝ) * logisticResidual (y ^ 3) * u ^ 2 ≤ 20 * Δ ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hu2
              (show 0 ≤ (1 / 2 : ℝ) * logisticResidual (y ^ 3) by positivity)
            have h2 := mul_le_mul_of_nonneg_right (pow4_mul_logisticResidual_cube_le hy) (sq_nonneg Δ)
            have hrew : (1 / 2 : ℝ) * logisticResidual (y ^ 3) * (49 * y ^ 4 * Δ ^ 2) =
                (49 / 2 : ℝ) * (y ^ 4 * logisticResidual (y ^ 3) * Δ ^ 2) := by ring
            rw [hrew] at h1
            linarith only [h1, h2, sq_nonneg Δ]
          linarith only [hq, hlin, hquad]
        · push Not at hdy
          have hdec : dpoLoss 1 ((y + Δ) ^ 3) ≤ dpoLoss 1 (y ^ 3) := by
            have hpow_le : y ^ 3 ≤ (y + Δ) ^ 3 :=
              pow_le_pow_left₀ hy (by linarith only [hΔ]) 3
            have hexp_le : Real.exp (-1 * (y + Δ) ^ 3) ≤ Real.exp (-1 * y ^ 3) :=
              Real.exp_le_exp.mpr (by linarith only [hpow_le])
            exact Real.log_le_log (by positivity) (by linarith only [hexp_le])
          have hyr : y * logisticResidual (y ^ 3) ≤ 1 := by
            by_cases hy1 : y ≤ 1
            · nlinarith only [(logisticResidual_bounds (y ^ 3)).2, hy, hy1]
            · push Not at hy1
              have hyy3 : y ≤ y ^ 3 := by nlinarith only [hy1, sq_nonneg (y - 1)]
              have hd : 0 < 1 + Real.exp (y ^ 3) := by positivity
              unfold logisticResidual
              rw [mul_one_div, div_le_iff₀ hd, one_mul]
              linarith only [Real.add_one_le_exp (y ^ 3), hyy3]
          have h1 : y ^ 2 * logisticResidual (y ^ 3) * Δ ≤
              (y * logisticResidual (y ^ 3)) * Δ ^ 2 := by
            have hm := mul_le_mul_of_nonneg_left hdy.le
              (mul_nonneg (mul_nonneg hy (logisticResidual_bounds (y ^ 3)).1.le) hΔ)
            have hrew : y * logisticResidual (y ^ 3) * Δ * y =
                y ^ 2 * logisticResidual (y ^ 3) * Δ := by ring
            have hrew2 : y * logisticResidual (y ^ 3) * Δ * Δ =
                (y * logisticResidual (y ^ 3)) * Δ ^ 2 := by ring
            rw [hrew, hrew2] at hm
            exact hm
          have h2 : (y * logisticResidual (y ^ 3)) * Δ ^ 2 ≤ 1 * Δ ^ 2 :=
            mul_le_mul_of_nonneg_right hyr (sq_nonneg Δ)
          have h3 : -3 * y ^ 2 * logisticResidual (y ^ 3) * Δ =
              -(3 * (y ^ 2 * logisticResidual (y ^ 3) * Δ)) := by ring
          linarith only [hdec, h1, h2, h3, sq_nonneg Δ]
      · push Not at hΔ
        let s := -Δ
        let z := y + Δ
        have hs : 0 < s := by dsimp only [s]; linarith only [hΔ]
        have hz : 0 ≤ z := hyd
        have hzy : z ≤ y := by dsimp only [z]; linarith only [hΔ]
        have hs_eq : Δ = -s := by dsimp only [s]; ring
        by_cases hsy : y ≤ 4 * s
        · have hg_nn : 0 ≤ -3 * y ^ 2 * logisticResidual (y ^ 3) * Δ := by
            rw [hs_eq, show -3 * y ^ 2 * logisticResidual (y ^ 3) * -s =
              3 * y ^ 2 * s * logisticResidual (y ^ 3) by ring]
            exact mul_nonneg (by positivity) (logisticResidual_bounds (y ^ 3)).1.le
          by_cases hs1 : 1 / 4 ≤ s
          · have hsub : dpoLoss 1 (z ^ 3) - dpoLoss 1 (y ^ 3) ≤ 1 := by
              have h0 : dpoLoss 1 (z ^ 3) ≤ dpoLoss 1 0 := by
                have hexp : Real.exp (-1 * z ^ 3) ≤ Real.exp (-1 * 0) :=
                  Real.exp_le_exp.mpr (by nlinarith only [pow_nonneg hz 3])
                exact Real.log_le_log (by positivity) (by linarith only [hexp])
              linarith only [h0, dpoLoss_one_zero_le_one, dpoLoss_one_nonneg (y ^ 3)]
            nlinarith only [hsub, hg_nn, sq_nonneg (s - 1 / 4), hs1]
          · push Not at hs1
            have hsub := dpoLoss_one_sub_le_mul_residual (pow_le_pow_left₀ hz hzy 3)
            have hr1 := (logisticResidual_bounds (z ^ 3)).2.le
            have hdiff_le : y ^ 3 - z ^ 3 ≤ 64 * s ^ 3 := by
              have hp := pow_le_pow_left₀ hy hsy 3
              rw [mul_pow] at hp
              norm_num at hp
              nlinarith only [hp, pow_nonneg hz 3]
            have hss : 64 * s ^ 3 ≤ 16 * s ^ 2 := by nlinarith only [hs1, sq_nonneg s]
            nlinarith only [hsub, hg_nn, mul_le_mul_of_nonneg_right hr1
              (sub_nonneg.mpr (pow_le_pow_left₀ hz hzy 3)), hdiff_le, hss, sq_nonneg s]
        · push Not at hsy
          have hy_lt : 3 * y ≤ 4 * z := by dsimp only [z]; linarith only [hsy]
          have hsub := dpoLoss_one_sub_le_mul_residual (pow_le_pow_left₀ hz hzy 3)
          have hdiff_eq : y ^ 3 - z ^ 3 = 3 * y ^ 2 * s - 3 * y * s ^ 2 + s ^ 3 := by
            dsimp only [z, s]; ring
          have hdiff_le : y ^ 3 - z ^ 3 ≤ 3 * y ^ 2 * s := by
            rw [hdiff_eq]
            nlinarith only [hsy, sq_nonneg s, hs]
          have hrlip := logisticResidual_sub_le (pow_le_pow_left₀ hz hzy 3)
          have hr_step : logisticResidual (z ^ 3) - logisticResidual (y ^ 3) ≤
              logisticResidual (z ^ 3) * (3 * y ^ 2 * s) :=
            hrlip.trans (mul_le_mul_of_nonneg_left hdiff_le (logisticResidual_bounds (z ^ 3)).1.le)
          have hmain : dpoLoss 1 (z ^ 3) - dpoLoss 1 (y ^ 3) -
              (-3 * y ^ 2 * logisticResidual (y ^ 3) * Δ) ≤
              9 * y ^ 4 * logisticResidual (z ^ 3) * s ^ 2 := by
            have hr0 := (logisticResidual_bounds (z ^ 3)).1.le
            rw [hs_eq]
            nlinarith only [hsub, mul_le_mul_of_nonneg_left hdiff_le hr0,
              mul_le_mul_of_nonneg_left hr_step (show 0 ≤ 3 * y ^ 2 * s by positivity)]
          have hy4 : y ^ 4 ≤ (16 / 5 : ℝ) * z ^ 4 := by
            have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * y) hy_lt 4
            rw [mul_pow, mul_pow] at hp
            norm_num at hp
            nlinarith only [hp, pow_nonneg hz 4]
          have hz4 := pow4_mul_logisticResidual_cube_le hz
          have hbd : 9 * y ^ 4 * logisticResidual (z ^ 3) ≤ 20 := by
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hy4 (by norm_num : (0 : ℝ) ≤ 9))
              (logisticResidual_bounds (z ^ 3)).1.le
            have hrew : 9 * ((16 / 5 : ℝ) * z ^ 4) * logisticResidual (z ^ 3) =
                (144 / 5 : ℝ) * (z ^ 4 * logisticResidual (z ^ 3)) := by ring
            rw [hrew] at h1
            linarith only [h1, hz4]
          nlinarith only [hmain, mul_le_mul_of_nonneg_right hbd (sq_nonneg s)]
    · push Not at hyd
      rw [max_eq_left hyd.le]
      let s := -Δ
      have hs : 0 < s := by dsimp only [s]; linarith only [hy, hyd]
      have hys : y ≤ s := by dsimp only [s]; linarith only [hyd]
      have hg_nn : 0 ≤ -3 * y ^ 2 * logisticResidual (y ^ 3) * Δ := by
        rw [show Δ = -s by dsimp only [s]; ring,
          show -3 * y ^ 2 * logisticResidual (y ^ 3) * -s =
            3 * y ^ 2 * s * logisticResidual (y ^ 3) by ring]
        exact mul_nonneg (by positivity) (logisticResidual_bounds (y ^ 3)).1.le
      rw [zero_pow (by norm_num : 3 ≠ 0),
        show Δ ^ 2 = s ^ 2 by rw [show Δ = -s by dsimp only [s]; ring]; ring]
      by_cases hs1 : 1 / 4 ≤ s
      · have hs2 : 1 ≤ 20 * s ^ 2 := by nlinarith only [hs1, sq_nonneg (s - 1 / 4)]
        linarith only [dpoLoss_one_zero_le_one, dpoLoss_one_nonneg (y ^ 3), hg_nn, hs2]
      · push Not at hs1
        have hsub := dpoLoss_one_sub_le_mul_residual (pow_nonneg hy 3)
        have hr1 := (logisticResidual_bounds 0).2.le
        have hys3 : y ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hy hys 3
        have hs3_le : s ^ 3 ≤ s ^ 2 := by nlinarith only [hs1, sq_nonneg s]
        have hlin : logisticResidual 0 * (y ^ 3 - 0) ≤ y ^ 3 := by
          nlinarith only [hr1, pow_nonneg hy 3]
        linarith only [hsub, hg_nn, hlin, hys3, hs3_le, sq_nonneg s]
  · push Not at hy
    unfold cbrtLoss cbrtGrad
    rw [max_eq_left hy.le, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0)]
    have hnn : 0 ≤ (max 0 (y + Δ)) ^ 3 := pow_nonneg (le_max_left 0 _) 3
    have hdec : dpoLoss 1 ((max 0 (y + Δ)) ^ 3) ≤ dpoLoss 1 0 := by
      have hexp : Real.exp (-1 * (max 0 (y + Δ)) ^ 3) ≤ Real.exp (-1 * 0) :=
        Real.exp_le_exp.mpr (by linarith only [hnn])
      exact Real.log_le_log (by positivity) (by linarith only [hexp])
    simp only [mul_zero, zero_mul, add_zero]
    linarith only [hdec, sq_nonneg Δ]

lemma dpoLoss_one_two_gt_tenth : (1 / 10 : ℝ) < dpoLoss 1 2 := by
  have he2 : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hinv : (1 / 8 : ℝ) < Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 2)]
    linarith only [he2]
  have hlog98 : (1 / 9 : ℝ) ≤ Real.log (9 / 8) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 9 by norm_num)
    rw [show (8 / 9 : ℝ) = (9 / 8 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
    linarith only [h]
  have hd2 : Real.log (9 / 8) < dpoLoss 1 2 :=
    Real.log_lt_log (by norm_num) (by rw [show (-1 : ℝ) * 2 = -2 by norm_num]; linarith only [hinv])
  linarith only [hlog98, hd2]

lemma logisticResidual_ge_of_dpoLoss_gt {f ε : ℝ} (hε : 0 < ε) (hlt : ε < dpoLoss 1 f) :
    ε / (1 + ε) ≤ logisticResidual f := by
  have hexp_gt : ε < Real.exp (-f) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + Real.exp (-1 * f) by positivity)
    unfold dpoLoss at hlt
    rw [show (-1 : ℝ) * f = -f by ring] at h1 hlt
    linarith only [h1, hlt]
  rw [Real.exp_neg] at hexp_gt
  have h1 := mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos f)
  rw [inv_mul_cancel₀ (Real.exp_pos f).ne'] at h1
  have hlt1 : Real.exp f < 1 / ε := (lt_div_iff₀ hε).mpr (by linarith only [h1])
  have hdiv : (1 + ε) / ε = 1 + 1 / ε := by field_simp [hε.ne']; ring
  dsimp only [logisticResidual]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [(lt_div_iff₀ hε).mp (by linarith only [hlt1, hdiv] : 1 + Real.exp f < (1 + ε) / ε)]

lemma dpoLoss_one_lt_implies_gt {a b : ℝ} (h : dpoLoss 1 a < dpoLoss 1 b) : b < a := by
  by_contra hle
  push Not at hle
  have hexp : Real.exp (-1 * b) ≤ Real.exp (-1 * a) := Real.exp_le_exp.mpr (by linarith only [hle])
  have hlog : Real.log (1 + Real.exp (-1 * b)) ≤ Real.log (1 + Real.exp (-1 * a)) :=
    Real.log_le_log (by positivity) (by linarith only [hexp])
  unfold dpoLoss at h
  linarith only [h, hlog]

lemma cbrt_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma cbrt_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b - a ≤ (b ^ 3 - a ^ 3) / (3 * a ^ 2) := by
  rw [le_div_iff₀ (by positivity), show b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + a * b + a ^ 2) by ring]
  have hdiff : b ^ 2 + a * b + a ^ 2 - 3 * a ^ 2 = (b - a) * (b + 2 * a) := by ring
  nlinarith only [hdiff, mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b + 2 * a by linarith only [ha, hab]),
    sub_nonneg.mpr hab]

lemma cbrt_secant_err {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb2 : b ≤ 2 * a) :
    0 ≤ (b ^ 3 - a ^ 3) / (3 * a ^ 2) - (b - a) ∧
    (b ^ 3 - a ^ 3) / (3 * a ^ 2) - (b - a) ≤ (2 / 9 : ℝ) * (b ^ 3 - a ^ 3) ^ 2 / a ^ 5 := by
  have heq : (b ^ 3 - a ^ 3) / (3 * a ^ 2) - (b - a) =
      (b - a) ^ 2 * (b + 2 * a) / (3 * a ^ 2) := by
    field_simp [ha.ne']
    ring
  rw [heq]
  refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [ha, hab])) (by positivity), ?_⟩
  have hba_sq : (b - a) ^ 2 ≤ ((b ^ 3 - a ^ 3) / (3 * a ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith only [hab]) (cbrt_sub_le ha hab) 2
  have hmul : (b - a) ^ 2 * (b + 2 * a) ≤ ((b ^ 3 - a ^ 3) / (3 * a ^ 2)) ^ 2 * (4 * a) :=
    mul_le_mul hba_sq (by linarith only [hb2]) (by linarith only [ha, hab]) (by positivity)
  have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ 3 * a ^ 2 by positivity)
  have hrw : ((b ^ 3 - a ^ 3) / (3 * a ^ 2)) ^ 2 * (4 * a) / (3 * a ^ 2) =
      (4 / 27 : ℝ) * (b ^ 3 - a ^ 3) ^ 2 / a ^ 5 := by
    field_simp [ha.ne']
    ring
  rw [hrw] at hdiv
  exact hdiv.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (pow_nonneg ha.le 5))

lemma half_sq_le_cbrt_sq {w f : ℝ} (hw : 0 ≤ w) (hf : (2 / 3 : ℝ) * w ^ 3 ≤ f) :
    (1 / 2 : ℝ) * w ^ 2 ≤ (f ^ ((1 : ℝ) / 3)) ^ 2 := by
  have hf0 : 0 ≤ f := by nlinarith only [pow_nonneg hw 3, hf]
  have hpow : ((1 / 2 : ℝ) * w ^ 2) ^ 3 ≤ ((f ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 := by
    rw [show ((f ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 = ((f ^ ((1 : ℝ) / 3)) ^ 3) ^ 2 by ring, cbrt_cube hf0]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (2 / 3 : ℝ) * w ^ 3) hf 2
    rw [mul_pow, ← pow_mul] at hp ⊢
    norm_num at hp ⊢
    nlinarith only [hp, pow_nonneg hw 6]
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (sq_nonneg _) hpow

lemma half_pow5_le_cbrt_pow5 {w f : ℝ} (hw : 0 ≤ w) (hf : (2 / 3 : ℝ) * w ^ 3 ≤ f) :
    (1 / 2 : ℝ) * w ^ 5 ≤ (f ^ ((1 : ℝ) / 3)) ^ 5 := by
  have hf0 : 0 ≤ f := by nlinarith only [pow_nonneg hw 3, hf]
  have hpow : ((1 / 2 : ℝ) * w ^ 5) ^ 3 ≤ ((f ^ ((1 : ℝ) / 3)) ^ 5) ^ 3 := by
    rw [show ((f ^ ((1 : ℝ) / 3)) ^ 5) ^ 3 = ((f ^ ((1 : ℝ) / 3)) ^ 3) ^ 5 by ring, cbrt_cube hf0]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (2 / 3 : ℝ) * w ^ 3) hf 5
    rw [mul_pow, ← pow_mul] at hp ⊢
    norm_num at hp ⊢
    nlinarith only [hp, pow_nonneg hw 15]
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (pow_nonneg (Real.rpow_nonneg hf0 _) 5) hpow

end
end Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerBounds
