module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerBounds

/-! # `EpochHolonomyMultiLayerCone` — Balanced Cone Retraction & Global Cone-Lipschitz Regularity
Pure `(M2)` geometry and Lipschitz bounds for the unbounded positive balanced cone of the
two-hidden-layer `relu` witness: `piCone` retraction, `StateInv ⊆ InCone`, active-cone exact
backprop simplification, and global `L_g = 92` cone-Lipschitz regularity. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerCone

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (logisticResidual)
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerBounds
  (wVec vec2 reluSlope xInp z1Net h1Net z2Net h2Net fNet gRaw StateInv InCone piCone
   vecNormSq_four logisticResidual_bounds logisticResidual_antitone logisticResidual_sub_le
   mul_logisticResidual_le_third sq_mul_logisticResidual_le_one)

noncomputable section
set_option autoImplicit false

lemma stateInv_bounds {θ : Fin 4 → ℝ} (hS : StateInv θ) :
    θ 0 / 3 ≤ θ 2 ∧ θ 2 ≤ (3 / 2 : ℝ) * θ 0 ∧ θ 0 / 3 ≤ θ 3 ∧ θ 3 ≤ (3 / 2 : ℝ) * θ 0 := by
  obtain ⟨_, hw, hu, hv, hdiff, hlo, hhi⟩ := hS
  have habs := abs_le.mp hdiff
  have hu_hi : θ 2 ≤ (3 / 2 : ℝ) * θ 0 := by nlinarith only [hhi, sq_nonneg (θ 3), hw, hu]
  have hv_hi : θ 3 ≤ (3 / 2 : ℝ) * θ 0 := by nlinarith only [hhi, sq_nonneg (θ 2), hw, hv]
  have hu_lo : θ 0 / 3 ≤ θ 2 := by
    have hvu : θ 3 ≤ (3 / 2 : ℝ) * θ 2 := by linarith only [habs.1, hu]
    nlinarith only [hlo, hvu, hu, hv, hw]
  have hv_lo : θ 0 / 3 ≤ θ 3 := by
    have huv : θ 2 ≤ (3 / 2 : ℝ) * θ 3 := by linarith only [habs.2, hv]
    nlinarith only [hlo, huv, hu, hv, hw]
  exact ⟨hu_lo, hu_hi, hv_lo, hv_hi⟩

lemma inCone_of_stateInv {θ : Fin 4 → ℝ} (hS : StateInv θ) : InCone θ := by
  obtain ⟨h0, h1, h2, h3⟩ := stateInv_bounds hS
  exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, by linarith only [h0, hS.2.1],
    by linarith only [h1, hS.2.1], by linarith only [h2, hS.2.1], by linarith only [h3, hS.2.1]⟩

lemma piCone_mem_inCone (θ : Fin 4 → ℝ) : InCone (piCone θ) := by
  dsimp only [InCone, piCone, wVec]
  set w := max 1 ((θ 0 + θ 1) / 2)
  set lo := max 1 (w / 4)
  have hw : 1 ≤ w := le_max_left _ _
  have h1_2w : 1 ≤ 2 * w := by linarith only [hw]
  have hw4_2w : w / 4 ≤ 2 * w := by linarith only [hw]
  refine ⟨rfl, hw,
    le_min h1_2w (le_trans (le_max_left _ _) (le_max_left _ _)),
    le_min h1_2w (le_trans (le_max_left _ _) (le_max_left _ _)),
    le_min hw4_2w (le_trans (le_max_right _ _) (le_max_left _ _)),
    min_le_left _ _,
    le_min hw4_2w (le_trans (le_max_right _ _) (le_max_left _ _)),
    min_le_left _ _⟩

lemma piCone_eq_self_of_inCone {θ : Fin 4 → ℝ} (hC : InCone θ) : piCone θ = θ := by
  obtain ⟨heq, hw, hu, hv, hu_lo, hu_hi, hv_lo, hv_hi⟩ := hC
  ext k
  fin_cases k
  · change max 1 ((θ 0 + θ 1) / 2) = θ 0
    rw [heq, show (θ 1 + θ 1) / 2 = θ 1 by ring, max_eq_right (heq ▸ hw)]
  · change max 1 ((θ 0 + θ 1) / 2) = θ 1
    rw [heq, show (θ 1 + θ 1) / 2 = θ 1 by ring, max_eq_right (heq ▸ hw)]
  · change min (2 * max 1 ((θ 0 + θ 1) / 2))
      (max (max 1 (max 1 ((θ 0 + θ 1) / 2) / 4)) (θ 2)) = θ 2
    rw [heq, show (θ 1 + θ 1) / 2 = θ 1 by ring, max_eq_right (heq ▸ hw),
      max_eq_right (max_le hu (heq ▸ hu_lo)), min_eq_right (heq ▸ hu_hi)]
  · change min (2 * max 1 ((θ 0 + θ 1) / 2))
      (max (max 1 (max 1 ((θ 0 + θ 1) / 2) / 4)) (θ 3)) = θ 3
    rw [heq, show (θ 1 + θ 1) / 2 = θ 1 by ring, max_eq_right (heq ▸ hw),
      max_eq_right (max_le hv (heq ▸ hv_lo)), min_eq_right (heq ▸ hv_hi)]

private lemma abs_max_sub_le (a b c d : ℝ) : |max a b - max c d| ≤ max |a - c| |b - d| := by
  rw [abs_le]
  have h1 := abs_le.mp (le_max_left |a - c| |b - d|)
  have h2 := abs_le.mp (le_max_right |a - c| |b - d|)
  constructor
  · have hm : max c d ≤ max a b + max |a - c| |b - d| :=
      max_le (by linarith only [h1.1, le_max_left a b]) (by linarith only [h2.1, le_max_right a b])
    linarith only [hm]
  · have hm : max a b ≤ max c d + max |a - c| |b - d| :=
      max_le (by linarith only [h1.2, le_max_left c d]) (by linarith only [h2.2, le_max_right c d])
    linarith only [hm]

private lemma abs_min_sub_le (a b c d : ℝ) : |min a b - min c d| ≤ max |a - c| |b - d| := by
  rw [abs_le]
  have h1 := abs_le.mp (le_max_left |a - c| |b - d|)
  have h2 := abs_le.mp (le_max_right |a - c| |b - d|)
  constructor
  · have hm : min c d - max |a - c| |b - d| ≤ min a b :=
      le_min (by linarith only [h1.1, min_le_left c d]) (by linarith only [h2.1, min_le_right c d])
    linarith only [hm]
  · have hm : min a b - max |a - c| |b - d| ≤ min c d :=
      le_min (by linarith only [h1.2, min_le_left a b]) (by linarith only [h2.2, min_le_right a b])
    linarith only [hm]

lemma piCone_l1_lip (θ₁ θ₂ : Fin 4 → ℝ) :
    |piCone θ₁ 0 - piCone θ₂ 0| + |piCone θ₁ 2 - piCone θ₂ 2| + |piCone θ₁ 3 - piCone θ₂ 3| ≤
      4 * vecNorm (θ₁ - θ₂) := by
  have hw : |piCone θ₁ 0 - piCone θ₂ 0| ≤ (|θ₁ 0 - θ₂ 0| + |θ₁ 1 - θ₂ 1|) / 2 := by
    have h1 := abs_max_sub_le 1 ((θ₁ 0 + θ₁ 1) / 2) 1 ((θ₂ 0 + θ₂ 1) / 2)
    rw [show |(1 : ℝ) - 1| = 0 by norm_num,
      show max 0 |(θ₁ 0 + θ₁ 1) / 2 - (θ₂ 0 + θ₂ 1) / 2| =
        |(θ₁ 0 + θ₁ 1) / 2 - (θ₂ 0 + θ₂ 1) / 2| from max_eq_right (abs_nonneg _)] at h1
    have h2 : |(θ₁ 0 + θ₁ 1) / 2 - (θ₂ 0 + θ₂ 1) / 2| ≤ (|θ₁ 0 - θ₂ 0| + |θ₁ 1 - θ₂ 1|) / 2 := by
      rw [show (θ₁ 0 + θ₁ 1) / 2 - (θ₂ 0 + θ₂ 1) / 2 =
          ((θ₁ 0 - θ₂ 0) + (θ₁ 1 - θ₂ 1)) / 2 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    exact h1.trans h2
  have hcoord : ∀ (k : Fin 4),
      |min (2 * piCone θ₁ 0) (max (max 1 (piCone θ₁ 0 / 4)) (θ₁ k)) -
       min (2 * piCone θ₂ 0) (max (max 1 (piCone θ₂ 0 / 4)) (θ₂ k))| ≤
      2 * |piCone θ₁ 0 - piCone θ₂ 0| + |θ₁ k - θ₂ k| := fun k => by
    have hlo : |max 1 (piCone θ₁ 0 / 4) - max 1 (piCone θ₂ 0 / 4)| ≤
        |piCone θ₁ 0 - piCone θ₂ 0| / 4 := by
      have h := abs_max_sub_le 1 (piCone θ₁ 0 / 4) 1 (piCone θ₂ 0 / 4)
      rw [show |(1 : ℝ) - 1| = 0 by norm_num,
        show max 0 |piCone θ₁ 0 / 4 - piCone θ₂ 0 / 4| =
          |piCone θ₁ 0 / 4 - piCone θ₂ 0 / 4| from max_eq_right (abs_nonneg _),
        show piCone θ₁ 0 / 4 - piCone θ₂ 0 / 4 = (piCone θ₁ 0 - piCone θ₂ 0) / 4 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
      exact h
    have hhi : |2 * piCone θ₁ 0 - 2 * piCone θ₂ 0| = 2 * |piCone θ₁ 0 - piCone θ₂ 0| := by
      rw [show 2 * piCone θ₁ 0 - 2 * piCone θ₂ 0 = 2 * (piCone θ₁ 0 - piCone θ₂ 0) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hm := abs_max_sub_le (max 1 (piCone θ₁ 0 / 4)) (θ₁ k)
      (max 1 (piCone θ₂ 0 / 4)) (θ₂ k)
    have hmn := abs_min_sub_le (2 * piCone θ₁ 0) (max (max 1 (piCone θ₁ 0 / 4)) (θ₁ k))
      (2 * piCone θ₂ 0) (max (max 1 (piCone θ₂ 0 / 4)) (θ₂ k))
    rw [hhi] at hmn
    have hm_le : max |max 1 (piCone θ₁ 0 / 4) - max 1 (piCone θ₂ 0 / 4)| |θ₁ k - θ₂ k| ≤
        2 * |piCone θ₁ 0 - piCone θ₂ 0| + |θ₁ k - θ₂ k| :=
      max_le (by linarith only [hlo, abs_nonneg (piCone θ₁ 0 - piCone θ₂ 0),
        abs_nonneg (θ₁ k - θ₂ k)])
        (by linarith only [abs_nonneg (piCone θ₁ 0 - piCone θ₂ 0)])
    exact hmn.trans (max_le (by linarith only [abs_nonneg (θ₁ k - θ₂ k)]) (hm.trans hm_le))
  have hl1 : |piCone θ₁ 0 - piCone θ₂ 0| + |piCone θ₁ 2 - piCone θ₂ 2| +
      |piCone θ₁ 3 - piCone θ₂ 3| ≤
      (5 / 2 : ℝ) * |θ₁ 0 - θ₂ 0| + (5 / 2 : ℝ) * |θ₁ 1 - θ₂ 1| +
      |θ₁ 2 - θ₂ 2| + |θ₁ 3 - θ₂ 3| := by
    have hc2 : |piCone θ₁ 2 - piCone θ₂ 2| ≤ 2 * |piCone θ₁ 0 - piCone θ₂ 0| + |θ₁ 2 - θ₂ 2| :=
      hcoord 2
    have hc3 : |piCone θ₁ 3 - piCone θ₂ 3| ≤ 2 * |piCone θ₁ 0 - piCone θ₂ 0| + |θ₁ 3 - θ₂ 3| :=
      hcoord 3
    linarith only [hw, hc2, hc3]
  have hcs : ((5 / 2 : ℝ) * |θ₁ 0 - θ₂ 0| + (5 / 2 : ℝ) * |θ₁ 1 - θ₂ 1| +
      |θ₁ 2 - θ₂ 2| + |θ₁ 3 - θ₂ 3|) ^ 2 ≤ (4 * vecNorm (θ₁ - θ₂)) ^ 2 := by
    rw [mul_pow, sq_vecNorm, vecNormSq_four]
    simp only [Pi.sub_apply]
    rw [← sq_abs (θ₁ 0 - θ₂ 0), ← sq_abs (θ₁ 1 - θ₂ 1),
      ← sq_abs (θ₁ 2 - θ₂ 2), ← sq_abs (θ₁ 3 - θ₂ 3)]
    nlinarith only [sq_nonneg (|θ₁ 0 - θ₂ 0| - |θ₁ 1 - θ₂ 1|),
      sq_nonneg (|θ₁ 0 - θ₂ 0| - (5 / 2 : ℝ) * |θ₁ 2 - θ₂ 2|),
      sq_nonneg (|θ₁ 0 - θ₂ 0| - (5 / 2 : ℝ) * |θ₁ 3 - θ₂ 3|),
      sq_nonneg (|θ₁ 1 - θ₂ 1| - (5 / 2 : ℝ) * |θ₁ 2 - θ₂ 2|),
      sq_nonneg (|θ₁ 1 - θ₂ 1| - (5 / 2 : ℝ) * |θ₁ 3 - θ₂ 3|),
      sq_nonneg (|θ₁ 2 - θ₂ 2| - |θ₁ 3 - θ₂ 3|),
      sq_nonneg (θ₁ 0 - θ₂ 0), sq_nonneg (θ₁ 1 - θ₂ 1),
      sq_nonneg (θ₁ 2 - θ₂ 2), sq_nonneg (θ₁ 3 - θ₂ 3),
      sq_abs (θ₁ 0 - θ₂ 0), sq_abs (θ₁ 1 - θ₂ 1),
      sq_abs (θ₁ 2 - θ₂ 2), sq_abs (θ₁ 3 - θ₂ 3)]
  have hcs' := (Real.sqrt_le_sqrt hcs).trans_eq
    (Real.sqrt_sq (mul_nonneg (by norm_num) (vecNorm_nonneg (θ₁ - θ₂))))
  rw [Real.sqrt_sq (by positivity)] at hcs'
  exact hl1.trans hcs'

private lemma z_lo {p q w u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 2)
    (hu_l : w / 4 ≤ u) (hv_l : w / 4 ≤ v) : w / 2 ≤ p * u + q * v := by
  have hsum : p * (w / 4) + q * (w / 4) = w / 2 := by rw [← add_mul, hpq]; ring
  linarith only [mul_le_mul_of_nonneg_left hu_l hp, mul_le_mul_of_nonneg_left hv_l hq, hsum]

private lemma f1_geom {p q w₁ u₁ v₁ w₂ : ℝ}
    (hp : 1 / 2 ≤ p) (hq : 1 / 2 ≤ q) (hpq : p + q = 2)
    (hw1 : 1 ≤ w₁) (hu1_l : w₁ / 4 ≤ u₁) (hv1_l : w₁ / 4 ≤ v₁)
    (hw2 : 1 ≤ w₂) (hr2 : w₂ ≤ (5 / 4 : ℝ) * w₁) :
    let f₁ := w₁ ^ 2 * (p * u₁ + q * v₁)
    0 ≤ p * u₁ + q * v₁ ∧ w₁ ^ 3 / 2 ≤ f₁ ∧ 0 ≤ f₁ ∧ w₁ ≤ 2 * f₁ ∧ w₂ ^ 2 ≤ (25 / 16 : ℝ) * w₁ ^ 2 := by
  intro f₁
  have hz1_l := z_lo (by linarith only [hp]) (by linarith only [hq]) hpq hu1_l hv1_l
  have hf1_l : w₁ ^ 3 / 2 ≤ f₁ := by nlinarith only [hz1_l, sq_nonneg w₁]
  have hw1_3 : w₁ ≤ w₁ ^ 3 := by
    rw [show w₁ ^ 3 = w₁ * w₁ ^ 2 by ring]
    exact le_mul_of_one_le_right (by linarith only [hw1]) (by nlinarith only [hw1])
  have hw2s : w₂ ^ 2 ≤ (25 / 16 : ℝ) * w₁ ^ 2 := by
    have h := pow_le_pow_left₀ (by linarith only [hw2]) hr2 2
    rw [mul_pow] at h; norm_num at h; exact h
  exact ⟨by linarith only [hz1_l, hw1], hf1_l, by nlinarith only [hf1_l, hw1, sq_nonneg w₁],
    by linarith only [hw1_3, hf1_l], hw2s⟩

private lemma weighted_res_step {p q w₁ u₁ v₁ w₂ u₂ v₂ P₁ P₂ cW1 cUV1 cW2 cUV2 K : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 3 / 2) (hq : 0 ≤ q) (hq' : q ≤ 3 / 2)
    (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hz1 : 0 ≤ p * u₁ + q * v₁) (hP1 : 0 ≤ P₁)
    (hfle : w₁ ^ 2 * (p * u₁ + q * v₁) ≤ w₂ ^ 2 * (p * u₂ + q * v₂))
    (h1 : logisticResidual (w₁ ^ 2 * (p * u₁ + q * v₁)) * ((w₂ + w₁) * (p * u₁ + q * v₁) * P₁) ≤ cW1)
    (h2 : logisticResidual (w₁ ^ 2 * (p * u₁ + q * v₁)) * ((3 / 2 : ℝ) * w₂ ^ 2 * P₁) ≤ cUV1)
    (h3 : logisticResidual (w₁ ^ 2 * (p * u₁ + q * v₁)) * |P₁ - P₂| ≤
      cW2 * |w₁ - w₂| + cUV2 * (|u₁ - u₂| + |v₁ - v₂|))
    (hK1 : cW1 + cW2 ≤ K) (hK2 : cUV1 + cUV2 ≤ K) :
    |logisticResidual (w₁ ^ 2 * (p * u₁ + q * v₁)) * P₁ -
      logisticResidual (w₂ ^ 2 * (p * u₂ + q * v₂)) * P₂| ≤
      K * (|w₁ - w₂| + |u₁ - u₂| + |v₁ - v₂|) := by
  set z₁ := p * u₁ + q * v₁
  set f₁ := w₁ ^ 2 * z₁
  set f₂ := w₂ ^ 2 * (p * u₂ + q * v₂)
  have hf_diff : f₂ - f₁ ≤
      (w₂ + w₁) * z₁ * |w₁ - w₂| + (3 / 2 : ℝ) * w₂ ^ 2 * (|u₁ - u₂| + |v₁ - v₂|) := by
    have hdw : w₂ - w₁ ≤ |w₁ - w₂| := by rw [abs_sub_comm]; exact le_abs_self _
    have hdu : u₂ - u₁ ≤ |u₁ - u₂| := by rw [abs_sub_comm]; exact le_abs_self _
    have hdv : v₂ - v₁ ≤ |v₁ - v₂| := by rw [abs_sub_comm]; exact le_abs_self _
    have hlin : p * (u₂ - u₁) + q * (v₂ - v₁) ≤ (3 / 2 : ℝ) * (|u₁ - u₂| + |v₁ - v₂|) := by
      nlinarith only [hp, hp', hq, hq', hdu, hdv, abs_nonneg (u₁ - u₂), abs_nonneg (v₁ - v₂)]
    rw [show f₂ - f₁ = (w₂ + w₁) * z₁ * (w₂ - w₁) +
      w₂ ^ 2 * (p * (u₂ - u₁) + q * (v₂ - v₁)) by dsimp only [f₁, f₂, z₁]; ring]
    exact add_le_add (mul_le_mul_of_nonneg_left hdw (mul_nonneg (add_nonneg hw2 hw1) hz1))
      ((mul_le_mul_of_nonneg_left hlin (sq_nonneg w₂)).trans_eq (by ring))
  have ht1 : |logisticResidual f₁ - logisticResidual f₂| * P₁ ≤
      cW1 * |w₁ - w₂| + cUV1 * (|u₁ - u₂| + |v₁ - v₂|) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (logisticResidual_antitone hfle))]
    have hm := mul_le_mul_of_nonneg_right ((logisticResidual_sub_le hfle).trans
      (mul_le_mul_of_nonneg_left hf_diff (logisticResidual_bounds f₁).1.le)) hP1
    rw [show logisticResidual f₁ * ((w₂ + w₁) * z₁ * |w₁ - w₂| +
        (3 / 2 : ℝ) * w₂ ^ 2 * (|u₁ - u₂| + |v₁ - v₂|)) * P₁ =
        logisticResidual f₁ * ((w₂ + w₁) * z₁ * P₁) * |w₁ - w₂| +
          logisticResidual f₁ * ((3 / 2 : ℝ) * w₂ ^ 2 * P₁) * (|u₁ - u₂| + |v₁ - v₂|) by ring] at hm
    exact hm.trans (add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h2 (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  have ht2 := (mul_le_mul_of_nonneg_right (logisticResidual_antitone hfle) (abs_nonneg _)).trans h3
  have htri : |logisticResidual f₁ * P₁ - logisticResidual f₂ * P₂| ≤
      |logisticResidual f₁ - logisticResidual f₂| * P₁ + logisticResidual f₂ * |P₁ - P₂| := by
    rw [show logisticResidual f₁ * P₁ - logisticResidual f₂ * P₂ =
      (logisticResidual f₁ - logisticResidual f₂) * P₁ + logisticResidual f₂ * (P₁ - P₂) by ring]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg hP1, abs_of_pos (logisticResidual_bounds f₂).1])
  have hm1 := mul_le_mul_of_nonneg_right hK1 (abs_nonneg (w₁ - w₂))
  have hm2 := mul_le_mul_of_nonneg_right hK2 (add_nonneg (abs_nonneg (u₁ - u₂)) (abs_nonneg (v₁ - v₂)))
  rw [add_mul] at hm1 hm2
  rw [show K * (|w₁ - w₂| + |u₁ - u₂| + |v₁ - v₂|) =
    K * |w₁ - w₂| + K * (|u₁ - u₂| + |v₁ - v₂|) by ring]
  linarith only [htri, ht1, ht2, hm1, hm2]

private lemma weighted_res_ratio (P : ℝ → ℝ → ℝ → ℝ) {p q w₁ u₁ v₁ w₂ u₂ v₂ B K : ℝ}
    (hw1 : 1 ≤ w₁) (hw2 : 1 ≤ w₂) (hB : 4 * B ≤ K)
    (hbd1 : 0 ≤ logisticResidual (w₁ ^ 2 * (p * u₁ + q * v₁)) * P w₁ u₁ v₁ ∧
      logisticResidual (w₁ ^ 2 * (p * u₁ + q * v₁)) * P w₁ u₁ v₁ ≤ B)
    (hbd2 : 0 ≤ logisticResidual (w₂ ^ 2 * (p * u₂ + q * v₂)) * P w₂ u₂ v₂ ∧
      logisticResidual (w₂ ^ 2 * (p * u₂ + q * v₂)) * P w₂ u₂ v₂ ≤ B)
    (h12 : w₂ ≤ (5 / 4 : ℝ) * w₁ → w₁ ^ 2 * (p * u₁ + q * v₁) ≤ w₂ ^ 2 * (p * u₂ + q * v₂) →
      |logisticResidual (w₁ ^ 2 * (p * u₁ + q * v₁)) * P w₁ u₁ v₁ -
        logisticResidual (w₂ ^ 2 * (p * u₂ + q * v₂)) * P w₂ u₂ v₂| ≤
        K * (|w₁ - w₂| + |u₁ - u₂| + |v₁ - v₂|))
    (h21 : w₁ ≤ (5 / 4 : ℝ) * w₂ → w₂ ^ 2 * (p * u₂ + q * v₂) ≤ w₁ ^ 2 * (p * u₁ + q * v₁) →
      |logisticResidual (w₂ ^ 2 * (p * u₂ + q * v₂)) * P w₂ u₂ v₂ -
        logisticResidual (w₁ ^ 2 * (p * u₁ + q * v₁)) * P w₁ u₁ v₁| ≤
        K * (|w₂ - w₁| + |u₂ - u₁| + |v₂ - v₁|)) :
    |logisticResidual (w₁ ^ 2 * (p * u₁ + q * v₁)) * P w₁ u₁ v₁ -
      logisticResidual (w₂ ^ 2 * (p * u₂ + q * v₂)) * P w₂ u₂ v₂| ≤
      K * (|w₁ - w₂| + |u₁ - u₂| + |v₁ - v₂|) := by
  have hfar : 1 ≤ 4 * |w₁ - w₂| →
      |logisticResidual (w₁ ^ 2 * (p * u₁ + q * v₁)) * P w₁ u₁ v₁ -
        logisticResidual (w₂ ^ 2 * (p * u₂ + q * v₂)) * P w₂ u₂ v₂| ≤
      K * (|w₁ - w₂| + |u₁ - u₂| + |v₁ - v₂|) := fun h14 => by
    have habs : |logisticResidual (w₁ ^ 2 * (p * u₁ + q * v₁)) * P w₁ u₁ v₁ -
        logisticResidual (w₂ ^ 2 * (p * u₂ + q * v₂)) * P w₂ u₂ v₂| ≤ B :=
      abs_le.mpr ⟨by linarith only [hbd1.1, hbd2.2], by linarith only [hbd1.2, hbd2.1]⟩
    have hK_nn : 0 ≤ K := by linarith only [hbd1.1, hbd1.2, hB]
    have hm := mul_le_mul_of_nonneg_left h14 (by linarith only [hbd1.1, hbd1.2] : 0 ≤ B)
    rw [mul_one, show B * (4 * |w₁ - w₂|) = 4 * B * |w₁ - w₂| by ring] at hm
    rw [show K * (|w₁ - w₂| + |u₁ - u₂| + |v₁ - v₂|) =
      K * |w₁ - w₂| + K * |u₁ - u₂| + K * |v₁ - v₂| by ring]
    linarith only [habs, hm, mul_le_mul_of_nonneg_right hB (abs_nonneg (w₁ - w₂)),
      mul_nonneg hK_nn (abs_nonneg (u₁ - u₂)), mul_nonneg hK_nn (abs_nonneg (v₁ - v₂))]
  by_cases hr1 : w₁ ≤ (5 / 4 : ℝ) * w₂
  · by_cases hr2 : w₂ ≤ (5 / 4 : ℝ) * w₁
    · rcases le_total (w₁ ^ 2 * (p * u₁ + q * v₁)) (w₂ ^ 2 * (p * u₂ + q * v₂)) with hle | hle
      · exact h12 hr2 hle
      · rw [abs_sub_comm]
        have h := h21 hr1 hle
        rwa [abs_sub_comm w₂ w₁, abs_sub_comm u₂ u₁, abs_sub_comm v₂ v₁] at h
    · push Not at hr2
      exact hfar (by rw [abs_sub_comm, abs_of_pos (by linarith only [hr2, hw1])]; linarith only [hr2, hw1])
  · push Not at hr1
    exact hfar (by rw [abs_of_pos (by linarith only [hr1, hw2])]; linarith only [hr1, hw2])

private lemma weighted_res_p0_ord {p q w₁ u₁ v₁ w₂ u₂ v₂ : ℝ}
    (hp : 1 / 2 ≤ p) (hp' : p ≤ 3 / 2) (hq : 1 / 2 ≤ q) (hq' : q ≤ 3 / 2) (hpq : p + q = 2)
    (hw1 : 1 ≤ w₁) (hu1_l : w₁ / 4 ≤ u₁) (hv1_l : w₁ / 4 ≤ v₁)
    (hw2 : 1 ≤ w₂) (hr2 : w₂ ≤ (5 / 4 : ℝ) * w₁)
    (hfle : w₁ ^ 2 * (p * u₁ + q * v₁) ≤ w₂ ^ 2 * (p * u₂ + q * v₂)) :
    |logisticResidual (w₁ ^ 2 * (p * u₁ + q * v₁)) * (w₁ * (p * u₁ + q * v₁)) -
      logisticResidual (w₂ ^ 2 * (p * u₂ + q * v₂)) * (w₂ * (p * u₂ + q * v₂))| ≤
      6 * (|w₁ - w₂| + |u₁ - u₂| + |v₁ - v₂|) := by
  set z₁ := p * u₁ + q * v₁
  set f₁ := w₁ ^ 2 * z₁
  obtain ⟨hz1_nn, _, hf1_nn, hw1_2f1, hw2s⟩ := f1_geom hp hq hpq hw1 hu1_l hv1_l hw2 hr2
  have hr1_nn : 0 ≤ logisticResidual f₁ := (logisticResidual_bounds f₁).1.le
  have hrf1 : f₁ * logisticResidual f₁ ≤ 1 / 3 := mul_logisticResidual_le_third hf1_nn
  have hrf1_sq : f₁ ^ 2 * logisticResidual f₁ ≤ 1 := sq_mul_logisticResidual_le_one hf1_nn
  have h1 : logisticResidual f₁ * ((w₂ + w₁) * z₁ * (w₁ * z₁)) ≤ 9 / 4 := by
    have ha := mul_le_mul_of_nonneg_right (show w₂ + w₁ ≤ (9 / 4 : ℝ) * w₁ by linarith only [hr2])
      (mul_nonneg (by linarith only [hw1]) (sq_nonneg z₁))
    rw [show (w₂ + w₁) * (w₁ * z₁ ^ 2) = (w₂ + w₁) * z₁ * (w₁ * z₁) by ring,
      show (9 / 4 : ℝ) * w₁ * (w₁ * z₁ ^ 2) = (9 / 4 : ℝ) * (w₁ ^ 2 * z₁ ^ 2) by ring] at ha
    have hb : w₁ ^ 2 * z₁ ^ 2 ≤ f₁ ^ 2 := by
      rw [show f₁ ^ 2 = w₁ ^ 2 * (w₁ ^ 2 * z₁ ^ 2) by dsimp only [f₁]; ring]
      exact le_mul_of_one_le_left (by positivity) (by nlinarith only [hw1])
    have hc := mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hb (by norm_num))) hr1_nn
    rw [show logisticResidual f₁ * ((9 / 4 : ℝ) * f₁ ^ 2) = (9 / 4 : ℝ) * (f₁ ^ 2 * logisticResidual f₁) by ring] at hc
    linarith only [hc, hrf1_sq]
  have h2 : logisticResidual f₁ * ((3 / 2 : ℝ) * w₂ ^ 2 * (w₁ * z₁)) ≤ 75 / 16 := by
    have ha := mul_le_mul_of_nonneg_right hw2s (mul_nonneg (by linarith only [hw1]) hz1_nn)
    rw [show (25 / 16 : ℝ) * w₁ ^ 2 * (w₁ * z₁) = (25 / 16 : ℝ) * (w₁ * f₁) by dsimp only [f₁]; ring] at ha
    have hb := mul_le_mul_of_nonneg_right hw1_2f1 hf1_nn
    rw [show 2 * f₁ * f₁ = 2 * f₁ ^ 2 by ring] at hb
    have hc := mul_le_mul_of_nonneg_left (show (3 / 2 : ℝ) * w₂ ^ 2 * (w₁ * z₁) ≤ (75 / 16 : ℝ) * f₁ ^ 2
      by linarith only [ha, hb]) hr1_nn
    rw [show logisticResidual f₁ * ((75 / 16 : ℝ) * f₁ ^ 2) = (75 / 16 : ℝ) * (f₁ ^ 2 * logisticResidual f₁) by ring] at hc
    linarith only [hc, hrf1_sq]
  have h3 : logisticResidual f₁ * |w₁ * z₁ - w₂ * (p * u₂ + q * v₂)| ≤
      (1 / 3 : ℝ) * |w₁ - w₂| + (5 / 4 : ℝ) * (|u₁ - u₂| + |v₁ - v₂|) := by
    have hdz : |p * (u₁ - u₂) + q * (v₁ - v₂)| ≤ (3 / 2 : ℝ) * (|u₁ - u₂| + |v₁ - v₂|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul p (u₁ - u₂), abs_mul q (v₁ - v₂),
        abs_of_pos (show 0 < p by linarith only [hp]), abs_of_pos (show 0 < q by linarith only [hq])]
      nlinarith only [hp', hq', abs_nonneg (u₁ - u₂), abs_nonneg (v₁ - v₂)]
    have hPd : |w₁ * z₁ - w₂ * (p * u₂ + q * v₂)| ≤ z₁ * |w₁ - w₂| + (3 / 2 : ℝ) * w₂ * (|u₁ - u₂| + |v₁ - v₂|) := by
      rw [show w₁ * z₁ - w₂ * (p * u₂ + q * v₂) = (w₁ - w₂) * z₁ + w₂ * (p * (u₁ - u₂) + q * (v₁ - v₂)) by dsimp only [z₁]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (w₁ - w₂) z₁, abs_mul w₂ _, abs_of_nonneg hz1_nn,
        abs_of_pos (show 0 < w₂ by linarith only [hw2])]
      have hm := mul_le_mul_of_nonneg_left hdz (by linarith only [hw2] : 0 ≤ w₂)
      linarith only [hm, show |w₁ - w₂| * z₁ = z₁ * |w₁ - w₂| by ring,
        show w₂ * ((3 / 2 : ℝ) * (|u₁ - u₂| + |v₁ - v₂|)) = (3 / 2 : ℝ) * w₂ * (|u₁ - u₂| + |v₁ - v₂|) by ring]
    have hz_c : logisticResidual f₁ * z₁ ≤ 1 / 3 := by
      have hzf : z₁ ≤ f₁ := le_mul_of_one_le_left hz1_nn (show (1 : ℝ) ≤ w₁ ^ 2 by nlinarith only [hw1])
      have hm := mul_le_mul_of_nonneg_left hzf hr1_nn
      rw [mul_comm (logisticResidual f₁) f₁] at hm; linarith only [hm, hrf1]
    have hw_c : logisticResidual f₁ * ((3 / 2 : ℝ) * w₂) ≤ 5 / 4 := by
      have hm := mul_le_mul_of_nonneg_left (show (3 / 2 : ℝ) * w₂ ≤ (15 / 4 : ℝ) * f₁ by linarith only [hr2, hw1_2f1]) hr1_nn
      rw [show logisticResidual f₁ * ((15 / 4 : ℝ) * f₁) = (15 / 4 : ℝ) * (f₁ * logisticResidual f₁) by ring] at hm
      linarith only [hm, hrf1]
    have hm := mul_le_mul_of_nonneg_left hPd hr1_nn
    rw [show logisticResidual f₁ * (z₁ * |w₁ - w₂| + (3 / 2 : ℝ) * w₂ * (|u₁ - u₂| + |v₁ - v₂|)) =
      logisticResidual f₁ * z₁ * |w₁ - w₂| + logisticResidual f₁ * ((3 / 2 : ℝ) * w₂) * (|u₁ - u₂| + |v₁ - v₂|) by ring] at hm
    exact hm.trans (add_le_add (mul_le_mul_of_nonneg_right hz_c (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hw_c (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  exact weighted_res_step (by linarith only [hp]) hp' (by linarith only [hq]) hq'
    (by linarith only [hw1]) (by linarith only [hw2]) hz1_nn (mul_nonneg (by linarith only [hw1]) hz1_nn)
    hfle h1 h2 h3 (by norm_num) (by norm_num)

private lemma weighted_res_pc_ord {p q c w₁ u₁ v₁ w₂ u₂ v₂ : ℝ}
    (hp : 1 / 2 ≤ p) (hp' : p ≤ 3 / 2) (hq : 1 / 2 ≤ q) (hq' : q ≤ 3 / 2) (hpq : p + q = 2)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 3 / 2) (hw1 : 1 ≤ w₁) (hu1_l : w₁ / 4 ≤ u₁) (hv1_l : w₁ / 4 ≤ v₁)
    (hw2 : 1 ≤ w₂) (hr2 : w₂ ≤ (5 / 4 : ℝ) * w₁)
    (hfle : w₁ ^ 2 * (p * u₁ + q * v₁) ≤ w₂ ^ 2 * (p * u₂ + q * v₂)) :
    |logisticResidual (w₁ ^ 2 * (p * u₁ + q * v₁)) * (w₁ ^ 2 * c) -
      logisticResidual (w₂ ^ 2 * (p * u₂ + q * v₂)) * (w₂ ^ 2 * c)| ≤
      15 * (|w₁ - w₂| + |u₁ - u₂| + |v₁ - v₂|) := by
  set z₁ := p * u₁ + q * v₁
  set f₁ := w₁ ^ 2 * z₁
  obtain ⟨hz1_nn, hf1_l, hf1_nn, hw1_2f1, hw2s⟩ := f1_geom hp hq hpq hw1 hu1_l hv1_l hw2 hr2
  have hr1_nn : 0 ≤ logisticResidual f₁ := (logisticResidual_bounds f₁).1.le
  have hrf1 : f₁ * logisticResidual f₁ ≤ 1 / 3 := mul_logisticResidual_le_third hf1_nn
  have hrf1_sq : f₁ ^ 2 * logisticResidual f₁ ≤ 1 := sq_mul_logisticResidual_le_one hf1_nn
  have hc_w12 : c * (w₂ + w₁) ≤ (27 / 8 : ℝ) * w₁ := by
    linarith only [mul_le_mul hc1 (show w₂ + w₁ ≤ (9 / 4 : ℝ) * w₁ by linarith only [hr2]) (by linarith only [hw1, hw2]) (by norm_num)]
  have h1 : logisticResidual f₁ * ((w₂ + w₁) * z₁ * (w₁ ^ 2 * c)) ≤ 27 / 4 := by
    have ha := mul_le_mul_of_nonneg_right hc_w12 hf1_nn
    rw [show c * (w₂ + w₁) * f₁ = (w₂ + w₁) * z₁ * (w₁ ^ 2 * c) by dsimp only [f₁]; ring,
      show (27 / 8 : ℝ) * w₁ * f₁ = (27 / 8 : ℝ) * (w₁ * f₁) by ring] at ha
    have hb := mul_le_mul_of_nonneg_right hw1_2f1 hf1_nn
    rw [show 2 * f₁ * f₁ = 2 * f₁ ^ 2 by ring] at hb
    have hc := mul_le_mul_of_nonneg_left (show (w₂ + w₁) * z₁ * (w₁ ^ 2 * c) ≤ (27 / 4 : ℝ) * f₁ ^ 2
      by linarith only [ha, hb]) hr1_nn
    rw [show logisticResidual f₁ * ((27 / 4 : ℝ) * f₁ ^ 2) = (27 / 4 : ℝ) * (f₁ ^ 2 * logisticResidual f₁) by ring] at hc
    linarith only [hc, hrf1_sq]
  have h2 : logisticResidual f₁ * ((3 / 2 : ℝ) * w₂ ^ 2 * (w₁ ^ 2 * c)) ≤ 225 / 16 := by
    have ha := mul_le_mul hc1 hw2s (sq_nonneg w₂) (by norm_num)
    have hb := mul_le_mul_of_nonneg_right (show c * w₂ ^ 2 ≤ (75 / 32 : ℝ) * w₁ ^ 2 by linarith only [ha])
      (by positivity : 0 ≤ (3 / 2 : ℝ) * w₁ ^ 2)
    rw [show c * w₂ ^ 2 * ((3 / 2 : ℝ) * w₁ ^ 2) = (3 / 2 : ℝ) * w₂ ^ 2 * (w₁ ^ 2 * c) by ring,
      show (75 / 32 : ℝ) * w₁ ^ 2 * ((3 / 2 : ℝ) * w₁ ^ 2) = (225 / 64 : ℝ) * w₁ ^ 4 by ring] at hb
    have hw46 : w₁ ^ 4 ≤ (w₁ ^ 3) ^ 2 := by
      rw [show (w₁ ^ 3) ^ 2 = w₁ ^ 4 * w₁ ^ 2 by ring]
      exact le_mul_of_one_le_right (pow_nonneg (by linarith only [hw1]) 4) (by nlinarith only [hw1])
    have hp2 := pow_le_pow_left₀ (by positivity : 0 ≤ w₁ ^ 3) (show w₁ ^ 3 ≤ 2 * f₁ by linarith only [hf1_l]) 2
    rw [mul_pow] at hp2
    have hc := mul_le_mul_of_nonneg_left (show (3 / 2 : ℝ) * w₂ ^ 2 * (w₁ ^ 2 * c) ≤ (225 / 16 : ℝ) * f₁ ^ 2
      by linarith only [hb, hw46, hp2]) hr1_nn
    rw [show logisticResidual f₁ * ((225 / 16 : ℝ) * f₁ ^ 2) = (225 / 16 : ℝ) * (f₁ ^ 2 * logisticResidual f₁) by ring] at hc
    linarith only [hc, hrf1_sq]
  have h3 : logisticResidual f₁ * |w₁ ^ 2 * c - w₂ ^ 2 * c| ≤
      (9 / 4 : ℝ) * |w₁ - w₂| + 0 * (|u₁ - u₂| + |v₁ - v₂|) := by
    have hPd : |w₁ ^ 2 * c - w₂ ^ 2 * c| ≤ (27 / 8 : ℝ) * w₁ * |w₁ - w₂| := by
      rw [show w₁ ^ 2 * c - w₂ ^ 2 * c = c * (w₂ + w₁) * (w₁ - w₂) by ring,
        abs_mul, abs_of_nonneg (mul_nonneg hc0 (by linarith only [hw1, hw2]))]
      exact mul_le_mul_of_nonneg_right hc_w12 (abs_nonneg _)
    have hw_c : logisticResidual f₁ * ((27 / 8 : ℝ) * w₁) ≤ 9 / 4 := by
      have hm := mul_le_mul_of_nonneg_left (show (27 / 8 : ℝ) * w₁ ≤ (27 / 4 : ℝ) * f₁ by linarith only [hw1_2f1]) hr1_nn
      rw [show logisticResidual f₁ * ((27 / 4 : ℝ) * f₁) = (27 / 4 : ℝ) * (f₁ * logisticResidual f₁) by ring] at hm
      linarith only [hm, hrf1]
    have hm := mul_le_mul_of_nonneg_left hPd hr1_nn
    rw [show logisticResidual f₁ * ((27 / 8 : ℝ) * w₁ * |w₁ - w₂|) =
      logisticResidual f₁ * ((27 / 8 : ℝ) * w₁) * |w₁ - w₂| by ring] at hm
    linarith only [hm, mul_le_mul_of_nonneg_right hw_c (abs_nonneg (w₁ - w₂))]
  exact weighted_res_step (by linarith only [hp]) hp' (by linarith only [hq]) hq'
    (by linarith only [hw1]) (by linarith only [hw2]) hz1_nn (mul_nonneg (sq_nonneg w₁) hc0)
    hfle h1 h2 h3 (by norm_num) (by norm_num)

private lemma weighted_res_p0 {p q w₁ u₁ v₁ w₂ u₂ v₂ : ℝ}
    (hp : 1 / 2 ≤ p) (hp' : p ≤ 3 / 2) (hq : 1 / 2 ≤ q) (hq' : q ≤ 3 / 2) (hpq : p + q = 2)
    (hw1 : 1 ≤ w₁) (hu1_l : w₁ / 4 ≤ u₁) (hv1_l : w₁ / 4 ≤ v₁)
    (hw2 : 1 ≤ w₂) (hu2_l : w₂ / 4 ≤ u₂) (hv2_l : w₂ / 4 ≤ v₂) :
    |logisticResidual (w₁ ^ 2 * (p * u₁ + q * v₁)) * (w₁ * (p * u₁ + q * v₁)) -
      logisticResidual (w₂ ^ 2 * (p * u₂ + q * v₂)) * (w₂ * (p * u₂ + q * v₂))| ≤
      6 * (|w₁ - w₂| + |u₁ - u₂| + |v₁ - v₂|) := by
  have hbd : ∀ {w u v : ℝ}, 1 ≤ w → w / 4 ≤ u → w / 4 ≤ v →
      0 ≤ logisticResidual (w ^ 2 * (p * u + q * v)) * (w * (p * u + q * v)) ∧
      logisticResidual (w ^ 2 * (p * u + q * v)) * (w * (p * u + q * v)) ≤ 1 / 3 :=
    fun {w u v} hw hu hv => by
      have hz := z_lo (by linarith only [hp]) (by linarith only [hq]) hpq hu hv
      have hnn : 0 ≤ w * (p * u + q * v) := mul_nonneg (by linarith only [hw]) (by linarith only [hz, hw])
      have hle : w * (p * u + q * v) ≤ w ^ 2 * (p * u + q * v) := by
        rw [show w ^ 2 * (p * u + q * v) = w * (w * (p * u + q * v)) by ring]; exact le_mul_of_one_le_left hnn hw
      have hm := mul_le_mul_of_nonneg_left hle (logisticResidual_bounds (w ^ 2 * (p * u + q * v))).1.le
      rw [mul_comm (logisticResidual _) (w ^ 2 * _)] at hm
      exact ⟨mul_nonneg (logisticResidual_bounds _).1.le hnn, by linarith only [hm, mul_logisticResidual_le_third (hnn.trans hle)]⟩
  exact weighted_res_ratio (fun w u v => w * (p * u + q * v)) hw1 hw2 (by norm_num)
    (hbd hw1 hu1_l hv1_l) (hbd hw2 hu2_l hv2_l)
    (weighted_res_p0_ord hp hp' hq hq' hpq hw1 hu1_l hv1_l hw2)
    (weighted_res_p0_ord hp hp' hq hq' hpq hw2 hu2_l hv2_l hw1)

private lemma weighted_res_pc {p q c w₁ u₁ v₁ w₂ u₂ v₂ : ℝ}
    (hp : 1 / 2 ≤ p) (hp' : p ≤ 3 / 2) (hq : 1 / 2 ≤ q) (hq' : q ≤ 3 / 2) (hpq : p + q = 2)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 3 / 2)
    (hw1 : 1 ≤ w₁) (hu1_l : w₁ / 4 ≤ u₁) (hv1_l : w₁ / 4 ≤ v₁)
    (hw2 : 1 ≤ w₂) (hu2_l : w₂ / 4 ≤ u₂) (hv2_l : w₂ / 4 ≤ v₂) :
    |logisticResidual (w₁ ^ 2 * (p * u₁ + q * v₁)) * (w₁ ^ 2 * c) -
      logisticResidual (w₂ ^ 2 * (p * u₂ + q * v₂)) * (w₂ ^ 2 * c)| ≤
      15 * (|w₁ - w₂| + |u₁ - u₂| + |v₁ - v₂|) := by
  have hbd : ∀ {w u v : ℝ}, 1 ≤ w → w / 4 ≤ u → w / 4 ≤ v →
      0 ≤ logisticResidual (w ^ 2 * (p * u + q * v)) * (w ^ 2 * c) ∧
      logisticResidual (w ^ 2 * (p * u + q * v)) * (w ^ 2 * c) ≤ 1 :=
    fun {w u v} hw hu hv => by
      have hz := z_lo (by linarith only [hp]) (by linarith only [hq]) hpq hu hv
      have hle : w ^ 2 * c ≤ 3 * (w ^ 2 * (p * u + q * v)) := by
        have hm := mul_le_mul_of_nonneg_left (show c ≤ 3 * (p * u + q * v) by linarith only [hc1, hz, hw]) (sq_nonneg w)
        rw [show w ^ 2 * (3 * (p * u + q * v)) = 3 * (w ^ 2 * (p * u + q * v)) by ring] at hm
        exact hm
      have hm := mul_le_mul_of_nonneg_left hle (logisticResidual_bounds (w ^ 2 * (p * u + q * v))).1.le
      rw [show logisticResidual (w ^ 2 * (p * u + q * v)) * (3 * (w ^ 2 * (p * u + q * v))) =
        3 * ((w ^ 2 * (p * u + q * v)) * logisticResidual (w ^ 2 * (p * u + q * v))) by ring] at hm
      exact ⟨mul_nonneg (logisticResidual_bounds _).1.le (mul_nonneg (sq_nonneg w) hc0),
        by linarith only [hm, mul_logisticResidual_le_third (show 0 ≤ w ^ 2 * (p * u + q * v) by nlinarith only [hz, hw, sq_nonneg w])]⟩
  exact weighted_res_ratio (fun w _ _ => w ^ 2 * c) hw1 hw2 (by norm_num)
    (hbd hw1 hu1_l hv1_l) (hbd hw2 hu2_l hv2_l)
    (weighted_res_pc_ord hp hp' hq hq' hpq hc0 hc1 hw1 hu1_l hv1_l hw2)
    (weighted_res_pc_ord hp hp' hq hq' hpq hc0 hc1 hw2 hu2_l hv2_l hw1)

lemma gRaw_eq_of_inCone (i : Fin 8) {θ : Fin 4 → ℝ} (hC : InCone θ) :
    gRaw i θ = (-(logisticResidual ((θ 0) ^ 2 * z1Net θ i))) •
      wVec (θ 0 * z1Net θ i) (θ 0 * z1Net θ i)
        ((θ 0) ^ 2 * xInp i 0) ((θ 0) ^ 2 * xInp i 1) := by
  obtain ⟨heq, hw, hu, hv, _, _, _, _⟩ := hC
  have hz1_pos : 0 < z1Net θ i := by
    dsimp only [z1Net, xInp]
    split_ifs <;> (dsimp only [vec2]; linarith only [hu, hv])
  have hh1 : h1Net θ i = z1Net θ i := max_eq_right hz1_pos.le
  have hz2_pos : 0 < z2Net θ i := by
    rw [z2Net, hh1, ← heq]; exact mul_pos (by linarith only [hw]) hz1_pos
  have hh2 : h2Net θ i = θ 0 * z1Net θ i := by
    rw [h2Net, z2Net, hh1, ← heq]; exact max_eq_right (mul_pos (by linarith only [hw]) hz1_pos).le
  have hs1 : reluSlope (z1Net θ i) = 1 := by dsimp only [reluSlope]; simp only [hz1_pos, ↓reduceIte]
  have hs2 : reluSlope (z2Net θ i) = 1 := by dsimp only [reluSlope]; simp only [hz2_pos, ↓reduceIte]
  have hf : fNet θ i = (θ 0) ^ 2 * z1Net θ i := by rw [fNet, hh2]; ring
  dsimp only [gRaw]
  rw [hs1, hs2, hh1, hh2, hf, ← heq]
  ext k
  fin_cases k
  · simp only [Pi.smul_apply, smul_eq_mul, wVec]
  · simp only [Pi.smul_apply, smul_eq_mul, wVec]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, wVec]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, wVec]; ring

lemma gRaw_cone_lip (i : Fin 8) (θ₁ θ₂ : Fin 4 → ℝ) :
    vecNorm (gRaw i (piCone θ₁) - gRaw i (piCone θ₂)) ≤ 92 * vecNorm (θ₁ - θ₂) := by
  let a := piCone θ₁
  let b := piCone θ₂
  have hCa : InCone a := piCone_mem_inCone θ₁
  have hCb : InCone b := piCone_mem_inCone θ₂
  rw [gRaw_eq_of_inCone i hCa, gRaw_eq_of_inCone i hCb]
  set p := xInp i 0
  set q := xInp i 1
  have hpq_b : 1 / 2 ≤ p ∧ p ≤ 3 / 2 ∧ 1 / 2 ≤ q ∧ q ≤ 3 / 2 ∧ p + q = 2 := by
    dsimp only [p, q, xInp]
    split_ifs <;> (dsimp only [vec2]; norm_num)
  obtain ⟨hp, hp', hq, hq', hpq⟩ := hpq_b
  obtain ⟨_, hwa, _, _, hua_l, _, hva_l, _⟩ := hCa
  obtain ⟨_, hwb, _, _, hub_l, _, hvb_l, _⟩ := hCb
  let dP := |a 0 - b 0| + |a 2 - b 2| + |a 3 - b 3|
  have hza_eq : z1Net a i = p * a 2 + q * a 3 := by dsimp only [z1Net, p, q]; ring
  have hzb_eq : z1Net b i = p * b 2 + q * b 3 := by dsimp only [z1Net, p, q]; ring
  have hc0 : |(-(logisticResidual ((a 0) ^ 2 * z1Net a i)) * (a 0 * z1Net a i)) -
      (-(logisticResidual ((b 0) ^ 2 * z1Net b i)) * (b 0 * z1Net b i))| ≤ 6 * dP := by
    rw [hza_eq, hzb_eq,
      show ∀ x y z w : ℝ, -x * y - -z * w = -(x * y - z * w) by intros; ring, abs_neg]
    exact weighted_res_p0 hp hp' hq hq' hpq hwa hua_l hva_l hwb hub_l hvb_l
  have hc2 : |(-(logisticResidual ((a 0) ^ 2 * z1Net a i)) * ((a 0) ^ 2 * p)) -
      (-(logisticResidual ((b 0) ^ 2 * z1Net b i)) * ((b 0) ^ 2 * p))| ≤ 15 * dP := by
    rw [hza_eq, hzb_eq,
      show ∀ x y z w : ℝ, -x * y - -z * w = -(x * y - z * w) by intros; ring, abs_neg]
    exact weighted_res_pc hp hp' hq hq' hpq (by linarith only [hp]) hp' hwa hua_l hva_l hwb hub_l hvb_l
  have hc3 : |(-(logisticResidual ((a 0) ^ 2 * z1Net a i)) * ((a 0) ^ 2 * q)) -
      (-(logisticResidual ((b 0) ^ 2 * z1Net b i)) * ((b 0) ^ 2 * q))| ≤ 15 * dP := by
    rw [hza_eq, hzb_eq,
      show ∀ x y z w : ℝ, -x * y - -z * w = -(x * y - z * w) by intros; ring, abs_neg]
    exact weighted_res_pc hp hp' hq hq' hpq (by linarith only [hq]) hq' hwa hua_l hva_l hwb hub_l hvb_l
  have hsq : vecNormSq ((-(logisticResidual ((a 0) ^ 2 * z1Net a i))) •
      wVec (a 0 * z1Net a i) (a 0 * z1Net a i) ((a 0) ^ 2 * p) ((a 0) ^ 2 * q) -
      (-(logisticResidual ((b 0) ^ 2 * z1Net b i))) •
      wVec (b 0 * z1Net b i) (b 0 * z1Net b i) ((b 0) ^ 2 * p) ((b 0) ^ 2 * q)) ≤
      (92 * vecNorm (θ₁ - θ₂)) ^ 2 := by
    rw [vecNormSq_four, mul_pow, sq_vecNorm]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, wVec]
    have h0sq := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hc0 2)
    have h2sq := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hc2 2)
    have h3sq := (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hc3 2)
    have hdp_sq : dP ^ 2 ≤ (4 * vecNorm (θ₁ - θ₂)) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
        (piCone_l1_lip θ₁ θ₂) 2
    rw [mul_pow, sq_vecNorm] at hdp_sq
    rw [mul_pow] at h0sq h2sq h3sq
    norm_num at h0sq h2sq h3sq hdp_sq ⊢
    linarith only [h0sq, h2sq, h3sq, hdp_sq, vecNormSq_nonneg (θ₁ - θ₂)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (by norm_num) (vecNorm_nonneg (θ₁ - θ₂))))

end
end Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerCone
