module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerCone

/-! # `EpochHolonomyMultiLayerAlgebra` — Epoch Step Invariants, Carry & Holonomy Push Helpers
Pure `(M2)` dynamic helpers for the concrete `N = 8, K = 2, B_sz = 4, L = 2` multiplicative
two-hidden-layer `relu` witness: `batchGrad` reduction, balanced `StateInv` preservation across
without-replacement 2-batch epochs, cube-root 2nd-jet Carry bound, and holonomy pushforward bound. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerAlgebra

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (logisticResidual)
open Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
  (batchGrad witnessPartition8)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerBounds
  (wVec vec2 xInp z1Net h1Net z2Net h2Net fNet gRaw StateInv InCone
   logisticResidual_bounds logisticResidual_strictAnti mul_logisticResidual_le_third
   sq_mul_logisticResidual_le_one exp_ge_quad cbrt_cube cbrt_sub_le cbrt_secant_err
   half_sq_le_cbrt_sq half_pow5_le_cbrt_pow5)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerCone
  (stateInv_bounds inCone_of_stateInv gRaw_eq_of_inCone)

noncomputable section
set_option autoImplicit false

private lemma fin4_eq {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  ext k; fin_cases k <;> assumption

private lemma pos_tri {a b c : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hc : 2 ≤ c) : 0 < a * b * c :=
  mul_pos (mul_pos ha (by linarith only [hb])) (by linarith only [hc])

private lemma pos_sq_tri {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 1 ≤ b) :
    0 < c * a * b ^ 2 :=
  mul_pos (mul_pos hc ha) (pow_pos (by linarith only [hb]) 2)

private lemma weighted_bounds {p q u v w : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 2)
    (hul : w / 3 ≤ u) (huh : u ≤ 2 * w) (hvl : w / 3 ≤ v) (hvh : v ≤ 2 * w) :
    (2 / 3 : ℝ) * w ≤ p * u + q * v ∧ p * u + q * v ≤ 4 * w := by
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hul hp
    have h2 := mul_le_mul_of_nonneg_left hvl hq
    have heq : p * (w / 3) + q * (w / 3) = (2 / 3 : ℝ) * w := by rw [← add_mul, hpq]; ring
    linarith only [h1, h2, heq]
  · have h1 := mul_le_mul_of_nonneg_left huh hp
    have h2 := mul_le_mul_of_nonneg_left hvh hq
    have heq : p * (2 * w) + q * (2 * w) = 4 * w := by rw [← add_mul, hpq]; ring
    linarith only [h1, h2, heq]

private lemma res_prod_bounds {w z : ℝ} (hw : 1 ≤ w) (hz : 2 ≤ z) :
    logisticResidual (w ^ 2 * z) * w ^ 2 ≤ 1 / 3 ∧
    logisticResidual (w ^ 2 * z) * z ≤ 1 / 3 := by
  have hf : 2 ≤ w ^ 2 * z := by nlinarith only [hz, hw]
  have hr := (logisticResidual_bounds (w ^ 2 * z)).1.le
  have hrf : logisticResidual (w ^ 2 * z) * (w ^ 2 * z) ≤ 1 / 3 := by
    rw [mul_comm]; exact mul_logisticResidual_le_third (show 0 ≤ w ^ 2 * z by linarith only [hf])
  constructor
  · have hle : w ^ 2 ≤ w ^ 2 * z := by nlinarith only [hz, sq_nonneg w]
    nlinarith only [mul_le_mul_of_nonneg_left hle hr, hrf]
  · have hle : z ≤ w ^ 2 * z :=
      le_mul_of_one_le_left (by linarith only [hz]) (by nlinarith only [hw])
    nlinarith only [mul_le_mul_of_nonneg_left hle hr, hrf]

lemma batchGrad_gRaw_eq (j : Fin 2) (θ : Fin 4 → ℝ) :
    batchGrad witnessPartition8 (fun i => gRaw i θ) j = gRaw (if j = 0 then 0 else 4) θ := by
  have hcongr : (∑ i ∈ witnessPartition8.batches j, gRaw i θ) =
      ∑ _i ∈ witnessPartition8.batches j, gRaw (if j = 0 then 0 else 4) θ := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · have hi' : i.val < 4 := by simpa [witnessPartition8] using hi
      have hx : xInp i = xInp 0 := by
        simp only [xInp, hi', show (0 : Fin 8).val < 4 by norm_num, ↓reduceIte]
      simp only [gRaw, z1Net, h1Net, z2Net, h2Net, fNet, hx, ↓reduceIte]
    · have hi' : 4 ≤ i.val := by simpa [witnessPartition8] using hi
      have hx : xInp i = xInp 4 := by
        simp only [xInp, Nat.not_lt.mpr hi', show ¬((4 : Fin 8).val < 4) by norm_num, ↓reduceIte]
      simp only [gRaw, z1Net, h1Net, z2Net, h2Net, fNet, hx, one_ne_zero, ↓reduceIte]
  rw [show batchGrad witnessPartition8 (fun i => gRaw i θ) j =
    (1 / (4 : ℝ)) • ∑ i ∈ witnessPartition8.batches j, gRaw i θ by simp only [batchGrad, Nat.cast_ofNat]]
  rw [hcongr, Finset.sum_const, witnessPartition8.card_eq j]
  ext k
  simp only [Pi.smul_apply]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

lemma batch_step_balance {w u v p q η_b : ℝ}
    (hpq : p ^ 2 + q ^ 2 = 5 / 2) (hw : 1 ≤ w) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hp : 0 < p) (hq : 0 < q) (hpq_s : p + q = 2)
    (hη0 : 0 ≤ η_b) (hη1 : η_b ≤ 1)
    (hlo : (1 / 2 : ℝ) * w ^ 2 ≤ u ^ 2 + v ^ 2) (hhi : u ^ 2 + v ^ 2 ≤ 2 * w ^ 2) :
    let z := p * u + q * v
    let α := η_b * logisticResidual (w ^ 2 * z)
    let w' := w + α * w * z
    let u' := u + α * w ^ 2 * p
    let v' := v + α * w ^ 2 * q
    (1 / 2 : ℝ) * w' ^ 2 ≤ u' ^ 2 + v' ^ 2 ∧ u' ^ 2 + v' ^ 2 ≤ 2 * w' ^ 2 := by
  intro z α w' u' v'
  have hz : 2 ≤ z := by dsimp only [z]; nlinarith only [hp, hq, hpq_s, hu, hv]
  have hf_nn : 0 ≤ w ^ 2 * z := by nlinarith only [hz, sq_nonneg w]
  have hrf : logisticResidual (w ^ 2 * z) * (w ^ 2 * z) ≤ 1 := by
    have h3 := mul_logisticResidual_le_third hf_nn
    rw [mul_comm] at h3
    linarith only [h3]
  have hαz : α * z ≤ 1 := by
    have h1 : z ≤ w ^ 2 * z := by nlinarith only [hz, hw, sq_nonneg (w - 1)]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (logisticResidual_bounds (w ^ 2 * z)).1.le,
      hrf, hη0, hη1]
  have hαw2 : α * w ^ 2 ≤ 1 := by
    have h1 : w ^ 2 ≤ w ^ 2 * z := by nlinarith only [hz, sq_nonneg w]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (logisticResidual_bounds (w ^ 2 * z)).1.le,
      hrf, hη0, hη1]
  have hα_nn : 0 ≤ α := mul_nonneg hη0 (logisticResidual_bounds _).1.le
  have hws : w' ^ 2 = w ^ 2 + 2 * α * w ^ 2 * z + α ^ 2 * w ^ 2 * z ^ 2 := by dsimp only [w']; ring
  have hus : u' ^ 2 + v' ^ 2 = u ^ 2 + v ^ 2 + 2 * α * w ^ 2 * z + (5 / 2 : ℝ) * α ^ 2 * w ^ 4 := by
    dsimp only [u', v', z]; linear_combination α ^ 2 * w ^ 4 * hpq
  rw [hws, hus]
  constructor
  · have hpos1 : 0 ≤ α * w ^ 2 * z * (1 - α * z / 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg hα_nn (sq_nonneg w)) (by linarith only [hz]))
        (by linarith only [hαz])
    nlinarith only [hlo, hpos1, sq_nonneg α, pow_nonneg (by linarith only [hw] : 0 ≤ w) 4]
  · have hpos2 : 0 ≤ α * w ^ 2 * (2 * z - (5 / 2 : ℝ) * (α * w ^ 2)) :=
      mul_nonneg (mul_nonneg hα_nn (sq_nonneg w)) (by linarith only [hz, hαw2])
    nlinarith only [hhi, hpos2, sq_nonneg (α * w * z)]

private lemma epoch_diff_bound {w u v η_b : ℝ} (hw : 1 ≤ w) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hdiff : |u - v| ≤ 1 / 2) (hη0 : 0 < η_b) (hη64 : η_b ≤ 1 / 64) :
    let r0 := logisticResidual (w ^ 2 * ((3 / 2 : ℝ) * u + (1 / 2 : ℝ) * v))
    let w1 := w + (η_b * r0) * w * ((3 / 2 : ℝ) * u + (1 / 2 : ℝ) * v)
    let u1 := u + (3 / 2 : ℝ) * (η_b * r0) * w ^ 2
    let v1 := v + (1 / 2 : ℝ) * (η_b * r0) * w ^ 2
    let r1 := logisticResidual (w1 ^ 2 * ((1 / 2 : ℝ) * u1 + (3 / 2 : ℝ) * v1))
    |(u1 + (1 / 2 : ℝ) * (η_b * r1) * w1 ^ 2) - (v1 + (3 / 2 : ℝ) * (η_b * r1) * w1 ^ 2)| ≤
      1 / 2 := by
  intro r0 w1 u1 v1 r1
  set z0 := (3 / 2 : ℝ) * u + (1 / 2 : ℝ) * v
  set z1 := (1 / 2 : ℝ) * u1 + (3 / 2 : ℝ) * v1
  set f0 := w ^ 2 * z0
  set f1 := w1 ^ 2 * z1
  have hz0 : 2 ≤ z0 := by dsimp only [z0]; linarith only [hu, hv]
  have hf0 : 2 ≤ f0 := by dsimp only [f0]; nlinarith only [hz0, hw]
  have hr0_b := logisticResidual_bounds f0
  have hα0_p : 0 < η_b * r0 := mul_pos hη0 hr0_b.1
  have ⟨hr0w2, hr0z0⟩ : r0 * w ^ 2 ≤ 1 / 3 ∧ r0 * z0 ≤ 1 / 3 := res_prod_bounds hw hz0
  have hstep_p : 0 < η_b * r0 * w * z0 := pos_tri hα0_p hw hz0
  have hw1_eq : w1 = w + η_b * r0 * w * z0 := rfl
  have hw1_ge : 1 ≤ w1 := by linarith only [hw, hw1_eq, hstep_p]
  have hu1_ge : 1 ≤ u1 := by dsimp only [u1]; nlinarith only [hu, hα0_p, sq_nonneg w]
  have hv1_ge : 1 ≤ v1 := by dsimp only [v1]; nlinarith only [hv, hα0_p, sq_nonneg w]
  have hz1 : 2 ≤ z1 := by dsimp only [z1]; linarith only [hu1_ge, hv1_ge]
  have hr1_b := logisticResidual_bounds f1
  have ⟨hr1w2, _⟩ := res_prod_bounds hw1_ge hz1
  have heq2 : (u1 + (1 / 2 : ℝ) * (η_b * r1) * w1 ^ 2) -
      (v1 + (3 / 2 : ℝ) * (η_b * r1) * w1 ^ 2) = (u - v) + η_b * (r0 * w ^ 2 - r1 * w1 ^ 2) := by
    dsimp only [u1, v1]; ring
  have hrw : w1 = w * (1 + η_b * (r0 * z0)) := by dsimp only [w1]; ring
  set t := η_b * (r0 * z0)
  have ht0 : 0 ≤ t := mul_nonneg hη0.le (mul_nonneg hr0_b.1.le (by linarith only [hz0]))
  have ht1 : t ≤ η_b / 3 :=
    (mul_le_mul_of_nonneg_left hr0z0 hη0.le).trans_eq (by ring)
  have hw1s : w1 ^ 2 ≤ (1 + η_b) * w ^ 2 := by
    have hts : (1 + t) ^ 2 ≤ 1 + η_b := by nlinarith only [ht0, ht1, hη64]
    rw [hrw, mul_pow]; nlinarith only [mul_le_mul_of_nonneg_left hts (sq_nonneg w)]
  have hz1_rel : z1 - z0 = -(u - v) + (3 / 2 : ℝ) * η_b * (r0 * w ^ 2) := by
    dsimp only [z1, z0, u1, v1]; ring
  have hab := abs_le.mp hdiff
  rw [heq2, abs_le]
  by_cases h1 : 1 / 4 ≤ u - v
  · have hz_neg : z1 - z0 ≤ -1 / 8 := by nlinarith only [hz1_rel, h1, hr0w2, hη0, hη64]
    have hf_lt : f1 < f0 := by
      have hrz2 : r0 * z0 ^ 2 ≤ 1 := by
        have hz_f0 : z0 ≤ f0 := le_mul_of_one_le_left (by linarith only [hz0]) (by nlinarith only [hw])
        have hsq := sq_mul_logisticResidual_le_one (show 0 ≤ f0 by linarith only [hf0])
        nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hz0]) hz_f0 2)
          hr0_b.1.le, hsq]
      have hd_f : f1 - f0 = (w1 ^ 2 - w ^ 2) * z1 + w ^ 2 * (z1 - z0) := by dsimp only [f1, f0]; ring
      have hwm_s : w1 ^ 2 - w ^ 2 ≤ 3 * η_b * (r0 * z0) * w ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left
          (show (1 + t) ^ 2 - 1 ≤ 3 * t by nlinarith only [ht0, ht1, hη64]) (sq_nonneg w)
        rw [hrw, mul_pow]
        linarith only [hm, show w ^ 2 * (1 + t) ^ 2 - w ^ 2 = w ^ 2 * ((1 + t) ^ 2 - 1) by ring,
          show 3 * η_b * (r0 * z0) * w ^ 2 = w ^ 2 * (3 * t) by dsimp only [t]; ring]
      have hterm : (w1 ^ 2 - w ^ 2) * z1 ≤ 3 * η_b * w ^ 2 := by
        have ht1 := mul_le_mul hwm_s (show z1 ≤ z0 by linarith only [hz_neg]) (by linarith only [hz1])
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hη0.le)
            (mul_nonneg hr0_b.1.le (by linarith only [hz0]))) (sq_nonneg w))
        rw [show 3 * η_b * (r0 * z0) * w ^ 2 * z0 = 3 * η_b * w ^ 2 * (r0 * z0 ^ 2) by ring] at ht1
        exact ht1.trans (mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg (by norm_num) hη0.le) (sq_nonneg w)) hrz2)
      nlinarith only [hd_f, hterm, hz_neg, sq_nonneg w, hη64, hw]
    have hw_lt : w < w1 := by linarith only [hw1_eq, hstep_p]
    have hlt_rw : r0 * w ^ 2 < r1 * w1 ^ 2 :=
      mul_lt_mul (logisticResidual_strictAnti hf_lt)
        (pow_lt_pow_left₀ hw_lt (by linarith only [hw]) (by norm_num)).le (by positivity) hr1_b.1.le
    constructor <;> nlinarith only [h1, hab.2, hlt_rw, hη0, hη64, hr0w2, hr1w2, hr0_b.1, hr1_b.1]
  · push Not at h1
    by_cases h2 : u - v ≤ -1 / 4
    · have hz_pos : 1 / 4 ≤ z1 - z0 := by
        linarith only [hz1_rel, h2, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hη0.le)
          (mul_nonneg hr0_b.1.le (sq_nonneg w))]
      have hf_ge : f0 + 1 / 4 ≤ f1 := by
        have hd_f : f1 - f0 = (w1 ^ 2 - w ^ 2) * z1 + w ^ 2 * (z1 - z0) := by dsimp only [f1, f0]; ring
        have hw_le : w ≤ w1 := by linarith only [hw1_eq, hstep_p]
        have hwm_nn : 0 ≤ w1 ^ 2 - w ^ 2 :=
          sub_nonneg.mpr (pow_le_pow_left₀ (by linarith only [hw]) hw_le 2)
        have hwz : (1 / 4 : ℝ) ≤ w ^ 2 * (z1 - z0) := by
          nlinarith only [show (1 : ℝ) ≤ w ^ 2 by nlinarith only [hw], hz_pos]
        linarith only [hd_f, mul_nonneg hwm_nn (by linarith only [hz1] : 0 ≤ z1), hwz]
      have hr_lt : r1 * (1 + η_b) < r0 := by
        unfold r1 r0 logisticResidual
        rw [mul_comm, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
        have he_ge : 5 ≤ Real.exp f0 := by
          nlinarith only [exp_ge_quad (show 0 ≤ f0 by linarith only [hf0]), hf0]
        have he_f1 : (5 / 4 : ℝ) * Real.exp f0 ≤ Real.exp f1 := calc
          (5 / 4 : ℝ) * Real.exp f0 ≤ Real.exp (1 / 4) * Real.exp f0 :=
            mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (1 / 4 : ℝ)]) (Real.exp_pos f0).le
          _ = Real.exp (f0 + 1 / 4) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp f1 := Real.exp_le_exp.mpr hf_ge
        linarith only [he_ge, he_f1, hη64, mul_le_mul_of_nonneg_right hη64 (Real.exp_pos f0).le,
          Real.exp_pos f0, show (1 + η_b) * (1 + Real.exp f0) = 1 + η_b + Real.exp f0 + η_b * Real.exp f0 by ring]
      have hlt_rw : r1 * w1 ^ 2 < r0 * w ^ 2 := by
        linarith only [mul_le_mul_of_nonneg_left hw1s hr1_b.1.le,
          mul_lt_mul_of_pos_right hr_lt (show 0 < w ^ 2 by positivity)]
      constructor <;> nlinarith only [h2, hab.1, hlt_rw, hη0, hη64, hr0w2, hr1w2, hr0_b.1, hr1_b.1]
    · push Not at h2
      constructor <;> nlinarith only [h1, h2, hη0, hη64, hr0w2, hr1w2, hr0_b.1, hr1_b.1]

lemma stateInv_epoch_step {θ : Fin 4 → ℝ} {η_b : ℝ} (hS : StateInv θ)
    (hη0 : 0 < η_b) (hη64 : η_b ≤ 1 / 64) :
    let g_b : Fin 2 → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
      fun j u => batchGrad witnessPartition8 (fun i => gRaw i u) j
    let θ₁ := θ - η_b • g_b 0 θ
    let θ₂ := θ₁ - η_b • g_b 1 θ₁
    InCone θ₁ ∧ StateInv θ₂ ∧ θ 0 < θ₂ 0 ∧ θ₂ 0 ≤ (5 / 4 : ℝ) * θ 0 ∧
    θ 2 < θ₂ 2 ∧ θ₂ 2 ≤ 2 * θ 0 ∧ θ 3 < θ₂ 3 ∧ θ₂ 3 ≤ 2 * θ 0 ∧ θ 1 < θ₂ 1 := by
  intro g_b θ₁ θ₂
  have hC0 : InCone θ := inCone_of_stateInv hS
  obtain ⟨heq, hw, hu, hv, hdiff, hlo, hhi⟩ := hS
  set w := θ 0
  set u := θ 2
  set v := θ 3
  set z0 := (3 / 2 : ℝ) * u + (1 / 2 : ℝ) * v
  set f0 := w ^ 2 * z0
  set r0 := logisticResidual f0
  set α0 := η_b * r0
  have hz0 : 2 ≤ z0 := by dsimp only [z0]; linarith only [hu, hv]
  have hr0_b := logisticResidual_bounds f0
  have hθ1_eq : θ₁ = wVec (w + α0 * w * z0) (w + α0 * w * z0)
      (u + (3 / 2 : ℝ) * α0 * w ^ 2) (v + (1 / 2 : ℝ) * α0 * w ^ 2) := by
    have hgb : g_b 0 θ = gRaw 0 θ := batchGrad_gRaw_eq 0 θ
    dsimp only [θ₁]
    rw [hgb, gRaw_eq_of_inCone 0 hC0]
    have h0 : (0 : Fin 8).val < 4 := by norm_num
    have hz0_eq : z1Net θ 0 = z0 := by
      simp only [z1Net, xInp, vec2, h0, ↓reduceIte, z0, u, v]; ring
    rw [hz0_eq]
    refine fin4_eq ?_ ?_ ?_ ?_ <;>
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, wVec, xInp, vec2, h0,
        ↓reduceIte, α0, r0, f0, w, u, v]
    · ring
    · rw [← heq]; dsimp only [w]; ring
    all_goals ring
  set w1 := w + α0 * w * z0
  set u1 := u + (3 / 2 : ℝ) * α0 * w ^ 2
  set v1 := v + (1 / 2 : ℝ) * α0 * w ^ 2
  have hα0_p : 0 < α0 := mul_pos hη0 hr0_b.1
  have ⟨hr0w2, hr0z0⟩ := res_prod_bounds hw hz0
  have hbal1 := batch_step_balance (w := w) (u := u) (v := v) (p := 3 / 2) (q := 1 / 2)
    (η_b := η_b) (by norm_num) hw hu hv (by norm_num) (by norm_num) (by norm_num)
    hη0.le (by linarith only [hη64]) hlo hhi
  have hbal1' : (1 / 2 : ℝ) * w1 ^ 2 ≤ u1 ^ 2 + v1 ^ 2 ∧ u1 ^ 2 + v1 ^ 2 ≤ 2 * w1 ^ 2 := by
    rw [show u1 = u + α0 * w ^ 2 * (3 / 2) by dsimp only [u1]; ring,
      show v1 = v + α0 * w ^ 2 * (1 / 2) by dsimp only [v1]; ring]; exact hbal1
  have hw1_ge : 1 ≤ w1 := by dsimp only [w1]; linarith only [hw, pos_tri hα0_p hw hz0]
  have hu1_ge : 1 ≤ u1 := by dsimp only [u1]; nlinarith only [hu, hα0_p, sq_nonneg w]
  have hv1_ge : 1 ≤ v1 := by dsimp only [v1]; nlinarith only [hv, hα0_p, sq_nonneg w]
  have hd1 : |u1 - v1| ≤ 1 := by
    have hd_eq : u1 - v1 = (u - v) + η_b * (r0 * w ^ 2) := by dsimp only [u1, v1, α0]; ring
    rw [hd_eq, abs_le]
    have hab := abs_le.mp hdiff
    constructor <;> nlinarith only [hab.1, hab.2, hr0w2, hη0, hη64, hr0_b.1]
  have hC1 : InCone θ₁ := by
    rw [hθ1_eq]
    have hab1 := abs_le.mp hd1
    have hu1_hi : u1 ≤ 2 * w1 := by nlinarith only [hbal1'.2, sq_nonneg v1, hw1_ge, hu1_ge]
    have hv1_hi : v1 ≤ 2 * w1 := by nlinarith only [hbal1'.2, sq_nonneg u1, hw1_ge, hv1_ge]
    have hu1_lo : w1 / 4 ≤ u1 := by
      have hv_le : v1 ≤ 2 * u1 := by linarith only [hab1.1, hu1_ge]
      nlinarith only [hbal1'.1, hv_le, hu1_ge, hv1_ge, hw1_ge]
    have hv1_lo : w1 / 4 ≤ v1 := by
      have hu_le : u1 ≤ 2 * v1 := by linarith only [hab1.2, hv1_ge]
      nlinarith only [hbal1'.1, hu_le, hu1_ge, hv1_ge, hw1_ge]
    exact ⟨rfl, hw1_ge, hu1_ge, hv1_ge, hu1_lo, hu1_hi, hv1_lo, hv1_hi⟩
  set z1 := (1 / 2 : ℝ) * u1 + (3 / 2 : ℝ) * v1
  set f1 := w1 ^ 2 * z1
  set r1 := logisticResidual f1
  set α1 := η_b * r1
  have hz1 : 2 ≤ z1 := by dsimp only [z1]; linarith only [hu1_ge, hv1_ge]
  have hr1_b := logisticResidual_bounds f1
  have hθ2_eq : θ₂ = wVec (w1 + α1 * w1 * z1) (w1 + α1 * w1 * z1)
      (u1 + (1 / 2 : ℝ) * α1 * w1 ^ 2) (v1 + (3 / 2 : ℝ) * α1 * w1 ^ 2) := by
    have hgb : g_b 1 θ₁ = gRaw 4 θ₁ := by
      simpa only [one_ne_zero, ↓reduceIte] using batchGrad_gRaw_eq 1 θ₁
    dsimp only [θ₂]
    rw [hgb, gRaw_eq_of_inCone 4 hC1, hθ1_eq]
    have h4 : ¬((4 : Fin 8).val < 4) := by norm_num
    have hz1_eq : z1Net (wVec w1 w1 u1 v1) 4 = z1 := by
      simp only [z1Net, wVec, xInp, vec2, h4, ↓reduceIte, z1]; ring
    rw [hz1_eq]
    refine fin4_eq ?_ ?_ ?_ ?_ <;> (
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, wVec, xInp, vec2, h4,
        ↓reduceIte, α1, r1, f1]; ring)
  set w2 := w1 + α1 * w1 * z1
  set u2 := u1 + (1 / 2 : ℝ) * α1 * w1 ^ 2
  set v2 := v1 + (3 / 2 : ℝ) * α1 * w1 ^ 2
  have hα1_p : 0 < α1 := mul_pos hη0 hr1_b.1
  have ⟨_, hr1z1⟩ := res_prod_bounds hw1_ge hz1
  have hbal2 := batch_step_balance (w := w1) (u := u1) (v := v1) (p := 1 / 2) (q := 3 / 2)
    (η_b := η_b) (by norm_num) hw1_ge hu1_ge hv1_ge (by norm_num) (by norm_num) (by norm_num)
    hη0.le (by linarith only [hη64]) hbal1'.1 hbal1'.2
  have hbal2' : (1 / 2 : ℝ) * w2 ^ 2 ≤ u2 ^ 2 + v2 ^ 2 ∧ u2 ^ 2 + v2 ^ 2 ≤ 2 * w2 ^ 2 := by
    rw [show u2 = u1 + α1 * w1 ^ 2 * (1 / 2) by dsimp only [u2]; ring,
      show v2 = v1 + α1 * w1 ^ 2 * (3 / 2) by dsimp only [v2]; ring]; exact hbal2
  have hdiff2 : |u2 - v2| ≤ 1 / 2 := epoch_diff_bound hw hu hv hdiff hη0 hη64
  have hw2_hi : w2 ≤ (5 / 4 : ℝ) * w := by
    have h1 : w1 ≤ (1 + η_b / 3) * w := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr0z0 hη0.le)
        (by linarith only [hw] : 0 ≤ w)
      dsimp only [w1, α0]
      linarith only [hm, show η_b * (r0 * z0) * w = η_b * r0 * w * z0 by ring,
        show (1 + η_b / 3) * w = w + η_b * (1 / 3) * w by ring]
    have h2 : w2 ≤ (1 + η_b / 3) * w1 := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1z1 hη0.le)
        (by linarith only [hw1_ge] : 0 ≤ w1)
      dsimp only [w2, α1]
      linarith only [hm, show η_b * (r1 * z1) * w1 = η_b * r1 * w1 * z1 by ring,
        show (1 + η_b / 3) * w1 = w1 + η_b * (1 / 3) * w1 by ring]
    have h12 : w2 ≤ (1 + η_b / 3) ^ 2 * w := by
      have hm := mul_le_mul_of_nonneg_left h1 (by linarith only [hη0] : 0 ≤ 1 + η_b / 3)
      linarith only [h2, hm,
        show (1 + η_b / 3) * ((1 + η_b / 3) * w) = (1 + η_b / 3) ^ 2 * w by ring]
    have hsq : (1 + η_b / 3) ^ 2 ≤ 5 / 4 := by nlinarith only [hη0, hη64]
    linarith only [h12, mul_le_mul_of_nonneg_right hsq (by linarith only [hw] : 0 ≤ w)]
  have hdw0 : 0 < w1 - w := by dsimp only [w1]; linarith only [pos_tri hα0_p hw hz0]
  have hdw1 : 0 < w2 - w1 := by dsimp only [w2]; linarith only [pos_tri hα1_p hw1_ge hz1]
  have hdu0 : 0 < u1 - u := by dsimp only [u1]; linarith only [pos_sq_tri (by norm_num : (0:ℝ) < 3/2) hα0_p hw]
  have hdu1 : 0 < u2 - u1 := by dsimp only [u2]; linarith only [pos_sq_tri (by norm_num : (0:ℝ) < 1/2) hα1_p hw1_ge]
  have hdv0 : 0 < v1 - v := by dsimp only [v1]; linarith only [pos_sq_tri (by norm_num : (0:ℝ) < 1/2) hα0_p hw]
  have hdv1 : 0 < v2 - v1 := by dsimp only [v2]; linarith only [pos_sq_tri (by norm_num : (0:ℝ) < 3/2) hα1_p hw1_ge]
  have hS2 : StateInv θ₂ := by
    rw [hθ2_eq]
    exact ⟨rfl, by dsimp only [wVec]; linarith only [hw, hdw0, hdw1],
      by dsimp only [wVec]; linarith only [hu, hdu0, hdu1],
      by dsimp only [wVec]; linarith only [hv, hdv0, hdv1], hdiff2, hbal2'.1, hbal2'.2⟩
  have hbounds := stateInv_bounds hS2
  rw [hθ2_eq] at hbounds; dsimp only [wVec] at hbounds
  refine ⟨hC1, hS2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hθ2_eq] <;> dsimp only [wVec]
  · linarith only [hdw0, hdw1]
  · exact hw2_hi
  · linarith only [hdu0, hdu1]
  · linarith only [hbounds.2.1, hw2_hi, hw]
  · linarith only [hdv0, hdv1]
  · linarith only [hbounds.2.2.2, hw2_hi, hw]
  · rw [← heq]; dsimp only [w]; linarith only [hdw0, hdw1]

lemma cbrt_carry_entry_le {w z f dw dz s : ℝ}
    (hw : 1 ≤ w) (hz_l : (2 / 3 : ℝ) * w ≤ z) (hz_h : z ≤ 3 * w) (hf : f = w ^ 2 * z)
    (hdw0 : 0 ≤ dw) (hdz0 : 0 ≤ dz) (hdw : dw ≤ s) (hdz : dz ≤ 2 * s) (hs_hi : s ≤ 1 / 128) :
    let f_lin := 2 * dw * w * z + w ^ 2 * dz
    let f_car := dw * dw * z + 2 * dw * w * dz + dw * dw * dz
    let y := f ^ ((1 : ℝ) / 3)
    let y_full := (f + f_lin + f_car) ^ ((1 : ℝ) / 3)
    |y_full - (y + f_lin / (3 * y ^ 2))| ≤ 36 * s ^ 2 := by
  intro f_lin f_car y y_full
  have hw_p : 0 < w := by linarith only [hw]
  have hw0 : 0 ≤ w := hw_p.le
  have hz0 : 0 ≤ z := by linarith only [hz_l, hw0]
  have hs0 : 0 ≤ s := hdw0.trans hdw
  have hf_l : (2 / 3 : ℝ) * w ^ 3 ≤ f := by rw [hf]; nlinarith only [hz_l, sq_nonneg w]
  have hf_p : 0 < f := lt_of_lt_of_le (by positivity) hf_l
  have hy_p : 0 < y := Real.rpow_pos_of_pos hf_p _
  have hfl_nn : 0 ≤ f_lin := by dsimp only [f_lin]; positivity
  have hfc_nn : 0 ≤ f_car := by dsimp only [f_car]; positivity
  let y_lin := (f + f_lin) ^ ((1 : ℝ) / 3)
  have hy_le_yl : y ≤ y_lin := Real.rpow_le_rpow hf_p.le (by linarith only [hfl_nn]) (by norm_num)
  have hyl_le_yf : y_lin ≤ y_full :=
    Real.rpow_le_rpow (by linarith only [hf_p, hfl_nn]) (by linarith only [hfc_nn]) (by norm_num)
  have hfl_le : f_lin ≤ 8 * w ^ 2 * s := by
    have h1 : 2 * dw * w * z ≤ 6 * w ^ 2 * s := by
      have ha := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdw (by norm_num : (0 : ℝ) ≤ 2)) hw0
      have hb := mul_le_mul ha hz_h hz0 (by positivity)
      linarith only [hb, show 2 * s * w * (3 * w) = 6 * w ^ 2 * s by ring]
    have h2 : w ^ 2 * dz ≤ 2 * w ^ 2 * s := by
      have ha := mul_le_mul_of_nonneg_left hdz (sq_nonneg w)
      linarith only [ha, show w ^ 2 * (2 * s) = 2 * w ^ 2 * s by ring]
    dsimp only [f_lin]; linarith only [h1, h2]
  have hfl_7f : f_lin ≤ 7 * f := by
    nlinarith only [hfl_le, hf_l, hs_hi, hw, sq_nonneg w]
  have hyl_2y : y_lin ≤ 2 * y := by
    have hpow : y_lin ^ 3 ≤ (2 * y) ^ 3 := by
      rw [cbrt_cube (by linarith only [hf_p, hfl_nn]), show (2 * y) ^ 3 = 8 * y ^ 3 by ring,
        cbrt_cube hf_p.le]
      linarith only [hfl_7f]
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow
  have hfc_le : f_car ≤ 9 * w * s ^ 2 := by
    have ht1 : dw * dw * z ≤ 3 * w * s ^ 2 := by
      nlinarith only [pow_le_pow_left₀ hdw0 hdw 2, hz_h, sq_nonneg s, hw]
    have ht2 : 2 * dw * w * dz ≤ 4 * w * s ^ 2 := by
      nlinarith only [mul_le_mul hdw hdz hdz0 hs0, hw]
    have ht3 : dw * dw * dz ≤ 2 * w * s ^ 2 := by
      have h1 : dw * dw * dz ≤ 2 * s ^ 3 := by
        nlinarith only [pow_le_pow_left₀ hdw0 hdw 2, hdz, hdz0, sq_nonneg s]
      nlinarith only [h1, hs_hi, hw, sq_nonneg s]
    dsimp only [f_car]
    linarith only [ht1, ht2, ht3]
  have hy2_l : (1 / 2 : ℝ) * w ^ 2 ≤ y ^ 2 := half_sq_le_cbrt_sq (by linarith only [hw]) hf_l
  have hy5_l : (1 / 2 : ℝ) * w ^ 5 ≤ y ^ 5 := half_pow5_le_cbrt_pow5 (by linarith only [hw]) hf_l
  have ht1 : y_full - y_lin ≤ 6 * s ^ 2 := by
    have hs1 := cbrt_sub_le (lt_of_lt_of_le hy_p hy_le_yl) hyl_le_yf
    rw [cbrt_cube (by linarith only [hf_p, hfl_nn, hfc_nn]),
      cbrt_cube (by linarith only [hf_p, hfl_nn]),
      show f + f_lin + f_car - (f + f_lin) = f_car by ring] at hs1
    have hs2 : f_car / (3 * y_lin ^ 2) ≤ f_car / (3 * y ^ 2) :=
      div_le_div_of_nonneg_left hfc_nn (by positivity)
        (by nlinarith only [pow_le_pow_left₀ hy_p.le hy_le_yl 2])
    have hs3 : f_car / (3 * y ^ 2) ≤ 6 * s ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hw_gap : 0 ≤ (w - 1) * w * s ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith only [hw]) (by linarith only [hw])) (sq_nonneg s)
      nlinarith only [hfc_le, hy2_l, hw_gap, sq_nonneg s]
    exact hs1.trans (hs2.trans hs3)
  have ht2 := cbrt_secant_err hy_p hy_le_yl hyl_2y
  rw [cbrt_cube (by linarith only [hf_p, hfl_nn]), cbrt_cube hf_p.le,
    show f + f_lin - f = f_lin by ring] at ht2
  have ht2_le : f_lin / (3 * y ^ 2) - (y_lin - y) ≤ 30 * s ^ 2 := by
    refine ht2.2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hfl_sq : f_lin ^ 2 ≤ 64 * w ^ 4 * s ^ 2 := by
      have hp := pow_le_pow_left₀ hfl_nn hfl_le 2
      ring_nf at hp ⊢
      exact hp
    have hw_nn : 0 ≤ w := by linarith only [hw]
    have hw_gap : 0 ≤ (w - 1) * w ^ 4 * s ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith only [hw]) (pow_nonneg hw_nn 4)) (sq_nonneg s)
    nlinarith only [hfl_sq, hy5_l, hw_gap, sq_nonneg s, pow_nonneg hw_nn 4]
  have heq : y_full - (y + f_lin / (3 * y ^ 2)) =
      (y_full - y_lin) - (f_lin / (3 * y ^ 2) - (y_lin - y)) := by ring
  rw [heq, abs_le]
  constructor <;> linarith only [hyl_le_yf, ht1, ht2.1, ht2_le]

lemma cbrt_hol_entry_le {w w1 u1 v1 w2 u2 v2 p q : ℝ}
    (hw : 1 ≤ w) (hp : 1 / 2 ≤ p) (hp' : p ≤ 3 / 2)
    (hq : 1 / 2 ≤ q) (hq' : q ≤ 3 / 2) (hpq : p + q = 2)
    (hw1_l : w ≤ w1) (hw1_h : w1 ≤ (5 / 4 : ℝ) * w)
    (hw2_l : w ≤ w2) (hw2_h : w2 ≤ (5 / 4 : ℝ) * w)
    (hu1_l : w / 3 ≤ u1) (hu1_h : u1 ≤ 2 * w) (hv1_l : w / 3 ≤ v1) (hv1_h : v1 ≤ 2 * w)
    (hu2_l : w / 3 ≤ u2) (hu2_h : u2 ≤ 2 * w) (hv2_l : w / 3 ≤ v2) (hv2_h : v2 ≤ 2 * w) :
    |(w1 ^ 2 * (p * u1 + q * v1)) ^ ((1 : ℝ) / 3) -
      (w2 ^ 2 * (p * u2 + q * v2)) ^ ((1 : ℝ) / 3)| ≤
      7 * |w1 - w2| + 2 * |u1 - u2| + 2 * |v1 - v2| := by
  set z1 := p * u1 + q * v1
  set z2 := p * u2 + q * v2
  set f1 := w1 ^ 2 * z1
  set f2 := w2 ^ 2 * z2
  have hw_p : 0 < w := by linarith only [hw]
  have ⟨hz1_l, hz1_h⟩ := weighted_bounds (by linarith only [hp]) (by linarith only [hq]) hpq
    hu1_l hu1_h hv1_l hv1_h
  have ⟨hz2_l, hz2_h⟩ := weighted_bounds (by linarith only [hp]) (by linarith only [hq]) hpq
    hu2_l hu2_h hv2_l hv2_h
  have hf1_l : (2 / 3 : ℝ) * w ^ 3 ≤ f1 := by
    nlinarith only [hz1_l, pow_le_pow_left₀ (by linarith only [hw]) hw1_l 2, hw]
  have hf2_l : (2 / 3 : ℝ) * w ^ 3 ≤ f2 := by
    nlinarith only [hz2_l, pow_le_pow_left₀ (by linarith only [hw]) hw2_l 2, hw]
  have hcb_diff : ∀ {a b : ℝ}, (2 / 3 : ℝ) * w ^ 3 ≤ a → a ≤ b →
      b ^ ((1 : ℝ) / 3) - a ^ ((1 : ℝ) / 3) ≤ (b - a) / ((3 / 2 : ℝ) * w ^ 2) :=
    fun {a b} ha hab => by
      have ha_p : 0 < a := lt_of_lt_of_le (by positivity) ha
      have hs1 := cbrt_sub_le (Real.rpow_pos_of_pos ha_p ((1 : ℝ) / 3))
        (Real.rpow_le_rpow ha_p.le hab (by norm_num))
      rw [cbrt_cube (ha_p.le.trans hab), cbrt_cube ha_p.le] at hs1
      have hsq := half_sq_le_cbrt_sq (by linarith only [hw]) ha
      exact hs1.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity)
        (by linarith only [hsq]))
  have hf_diff : |f1 - f2| ≤ w ^ 2 * (10 * |w1 - w2| + 3 * |u1 - u2| + 3 * |v1 - v2|) := by
    have heq : f1 - f2 = (w1 + w2) * z1 * (w1 - w2) +
        w2 ^ 2 * (p * (u1 - u2) + q * (v1 - v2)) := by dsimp only [f1, f2, z1, z2]; ring
    have hwsum : w1 + w2 ≤ (5 / 2 : ℝ) * w := by linarith only [hw1_h, hw2_h]
    have hw2s : w2 ^ 2 ≤ (25 / 16 : ℝ) * w ^ 2 := by
      have hp := pow_le_pow_left₀ (by linarith only [hw, hw2_l]) hw2_h 2
      rw [mul_pow] at hp
      norm_num at hp
      exact hp
    have hdz : |p * (u1 - u2) + q * (v1 - v2)| ≤ (3 / 2 : ℝ) * (|u1 - u2| + |v1 - v2|) := by
      calc |p * (u1 - u2) + q * (v1 - v2)|
          ≤ |p * (u1 - u2)| + |q * (v1 - v2)| := abs_add_le _ _
        _ = p * |u1 - u2| + q * |v1 - v2| := by
            rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hp] : 0 < p),
              abs_of_pos (by linarith only [hq] : 0 < q)]
        _ ≤ (3 / 2 : ℝ) * (|u1 - u2| + |v1 - v2|) := by
            nlinarith only [hp', hq', abs_nonneg (u1 - u2), abs_nonneg (v1 - v2)]
    rw [heq]
    calc |(w1 + w2) * z1 * (w1 - w2) + w2 ^ 2 * (p * (u1 - u2) + q * (v1 - v2))|
        ≤ (w1 + w2) * z1 * |w1 - w2| + w2 ^ 2 * |p * (u1 - u2) + q * (v1 - v2)| := by
          have ht := abs_add_le ((w1 + w2) * z1 * (w1 - w2))
            (w2 ^ 2 * (p * (u1 - u2) + q * (v1 - v2)))
          rwa [abs_mul, abs_mul, abs_mul,
            abs_of_pos (by linarith only [hw, hw1_l, hw2_l] : 0 < w1 + w2),
            abs_of_pos (by linarith only [hz1_l, hw] : 0 < z1),
            abs_of_nonneg (sq_nonneg w2)] at ht
      _ ≤ 10 * w ^ 2 * |w1 - w2| + 3 * w ^ 2 * (|u1 - u2| + |v1 - v2|) := by
          refine add_le_add ?_ ?_
          · have hm := mul_le_mul hwsum hz1_h (by linarith only [hz1_l, hw]) (by linarith only [hw])
            exact mul_le_mul_of_nonneg_right
              (by linarith only [hm, show (5 / 2 : ℝ) * w * (4 * w) = 10 * w ^ 2 by ring])
              (abs_nonneg _)
          · have hm := mul_le_mul hw2s hdz (abs_nonneg _) (by positivity)
            have hpos : 0 ≤ w ^ 2 * (|u1 - u2| + |v1 - v2|) := by positivity
            linarith only [hm, hpos,
              show (25 / 16 : ℝ) * w ^ 2 * ((3 / 2 : ℝ) * (|u1 - u2| + |v1 - v2|)) =
                (75 / 32 : ℝ) * (w ^ 2 * (|u1 - u2| + |v1 - v2|)) by ring,
              show 3 * w ^ 2 * (|u1 - u2| + |v1 - v2|) =
                3 * (w ^ 2 * (|u1 - u2| + |v1 - v2|)) by ring]
      _ = w ^ 2 * (10 * |w1 - w2| + 3 * |u1 - u2| + 3 * |v1 - v2|) := by ring
  have habs_div : |f1 - f2| / ((3 / 2 : ℝ) * w ^ 2) ≤
      7 * |w1 - w2| + 2 * |u1 - u2| + 2 * |v1 - v2| := by
    rw [div_le_iff₀ (by positivity)]
    have hg : 0 ≤ (1 / 2 : ℝ) * w ^ 2 * |w1 - w2| := by positivity
    linarith only [hf_diff, hg,
      show (7 * |w1 - w2| + 2 * |u1 - u2| + 2 * |v1 - v2|) * ((3 / 2 : ℝ) * w ^ 2) =
        w ^ 2 * (10 * |w1 - w2| + 3 * |u1 - u2| + 3 * |v1 - v2|) +
        (1 / 2 : ℝ) * w ^ 2 * |w1 - w2| by ring]
  rcases le_total f1 f2 with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (Real.rpow_le_rpow (lt_of_lt_of_le (by positivity) hf1_l).le hle (by norm_num)))]
    exact (hcb_diff hf1_l hle).trans ((div_le_div_of_nonneg_right
      (by rw [abs_sub_comm]; exact le_abs_self _) (by positivity)).trans habs_div)
  · rw [abs_of_nonneg (sub_nonneg.mpr
      (Real.rpow_le_rpow (lt_of_lt_of_le (by positivity) hf2_l).le hle (by norm_num)))]
    exact (hcb_diff hf2_l hle).trans ((div_le_div_of_nonneg_right
      (le_abs_self _) (by positivity)).trans habs_div)

end
end Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerAlgebra
