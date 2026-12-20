module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Chapters.Ch07_MotherWavelets.QuasiMonotoneWavelet
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Paper.Library.Common.ElementaryExpBounds

/-!
# `Paper.Chapters.Ch07_MotherWavelets.GeluMishActivations` — Shared `mish` & `geluTanh` Primitives

Calculus-free, limit-free definitions, rational-exponential identities, global Lipschitz bounds,
and non-monotonicity proofs for `mish` and Hendrycks–Gimpel `geluTanh`, factored cleanly out of
`GeluMishScaleThreeWitness`.
-/

@[expose] public section
namespace Paper.Chapters.Ch07_MotherWavelets.GeluMishActivations

open Paper.Chapters.Ch07_MotherWavelets.QuasiMonotoneWavelet

noncomputable section
set_option autoImplicit false

/-! ## Section 1: Shared Logistic, Hyperbolic & Weighted-Linear Helpers -/

/-- Standard logistic sigmoid `1 / (1 + exp (-x))`. -/
abbrev sig (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

lemma sig_pos (x : ℝ) : 0 < sig x := by unfold sig; positivity

lemma sig_le_one (x : ℝ) : sig x ≤ 1 :=
  (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos (-x)])

lemma sig_mono {u v : ℝ} (huv : u ≤ v) : sig u ≤ sig v := by
  unfold sig
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith [Real.exp_le_exp.mpr (by linarith : -v ≤ -u)])

lemma one_div_one_add_exp_neg_eq (x : ℝ) :
    1 / (1 + Real.exp (-x)) = 1 - 1 / (1 + Real.exp x) := by
  have hinv : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  field_simp [(by positivity : 1 + Real.exp (-x) ≠ 0), (by positivity : 1 + Real.exp x ≠ 0)]
  linear_combination -hinv

lemma sig_sym (x : ℝ) : 1 - sig x = sig (-x) := by
  unfold sig
  rw [neg_neg, one_div_one_add_exp_neg_eq]
  ring

private lemma tanh_eq_exp_ratio (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  have hinv : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
    div_eq_div_iff (by positivity) (by positivity), h2x]
  linear_combination -2 * Real.exp x * hinv

private lemma mul_exp_neg_le_half (t : ℝ) : t * Real.exp (-t) ≤ 1 / 2 := by
  have h1 : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  have h2 : t * Real.exp (-t) ≤ Real.exp (-1) :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t)).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  refine h2.trans ?_
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])

private lemma mul_weight_lip {w : ℝ → ℝ} {L D : ℝ} (hD0 : 0 ≤ D) (hDL : D ≤ L) (h1L : 1 ≤ L)
    (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) (hw_mono : ∀ a b, a ≤ b → w a ≤ w b)
    (hpos : ∀ a b, 0 ≤ a → a ≤ b → a * (w b - w a) ≤ (L - 1) * (b - a))
    (hneg : ∀ a b, a ≤ b → b ≤ 0 → (-b) * (w b - w a) ≤ D * (b - a)) :
    (∀ a b, 0 ≤ a → a ≤ b → 0 ≤ b * w b - a * w a) ∧
    (∀ u v, |u * w u - v * w v| ≤ L * |u - v|) := by
  have hp : ∀ a b, 0 ≤ a → a ≤ b → 0 ≤ b * w b - a * w a ∧ b * w b - a * w a ≤ L * (b - a) :=
    fun a b ha hab => by
      have hdm : 0 ≤ w b - w a := sub_nonneg.mpr (hw_mono a b hab)
      rw [show b * w b - a * w a = (b - a) * w b + a * (w b - w a) by ring]
      exact ⟨by nlinarith [hw0 b, mul_nonneg ha hdm], by nlinarith [hw1 b, hpos a b ha hab]⟩
  have hn : ∀ a b, a ≤ b → b ≤ 0 →
      -D * (b - a) ≤ b * w b - a * w a ∧ b * w b - a * w a ≤ L * (b - a) :=
    fun a b hab hb => by
      have hdm : 0 ≤ w b - w a := sub_nonneg.mpr (hw_mono a b hab)
      rw [show b * w b - a * w a = (b - a) * w a - (-b) * (w b - w a) by ring]
      exact ⟨by nlinarith [hw0 a, hneg a b hab hb],
        by nlinarith [hw1 a, mul_nonneg (show 0 ≤ -b by linarith) hdm]⟩
  have hord : ∀ a b, a ≤ b →
      -D * (b - a) ≤ b * w b - a * w a ∧ b * w b - a * w a ≤ L * (b - a) := fun a b hab => by
    rcases le_total 0 a with ha | ha
    · exact ⟨by nlinarith [(hp a b ha hab).1], (hp a b ha hab).2⟩
    · rcases le_total b 0 with hb | hb
      · exact hn a b hab hb
      · have h1 := hn a 0 ha le_rfl
        have h2 := hp 0 b le_rfl hb
        rw [zero_mul] at h1 h2
        exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨fun a b ha hab => (hp a b ha hab).1, fun u v => ?_⟩
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv), abs_le]
    exact ⟨by nlinarith [(hord u v huv).1], (hord u v huv).2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu), abs_le]
    exact ⟨by nlinarith [(hord v u hvu).1], (hord v u hvu).2⟩

/-! ## Section 2: Mish (`mish`) Definition, Lipschitz Bound & Non-Monotonicity -/

/-- Mish activation `mish z = z * tanh(log(1 + exp z))`. -/
def mish (z : ℝ) : ℝ := z * Real.tanh (Real.log (1 + Real.exp z))

/-- Rational-exponential gating factor `mishW z = mish z / z`. -/
def mishW (z : ℝ) : ℝ :=
  (Real.exp z ^ 2 + 2 * Real.exp z) / (Real.exp z ^ 2 + 2 * Real.exp z + 2)

/-- Exact pure rational-exponential identity eliminating `Real.log` and `Real.tanh` from `mish`. -/
theorem mish_eq_exp_rat (z : ℝ) :
    mish z = z * (Real.exp z ^ 2 + 2 * Real.exp z) / (Real.exp z ^ 2 + 2 * Real.exp z + 2) := by
  unfold mish
  rw [tanh_eq_exp_ratio]
  rw [show Real.exp (2 * Real.log (1 + Real.exp z)) = (1 + Real.exp z) ^ 2 by
    rw [two_mul, Real.exp_add, Real.exp_log (by positivity), sq]]
  field_simp [(by positivity : Real.exp z ^ 2 + 2 * Real.exp z + 2 ≠ 0),
    (by positivity : (1 + Real.exp z) ^ 2 + 1 ≠ 0)]
  ring

lemma mish_eq_mul_w (z : ℝ) : mish z = z * mishW z := by
  rw [mish_eq_exp_rat, mishW, mul_div_assoc]

lemma mishW_bounds (z : ℝ) : 0 < mishW z ∧ mishW z ≤ 1 ∧ mishW z ≤ Real.exp z := by
  unfold mishW
  have hu := Real.exp_pos z
  have hd : 0 < Real.exp z ^ 2 + 2 * Real.exp z + 2 := by positivity
  exact ⟨by positivity, (div_le_one hd).mpr (by linarith),
    (div_le_iff₀ hd).mpr (by nlinarith [sq_nonneg (Real.exp z)])⟩

private lemma mishW_sub_bounds {a b : ℝ} (hab : a ≤ b) :
    0 ≤ mishW b - mishW a ∧
      mishW b - mishW a ≤ 4 * (b - a) / (Real.exp a ^ 2 + 2 * Real.exp a + 2) ∧
      mishW b - mishW a ≤ (b - a) * Real.exp b := by
  unfold mishW
  set u := Real.exp a
  set v := Real.exp b
  have hu : 0 < u := Real.exp_pos a
  have hv : 0 < v := Real.exp_pos b
  have huv : u ≤ v := Real.exp_le_exp.mpr hab
  have hdu : 0 < u ^ 2 + 2 * u + 2 := by positivity
  have hdv : 0 < v ^ 2 + 2 * v + 2 := by positivity
  have hdiff : (v ^ 2 + 2 * v) / (v ^ 2 + 2 * v + 2) - (u ^ 2 + 2 * u) / (u ^ 2 + 2 * u + 2) =
      2 * (v - u) * (v + u + 2) / ((v ^ 2 + 2 * v + 2) * (u ^ 2 + 2 * u + 2)) := by
    field_simp [hdv.ne', hdu.ne']
    ring
  have hvmu : v - u ≤ (b - a) * v := by
    have hm := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (-(b - a))] : 1 - (b - a) ≤ Real.exp (-(b - a))) hv.le
    rw [← Real.exp_add, show -(b - a) + b = a by ring] at hm
    linarith
  refine ⟨by rw [hdiff]; exact div_nonneg (by nlinarith) (mul_pos hdv hdu).le, ?_, ?_⟩
  · rw [hdiff, div_le_div_iff₀ (mul_pos hdv hdu) hdu]
    have h1 := mul_le_mul (show 2 * (v - u) ≤ 2 * ((b - a) * v) by linarith)
      (show v + u + 2 ≤ 2 * v + 2 by linarith) (by positivity) (by nlinarith)
    nlinarith [sub_nonneg.mpr hab]
  · rw [hdiff, div_le_iff₀ (mul_pos hdv hdu)]
    have hden : 2 * (v + u + 2) ≤ (v ^ 2 + 2 * v + 2) * (u ^ 2 + 2 * u + 2) := by nlinarith
    nlinarith [sub_nonneg.mpr huv, mul_pos hdv hdu]

lemma mish_pos_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : 0 ≤ mish b - mish a := by
  have hdm : 0 ≤ mishW b - mishW a := (mishW_sub_bounds hab).1
  rw [mish_eq_mul_w a, mish_eq_mul_w b,
    show b * mishW b - a * mishW a = (b - a) * mishW b + a * (mishW b - mishW a) by ring]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hab) (mishW_bounds b).1.le) (mul_nonneg ha hdm)

/-- Global `2`-Lipschitz continuity of `mish` (proved without calculus). -/
theorem mish_lipschitz (u v : ℝ) : |mish u - mish v| ≤ 2 * |u - v| := by
  rw [mish_eq_mul_w u, mish_eq_mul_w v]
  refine (mul_weight_lip (w := mishW) (L := 2) (D := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun z => (mishW_bounds z).1.le) (fun z => (mishW_bounds z).2.1)
    (fun _ _ hab => sub_nonneg.mp (mishW_sub_bounds hab).1)
    (fun a b ha hab => by
      have he : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      have ha_div : 4 * a / (Real.exp a ^ 2 + 2 * Real.exp a + 2) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg a])
      exact (mul_le_mul_of_nonneg_left (mishW_sub_bounds hab).2.1 ha).trans
        ((by ring : a * (4 * (b - a) / (Real.exp a ^ 2 + 2 * Real.exp a + 2)) =
          (b - a) * (4 * a / (Real.exp a ^ 2 + 2 * Real.exp a + 2))) ▸
          (mul_le_mul_of_nonneg_left ha_div (sub_nonneg.mpr hab)).trans_eq
            (by ring : (b - a) * 1 = (2 - 1) * (b - a))))
    (fun a b hab hb =>
      (mul_le_mul_of_nonneg_left (mishW_sub_bounds hab).2.2 (by linarith)).trans
        ((by ring_nf : (-b) * ((b - a) * Real.exp b) = (b - a) * ((-b) * Real.exp (-(-b)))) ▸
          (mul_le_mul_of_nonneg_left (mul_exp_neg_le_half (-b))
            (sub_nonneg.mpr hab)).trans_eq (by ring)))).2 u v

lemma mish_neg_eq (t : ℝ) :
    mish (-t) = -t * (1 + 2 * Real.exp t) / (1 + 2 * Real.exp t + 2 * Real.exp t ^ 2) := by
  rw [mish_eq_exp_rat, Real.exp_neg]
  set u := Real.exp t
  have hu_pos : 0 < u := Real.exp_pos t
  field_simp [hu_pos.ne', (by positivity : u⁻¹ ^ 2 + 2 * u⁻¹ + 2 ≠ 0),
    (by positivity : 1 + 2 * u + 2 * u ^ 2 ≠ 0)]

/-- Concrete proof that `mish` violates global monotonicity (`mish (-1) < mish (-2)`). -/
theorem mish_not_monotone : mish (-1) < mish (-2) ∧ ¬ (∀ u v : ℝ, u ≤ v → mish u ≤ mish v) := by
  set e := Real.exp 1
  have he : (5 / 2 : ℝ) < e := by linarith [Real.exp_one_gt_d9]
  have he2 : Real.exp 2 = e ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have hlt : mish (-1) < mish (-2) := by
    rw [mish_neg_eq 1, mish_neg_eq 2, he2, show (e ^ 2) ^ 2 = e ^ 4 by ring, ← sub_pos]
    have hd1 : 0 < 1 + 2 * e + 2 * e ^ 2 := by positivity
    have hd2 : 0 < 1 + 2 * e ^ 2 + 2 * e ^ 4 := by positivity
    rw [show -2 * (1 + 2 * e ^ 2) / (1 + 2 * e ^ 2 + 2 * e ^ 4) -
        -1 * (1 + 2 * e) / (1 + 2 * e + 2 * e ^ 2) =
        (4 * e ^ 5 - 6 * e ^ 4 - 4 * e ^ 3 - 6 * e ^ 2 - 2 * e - 1) /
          ((1 + 2 * e + 2 * e ^ 2) * (1 + 2 * e ^ 2 + 2 * e ^ 4)) by
      field_simp [hd1.ne', hd2.ne']
      ring]
    refine div_pos ?_ (mul_pos hd1 hd2)
    have ht : 0 < e - 5 / 2 := by linarith
    rw [show 4 * e ^ 5 - 6 * e ^ 4 - 4 * e ^ 3 - 6 * e ^ 2 - 2 * e - 1 =
        4 * (e - 5 / 2) ^ 5 + 44 * (e - 5 / 2) ^ 4 + 186 * (e - 5 / 2) ^ 3 +
          364 * (e - 5 / 2) ^ 2 + (1197 / 4) * (e - 5 / 2) + 201 / 4 by ring]
    positivity
  exact ⟨hlt, fun hmono => by linarith [hmono (-2) (-1) (by norm_num)]⟩

/-! ## Section 3: Tanh-GELU (`geluTanh`) Definition, Lipschitz Bound & Non-Monotonicity -/

/-- Standard Hendrycks–Gimpel tanh-GELU cubic argument `√(2/π) * (z + 0.044715 z^3)`. -/
def geluArg (z : ℝ) : ℝ := Real.sqrt (2 / Real.pi) * (z + (44715 / 1000000 : ℝ) * z ^ 3)

/-- Standard tanh-GELU activation `(z / 2) * (1 + tanh(√(2/π) * (z + 0.044715 z^3)))`. -/
def geluTanh (z : ℝ) : ℝ := (z / 2) * (1 + Real.tanh (geluArg z))

/-- Exact logistic representation `geluTanh z = z / (1 + exp(-(2 * geluArg z)))`. -/
theorem geluTanh_eq_sig (z : ℝ) : geluTanh z = z / (1 + Real.exp (-(2 * geluArg z))) := by
  unfold geluTanh
  rw [tanh_eq_exp_ratio]
  have hinv : Real.exp (2 * geluArg z) * Real.exp (-(2 * geluArg z)) = 1 := by
    rw [← Real.exp_add]; simp
  field_simp [(by positivity : Real.exp (2 * geluArg z) + 1 ≠ 0),
    (by positivity : 1 + Real.exp (-(2 * geluArg z)) ≠ 0)]
  linear_combination 2 * z * hinv

lemma geluTanh_eq_mul_sig (z : ℝ) : geluTanh z = z * sig (2 * geluArg z) := by
  rw [geluTanh_eq_sig, sig, mul_one_div]

lemma geluArg_neg (z : ℝ) : geluArg (-z) = -geluArg z := by unfold geluArg; ring

lemma geluAlpha_bounds :
    (7 / 10 : ℝ) < Real.sqrt (2 / Real.pi) ∧ Real.sqrt (2 / Real.pi) < 9 / 10 := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hlo : (7 / 10 : ℝ) ^ 2 < 2 / Real.pi := (lt_div_iff₀ (by linarith)).mpr (by nlinarith)
  have hhi : 2 / Real.pi < (9 / 10 : ℝ) ^ 2 := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) hlo
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    exact Real.sqrt_lt_sqrt (by positivity) hhi

lemma geluArg_mono {a b : ℝ} (hab : a ≤ b) : geluArg a ≤ geluArg b := by
  unfold geluArg
  have hcube : a ^ 3 ≤ b ^ 3 := by
    nlinarith [show b ^ 3 - a ^ 3 = (b - a) * ((b + a / 2) ^ 2 + 3 / 4 * a ^ 2) by ring,
      sq_nonneg (b + a / 2), sq_nonneg a]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)

lemma geluArg_ge_linear {x : ℝ} (hx : 0 ≤ x) : (7 / 5 : ℝ) * x ≤ 2 * geluArg x := by
  unfold geluArg
  have hα := geluAlpha_bounds.1
  have h3 : 0 ≤ (44715 / 1000000 : ℝ) * x ^ 3 := by positivity
  nlinarith

private lemma geluSig_mul_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * (sig (2 * geluArg y) - sig (2 * geluArg x)) ≤ 2 * (y - x) := by
  have hU := geluArg_ge_linear hx
  rcases le_total 1 (y - x) with hbig | hsmall
  · have htriv : sig (2 * geluArg y) - sig (2 * geluArg x) ≤ 1 / (1 + Real.exp (2 * geluArg x)) := by
      have h1 := sig_le_one (2 * geluArg y)
      have hs := sig_sym (2 * geluArg x)
      unfold sig at hs
      rw [neg_neg] at hs
      linarith
    have hx_bd : x / (1 + Real.exp (2 * geluArg x)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Real.add_one_le_exp (2 * geluArg x)])
    have hmul := mul_le_mul_of_nonneg_left htriv hx
    rw [mul_one_div] at hmul
    linarith
  · have hsig := (sigmoid_sub_bounds
      (by linarith [geluArg_mono hxy] : 2 * geluArg x ≤ 2 * geluArg y)).2.1
    have hα_hi := geluAlpha_bounds.2
    have hdiff_le : 2 * geluArg y - 2 * geluArg x ≤
        (9 / 5 : ℝ) * (y - x) * (1 + (3 / 20 : ℝ) * (x + 1) ^ 2) := by
      rw [show 2 * geluArg y - 2 * geluArg x = 2 * Real.sqrt (2 / Real.pi) * (y - x) *
          (1 + (44715 / 1000000 : ℝ) * (y ^ 2 + x * y + x ^ 2)) by unfold geluArg; ring]
      exact mul_le_mul (by nlinarith) (by nlinarith [sq_nonneg (x + 1)])
        (by nlinarith [sq_nonneg (y + x / 2), sq_nonneg x]) (by nlinarith)
    have hexp4 : (1 + (7 / 20 : ℝ) * x) ^ 4 ≤ Real.exp (2 * geluArg x) := by
      have hp := pow_le_pow_left₀ (by linarith)
        (by linarith [Real.add_one_le_exp ((7 / 20 : ℝ) * x)] :
          1 + (7 / 20 : ℝ) * x ≤ Real.exp ((7 / 20 : ℝ) * x)) 4
      rw [← Real.exp_nat_mul] at hp
      exact hp.trans (Real.exp_le_exp.mpr (by push_cast; linarith))
    have hpoly : x * ((9 / 5 : ℝ) * (1 + (3 / 20 : ℝ) * (x + 1) ^ 2)) ≤
        2 * (1 + (1 + (7 / 20 : ℝ) * x) ^ 4) := by
      have hd : 2 * (1 + (1 + (7 / 20 : ℝ) * x) ^ 4) -
          x * ((9 / 5 : ℝ) * (1 + (3 / 20 : ℝ) * (x + 1) ^ 2)) =
          4 + (73 / 100 : ℝ) * x + (93 / 100 : ℝ) * x ^ 2 +
            (73 / 1000 : ℝ) * x ^ 3 + (2401 / 80000 : ℝ) * x ^ 4 := by ring
      linarith [show (0 : ℝ) ≤ 4 + (73 / 100 : ℝ) * x + (93 / 100 : ℝ) * x ^ 2 +
          (73 / 1000 : ℝ) * x ^ 3 + (2401 / 80000 : ℝ) * x ^ 4 by positivity]
    have hden_pos : 0 < 1 + Real.exp (2 * geluArg x) := by positivity
    have hfrac2 : x * ((9 / 5 : ℝ) * (1 + (3 / 20 : ℝ) * (x + 1) ^ 2)) /
        (1 + Real.exp (2 * geluArg x)) ≤ 2 := (div_le_iff₀ hden_pos).mpr (by linarith)
    have h1 := (mul_le_mul_of_nonneg_left hsig hx).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff_le hden_pos.le) hx)
    refine h1.trans ((by ring :
      x * ((9 / 5 : ℝ) * (y - x) * (1 + (3 / 20 : ℝ) * (x + 1) ^ 2) / (1 + Real.exp (2 * geluArg x))) =
      (y - x) * (x * ((9 / 5 : ℝ) * (1 + (3 / 20 : ℝ) * (x + 1) ^ 2)) / (1 + Real.exp (2 * geluArg x)))) ▸
      (mul_le_mul_of_nonneg_left hfrac2 (sub_nonneg.mpr hxy)).trans_eq (by ring))

lemma geluTanh_pos_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : 0 ≤ geluTanh b - geluTanh a := by
  have harg : 2 * geluArg a ≤ 2 * geluArg b := by linarith [geluArg_mono hab]
  rw [geluTanh_eq_mul_sig a, geluTanh_eq_mul_sig b,
    show b * sig (2 * geluArg b) - a * sig (2 * geluArg a) =
      (b - a) * sig (2 * geluArg b) + a * (sig (2 * geluArg b) - sig (2 * geluArg a)) by ring]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sig_pos _).le)
    (mul_nonneg ha (sub_nonneg.mpr (sig_mono harg)))

/-- Global `3`-Lipschitz continuity of `geluTanh` (proved without calculus). -/
theorem geluTanh_lipschitz (u v : ℝ) : |geluTanh u - geluTanh v| ≤ 3 * |u - v| := by
  rw [geluTanh_eq_mul_sig u, geluTanh_eq_mul_sig v]
  refine (mul_weight_lip (w := fun z => sig (2 * geluArg z)) (L := 3) (D := 2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun z => (sig_pos _).le) (fun z => sig_le_one _)
    (fun _ _ hab => sig_mono (by linarith [geluArg_mono hab]))
    (fun a b ha hab => by linarith [geluSig_mul_sub_le ha hab])
    (fun a b hab hb => by
      have hsym : sig (2 * geluArg b) - sig (2 * geluArg a) =
          sig (2 * geluArg (-a)) - sig (2 * geluArg (-b)) := by
        have h1 := sig_sym (2 * geluArg b)
        have h2 := sig_sym (2 * geluArg a)
        rw [geluArg_neg, geluArg_neg, show 2 * -geluArg a = -(2 * geluArg a) by ring,
          show 2 * -geluArg b = -(2 * geluArg b) by ring]
        linarith
      rw [hsym]
      exact (geluSig_mul_sub_le (x := -b) (y := -a) (by linarith) (by linarith)).trans_eq
        (by ring))).2 u v

/-- Concrete proof that `geluTanh` violates global monotonicity (`geluTanh (-1) < geluTanh (-2)`). -/
theorem geluTanh_not_monotone :
    geluTanh (-1) < geluTanh (-2) ∧ ¬ (∀ u v : ℝ, u ≤ v → geluTanh u ≤ geluTanh v) := by
  have h1 : 1 < Real.exp (2 * geluArg 1) :=
    Real.one_lt_exp_iff.mpr (by linarith [geluArg_ge_linear (show (0 : ℝ) ≤ 1 by norm_num)])
  have hgap : (91 / 50 : ℝ) ≤ 2 * geluArg 2 - 2 * geluArg 1 := by
    rw [show 2 * geluArg 2 - 2 * geluArg 1 =
        2 * Real.sqrt (2 / Real.pi) * (1 + 7 * (44715 / 1000000 : ℝ)) by unfold geluArg; ring]
    nlinarith [geluAlpha_bounds.1]
  have h3 : (3 : ℝ) < Real.exp (2 * geluArg 2 - 2 * geluArg 1) := by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 + 91 / 100)
      (by linarith [Real.add_one_le_exp (91 / 100 : ℝ)] : (1 + 91 / 100 : ℝ) ≤ Real.exp (91 / 100)) 2
    rw [← Real.exp_nat_mul] at hsq
    linarith [show (3 : ℝ) < (1 + 91 / 100 : ℝ) ^ 2 by norm_num,
      Real.exp_le_exp.mpr (show (2 : ℕ) * (91 / 100 : ℝ) ≤ 2 * geluArg 2 - 2 * geluArg 1 by
        push_cast; linarith)]
  have hexp_lt : 1 + 2 * Real.exp (2 * geluArg 1) < Real.exp (2 * geluArg 2) := by
    have hm := mul_lt_mul_of_pos_right h3 (Real.exp_pos (2 * geluArg 1))
    rw [← Real.exp_add, sub_add_cancel] at hm
    linarith
  have hlt : geluTanh (-1) < geluTanh (-2) := by
    rw [geluTanh_eq_sig, geluTanh_eq_sig, geluArg_neg, geluArg_neg,
      show -(2 * -geluArg 1) = 2 * geluArg 1 by ring,
      show -(2 * -geluArg 2) = 2 * geluArg 2 by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact ⟨hlt, fun hmono => by linarith [hmono (-2) (-1) (by norm_num)]⟩

/-! ## Section 4: Elementary `silu` Quadratic Secant & Even-Difference Curvature Bounds -/

private lemma silu_local_two_point_quad_bound {a v u : ℝ} (ha : |a| = 1) (hvu : |v| + |u| ≤ 1 / 4) :
    |silu (a + v + u) - silu (a + v) - (sig a + a * sig a * (1 - sig a)) * u| ≤
      (5 / 2 : ℝ) * (2 * |v| + |u|) * |u| := by
  have hη : ∀ w : ℝ, |w| ≤ 1 / 4 → 0 ≤ Real.exp (-w) - 1 + w ∧ Real.exp (-w) - 1 + w ≤ w ^ 2 := fun w hw => by
    have hew : Real.exp |w| ≤ 2 := by
      nlinarith [Real.exp_pos |w|, show Real.exp |w| ^ 2 ≤ (2 : ℝ) ^ 2 by
        rw [sq, ← Real.exp_add]; exact (Real.exp_le_exp.mpr (by linarith : |w| + |w| ≤ 1)).trans
          (by linarith [Real.exp_one_lt_d9])]
    have hb := Paper.Library.Common.ElementaryExpBounds.exp_sub_one_sub_bounds (-w)
    rw [abs_neg, neg_sq] at hb; exact ⟨by linarith [hb.1], by nlinarith [hb.2, sq_nonneg w]⟩
  have hsig_diff : ∀ y w : ℝ, sig (y + w) - sig y = sig (y + w) * (1 - sig y) * (1 - Real.exp (-w)) := fun y w => by
    unfold sig; have h1 : 0 < 1 + Real.exp (-(y + w)) := by positivity
    have h2 : 0 < 1 + Real.exp (-y) := by positivity
    rw [show -(y + w) = -y + -w by ring, Real.exp_add] at h1 ⊢; field_simp [h1.ne', h2.ne']; ring
  have hsig_prod : ∀ y w : ℝ, |w| ≤ 1 / 4 → sig (y + w) * (1 - sig y) ≤ 1 / 3 := fun y w hw => by
    rw [sig_sym]; unfold sig; rw [neg_neg, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsq : ∀ r : ℝ, Real.exp (r / 2) ^ 2 = Real.exp r := fun r => by rw [sq, ← Real.exp_add]; congr 1; ring
    have hlo : (7 / 8 : ℝ) ≤ Real.exp (-w / 2) :=
      (by linarith [(abs_le.mp hw).2] : (7 / 8 : ℝ) ≤ -w / 2 + 1).trans (Real.add_one_le_exp _)
    nlinarith [sq_nonneg (Real.exp (-(y + w) / 2) - Real.exp (y / 2)), hsq (-(y + w)), hsq y, hsq (-w),
      show Real.exp (-(y + w) / 2) * Real.exp (y / 2) = Real.exp (-w / 2) by rw [← Real.exp_add]; congr 1; ring,
      show Real.exp (-(y + w)) * Real.exp y = Real.exp (-w) by rw [← Real.exp_add]; congr 1; ring]
  have hsig_lip : ∀ y w : ℝ, |w| ≤ 1 / 4 → |sig (y + w) - sig y| ≤ (1 / 2) * |w| := fun y w hw => by
    have he := hη w hw
    have h1w : |1 - Real.exp (-w)| ≤ (5 / 4) * |w| := by
      have ha1 := abs_sub w (Real.exp (-w) - 1 + w)
      rw [show w - (Real.exp (-w) - 1 + w) = 1 - Real.exp (-w) by ring, abs_of_nonneg he.1] at ha1
      nlinarith [sq_abs w, abs_nonneg w]
    rw [hsig_diff y w, abs_mul, abs_of_nonneg (mul_nonneg (sig_pos _).le (by linarith [sig_le_one y]))]
    nlinarith [hsig_prod y w hw, mul_nonneg (sig_pos (y + w)).le (show 0 ≤ 1 - sig y by linarith [sig_le_one y]),
      abs_nonneg (1 - Real.exp (-w)), abs_nonneg w]
  set x : ℝ := a + v; set p : ℝ := sig a; set q : ℝ := 1 - p; set η : ℝ := Real.exp (-u) - 1 + u
  have hv : |v| ≤ 1 / 4 := by linarith [abs_nonneg u]
  have hu : |u| ≤ 1 / 4 := by linarith [abs_nonneg v]
  have hp0 : 0 ≤ p := (sig_pos a).le; have hp1 : p ≤ 1 := sig_le_one a
  have h1sx0 : 0 ≤ 1 - sig x := by linarith [sig_le_one x]
  have h1sx1 : 1 - sig x ≤ 1 := by linarith [sig_pos x]
  have hsx : |sig x - p| ≤ (1 / 2) * |v| := hsig_lip a v hv
  have hsxu : |sig (x + u) - p| ≤ (1 / 2) * (|v| + |u|) := by
    rw [show x + u = a + (v + u) by dsimp [x]; ring]
    exact (hsig_lip a (v + u) ((abs_add_le v u).trans hvu)).trans (by linarith [abs_add_le v u])
  have hs_inc : |sig (x + u) - sig x| ≤ (1 / 2) * |u| := hsig_lip x u hu
  have hηu := hη u hu
  have hs_q : |sig (x + u) - sig x - p * q * u| ≤ (|v| + |u|) * |u| := by
    rw [show sig (x + u) - sig x - p * q * u =
        ((sig (x + u) - p) * (1 - sig x) - p * (sig x - p)) * u - sig (x + u) * (1 - sig x) * η by
      have := hsig_diff x u; dsimp [q, η]; linarith]
    have h1 := abs_sub (((sig (x + u) - p) * (1 - sig x) - p * (sig x - p)) * u) (sig (x + u) * (1 - sig x) * η)
    have h2 := abs_sub ((sig (x + u) - p) * (1 - sig x)) (p * (sig x - p))
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (sig_pos _).le h1sx0), abs_of_nonneg hηu.1] at h1
    rw [abs_mul, abs_mul, abs_of_nonneg h1sx0, abs_of_nonneg hp0] at h2
    have hlin : |sig (x + u) - p| * (1 - sig x) + p * |sig x - p| ≤ |v| + (1 / 2) * |u| := by
      nlinarith [abs_nonneg (sig (x + u) - p), abs_nonneg (sig x - p)]
    nlinarith [hsig_prod x u hu, mul_nonneg (sig_pos (x + u)).le h1sx0, sq_abs u, abs_nonneg u]
  rw [show silu (a + v + u) - silu (a + v) - (p + a * p * q) * u =
      a * (sig (x + u) - sig x - p * q * u) + v * (sig (x + u) - sig x) + u * (sig (x + u) - p) by
        dsimp [p, x]; unfold silu sig; ring]
  have h1 := abs_add_le (a * (sig (x + u) - sig x - p * q * u) + v * (sig (x + u) - sig x)) (u * (sig (x + u) - p))
  have h2 := abs_add_le (a * (sig (x + u) - sig x - p * q * u)) (v * (sig (x + u) - sig x))
  rw [abs_mul] at h1; rw [abs_mul, abs_mul, ha, one_mul] at h2; nlinarith [abs_nonneg v, abs_nonneg u]

/-- Two-point elementary quadratic secant and even-difference curvature bounds for `silu` at
`z₂ = 0`, `h = 1`, `r_win = 1 / 32`, `c_even = 2 / 9`, `M₂ = 5 / 2`, and `c₂ > 3 / 8`. -/
theorem silu_symSecant_two_point_quad_and_even_bounds :
    let c₂ : ℝ := (Real.exp 1 ^ 2 + 2 * Real.exp 1 - 1) / (2 * (Real.exp 1 + 1) ^ 2)
    (3 / 8 : ℝ) < c₂ ∧ c₂ < 1 / 2 ∧ (5 / 32 : ℝ) ≤ c₂ / 2 ∧
      (∀ v u : ℝ, |v| + |u| ≤ 1 / 4 →
        |Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.symSecant silu 1 (v + u) -
          Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.symSecant silu 1 v - c₂ * u| ≤
          (5 / 2 : ℝ) * (2 * |v| + |u|) * |u|) ∧
      (∀ v u : ℝ, |v| + |u| ≤ 1 / 32 →
        |Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.symSecant silu 1 (v + u) -
          Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.symSecant silu 1 v - c₂ * u| ≤
          (5 / 32 : ℝ) * |u|) ∧
      (∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 1 / 4 →
        ((2 / 9 : ℝ) / 2) * (u₂ ^ 2 - u₁ ^ 2) ≤
          ((silu u₂ + silu (-u₂)) / 2 - silu 0) - ((silu u₁ + silu (-u₁)) / 2 - silu 0)) := by
  intro c₂; set e : ℝ := Real.exp 1
  set S := Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.symSecant
  have he_lo : (5 / 2 : ℝ) < e := by linarith [Real.exp_one_gt_d9]
  have he_hi : e < 3 := by linarith [Real.exp_one_lt_d9]
  have hc2_lo : (3 / 8 : ℝ) < c₂ := by dsimp [c₂]; rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hc2_hi : c₂ < 1 / 2 := by dsimp [c₂]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hquad : ∀ v u : ℝ, |v| + |u| ≤ 1 / 4 →
      |S silu 1 (v + u) - S silu 1 v - c₂ * u| ≤ (5 / 2 : ℝ) * (2 * |v| + |u|) * |u| := fun v u hvu => by
    have hinv : e * Real.exp (-1) = 1 := by dsimp [e]; rw [← Real.exp_add]; simp
    have hsig1 : sig 1 = e / (e + 1) := by
      unfold sig; field_simp [(by positivity : 1 + Real.exp (-1) ≠ 0), (by positivity : e + 1 ≠ 0)]
      linear_combination -hinv
    have hsigm1 : sig (-1) = 1 / (e + 1) := by unfold sig; rw [neg_neg, add_comm]
    have hb1 := silu_local_two_point_quad_bound (a := 1) (v := v) (u := u) (by norm_num) hvu
    have hbm1 := silu_local_two_point_quad_bound (a := -1) (v := v) (u := u) (by norm_num) hvu
    rw [show sig 1 + 1 * sig 1 * (1 - sig 1) = (e ^ 2 + 2 * e) / (e + 1) ^ 2 by
      rw [hsig1]; field_simp [(by positivity : e + 1 ≠ 0)]; ring] at hb1
    rw [show sig (-1) + (-1) * sig (-1) * (1 - sig (-1)) = 1 / (e + 1) ^ 2 by
      rw [hsigm1]; field_simp [(by positivity : e + 1 ≠ 0)]; ring] at hbm1
    rw [show S silu 1 (v + u) - S silu 1 v - c₂ * u =
        ((silu (1 + v + u) - silu (1 + v) - (e ^ 2 + 2 * e) / (e + 1) ^ 2 * u) -
          (silu (-1 + v + u) - silu (-1 + v) - 1 / (e + 1) ^ 2 * u)) / 2 by
      simp only [S, Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.symSecant,
        show v + u + 1 = 1 + v + u by ring, show v + u - 1 = -1 + v + u by ring,
        show v + 1 = 1 + v by ring, show v - 1 = -1 + v by ring]
      dsimp [c₂]; field_simp [(by positivity : e + 1 ≠ 0)]; ring, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_sub (silu (1 + v + u) - silu (1 + v) - (e ^ 2 + 2 * e) / (e + 1) ^ 2 * u)
      (silu (-1 + v + u) - silu (-1 + v) - 1 / (e + 1) ^ 2 * u)]
  refine ⟨hc2_lo, hc2_hi, by linarith, hquad, fun v u hvu =>
    (hquad v u (by linarith)).trans (by nlinarith [abs_nonneg v, abs_nonneg u]), fun u₁ u₂ hu₁ h12 hu₂ => ?_⟩
  have hsig_gap : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 / 4 → (b - a) / 9 ≤ sig b - sig a := fun a b ha hab hb => by
    have hr : ∀ x : ℝ, sig x = Real.exp x / (1 + Real.exp x) := fun x => by
      unfold sig; rw [one_div_one_add_exp_neg_eq]; field_simp [(by positivity : 1 + Real.exp x ≠ 0)]; ring
    have hhalf : ∀ x : ℝ, x ≤ 1 / 4 → Real.exp x ≤ 2 := fun x hx => by
      nlinarith [Real.exp_pos x, show Real.exp x ^ 2 ≤ (2 : ℝ) ^ 2 by
        rw [sq, ← Real.exp_add]; exact (Real.exp_le_exp.mpr (by linarith : x + x ≤ 1)).trans (by linarith)]
    have hnum : b - a ≤ Real.exp b - Real.exp a := by
      have hm := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (b - a)] : b - a ≤ Real.exp (b - a) - 1) (Real.exp_pos a).le
      rw [show Real.exp a * (Real.exp (b - a) - 1) = Real.exp b - Real.exp a by rw [mul_sub, ← Real.exp_add, mul_one]; congr 1; ring] at hm
      nlinarith [Real.one_le_exp ha, sub_nonneg.mpr hab]
    rw [hr b, hr a, show Real.exp b / (1 + Real.exp b) - Real.exp a / (1 + Real.exp a) = (Real.exp b - Real.exp a) / ((1 + Real.exp b) * (1 + Real.exp a)) by
      field_simp [(by positivity : 1 + Real.exp b ≠ 0), (by positivity : 1 + Real.exp a ≠ 0)]; ring]
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity)
      (by nlinarith [hhalf b hb, hhalf a (hab.trans hb), Real.exp_pos a, Real.exp_pos b])).trans (div_le_div_of_nonneg_right hnum (by positivity))
  have hsym : ∀ u : ℝ, (silu u + silu (-u)) / 2 - silu 0 = u * (sig u - sig 0) := fun u => by
    have hsm : silu (-u) = -u * (1 - sig u) := by rw [sig_sym]; unfold silu sig; ring
    rw [hsm, show silu 0 = 0 by unfold silu; norm_num, show sig 0 = 1 / 2 by unfold sig; norm_num,
      show silu u = u * sig u by unfold silu sig; ring]; ring
  rw [hsym u₂, hsym u₁, show u₂ * (sig u₂ - sig 0) - u₁ * (sig u₁ - sig 0) =
    (u₂ - u₁) * (sig u₂ - sig 0) + u₁ * (sig u₂ - sig u₁) by ring]
  nlinarith [hsig_gap 0 u₂ le_rfl (by linarith) hu₂, hsig_gap u₁ u₂ hu₁ h12 hu₂]

/-- Concrete elementary quadratic secant and even-difference curvature bounds for `silu` at
`z₂ = 0`, `h = 1`, `r_win = 1 / 16`, `c_even = 2 / 9`, `M₂ = 5 / 2`, and `c₂ > 3 / 8`. -/
theorem silu_symSecant_quad_and_even_bounds :
    let c₂ : ℝ := (Real.exp 1 ^ 2 + 2 * Real.exp 1 - 1) / (2 * (Real.exp 1 + 1) ^ 2)
    (3 / 8 : ℝ) < c₂ ∧ c₂ < 1 / 2 ∧ (5 / 2 : ℝ) * (1 / 16 : ℝ) ≤ c₂ / 2 ∧
      (∀ u : ℝ, |u| ≤ 1 / 16 →
        |Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.symSecant silu 1 u -
          Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.symSecant silu 1 0 - c₂ * u| ≤
          (5 / 2 : ℝ) * u ^ 2) ∧
      (∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 1 / 16 →
        ((2 / 9 : ℝ) / 2) * (u₂ ^ 2 - u₁ ^ 2) ≤
          ((silu u₂ + silu (-u₂)) / 2 - silu 0) - ((silu u₁ + silu (-u₁)) / 2 - silu 0)) := by
  obtain ⟨hc2_lo, hc2_hi, hM, hq, _, hev⟩ := silu_symSecant_two_point_quad_and_even_bounds
  exact ⟨hc2_lo, hc2_hi, by linarith, fun u hu => by
      have h0 := hq 0 u (by simp; linarith)
      simp only [zero_add, abs_zero, mul_zero] at h0
      exact h0.trans_eq (by rw [← sq_abs u, sq]; ring),
    fun u₁ u₂ hu₁ h12 hu₂ => hev u₁ u₂ hu₁ h12 (by linarith)⟩

end
end Paper.Chapters.Ch07_MotherWavelets.GeluMishActivations
