module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicLaplacian.Wavelets.ReluHaarWavelets
public import Paper.Library.HarmonicLaplacian.DataAndPackets.HighDimPacketDefs
import Mathlib.Tactic

/-!
# Paper.Library.HarmonicLaplacian.DataAndPackets.PyramidOverlapIntegrals

High-dimensional `L¹` ReLU pyramid definitions, coordinate derivatives, and concentric/half-shift `H¹` overlap integral evaluations.
-/

namespace Paper.Library.HarmonicLaplacian.DataAndPackets.PyramidOverlapIntegrals

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicLaplacian.Wavelets.ReluHaarWavelets
open Paper.Library.HarmonicLaplacian.DataAndPackets.HighDimPacketDefs
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Normalized `ℓ¹`-pyramid atom, scalar weak sign, coordinate gradient, `{0, 1}^d` corner, and 2D vector. -/
def l1Pyramid {d : ℕ} (c : Fin d → ℝ) (ρ : ℝ) (x : Fin d → ℝ) : ℝ :=
  max (1 - (∑ j : Fin d, |x j - c j|) / ρ) 0
def sgnReal (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0
def l1PyramidGrad {d : ℕ} (c : Fin d → ℝ) (ρ : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j => if ∑ k : Fin d, |x k - c k| < ρ then -(sgnReal (x j - c j)) / ρ else 0
def boolCorner {d : ℕ} (u : Fin d → Bool) : Fin d → ℝ := fun k => if u k then 1 else 0
def vec2 (x₁ x₂ : ℝ) : Fin 2 → ℝ := fun j => if j = 0 then x₁ else x₂

lemma vec2_zero (x₁ x₂ : ℝ) : vec2 x₁ x₂ 0 = x₁ := by simp [vec2]
lemma vec2_one (x₁ x₂ : ℝ) : vec2 x₁ x₂ 1 = x₂ := by simp [vec2]
lemma sgnReal_pos {t : ℝ} (ht : 0 < t) : sgnReal t = 1 := by simp [sgnReal, ht]
lemma sgnReal_neg {t : ℝ} (ht : t < 0) : sgnReal t = -1 := by
  simp [sgnReal, ht, not_lt.mpr ht.le]
lemma sgnReal_sq {t : ℝ} (ht : t ≠ 0) : sgnReal t * sgnReal t = 1 := by
  rcases lt_or_gt_of_ne ht with h | h <;> [rw [sgnReal_neg h]; rw [sgnReal_pos h]] <;> norm_num

lemma l1Pyramid_eq_zero_of_le {d : ℕ} (c : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin d → ℝ) (hx : ρ ≤ ∑ j : Fin d, |x j - c j|) : l1Pyramid c ρ x = 0 := by
  unfold l1Pyramid; have h1 := (one_le_div hρ).mpr hx; exact max_eq_right (by linarith)

lemma l1Pyramid_fintype_interpolation {ι : Type*} [Fintype ι] {d : ℕ}
    (c : ι → (Fin d → ℝ)) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ i j : ι, i ≠ j → 2 * ρ ≤ ∑ k : Fin d, |c i k - c j k|)
    (r : ι → ℝ) (j : ι) : (∑ i : ι, r i * l1Pyramid (c i) ρ (c j)) = r j := by
  rw [Finset.sum_eq_single j]
  · simp [l1Pyramid]
  · intro i _ hij
    have hcomm : ∑ k : Fin d, |c j k - c i k| = ∑ k : Fin d, |c i k - c j k| :=
      Finset.sum_congr rfl fun k _ => abs_sub_comm (c j k) (c i k)
    rw [l1Pyramid_eq_zero_of_le (c i) hρ (c j) (by linarith [hsep i j hij]), mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma boolCorner_sep {d : ℕ} {u v : Fin d → Bool} (huv : u ≠ v) :
    1 ≤ ∑ k : Fin d, |boolCorner u k - boolCorner v k| := by
  have hex : ∃ k : Fin d, u k ≠ v k := by
    by_contra hcon; apply huv; ext k; by_contra hk; exact hcon ⟨k, hk⟩
  obtain ⟨k₀, hk₀⟩ := hex
  have hk_one : |boolCorner u k₀ - boolCorner v k₀| = 1 := by
    cases hu : u k₀ <;> cases hv : v k₀ <;> simp_all [boolCorner]
  exact hk_one ▸ Finset.single_le_sum (f := fun k => |boolCorner u k - boolCorner v k|)
    (fun k _ => abs_nonneg _) (Finset.mem_univ k₀)

lemma hasDerivAt_l1Pyramid_coord {d : ℕ} (c : Fin d → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Fin d → ℝ) (j : Fin d) (hin : ∑ k : Fin d, |x k - c k| < ρ) (hneq : x j ≠ c j) :
    HasDerivAt (fun t : ℝ => l1Pyramid c ρ (fun k => if k = j then t else x k))
      (l1PyramidGrad c ρ x j) (x j) := by
  set ε : ℝ := min |x j - c j| (ρ - ∑ k : Fin d, |x k - c k|)
  have hε : 0 < ε := lt_min (abs_pos.mpr (sub_ne_zero.mpr hneq)) (sub_pos.mpr hin)
  set rest : ℝ := ∑ k ∈ Finset.univ.erase j, |x k - c k|
  have hsplit : ∑ k : Fin d, |x k - c k| = |x j - c j| + rest :=
    (Finset.add_sum_erase Finset.univ (fun k => |x k - c k|) (Finset.mem_univ j)).symm
  set s : ℝ := sgnReal (x j - c j)
  set C : ℝ := 1 - (rest - s * c j) / ρ
  have h_eq : ∀ᶠ t in nhds (x j),
      l1Pyramid c ρ (fun k => if k = j then t else x k) = C + (-s / ρ) * t := by
    filter_upwards [Ioo_mem_nhds (by linarith : x j - ε < x j) (by linarith : x j < x j + ε)] with t ht
    have hε1 : ε ≤ |x j - c j| := min_le_left _ _
    have ht_abs : |t - c j| = s * (t - c j) := by
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt)] at hε1
        rw [abs_of_neg (by linarith [ht.2]), show s = -1 from sgnReal_neg (sub_neg.mpr hlt)]; ring
      · rw [abs_of_pos (sub_pos.mpr hgt)] at hε1
        rw [abs_of_pos (by linarith [ht.1]), show s = 1 from sgnReal_pos (sub_pos.mpr hgt)]; ring
    have hsum_t : ∑ k : Fin d, |(if k = j then t else x k) - c k| = |t - c j| + rest := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte]; congr 1
      exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
    have hsum_lt : ∑ k : Fin d, |(if k = j then t else x k) - c k| < ρ := by
      have htri : |t - c j| ≤ |t - x j| + |x j - c j| := by
        simpa [sub_add_sub_cancel] using abs_add_le (t - x j) (x j - c j)
      have ht_dist : |t - x j| < ε := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hε2 : ε ≤ ρ - ∑ k : Fin d, |x k - c k| := min_le_right _ _; linarith
    have hdiv := (div_le_one hρ).mpr hsum_lt.le
    unfold l1Pyramid; rw [max_eq_left (by linarith), hsum_t, ht_abs]
    dsimp [C]; have hρne : ρ ≠ 0 := hρ.ne'; field_simp; ring
  have hd : HasDerivAt (fun t : ℝ => C + (-s / ρ) * t) (l1PyramidGrad c ρ x j) (x j) := by
    refine (((hasDerivAt_id (x j)).const_mul (-s / ρ)).const_add C).congr_deriv ?_
    simp only [l1PyramidGrad, hin, ↓reduceIte, s]; ring
  exact hd.congr_of_eventuallyEq h_eq

lemma integral_even_cutoff {L a C : ℝ} (ha : 0 < a) (haL : a ≤ L) {h : ℝ → ℝ}
    (hin : ∀ y : ℝ, y ≠ 0 → |y| < a → h y = C) (hout : ∀ y : ℝ, a ≤ |y| → h y = 0) :
    ∫ y in (-L)..L, h y = 2 * a * C := by
  have h1 : ∀ y ∈ Set.Ioo (-L) (-a), h y = 0 := fun y hy => hout y (by rw [abs_of_neg (by linarith [hy.2, ha])]; linarith [hy.2])
  have h2 : ∀ y ∈ Set.Ioo (-a) 0, h y = C := fun y hy => hin y hy.2.ne (by rw [abs_of_neg hy.2]; linarith [hy.1])
  have h3 : ∀ y ∈ Set.Ioo 0 a, h y = C := fun y hy => hin y hy.1.ne' (by rw [abs_of_pos hy.1]; linarith [hy.2])
  have h4 : ∀ y ∈ Set.Ioo a L, h y = 0 := fun y hy => hout y (by rw [abs_of_pos (by linarith [hy.1, ha])]; linarith [hy.1])
  have hi1 := intervalIntegrable_congr_Ioo (by linarith : -L ≤ -a) intervalIntegrable_const h1
  have hi2 := intervalIntegrable_congr_Ioo (by linarith : -a ≤ 0) intervalIntegrable_const h2
  have hi3 := intervalIntegrable_congr_Ioo ha.le intervalIntegrable_const h3
  have hi4 := intervalIntegrable_congr_Ioo haL intervalIntegrable_const h4
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hi1.trans hi2).trans hi3) hi4,
      ← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral_congr_Ioo (by linarith) h1, intervalIntegral_congr_Ioo (by linarith) h2,
      intervalIntegral_congr_Ioo ha.le h3, intervalIntegral_congr_Ioo haL h4]
  simp only [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma integral_affine_add (a b C k : ℝ) :
    ∫ x in a..b, C * (k + x) = C * ((k + b) ^ 2 - (k + a) ^ 2) / 2 := by
  have hF : ∀ x : ℝ, HasDerivAt (fun t => (C / 2) * (k + t) ^ 2) (C * (k + x)) x := fun x => by
    have hadd : HasDerivAt (fun t : ℝ => k + t) 1 x := (hasDerivAt_id x).const_add k
    refine ((hadd.mul hadd).const_mul (C / 2) |>.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with t; simp only [Pi.mul_apply]; ring
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((continuous_const.mul (continuous_const.add continuous_id)).intervalIntegrable a b)]; ring

lemma integral_affine_sub (a b C k : ℝ) :
    ∫ x in a..b, C * (k - x) = C * ((k - a) ^ 2 - (k - b) ^ 2) / 2 := by
  have hF : ∀ x : ℝ, HasDerivAt (fun t => -(C / 2) * (k - t) ^ 2) (C * (k - x)) x := fun x => by
    have hsub : HasDerivAt (fun t : ℝ => k - t) (-1) x := (hasDerivAt_id x).const_sub k
    refine ((hsub.mul hsub).const_mul (-(C / 2)) |>.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with t; simp only [Pi.mul_apply]; ring
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable a b)]; ring

lemma concentric_grad_dot_pos {d : ℕ} (hd : 1 ≤ d) (c : Fin d → ℝ) {ρ₀ ρ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₁₀ : ρ₁ < ρ₀) (x : Fin d → ℝ)
    (hin : ∑ k : Fin d, |x k - c k| < ρ₁) (hneq : ∀ j : Fin d, x j ≠ c j) :
    euclidDot (l1PyramidGrad c ρ₀ x) (l1PyramidGrad c ρ₁ x) = (d : ℝ) / (ρ₀ * ρ₁) ∧
      0 < euclidDot (l1PyramidGrad c ρ₀ x) (l1PyramidGrad c ρ₁ x) := by
  have hin₀ := hin.trans hρ₁₀
  have hdot : euclidDot (l1PyramidGrad c ρ₀ x) (l1PyramidGrad c ρ₁ x) = (d : ℝ) / (ρ₀ * ρ₁) := by
    unfold euclidDot l1PyramidGrad
    have hterm : ∀ j : Fin d, (if ∑ k, |x k - c k| < ρ₀ then -(sgnReal (x j - c j)) / ρ₀ else 0) *
        (if ∑ k, |x k - c k| < ρ₁ then -(sgnReal (x j - c j)) / ρ₁ else 0) = 1 / (ρ₀ * ρ₁) := fun j => by
      simp only [hin₀, hin, ↓reduceIte]
      rw [show (-(sgnReal (x j - c j)) / ρ₀) * (-(sgnReal (x j - c j)) / ρ₁) =
        (sgnReal (x j - c j) * sgnReal (x j - c j)) / (ρ₀ * ρ₁) by ring,
        sgnReal_sq (sub_ne_zero.mpr (hneq j))]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact ⟨hdot, hdot ▸ div_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd))
    (mul_pos (hρ₁.trans hρ₁₀) hρ₁)⟩

lemma vec2_concentric_integral {ρ₀ ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₀ : ρ₁ < ρ₀) :
    ∫ x₁ in (-ρ₁)..ρ₁, ∫ x₂ in (-ρ₁)..ρ₁, euclidDot (l1PyramidGrad (vec2 0 0) ρ₀ (vec2 x₁ x₂))
      (l1PyramidGrad (vec2 0 0) ρ₁ (vec2 x₁ x₂)) = 4 * ρ₁ / ρ₀ := by
  let g : ℝ → ℝ → ℝ := fun x₁ x₂ =>
    euclidDot (l1PyramidGrad (vec2 0 0) ρ₀ (vec2 x₁ x₂)) (l1PyramidGrad (vec2 0 0) ρ₁ (vec2 x₁ x₂))
  have hnorm : ∀ x₁ x₂, ∑ k : Fin 2, |vec2 x₁ x₂ k - vec2 0 0 k| = |x₁| + |x₂| := fun x₁ x₂ => by
    simp only [Fin.sum_univ_two, vec2_zero, vec2_one, sub_zero]
  have hval : ∀ x₁ x₂ : ℝ, x₁ ≠ 0 → x₂ ≠ 0 →
      (|x₁| + |x₂| < ρ₁ → g x₁ x₂ = 2 / (ρ₀ * ρ₁)) ∧ (ρ₁ ≤ |x₁| + |x₂| → g x₁ x₂ = 0) := by
    intro x₁ x₂ hx₁ hx₂; constructor
    · intro hin
      have hdot := (concentric_grad_dot_pos (by omega) (vec2 0 0) hρ₁ hρ₁₀ (vec2 x₁ x₂)
        (by rw [hnorm]; exact hin) (fun j => by fin_cases j <;> simp [vec2_zero, vec2_one, hx₁, hx₂])).1
      simpa [g] using hdot
    · intro hout
      have hn : ¬ ∑ k : Fin 2, |vec2 x₁ x₂ k - vec2 0 0 k| < ρ₁ := by rw [hnorm]; exact not_lt.mpr hout
      unfold g euclidDot l1PyramidGrad; simp only [hn, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  have hneg : ∀ x₁ ∈ Set.Ioo (-ρ₁) 0, ∫ x₂ in (-ρ₁)..ρ₁, g x₁ x₂ = (4 / (ρ₀ * ρ₁)) * (ρ₁ + x₁) := fun x₁ hx₁ => by
    rw [integral_even_cutoff (L := ρ₁) (a := ρ₁ + x₁) (C := 2 / (ρ₀ * ρ₁)) (by linarith [hx₁.1]) (by linarith [hx₁.2])
      (fun y hy _ => (hval x₁ y hx₁.2.ne hy).1 (by rw [abs_of_neg hx₁.2]; linarith))
      (fun y hy => (hval x₁ y hx₁.2.ne (fun h0 => by rw [h0, abs_zero] at hy; linarith [hx₁.1])).2 (by rw [abs_of_neg hx₁.2]; linarith))]; ring
  have hpos : ∀ x₁ ∈ Set.Ioo 0 ρ₁, ∫ x₂ in (-ρ₁)..ρ₁, g x₁ x₂ = (4 / (ρ₀ * ρ₁)) * (ρ₁ - x₁) := fun x₁ hx₁ => by
    rw [integral_even_cutoff (L := ρ₁) (a := ρ₁ - x₁) (C := 2 / (ρ₀ * ρ₁)) (by linarith [hx₁.2]) (by linarith [hx₁.1])
      (fun y hy _ => (hval x₁ y hx₁.1.ne' hy).1 (by rw [abs_of_pos hx₁.1]; linarith))
      (fun y hy => (hval x₁ y hx₁.1.ne' (fun h0 => by rw [h0, abs_zero] at hy; linarith [hx₁.2])).2 (by rw [abs_of_pos hx₁.1]; linarith))]; ring
  have hi_neg := intervalIntegrable_congr_Ioo (by linarith : -ρ₁ ≤ 0)
    ((continuous_const.mul (continuous_const.add continuous_id)).intervalIntegrable (-ρ₁) 0) hneg
  have hi_pos := intervalIntegrable_congr_Ioo hρ₁.le
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 ρ₁) hpos
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_neg hi_pos,
      intervalIntegral_congr_Ioo (by linarith) hneg, intervalIntegral_congr_Ioo hρ₁.le hpos,
      integral_affine_add (-ρ₁) 0 (4 / (ρ₀ * ρ₁)) ρ₁, integral_affine_sub 0 ρ₁ (4 / (ρ₀ * ρ₁)) ρ₁]
  have hρ₁_ne : ρ₁ ≠ 0 := hρ₁.ne'; field_simp; ring

lemma vec2_halfshift_integral {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x₁ in (-ρ)..(3 * ρ / 2), ∫ x₂ in (-ρ)..ρ, euclidDot (l1PyramidGrad (vec2 0 0) ρ (vec2 x₁ x₂))
      (l1PyramidGrad (vec2 (ρ / 2) 0) ρ (vec2 x₁ x₂)) = 1 := by
  let g : ℝ → ℝ → ℝ := fun x₁ x₂ =>
    euclidDot (l1PyramidGrad (vec2 0 0) ρ (vec2 x₁ x₂)) (l1PyramidGrad (vec2 (ρ / 2) 0) ρ (vec2 x₁ x₂))
  have hnorm0 : ∀ x₁ x₂, ∑ k : Fin 2, |vec2 x₁ x₂ k - vec2 0 0 k| = |x₁| + |x₂| := fun x₁ x₂ => by
    simp only [Fin.sum_univ_two, vec2_zero, vec2_one, sub_zero]
  have hnorm1 : ∀ x₁ x₂, ∑ k : Fin 2, |vec2 x₁ x₂ k - vec2 (ρ / 2) 0 k| = |x₁ - ρ / 2| + |x₂| :=
    fun x₁ x₂ => by simp only [Fin.sum_univ_two, vec2_zero, vec2_one, sub_zero]
  have hg_in_eq : ∀ x₁ y : ℝ, y ≠ 0 → sgnReal x₁ * sgnReal (x₁ - ρ / 2) = 1 →
      |x₁| + |y| < ρ → |x₁ - ρ / 2| + |y| < ρ → g x₁ y = 2 / ρ ^ 2 := fun x₁ y hy hp h0 h1 => by
    have h0' : ∑ k : Fin 2, |vec2 x₁ y k - vec2 0 0 k| < ρ := by rw [hnorm0]; exact h0
    have h1' : ∑ k : Fin 2, |vec2 x₁ y k - vec2 (ρ / 2) 0 k| < ρ := by rw [hnorm1]; exact h1
    unfold g euclidDot l1PyramidGrad
    simp only [Fin.sum_univ_two, vec2_zero, vec2_one, sub_zero, h0, h1, ↓reduceIte]
    rw [show (-(sgnReal x₁) / ρ) * (-(sgnReal (x₁ - ρ / 2)) / ρ) + (-(sgnReal y) / ρ) * (-(sgnReal y) / ρ) =
      (sgnReal x₁ * sgnReal (x₁ - ρ / 2) + sgnReal y * sgnReal y) / ρ ^ 2 by ring, hp, sgnReal_sq hy]; norm_num
  have hg_zero1 : ∀ x₁ ∈ Set.Ioo (-ρ) (-ρ / 2), ∫ x₂ in (-ρ)..ρ, g x₁ x₂ = 0 := fun x₁ hx₁ => by
    have hpt : ∀ x₂, g x₁ x₂ = 0 := fun x₂ => by
      have hn : ¬ ∑ k : Fin 2, |vec2 x₁ x₂ k - vec2 (ρ / 2) 0 k| < ρ := by rw [hnorm1, abs_of_neg (by linarith [hx₁.2])]; linarith [hx₁.2, abs_nonneg x₂]
      unfold g euclidDot l1PyramidGrad; simp only [hn, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    simp_rw [hpt, intervalIntegral.integral_zero]
  have hg_neg : ∀ x₁ ∈ Set.Ioo (-ρ / 2) 0, ∫ x₂ in (-ρ)..ρ, g x₁ x₂ = (4 / ρ ^ 2) * (ρ / 2 + x₁) := fun x₁ hx₁ => by
    rw [integral_even_cutoff (L := ρ) (a := ρ / 2 + x₁) (C := 2 / ρ ^ 2) (by linarith [hx₁.1]) (by linarith [hx₁.2])
      (fun y hy _ => hg_in_eq x₁ y hy (by rw [sgnReal_neg hx₁.2, sgnReal_neg (by linarith [hx₁.2])]; norm_num)
        (by rw [abs_of_neg hx₁.2]; linarith) (by rw [abs_of_neg (by linarith [hx₁.2])]; linarith))
      (fun y hy => by
        have hn : ¬ ∑ k : Fin 2, |vec2 x₁ y k - vec2 (ρ / 2) 0 k| < ρ := by rw [hnorm1, abs_of_neg (by linarith [hx₁.2])]; linarith
        unfold g euclidDot l1PyramidGrad; simp only [hn, ↓reduceIte, mul_zero, Finset.sum_const_zero])]; ring
  have hg_mid : ∀ x₁ ∈ Set.Ioo 0 (ρ / 2), ∫ x₂ in (-ρ)..ρ, g x₁ x₂ = 0 := fun x₁ hx₁ => by
    have hzero : ∀ y : ℝ, y ≠ 0 → g x₁ y = 0 := fun y hy => by
      unfold g euclidDot l1PyramidGrad
      by_cases h0 : ∑ k : Fin 2, |vec2 x₁ y k - vec2 0 0 k| < ρ
      · by_cases h1 : ∑ k : Fin 2, |vec2 x₁ y k - vec2 (ρ / 2) 0 k| < ρ
        · have h0a : |x₁| + |y| < ρ := by rwa [← hnorm0]
          have h1a : |x₁ - ρ / 2| + |y| < ρ := by rwa [← hnorm1]
          simp only [Fin.sum_univ_two, vec2_zero, vec2_one, sub_zero, h0a, h1a, ↓reduceIte, sgnReal_pos hx₁.1, sgnReal_neg (by linarith [hx₁.2] : x₁ - ρ / 2 < 0)]
          rw [show (-1 / ρ) * (-(-1) / ρ) + (-sgnReal y / ρ) * (-sgnReal y / ρ) = (-1 + sgnReal y * sgnReal y) / ρ ^ 2 by ring, sgnReal_sq hy]; norm_num
        · simp only [h1, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      · simp only [h0, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_congr_Ioo (by linarith : -ρ ≤ 0) intervalIntegrable_const (fun y hy => hzero y hy.2.ne))
          (intervalIntegrable_congr_Ioo hρ.le intervalIntegrable_const (fun y hy => hzero y hy.1.ne')),
        intervalIntegral_congr_Ioo (by linarith) (fun y hy => hzero y hy.2.ne), intervalIntegral_congr_Ioo hρ.le (fun y hy => hzero y hy.1.ne')]; simp
  have hg_pos : ∀ x₁ ∈ Set.Ioo (ρ / 2) ρ, ∫ x₂ in (-ρ)..ρ, g x₁ x₂ = (4 / ρ ^ 2) * (ρ - x₁) := fun x₁ hx₁ => by
    rw [integral_even_cutoff (L := ρ) (a := ρ - x₁) (C := 2 / ρ ^ 2) (by linarith [hx₁.2]) (by linarith [hx₁.1])
      (fun y hy _ => hg_in_eq x₁ y hy (by rw [sgnReal_pos (by linarith [hx₁.1]), sgnReal_pos (by linarith [hx₁.1])]; norm_num)
        (by rw [abs_of_pos (by linarith [hx₁.1])]; linarith) (by rw [abs_of_pos (by linarith [hx₁.1])]; linarith))
      (fun y hy => by
        have hn : ¬ ∑ k : Fin 2, |vec2 x₁ y k - vec2 0 0 k| < ρ := by rw [hnorm0, abs_of_pos (by linarith [hx₁.1])]; linarith
        unfold g euclidDot l1PyramidGrad; simp only [hn, ↓reduceIte, zero_mul, Finset.sum_const_zero])]; ring
  have hg_zero2 : ∀ x₁ ∈ Set.Ioo ρ (3 * ρ / 2), ∫ x₂ in (-ρ)..ρ, g x₁ x₂ = 0 := fun x₁ hx₁ => by
    have hpt : ∀ x₂, g x₁ x₂ = 0 := fun x₂ => by
      have hn : ¬ ∑ k : Fin 2, |vec2 x₁ x₂ k - vec2 0 0 k| < ρ := by rw [hnorm0, abs_of_pos (by linarith [hx₁.1])]; linarith [hx₁.1, abs_nonneg x₂]
      unfold g euclidDot l1PyramidGrad; simp only [hn, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    simp_rw [hpt, intervalIntegral.integral_zero]
  have hi1 := intervalIntegrable_congr_Ioo (by linarith : -ρ ≤ -ρ / 2) intervalIntegrable_const hg_zero1
  have hi2 := intervalIntegrable_congr_Ioo (by linarith : -ρ / 2 ≤ 0)
    ((continuous_const.mul (continuous_const.add continuous_id)).intervalIntegrable (-ρ / 2) 0) hg_neg
  have hi3 := intervalIntegrable_congr_Ioo (by linarith : 0 ≤ ρ / 2) intervalIntegrable_const hg_mid
  have hi4 := intervalIntegrable_congr_Ioo (by linarith : ρ / 2 ≤ ρ)
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable (ρ / 2) ρ) hg_pos
  have hi5 := intervalIntegrable_congr_Ioo (by linarith : ρ ≤ 3 * ρ / 2) intervalIntegrable_const hg_zero2
  rw [← intervalIntegral.integral_add_adjacent_intervals (((hi1.trans hi2).trans hi3).trans hi4) hi5,
      ← intervalIntegral.integral_add_adjacent_intervals ((hi1.trans hi2).trans hi3) hi4,
      ← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral_congr_Ioo (by linarith) hg_zero1, intervalIntegral_congr_Ioo (by linarith) hg_neg,
      intervalIntegral_congr_Ioo (by linarith) hg_mid, intervalIntegral_congr_Ioo (by linarith) hg_pos,
      intervalIntegral_congr_Ioo (by linarith) hg_zero2, intervalIntegral.integral_zero, intervalIntegral.integral_zero,
      intervalIntegral.integral_zero, integral_affine_add (-ρ / 2) 0 (4 / ρ ^ 2) (ρ / 2), integral_affine_sub (ρ / 2) ρ (4 / ρ ^ 2) ρ]
  have hρne : ρ ≠ 0 := hρ.ne'; field_simp; ring

end
end
end Paper.Library.HarmonicLaplacian.DataAndPackets.PyramidOverlapIntegrals
