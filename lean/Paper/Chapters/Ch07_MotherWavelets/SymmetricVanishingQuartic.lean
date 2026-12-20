module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicLaplacian.Wavelets.TanhCalculusBounds
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch07_MotherWavelets.SymmetricVanishingQuartic

Chapter 7 proofs of First-Order Symmetric Vanishing (`first_order_symmetric_vanishing`), the non-symmetric quadratic truncation converse, and Quartic Squared Truncation (`quartic_squared_truncation_and_converse`).
-/

namespace Paper.Chapters.Ch07_MotherWavelets.SymmetricVanishingQuartic

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber Paper.Library.HarmonicLaplacian.Wavelets.TanhCalculusBounds
open scoped BigOperators InnerProductSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 2.1 (First-Order Symmetric Vanishing Theorem)**:
Let `U : Fin (K + 1) → Submodule ℝ E` be a monotone subspace filtration (`hmono : Monotone U`),
`s : Fin K`, `θ_prev := P_{U_{s}} θ`, `θ_curr := P_{U_{s+1}} θ`, and
`band_next := bandProj U s.succ θ = θ_curr - θ_prev`.
1. **Direct Subspace Equivariance Form**: Whenever `g_x ∈ U s.castSucc`,
   `inner ℝ g_x (bandProj U s.succ θ) = 0` and `(innerSL ℝ g_x) (bandProj U s.succ θ) = 0`
   identically.
2. **First-Principles Symmetry-Invariance Form**: If `f_x : E → ℝ` is invariant under a finite
   family `S : Fin M → (E →L[ℝ] E)` (`0 < M`) with Hilbert adjoints `S_adj : Fin M → (E →L[ℝ] E)`
   fixing `θ_prev` and whose Reynolds average `(1 / M) • ∑ m, S_adj m g_x` lies in `U s.castSucc`,
   then `HasFDerivAt f_x (innerSL ℝ g_x) θ_prev` **automatically** forces cotangent fixation
   `∀ m, S_adj m g_x = g_x`, subspace membership `g_x ∈ U s.castSucc`, and exact first-order
   detail vanishing `(innerSL ℝ g_x) (bandProj U s.succ θ) = 0` (`inner ℝ g_x band_next = 0`). -/
theorem first_order_symmetric_vanishing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (s : Fin K) (θ : E) :
    let θ_prev : E := ((U s.castSucc).starProjection θ : E)
    let θ_curr : E := ((U s.succ).starProjection θ : E)
    let band_next : E := bandProj U s.succ θ
    (band_next = θ_curr - θ_prev) ∧
    (∀ g_x : E, g_x ∈ U s.castSucc →
      inner ℝ g_x band_next = 0 ∧ (innerSL ℝ g_x) band_next = 0) ∧
    (∀ {M : ℕ} (_hM : 0 < M) (f_x : E → ℝ) (g_x : E)
       (S S_adj : Fin M → (E →L[ℝ] E)),
       (∀ m u v, inner ℝ (S m u) v = inner ℝ u (S_adj m v)) →
       (∀ m θ', f_x (S m θ') = f_x θ') →
       (∀ m, S m θ_prev = θ_prev) →
       ((1 / (M : ℝ)) • ∑ m : Fin M, S_adj m g_x) ∈ U s.castSucc →
       HasFDerivAt f_x (innerSL ℝ g_x) θ_prev →
       (∀ m : Fin M, S_adj m g_x = g_x) ∧
       g_x ∈ U s.castSucc ∧
       inner ℝ g_x band_next = 0 ∧
       (innerSL ℝ g_x) band_next = 0) := by
  intro θ_prev θ_curr band_next
  refine ⟨rfl, ?_, ?_⟩
  · intro g_x hg
    have horth : inner ℝ g_x band_next = 0 :=
      bandProj_succ_orth_of_mem U hmono s g_x θ hg
    exact ⟨horth, by simpa only [innerSL_apply_apply] using horth⟩
  · intro M hM f_x g_x S S_adj hadj hsym hfix hreynolds hfderiv
    have hcot : ∀ m : Fin M, S_adj m g_x = g_x := fun m =>
      gradient_cotangent_fix_of_symmetry (S m) (S_adj m) (hadj m) (hsym m) (hfix m) hfderiv
    have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
    have havg_eq : ((1 / (M : ℝ)) • ∑ m : Fin M, S_adj m g_x) = g_x := by
      have hconst : (∑ m : Fin M, S_adj m g_x) = ∑ _m : Fin M, g_x :=
        Finset.sum_congr rfl fun m _ => hcot m
      rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hM_ne, one_smul]
    have hg_mem : g_x ∈ U s.castSucc := havg_eq ▸ hreynolds
    have horth : inner ℝ g_x band_next = 0 :=
      bandProj_succ_orth_of_mem U hmono s g_x θ hg_mem
    exact ⟨hcot, hg_mem, horth, by simpa only [innerSL_apply_apply] using horth⟩

/-! ## Section 2: Quartic `O(‖Π_s θ‖⁴)` Squared Truncation & Non-Symmetric Converse (Theorem 2.2) -/

/-- **Sharp Non-Symmetric Quadratic Truncation Converse** (`nonsymmetric_quadratic_truncation_converse`):
1. **General Non-Symmetric Lower Bound**: Whenever `g_x θ₀` fails symmetric vanishing along `band_next`
   with `inner ℝ (g_x θ₀) band_next = c * ‖band_next‖` (`c > 0`) and `L_H * ‖band_next‖ ≤ c`, any function
   `f_x` with `L_H`-Lipschitz gradient along `[θ₀, θ₀ + band_next]` incurs at least quadratic squared
   error `(f_x (θ₀ + band_next) - f_x θ₀) ^ 2 ≥ (c ^ 2 / 4) * ‖band_next‖ ^ 2`.
2. **Concrete Smooth `Real.tanh` Witness**: For every non-zero detail band
   `band_next = bandProj U s.succ θ ≠ 0` and every `c > 0`, there exist an explicit smooth `Real.tanh`
   function `f_x : E → ℝ`, gradient field `g_x : E → E`, and base point `θ₀ : E` such that:
   - `∀ θ', HasFDerivAt f_x (innerSL ℝ (g_x θ')) θ'`,
   - `∀ θ₁ θ₂, ‖g_x θ₁ - g_x θ₂‖ ≤ c * ‖θ₁ - θ₂‖`,
   - `g_x θ₀ ∉ U s.castSucc` and `inner ℝ (g_x θ₀) band_next = c * ‖band_next‖`, and
   - whenever `‖band_next‖ ≤ 1`, `(f_x (θ₀ + band_next) - f_x θ₀) ^ 2 ≥ (c ^ 2 / 4) * ‖band_next‖ ^ 2`
     (strictly ruling out `O(‖Π_s θ‖⁴)` squared truncation without symmetry vanishing). -/
theorem nonsymmetric_quadratic_truncation_converse
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (s : Fin K) (θ : E) :
    let band_next : E := bandProj U s.succ θ
    (∀ (f_x : E → ℝ) (g_x : E → E) (θ₀ : E) (c L_H : ℝ),
      0 < c → 0 ≤ L_H → L_H * ‖band_next‖ ≤ c →
      inner ℝ (g_x θ₀) band_next = c * ‖band_next‖ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => f_x (θ₀ + τ • band_next))
          (inner ℝ (g_x (θ₀ + t • band_next)) band_next) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g_x (θ₀ + t • band_next) - g_x θ₀‖ ≤ L_H * (t * ‖band_next‖)) →
      (c ^ 2 / 4) * ‖band_next‖ ^ 2 ≤ (f_x (θ₀ + band_next) - f_x θ₀) ^ 2) ∧
    (∀ {c : ℝ}, 0 < c → band_next ≠ 0 →
      ∃ (f_x : E → ℝ) (g_x : E → E) (θ₀ : E),
        (∀ θ' : E, HasFDerivAt f_x (innerSL ℝ (g_x θ')) θ') ∧
        (∀ θ₁ θ₂ : E, ‖g_x θ₁ - g_x θ₂‖ ≤ c * ‖θ₁ - θ₂‖) ∧
        g_x θ₀ ∉ U s.castSucc ∧
        inner ℝ (g_x θ₀) band_next = c * ‖band_next‖ ∧
        (‖band_next‖ ≤ 1 →
          (c ^ 2 / 4) * ‖band_next‖ ^ 2 ≤ (f_x (θ₀ + band_next) - f_x θ₀) ^ 2)) := by
  intro band_next
  have hgen : ∀ (f_x : E → ℝ) (g_x : E → E) (θ₀ : E) (c L_H : ℝ),
      0 < c → 0 ≤ L_H → L_H * ‖band_next‖ ≤ c →
      inner ℝ (g_x θ₀) band_next = c * ‖band_next‖ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => f_x (θ₀ + τ • band_next))
          (inner ℝ (g_x (θ₀ + t • band_next)) band_next) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g_x (θ₀ + t • band_next) - g_x θ₀‖ ≤ L_H * (t * ‖band_next‖)) →
      (c ^ 2 / 4) * ‖band_next‖ ^ 2 ≤ (f_x (θ₀ + band_next) - f_x θ₀) ^ 2 := by
    intro f_x g_x θ₀ c L_H hc _hLH hsmall hlin hderiv hlip
    have hrem := first_order_taylor_segment_bound f_x g_x θ₀ band_next L_H hderiv hlip
    rw [hlin] at hrem
    have hquad_le : (1 / 2) * L_H * ‖band_next‖ ^ 2 ≤ (c / 2) * ‖band_next‖ := by
      have h1 : (L_H * ‖band_next‖) * ‖band_next‖ ≤ c * ‖band_next‖ :=
        mul_le_mul_of_nonneg_right hsmall (norm_nonneg band_next)
      linarith
    have hlow : (c / 2) * ‖band_next‖ ≤ f_x (θ₀ + band_next) - f_x θ₀ := by
      have h1 := (abs_le.mp hrem).1
      linarith
    have hnn : 0 ≤ (c / 2) * ‖band_next‖ := by
      positivity
    nlinarith
  refine ⟨hgen, ?_⟩
  intro c hc hband_ne
  have hband_pos : 0 < ‖band_next‖ := norm_pos_iff.mpr hband_ne
  have hband_norm_ne : ‖band_next‖ ≠ 0 := hband_pos.ne'
  let u : E := (‖band_next‖⁻¹) • band_next
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hband_norm_ne]
  have hu_inner : inner ℝ u band_next = ‖band_next‖ := by
    dsimp [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hband_norm_ne]
  let f_x : E → ℝ := fun θ' => c * Real.tanh (inner ℝ u θ')
  let g_x : E → E := fun θ' => (c * tanhSlope (inner ℝ u θ')) • u
  refine ⟨f_x, g_x, 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ'
    have hlin_u : HasFDerivAt (fun w : E => inner ℝ u w) (innerSL ℝ u) θ' := by
      have hfn_u : (fun w : E => inner ℝ u w) = ⇑(innerSL ℝ u) := by
        ext w; simp only [innerSL_apply_apply]
      rw [hfn_u]
      exact (innerSL ℝ u).hasFDerivAt
    have h1d : HasDerivAt (fun z : ℝ => c * Real.tanh z) (c * tanhSlope (inner ℝ u θ'))
        (inner ℝ u θ') :=
      (hasDerivAt_tanh (inner ℝ u θ')).const_mul c
    have hcomp := h1d.comp_hasFDerivAt θ' hlin_u
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [_root_.smul_apply, innerSL_apply_apply, g_x,
      real_inner_smul_left, smul_eq_mul]
  · intro θ₁ θ₂
    have hsub : g_x θ₁ - g_x θ₂ =
        (c * (tanhSlope (inner ℝ u θ₁) - tanhSlope (inner ℝ u θ₂))) • u := by
      dsimp [g_x]
      rw [mul_sub, sub_smul]
    rw [hsub, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
    have hlip_slope : |tanhSlope (inner ℝ u θ₁) - tanhSlope (inner ℝ u θ₂)| ≤
        1 * |inner ℝ u θ₁ - inner ℝ u θ₂| :=
      lipschitz_of_abs_deriv_le hasDerivAt_tanhSlope abs_tanhD2_le_one _ _
    have hinner_diff : |inner ℝ u θ₁ - inner ℝ u θ₂| ≤ ‖θ₁ - θ₂‖ := by
      rw [← inner_sub_right]
      calc
        |inner ℝ u (θ₁ - θ₂)| ≤ ‖u‖ * ‖θ₁ - θ₂‖ := abs_real_inner_le_norm _ _
        _ = ‖θ₁ - θ₂‖ := by rw [hu_norm, one_mul]
    nlinarith
  · intro hmem
    have horth : inner ℝ (g_x 0) band_next = 0 :=
      bandProj_succ_orth_of_mem U hmono s (g_x 0) θ hmem
    have hval : inner ℝ (g_x 0) band_next = c * ‖band_next‖ := by
      simp only [g_x, inner_zero_right, Real.tanh_zero, tanhSlope, sq, mul_zero, sub_zero,
        mul_one, real_inner_smul_left, hu_inner]
    have hpos : 0 < c * ‖band_next‖ := mul_pos hc hband_pos
    linarith
  · simp only [g_x, inner_zero_right, Real.tanh_zero, tanhSlope, sq, mul_zero, sub_zero,
      mul_one, real_inner_smul_left, hu_inner]
  · intro hband_le
    refine hgen f_x g_x 0 c c hc hc.le (by nlinarith) ?_ ?_ ?_
    · simp only [g_x, inner_zero_right, Real.tanh_zero, tanhSlope, sq, mul_zero, sub_zero,
        mul_one, real_inner_smul_left, hu_inner]
    · intro t _
      have hseg : (fun τ : ℝ => f_x ((0 : E) + τ • band_next)) =
          fun τ : ℝ => c * Real.tanh (τ * ‖band_next‖) := by
        ext τ
        simp only [f_x, zero_add, inner_smul_right, hu_inner]
      rw [hseg]
      have haff : HasDerivAt (fun τ : ℝ => τ * ‖band_next‖) ‖band_next‖ t := by
        simpa using (hasDerivAt_id t).mul_const ‖band_next‖
      refine (((hasDerivAt_tanh (t * ‖band_next‖)).const_mul c).comp t haff).congr_deriv ?_
      simp only [g_x, zero_add, inner_smul_right, real_inner_smul_left, hu_inner]
    · intro t ht
      have hsub : g_x ((0 : E) + t • band_next) - g_x 0 =
          (c * (tanhSlope (inner ℝ u (t • band_next)) - tanhSlope (inner ℝ u 0))) • u := by
        dsimp [g_x]
        rw [zero_add, mul_sub, sub_smul]
      rw [hsub, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
      have hlip_slope :=
        lipschitz_of_abs_deriv_le hasDerivAt_tanhSlope abs_tanhD2_le_one
          (inner ℝ u 0) (inner ℝ u (t • band_next))
      have hdiff : |inner ℝ u (t • band_next) - inner ℝ u 0| = t * ‖band_next‖ := by
        rw [inner_zero_right, sub_zero, inner_smul_right, hu_inner, abs_mul,
          abs_of_nonneg ht.1, abs_of_pos hband_pos]
      nlinarith

/-- **Theorem 2.2 (Quartic `O(‖Π_s θ‖⁴)` Squared Truncation Accuracy & Non-Symmetric Quadratic Converse)**:
Along the segment `[θ_prev, θ_curr]` (`θ_curr = θ_prev + band_next`, `band_next = bandProj U s.succ θ`):
1. **Quadratic Function-Detail Bound**: Under `g_x θ_prev ∈ U s.castSucc` and `L_H`-Lipschitz
   gradient (`0 ≤ L_H`),
   `|f_x θ_curr - f_x θ_prev| ≤ (1 / 2) * L_H * ‖bandProj U s.succ θ‖ ^ 2`.
2. **Quartic Squared Truncation Bound**:
   `(f_x θ_curr - f_x θ_prev) ^ 2 ≤ (1 / 4) * L_H ^ 2 * ‖bandProj U s.succ θ‖ ^ 4`.
3. **Sharp Non-Symmetric Quadratic Converse**: Without symmetric vanishing (`g_x θ₀ ∉ U s.castSucc`,
   `inner ℝ (g_x θ₀) band_next = c * ‖band_next‖` with `c > 0`), the squared truncation error is bounded
   below by `(c ^ 2 / 4) * ‖band_next‖ ^ 2` for small `‖band_next‖` (and realized by an explicit smooth
   `Real.tanh` witness whenever `band_next ≠ 0`). -/
theorem quartic_squared_truncation_and_converse
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (s : Fin K) (θ : E) :
    let θ_prev : E := ((U s.castSucc).starProjection θ : E)
    let θ_curr : E := ((U s.succ).starProjection θ : E)
    let band_next : E := bandProj U s.succ θ
    (∀ (f_x : E → ℝ) (g_x : E → E) (L_H : ℝ),
      0 ≤ L_H →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => f_x (θ_prev + τ • band_next))
          (inner ℝ (g_x (θ_prev + t • band_next)) band_next) t) →
      g_x θ_prev ∈ U s.castSucc →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g_x (θ_prev + t • band_next) - g_x θ_prev‖ ≤ L_H * (t * ‖band_next‖)) →
      |f_x θ_curr - f_x θ_prev| ≤ (1 / 2) * L_H * ‖band_next‖ ^ 2 ∧
      (f_x θ_curr - f_x θ_prev) ^ 2 ≤ (1 / 4) * L_H ^ 2 * ‖band_next‖ ^ 4) ∧
    (∀ {c : ℝ}, 0 < c → band_next ≠ 0 →
      ∃ (f_x : E → ℝ) (g_x : E → E) (θ₀ : E),
        (∀ θ' : E, HasFDerivAt f_x (innerSL ℝ (g_x θ')) θ') ∧
        (∀ θ₁ θ₂ : E, ‖g_x θ₁ - g_x θ₂‖ ≤ c * ‖θ₁ - θ₂‖) ∧
        g_x θ₀ ∉ U s.castSucc ∧
        inner ℝ (g_x θ₀) band_next = c * ‖band_next‖ ∧
        (‖band_next‖ ≤ 1 →
          (c ^ 2 / 4) * ‖band_next‖ ^ 2 ≤ (f_x (θ₀ + band_next) - f_x θ₀) ^ 2)) := by
  intro θ_prev θ_curr band_next
  refine ⟨?_, (nonsymmetric_quadratic_truncation_converse U hmono s θ).2⟩
  intro f_x g_x L_H hLH hderiv hsym hlip
  have hvanish : inner ℝ (g_x θ_prev) band_next = 0 :=
    bandProj_succ_orth_of_mem U hmono s (g_x θ_prev) θ hsym
  have hadd : θ_prev + band_next = θ_curr :=
    starProjection_castSucc_add_bandProj_succ U s θ
  have habs : |f_x θ_curr - f_x θ_prev| ≤ (1 / 2) * L_H * ‖band_next‖ ^ 2 := by
    have h1 := first_order_taylor_segment_bound f_x g_x θ_prev band_next L_H hderiv hlip
    rwa [hadd, hvanish, sub_zero] at h1
  refine ⟨habs, ?_⟩
  have hB_nn : 0 ≤ (1 / 2) * L_H * ‖band_next‖ ^ 2 := by positivity
  have hbounds := abs_le.mp habs
  nlinarith

end
end
end Paper.Chapters.Ch07_MotherWavelets.SymmetricVanishingQuartic
