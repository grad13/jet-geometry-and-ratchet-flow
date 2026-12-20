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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Paper.Library.HarmonicLaplacian.Wavelets.TanhCalculusBounds

Mean-value calculus primitives, `tanh` derivatives up to 3rd order (`tanhD3`), projection increments, symmetry cotangent fixing, and 1st-order Taylor segment bounds.
-/

namespace Paper.Library.HarmonicLaplacian.Wavelets.TanhCalculusBounds

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open scoped BigOperators InnerProductSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

lemma abs_le_of_hasDerivAt_le {g g' B B' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt B (B' t) t)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t| ≤ B' t)
    (hg0 : g 0 = 0) (hB0 : B 0 = 0) :
    |g 1| ≤ B 1 := by
  have hupper : g 1 ≤ B 1 := by
    let φ : ℝ → ℝ := fun t => B t - g t
    have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (B' t - g' t) t :=
      fun t ht => (hB t ht).sub (hg t ht)
    have hdiff : DifferentiableOn ℝ φ (Set.Icc (0 : ℝ) 1) :=
      fun t ht => (hφ t ht).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hdiff.continuousOn
      (hdiff.mono interior_subset) fun t ht => by
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
        rw [(hφ t ht').deriv]
        linarith [(abs_le.mp (hbound t ht')).2]
    have h01 : φ 0 ≤ φ 1 := hmono (by norm_num) (by norm_num) (by norm_num)
    dsimp [φ] at h01
    linarith
  have hlower : -B 1 ≤ g 1 := by
    let ψ : ℝ → ℝ := fun t => B t + g t
    have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (B' t + g' t) t :=
      fun t ht => (hB t ht).add (hg t ht)
    have hdiff : DifferentiableOn ℝ ψ (Set.Icc (0 : ℝ) 1) :=
      fun t ht => (hψ t ht).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hdiff.continuousOn
      (hdiff.mono interior_subset) fun t ht => by
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
        rw [(hψ t ht').deriv]
        linarith [(abs_le.mp (hbound t ht')).1]
    have h01 : ψ 0 ≤ ψ 1 := hmono (by norm_num) (by norm_num) (by norm_num)
    dsimp [ψ] at h01
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

lemma hasDerivAt_linear (C t : ℝ) :
    HasDerivAt (fun τ : ℝ => C * τ) C t := by
  simpa using (hasDerivAt_id t).const_mul C

lemma hasDerivAt_sq (t : ℝ) :
    HasDerivAt (fun τ : ℝ => τ ^ 2) (2 * t) t := by
  have h1 : HasDerivAt (fun τ : ℝ => τ * τ) (1 * t + t * 1) t :=
    (hasDerivAt_id t).mul (hasDerivAt_id t)
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards with τ
  ring

lemma hasDerivAt_cube (t : ℝ) :
    HasDerivAt (fun τ : ℝ => τ ^ 3) (3 * t ^ 2) t := by
  have h1 : HasDerivAt (fun τ : ℝ => τ ^ 2 * τ) ((2 * t) * t + t ^ 2 * 1) t :=
    (hasDerivAt_sq t).mul (hasDerivAt_id t)
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards with τ
  ring

lemma hasDerivAt_half_sq (C t : ℝ) :
    HasDerivAt (fun τ : ℝ => (1 / 2) * C * τ ^ 2) (C * t) t := by
  refine ((hasDerivAt_sq t).const_mul ((1 / 2) * C)).congr_deriv ?_
  ring

lemma hasDerivAt_sixth_cube (C t : ℝ) :
    HasDerivAt (fun τ : ℝ => (1 / 6) * C * τ ^ 3) ((1 / 2) * C * t ^ 2) t := by
  refine ((hasDerivAt_cube t).const_mul ((1 / 6) * C)).congr_deriv ?_
  ring

lemma lipschitz_of_abs_deriv_le {φ φ' : ℝ → ℝ} {M : ℝ}
    (hφ : ∀ z : ℝ, HasDerivAt φ (φ' z) z)
    (hM : ∀ z : ℝ, |φ' z| ≤ M) (a b : ℝ) :
    |φ b - φ a| ≤ M * |b - a| := by
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (φ' 0)) (hM 0)
  let g : ℝ → ℝ := fun t => φ (a + t * (b - a)) - φ a
  let g' : ℝ → ℝ := fun t => φ' (a + t * (b - a)) * (b - a)
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t _
    have haff : HasDerivAt (fun τ : ℝ => a + τ * (b - a)) (b - a) t := by
      simpa using ((hasDerivAt_id t).mul_const (b - a)).const_add a
    exact ((hφ (a + t * (b - a))).comp t haff).sub_const (φ a)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t| ≤ M * |b - a| := by
    intro t _
    dsimp [g']
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  have h1 := abs_le_of_hasDerivAt_le hg (fun t _ => hasDerivAt_linear (M * |b - a|) t)
    hbound (by simp [g]) (by simp)
  simpa [g] using h1

/-- Third derivative of `Real.tanh`:
`tanh'''(z) = -2 (1 - tanh² z)² + 4 tanh² z (1 - tanh² z)`. -/
def tanhD3 (z : ℝ) : ℝ :=
  -2 * (tanhSlope z) ^ 2 + 4 * (Real.tanh z) ^ 2 * tanhSlope z

/-- First derivative of `Real.tanh`: `(tanh)'(z) = tanhSlope z = 1 - tanh(z)²`. -/
lemma hasDerivAt_tanh (z : ℝ) : HasDerivAt Real.tanh (tanhSlope z) z := by
  have hdef : Real.tanh = fun t => Real.sinh t / Real.cosh t := by
    ext t; exact Real.tanh_eq_sinh_div_cosh t
  rw [hdef]
  have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have h := (Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) hc
  refine h.congr_deriv ?_
  have hsq : Real.cosh z ^ 2 - Real.sinh z ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z
  rw [tanhSlope, Real.tanh_eq_sinh_div_cosh]
  field_simp [hc]

/-- Uniform positivity and unit upper bound on `tanhSlope z = 1 - tanh(z)²`:
`0 < tanhSlope z ≤ 1`. -/
lemma tanhSlope_bounds (z : ℝ) : 0 < tanhSlope z ∧ tanhSlope z ≤ 1 := by
  constructor
  · rw [tanhSlope, Real.tanh_eq_sinh_div_cosh]
    have hc : 0 < Real.cosh z := Real.cosh_pos z
    have hsq : Real.cosh z ^ 2 - Real.sinh z ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z
    rw [div_pow, sub_pos, div_lt_one (sq_pos_of_pos hc)]
    linarith
  · unfold tanhSlope
    nlinarith [sq_nonneg (Real.tanh z)]

/-- Second derivative of `Real.tanh`: `(tanhSlope)'(z) = tanhD2 z = -2 tanh(z) tanhSlope(z)`. -/
lemma hasDerivAt_tanhSlope (z : ℝ) : HasDerivAt tanhSlope (tanhD2 z) z := by
  unfold tanhSlope
  have hsq : HasDerivAt (fun t : ℝ => (Real.tanh t) ^ 2)
      (2 * Real.tanh z * tanhSlope z) z := by
    have hmul := (hasDerivAt_tanh z).mul (hasDerivAt_tanh z)
    refine (hmul.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards with t
    simp only [Pi.mul_apply]
    ring
  refine ((hasDerivAt_const z (1 : ℝ)).sub hsq).congr_deriv ?_
  unfold tanhD2 tanhSlope
  ring

/-- Sharp uniform bound `|tanhD2 z| ≤ 1` on `ℝ`
(via the exact SOS identities `1 ± 2 t (1 - t²) = (t ± (1 - t²))² + t² (1 - t²)`). -/
lemma abs_tanhD2_le_one (z : ℝ) : |tanhD2 z| ≤ 1 := by
  have hslope_nn : 0 ≤ tanhSlope z := (tanhSlope_bounds z).1.le
  set t : ℝ := Real.tanh z
  have hs : tanhSlope z = 1 - t ^ 2 := rfl
  have hd2 : tanhD2 z = -2 * t * (1 - t ^ 2) := rfl
  have hprod_nn : 0 ≤ t ^ 2 * (1 - t ^ 2) := mul_nonneg (sq_nonneg t) (hs ▸ hslope_nn)
  rw [hd2, abs_le]
  constructor
  · nlinarith [sq_nonneg (t - (1 - t ^ 2)), hprod_nn]
  · nlinarith [sq_nonneg (t + (1 - t ^ 2)), hprod_nn]

/-- Third derivative of `Real.tanh`: `(tanhD2)'(z) = tanhD3 z`. -/
lemma hasDerivAt_tanhD2 (z : ℝ) : HasDerivAt tanhD2 (tanhD3 z) z := by
  have hdef : tanhD2 = fun t : ℝ => (-2 * Real.tanh t) * tanhSlope t := rfl
  rw [hdef]
  have h1 : HasDerivAt (fun t : ℝ => -2 * Real.tanh t) (-2 * tanhSlope z) z :=
    (hasDerivAt_tanh z).const_mul (-2)
  refine (h1.mul (hasDerivAt_tanhSlope z)).congr_deriv ?_
  unfold tanhD3 tanhD2
  ring

/-- Sharp uniform bound `|tanhD3 z| ≤ 2` on `ℝ`, attained with equality `|tanhD3 0| = 2`. -/
lemma abs_tanhD3_le_two (z : ℝ) : |tanhD3 z| ≤ 2 := by
  have hslope := tanhSlope_bounds z
  set u : ℝ := (Real.tanh z) ^ 2
  have hu_nn : 0 ≤ u := sq_nonneg (Real.tanh z)
  have hu_le : u ≤ 1 := by
    have : 0 < 1 - u := hslope.1
    linarith
  have hd3 : tanhD3 z = -2 * (1 - u) ^ 2 + 4 * u * (1 - u) := rfl
  rw [hd3, abs_le]
  constructor
  · have hprod : 0 ≤ u * (1 - u) := mul_nonneg hu_nn (by linarith)
    nlinarith
  · nlinarith [sq_nonneg (u - 2 / 3)]

/-- Exact attainment of the third-derivative bound `|tanhD3 0| = 2` at the origin. -/
lemma abs_tanhD3_zero : |tanhD3 0| = 2 := by
  simp [tanhD3, tanhSlope]

/-! ## Section 1: First-Order Symmetric Vanishing Theorem (Theorem 2.1) -/

/-- Exact decomposition `bandProj U s.succ θ = P_{U_{s+1}} θ - P_{U_s} θ` and
`P_{U_s} θ + bandProj U s.succ θ = P_{U_{s+1}} θ`. -/
lemma bandProj_succ_eq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (s : Fin K) (θ : E) :
    bandProj U s.succ θ =
      ((U s.succ).starProjection θ : E) - ((U s.castSucc).starProjection θ : E) :=
  rfl

/-- Adding the next detail band `bandProj U s.succ θ` to the coarse projection `θ_prev`
recovers `θ_curr`. -/
lemma starProjection_castSucc_add_bandProj_succ
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (s : Fin K) (θ : E) :
    ((U s.castSucc).starProjection θ : E) + bandProj U s.succ θ =
      ((U s.succ).starProjection θ : E) := by
  rw [bandProj_succ_eq_sub]
  abel

/-- Chain-rule cotangent fixation: if `f_x (S θ') = f_x θ'`, `S θ₀ = θ₀`, and `S_adj` is the
Hilbert adjoint of `S`, then `HasFDerivAt f_x (innerSL ℝ g_x) θ₀` forces `S_adj g_x = g_x`. -/
lemma gradient_cotangent_fix_of_symmetry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f_x : E → ℝ} {θ₀ g_x : E}
    (S S_adj : E →L[ℝ] E)
    (hadj : ∀ u v : E, inner ℝ (S u) v = inner ℝ u (S_adj v))
    (hsym : ∀ θ' : E, f_x (S θ') = f_x θ')
    (hfix : S θ₀ = θ₀)
    (hfderiv : HasFDerivAt f_x (innerSL ℝ g_x) θ₀) :
    S_adj g_x = g_x := by
  have hf_at_S : HasFDerivAt f_x (innerSL ℝ g_x) (S θ₀) := by
    rwa [hfix]
  have hcomp : HasFDerivAt (fun θ' : E => f_x (S θ')) ((innerSL ℝ g_x).comp S) θ₀ :=
    hf_at_S.comp θ₀ S.hasFDerivAt
  have hfn : (fun θ' : E => f_x (S θ')) = f_x := funext hsym
  rw [hfn] at hcomp
  have huniq : (innerSL ℝ g_x).comp S = innerSL ℝ g_x := hcomp.unique hfderiv
  have horth : ∀ u : E, inner ℝ (S_adj g_x - g_x) u = 0 := by
    intro u
    have hu := congrArg (fun L : E →L[ℝ] ℝ => L u) huniq
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hu
    have h1 : inner ℝ (S_adj g_x) u = inner ℝ g_x (S u) := by
      rw [real_inner_comm, ← hadj u g_x, real_inner_comm]
    rw [inner_sub_left, h1, hu, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (S_adj g_x - g_x)))

/-- General 1D segment first-order Taylor remainder bound in any real inner product space `E`
(proved purely via `monotoneOn_of_deriv_nonneg`, zero Bochner integration):
`|f_x (θ₀ + δ) - f_x θ₀ - ⟨g_x θ₀, δ⟩| ≤ (1 / 2) L_H ‖δ‖²`. -/
lemma first_order_taylor_segment_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f_x : E → ℝ) (g_x : E → E) (θ₀ δ : E) (L_H : ℝ)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ => f_x (θ₀ + τ • δ)) (inner ℝ (g_x (θ₀ + t • δ)) δ) t)
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g_x (θ₀ + t • δ) - g_x θ₀‖ ≤ L_H * (t * ‖δ‖)) :
    |f_x (θ₀ + δ) - f_x θ₀ - inner ℝ (g_x θ₀) δ| ≤ (1 / 2) * L_H * ‖δ‖ ^ 2 := by
  let g : ℝ → ℝ := fun τ => f_x (θ₀ + τ • δ) - f_x θ₀ - τ * inner ℝ (g_x θ₀) δ
  let g' : ℝ → ℝ := fun t => inner ℝ (g_x (θ₀ + t • δ) - g_x θ₀) δ
  let B : ℝ → ℝ := fun τ => (1 / 2) * (L_H * ‖δ‖ ^ 2) * τ ^ 2
  let B' : ℝ → ℝ := fun t => (L_H * ‖δ‖ ^ 2) * t
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have h1 := (hderiv t ht).sub_const (f_x θ₀)
    have h2 : HasDerivAt (fun τ : ℝ => τ * inner ℝ (g_x θ₀) δ) (inner ℝ (g_x θ₀) δ) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (g_x θ₀) δ)
    refine (h1.sub h2).congr_deriv ?_
    dsimp [g']
    rw [inner_sub_left]
  have hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt B (B' t) t :=
    fun t _ => hasDerivAt_half_sq (L_H * ‖δ‖ ^ 2) t
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t| ≤ B' t := by
    intro t ht
    dsimp [g', B']
    calc
      |inner ℝ (g_x (θ₀ + t • δ) - g_x θ₀) δ|
        ≤ ‖g_x (θ₀ + t • δ) - g_x θ₀‖ * ‖δ‖ := abs_real_inner_le_norm _ _
      _ ≤ (L_H * (t * ‖δ‖)) * ‖δ‖ := mul_le_mul_of_nonneg_right (hlip t ht) (norm_nonneg δ)
      _ = (L_H * ‖δ‖ ^ 2) * t := by ring
  have hres := abs_le_of_hasDerivAt_le hg hB hbound (by simp [g]) (by simp [B])
  have h1 : g 1 = f_x (θ₀ + δ) - f_x θ₀ - inner ℝ (g_x θ₀) δ := by
    simp [g]
  have hB1 : B 1 = (1 / 2) * L_H * ‖δ‖ ^ 2 := by
    dsimp [B]; ring
  rwa [h1, hB1] at hres

end
end
end Paper.Library.HarmonicLaplacian.Wavelets.TanhCalculusBounds
