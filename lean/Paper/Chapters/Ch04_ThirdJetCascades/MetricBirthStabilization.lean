module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.JetGeometry.MetricCurves
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch04_ThirdJetCascades.MetricBirthStabilization — Metric Birth & EoS Self-Stabilization

Proves the Metric Birth and $n = 3$ Edge-of-Stability coupling theorems of Chapter 4:
- `metric_birth_equation`: exact quadratic birth on `ker DPhi0`;
- `cokernel_schur_metric_birth`: cokernel Schur complement vs. pure kernel rotation;
- `stationary_saddle_auto_metric_birth`: stationary Part B negative curvature forces
  non-zero cokernel class;
- `finite_t_rank_birth`: non-asymptotic finite-`t` strict positive definiteness on `W₀ ⊕ ℝv`;
- `discrete_metric_evolution_and_eos_coupling`: exact finite-step (`s ≠ 0`) product law,
  EoS curvature lowering, affine converse, and singular `O(s²)` birth without smoothness;
- `metric_evolution_and_eos_coupling` (and `eos_coupling_with_second_jet`);
- `bilinear_family_metric_evolution`: general differentiable bilinear family evolution.
-/

namespace Paper.Chapters.Ch04_ThirdJetCascades.MetricBirthStabilization

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.JetGeometry.MetricCurves

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Metric Birth from Singular Fibers (Theorems 3.1, 3.1b, 3.1c, 3.1d) -/

/-- **Theorem 3.1 (Metric Birth Equation from Singular Fibers)**:
1. At `t = 0` with `R 0 v = 0`, the Part A metric vanishes on `LinearMap.ker DPhi0`.
2. For every `v ∈ LinearMap.ker DPhi0` and `t : ℝ`, `partAMetricAt` obeys the exact birth
   expansion in powers of `t` and the remainder `R t v`.
3. When `R t v = 0`, `partAMetricAt` equals `t ^ 2 * D2l (D2Phi0 u v) (D2Phi0 u v)`.
4. If `D2l` is strictly positive definite, `D2Phi0 u v ≠ 0`, and `t ≠ 0`, then
   `partAMetricAt ... t v > 0` strictly. -/
theorem metric_birth_equation
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : U →ₗ[ℝ] F) (D2Phi0 : U →ₗ[ℝ] U →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (R : ℝ → U → F) (u : U) :
    (∀ v ∈ LinearMap.ker DPhi0, R 0 v = 0 →
      partAMetricAt DPhi0 D2Phi0 D2l R u 0 v = 0) ∧
    (∀ v ∈ LinearMap.ker DPhi0, ∀ t : ℝ,
      partAMetricAt DPhi0 D2Phi0 D2l R u t v =
        t ^ 2 * D2l (D2Phi0 u v) (D2Phi0 u v) +
          t * (D2l (D2Phi0 u v) (R t v) + D2l (R t v) (D2Phi0 u v)) +
          D2l (R t v) (R t v)) ∧
    (∀ v ∈ LinearMap.ker DPhi0, ∀ t : ℝ, R t v = 0 →
      partAMetricAt DPhi0 D2Phi0 D2l R u t v =
        t ^ 2 * D2l (D2Phi0 u v) (D2Phi0 u v)) ∧
    ((∀ y : F, y ≠ 0 → 0 < D2l y y) →
      ∀ v ∈ LinearMap.ker DPhi0, ∀ t : ℝ,
        R t v = 0 → D2Phi0 u v ≠ 0 → t ≠ 0 →
        0 < partAMetricAt DPhi0 D2Phi0 D2l R u t v) := by
  have hvanish : ∀ v ∈ LinearMap.ker DPhi0, R 0 v = 0 →
      partAMetricAt DPhi0 D2Phi0 D2l R u 0 v = 0 := by
    intro v hv hR0
    unfold partAMetricAt linearizedFirstJet
    have hv0 : DPhi0 v = 0 := LinearMap.mem_ker.mp hv
    simp [hv0, hR0]
  have hexp : ∀ v ∈ LinearMap.ker DPhi0, ∀ t : ℝ,
      partAMetricAt DPhi0 D2Phi0 D2l R u t v =
        t ^ 2 * D2l (D2Phi0 u v) (D2Phi0 u v) +
          t * (D2l (D2Phi0 u v) (R t v) + D2l (R t v) (D2Phi0 u v)) +
          D2l (R t v) (R t v) := by
    intro v hv t
    unfold partAMetricAt linearizedFirstJet
    have hv0 : DPhi0 v = 0 := LinearMap.mem_ker.mp hv
    rw [hv0, zero_add]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hquad : ∀ v ∈ LinearMap.ker DPhi0, ∀ t : ℝ, R t v = 0 →
      partAMetricAt DPhi0 D2Phi0 D2l R u t v =
        t ^ 2 * D2l (D2Phi0 u v) (D2Phi0 u v) := by
    intro v hv t hRt
    rw [hexp v hv t, hRt]
    simp only [map_zero, LinearMap.zero_apply, add_zero, mul_zero]
  refine ⟨hvanish, hexp, hquad, ?_⟩
  intro hpos v hv t hRt hq_ne ht_ne
  rw [hquad v hv t hRt]
  exact mul_pos (sq_pos_of_ne_zero ht_ne) (hpos (D2Phi0 u v) hq_ne)

/-- **Theorem 3.1b (True Cokernel Metric Birth via Schur Complement vs. Pure Kernel Rotation)**:
Given `v ∈ ker DPhi0`, `q = D2Phi0 u v`, and a `D2l`-orthogonal decomposition
`q = DPhi0 w_star + q_perp`, the Schur complement `t ^ 2 * D2l q_perp q_perp` lower-bounds every
compensated tangent `w : U` and vanishes iff `q ∈ im DPhi0`. -/
theorem cokernel_schur_metric_birth
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : U →ₗ[ℝ] F) (D2Phi0 : U →ₗ[ℝ] U →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (u v w_star : U) (q_perp : F)
    (hdecomp : D2Phi0 u v = DPhi0 w_star + q_perp)
    (horth_l : ∀ w : U, D2l q_perp (DPhi0 w) = 0)
    (horth_r : ∀ w : U, D2l (DPhi0 w) q_perp = 0) :
    (∀ t : ℝ, ∀ w : U,
      D2l (t • DPhi0 w + t • D2Phi0 u v) (t • DPhi0 w + t • D2Phi0 u v) =
        t ^ 2 * D2l q_perp q_perp +
          t ^ 2 * D2l (DPhi0 (w + w_star)) (DPhi0 (w + w_star))) ∧
    ((∀ y : F, y ≠ 0 → 0 < D2l y y) → ∀ t : ℝ, t ≠ 0 → q_perp ≠ 0 →
      0 < t ^ 2 * D2l q_perp q_perp ∧
      ∀ w : U, t ^ 2 * D2l q_perp q_perp ≤
        D2l (t • DPhi0 w + t • D2Phi0 u v) (t • DPhi0 w + t • D2Phi0 u v)) ∧
    (q_perp = 0 → ∀ t : ℝ,
      t • DPhi0 (-w_star) + t • D2Phi0 u v = 0 ∧
      D2l (t • DPhi0 (-w_star) + t • D2Phi0 u v) (t • DPhi0 (-w_star) + t • D2Phi0 u v) = 0) := by
  have hexpand : ∀ t : ℝ, ∀ w : U,
      D2l (t • DPhi0 w + t • D2Phi0 u v) (t • DPhi0 w + t • D2Phi0 u v) =
        t ^ 2 * D2l q_perp q_perp +
          t ^ 2 * D2l (DPhi0 (w + w_star)) (DPhi0 (w + w_star)) := by
    intro t w
    have hvec : t • DPhi0 w + t • D2Phi0 u v = t • DPhi0 (w + w_star) + t • q_perp := by
      rw [hdecomp, map_add, smul_add, smul_add]
      abel
    rw [hvec]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      horth_l, horth_r, mul_zero, add_zero, zero_add]
    ring
  refine ⟨hexpand, ?_, ?_⟩
  · intro hpos t ht hqp
    have hschur : 0 < t ^ 2 * D2l q_perp q_perp :=
      mul_pos (sq_pos_of_ne_zero ht) (hpos q_perp hqp)
    refine ⟨hschur, fun w => ?_⟩
    rw [hexpand t w]
    have hnonneg : 0 ≤ D2l (DPhi0 (w + w_star)) (DPhi0 (w + w_star)) := by
      by_cases hz : DPhi0 (w + w_star) = 0
      · simp [hz]
      · exact (hpos _ hz).le
    have hterm : 0 ≤ t ^ 2 * D2l (DPhi0 (w + w_star)) (DPhi0 (w + w_star)) :=
      mul_nonneg (sq_nonneg t) hnonneg
    linarith
  · intro hqp t
    have hvec : t • DPhi0 (-w_star) + t • D2Phi0 u v = 0 := by
      rw [hdecomp, hqp, add_zero, map_neg, smul_neg, neg_add_cancel]
    refine ⟨hvec, ?_⟩
    rw [hvec]
    simp

/-- **Corollary 3.1c (Stationary Saddle Automatic Metric Birth)**:
At a stationary point `D_θ L = 0` (`∀ w, Dl (DPhi0 w) = 0`), any Part B negative-curvature
escape direction `v` with `Dl (D2Phi0 v v) < 0` automatically forces `D2Phi0 v v ∉ range DPhi0`. -/
theorem stationary_saddle_auto_metric_birth
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : U →ₗ[ℝ] F) (D2Phi0 : U →ₗ[ℝ] U →ₗ[ℝ] F) (Dl : F →ₗ[ℝ] ℝ)
    (hstat : ∀ w : U, Dl (DPhi0 w) = 0)
    (v : U) (hneg : Dl (D2Phi0 v v) < 0) :
    D2Phi0 v v ∉ LinearMap.range DPhi0 := by
  rintro ⟨w, hw⟩
  have h0 : Dl (D2Phi0 v v) = 0 := by
    rw [← hw]
    exact hstat w
  linarith

/-- **Theorem 3.1d (Non-Asymptotic Finite-`t` Strict Positive Definiteness on `W₀ ⊕ ℝv`)**:
Under coercivity on `W₀`, `q_perp ⊥ im DPhi0`, `q_perp ≠ 0`, and an explicit remainder bound
strictly smaller than the linearized pushforward norm, `y_t w α ≠ 0` and `0 < D2l (y_t w α) (y_t w α)`
strictly on all of `(W₀ × ℝ) \ {(0, 0)}`. -/
theorem finite_t_rank_birth
    {U F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (DPhi0 : U →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hD2l_pos : ∀ y : F, y ≠ 0 → 0 < D2l y y)
    (w_star : U) (q_perp : F) (hqp : q_perp ≠ 0)
    (horth : ∀ w : U, @inner ℝ F _ q_perp (DPhi0 w) = 0)
    (c0 : ℝ) (hc0 : 0 < c0)
    (W0 : Submodule ℝ U) (hcoerc : ∀ w ∈ W0, c0 * ‖w‖ ≤ ‖DPhi0 w‖)
    (t : ℝ) (ht : t ≠ 0)
    (y_t : U → ℝ → F)
    (hrem : ∀ w ∈ W0, ∀ α : ℝ, (w ≠ 0 ∨ α ≠ 0) →
      ‖y_t w α - (DPhi0 w + (α * t) • (DPhi0 w_star + q_perp))‖ <
        ‖DPhi0 w + (α * t) • (DPhi0 w_star + q_perp)‖) :
    ∀ w ∈ W0, ∀ α : ℝ, (w ≠ 0 ∨ α ≠ 0) →
      0 < ‖DPhi0 w + (α * t) • (DPhi0 w_star + q_perp)‖ ∧
      y_t w α ≠ 0 ∧ 0 < D2l (y_t w α) (y_t w α) := by
  intro w hw α hne
  set y0 := DPhi0 w + (α * t) • (DPhi0 w_star + q_perp)
  have hy0_pos : 0 < ‖y0‖ := by
    by_cases hα : α = 0
    · have hw_ne : w ≠ 0 := hne.resolve_right (not_not.mpr hα)
      have hy0_eq : y0 = DPhi0 w := by simp [y0, hα]
      rw [hy0_eq]
      exact lt_of_lt_of_le (mul_pos hc0 (norm_pos_iff.mpr hw_ne)) (hcoerc w hw)
    · have hy0_eq : y0 = DPhi0 (w + (α * t) • w_star) + (α * t) • q_perp := by
        simp only [y0, map_add, map_smul, smul_add]; abel
      have hy0_ne : y0 ≠ 0 := by
        intro hzero
        have hinner := congrArg (fun z => @inner ℝ F _ q_perp z) hzero
        rw [hy0_eq, inner_add_right, horth, zero_add, inner_smul_right, inner_zero_right] at hinner
        have hαt : α * t ≠ 0 := mul_ne_zero hα ht
        have hqp2 : @inner ℝ F _ q_perp q_perp ≠ 0 :=
          (real_inner_self_pos.mpr hqp).ne'
        exact mul_ne_zero hαt hqp2 hinner
      exact norm_pos_iff.mpr hy0_ne
  have hlt := hrem w hw α hne
  have hy_ne : y_t w α ≠ 0 := by
    intro hy0
    have hnorm : ‖y_t w α - y0‖ = ‖y0‖ := by rw [hy0, zero_sub, norm_neg]
    linarith
  exact ⟨hy0_pos, hy_ne, hD2l_pos (y_t w α) hy_ne⟩

/-! ## Section 2: Finite-Step & Smooth-Slice Metric Evolution & EoS Self-Stabilization -/

/-- **Theorem 4.1(1)–(3) (Finite-Step Metric Evolution, EoS Coupling & Singular `O(s²)` Birth)**:
For any symmetric bilinear form `B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ`, arbitrary maps `φ : ℝ → F` and
`c : ℝ → ℝ` (zero smoothness or continuity assumptions), and any finite step `s ≠ 0`:
1. Exact finite-step increment and divided-difference product law
   `dgA = dc * B (φ 0) (φ 0) + 2 * c s * B q_s φ_mid`.
2. Finite-step EoS curvature lowering: when `dc = 0`, `0 < c s`, and `0 < s`,
   `gA s < gA 0 ↔ B q_s φ_mid < 0`.
3. Affine constant-curvature converse: when `q_s = 0` and `dc = 0`, `gA s = gA 0`.
4. Singular null-direction quadratic birth: when `φ 0 = 0`, `gA 0 = 0` and
   `gA s - gA 0 = s ^ 2 * c s * B q_s q_s`. -/
theorem discrete_metric_evolution_and_eos_coupling
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (hB_symm : ∀ x y : F, B x y = B y x)
    (φ : ℝ → F) (c : ℝ → ℝ) (s : ℝ) (hs : s ≠ 0) :
    let gA : ℝ → ℝ := fun t => c t * B (φ t) (φ t)
    let q_s : F := s⁻¹ • (φ s - φ 0)
    let φ_mid : F := (1 / 2 : ℝ) • (φ s + φ 0)
    let dc : ℝ := s⁻¹ * (c s - c 0)
    let dgA : ℝ := s⁻¹ * (gA s - gA 0)
    (gA s - gA 0 = (c s - c 0) * B (φ 0) (φ 0) +
        c s * B (φ s - φ 0) (φ s + φ 0) ∧
      dgA = dc * B (φ 0) (φ 0) + 2 * c s * B q_s φ_mid) ∧
    (dc = 0 → 0 < c s → 0 < s → (gA s < gA 0 ↔ B q_s φ_mid < 0)) ∧
    (q_s = 0 → dc = 0 → gA s = gA 0) ∧
    (φ 0 = 0 → gA 0 = 0 ∧ gA s - gA 0 = s ^ 2 * c s * B q_s q_s) := by
  intro gA q_s φ_mid dc dgA
  have hdiff_B : B (φ s - φ 0) (φ s + φ 0) = B (φ s) (φ s) - B (φ 0) (φ 0) := by
    simp only [map_sub, map_add, LinearMap.sub_apply, hB_symm (φ 0) (φ s)]
    ring
  have hinc : gA s - gA 0 = (c s - c 0) * B (φ 0) (φ 0) +
      c s * B (φ s - φ 0) (φ s + φ 0) := by
    rw [hdiff_B]
    dsimp only [gA]
    ring
  have hprod : dgA = dc * B (φ 0) (φ 0) + 2 * c s * B q_s φ_mid := by
    have hterm : 2 * c s * B q_s φ_mid =
        s⁻¹ * (c s * B (φ s - φ 0) (φ s + φ 0)) := by
      dsimp only [q_s, φ_mid]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hterm]
    dsimp only [dgA, dc]
    rw [hinc]
    ring
  refine ⟨⟨hinc, hprod⟩, ?_, ?_, ?_⟩
  · intro hdc hc_pos hs_pos
    have hsinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
    have hdgA : s⁻¹ * (gA s - gA 0) = 2 * c s * B q_s φ_mid := by
      change dgA = _
      rw [hprod, hdc, zero_mul, zero_add]
    constructor
    · intro hlt
      have hneg : s⁻¹ * (gA s - gA 0) < 0 :=
        mul_neg_of_pos_of_neg hsinv_pos (sub_neg.mpr hlt)
      rw [hdgA] at hneg
      nlinarith
    · intro hneg
      have hmul_neg : s⁻¹ * (gA s - gA 0) < 0 := by
        rw [hdgA]
        exact mul_neg_of_pos_of_neg (by linarith) hneg
      have hsub_neg : gA s - gA 0 < 0 := by nlinarith
      linarith
  · intro hq hdc
    have hdgA : s⁻¹ * (gA s - gA 0) = 0 := by
      change dgA = _
      rw [hprod, hdc, hq, zero_mul, zero_add, map_zero, LinearMap.zero_apply, mul_zero]
    have hsub : gA s - gA 0 = 0 :=
      (mul_eq_zero.mp hdgA).resolve_left (inv_ne_zero hs)
    exact sub_eq_zero.mp hsub
  · intro hφ0
    have hg0 : gA 0 = 0 := by
      dsimp only [gA]
      rw [hφ0, map_zero, mul_zero]
    refine ⟨hg0, ?_⟩
    rw [hg0, sub_zero]
    dsimp only [gA, q_s]
    rw [hφ0, sub_zero]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hcancel : s ^ 2 * (s⁻¹ * s⁻¹) = 1 := by
      field_simp [hs]
    calc c s * B (φ s) (φ s)
        = 1 * c s * B (φ s) (φ s) := by ring
      _ = (s ^ 2 * (s⁻¹ * s⁻¹)) * c s * B (φ s) (φ s) := by rw [hcancel]
      _ = s ^ 2 * c s * (s⁻¹ * (s⁻¹ * B (φ s) (φ s))) := by ring

/-- **Theorem 3.2 ($n = 3$ Metric Evolution & Edge-of-Stability Coupling)**:
For a constant symmetric continuous bilinear form `B`, pushforward curve `φ` (`HasDerivAt φ q 0`),
and scalar curvature factor `c` (`HasDerivAt c c' 0`), proves the exact constant-metric derivative,
cubic + second-jet evolution derivative, and EoS self-stabilization sign law. -/
theorem metric_evolution_and_eos_coupling
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hB_symm : ∀ x y : F, B x y = B y x)
    (φ : ℝ → F) (q : F) (hφ : HasDerivAt φ q 0)
    (c : ℝ → ℝ) (c' : ℝ) (hc : HasDerivAt c c' 0) :
    (HasDerivAt (fun s : ℝ => B (φ s) (φ s)) (2 * B q (φ 0)) 0 ∧
      deriv (fun s : ℝ => B (φ s) (φ s)) 0 = 2 * B q (φ 0)) ∧
    (HasDerivAt (fun s : ℝ => c s * B (φ s) (φ s))
        (c' * B (φ 0) (φ 0) + 2 * c 0 * B q (φ 0)) 0 ∧
      deriv (fun s : ℝ => c s * B (φ s) (φ s)) 0 =
        c' * B (φ 0) (φ 0) + 2 * c 0 * B q (φ 0)) ∧
    ((c' = 0 → 0 < c 0 → B q (φ 0) < 0 →
      deriv (fun s : ℝ => c s * B (φ s) (φ s)) 0 < 0) ∧
     (q = 0 → c' = 0 →
      deriv (fun s : ℝ => c s * B (φ s) (φ s)) 0 = 0)) := by
  have hA := metric_curve_hasDerivAt B hB_symm φ q hφ
  have hB := weighted_metric_curve_hasDerivAt B hB_symm φ q hφ c c' hc
  have hdB : deriv (fun s : ℝ => c s * B (φ s) (φ s)) 0 =
      c' * B (φ 0) (φ 0) + 2 * c 0 * B q (φ 0) := hB.deriv
  refine ⟨⟨hA, hA.deriv⟩, ⟨hB, hdB⟩, ?_, ?_⟩
  · intro hc' hc0 hneg
    rw [hdB, hc', zero_mul, zero_add]
    exact mul_neg_of_pos_of_neg (by linarith) hneg
  · intro hq hc'
    rw [hdB, hq, hc', zero_mul, zero_add, B.map_zero, zero_apply, mul_zero]

/-- Explicit `(DPhi, D2Phi, u, w)` specialization of Theorem 3.2(c). -/
lemma eos_coupling_with_second_jet
    {U F : Type*} [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hB_symm : ∀ x y : F, B x y = B y x)
    (DPhi : U →ₗ[ℝ] F) (D2Phi : U →ₗ[ℝ] U →ₗ[ℝ] F) (u w : U)
    (φ : ℝ → F) (hφ0 : φ 0 = DPhi u) (hφ : HasDerivAt φ (D2Phi u w) 0)
    (c : ℝ → ℝ) (c' : ℝ) (hc : HasDerivAt c c' 0) :
    (c' = 0 → 0 < c 0 → B (D2Phi u w) (DPhi u) < 0 →
      deriv (fun s : ℝ => c s * B (φ s) (φ s)) 0 < 0) ∧
    (D2Phi = 0 → c' = 0 →
      deriv (fun s : ℝ => c s * B (φ s) (φ s)) 0 = 0) := by
  have h := metric_evolution_and_eos_coupling B hB_symm φ (D2Phi u w) hφ c c' hc
  refine ⟨?_, ?_⟩
  · intro hc' hc0 hneg
    exact h.2.2.1 hc' hc0 (by simpa [hφ0] using hneg)
  · intro hlin hc'
    exact h.2.2.2 (by simp [hlin]) hc'

/-- **Theorem 3.2b (General Differentiable Bilinear Family Metric Evolution)**:
For an arbitrary differentiable family of continuous bilinear forms `B : ℝ → (F →L[ℝ] F →L[ℝ] ℝ)`
with `HasDerivAt B B' 0` and symmetric `B 0`, along `φ` with `HasDerivAt φ q 0`:
`HasDerivAt (fun s => B s (φ s) (φ s)) (B' (φ 0) (φ 0) + 2 * B 0 q (φ 0)) 0`. -/
theorem bilinear_family_metric_evolution
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ℝ → (F →L[ℝ] F →L[ℝ] ℝ)) (B' : F →L[ℝ] F →L[ℝ] ℝ)
    (hB : HasDerivAt B B' 0) (hB0_symm : ∀ x y : F, B 0 x y = B 0 y x)
    (φ : ℝ → F) (q : F) (hφ : HasDerivAt φ q 0) :
    HasDerivAt (fun s : ℝ => B s (φ s) (φ s))
      (B' (φ 0) (φ 0) + 2 * B 0 q (φ 0)) 0 ∧
    deriv (fun s : ℝ => B s (φ s) (φ s)) 0 =
      B' (φ 0) (φ 0) + 2 * B 0 q (φ 0) := by
  have h3 := bilinear_family_metric_hasDerivAt B B' hB hB0_symm φ q hφ
  exact ⟨h3, h3.deriv⟩

/-- **Theorem 3.2c (Full Hessian `H_L = H_A + H_B` Third-Jet Directional Derivative & Singular Drift)**:
Computes the exact directional derivative of `B(s)(φ(s), φ(s)) + g(s)(ψ(s))` at `0` and its
singular specialization at `φ 0 = 0`, where `d/ds|_0 H_A = 0` and `d/ds|_0 H_L = g'(ψ 0) + g 0 c3`. -/
theorem full_hessian_directional_derivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ℝ → (F →L[ℝ] F →L[ℝ] ℝ)) (B' : F →L[ℝ] F →L[ℝ] ℝ)
    (hB : HasDerivAt B B' 0) (hB0_symm : ∀ x y : F, B 0 x y = B 0 y x)
    (φ : ℝ → F) (q : F) (hφ : HasDerivAt φ q 0)
    (g : ℝ → (F →L[ℝ] ℝ)) (g' : F →L[ℝ] ℝ) (hg : HasDerivAt g g' 0)
    (ψ : ℝ → F) (c3 : F) (hψ : HasDerivAt ψ c3 0) :
    (deriv (fun s : ℝ => B s (φ s) (φ s) + g s (ψ s)) 0 =
      B' (φ 0) (φ 0) + 2 * B 0 q (φ 0) + (g' (ψ 0) + g 0 c3)) ∧
    (φ 0 = 0 →
      deriv (fun s : ℝ => B s (φ s) (φ s)) 0 = 0 ∧
      deriv (fun s : ℝ => B s (φ s) (φ s) + g s (ψ s)) 0 = g' (ψ 0) + g 0 c3) := by
  have hA := bilinear_family_metric_hasDerivAt B B' hB hB0_symm φ q hφ
  have hB_part : HasDerivAt (fun s : ℝ => g s (ψ s)) (g' (ψ 0) + g 0 c3) 0 :=
    hg.clm_apply hψ
  have hL : HasDerivAt (fun s : ℝ => B s (φ s) (φ s) + g s (ψ s))
      (B' (φ 0) (φ 0) + 2 * B 0 q (φ 0) + (g' (ψ 0) + g 0 c3)) 0 :=
    hA.add hB_part
  refine ⟨hL.deriv, ?_⟩
  intro hφ0
  refine ⟨?_, ?_⟩
  · rw [hA.deriv, hφ0]
    simp only [map_zero, mul_zero, add_zero]
  · rw [hL.deriv, hφ0]
    simp only [map_zero, mul_zero, add_zero, zero_add]

end
end
end Paper.Chapters.Ch04_ThirdJetCascades.MetricBirthStabilization
