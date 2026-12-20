module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_HingePrimitives
import Mathlib.Tactic

/-!
# Paper.Library.CoherentFitting.SpectralAndHinges.HingePoincare — Reusable Cross-Hessian Hinge & Schur Primitives

Reusable library lemmas supporting Monograph Chapter 12 (`CrossHessianHinge`):
1. `l1_tent_sum_sq_le_one`, `dinh_rescaling_amgm_bound`, `joint_schur_quad_min`:
   Algebraic `ℓ₁`-tent bounds, 3-layer Dinh AM–GM lower bound, and joint Schur quadratic minimum.
2. `poincare_dirichlet_le_geom`, `poincare_dirichlet_three_term_le`:
   Graph Dirichlet-to-geometric energy bounds (constant-label and 3-term label/kink split).
3. `psd_bilinear_zero_implies_orth`:
   Symmetric PSD bilinear Cauchy–Schwarz annihilation (`B a a = 0 → B a b = 0`).
4. `block_schur_completion_identity`:
   Exact inner-product block Schur completion-of-squares identity.
-/

namespace Paper.Library.CoherentFitting.SpectralAndHinges.HingePoincare

open Paper.Definition.ModelAxioms.M1_HingePrimitives

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Normalized squared coordinate deviations on an `ℓ₁` ball of radius `r` sum to at most `1`. -/
lemma l1_tent_sum_sq_le_one {d : ℕ} {r : ℝ} (x x0 : Fin d → ℝ)
    (hr_pos : 0 < r) (hx_lt : ∑ j : Fin d, |x j - x0 j| < r) :
    ∑ j : Fin d, ((x j - x0 j) / r) ^ 2 ≤ 1 := by
  have hl1_div_lt : (∑ j : Fin d, |x j - x0 j|) / r < 1 := (div_lt_one hr_pos).mpr hx_lt
  have hl1_div_nn : 0 ≤ (∑ j : Fin d, |x j - x0 j|) / r :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hr_pos.le
  have h1 : ∑ j : Fin d, ((x j - x0 j) / r) ^ 2 ≤ (∑ j : Fin d, |x j - x0 j| / r) ^ 2 := by
    have hterm : ∀ j : Fin d, ((x j - x0 j) / r) ^ 2 = (|x j - x0 j| / r) ^ 2 := by
      intro j; rw [div_pow, div_pow, sq_abs]
    simp_rw [hterm]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => div_nonneg (abs_nonneg _) hr_pos.le)
  have h2 : ∑ j : Fin d, |x j - x0 j| / r = (∑ j : Fin d, |x j - x0 j|) / r := by
    rw [← Finset.sum_div]
  rw [h2] at h1
  nlinarith

/-- AM–GM lower bound for 3-layer Dinh rescaling: `2 α ≤ (α / κ)² + κ²` for `κ > 0`. -/
lemma dinh_rescaling_amgm_bound {α κ : ℝ} (hκ : 0 < κ) :
    2 * α ≤ (α / κ) ^ 2 + κ ^ 2 := by
  have h0 : 0 ≤ (α / κ - κ) ^ 2 := sq_nonneg _
  have h1 : (α / κ - κ) ^ 2 = (α / κ) ^ 2 + κ ^ 2 - 2 * α := by
    field_simp [hκ.ne']; ring
  linarith

/-- Exact minimum value of the joint-Hessian Schur quadratic form
`t ↦ t² α² + 2 t (-(α + l') c_s / r) + c_s² / r²` at `t_opt = (α + l') c_s / (r α²)`. -/
lemma joint_schur_quad_min {α l' c_s r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    let t_opt : ℝ := (α + l') * c_s / (r * α ^ 2)
    t_opt ^ 2 * α ^ 2 + 2 * t_opt * (-(α + l') * c_s / r) + c_s ^ 2 / r ^ 2 =
      (1 - (1 + l' / α) ^ 2) * (c_s ^ 2 / r ^ 2) := by
  intro t_opt
  dsimp [t_opt]
  field_simp [hα, hr]
  ring

/-- Constant-label graph Dirichlet energy bound `dirichletEnergy W g ≤ M_bd² * geomEnergy W d`. -/
lemma poincare_dirichlet_le_geom {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (W : Fin n → Fin n → ℝ) (g : Fin n → E) (d : Fin n → Fin n → ℝ) {M_bd : ℝ}
    (hM : 0 ≤ M_bd) (hW : ∀ i j, 0 ≤ W i j) (hd : ∀ i j, 0 ≤ d i j)
    (hedge : ∀ i j, ‖g i - g j‖ ≤ M_bd * d i j) :
    dirichletEnergy W g ≤ M_bd ^ 2 * geomEnergy W d := by
  have hsum : ∑ i : Fin n, ∑ j : Fin n, W i j * ‖g i - g j‖ ^ 2 ≤
      M_bd ^ 2 * ∑ i : Fin n, ∑ j : Fin n, W i j * (d i j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsq : ‖g i - g j‖ ^ 2 ≤ (M_bd * d i j) ^ 2 := by
      have h0 : 0 ≤ ‖g i - g j‖ := norm_nonneg _
      have h1' : 0 ≤ M_bd * d i j := mul_nonneg hM (hd i j)
      nlinarith [hedge i j]
    have hmul : W i j * ‖g i - g j‖ ^ 2 ≤ W i j * (M_bd * d i j) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (hW i j)
    linarith [show M_bd ^ 2 * (W i j * d i j ^ 2) = W i j * (M_bd * d i j) ^ 2 by ring]
  unfold dirichletEnergy geomEnergy
  linarith

/-- Three-term graph Dirichlet energy bound with label jumps `Λ_y |y_i - y_j|` and kink jumps `J i j`. -/
lemma poincare_dirichlet_three_term_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (W : Fin n → Fin n → ℝ) (g : Fin n → E) (d J : Fin n → Fin n → ℝ) (y : Fin n → ℝ)
    {M_bd Λ_y : ℝ} (hM : 0 ≤ M_bd) (hLy : 0 ≤ Λ_y)
    (hW : ∀ i j, 0 ≤ W i j) (hd : ∀ i j, 0 ≤ d i j) (hJ : ∀ i j, 0 ≤ J i j)
    (hedge : ∀ i j, ‖g i - g j‖ ≤ M_bd * d i j + Λ_y * |y i - y j| + J i j) :
    dirichletEnergy W g ≤
      3 * M_bd ^ 2 * geomEnergy W d + 3 * Λ_y ^ 2 * dirichletEnergy W y + 3 * geomEnergy W J := by
  have hsum : ∑ i : Fin n, ∑ j : Fin n, W i j * ‖g i - g j‖ ^ 2 ≤
      3 * M_bd ^ 2 * (∑ i : Fin n, ∑ j : Fin n, W i j * (d i j) ^ 2) +
      3 * Λ_y ^ 2 * (∑ i : Fin n, ∑ j : Fin n, W i j * ‖y i - y j‖ ^ 2) +
      3 * (∑ i : Fin n, ∑ j : Fin n, W i j * (J i j) ^ 2) := by
    have hsplit : 3 * M_bd ^ 2 * (∑ i : Fin n, ∑ j : Fin n, W i j * (d i j) ^ 2) +
        3 * Λ_y ^ 2 * (∑ i : Fin n, ∑ j : Fin n, W i j * ‖y i - y j‖ ^ 2) +
        3 * (∑ i : Fin n, ∑ j : Fin n, W i j * (J i j) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          (3 * M_bd ^ 2 * (W i j * (d i j) ^ 2) +
            3 * Λ_y ^ 2 * (W i j * ‖y i - y j‖ ^ 2) +
            3 * (W i j * (J i j) ^ 2)) := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib]
    rw [hsplit]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have habc : ‖g i - g j‖ ^ 2 ≤
        3 * (M_bd * d i j) ^ 2 + 3 * (Λ_y * |y i - y j|) ^ 2 + 3 * (J i j) ^ 2 := by
      set a := M_bd * d i j
      set b := Λ_y * |y i - y j|
      set c := J i j
      have h0 : 0 ≤ ‖g i - g j‖ := norm_nonneg _
      have h1' : 0 ≤ a + b + c :=
        add_nonneg (add_nonneg (mul_nonneg hM (hd i j)) (mul_nonneg hLy (abs_nonneg _))) (hJ i j)
      have hsq1 : ‖g i - g j‖ ^ 2 ≤ (a + b + c) ^ 2 := by nlinarith [hedge i j]
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have hynorm : ‖y i - y j‖ = |y i - y j| := Real.norm_eq_abs _
    rw [hynorm]
    have hmul := mul_le_mul_of_nonneg_left habc (hW i j)
    linarith [show 3 * M_bd ^ 2 * (W i j * d i j ^ 2) +
      3 * Λ_y ^ 2 * (W i j * |y i - y j| ^ 2) + 3 * (W i j * (J i j) ^ 2) =
      W i j * (3 * (M_bd * d i j) ^ 2 + 3 * (Λ_y * |y i - y j|) ^ 2 + 3 * (J i j) ^ 2) by ring]
  unfold dirichletEnergy geomEnergy
  linarith

/-- Symmetric PSD bilinear Cauchy–Schwarz annihilation: `B a a = 0 → B a b = 0`. -/
lemma psd_bilinear_zero_implies_orth {F : Type*} [AddCommGroup F] [Module ℝ F]
    (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hB_symm : ∀ y₁ y₂ : F, B y₁ y₂ = B y₂ y₁)
    (hB_psd : ∀ y : F, 0 ≤ B y y)
    {a : F} (ha : B a a = 0) (b : F) : B a b = 0 := by
  set m := B a b
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * m + t ^ 2 * B b b := by
    intro t
    have h0 := hB_psd (a + t • b)
    have hexp : B (a + t • b) (a + t • b) = B a a + 2 * t * B a b + t ^ 2 * B b b := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hB_symm b a]
      ring
    rw [hexp, ha] at h0
    linarith
  have hbb : 0 ≤ B b b := hB_psd b
  have hden : 0 < B b b + 1 := by linarith
  have hspec := hquad (-m / (B b b + 1))
  have hneg : 2 * (-m / (B b b + 1)) * m + (-m / (B b b + 1)) ^ 2 * B b b =
      -(m ^ 2 * (B b b + 2)) / (B b b + 1) ^ 2 := by
    field_simp; ring
  rw [hneg] at hspec
  have hsq_pos : 0 < (B b b + 1) ^ 2 := sq_pos_of_pos hden
  have hnum_le : m ^ 2 * (B b b + 2) ≤ 0 := by
    have h1 : 0 ≤ -(m ^ 2 * (B b b + 2)) := by
      have := (le_div_iff₀ hsq_pos).mp hspec
      linarith
    linarith
  have : m ^ 2 ≤ 0 := by nlinarith
  exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg m))

/-- Exact inner-product block Schur completion-of-squares identity. -/
lemma block_schur_completion_identity
    {B I : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup I] [InnerProductSpace ℝ I]
    (A : B →ₗ[ℝ] B) (B_op : I →ₗ[ℝ] B) (B_adj : B →ₗ[ℝ] I)
    (C C_inv : I →ₗ[ℝ] I)
    (hadj : ∀ xB : B, ∀ xI : I, @inner ℝ B _ xB (B_op xI) = @inner ℝ I _ (B_adj xB) xI)
    (hCsymm : ∀ z₁ z₂ : I, @inner ℝ I _ z₁ (C z₂) = @inner ℝ I _ (C z₁) z₂)
    (hCinv : ∀ z : I, C (C_inv z) = z)
    (xB : B) (xI : I) :
    @inner ℝ B _ xB (A xB) + 2 * @inner ℝ B _ xB (B_op xI) + @inner ℝ I _ xI (C xI) =
      @inner ℝ B _ xB ((A - B_op.comp (C_inv.comp B_adj)) xB) +
        @inner ℝ I _ (xI + C_inv (B_adj xB)) (C (xI + C_inv (B_adj xB))) := by
  set w := C_inv (B_adj xB)
  have hCw : C w = B_adj xB := hCinv (B_adj xB)
  have hS : @inner ℝ B _ xB ((A - B_op.comp (C_inv.comp B_adj)) xB) =
      @inner ℝ B _ xB (A xB) - @inner ℝ I _ (B_adj xB) w := by
    rw [LinearMap.sub_apply, inner_sub_right, LinearMap.comp_apply, LinearMap.comp_apply, hadj]
  have hquad : @inner ℝ I _ (xI + w) (C (xI + w)) =
      @inner ℝ I _ xI (C xI) + 2 * @inner ℝ I _ (B_adj xB) xI + @inner ℝ I _ (B_adj xB) w := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hCw]
    have h1 : @inner ℝ I _ xI (B_adj xB) = @inner ℝ I _ (B_adj xB) xI := real_inner_comm _ _
    have h2 : @inner ℝ I _ w (C xI) = @inner ℝ I _ (B_adj xB) xI := by
      rw [hCsymm, hCw]
    have h3 : @inner ℝ I _ w (B_adj xB) = @inner ℝ I _ (B_adj xB) w := real_inner_comm _ _
    linarith
  rw [hadj xB xI, hS, hquad]
  ring

end
end
end Paper.Library.CoherentFitting.SpectralAndHinges.HingePoincare
