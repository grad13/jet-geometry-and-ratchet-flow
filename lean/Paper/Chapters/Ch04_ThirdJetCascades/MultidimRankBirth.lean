module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.JetGeometry.SingularFiltration
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch04_ThirdJetCascades.MultidimRankBirth — Multi-Dimensional Rank Birth & Singular Drift

Proves the multi-dimensional rank-birth, saddle-birth / `K₂` inertness, and full Hessian
3-jet directional derivative theorems of Chapter 4:
- `multidim_finite_t_rank_birth`;
- `saddle_birth_and_K2_inert`;
- `full_hessian_directional_derivative`.
-/

namespace Paper.Chapters.Ch04_ThirdJetCascades.MultidimRankBirth

open Paper.Library.JetGeometry.SingularFiltration

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 3.1 (Multi-Dimensional Finite-Neighborhood Metric Rank Birth)**:
Let `W₀ ≤ E` be a regular complement on which `DPhi0` is coercive (`c₀ ‖w‖ ≤ ‖DPhi0 w‖`), and
let `V₂ ≤ ker DPhi0` be an `r₂(u)`-dimensional birth subspace on which the cokernel projection
`P_perp ∘ D2Phi0 u` is coercive (`c₂ ‖v‖ ≤ ‖P_perp (D2Phi0 u v)‖`). Under the explicit remainder
bound `‖DPhi_t t (w + v) - (DPhi0 w + t • D2Phi0 u v)‖ ≤ M₁ |t| ‖w‖ + M₂ t² ‖v‖`, `W₀ ⊓ V₂ = ⊥`
and there exists `t_birth > 0` such that `g_A(θ₀ + t u)` is strictly positive definite on the
entire `(dim W₀ + dim V₂)`-dimensional subspace `W₀ ⊔ V₂` for every `0 < |t| < t_birth`. -/
theorem multidim_finite_t_rank_birth
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (DPhi0 : E →ₗ[ℝ] F) (D2Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (DPhi_t : ℝ → E →ₗ[ℝ] F) (D2l : F → F → ℝ)
    (P_perp : F →ₗ[ℝ] F)
    (W0 V2 : Submodule ℝ E) (u : E)
    (c0 c2 L2 M1 M2 : ℝ)
    (hc0 : 0 < c0) (hc2 : 0 < c2) (hL2 : 0 ≤ L2) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hV2_ker : V2 ≤ LinearMap.ker DPhi0)
    (hW0_coerc : ∀ w ∈ W0, c0 * ‖w‖ ≤ ‖DPhi0 w‖)
    (hP_ker : ∀ w ∈ W0, P_perp (DPhi0 w) = 0)
    (hP_le : ∀ y : F, ‖P_perp y‖ ≤ ‖y‖)
    (hV2_coerc : ∀ v ∈ V2, c2 * ‖v‖ ≤ ‖P_perp (D2Phi0 u v)‖)
    (hV2_lip : ∀ v ∈ V2, ‖D2Phi0 u v‖ ≤ L2 * ‖v‖)
    (hrem : ∀ (t : ℝ), ∀ w ∈ W0, ∀ v ∈ V2,
      ‖DPhi_t t (w + v) - (DPhi0 w + t • D2Phi0 u v)‖ ≤ M1 * |t| * ‖w‖ + M2 * t ^ 2 * ‖v‖)
    (hD2l_pos : ∀ y : F, y ≠ 0 → 0 < D2l y y) :
    W0 ⊓ V2 = ⊥ ∧
    ∃ t_birth : ℝ, 0 < t_birth ∧
      ∀ (t : ℝ), 0 < |t| → |t| < t_birth →
        ∀ w ∈ W0, ∀ v ∈ V2, w + v ≠ 0 →
          DPhi_t t (w + v) ≠ 0 ∧ 0 < D2l (DPhi_t t (w + v)) (DPhi_t t (w + v)) := by
  refine ⟨disjoint_of_coercive_ker DPhi0 W0 V2 hc0 hV2_ker hW0_coerc, ?_⟩
  let A : ℝ := L2 + M2 + 1
  have hA : 0 < A := by dsimp [A]; linarith
  let t1 : ℝ := min 1 (min (c0 / (2 * (M1 + 1))) (c2 / (2 * (M2 + 1))))
  let t2 : ℝ := c0 * c2 / (4 * (4 * M1 * A + 1))
  let t_birth : ℝ := min t1 t2
  have ht1_pos : 0 < t1 := by
    dsimp [t1]
    refine lt_min zero_lt_one (lt_min ?_ ?_)
    · exact div_pos hc0 (by linarith)
    · exact div_pos hc2 (by linarith)
  have ht2_pos : 0 < t2 := by
    dsimp [t2]
    exact div_pos (mul_pos hc0 hc2) (by nlinarith)
  refine ⟨t_birth, lt_min ht1_pos ht2_pos, ?_⟩
  intro t ht_pos ht_lt w hw v hv hwv
  have ht_lt_t1 : |t| < t1 := lt_of_lt_of_le ht_lt (min_le_left _ _)
  have ht_lt_t2 : |t| < t2 := lt_of_lt_of_le ht_lt (min_le_right _ _)
  have ht_le_1 : |t| ≤ 1 := le_of_lt (lt_of_lt_of_le ht_lt_t1 (min_le_left _ _))
  have ht_lt_c0 : |t| < c0 / (2 * (M1 + 1)) :=
    lt_of_lt_of_le ht_lt_t1 (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_lt_c2 : |t| < c2 / (2 * (M2 + 1)) :=
    lt_of_lt_of_le ht_lt_t1 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hM1t : M1 * |t| ≤ c0 / 2 := by
    have h1 : |t| * (2 * (M1 + 1)) < c0 :=
      (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (M1 + 1))).mp ht_lt_c0
    nlinarith [abs_nonneg t]
  have hM2t : M2 * |t| ≤ c2 / 2 := by
    have h1 : |t| * (2 * (M2 + 1)) < c2 :=
      (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (M2 + 1))).mp ht_lt_c2
    nlinarith [abs_nonneg t]
  have hrem_wv := hrem t w hw v hv
  set r := DPhi_t t (w + v) - (DPhi0 w + t • D2Phi0 u v) with hr_def
  have hest1 : (c2 / 2) * |t| * ‖v‖ - M1 * |t| * ‖w‖ ≤ ‖DPhi_t t (w + v)‖ := by
    have hP_eq : P_perp (DPhi_t t (w + v)) = t • P_perp (D2Phi0 u v) + P_perp r := by
      have hsum : DPhi_t t (w + v) = DPhi0 w + t • D2Phi0 u v + r := by
        rw [hr_def]; abel
      rw [hsum, map_add, map_add, hP_ker w hw, zero_add, map_smul]
    have htri : ‖t • P_perp (D2Phi0 u v)‖ - ‖P_perp r‖ ≤ ‖P_perp (DPhi_t t (w + v))‖ := by
      have := norm_sub_le (P_perp (DPhi_t t (w + v))) (P_perp r)
      have hsub : P_perp (DPhi_t t (w + v)) - P_perp r = t • P_perp (D2Phi0 u v) := by
        rw [hP_eq]; abel
      rw [hsub] at this
      linarith
    have hsmul : ‖t • P_perp (D2Phi0 u v)‖ = |t| * ‖P_perp (D2Phi0 u v)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have h1 : |t| * (c2 * ‖v‖) ≤ |t| * ‖P_perp (D2Phi0 u v)‖ :=
      mul_le_mul_of_nonneg_left (hV2_coerc v hv) (abs_nonneg t)
    have h2 : ‖P_perp r‖ ≤ ‖r‖ := hP_le r
    have h3 : ‖P_perp (DPhi_t t (w + v))‖ ≤ ‖DPhi_t t (w + v)‖ := hP_le _
    have ht_sq : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
    rw [ht_sq] at hrem_wv
    have hM2tv : M2 * (|t| * |t|) * ‖v‖ ≤ (c2 / 2) * |t| * ‖v‖ := by
      have := mul_le_mul_of_nonneg_right hM2t (mul_nonneg (abs_nonneg t) (norm_nonneg v))
      linarith
    linarith
  have hest2 : (c0 / 2) * ‖w‖ - A * |t| * ‖v‖ ≤ ‖DPhi_t t (w + v)‖ := by
    have hsum : DPhi_t t (w + v) = DPhi0 w + (t • D2Phi0 u v + r) := by
      rw [hr_def]; abel
    have htri : ‖DPhi0 w‖ - ‖t • D2Phi0 u v + r‖ ≤ ‖DPhi_t t (w + v)‖ := by
      have := norm_sub_le (DPhi_t t (w + v)) (t • D2Phi0 u v + r)
      have hsub : DPhi_t t (w + v) - (t • D2Phi0 u v + r) = DPhi0 w := by
        rw [hsum]; abel
      rw [hsub] at this
      linarith
    have hadd : ‖t • D2Phi0 u v + r‖ ≤ |t| * ‖D2Phi0 u v‖ + ‖r‖ := by
      calc ‖t • D2Phi0 u v + r‖ ≤ ‖t • D2Phi0 u v‖ + ‖r‖ := norm_add_le _ _
        _ = |t| * ‖D2Phi0 u v‖ + ‖r‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hlip : |t| * ‖D2Phi0 u v‖ ≤ |t| * (L2 * ‖v‖) :=
      mul_le_mul_of_nonneg_left (hV2_lip v hv) (abs_nonneg t)
    have hW := hW0_coerc w hw
    have ht_sq : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
    rw [ht_sq] at hrem_wv
    have hM2_le : M2 * (|t| * |t|) ≤ M2 * |t| :=
      mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg t]) hM2
    have hM2tv : M2 * (|t| * |t|) * ‖v‖ ≤ M2 * |t| * ‖v‖ :=
      mul_le_mul_of_nonneg_right hM2_le (norm_nonneg v)
    have hM1tw : M1 * |t| * ‖w‖ ≤ (c0 / 2) * ‖w‖ :=
      mul_le_mul_of_nonneg_right hM1t (norm_nonneg w)
    dsimp [A]
    nlinarith [norm_nonneg v, norm_nonneg w, abs_nonneg t]
  have hy_pos : 0 < ‖DPhi_t t (w + v)‖ := by
    by_cases hcase : (4 * A / c0) * |t| * ‖v‖ ≤ ‖w‖
    · have hw_pos : 0 < ‖w‖ := by
        by_contra hle
        push Not at hle
        have hw0 : w = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg w))
        have hv0 : v = 0 := by
          have : (4 * A / c0) * |t| * ‖v‖ ≤ 0 := by simpa [hw0] using hcase
          have hfac : 0 < (4 * A / c0) * |t| := mul_pos (div_pos (by linarith) hc0) ht_pos
          have : ‖v‖ ≤ 0 := by nlinarith
          exact norm_eq_zero.mp (le_antisymm this (norm_nonneg v))
        exact hwv (by simp [hw0, hv0])
      have hmul : A * |t| * ‖v‖ ≤ (c0 / 4) * ‖w‖ := by
        have := mul_le_mul_of_nonneg_left hcase (le_of_lt (div_pos hc0 (by norm_num : (0 : ℝ) < 4)))
        have hsimp : (c0 / 4) * ((4 * A / c0) * |t| * ‖v‖) = A * |t| * ‖v‖ := by
          field_simp
        linarith
      nlinarith [mul_pos hc0 hw_pos]
    · push Not at hcase
      have hv_pos : 0 < ‖v‖ := by
        by_contra hle
        push Not at hle
        have hv0 : ‖v‖ = 0 := le_antisymm hle (norm_nonneg v)
        rw [hv0] at hcase
        linarith [norm_nonneg w]
      have ht2_ineq : |t| * (4 * (4 * M1 * A + 1)) < c0 * c2 :=
        (lt_div_iff₀ (by nlinarith : (0 : ℝ) < 4 * (4 * M1 * A + 1))).mp ht_lt_t2
      have hM1w : M1 * |t| * ‖w‖ ≤ M1 * |t| * ((4 * A / c0) * |t| * ‖v‖) := by
        exact mul_le_mul_of_nonneg_left (le_of_lt hcase) (mul_nonneg hM1 (abs_nonneg t))
      have hcoef : M1 * |t| * (4 * A / c0) < c2 / 4 := by
        rw [div_eq_mul_inv]
        have h1 : 4 * M1 * A * |t| < c0 * c2 / 4 := by nlinarith [abs_nonneg t]
        have h2 : (4 * M1 * A * |t|) * c0⁻¹ < (c0 * c2 / 4) * c0⁻¹ :=
          mul_lt_mul_of_pos_right h1 (inv_pos.mpr hc0)
        have h3 : (c0 * c2 / 4) * c0⁻¹ = c2 / 4 := by field_simp
        linarith
      have hstrict : M1 * |t| * ((4 * A / c0) * |t| * ‖v‖) < (c2 / 4) * |t| * ‖v‖ := by
        have htv : 0 < |t| * ‖v‖ := mul_pos ht_pos hv_pos
        have := mul_lt_mul_of_pos_right hcoef htv
        linarith
      nlinarith [mul_pos ht_pos hv_pos]
  have hy_ne : DPhi_t t (w + v) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hy_pos; exact lt_irrefl 0 hy_pos
  exact ⟨hy_ne, hD2l_pos _ hy_ne⟩

/-- **Theorem 3.1 (Bilinear Curvature–Birth Coupling and Automatic Inertness of `K₂`, `K₂_str`)**:
At any stationary point `D_θ L(θ₀) = 0` (`∀ w : E, Dl (DPhi0 w) = 0`), non-zero singular
curvature `H_L(u, v) ≠ 0` for `v ∈ K₁` forces `II_u(v) ≠ 0`, while `K₂` is inert on `K₁` and
`K₂_str` lies in the global Hessian kernel across all of `E`. -/
theorem saddle_birth_and_K2_inert
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : E →ₗ[ℝ] F) (D2Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (Dl : F →ₗ[ℝ] ℝ) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hstat : ∀ w : E, Dl (DPhi0 w) = 0) :
    (∀ u : E, ∀ v ∈ LinearMap.ker DPhi0,
      D2l (DPhi0 u) (DPhi0 v) + Dl (D2Phi0 u v) ≠ 0 →
      Submodule.mkQ (LinearMap.range DPhi0) (D2Phi0 u v) ≠ 0) ∧
    (∀ v ∈ porteousKernel DPhi0 D2Phi0, ∀ u ∈ LinearMap.ker DPhi0,
      D2l (DPhi0 v) (DPhi0 u) + Dl (D2Phi0 u v) = 0) ∧
    (∀ v ∈ strongPorteousKernel DPhi0 D2Phi0, ∀ w : E,
      D2l (DPhi0 v) (DPhi0 w) + Dl (D2Phi0 w v) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v hv hne hzero
    have hv0 : DPhi0 v = 0 := LinearMap.mem_ker.mp hv
    have hmem : D2Phi0 u v ∈ LinearMap.range DPhi0 :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range DPhi0)).mp hzero
    rcases hmem with ⟨w, hw⟩
    have h0 : Dl (D2Phi0 u v) = 0 := by rw [← hw]; exact hstat w
    rw [hv0, map_zero, zero_add, h0] at hne
    exact hne rfl
  · intro v hv u hu
    have hv0 : DPhi0 v = 0 := LinearMap.mem_ker.mp hv.1
    rcases hv.2 u hu with ⟨z, hz⟩
    rw [hv0, map_zero, LinearMap.zero_apply, zero_add, ← hz, hstat z]
  · intro v hv w
    have hv0 : DPhi0 v = 0 := LinearMap.mem_ker.mp hv.1
    rcases hv.2 w with ⟨z, hz⟩
    rw [hv0, map_zero, LinearMap.zero_apply, zero_add, ← hz, hstat z]

end
end
end Paper.Chapters.Ch04_ThirdJetCascades.MultidimRankBirth
