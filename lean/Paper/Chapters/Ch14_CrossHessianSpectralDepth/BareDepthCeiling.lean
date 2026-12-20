module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_HingePrimitives
public import Paper.Library.HarmonicLaplacian.Uncertainty.RedundantEnergyCore
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# `Paper.Chapters.Ch14_CrossHessianSpectralDepth.BareDepthCeiling`

Chapter 14 (`\label{thm:hinge-depth-ceiling}`):
Laplacian Distortion Depth Ceiling `L_max` and CNN-vs.-MLP Separation.
-/

namespace Paper.Chapters.Ch14_CrossHessianSpectralDepth.BareDepthCeiling

open scoped BigOperators
open Paper.Definition.ModelAxioms.M1_HingePrimitives
open Paper.Library.HarmonicLaplacian.Uncertainty.RedundantEnergyCore

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 15.1 (Laplacian Distortion Accumulation, Finite Depth Ceiling & CNN/ResNet Separation)**:
1. *1-layer edge-energy transport*: under any 1-Lipschitz layer map `h'` with `‖h' i - h' j‖ ≤ Λ * d i j`
(`Λ ≥ 0`, `W i j ≥ 0`), `dirichletEnergy W h' ≤ Λ ^ 2 * geomEnergy W d`.
2. *Finite depth ceiling*: if `ρ : ℕ → ℝ` satisfies `0 < ρ 0`, `ρ L ≤ ρ_crit`, and
   `α_min * ρ t ≤ ρ (t + 1)` for all `t < L` (`1 < α_min`), then `L ≤ depthCeiling (ρ 0) ρ_crit α_min`.
3. *CNN vs. MLP depth-ceiling ratio*: for `0 < ρ_0 < ρ_crit` and `1 < α_CNN < α_MLP`,
   `depthCeiling ρ_0 ρ_crit α_CNN / depthCeiling ρ_0 ρ_crit α_MLP = Real.log α_MLP / Real.log α_CNN`
   and `depthCeiling ρ_0 ρ_crit α_MLP < depthCeiling ρ_0 ρ_crit α_CNN`.
4. *Residual bypass*: for `1 ≤ L` and any `β : ℕ → ℝ` with `0 ≤ β V` (`V < L`) and
   `∑ V ∈ Finset.range L, β V ≤ C`,
   `(∏ V ∈ Finset.range L, (1 + β V)) ^ 2 ≤ (1 + C / (L : ℝ)) ^ (2 * L)` via AM–GM. -/
theorem laplacian_distortion_ceiling_and_cnn_mlp_separation :
    (∀ {n : ℕ} {E : Type*} [NormedAddCommGroup E]
        (W : Fin n → Fin n → ℝ) (_hW : ∀ i j, 0 ≤ W i j)
        (d : Fin n → Fin n → ℝ) (h' : Fin n → E) {Λ : ℝ} (_hΛ : 0 ≤ Λ)
        (_hLip : ∀ i j, ‖h' i - h' j‖ ≤ Λ * d i j),
        dirichletEnergy W h' ≤ Λ ^ 2 * geomEnergy W d) ∧
    (∀ {L : ℕ} {ρ : ℕ → ℝ} {ρ_crit α_min : ℝ},
        0 < ρ 0 → ρ L ≤ ρ_crit → 1 < α_min →
        (∀ t < L, α_min * ρ t ≤ ρ (t + 1)) →
        (L : ℝ) ≤ depthCeiling (ρ 0) ρ_crit α_min) ∧
    (∀ {ρ_0 ρ_crit α_CNN α_MLP : ℝ},
        0 < ρ_0 → ρ_0 < ρ_crit → 1 < α_CNN → α_CNN < α_MLP →
        depthCeiling ρ_0 ρ_crit α_CNN / depthCeiling ρ_0 ρ_crit α_MLP =
          Real.log α_MLP / Real.log α_CNN ∧
        depthCeiling ρ_0 ρ_crit α_MLP < depthCeiling ρ_0 ρ_crit α_CNN) ∧
    (∀ {L : ℕ} (_hL : 1 ≤ L) (β : ℕ → ℝ) {C : ℝ},
        (∀ V, V < L → 0 ≤ β V) → (∑ V ∈ Finset.range L, β V) ≤ C →
        (∏ V ∈ Finset.range L, (1 + β V)) ^ 2 ≤ (1 + C / (L : ℝ)) ^ (2 * L)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n E _ W hW d h' Λ hΛ hLip
    dsimp [dirichletEnergy, geomEnergy]
    rw [← mul_assoc, mul_comm (Λ ^ 2) (1 / 2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsq : ‖h' i - h' j‖ ^ 2 ≤ (Λ * d i j) ^ 2 := by
      have h1 : ‖h' i - h' j‖ ≤ Λ * d i j := hLip i j
      have h0 : 0 ≤ ‖h' i - h' j‖ := norm_nonneg _
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq (hW i j)
    calc W i j * ‖h' i - h' j‖ ^ 2
        ≤ W i j * (Λ * d i j) ^ 2 := hmul
      _ = Λ ^ 2 * (W i j * (d i j) ^ 2) := by ring
  · intro L ρ ρ_crit α_min hρ0 hρL hα hstep
    have hpow : ∀ k ≤ L, α_min ^ k * ρ 0 ≤ ρ k := by
      intro k hk
      induction k with
      | zero => simp
      | succ m ih =>
        have hih := ih (Nat.le_of_succ_le hk)
        have hm := hstep m (Nat.lt_of_succ_le hk)
        have hα0 : 0 ≤ α_min := by linarith
        calc α_min ^ (m + 1) * ρ 0
            = α_min * (α_min ^ m * ρ 0) := by ring
          _ ≤ α_min * ρ m := mul_le_mul_of_nonneg_left hih hα0
          _ ≤ ρ (m + 1) := hm
    have hpowL := hpow L le_rfl
    have hratio : α_min ^ L ≤ ρ_crit / ρ 0 := by
      rw [le_div_iff₀ hρ0]
      exact le_trans hpowL hρL
    have hα_pos : 0 < α_min := by linarith
    have hlogα_pos : 0 < Real.log α_min := Real.log_pos hα
    have hlog_le : Real.log (α_min ^ L) ≤ Real.log (ρ_crit / ρ 0) :=
      Real.log_le_log (pow_pos hα_pos L) hratio
    rw [Real.log_pow] at hlog_le
    dsimp [depthCeiling]
    exact (le_div_iff₀ hlogα_pos).mpr hlog_le
  · intro ρ_0 ρ_crit α_CNN α_MLP hρ0 hlt hαC hαCM
    have hratio_gt : 1 < ρ_crit / ρ_0 := (one_lt_div hρ0).mpr hlt
    have hlog_num : 0 < Real.log (ρ_crit / ρ_0) := Real.log_pos hratio_gt
    have hlogC : 0 < Real.log α_CNN := Real.log_pos hαC
    have hlogM : 0 < Real.log α_MLP := Real.log_pos (lt_trans hαC hαCM)
    have hlog_lt : Real.log α_CNN < Real.log α_MLP :=
      Real.log_lt_log (by linarith) hαCM
    dsimp [depthCeiling]
    constructor
    · field_simp
    · exact div_lt_div_of_pos_left hlog_num hlogC hlog_lt
  · intro L hL β C hβ hsum
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hL)
    have hnn : ∀ V ∈ Finset.range L, 0 ≤ 1 + β V := fun V hV => by
      linarith [hβ V (Finset.mem_range.mp hV)]
    have hw_nn : ∀ _V ∈ Finset.range L, 0 ≤ (L : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hL_pos.le
    have hw_sum : ∑ _V ∈ Finset.range L, (L : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hL_pos.ne']
    have hamgm := Real.geom_mean_le_arith_mean_weighted
      (Finset.range L) (fun _ => (L : ℝ)⁻¹) (fun V => 1 + β V) hw_nn hw_sum hnn
    have hprod_nn : 0 ≤ ∏ V ∈ Finset.range L, (1 + β V) := Finset.prod_nonneg hnn
    have hlhs : ∏ V ∈ Finset.range L, (1 + β V) ^ (L : ℝ)⁻¹ =
        (∏ V ∈ Finset.range L, (1 + β V)) ^ (L : ℝ)⁻¹ := by
      rw [Real.finsetProd_rpow _ _ hnn]
    have hrhs : ∑ V ∈ Finset.range L, (L : ℝ)⁻¹ * (1 + β V) =
        1 + (∑ V ∈ Finset.range L, β V) / (L : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, mul_add, inv_mul_cancel₀ hL_pos.ne', inv_mul_eq_div]
    rw [hlhs, hrhs] at hamgm
    have harith_le : 1 + (∑ V ∈ Finset.range L, β V) / (L : ℝ) ≤ 1 + C / (L : ℝ) := by
      have hdiv : (∑ V ∈ Finset.range L, β V) / (L : ℝ) ≤ C / (L : ℝ) :=
        div_le_div_of_nonneg_right hsum hL_pos.le
      linarith
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) (hamgm.trans harith_le) L
    have hcancel : ((∏ V ∈ Finset.range L, (1 + β V)) ^ (L : ℝ)⁻¹) ^ L =
        ∏ V ∈ Finset.range L, (1 + β V) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn,
        inv_mul_cancel₀ hL_pos.ne', Real.rpow_one]
    rw [hcancel] at hpow
    calc (∏ V ∈ Finset.range L, (1 + β V)) ^ 2
        ≤ ((1 + C / (L : ℝ)) ^ L) ^ 2 := pow_le_pow_left₀ hprod_nn hpow 2
      _ = (1 + C / (L : ℝ)) ^ (2 * L) := by rw [← pow_mul, mul_comm L 2]


end
end
end Paper.Chapters.Ch14_CrossHessianSpectralDepth.BareDepthCeiling
