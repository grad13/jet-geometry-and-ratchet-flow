module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.LogitSpaceCELossBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Pillar 1: Jet Base-Space CE & Simplicity-Bias Finite-Step Closure (limit-purged) -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N C : ℕ}

/-- Adjointness `⟨J_θ v, W⟩_F = ⟨v, J_θ^* W⟩_E` between the linear 1-jet and its adjoint. -/
def IsJetAdjoint (J : E → (E →ₗ[ℝ] LogitSpace N C)) (Jstar : E → (LogitSpace N C →ₗ[ℝ] E)) (θ : E) : Prop :=
  ∀ (v : E) (W : LogitSpace N C), baseInner (J θ v) W = ⟪v, Jstar θ W⟫
/-- Base-space 1-jet pushforward metric `G_jet^(1)(θ)(W) := J_θ (J_θ^* W)`. -/
def jetMetric1 (J : E → (E →ₗ[ℝ] LogitSpace N C)) (Jstar : E → (LogitSpace N C →ₗ[ℝ] E))
    (θ : E) : LogitSpace N C →ₗ[ℝ] LogitSpace N C := (J θ).comp (Jstar θ)
/-- Exact discrete 2-jet pushforward defect `Δ_Φ^(2)(θ; η, v) := Φ(θ + η v) - Φ(θ) - η J_θ v`. -/
def discreteTwoJetDefect (Φ : E → LogitSpace N C) (J : E → (E →ₗ[ℝ] LogitSpace N C))
    (θ : E) (η : ℝ) (v : E) : LogitSpace N C := Φ (θ + η • v) - Φ θ - η • J θ v
/-- Base-space 1-jet quadratic form identity `⟨R, G_jet^(1)(θ) R⟩_F = ‖J_θ^* R‖_E²`. -/
theorem jetMetric1_quad_eq_norm_sq {J : E → (E →ₗ[ℝ] LogitSpace N C)} {Jstar : E → (LogitSpace N C →ₗ[ℝ] E)}
    {θ : E} (hadj : IsJetAdjoint J Jstar θ) (R : LogitSpace N C) :
    baseInner R (jetMetric1 J Jstar θ R) = ‖Jstar θ R‖ ^ 2 := by
  unfold jetMetric1; rw [LinearMap.comp_apply, baseInner_comm, hadj (Jstar θ R) R, real_inner_self_eq_norm_sq]
/-- Redundant fiber quotient property: every `v ∈ ker J_θ` is orthogonal to `J_θ^* R`. -/
theorem jetMetric1_fiber_quotient {J : E → (E →ₗ[ℝ] LogitSpace N C)} {Jstar : E → (LogitSpace N C →ₗ[ℝ] E)}
    {θ : E} (hadj : IsJetAdjoint J Jstar θ) (R : LogitSpace N C) {v : E} (hv : v ∈ LinearMap.ker (J θ)) (w : E) :
    ⟪v, Jstar θ R⟫ = 0 ∧ J θ (w + v) = J θ w := by
  have hv0 : J θ v = 0 := LinearMap.mem_ker.mp hv
  refine ⟨?_, by rw [map_add, hv0, add_zero]⟩; rw [← hadj v R, hv0]; unfold baseInner; simp
/-- One-step base-space CE descent `ℓ(f_{t+1}) - ℓ(f_t) ≤ -(η / 2) ⟨R_t, G_jet^(1)(θ_t) R_t⟩_F`. -/
theorem base_space_one_step_descent (hN : 1 ≤ N) (hC : 2 ≤ C) (Φ : E → LogitSpace N C)
    (J : E → (E →ₗ[ℝ] LogitSpace N C)) (Jstar : E → (LogitSpace N C →ₗ[ℝ] E))
    (y : Fin N → Fin C) (θ : E) {η Λ₁ K₂ : ℝ}
    (hη : 0 < η) (hΛ1 : 0 ≤ Λ₁) (hK2 : 0 ≤ K₂) (hadj : IsJetAdjoint J Jstar θ)
    (hop : ∀ u : E, baseNormSq (J θ u) ≤ Λ₁ * ‖u‖ ^ 2)
    (hstep_lin : η * Λ₁ ≤ (N : ℝ) / 8) (hstep_curv : η * K₂ * Real.sqrt (2 / (N : ℝ)) ≤ 1 / 2)
    (hdef : baseNorm (discreteTwoJetDefect Φ J θ η (-(Jstar θ (baseResidual (logitProb (Φ θ)) y)))) ≤
      (1 / 2) * K₂ * η ^ 2 * ‖-(Jstar θ (baseResidual (logitProb (Φ θ)) y))‖ ^ 2) :
    let R := baseResidual (logitProb (Φ θ)) y; let v := -(Jstar θ R)
    empiricalCELoss (Φ (θ + η • v)) y - empiricalCELoss (Φ θ) y ≤ -(η / 2) * baseInner R (jetMetric1 J Jstar θ R) := by
  dsimp only; have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set f := Φ θ; set R := baseResidual (logitProb f) y; set v := -(Jstar θ R)
  set f_next := Φ (θ + η • v); set Δ₂ := discreteTwoJetDefect Φ J θ η v
  set G_R := jetMetric1 J Jstar θ R; set A := baseInner R G_R
  have hA_eq : A = ‖Jstar θ R‖ ^ 2 := jetMetric1_quad_eq_norm_sq hadj R
  have hv_sq : ‖v‖ ^ 2 = A := by dsimp [v]; rw [norm_neg, hA_eq]
  have hA_nn : 0 ≤ A := by rw [hA_eq]; exact sq_nonneg _
  have hR_sq : baseNormSq R ≤ 2 / (N : ℝ) := baseResidual_normSq_le_two_div hN hC (logitProb f) y
    (fun i c => (logitProb_pos (by omega) f i c).le) (logitProb_sum_one (by omega) f)
  have hGR_sq : baseNormSq G_R ≤ Λ₁ * A := by have h := hop (Jstar θ R); rwa [← hA_eq] at h
  have hA_le : A ≤ Λ₁ * (2 / (N : ℝ)) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg A) (abs_baseInner_le R G_R) 2
    rw [sq_abs, mul_pow, sq_baseNorm, sq_baseNorm] at h1
    have hA2 : A ^ 2 ≤ (Λ₁ * baseNormSq R) * A :=
      h1.trans ((mul_le_mul_of_nonneg_left hGR_sq (baseNormSq_nonneg R)).trans_eq (by ring))
    rw [sq] at hA2
    have hAR : A ≤ Λ₁ * baseNormSq R := by
      rcases eq_or_lt_of_le hA_nn with h0 | hpos
      · rw [← h0]; exact mul_nonneg hΛ1 (baseNormSq_nonneg R)
      · exact le_of_mul_le_mul_right hA2 hpos
    exact hAR.trans (mul_le_mul_of_nonneg_left hR_sq hΛ1)
  have hΔ_eq : f_next - f = (-η) • G_R + Δ₂ := by
    ext i c; dsimp [f_next, f, Δ₂, discreteTwoJetDefect, G_R, jetMetric1, v]
    rw [map_neg]; simp only [Pi.neg_apply]; ring
  have hce := (empirical_ce_quad_descent_upper_0p10 hN (by omega : 1 ≤ C) f f_next y).2
  have hdef_A : baseNorm Δ₂ ≤ (1 / 2) * K₂ * η ^ 2 * A := by rwa [hv_sq] at hdef
  have hRΔ : baseInner R Δ₂ ≤ (1 / 4) * η * A := by
    calc baseInner R Δ₂ ≤ |baseInner R Δ₂| := le_abs_self _
      _ ≤ baseNorm R * baseNorm Δ₂ := abs_baseInner_le R Δ₂
      _ ≤ Real.sqrt (2 / (N : ℝ)) * ((1 / 2) * K₂ * η ^ 2 * A) :=
          mul_le_mul (Real.sqrt_le_sqrt hR_sq) hdef_A (baseNorm_nonneg Δ₂) (Real.sqrt_nonneg _)
      _ = (η * K₂ * Real.sqrt (2 / (N : ℝ))) * ((1 / 2) * (η * A)) := by ring
      _ ≤ (1 / 2) * ((1 / 2) * (η * A)) := mul_le_mul_of_nonneg_right hstep_curv (by positivity)
      _ = (1 / 4) * η * A := by ring
  have hlin_err : baseInner R (f_next - f) ≤ -η * A + (1 / 4) * η * A := by
    rw [hΔ_eq, baseInner_add_right, baseInner_smul_right]
    change -η * A + baseInner R Δ₂ ≤ -η * A + (1 / 4) * η * A
    linarith [hRΔ]
  have hquad_split : baseNormSq (f_next - f) ≤ (5 / 4) * η ^ 2 * baseNormSq G_R + 5 * baseNormSq Δ₂ := by
    rw [hΔ_eq]; unfold baseNormSq
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ =>
      show (((-η) • G_R + Δ₂) i c) ^ 2 ≤ (5 / 4) * η ^ 2 * (G_R i c) ^ 2 + 5 * (Δ₂ i c) ^ 2 by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [sq_nonneg ((1 / 2 : ℝ) * (η * G_R i c) + 2 * Δ₂ i c)]).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hΔ2_sq : baseNormSq Δ₂ ≤ ((1 / 2) * K₂ * η ^ 2 * A) ^ 2 := by
    rw [← sq_baseNorm]; exact pow_le_pow_left₀ (baseNorm_nonneg Δ₂) hdef_A 2
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ η * K₂ * Real.sqrt (2 / (N : ℝ))) hstep_curv 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 / (N : ℝ))] at hsq
  have hΔ2_ub : 5 * baseNormSq Δ₂ ≤ (5 / 16) * η ^ 2 * (Λ₁ * A) := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA_le (show 0 ≤ (5 / 4) * K₂ ^ 2 * η ^ 4 by positivity)) hA_nn
    have h2 := mul_le_mul_of_nonneg_right (by linarith : η ^ 2 * K₂ ^ 2 * (2 / (N : ℝ)) ≤ 1 / 4)
      (show 0 ≤ (5 / 4) * η ^ 2 * (Λ₁ * A) by positivity)
    linarith [show 5 * (((1 / 2) * K₂ * η ^ 2 * A) ^ 2) = (5 / 4) * K₂ ^ 2 * η ^ 4 * A * A by ring,
      show (5 / 4) * K₂ ^ 2 * η ^ 4 * (Λ₁ * (2 / (N : ℝ))) * A =
        (η ^ 2 * K₂ ^ 2 * (2 / (N : ℝ))) * ((5 / 4) * η ^ 2 * (Λ₁ * A)) by ring]
  have htot_sq : baseNormSq (f_next - f) ≤ (25 / 16) * η ^ 2 * (Λ₁ * A) := by
    linarith [mul_le_mul_of_nonneg_left hGR_sq (show 0 ≤ (5 / 4) * η ^ 2 by positivity)]
  have hηΛ : (η * Λ₁) / (N : ℝ) ≤ 1 / 8 := (div_le_iff₀ hN_pos).mpr (by linarith)
  have hq := mul_le_mul_of_nonneg_left htot_sq (show 0 ≤ 1 / (N : ℝ) by positivity)
  have hq2 := mul_le_mul_of_nonneg_right hηΛ (show 0 ≤ (25 / 16) * (η * A) by positivity)
  calc empiricalCELoss f_next y - empiricalCELoss f y
      ≤ baseInner R (f_next - f) + (1 / (N : ℝ)) * baseNormSq (f_next - f) := hce
    _ ≤ (-η * A + (1 / 4) * η * A) + (1 / 8) * ((25 / 16) * (η * A)) := add_le_add hlin_err (hq.trans (by
        rw [show (1 / (N : ℝ)) * ((25 / 16) * η ^ 2 * (Λ₁ * A)) =
          ((η * Λ₁) / (N : ℝ)) * ((25 / 16) * (η * A)) by ring]
        exact hq2))
    _ = (-71 / 128) * (η * A) := by ring
    _ ≤ (-1 / 2) * (η * A) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hη.le hA_nn)
    _ = -(η / 2) * A := by ring
/-- Singular-fiber 2-jet Metric Birth (`0 ≤ K₃`, division-free so exact quadratic `K₃ = 0` is included):
stepping `0 < |s|` with `K₃ * ‖R₀‖_F * |s| ≤ β / 2` off `J_{θ₀}^* R₀ = 0` births strictly positive
base metric `⟨R₀, G_jet^(1)(θ₀ + s u) R₀⟩_F ≥ (s² / 4) β² > 0`. -/
theorem singular_fiber_two_jet_metric_birth
    (J : E → (E →ₗ[ℝ] LogitSpace N C)) (Jstar : E → (LogitSpace N C →ₗ[ℝ] E))
    (θ₀ u v : E) (R₀ II_u_v R3_s : LogitSpace N C) {s β K₃ : ℝ}
    (hadj₀ : IsJetAdjoint J Jstar θ₀) (hadj_s : IsJetAdjoint J Jstar (θ₀ + s • u))
    (hR₀_ker : Jstar θ₀ R₀ = 0) (hv_ker : v ∈ LinearMap.ker (J θ₀)) (hv_unit : ‖v‖ = 1)
    (hjet : J (θ₀ + s • u) v - J θ₀ v = s • II_u_v + (s ^ 2) • R3_s)
    (hβ : 0 < β) (hII : β ≤ |baseInner R₀ II_u_v|) (hR3 : baseNorm R3_s ≤ K₃)
    (hs_pos : 0 < |s|) (hs_mul : K₃ * baseNorm R₀ * |s| ≤ β / 2) :
    baseInner R₀ (jetMetric1 J Jstar θ₀ R₀) = 0 ∧
      0 < (s ^ 2 / 4) * β ^ 2 ∧ (s ^ 2 / 4) * β ^ 2 ≤ baseInner R₀ (jetMetric1 J Jstar (θ₀ + s • u) R₀) := by
  have hzero₀ : baseInner R₀ (jetMetric1 J Jstar θ₀ R₀) = 0 := by
    rw [jetMetric1_quad_eq_norm_sq hadj₀ R₀, hR₀_ker, norm_zero, sq, zero_mul]
  have hJs_v : J (θ₀ + s • u) v = s • II_u_v + (s ^ 2) • R3_s := by
    have h := hjet; rw [LinearMap.mem_ker.mp hv_ker, sub_zero] at h; exact h
  have hpair_eq : baseInner R₀ (J (θ₀ + s • u) v) = s * baseInner R₀ II_u_v + s ^ 2 * baseInner R₀ R3_s := by
    rw [hJs_v, baseInner_add_right, baseInner_smul_right, baseInner_smul_right]
  have hrem : |s ^ 2 * baseInner R₀ R3_s| ≤ |s| * (β / 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s), ← sq_abs]
    have h1 := mul_le_mul_of_nonneg_left
      ((abs_baseInner_le R₀ R3_s).trans (mul_le_mul_of_nonneg_left hR3 (baseNorm_nonneg R₀))) (sq_nonneg |s|)
    exact h1.trans ((by ring : |s| ^ 2 * (baseNorm R₀ * K₃) = |s| * (K₃ * baseNorm R₀ * |s|)).le.trans
      (mul_le_mul_of_nonneg_left hs_mul hs_pos.le))
  have htri := abs_add_le (baseInner R₀ (J (θ₀ + s • u) v)) (-(s ^ 2 * baseInner R₀ R3_s))
  rw [show baseInner R₀ (J (θ₀ + s • u) v) + -(s ^ 2 * baseInner R₀ R3_s) =
    s * baseInner R₀ II_u_v by linarith [hpair_eq], abs_mul, abs_neg] at htri
  have hnorm_lb : (|s| / 2) * β ≤ ‖Jstar (θ₀ + s • u) R₀‖ := by
    refine (show (|s| / 2) * β ≤ |baseInner R₀ (J (θ₀ + s • u) v)| by
      linarith [mul_le_mul_of_nonneg_left hII hs_pos.le]).trans ?_
    rw [baseInner_comm, hadj_s v R₀]; exact (abs_real_inner_le_norm v _).trans_eq (by rw [hv_unit, one_mul])
  rw [jetMetric1_quad_eq_norm_sq hadj_s R₀]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (|s| / 2) * β) hnorm_lb 2
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hs_pos)
  exact ⟨hzero₀, by positivity,
    by linarith [show ((|s| / 2) * β) ^ 2 = (s ^ 2 / 4) * β ^ 2 by rw [mul_pow, div_pow, sq_abs]; ring]⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
end
