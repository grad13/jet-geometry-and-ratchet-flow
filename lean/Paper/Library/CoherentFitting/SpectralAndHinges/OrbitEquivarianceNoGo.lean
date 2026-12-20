module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_HingePrimitives
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic

/-!
# Paper.Library.CoherentFitting.SpectralAndHinges.OrbitEquivarianceNoGo — Disjoint-Partition & Equivariance Primitives

Reusable library lemmas supporting Monograph Chapter 12 (`OrbitEquivarianceNoGo`):
1. `weightedMean_norm_sq_orth`, `weightedVar_eq_sum_sq_sub_mean_sq`, `weightedVar_orth_identity`:
   Exact orthogonal-leaf weighted variance decomposition `weightedVar p g = ∑ k, p k (1 - p k) ‖g k‖²`.
2. `fderiv_equivariant_of_linear_equiv`:
   Chain-rule derivation of Fréchet-derivative equivariance `D_gx (g v) = π (D_x v)`.
3. `geomEnergy_le_of_entry_le`:
   Quotient-tube geometric edge energy compression `geomEnergy W d_quot ≤ (ε² / 2) ∑ W`.
-/

namespace Paper.Library.CoherentFitting.SpectralAndHinges.OrbitEquivarianceNoGo

open Paper.Definition.ModelAxioms.M1_HingePrimitives

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Squared norm of a weighted mean of pairwise orthogonal vectors equals `∑ k, (p k)² ‖g k‖²`. -/
lemma weightedMean_norm_sq_orth {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin m → ℝ) (g : Fin m → E)
    (horth : ∀ i j : Fin m, i ≠ j → @inner ℝ E _ (g i) (g j) = 0) :
    ‖weightedMean p g‖ ^ 2 = ∑ k : Fin m, (p k) ^ 2 * ‖g k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change @inner ℝ E _ (∑ i, p i • g i) (∑ j, p j • g j) = _
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, horth i j (Ne.symm hji), mul_zero, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Parallel-axis identity for `weightedVar`: `weightedVar p g = ∑ k, p k ‖g k‖² - ‖weightedMean p g‖²`. -/
lemma weightedVar_eq_sum_sq_sub_mean_sq {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : Fin m → ℝ) (g : Fin m → E) (hp_sum : ∑ k : Fin m, p k = 1) :
    weightedVar p g = (∑ k : Fin m, p k * ‖g k‖ ^ 2) - ‖weightedMean p g‖ ^ 2 := by
  set μ : E := weightedMean p g
  unfold weightedVar
  change ∑ k : Fin m, p k * ‖g k - μ‖ ^ 2 = _
  have hterm : ∀ k : Fin m,
      p k * ‖g k - μ‖ ^ 2 =
        p k * ‖g k‖ ^ 2 - 2 * @inner ℝ E _ (p k • g k) μ + p k * ‖μ‖ ^ 2 := by
    intro k
    rw [norm_sub_sq_real, real_inner_smul_left]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← sum_inner, ← Finset.sum_mul, hp_sum, one_mul]
  have hinner_μ : @inner ℝ E _ (∑ k : Fin m, p k • g k) μ = ‖μ‖ ^ 2 :=
    real_inner_self_eq_norm_sq μ
  linarith

/-- Exact orthogonal-leaf weighted variance identity `weightedVar p g = ∑ k, p k (1 - p k) ‖g k‖²`. -/
lemma weightedVar_orth_identity {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin m → ℝ) (g : Fin m → E) (hp_sum : ∑ k : Fin m, p k = 1)
    (horth : ∀ i j : Fin m, i ≠ j → @inner ℝ E _ (g i) (g j) = 0) :
    weightedVar p g = ∑ k : Fin m, p k * (1 - p k) * ‖g k‖ ^ 2 := by
  rw [weightedVar_eq_sum_sq_sub_mean_sq p g hp_sum, weightedMean_norm_sq_orth p g horth,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Chain-rule derivation of Fréchet-derivative equivariance under continuous linear equivalences. -/
lemma fderiv_equivariant_of_linear_equiv
    {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : X → F) (x : X) (D_x D_gx : X →L[ℝ] F)
    (g : X ≃L[ℝ] X) (π : F ≃L[ℝ] F)
    (heq : ∀ z, Φ (g z) = π (Φ z))
    (hDx : HasFDerivAt Φ D_x x) (hDgx : HasFDerivAt Φ D_gx (g x)) :
    ∀ v : X, D_gx (g v) = π (D_x v) := by
  intro v
  have hL : HasFDerivAt (fun z => Φ (g z)) (D_gx.comp g.toContinuousLinearMap) x :=
    hDgx.comp x g.toContinuousLinearMap.hasFDerivAt
  have hR : HasFDerivAt (fun z => π (Φ z)) (π.toContinuousLinearMap.comp D_x) x :=
    π.toContinuousLinearMap.hasFDerivAt.comp x hDx
  have hfun : (fun z => Φ (g z)) = (fun z => π (Φ z)) := funext heq
  rw [hfun] at hL
  have heq_fderiv := hL.unique hR
  exact congrArg (fun L => L v) heq_fderiv

/-- Uniform pairwise edge-distance cap `d_quot i j ≤ ε` compresses `geomEnergy W d_quot`. -/
lemma geomEnergy_le_of_entry_le {n : ℕ} (W d_quot : Fin n → Fin n → ℝ) {ε : ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hd : ∀ i j, 0 ≤ d_quot i j) (hle : ∀ i j, d_quot i j ≤ ε) :
    geomEnergy W d_quot ≤ (ε ^ 2 / 2) * ∑ i : Fin n, ∑ j : Fin n, W i j := by
  unfold geomEnergy
  have hsum : ∑ i : Fin n, ∑ j : Fin n, W i j * (d_quot i j) ^ 2 ≤
      ε ^ 2 * ∑ i : Fin n, ∑ j : Fin n, W i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsq : (d_quot i j) ^ 2 ≤ ε ^ 2 := by nlinarith [hd i j, hle i j]
    have hmul := mul_le_mul_of_nonneg_left hsq (hW i j)
    linarith [show ε ^ 2 * W i j = W i j * ε ^ 2 by ring]
  linarith

end
end
end Paper.Library.CoherentFitting.SpectralAndHinges.OrbitEquivarianceNoGo
