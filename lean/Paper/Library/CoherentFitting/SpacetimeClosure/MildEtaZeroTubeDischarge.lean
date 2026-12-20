module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Basic
public import Paper.Library.Common.LinearAlgebra
public import Mathlib.Tactic

/-!
# Mild-`η` Trap Non-Reachability & Batch Holonomy (limit-purged)

Standalone pure-Mathlib (`v4.35.0`), limit-purged (limit-purged) formalization of Theorem M1
and Theorem M2(3).
-/

@[expose] public section

namespace Paper.Library.CoherentFitting.SpacetimeClosure.MildEtaZeroTubeDischarge

set_option autoImplicit false

open Matrix
open scoped BigOperators

noncomputable section
/-! ## Section 1 — Theorem M1: Mild-`η` Secant Injectivity & Invariant-Subspace Avoidance -/

/-- One finite-step gradient / mini-batch descent map `θ ↦ θ - η g(θ)` on `Fin P → ℝ`. -/
def step {P : ℕ} (η : ℝ) (g : (Fin P → ℝ) → (Fin P → ℝ)) (θ : Fin P → ℝ) : Fin P → ℝ :=
  fun p => θ p - η * g θ p

/-- Transverse residual `(I - projA) x` orthogonal to an invariant subspace `𝒜 = {x | Π_perp x = 0}`. -/
def orthComp {P : ℕ} (projA : (Fin P → ℝ) →ₗ[ℝ] (Fin P → ℝ)) (x : Fin P → ℝ) : Fin P → ℝ :=
  fun p => x p - projA x p

export Paper.Library.Common.LinearAlgebra (rev_triangle_sq_sum)

/-- Non-expansiveness `‖Π_perp v‖² ≤ ‖v‖²` of the residual of any symmetric idempotent projector. -/
lemma orthComp_normSq_le {P : ℕ} (projA : (Fin P → ℝ) →ₗ[ℝ] (Fin P → ℝ))
    (hP_idem : ∀ x, projA (projA x) = projA x)
    (hP_sym : ∀ x y, ∑ p : Fin P, projA x p * y p = ∑ p : Fin P, x p * projA y p)
    (v : Fin P → ℝ) :
    ∑ p : Fin P, (orthComp projA v p) ^ 2 ≤ ∑ p : Fin P, (v p) ^ 2 := by
  have hzero_proj : projA (orthComp projA v) = 0 := by
    change projA (v - projA v) = 0
    rw [map_sub, hP_idem, sub_self]
  have horth : ∑ p : Fin P, projA v p * orthComp projA v p = 0 := by
    rw [hP_sym v (orthComp projA v), hzero_proj]
    simp
  have hpyth : ∑ p : Fin P, (v p) ^ 2 =
      (∑ p : Fin P, (projA v p) ^ 2) + ∑ p : Fin P, (orthComp projA v p) ^ 2 := by
    have hpt : ∀ p : Fin P, (v p) ^ 2 =
        (projA v p) ^ 2 + (orthComp projA v p) ^ 2 + 2 * (projA v p * orthComp projA v p) := fun p => by
      dsimp [orthComp]
      ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, horth]
    ring
  have hnn : 0 ≤ ∑ p : Fin P, (projA v p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **Theorem M1(2) (limit-purged Surjectivity-Free Quantitative Avoidance of Invariant Trap Subspaces)**:
For any symmetric idempotent projector `projA` onto an invariant trap subspace
`𝒜 = {θ | orthComp projA θ = 0}` (dead-neuron `A(S)`, Kronecker `Fix(S_π)`, signed `Fix(Σ)`),
mild-`η` mini-batch trajectories preserve `(1 - η L_lip)^(2t) ‖Π_perp θ_0‖² ≤ ‖Π_perp θ_t‖²`
with zero surjectivity premise and never reach `𝒜` when initialized outside `𝒜`. -/
theorem mild_eta_invariant_subspace_distance_floor {P : ℕ}
    (projA : (Fin P → ℝ) →ₗ[ℝ] (Fin P → ℝ))
    (hP_idem : ∀ x, projA (projA x) = projA x)
    (hP_sym : ∀ x y, ∑ p : Fin P, projA x p * y p = ∑ p : Fin P, x p * projA y p)
    (g : ℕ → (Fin P → ℝ) → (Fin P → ℝ)) (θ : ℕ → Fin P → ℝ) {η L_lip : ℝ} {T : ℕ}
    (hη : 0 ≤ η) (hL : 0 ≤ L_lip) (hηL : η * L_lip < 1)
    (hinv : ∀ t < T, orthComp projA (g t (projA (θ t))) = 0)
    (hlip : ∀ t < T,
      ∑ p : Fin P, (g t (θ t) p - g t (projA (θ t)) p) ^ 2 ≤
        L_lip ^ 2 * ∑ p : Fin P, (orthComp projA (θ t) p) ^ 2)
    (hstep : ∀ t < T, θ (t + 1) = step η (g t) (θ t)) :
    (∀ t ≤ T,
      (1 - η * L_lip) ^ (2 * t) * ∑ p : Fin P, (orthComp projA (θ 0) p) ^ 2 ≤
        ∑ p : Fin P, (orthComp projA (θ t) p) ^ 2) ∧
    ((∃ p : Fin P, orthComp projA (θ 0) p ≠ 0) →
      ∀ t ≤ T, ∃ p : Fin P, orthComp projA (θ t) p ≠ 0) := by
  have hfloor : ∀ t ≤ T,
      (1 - η * L_lip) ^ (2 * t) * ∑ p : Fin P, (orthComp projA (θ 0) p) ^ 2 ≤
        ∑ p : Fin P, (orthComp projA (θ t) p) ^ 2 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ t ih =>
      intro ht1
      have ht : t < T := Nat.lt_of_succ_le ht1
      let diff : Fin P → ℝ := g t (θ t) - g t (projA (θ t))
      have hperp_step : ∀ p : Fin P,
          orthComp projA (θ (t + 1)) p = orthComp projA (θ t) p - η * orthComp projA diff p := by
        intro p
        have hlin : θ (t + 1) = θ t - η • g t (θ t) := by
          ext q
          simp [hstep t ht, step]
        have hmap : projA (θ (t + 1)) = projA (θ t) - η • projA (g t (θ t)) := by
          rw [hlin, map_sub, map_smul]
        have hinv_p : g t (projA (θ t)) p - projA (g t (projA (θ t))) p = 0 :=
          congrFun (hinv t ht) p
        have hdiff_map : projA diff p = projA (g t (θ t)) p - projA (g t (projA (θ t))) p := by
          dsimp [diff]
          rw [map_sub]
          rfl
        have hθp : θ (t + 1) p = θ t p - η * g t (θ t) p := congrFun (hstep t ht) p
        have hPAp : projA (θ (t + 1)) p = projA (θ t) p - η * projA (g t (θ t)) p := by
          simpa using congrFun hmap p
        have hdiff_p : diff p = g t (θ t) p - g t (projA (θ t)) p := rfl
        have hinv_eq : projA (g t (projA (θ t))) p = g t (projA (θ t)) p :=
          (sub_eq_zero.mp hinv_p).symm
        dsimp only [orthComp]
        rw [hθp, hPAp, hdiff_p, hdiff_map, hinv_eq]
        ring
      have hb_le : ∑ p : Fin P, (η * orthComp projA diff p) ^ 2 ≤
          (η * L_lip) ^ 2 * ∑ p : Fin P, (orthComp projA (θ t) p) ^ 2 := by
        have hproj := orthComp_normSq_le projA hP_idem hP_sym diff
        have hcomb := hproj.trans (hlip t ht)
        have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg η)
        refine (Eq.le ?_).trans (hmul.trans_eq (by ring))
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hone : (1 - η * L_lip) ^ 2 * ∑ p : Fin P, (orthComp projA (θ t) p) ^ 2 ≤
          ∑ p : Fin P, (orthComp projA (θ (t + 1)) p) ^ 2 :=
        (rev_triangle_sq_sum (orthComp projA (θ t)) (fun p => η * orthComp projA diff p)
          (mul_nonneg hη hL) hηL.le hb_le).trans_eq
            (Finset.sum_congr rfl fun p _ => by rw [← hperp_step p])
      calc (1 - η * L_lip) ^ (2 * (t + 1)) * ∑ p : Fin P, (orthComp projA (θ 0) p) ^ 2
          = (1 - η * L_lip) ^ 2 *
              ((1 - η * L_lip) ^ (2 * t) * ∑ p : Fin P, (orthComp projA (θ 0) p) ^ 2) := by
              rw [Nat.mul_add, Nat.mul_one, pow_add]
              ring
        _ ≤ (1 - η * L_lip) ^ 2 * ∑ p : Fin P, (orthComp projA (θ t) p) ^ 2 :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt ht)) (sq_nonneg _)
        _ ≤ ∑ p : Fin P, (orthComp projA (θ (t + 1)) p) ^ 2 := hone
  refine ⟨hfloor, fun ⟨p₀, hp₀⟩ t ht => ?_⟩
  have h0_pos : 0 < ∑ p : Fin P, (orthComp projA (θ 0) p) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hp₀)
      (Finset.single_le_sum (fun q _ => sq_nonneg (orthComp projA (θ 0) q)) (Finset.mem_univ p₀))
  have ht_pos : 0 < ∑ p : Fin P, (orthComp projA (θ t) p) ^ 2 :=
    lt_of_lt_of_le (mul_pos (pow_pos (by linarith) (2 * t)) h0_pos) (hfloor t ht)
  by_contra hnone
  push Not at hnone
  have hzero : ∑ p : Fin P, (orthComp projA (θ t) p) ^ 2 = 0 :=
    Finset.sum_eq_zero fun p _ => by simp [hnone p]
  linarith

/-- Affine linearized mini-batch step `θ ↦ θ - η (M θ + b)` on `Fin P → ℝ`. -/
def linearBatchStep {P : ℕ} (η : ℝ) (M : Matrix (Fin P) (Fin P) ℝ) (b θ : Fin P → ℝ) :
    Fin P → ℝ :=
  fun p => θ p - η * ((M.mulVec θ) p + b p)

/-- **Theorem M2(3) (limit-purged Exact Finite-`η` Two-Batch Linear Holonomy Commutator)**:
`step_B2(step_B1 θ) - step_B1(step_B2 θ) = η² ((M2 * M1 - M1 * M2) θ + M2 b1 - M1 b2)`. -/
theorem finite_step_linear_holonomy_commutator {P : ℕ}
    (M1 M2 : Matrix (Fin P) (Fin P) ℝ) (b1 b2 : Fin P → ℝ) (η : ℝ) (θ : Fin P → ℝ) :
    linearBatchStep η M2 b2 (linearBatchStep η M1 b1 θ) -
      linearBatchStep η M1 b1 (linearBatchStep η M2 b2 θ) =
      fun p => η ^ 2 * (((M2 * M1 - M1 * M2).mulVec θ) p +
        (M2.mulVec b1) p - (M1.mulVec b2) p) := by
  have hexpand : ∀ (A B : Matrix (Fin P) (Fin P) ℝ) (u v : Fin P → ℝ),
      A.mulVec (linearBatchStep η B u θ) =
        A.mulVec θ - η • ((A * B).mulVec θ + A.mulVec u) := by
    intro A B u _
    have hstep_vec : linearBatchStep η B u θ = θ - η • (B.mulVec θ + u) := by
      ext q
      simp [linearBatchStep]
      ring
    rw [hstep_vec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  ext p
  have h21 := congrFun (hexpand M2 M1 b1 b2) p
  have h12 := congrFun (hexpand M1 M2 b2 b1) p
  have hcomm : ((M2 * M1 - M1 * M2).mulVec θ) p =
      ((M2 * M1).mulVec θ) p - ((M1 * M2).mulVec θ) p := by
    rw [Matrix.sub_mulVec]
    rfl
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h21 h12
  change linearBatchStep η M2 b2 (linearBatchStep η M1 b1 θ) p -
    linearBatchStep η M1 b1 (linearBatchStep η M2 b2 θ) p = _
  dsimp [linearBatchStep]
  rw [h21, h12, hcomm]
  ring

/-- Concrete `2×2` witness proving finite-`η` batch order generates nonzero holonomy (`= η² > 0`
for all `η ≠ 0`) that vanishes quadratically (`≤ η² < ε` whenever `|η| < √ε`, `0` at `η = 0`). -/
theorem finite_step_linear_holonomy_two_by_two_witness :
    ∃ (M1 M2 : Matrix (Fin 2) (Fin 2) ℝ) (b1 b2 θ : Fin 2 → ℝ),
      (∀ η : ℝ, η ≠ 0 →
        (linearBatchStep η M2 b2 (linearBatchStep η M1 b1 θ) -
          linearBatchStep η M1 b1 (linearBatchStep η M2 b2 θ)) 1 ≠ 0) ∧
      (linearBatchStep 0 M2 b2 (linearBatchStep 0 M1 b1 θ) -
        linearBatchStep 0 M1 b1 (linearBatchStep 0 M2 b2 θ) = 0) ∧
      (∀ {ε η : ℝ}, 0 < ε → |η| < Real.sqrt ε → ∀ p : Fin 2,
        |(linearBatchStep η M2 b2 (linearBatchStep η M1 b1 θ) -
          linearBatchStep η M1 b1 (linearBatchStep η M2 b2 θ)) p| < ε) := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 1, 0], ![0, 0], ![0, 0], ![1, 0], ?_, ?_, ?_⟩
  · intro η hη
    rw [finite_step_linear_holonomy_commutator]
    dsimp only
    have hval : (((!![(0 : ℝ), 1; 1, 0] * !![1, 0; 0, 0] -
        !![1, 0; 0, 0] * !![0, 1; 1, 0]).mulVec ![1, 0]) 1 +
        ((!![(0 : ℝ), 1; 1, 0]).mulVec ![0, 0]) 1 -
        ((!![(1 : ℝ), 0; 0, 0]).mulVec ![0, 0]) 1) = 1 := by
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hval, mul_one]
    exact pow_ne_zero 2 hη
  · ext p
    rw [finite_step_linear_holonomy_commutator]
    simp
  · intro ε η hε hη p
    rw [finite_step_linear_holonomy_commutator]
    have hsq : η ^ 2 < ε := by
      have habs_sq : |η| ^ 2 < (Real.sqrt ε) ^ 2 :=
        pow_lt_pow_left₀ hη (abs_nonneg η) (by decide)
      rwa [sq_abs, Real.sq_sqrt hε.le] at habs_sq
    have hp : p = 0 ∨ p = 1 := by fin_cases p <;> decide
    rcases hp with rfl | rfl
    · dsimp only
      have h0 : (((!![(0 : ℝ), 1; 1, 0] * !![1, 0; 0, 0] -
          !![1, 0; 0, 0] * !![0, 1; 1, 0]).mulVec ![1, 0]) 0 +
          ((!![(0 : ℝ), 1; 1, 0]).mulVec ![0, 0]) 0 -
          ((!![(1 : ℝ), 0; 0, 0]).mulVec ![0, 0]) 0) = 0 := by
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, mul_zero, abs_zero]
      exact hε
    · dsimp only
      have h1 : (((!![(0 : ℝ), 1; 1, 0] * !![1, 0; 0, 0] -
          !![1, 0; 0, 0] * !![0, 1; 1, 0]).mulVec ![1, 0]) 1 +
          ((!![(0 : ℝ), 1; 1, 0]).mulVec ![0, 0]) 1 -
          ((!![(1 : ℝ), 0; 0, 0]).mulVec ![0, 0]) 1) = 1 := by
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h1, mul_one, abs_of_nonneg (sq_nonneg η)]
      exact hsq

end

end Paper.Library.CoherentFitting.SpacetimeClosure.MildEtaZeroTubeDischarge
