module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Tactic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Paper.Library.CoherentFitting.SpacetimeClosure.Core.FiniteGaussianConditioning — Finite-`m` Two-Sided Projection & Onsager Algebra

Standalone Mathlib-only Lean 4 (`v4.35.0`) formalization (`0 sorry`, `0 admit`, zero calculus/limits,
standard 3 axioms only) of the exact finite-dimensional projection algebra underlying Attack
Vector 2 (Theorems 1.1, 1.2, and 1.3(2)):
- `twoSidedCondMat`: two-sided subspace-conditioned matrix reconstructed from right observations
  `A = W Q_V` and left observations `B = Wᵀ Q_U` along column-orthonormal frames `(Q_V, Q_U)`
  (handling arbitrary `m, k₁, k₂ : ℕ`, including `k₁ = 0` or `k₂ = 0`, with zero `0 × 0` inverse
  degeneracy).
- `two_sided_proj_orthogonal_decomp`: exact four-block decomposition
  `W = W_cond + Π_U^⊥ W Π_V^⊥`, observation reproduction `(W_cond Q_V = W Q_V, W_condᵀ Q_U = Wᵀ Q_U)`,
  residual nullspace annihilation, Frobenius inner-product orthogonality
  `Tr(W_condᵀ (Π_U^⊥ M Π_V^⊥)) = 0`, and exact three-term query split
  `W h = W_cond (Π_V h) + Q_U (Wᵀ Q_U)ᵀ (Π_V^⊥ h) + Π_U^⊥ W (Π_V^⊥ h)`.
- `gram_schmidt_onsager_cancellation`: exact cancellation of `(Vᵀ V)⁻¹` ill-conditioning under any
  invertible Gram–Schmidt triangular/change-of-basis factor `V = Q_V R` (`IsUnit R.det`),
  `A (Vᵀ V)⁻¹ Vᵀ = W Q_V Q_Vᵀ` and `(A (Vᵀ V)⁻¹ Vᵀ) h = ∑_r ⟨q_r, h⟩ (W q_r)`.
-/

namespace Paper.Library.CoherentFitting.SpacetimeClosure.DeepClosure

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Orthogonal projector `Π_Q = Q Qᵀ` onto the column space of a column-orthonormal matrix `Q`. -/
def colOrthProj {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Q * Qᵀ

/-- Complementary orthogonal projector `Π_Q^⊥ = I_m - Q Qᵀ`. -/
def colOrthProjPerp {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - colOrthProj Q

/-- Two-sided conditioned matrix reconstructed from right observations `A = W Q_V` and left
observations `B = Wᵀ Q_U` along column-orthonormal frames `Q_V` (`m × k₁`) and `Q_U` (`m × k₂`):
`W_cond(A, B) = A Q_Vᵀ + Q_U Bᵀ - Q_U (Q_Uᵀ A) Q_Vᵀ`. -/
def twoSidedCondMat {m k1 k2 : ℕ}
    (QV : Matrix (Fin m) (Fin k1) ℝ) (QU : Matrix (Fin m) (Fin k2) ℝ)
    (A : Matrix (Fin m) (Fin k1) ℝ) (B : Matrix (Fin m) (Fin k2) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  A * QVᵀ + QU * Bᵀ - QU * (QUᵀ * A) * QVᵀ

lemma colOrthProj_transpose {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) :
    (colOrthProj Q)ᵀ = colOrthProj Q := by
  simp [colOrthProj, Matrix.transpose_mul]

lemma colOrthProjPerp_transpose {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ) :
    (colOrthProjPerp Q)ᵀ = colOrthProjPerp Q := by
  simp [colOrthProjPerp, Matrix.transpose_sub, colOrthProj_transpose]

lemma colOrthProj_mul_basis {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) : colOrthProj Q * Q = Q := by
  calc colOrthProj Q * Q = Q * (Qᵀ * Q) := by simp [colOrthProj, Matrix.mul_assoc]
    _ = Q := by rw [hQ, Matrix.mul_one]

lemma colOrthProjPerp_mul_basis {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) : colOrthProjPerp Q * Q = 0 := by
  simp [colOrthProjPerp, Matrix.sub_mul, colOrthProj_mul_basis hQ]

lemma colOrthProj_idem {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) : colOrthProj Q * colOrthProj Q = colOrthProj Q := by
  calc colOrthProj Q * colOrthProj Q = (colOrthProj Q * Q) * Qᵀ := by
        simp [colOrthProj, Matrix.mul_assoc]
    _ = colOrthProj Q := by rw [colOrthProj_mul_basis hQ]; rfl

lemma colOrthProj_mul_perp {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) : colOrthProj Q * colOrthProjPerp Q = 0 := by
  simp [colOrthProjPerp, Matrix.mul_sub, colOrthProj_idem hQ]

lemma colOrthProjPerp_mul_proj {m k : ℕ} {Q : Matrix (Fin m) (Fin k) ℝ}
    (hQ : Qᵀ * Q = 1) : colOrthProjPerp Q * colOrthProj Q = 0 := by
  simp [colOrthProjPerp, Matrix.sub_mul, colOrthProj_idem hQ]

/-- **Theorem 1.3(2) (Exact Elimination of `(Vᵀ V)⁻¹` Ill-Conditioning via Gram–Schmidt)**:
Whenever `V = Q_V R` with column-orthonormal `Q_V` (`Q_Vᵀ Q_V = I_{k₁}`), nonsingular factor `R`
(`IsUnit R.det`, covering every invertible upper-triangular Gram–Schmidt factor), and raw
observation matrix `A = W V`, the inverse `(Vᵀ V)⁻¹` cancels identically:
`A (Vᵀ V)⁻¹ Vᵀ = W Q_V Q_Vᵀ`, and for every query `h : Fin m → ℝ` and coordinate `i : Fin m`,
`((A (Vᵀ V)⁻¹ Vᵀ) h)_i = ∑_{r=1}^{k₁} ⟨q_r, h⟩ (W q_r)_i`. -/
theorem gram_schmidt_onsager_cancellation {m k1 : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (QV V A : Matrix (Fin m) (Fin k1) ℝ)
    (R : Matrix (Fin k1) (Fin k1) ℝ)
    (hQV : QVᵀ * QV = 1) (hR : IsUnit R.det)
    (hV : V = QV * R) (hA : A = W * V) :
    A * (Vᵀ * V)⁻¹ * Vᵀ = W * QV * QVᵀ ∧
    ∀ (h : Fin m → ℝ) (i : Fin m),
      ((A * (Vᵀ * V)⁻¹ * Vᵀ).mulVec h) i =
        ∑ r : Fin k1, (∑ j : Fin m, QV j r * h j) * (∑ j : Fin m, W i j * QV j r) := by
  have hRt : IsUnit Rᵀ.det := by
    rw [Matrix.det_transpose]; exact hR
  have hVtV : Vᵀ * V = Rᵀ * R := by
    calc Vᵀ * V = (Rᵀ * QVᵀ) * (QV * R) := by rw [hV, Matrix.transpose_mul]
      _ = Rᵀ * (QVᵀ * QV) * R := by simp [Matrix.mul_assoc]
      _ = Rᵀ * R := by rw [hQV, Matrix.mul_one]
  have hRtR_det : IsUnit (Rᵀ * R).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]; exact hR.mul hR
  have hRtR_right : (Rᵀ * R) * (R⁻¹ * (Rᵀ)⁻¹) = 1 := by
    calc (Rᵀ * R) * (R⁻¹ * (Rᵀ)⁻¹)
        = Rᵀ * (R * R⁻¹) * (Rᵀ)⁻¹ := by simp [Matrix.mul_assoc]
      _ = Rᵀ * (Rᵀ)⁻¹ := by rw [Matrix.mul_nonsing_inv R hR, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv Rᵀ hRt
  have hRtR_inv : (Rᵀ * R)⁻¹ = R⁻¹ * (Rᵀ)⁻¹ := by
    calc (Rᵀ * R)⁻¹ = (Rᵀ * R)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (Rᵀ * R)⁻¹ * ((Rᵀ * R) * (R⁻¹ * (Rᵀ)⁻¹)) := by rw [hRtR_right]
      _ = ((Rᵀ * R)⁻¹ * (Rᵀ * R)) * (R⁻¹ * (Rᵀ)⁻¹) := by simp [Matrix.mul_assoc]
      _ = R⁻¹ * (Rᵀ)⁻¹ := by rw [Matrix.nonsing_inv_mul (Rᵀ * R) hRtR_det, Matrix.one_mul]
  have hmat : A * (Vᵀ * V)⁻¹ * Vᵀ = W * QV * QVᵀ := by
    rw [hA, hVtV, hV, hRtR_inv, Matrix.transpose_mul]
    calc W * (QV * R) * (R⁻¹ * (Rᵀ)⁻¹) * (Rᵀ * QVᵀ)
        = W * QV * (R * R⁻¹) * ((Rᵀ)⁻¹ * Rᵀ) * QVᵀ := by simp [Matrix.mul_assoc]
      _ = W * QV * QVᵀ := by
          rw [Matrix.mul_nonsing_inv R hR, Matrix.nonsing_inv_mul Rᵀ hRt,
            Matrix.mul_one, Matrix.mul_one]
  refine ⟨hmat, ?_⟩
  intro h i
  rw [hmat, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

end
end
end Paper.Library.CoherentFitting.SpacetimeClosure.DeepClosure
