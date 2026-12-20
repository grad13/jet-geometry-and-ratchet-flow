module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic

/-!
# `Paper.Library.Common.LinearAlgebra` — Unified Matrix & Vector Norm Primitives

Single canonical definitions of matrix squared Frobenius norm (`frobSq`), Frobenius inner product
(`frobInner`), finite-dimensional Euclidean vector norms (`vecNormSq`, `vecNorm`), reverse
triangle squared inequality (`rev_triangle_sq_sum`), and kernel/determinant helpers
(`det_eq_zero_of_mulVec_eq_zero`, `under_capacity_exists_kernel_vec`) shared across
`Paper.Library.*` and `Paper.Chapters.*`, eliminating duplicate cross-domain definitions.
-/

@[expose] public section
namespace Paper.Library.Common.LinearAlgebra

open scoped BigOperators Matrix

noncomputable section
set_option autoImplicit false

/-- Squared Frobenius norm `∑_i ∑_j M_{ij}²` on real `m × n` matrices. -/
def frobSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2

/-- Squared Euclidean norm `∑_i v_i²` on `Fin p → ℝ`. -/
def vecNormSq {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p, (v i) ^ 2

/-- Euclidean norm `√(∑_i v_i²)` on `Fin p → ℝ`. -/
def vecNorm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  Real.sqrt (vecNormSq v)

/-- Matrix Frobenius inner product `∑_i ∑_j A_{ij} B_{ij}` on real `m × n` matrices. -/
def frobInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

lemma frobInner_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A A = frobSq A := by
  simp only [frobInner, frobSq, sq]

lemma frobInner_symm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = frobInner B A :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Cauchy–Schwarz upper bound for `frobInner` in terms of `Real.sqrt (frobSq _)`. -/
lemma frobInner_le_frobNorm_mul {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B ≤ Real.sqrt (frobSq A) * Real.sqrt (frobSq B) := by
  have hsqA : 0 ≤ frobSq A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsqB : 0 ≤ frobSq B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ frobSq A * t ^ 2 - 2 * frobInner A B * t + frobSq B := fun t => by
    have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, (t * A i j - B i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have heq : ∑ i : Fin m, ∑ j : Fin n, (t * A i j - B i j) ^ 2 =
        frobSq A * t ^ 2 - 2 * frobInner A B * t + frobSq B := by
      simp only [frobSq, frobInner, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hcs : (frobInner A B) ^ 2 ≤ frobSq A * frobSq B := by
    by_cases hA : frobSq A = 0
    · have h0 : ∀ t : ℝ, 0 ≤ -2 * frobInner A B * t + frobSq B := fun t => by
        simpa [hA] using hquad t
      have hAB : frobInner A B = 0 := by
        by_contra hne
        have hbad := h0 ((frobSq B + 1) / (2 * frobInner A B))
        have hcalc : -2 * frobInner A B * ((frobSq B + 1) / (2 * frobInner A B)) =
            -(frobSq B + 1) := by
          rw [show -2 * frobInner A B = -(2 * frobInner A B) by ring, neg_mul,
            mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)]
        linarith
      simp [hA, hAB]
    · have hApos : 0 < frobSq A := lt_of_le_of_ne hsqA (Ne.symm hA)
      have hmin := hquad (frobInner A B / frobSq A)
      have hmul : 0 ≤ frobSq A * (frobSq A * (frobInner A B / frobSq A) ^ 2 -
          2 * frobInner A B * (frobInner A B / frobSq A) + frobSq B) :=
        mul_nonneg hApos.le hmin
      have hsimp : frobSq A * (frobSq A * (frobInner A B / frobSq A) ^ 2 -
          2 * frobInner A B * (frobInner A B / frobSq A) + frobSq B) =
          frobSq A * frobSq B - (frobInner A B) ^ 2 := by
        calc frobSq A * (frobSq A * (frobInner A B / frobSq A) ^ 2 -
                2 * frobInner A B * (frobInner A B / frobSq A) + frobSq B)
            = (frobSq A * (frobInner A B / frobSq A)) ^ 2 -
                2 * frobInner A B * (frobSq A * (frobInner A B / frobSq A)) +
                frobSq A * frobSq B := by ring
          _ = frobSq A * frobSq B - (frobInner A B) ^ 2 := by
                rw [mul_div_cancel₀ _ hA]
                ring
      linarith
  have hnn : 0 ≤ Real.sqrt (frobSq A) * Real.sqrt (frobSq B) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (frobInner A B) ^ 2 ≤ (Real.sqrt (frobSq A) * Real.sqrt (frobSq B)) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hsqA, Real.sq_sqrt hsqB]
  exact (le_abs_self _).trans (by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq)

/-- Reverse triangle squared inequality for finite sums of squares (`vecNormSq`). -/
lemma rev_triangle_sq_sum {n : ℕ} (a b : Fin n → ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hb : ∑ i : Fin n, (b i) ^ 2 ≤ θ ^ 2 * ∑ i : Fin n, (a i) ^ 2) :
    (1 - θ) ^ 2 * ∑ i : Fin n, (a i) ^ 2 ≤ ∑ i : Fin n, (a i - b i) ^ 2 := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos
  · have hb0 : ∀ i : Fin n, b i = 0 := fun i => sq_eq_zero_iff.mp <| le_antisymm
      ((Finset.single_le_sum (fun j _ => sq_nonneg (b j)) (Finset.mem_univ i)).trans
        (by simpa using hb)) (sq_nonneg (b i))
    simp [hb0]
  · have hident : θ * ((∑ i : Fin n, (a i - b i) ^ 2) - (1 - θ) ^ 2 * ∑ i : Fin n, (a i) ^ 2) =
        (∑ i : Fin n, (θ * a i - b i) ^ 2) +
          (1 - θ) * (θ ^ 2 * (∑ i : Fin n, (a i) ^ 2) - ∑ i : Fin n, (b i) ^ 2) := by
      simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hnn : 0 ≤ (∑ i : Fin n, (θ * a i - b i) ^ 2) +
        (1 - θ) * (θ ^ 2 * (∑ i : Fin n, (a i) ^ 2) - ∑ i : Fin n, (b i) ^ 2) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
    linarith [nonneg_of_mul_nonneg_right (hident.symm ▸ hnn) hθpos]

/-- A square matrix with a nonzero kernel vector has zero determinant. -/
lemma det_eq_zero_of_mulVec_eq_zero {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    {u : Fin r → ℝ} (hu : u ≠ 0) (hMu : M *ᵥ u = 0) : M.det = 0 := by
  by_contra hdet
  exact hu (by
    rw [← Matrix.one_mulVec u, ← Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
      ← Matrix.mulVec_mulVec, hMu, Matrix.mulVec_zero])

/-- An under-capacity matrix `M : Matrix (Fin m) (Fin r) ℝ` (`m < r`) has a nonzero kernel vector. -/
lemma under_capacity_exists_kernel_vec {m r : ℕ} (hcap : m < r)
    (M : Matrix (Fin m) (Fin r) ℝ) : ∃ u : Fin r → ℝ, u ≠ 0 ∧ M *ᵥ u = 0 := by
  have hnot : ¬ Function.Injective M.mulVecLin := fun hinj => by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ] at hle
    omega
  rw [Function.Injective] at hnot
  push Not at hnot
  rcases hnot with ⟨u, v, huv_eq, huv_ne⟩
  exact ⟨u - v, sub_ne_zero.mpr huv_ne,
    by simpa [Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero] using huv_eq⟩

end
end Paper.Library.Common.LinearAlgebra
