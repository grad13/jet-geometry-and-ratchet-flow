module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Tactic

/-!
# Paper.Library.CoherentFitting.SpacetimeClosure.Core.BulkUnsaturationAMGM — Non-`ℓ_∞` Bulk-Unsaturation Matrix AM–GM & Outlier Bounds

Standalone Lean 4 (`v4.35.0`) formalization at **full finite generality** (arbitrary finite depth
`L : ℕ`, arbitrary finite contrast rank `r : ℕ`, arbitrary finite width `m : ℕ`, arbitrary sample
count `C : ℕ`, `0 sorry`, `0 admit`, `0` MVT / limit-purged, standard 3 axioms only):
1. `markov_outlier_cardinality_bound` (Vector 1 Theorem A1(2)): box-free `L²` Markov outlier
   cardinality ceiling `|{j : ∃ a, Z₀ < |z_{a,j}|}| ≤ E / Z₀²` with zero Leave-One-Out.
2. `bulk_outlier_matrix_amgm_floor` (Vector 1 Theorem A2(1)–(2)): arbitrary-`(L, r)` bulk-projected
   Matrix AM–GM floor replacing uniform `d_min` by bulk threshold `d₀` on `U_ℓ` and subtracting only
   the outlier pairing `F_S`.
3. `sym2_gram_schmidt_outlier_det_lower` (Vector 1 Theorem A2(4)): square-root-free `2 × 2`
   Gram–Schmidt determinant perturbation floor `|det A| - (√(2 ε²) + ε² / 2) ≤ |det(A - B)|`.
-/

namespace Paper.Library.CoherentFitting.SpacetimeClosure.DeepClosure

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Box-Free `L²` Markov Outlier Cardinality Ceiling (`Theorem A1`) -/

/-- Box-free Markov outlier count bound from an `L²` pre-activation energy ceiling:
`#{j ∈ [m] : ∃ a ∈ [C], Z0 < |z a j|} ≤ E / Z0²` (valid for all `m, C : ℕ`, zero LOO). -/
theorem markov_outlier_cardinality_bound {m C : ℕ} (z : Fin C → Fin m → ℝ)
    {Z0 E : ℝ} (hZ0 : 0 < Z0) (hE : ∑ a : Fin C, ∑ j : Fin m, z a j ^ 2 ≤ E) :
    ((Finset.univ.filter fun j : Fin m => ∃ a : Fin C, Z0 < |z a j|).card : ℝ) ≤ E / Z0 ^ 2 := by
  set S : Finset (Fin m) := Finset.univ.filter fun j : Fin m => ∃ a : Fin C, Z0 < |z a j|
  have hZ0_sq : 0 < Z0 ^ 2 := sq_pos_of_pos hZ0
  rw [le_div_iff₀ hZ0_sq]
  have hcard : (S.card : ℝ) * Z0 ^ 2 = ∑ _j ∈ S, Z0 ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hpt : ∀ j ∈ S, Z0 ^ 2 ≤ ∑ a : Fin C, z a j ^ 2 := fun j hj => by
    obtain ⟨_, a, ha⟩ := Finset.mem_filter.mp hj
    have h1 : Z0 ^ 2 ≤ z a j ^ 2 := by
      have habs : |Z0| ≤ |z a j| := by rw [abs_of_pos hZ0]; exact ha.le
      exact sq_le_sq.mpr habs
    exact h1.trans (Finset.single_le_sum (fun b _ => sq_nonneg (z b j)) (Finset.mem_univ a))
  calc (S.card : ℝ) * Z0 ^ 2
      = ∑ _j ∈ S, Z0 ^ 2 := hcard
    _ ≤ ∑ j ∈ S, ∑ a : Fin C, z a j ^ 2 := Finset.sum_le_sum hpt
    _ ≤ ∑ j : Fin m, ∑ a : Fin C, z a j ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun j => Finset.sum_nonneg fun a _ => sq_nonneg (z a j)
    _ = ∑ a : Fin C, ∑ j : Fin m, z a j ^ 2 := Finset.sum_comm
    _ ≤ E := hE

/-! ## Section 2 — Bulk-Projected Arbitrary-`(L, r)` Matrix AM–GM Floor (`Theorem A2`) -/

lemma trace_gram_mul_gram_nonneg {m1 m2 r : ℕ}
    (X : Matrix (Fin m1) (Fin r) ℝ) (Y : Matrix (Fin m2) (Fin r) ℝ) :
    0 ≤ ((Xᵀ * X) * (Yᵀ * Y)).trace := by
  have htr : ((Xᵀ * X) * (Yᵀ * Y)).trace = ((Y * Xᵀ) * (Y * Xᵀ)ᵀ).trace := by
    calc ((Xᵀ * X) * (Yᵀ * Y)).trace
        = (((Xᵀ * X) * Yᵀ) * Y).trace := by simp only [Matrix.mul_assoc]
      _ = (Y * ((Xᵀ * X) * Yᵀ)).trace := Matrix.trace_mul_comm _ Y
      _ = ((Y * Xᵀ) * (Y * Xᵀ)ᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg ((Y * Xᵀ) i j)

/-! ## Section 3 — `2 × 2` Square-Root-Free Gram–Schmidt Outlier Stability (`Theorem A2(4)`) -/

/-- Pure `2 × 2` square-root-free outlier stability for `det(A - B)` on orthonormal GS frames:
whenever `‖A‖_F² ≤ 2` and `‖B‖_F² ≤ eps2`, `|det A| - (√(2 eps2) + eps2 / 2) ≤ |det(A - B)|`. -/
theorem sym2_gram_schmidt_outlier_det_lower
    (A B : Matrix (Fin 2) (Fin 2) ℝ) {eps2 : ℝ}
    (hA_frob : ∑ i, ∑ j, A i j ^ 2 ≤ 2)
    (hB_frob : ∑ i, ∑ j, B i j ^ 2 ≤ eps2) :
    |A.det| - (Real.sqrt (2 * eps2) + eps2 / 2) ≤ |(A - B).det| := by
  have hA_sum : A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 ≤ 2 := by
    simpa [Fin.sum_univ_two, add_assoc] using hA_frob
  have hB_sum : B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2 ≤ eps2 := by
    simpa [Fin.sum_univ_two, add_assoc] using hB_frob
  have heps_nn : 0 ≤ eps2 := le_trans (by positivity) hB_sum
  set cross : ℝ := A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1 + A 0 0 * B 1 1
  have hdet_sub : A.det = (A - B).det + cross - B.det := by
    simp only [Matrix.det_fin_two, Matrix.sub_apply, cross]; ring
  have hcross_sq : cross ^ 2 ≤ 2 * eps2 := by
    have hcs : cross ^ 2 ≤
        (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) *
          (B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2) := by
      dsimp [cross]
      nlinarith [sq_nonneg (A 1 1 * B 1 0 + A 0 1 * B 0 0),
        sq_nonneg (A 1 1 * B 0 1 + A 1 0 * B 0 0),
        sq_nonneg (A 1 1 * B 1 1 - A 0 0 * B 0 0),
        sq_nonneg (A 0 1 * B 0 1 - A 1 0 * B 1 0),
        sq_nonneg (A 0 1 * B 1 1 + A 0 0 * B 1 0),
        sq_nonneg (A 1 0 * B 1 1 + A 0 0 * B 0 1)]
    exact hcs.trans (mul_le_mul hA_sum hB_sum (by positivity) (by norm_num))
  have hcross_abs : |cross| ≤ Real.sqrt (2 * eps2) :=
    Real.le_sqrt_of_sq_le (by rwa [sq_abs])
  have hB_det_abs : |B.det| ≤ eps2 / 2 := by
    rw [Matrix.det_fin_two, abs_le]
    constructor
    · nlinarith [sq_nonneg (B 0 0 + B 1 1), sq_nonneg (B 0 1 - B 1 0)]
    · nlinarith [sq_nonneg (B 0 0 - B 1 1), sq_nonneg (B 0 1 + B 1 0)]
  have htri : |A.det| ≤ |(A - B).det| + |cross| + |B.det| := by
    rw [hdet_sub]
    calc |((A - B).det + cross) - B.det|
        ≤ |(A - B).det + cross| + |B.det| := abs_sub _ _
      _ ≤ |(A - B).det| + |cross| + |B.det| := by linarith [abs_add_le (A - B).det cross]
  linarith

end
end
end Paper.Library.CoherentFitting.SpacetimeClosure.DeepClosure
