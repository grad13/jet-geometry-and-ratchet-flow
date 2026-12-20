module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.GramLoewner
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.SchurLDLTAlgebra
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic

/-!
# SelfAlignmentClosure.Core: Grassmann Alignment & Under-Capacity Barriers
-/

@[expose] public section
namespace Paper.Library.RatchetFlow.HyperbolicCoupled.CoupledOptimizerSelfAlignment

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.GramLoewner
open Paper.Library.Common.LinearAlgebra
open Paper.Library.Common.SchurLDLTAlgebra
export Paper.Library.Common.GramLoewner
  (gram pairing quadForm RelLower areaDet grassmannAlign gram_isHermitian
   quadForm_gram_eq_sum_sq quadForm_gram_nonneg relLower_posDef relLower_det_transfer)
export Paper.Library.Common.LinearAlgebra
  (det_eq_zero_of_mulVec_eq_zero under_capacity_exists_kernel_vec)
noncomputable section
set_option autoImplicit false

/-! ## Shared Matrix Primitives & Schur Whitening Helpers -/

def InBilateralLoewnerCone {m r : ℕ} (V C : Matrix (Fin m) (Fin r) ℝ) (ρ₀ δ_G δ_D : ℝ) : Prop :=
  (gram C).PosDef ∧ (gram V).PosDef ∧
    δ_G ≤ (gram C).det ∧ δ_D ≤ (gram V).det ∧ ρ₀ ≤ grassmannAlign V C

lemma gram_smul {m r : ℕ} (a : ℝ) (X : Matrix (Fin m) (Fin r) ℝ) :
    gram (a • X) = a ^ 2 • gram X := by
  simp [gram, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

lemma dotProduct_self_nonneg {r : ℕ} (u : Fin r → ℝ) : 0 ≤ u ⬝ᵥ u := by
  simpa [dotProduct, sq] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (u i)

lemma quadForm_congruence {r : ℕ} (S G : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) :
    quadForm (Sᵀ * G * S) u = quadForm G (S *ᵥ u) := by
  unfold quadForm
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma posDef_one {r : ℕ} : (1 : Matrix (Fin r) (Fin r) ℝ).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun u hu => by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    simpa [dotProduct, sq] using lt_of_lt_of_le (sq_pos_of_ne_zero hi)
      (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))

lemma posDef_det_pos {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) : 0 < G.det :=
  posDef_det_gt_zero hG

lemma posDef_whitening :
    ∀ {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ}, G.PosDef →
      ∃ P : Matrix (Fin r) (Fin r) ℝ, Pᵀ * G * P = 1 ∧ G.det * P.det ^ 2 = 1
  | 0, _, _ => ⟨1, Matrix.ext fun i => Fin.elim0 i, by simp⟩
  | r + 1, G, hG => by
    have hGs : Gᵀ = G := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
    have h0 : 0 < G 0 0 := posDef_diag_gt hG 0
    obtain ⟨P', hP'SP', _⟩ := posDef_whitening (schurStep_pd hG h0)
    let E : Matrix (Fin 1 ⊕ Fin r) (Fin 1 ⊕ Fin r) ℝ := elimInvBlk G
    let D : Matrix (Fin 1 ⊕ Fin r) (Fin 1 ⊕ Fin r) ℝ :=
      Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => (Real.sqrt (G 0 0))⁻¹) 0 0 P'
    let P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := ofBlk (Eᵀ * D)
    have hinv_sq : (Real.sqrt (G 0 0))⁻¹ * G 0 0 * (Real.sqrt (G 0 0))⁻¹ = 1 := by
      calc (Real.sqrt (G 0 0))⁻¹ * G 0 0 * (Real.sqrt (G 0 0))⁻¹
          = ((Real.sqrt (G 0 0))⁻¹) ^ 2 * G 0 0 := by ring
        _ = (Real.sqrt (G 0 0) ^ 2)⁻¹ * G 0 0 := by rw [inv_pow]
        _ = (G 0 0)⁻¹ * G 0 0 := by rw [Real.sq_sqrt h0.le]
        _ = 1 := inv_mul_cancel₀ h0.ne'
    have hD_diag : Dᵀ * diagBlk (G 0 0) (schurStep G) * D = 1 := by
      have h1 :
          (Matrix.of fun (_ _ : Fin 1) => (Real.sqrt (G 0 0))⁻¹)ᵀ *
            (Matrix.of fun (_ _ : Fin 1) => G 0 0) *
            (Matrix.of fun (_ _ : Fin 1) => (Real.sqrt (G 0 0))⁻¹) =
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j
        fin_cases i
        fin_cases j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_one, Matrix.one_apply_eq]
        exact hinv_sq
      dsimp only [D, diagBlk]
      rw [Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      rw [h1, hP'SP', Matrix.fromBlocks_one]
    have htoBlk_tr : ∀ M : Matrix (Fin 1 ⊕ Fin r) (Fin 1 ⊕ Fin r) ℝ,
        toBlk (ofBlk M)ᵀ = Mᵀ := fun M => by
      ext x y
      simp [toBlk, ofBlk, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    have hblk_eq : toBlk (Pᵀ * G * P) = 1 := by
      rw [toBlk_mul, toBlk_mul, htoBlk_tr (Eᵀ * D), toBlk_ofBlk,
        Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (Dᵀ * E) * toBlk G * (Eᵀ * D)
          = Dᵀ * (E * toBlk G * Eᵀ) * D := by simp only [Matrix.mul_assoc]
        _ = Dᵀ * diagBlk (G 0 0) (schurStep G) * D := by rw [schur_elim_blk hGs h0.ne']
        _ = 1 := hD_diag
    have hPGP : Pᵀ * G * P = 1 := by
      calc Pᵀ * G * P = ofBlk (toBlk (Pᵀ * G * P)) := (ofBlk_toBlk _).symm
        _ = ofBlk 1 := by rw [hblk_eq]
        _ = 1 := by
            ext i j
            simp only [ofBlk, Matrix.reindex_apply, Matrix.submatrix_apply,
              Matrix.one_apply, Equiv.apply_eq_iff_eq]
    have hdet : G.det * P.det ^ 2 = 1 := by
      have h := congrArg Matrix.det hPGP
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      calc G.det * P.det ^ 2 = P.det * G.det * P.det := by ring
        _ = 1 := h
    exact ⟨P, hPGP, hdet⟩

/-! ## Section 1 — Honest Width-`m` Information Capacity Ceiling & Sufficient-Capacity Converse -/

/-- **Under-Capacity Determinant & Grassmannian Collapse (`m < r`)**. -/
theorem under_capacity_pairing_and_align_zero {m r : ℕ} (hcap : m < r)
    (V C : Matrix (Fin m) (Fin r) ℝ) :
    (gram C).det = 0 ∧ (gram V).det = 0 ∧ (pairing V C).det = 0 ∧ grassmannAlign V C = 0 := by
  obtain ⟨u, hu_ne, hCu⟩ := under_capacity_exists_kernel_vec hcap C
  obtain ⟨v, hv_ne, hVv⟩ := under_capacity_exists_kernel_vec hcap V
  have hdetC := det_eq_zero_of_mulVec_eq_zero (gram C) hu_ne
    (by rw [gram, ← Matrix.mulVec_mulVec, hCu, Matrix.mulVec_zero])
  have hdetV := det_eq_zero_of_mulVec_eq_zero (gram V) hv_ne
    (by rw [gram, ← Matrix.mulVec_mulVec, hVv, Matrix.mulVec_zero])
  have hdetP := det_eq_zero_of_mulVec_eq_zero (pairing V C) hu_ne
    (by rw [pairing, ← Matrix.mulVec_mulVec, hCu, Matrix.mulVec_zero])
  exact ⟨hdetC, hdetV, hdetP, by simp [grassmannAlign, areaDet, hdetP]⟩

/-- **Sufficient-Capacity Canonical Orthonormal Witness (`r ≤ m`)**. -/
theorem sufficient_capacity_canonical_witness {m r : ℕ} (hcap : r ≤ m) :
    ∃ C₀ : Matrix (Fin m) (Fin r) ℝ,
      gram C₀ = 1 ∧ (gram C₀).PosDef ∧ (pairing C₀ C₀).det = 1 ∧ grassmannAlign C₀ C₀ = 1 := by
  let C₀ : Matrix (Fin m) (Fin r) ℝ := fun j a => if j.1 = a.1 then 1 else 0
  have hgram : gram C₀ = 1 := by
    ext a b
    let ja : Fin m := ⟨a.1, lt_of_lt_of_le a.2 hcap⟩
    rw [gram, Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ja]
    · change C₀ ja a * C₀ ja b = if a = b then 1 else 0
      simp [C₀, ja, Fin.ext_iff]
    · intro j _ hne
      change C₀ j a * C₀ j b = 0
      simp [C₀, show j.1 ≠ a.1 from fun h => hne (Fin.ext h)]
    · exact fun hmem => (hmem (Finset.mem_univ ja)).elim
  exact ⟨C₀, hgram, hgram ▸ posDef_one,
    by change (gram C₀).det = 1; rw [hgram, Matrix.det_one],
    by change (gram C₀).det ^ 2 / ((gram C₀).det * (gram C₀).det) = 1; simp [hgram]⟩

end
end Paper.Library.RatchetFlow.HyperbolicCoupled.CoupledOptimizerSelfAlignment
