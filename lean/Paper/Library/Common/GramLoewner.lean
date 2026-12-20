module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Paper.Library.Common.SchurLDLTAlgebra
public import Mathlib.Tactic

/-!
# `Paper.Library.Common.GramLoewner` — Canonical Gram, Pairing & Relative Loewner Primitives

Single canonical definitions of matrix Gram (`gram`), primal–dual pairing (`pairing`), quadratic
form (`quadForm`), relative Loewner dominance (`RelLower`), exterior area determinant (`areaDet`),
and Grassmannian alignment (`grassmannAlign`), together with their pure-Schur (`LDLᵀ`) positivity
and determinant-transfer theorems (`relLower_posDef`, `relLower_det_transfer`,
`relLower_log_det_transfer`).
-/

@[expose] public section
namespace Paper.Library.Common.GramLoewner

open scoped BigOperators Matrix

noncomputable section
set_option autoImplicit false

/-- Gram matrix `Xᵀ X` on real `m × ι` matrices. -/
def gram {m : ℕ} {ι : Type*} [Fintype ι] (X : Matrix (Fin m) ι ℝ) : Matrix ι ι ℝ :=
  Xᵀ * X

/-- Primal–dual pairing matrix `Vᵀ H`. -/
def pairing {m : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (V : Matrix (Fin m) ι₁ ℝ) (H : Matrix (Fin m) ι₂ ℝ) : Matrix ι₁ ι₂ ℝ :=
  Vᵀ * H

/-- Quadratic form `uᵀ G u` on `ι → ℝ`. -/
def quadForm {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  u ⬝ᵥ (G *ᵥ u)

/-- Relative Loewner dominance `G₂ ⪰ ρ G₁` (`∀ u, ρ uᵀ G₁ u ≤ uᵀ G₂ u`). -/
def RelLower {ι : Type*} [Fintype ι] (G₁ G₂ : Matrix ι ι ℝ) (ρ : ℝ) : Prop :=
  ∀ u : ι → ℝ, ρ * quadForm G₁ u ≤ quadForm G₂ u

/-- Signed exterior area pairing `det(Vᵀ H)`. -/
def areaDet {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  (pairing V H).det

/-- `GL_r × GL_r`- and Dinh-invariant Grassmannian alignment
`ρ_align(V, H) = det(Vᵀ H)² / (det(Vᵀ V) det(Hᵀ H))`. -/
def grassmannAlign {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  areaDet V H ^ 2 / ((gram V).det * (gram H).det)

lemma gram_isHermitian {m : ℕ} {ι : Type*} [Fintype ι] (X : Matrix (Fin m) ι ℝ) :
    (gram X).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (by simp [gram, Matrix.IsSymm, Matrix.transpose_mul])

lemma quadForm_eq_sum {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) (u : ι → ℝ) :
    quadForm G u = ∑ i : ι, ∑ j : ι, u i * G i j * u j := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma quadForm_add {ι : Type*} [Fintype ι] (G₁ G₂ : Matrix ι ι ℝ) (u : ι → ℝ) :
    quadForm (G₁ + G₂) u = quadForm G₁ u + quadForm G₂ u := by
  simp [quadForm, Matrix.add_mulVec, dotProduct_add]

lemma quadForm_congruence {ι : Type*} [Fintype ι] (A G : Matrix ι ι ℝ) (u : ι → ℝ) :
    quadForm (A * G * Aᵀ) u = quadForm G (Aᵀ *ᵥ u) := by
  unfold quadForm
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

lemma quadForm_gram_eq_sum_sq {m : ℕ} {ι : Type*} [Fintype ι]
    (X : Matrix (Fin m) ι ℝ) (u : ι → ℝ) :
    quadForm (gram X) u = ∑ i : Fin m, (X *ᵥ u) i ^ 2 := by
  unfold quadForm gram
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

lemma quadForm_gram_nonneg {m : ℕ} {ι : Type*} [Fintype ι]
    (X : Matrix (Fin m) ι ℝ) (u : ι → ℝ) :
    0 ≤ quadForm (gram X) u := by
  rw [quadForm_gram_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma relLower_refl {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) : RelLower G G 1 := fun u => by simp

lemma relLower_trans {ι : Type*} [Fintype ι] {G₁ G₂ G₃ : Matrix ι ι ℝ} {ρ₁ ρ₂ : ℝ}
    (h12 : RelLower G₁ G₂ ρ₁) (h23 : RelLower G₂ G₃ ρ₂) (hρ₂ : 0 ≤ ρ₂) :
    RelLower G₁ G₃ (ρ₁ * ρ₂) := fun u => by
  calc (ρ₁ * ρ₂) * quadForm G₁ u = ρ₂ * (ρ₁ * quadForm G₁ u) := by ring
    _ ≤ ρ₂ * quadForm G₂ u := mul_le_mul_of_nonneg_left (h12 u) hρ₂
    _ ≤ quadForm G₃ u := h23 u

lemma relLower_congruence {ι : Type*} [Fintype ι] {G₁ G₂ : Matrix ι ι ℝ} {ρ : ℝ}
    (h : RelLower G₁ G₂ ρ) (A : Matrix ι ι ℝ) :
    RelLower (A * G₁ * Aᵀ) (A * G₂ * Aᵀ) ρ := fun u => by
  simpa only [quadForm_congruence] using h (Aᵀ *ᵥ u)

lemma relLower_add_relLeak {ι : Type*} [Fintype ι] {G G_cong E : Matrix ι ι ℝ} {α ε : ℝ}
    (hcong : RelLower G G_cong (1 + α))
    (hleak : ∀ u : ι → ℝ, |quadForm E u| ≤ ε * quadForm G u) :
    RelLower G (G_cong + E) (1 + α - ε) := fun u => by
  have hE : -(ε * quadForm G u) ≤ quadForm E u := (abs_le.mp (hleak u)).1
  have hc := hcong u
  rw [quadForm_add]
  linarith

lemma isHermitian_of_transpose_eq {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : Aᵀ = A) : A.IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]; exact congrFun (congrFun hA i) j

lemma posDef_of_quad_pos {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian)
    (hpos : ∀ u : Fin r → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (A *ᵥ u)) : A.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos hA fun u hu => by
    simpa [star_trivial] using hpos u hu

lemma relLower_posDef {r : ℕ} {G₁ G₂ : Matrix (Fin r) (Fin r) ℝ} {ρ : ℝ}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.IsHermitian) (hρ : 0 < ρ) (hrel : RelLower G₁ G₂ ρ) :
    G₂.PosDef :=
  posDef_of_quad_pos hG₂ fun u hu => by
    have h1 : 0 < quadForm G₁ u := by
      simpa [quadForm, star_trivial] using hG₁.dotProduct_mulVec_pos hu
    exact lt_of_lt_of_le (mul_pos hρ h1) (hrel u)

/-- **Arbitrary-Rank Determinant Transfer** (pure Schur `LDLᵀ`, zero spectral decomposition):
`ρ ^ r * G₁.det ≤ G₂.det` whenever `G₁.PosDef`, `G₂.IsHermitian`, `0 ≤ ρ`, and `RelLower G₁ G₂ ρ`. -/
theorem relLower_det_transfer {r : ℕ} {G₁ G₂ : Matrix (Fin r) (Fin r) ℝ} {ρ : ℝ}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.IsHermitian) (hρ : 0 ≤ ρ) (hrel : RelLower G₁ G₂ ρ) :
    ρ ^ r * G₁.det ≤ G₂.det := by
  rcases hρ.eq_or_lt with rfl | hρpos
  · cases r with
    | zero => simp
    | succ k =>
      have hG₂_psd : G₂.PosSemidef :=
        Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hG₂ fun u => by
          simpa [quadForm, star_trivial] using hrel u
      simpa [zero_pow (Nat.succ_ne_zero k)] using
        Paper.Library.Common.SchurLDLTAlgebra.posSemidef_det_ge_zero hG₂_psd
  · have hG₁T : G₁ᵀ = G₁ := Matrix.isHermitian_iff_isSymm.mp hG₁.isHermitian
    have hG₂T : G₂ᵀ = G₂ := Matrix.isHermitian_iff_isSymm.mp hG₂
    have hρG₁_herm : (ρ • G₁).IsHermitian :=
      isHermitian_of_transpose_eq (by rw [Matrix.transpose_smul, hG₁T])
    have hρG₁_pd : (ρ • G₁).PosDef :=
      posDef_of_quad_pos hρG₁_herm fun u hu => by
        have h1 : 0 < quadForm G₁ u := by
          simpa [quadForm, star_trivial] using hG₁.dotProduct_mulVec_pos hu
        simpa [quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
          mul_pos hρpos h1
    have hdiff_herm : (G₂ - ρ • G₁).IsHermitian :=
      isHermitian_of_transpose_eq (by rw [Matrix.transpose_sub, hG₂T, Matrix.transpose_smul, hG₁T])
    have hdiff_psd : (G₂ - ρ • G₁).PosSemidef :=
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hdiff_herm fun u => by
        have hq : u ⬝ᵥ ((G₂ - ρ • G₁) *ᵥ u) = quadForm G₂ u - ρ * quadForm G₁ u := by
          simp [quadForm, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
            dotProduct_smul, smul_eq_mul]
        rw [star_trivial, hq]
        linarith [hrel u]
    have hle :=
      Paper.Library.Common.SchurLDLTAlgebra.posDef_add_posSemidef_det_ge_schur hρG₁_pd hdiff_psd
    rw [show ρ • G₁ + (G₂ - ρ • G₁) = G₂ by abel, Matrix.det_smul, Fintype.card_fin] at hle
    exact hle

/-- **Arbitrary-Rank Log-Volume Transfer**:
`r * log ρ ≤ log det G₂ - log det G₁` whenever `G₁.PosDef`, `G₂.IsHermitian`, `0 < ρ`, and
`RelLower G₁ G₂ ρ`. -/
theorem relLower_log_det_transfer {r : ℕ} {G₁ G₂ : Matrix (Fin r) (Fin r) ℝ} {ρ : ℝ}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.IsHermitian) (hρ : 0 < ρ) (hrel : RelLower G₁ G₂ ρ) :
    (r : ℝ) * Real.log ρ ≤ Real.log G₂.det - Real.log G₁.det := by
  have hdet := relLower_det_transfer hG₁ hG₂ hρ.le hrel
  have hG1_det : 0 < G₁.det := Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hG₁
  have hlog := Real.log_le_log (mul_pos (pow_pos hρ r) hG1_det) hdet
  rw [Real.log_mul (pow_pos hρ r).ne' hG1_det.ne', Real.log_pow] at hlog
  linarith

end
end Paper.Library.Common.GramLoewner
