module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.GramLoewner
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic
public import Paper.Library.Common.SchurLDLTAlgebra

/-!
# GeneralRankSeqSchur — General-Rank Sequential Schur Semigroupoid & Shear-Adapted Defect Invariance
Eliminates the `r = 2` restriction on `SeqSchurMorphism` across arbitrary `r = r_C + r_F` (`0 sorry`,
zero limits/`sInf`/`sSup`, zero Grönwall, standard 3 axioms):
1. **Sec. 1**: `BlockMetric`, `blockMetric_ldl`, `blockMetric_det_eq_mul_schurF`, completing-the-square,
   `blockMetric_isPD_iff_toMatrix_posDef`, `relLower_toMatrix_implies_blocks`.
2. **Sec. 2**: `borelBlock`, `borel_congruence_exact_invariants`, `GeneralSeqSchurLower`,
   `generalSeqSchurLower_of_blocks`, `borel_shear_exact_invariants`, `borel_shear_breaks_loewner_general`.
3. **Sec. 3**: `shear_adapted_defect_schur_bounds`, `GeneralSeqSchurMorphism`, `generalSeqSchur_chain_closure`.
4. **Sec. 4**: Concrete `r = 3` (`r_C = 2, r_F = 1`) nonzero-shear, nonzero-defect witness.
-/

namespace Paper.Library.RatchetFlow.Semigroupoid.GeneralRankSeqSchur
open scoped BigOperators Matrix
open Paper.Library.Common.GramLoewner
@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — General-Rank Block Metric, Block-LDLᵀ & Completing-the-Square -/

/-- General-rank symmetric `(r_C + r_F) × (r_C + r_F)` block metric `[[gCC, gCF], [gCFᵀ, gFF]]`. -/
structure BlockMetric (r_C r_F : ℕ) where
  gCC : Matrix (Fin r_C) (Fin r_C) ℝ
  gCF : Matrix (Fin r_C) (Fin r_F) ℝ
  gFF : Matrix (Fin r_F) (Fin r_F) ℝ
  gCC_symm : gCCᵀ = gCC
  gFF_symm : gFFᵀ = gFF

private lemma posDef_one (r : ℕ) : (1 : Matrix (Fin r) (Fin r) ℝ).PosDef :=
  posDef_of_quad_pos (isHermitian_of_transpose_eq Matrix.transpose_one) fun u hu => by
    have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
    simpa [Matrix.one_mulVec, dotProduct] using lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (fun k _ => mul_self_nonneg (u k)) (Finset.mem_univ i))

namespace BlockMetric

def id (r_C r_F : ℕ) : BlockMetric r_C r_F := ⟨1, 0, 1, Matrix.transpose_one, Matrix.transpose_one⟩
def toMatrix {r_C r_F : ℕ} (G : BlockMetric r_C r_F) : Matrix (Fin r_C ⊕ Fin r_F) (Fin r_C ⊕ Fin r_F) ℝ :=
  Matrix.fromBlocks G.gCC G.gCF G.gCFᵀ G.gFF
def ofSymm {r_C r_F : ℕ} (M : Matrix (Fin r_C ⊕ Fin r_F) (Fin r_C ⊕ Fin r_F) ℝ) (hM : Mᵀ = M) :
    BlockMetric r_C r_F :=
  ⟨M.toBlocks₁₁, M.toBlocks₁₂, M.toBlocks₂₂,
   Matrix.ext fun i j => congrFun (congrFun hM (Sum.inl i)) (Sum.inl j),
   Matrix.ext fun i j => congrFun (congrFun hM (Sum.inr i)) (Sum.inr j)⟩
/-- Fine-block Schur complement `S_F(G) := G_FF - G_FC * G_CC⁻¹ * G_CF`. -/
def schurF {r_C r_F : ℕ} (G : BlockMetric r_C r_F) : Matrix (Fin r_F) (Fin r_F) ℝ :=
  G.gFF - G.gCFᵀ * G.gCC⁻¹ * G.gCF
def det {r_C r_F : ℕ} (G : BlockMetric r_C r_F) : ℝ := G.toMatrix.det
def IsPD {r_C r_F : ℕ} (G : BlockMetric r_C r_F) : Prop := G.gCC.PosDef ∧ G.schurF.PosDef

lemma toMatrix_id (r_C r_F : ℕ) : (BlockMetric.id r_C r_F).toMatrix = 1 := by simp [BlockMetric.id, toMatrix, Matrix.fromBlocks_one]
lemma toMatrix_transpose {r_C r_F : ℕ} (G : BlockMetric r_C r_F) : G.toMatrixᵀ = G.toMatrix := by
  simp [toMatrix, Matrix.fromBlocks_transpose, G.gCC_symm, G.gFF_symm]
lemma toMatrix_isHermitian {r_C r_F : ℕ} (G : BlockMetric r_C r_F) : G.toMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.toMatrix_transpose
lemma gCC_isHermitian {r_C r_F : ℕ} (G : BlockMetric r_C r_F) : G.gCC.IsHermitian := isHermitian_of_transpose_eq G.gCC_symm
lemma schurF_transpose {r_C r_F : ℕ} (G : BlockMetric r_C r_F) : G.schurFᵀ = G.schurF := by
  unfold schurF
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, G.gCC_symm, G.gFF_symm, Matrix.mul_assoc]
lemma schurF_isHermitian {r_C r_F : ℕ} (G : BlockMetric r_C r_F) : G.schurF.IsHermitian := isHermitian_of_transpose_eq G.schurF_transpose
lemma toMatrix_ofSymm {r_C r_F : ℕ} (M : Matrix (Fin r_C ⊕ Fin r_F) (Fin r_C ⊕ Fin r_F) ℝ)
    (hM : Mᵀ = M) : (ofSymm M hM).toMatrix = M := by
  ext s₁ s₂; rcases s₁ with i | i <;> rcases s₂ with j | j
  · simp [ofSymm, toMatrix, Matrix.fromBlocks, Matrix.toBlocks₁₁]
  · simp [ofSymm, toMatrix, Matrix.fromBlocks, Matrix.toBlocks₁₂]
  · simpa [ofSymm, toMatrix, Matrix.fromBlocks, Matrix.toBlocks₁₂] using congrFun (congrFun hM (Sum.inr i)) (Sum.inl j)
  · simp [ofSymm, toMatrix, Matrix.fromBlocks, Matrix.toBlocks₂₂]
lemma id_isPD (r_C r_F : ℕ) : (BlockMetric.id r_C r_F).IsPD :=
  ⟨posDef_one r_C, by rw [show (BlockMetric.id r_C r_F).schurF = 1 by simp [BlockMetric.id, schurF]]; exact posDef_one r_F⟩

end BlockMetric

private lemma quadForm_fromBlocks_diag {r_C r_F : ℕ} (C : Matrix (Fin r_C) (Fin r_C) ℝ)
    (S : Matrix (Fin r_F) (Fin r_F) ℝ) (w : Fin r_C → ℝ) (v : Fin r_F → ℝ) :
    quadForm (Matrix.fromBlocks C 0 0 S) (Sum.elim w v) = quadForm C w + quadForm S v := by
  simp [quadForm, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
private lemma quadForm_toMatrix_inl {r_C r_F : ℕ} (G : BlockMetric r_C r_F) (w : Fin r_C → ℝ) :
    quadForm G.toMatrix (Sum.elim w 0) = quadForm G.gCC w := by
  simp [quadForm, BlockMetric.toMatrix, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]

/-- **Block-LDLᵀ Factorization**: `G = L * diag(G_CC, S_F(G)) * Lᵀ` with `L = [[I, 0], [G_FC G_CC⁻¹, I]]`. -/
theorem blockMetric_ldl {r_C r_F : ℕ} (G : BlockMetric r_C r_F) (hCC : G.gCC.PosDef) :
    let L : Matrix (Fin r_C ⊕ Fin r_F) (Fin r_C ⊕ Fin r_F) ℝ := Matrix.fromBlocks 1 0 (G.gCFᵀ * G.gCC⁻¹) 1
    G.toMatrix = L * Matrix.fromBlocks G.gCC 0 0 G.schurF * Lᵀ := by
  intro L
  have huCC : IsUnit G.gCC.det := isUnit_iff_ne_zero.mpr (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hCC).ne'
  have hLT : Lᵀ = Matrix.fromBlocks 1 (G.gCC⁻¹ * G.gCF) 0 1 := by
    simp only [L, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, G.gCC_symm]
  have h12 : G.gCC * (G.gCC⁻¹ * G.gCF) = G.gCF := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv G.gCC huCC, Matrix.one_mul]
  have h21 : G.gCFᵀ * G.gCC⁻¹ * G.gCC = G.gCFᵀ := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul G.gCC huCC, Matrix.mul_one]
  have h22 : G.gCFᵀ * (G.gCC⁻¹ * G.gCF) + G.schurF = G.gFF := by rw [← Matrix.mul_assoc, BlockMetric.schurF, add_sub_cancel]
  rw [hLT, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [h12, h21, h22]; rfl

/-- **General-Rank Schur Determinant Factorization**: `det G = det G_CC * det S_F(G)`. -/
theorem blockMetric_det_eq_mul_schurF {r_C r_F : ℕ} (G : BlockMetric r_C r_F) (hCC : G.gCC.PosDef) :
    G.det = G.gCC.det * G.schurF.det := by
  rw [BlockMetric.det, blockMetric_ldl G hCC, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁]; simp only [Matrix.det_one]; ring

/-- **Limit-Free Completing-the-Square Identity**: `[w; v]ᵀ G [w; v] = (w + G_CC⁻¹ G_CF v)ᵀ G_CC (w + G_CC⁻¹ G_CF v) + vᵀ S_F(G) v`. -/
theorem quadForm_blockMetric_eq_add_schurF {r_C r_F : ℕ} (G : BlockMetric r_C r_F)
    (hCC : G.gCC.PosDef) (w : Fin r_C → ℝ) (v : Fin r_F → ℝ) :
    quadForm G.toMatrix (Sum.elim w v) = quadForm G.gCC (w + (G.gCC⁻¹ * G.gCF) *ᵥ v) + quadForm G.schurF v := by
  have hvec : (Matrix.fromBlocks (1 : Matrix (Fin r_C) (Fin r_C) ℝ) 0 (G.gCFᵀ * G.gCC⁻¹) 1)ᵀ *ᵥ Sum.elim w v =
      Sum.elim (w + (G.gCC⁻¹ * G.gCF) *ᵥ v) v := by
    simp [Matrix.fromBlocks_transpose, Matrix.transpose_nonsing_inv, G.gCC_symm, Matrix.fromBlocks_mulVec]
  rw [blockMetric_ldl G hCC, quadForm_congruence, hvec, quadForm_fromBlocks_diag]

lemma quadForm_schurF_le_toMatrix {r_C r_F : ℕ} (G : BlockMetric r_C r_F) (hCC : G.gCC.PosDef)
    (w : Fin r_C → ℝ) (v : Fin r_F → ℝ) : quadForm G.schurF v ≤ quadForm G.toMatrix (Sum.elim w v) := by
  rw [quadForm_blockMetric_eq_add_schurF G hCC w v]
  have hnn : 0 ≤ quadForm G.gCC (w + (G.gCC⁻¹ * G.gCF) *ᵥ v) := hCC.posSemidef.dotProduct_mulVec_nonneg _
  linarith

lemma quadForm_toMatrix_minimizer {r_C r_F : ℕ} (G : BlockMetric r_C r_F) (hCC : G.gCC.PosDef)
    (v : Fin r_F → ℝ) : quadForm G.toMatrix (Sum.elim (-((G.gCC⁻¹ * G.gCF) *ᵥ v)) v) = quadForm G.schurF v := by
  rw [quadForm_blockMetric_eq_add_schurF G hCC, neg_add_cancel]; simp [quadForm]

/-- **Block Positive-Definiteness Equivalence**: `G.IsPD ↔ G.toMatrix.PosDef`. -/
theorem blockMetric_isPD_iff_toMatrix_posDef {r_C r_F : ℕ} (G : BlockMetric r_C r_F) :
    G.IsPD ↔ G.toMatrix.PosDef := by
  constructor
  · rintro ⟨hCC, hSF⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos G.toMatrix_isHermitian fun u hu => ?_
    simp only [star_trivial]
    have hu_eq : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by ext s; cases s <;> rfl
    change 0 < quadForm G.toMatrix u; rw [← hu_eq, quadForm_blockMetric_eq_add_schurF G hCC]
    by_cases hv : u ∘ Sum.inr = 0
    · have hw : u ∘ Sum.inl ≠ 0 := fun hw => hu <| funext fun s => by cases s with | inl i => exact congrFun hw i | inr j => exact congrFun hv j
      simpa [hv, quadForm, star_trivial] using hCC.dotProduct_mulVec_pos hw
    · have hSpos : 0 < quadForm G.schurF (u ∘ Sum.inr) := by simpa [quadForm, star_trivial] using hSF.dotProduct_mulVec_pos hv
      have hCnn : 0 ≤ quadForm G.gCC (u ∘ Sum.inl + (G.gCC⁻¹ * G.gCF) *ᵥ (u ∘ Sum.inr)) := hCC.posSemidef.dotProduct_mulVec_nonneg _
      linarith
  · intro hPD
    have hCC : G.gCC.PosDef := posDef_of_quad_pos G.gCC_isHermitian fun w hw => by
      have hpos := hPD.dotProduct_mulVec_pos (show Sum.elim w (0 : Fin r_F → ℝ) ≠ 0 from fun h0 => hw <| funext fun i => congrFun h0 (Sum.inl i))
      change 0 < quadForm G.gCC w; rw [← quadForm_toMatrix_inl G w]; simpa [quadForm, star_trivial] using hpos
    refine ⟨hCC, posDef_of_quad_pos G.schurF_isHermitian fun v hv => ?_⟩
    have hpos := hPD.dotProduct_mulVec_pos (show Sum.elim (-((G.gCC⁻¹ * G.gCF) *ᵥ v)) v ≠ 0 from fun h0 => hv <| funext fun j => congrFun h0 (Sum.inr j))
    change 0 < quadForm G.schurF v; rw [← quadForm_toMatrix_minimizer G hCC v]; simpa [quadForm, star_trivial] using hpos

/-- **Limit-Free Schur-Complement Transfer of Relative Loewner Order**:
`RelLower G₁.toMatrix G₂.toMatrix ρ` (`0 ≤ ρ`) immediately implies `RelLower G₁.gCC G₂.gCC ρ`
and `RelLower G₁.schurF G₂.schurF ρ` via the algebraic minimizer of `G₂`. -/
theorem relLower_toMatrix_implies_blocks {r_C r_F : ℕ} {G₁ G₂ : BlockMetric r_C r_F} {ρ : ℝ}
    (hCC₁ : G₁.gCC.PosDef) (hCC₂ : G₂.gCC.PosDef) (hρ : 0 ≤ ρ)
    (hrel : RelLower G₁.toMatrix G₂.toMatrix ρ) :
    RelLower G₁.gCC G₂.gCC ρ ∧ RelLower G₁.schurF G₂.schurF ρ := by
  refine ⟨fun w => by simpa only [quadForm_toMatrix_inl] using hrel (Sum.elim w 0), fun v => ?_⟩
  let w₂ : Fin r_C → ℝ := -((G₂.gCC⁻¹ * G₂.gCF) *ᵥ v)
  calc ρ * quadForm G₁.schurF v
      ≤ ρ * quadForm G₁.toMatrix (Sum.elim w₂ v) := mul_le_mul_of_nonneg_left (quadForm_schurF_le_toMatrix G₁ hCC₁ w₂ v) hρ
    _ ≤ quadForm G₂.toMatrix (Sum.elim w₂ v) := hrel (Sum.elim w₂ v)
    _ = quadForm G₂.schurF v := quadForm_toMatrix_minimizer G₂ hCC₂ v

/-! ## Section 2 — Block Lower-Triangular Borel-Scaling Congruence & Loewner-Break Witness -/

/-- Block lower-triangular Borel-scaling matrix `A = [[A_CC, 0], [L_FC, A_FF]]`. -/
def borelBlock {r_C r_F : ℕ} (A_CC : Matrix (Fin r_C) (Fin r_C) ℝ)
    (L_FC : Matrix (Fin r_F) (Fin r_C) ℝ) (A_FF : Matrix (Fin r_F) (Fin r_F) ℝ) :
    Matrix (Fin r_C ⊕ Fin r_F) (Fin r_C ⊕ Fin r_F) ℝ := Matrix.fromBlocks A_CC 0 L_FC A_FF

/-- Congruence `G' = A * G * Aᵀ` under `A = borelBlock A_CC L_FC A_FF`. -/
def BlockMetric.congruence {r_C r_F : ℕ} (G : BlockMetric r_C r_F)
    (A_CC : Matrix (Fin r_C) (Fin r_C) ℝ) (L_FC : Matrix (Fin r_F) (Fin r_C) ℝ)
    (A_FF : Matrix (Fin r_F) (Fin r_F) ℝ) : BlockMetric r_C r_F :=
  BlockMetric.ofSymm (borelBlock A_CC L_FC A_FF * G.toMatrix * (borelBlock A_CC L_FC A_FF)ᵀ)
    (by simp [Matrix.transpose_mul, G.toMatrix_transpose, Matrix.mul_assoc])

lemma BlockMetric.toMatrix_congruence {r_C r_F : ℕ} (G : BlockMetric r_C r_F)
    (A_CC : Matrix (Fin r_C) (Fin r_C) ℝ) (L_FC : Matrix (Fin r_F) (Fin r_C) ℝ)
    (A_FF : Matrix (Fin r_F) (Fin r_F) ℝ) :
    (G.congruence A_CC L_FC A_FF).toMatrix =
      borelBlock A_CC L_FC A_FF * G.toMatrix * (borelBlock A_CC L_FC A_FF)ᵀ := BlockMetric.toMatrix_ofSymm _ _

private lemma congruence_posDef_of_det_ne_zero {r : ℕ} {G A : Matrix (Fin r) (Fin r) ℝ}
    (hG : G.PosDef) (hA : A.det ≠ 0) : (A * G * Aᵀ).PosDef := by
  have hGT : Gᵀ = G := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  have huAT : IsUnit Aᵀ.det := isUnit_iff_ne_zero.mpr (by simpa [Matrix.det_transpose] using hA)
  refine posDef_of_quad_pos (isHermitian_of_transpose_eq <| by simp [Matrix.transpose_mul, hGT, Matrix.mul_assoc]) fun u hu => ?_
  have hATu : Aᵀ *ᵥ u ≠ 0 := fun h0 => hu <| by
    rw [← Matrix.one_mulVec u, ← Matrix.nonsing_inv_mul Aᵀ huAT, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  change 0 < quadForm (A * G * Aᵀ) u; rw [quadForm_congruence]; simpa [quadForm, star_trivial] using hG.dotProduct_mulVec_pos hATu

/-- **General-Rank Exact Borel-Scaling & Shear-Cancellation Theorem**:
for ANY invertible `A_CC`, ANY `A_FF`, and ANY arbitrary shear `L_FC`, `G' = A G Aᵀ` satisfies
`(G')_CC = A_CC G_CC A_CCᵀ`, `S_F(G') = A_FF S_F(G) A_FFᵀ` (completely independent of `L_FC`),
and `det G' = (det A_CC)² (det A_FF)² det G`. -/
theorem borel_congruence_exact_invariants {r_C r_F : ℕ} (G : BlockMetric r_C r_F)
    (A_CC : Matrix (Fin r_C) (Fin r_C) ℝ) (L_FC : Matrix (Fin r_F) (Fin r_C) ℝ)
    (A_FF : Matrix (Fin r_F) (Fin r_F) ℝ) (hCC : G.gCC.PosDef) (hAC : A_CC.det ≠ 0) :
    let G' := G.congruence A_CC L_FC A_FF
    G'.gCC = A_CC * G.gCC * A_CCᵀ ∧ G'.gCC.PosDef ∧
    G'.schurF = A_FF * G.schurF * A_FFᵀ ∧ G'.det = A_CC.det ^ 2 * A_FF.det ^ 2 * G.det := by
  intro G'
  have huAC : IsUnit A_CC.det := isUnit_iff_ne_zero.mpr hAC
  let C' := A_CC * G.gCC * A_CCᵀ; let S' := A_FF * G.schurF * A_FFᵀ
  let K := (L_FC + A_FF * (G.gCFᵀ * G.gCC⁻¹)) * A_CC⁻¹
  let L : Matrix (Fin r_C ⊕ Fin r_F) (Fin r_C ⊕ Fin r_F) ℝ := Matrix.fromBlocks 1 0 (G.gCFᵀ * G.gCC⁻¹) 1
  let L' : Matrix (Fin r_C ⊕ Fin r_F) (Fin r_C ⊕ Fin r_F) ℝ := Matrix.fromBlocks 1 0 K 1
  let B : Matrix (Fin r_C ⊕ Fin r_F) (Fin r_C ⊕ Fin r_F) ℝ := Matrix.fromBlocks A_CC 0 0 A_FF
  have hAL : borelBlock A_CC L_FC A_FF * L = L' * B := by
    rw [borelBlock, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A_CC huAC, Matrix.mul_one]
  have hG'mat : G'.toMatrix = Matrix.fromBlocks C' (C' * Kᵀ) (K * C') (K * C' * Kᵀ + S') := by
    have hldl : G.toMatrix = L * Matrix.fromBlocks G.gCC 0 0 G.schurF * Lᵀ := blockMetric_ldl G hCC
    calc G'.toMatrix
        = (borelBlock A_CC L_FC A_FF * L) * Matrix.fromBlocks G.gCC 0 0 G.schurF * (borelBlock A_CC L_FC A_FF * L)ᵀ := by
            rw [BlockMetric.toMatrix_congruence, hldl]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = L' * (B * Matrix.fromBlocks G.gCC 0 0 G.schurF * Bᵀ) * L'ᵀ := by rw [hAL]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = L' * Matrix.fromBlocks C' 0 0 S' * L'ᵀ := by
            rw [show B * Matrix.fromBlocks G.gCC 0 0 G.schurF * Bᵀ = Matrix.fromBlocks C' 0 0 S' by
              simp [B, C', S', Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]]
      _ = Matrix.fromBlocks C' (C' * Kᵀ) (K * C') (K * C' * Kᵀ + S') := by simp [L', Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have hgCC : G'.gCC = C' := by ext i j; simpa [BlockMetric.toMatrix] using congrFun (congrFun hG'mat (Sum.inl i)) (Sum.inl j)
  have hgCF : G'.gCF = C' * Kᵀ := by ext i j; simpa [BlockMetric.toMatrix] using congrFun (congrFun hG'mat (Sum.inl i)) (Sum.inr j)
  have hgFF : G'.gFF = K * C' * Kᵀ + S' := by ext i j; simpa [BlockMetric.toMatrix] using congrFun (congrFun hG'mat (Sum.inr i)) (Sum.inr j)
  have hC'PD : C'.PosDef := congruence_posDef_of_det_ne_zero hCC hAC
  have hSchur : G'.schurF = S' := by
    unfold BlockMetric.schurF
    have hCFT : (C' * Kᵀ)ᵀ = K * C' := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.isHermitian_iff_isSymm.mp hC'PD.isHermitian]
    rw [hgFF, hgCF, hgCC, hCFT, Matrix.mul_assoc K C' C'⁻¹,
      Matrix.mul_nonsing_inv C' (isUnit_iff_ne_zero.mpr (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hC'PD).ne'), Matrix.mul_one, Matrix.mul_assoc K C' Kᵀ, add_sub_cancel_left]
  have hDet : G'.det = A_CC.det ^ 2 * A_FF.det ^ 2 * G.det := by
    rw [BlockMetric.det, BlockMetric.det, BlockMetric.toMatrix_congruence, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose, borelBlock, Matrix.det_fromBlocks_zero₁₂]; ring
  exact ⟨hgCC, hgCC ▸ hC'PD, hSchur, hDet⟩

/-- **General-Rank Sequential Schur-Quotient Order** `G₁ ⪯_Schur(ρ_C, ρ_F) G₂`. -/
def GeneralSeqSchurLower {r_C r_F : ℕ} (G₁ G₂ : BlockMetric r_C r_F) (ρ_C ρ_F : ℝ) : Prop :=
  RelLower G₁.gCC G₂.gCC ρ_C ∧ RelLower G₁.schurF G₂.schurF ρ_F ∧ ρ_C ^ r_C * ρ_F ^ r_F * G₁.det ≤ G₂.det

lemma generalSeqSchurLower_refl {r_C r_F : ℕ} (G : BlockMetric r_C r_F) : GeneralSeqSchurLower G G 1 1 :=
  ⟨relLower_refl G.gCC, relLower_refl G.schurF, by simp⟩

lemma generalSeqSchurLower_trans {r_C r_F : ℕ} {G₁ G₂ G₃ : BlockMetric r_C r_F} {ρC₁ ρF₁ ρC₂ ρF₂ : ℝ}
    (h12 : GeneralSeqSchurLower G₁ G₂ ρC₁ ρF₁) (h23 : GeneralSeqSchurLower G₂ G₃ ρC₂ ρF₂)
    (hC₂ : 0 ≤ ρC₂) (hF₂ : 0 ≤ ρF₂) : GeneralSeqSchurLower G₁ G₃ (ρC₁ * ρC₂) (ρF₁ * ρF₂) := by
  refine ⟨relLower_trans h12.1 h23.1 hC₂, relLower_trans h12.2.1 h23.2.1 hF₂, ?_⟩
  have hnn : 0 ≤ ρC₂ ^ r_C * ρF₂ ^ r_F := mul_nonneg (pow_nonneg hC₂ _) (pow_nonneg hF₂ _)
  calc (ρC₁ * ρC₂) ^ r_C * (ρF₁ * ρF₂) ^ r_F * G₁.det
      = (ρC₂ ^ r_C * ρF₂ ^ r_F) * (ρC₁ ^ r_C * ρF₁ ^ r_F * G₁.det) := by rw [mul_pow, mul_pow]; ring
    _ ≤ (ρC₂ ^ r_C * ρF₂ ^ r_F) * G₂.det := mul_le_mul_of_nonneg_left h12.2.2 hnn
    _ ≤ G₃.det := h23.2.2

/-- Automatic derivation of `GeneralSeqSchurLower` via `blockMetric_det_eq_mul_schurF` and `relLower_det_transfer`. -/
theorem generalSeqSchurLower_of_blocks {r_C r_F : ℕ} {G₁ G₂ : BlockMetric r_C r_F} {ρ_C ρ_F : ℝ}
    (hG₁ : G₁.IsPD) (hCpos : 0 < ρ_C) (hFnn : 0 ≤ ρ_F)
    (hC : RelLower G₁.gCC G₂.gCC ρ_C) (hF : RelLower G₁.schurF G₂.schurF ρ_F) :
    GeneralSeqSchurLower G₁ G₂ ρ_C ρ_F := by
  have hCC₂ : G₂.gCC.PosDef := relLower_posDef hG₁.1 G₂.gCC_isHermitian hCpos hC
  have hdC := relLower_det_transfer hG₁.1 G₂.gCC_isHermitian hCpos.le hC
  have hdF := relLower_det_transfer hG₁.2 G₂.schurF_isHermitian hFnn hF
  have hnnC : 0 ≤ ρ_C ^ r_C * G₁.gCC.det := mul_nonneg (pow_nonneg hCpos.le _) (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hG₁.1).le
  have hnnF : 0 ≤ ρ_F ^ r_F * G₁.schurF.det := mul_nonneg (pow_nonneg hFnn _) (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hG₁.2).le
  refine ⟨hC, hF, ?_⟩
  rw [blockMetric_det_eq_mul_schurF G₁ hG₁.1, blockMetric_det_eq_mul_schurF G₂ hCC₂]
  linarith [mul_le_mul hdC hdF hnnF (le_trans hnnC hdC)]

/-- Pure unit Borel shear `A = [[I, 0], [L_FC, I]]` preserves `gCC`, `schurF`, `det`, and `GeneralSeqSchurLower G G' 1 1`. -/
theorem borel_shear_exact_invariants {r_C r_F : ℕ} (G : BlockMetric r_C r_F)
    (L_FC : Matrix (Fin r_F) (Fin r_C) ℝ) (hCC : G.gCC.PosDef) :
    let G' := G.congruence 1 L_FC 1
    G'.gCC = G.gCC ∧ G'.schurF = G.schurF ∧ G'.det = G.det ∧ GeneralSeqSchurLower G G' 1 1 := by
  intro G'
  have hinv := borel_congruence_exact_invariants G 1 L_FC 1 hCC (by simp)
  simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.det_one, one_pow, one_mul] at hinv
  exact ⟨hinv.1, hinv.2.2.1, hinv.2.2.2,
    ⟨by rw [hinv.1]; exact relLower_refl G.gCC, by rw [hinv.2.2.1]; exact relLower_refl G.schurF, by rw [hinv.2.2.2]; simp⟩⟩

/-- **General-Rank Borel Shear Breaks Full Loewner Order Yet Preserves Sequential Schur Order**:
for ANY `r_C, r_F : ℕ` and ANY nonzero `L_FC`, on `G_id = I`, `G' = A G_id Aᵀ` preserves
`GeneralSeqSchurLower G_id G' 1 1` yet STRICTLY BREAKS `¬ RelLower G_id.toMatrix G'.toMatrix 1`. -/
theorem borel_shear_breaks_loewner_general {r_C r_F : ℕ} (L_FC : Matrix (Fin r_F) (Fin r_C) ℝ) (hL : L_FC ≠ 0) :
    let G_id := BlockMetric.id r_C r_F
    let G' := G_id.congruence 1 L_FC 1
    G_id.IsPD ∧ GeneralSeqSchurLower G_id G' 1 1 ∧ ¬ RelLower G_id.toMatrix G'.toMatrix 1 := by
  intro G_id G'
  have hPD : G_id.IsPD := BlockMetric.id_isPD r_C r_F
  refine ⟨hPD, (borel_shear_exact_invariants G_id L_FC hPD.1).2.2.2, fun hrel => ?_⟩
  have ⟨i, j, hij⟩ : ∃ i : Fin r_F, ∃ j : Fin r_C, L_FC i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hL (Matrix.ext fun i j => hall i j)
  let v : Fin r_F → ℝ := Pi.single i 1
  let z : Fin r_C → ℝ := L_FCᵀ *ᵥ v
  have hzj : z j = L_FC i j := by simp [z, v]
  have hz_pos : 0 < z ⬝ᵥ z := by
    simpa [dotProduct] using lt_of_lt_of_le (by rw [hzj]; exact mul_self_pos.mpr hij)
      (Finset.single_le_sum (fun k _ => mul_self_nonneg (z k)) (Finset.mem_univ j))
  have hAT : (borelBlock (1 : Matrix (Fin r_C) (Fin r_C) ℝ) L_FC 1)ᵀ *ᵥ Sum.elim (-z) v = Sum.elim (0 : Fin r_C → ℝ) v := by
    simp [borelBlock, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec, z]
  have hq := hrel (Sum.elim (-z) v)
  rw [BlockMetric.toMatrix_congruence, quadForm_congruence, hAT, BlockMetric.toMatrix_id] at hq
  simp only [quadForm, Matrix.one_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, neg_mul_neg, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, one_mul] at hq
  change z ⬝ᵥ z + v ⬝ᵥ v ≤ v ⬝ᵥ v at hq; linarith

/-! ## Section 3 — Shear-Adapted Defect Perturbation & `GeneralSeqSchurMorphism` Closure -/

def BlockMetric.addSymm {r_C r_F : ℕ} (G : BlockMetric r_C r_F)
    (E : Matrix (Fin r_C ⊕ Fin r_F) (Fin r_C ⊕ Fin r_F) ℝ) (hE : Eᵀ = E) : BlockMetric r_C r_F :=
  BlockMetric.ofSymm (G.toMatrix + E) (by rw [Matrix.transpose_add, G.toMatrix_transpose, hE])
lemma BlockMetric.toMatrix_addSymm {r_C r_F : ℕ} (G : BlockMetric r_C r_F)
    (E : Matrix (Fin r_C ⊕ Fin r_F) (Fin r_C ⊕ Fin r_F) ℝ) (hE : Eᵀ = E) :
    (G.addSymm E hE).toMatrix = G.toMatrix + E := BlockMetric.toMatrix_ofSymm _ _

/-- **Shear-Adapted Defect Perturbation Theorem**:
for any `G₁.IsPD`, invertible `A_CC, A_FF`, arbitrary shear `L_FC`, and symmetric defect `E` with
`|uᵀ E u| ≤ ε uᵀ (A G₁ Aᵀ) u` (`0 ≤ ε < 1`), `G₂ := A G₁ Aᵀ + E` obeys bilateral Loewner bounds,
coarse-block lower bound, fine Schur-complement lower bound, and preserves `IsPD`. -/
theorem shear_adapted_defect_schur_bounds {r_C r_F : ℕ} (G₁ : BlockMetric r_C r_F)
    (A_CC : Matrix (Fin r_C) (Fin r_C) ℝ) (L_FC : Matrix (Fin r_F) (Fin r_C) ℝ)
    (A_FF : Matrix (Fin r_F) (Fin r_F) ℝ) (E : Matrix (Fin r_C ⊕ Fin r_F) (Fin r_C ⊕ Fin r_F) ℝ) (ε : ℝ)
    (hG₁ : G₁.IsPD) (hAC : A_CC.det ≠ 0) (hAF : A_FF.det ≠ 0) (hE_symm : Eᵀ = E) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hE_bound : ∀ u, |quadForm E u| ≤ ε * quadForm (G₁.congruence A_CC L_FC A_FF).toMatrix u) :
    let G_bar := G₁.congruence A_CC L_FC A_FF
    let G₂ := G_bar.addSymm E hE_symm
    RelLower G_bar.toMatrix G₂.toMatrix (1 - ε) ∧ RelLower G₂.toMatrix G_bar.toMatrix (1 + ε)⁻¹ ∧
    (∀ u, quadForm G₂.toMatrix u ≤ (1 + ε) * quadForm G_bar.toMatrix u) ∧
    RelLower (A_CC * G₁.gCC * A_CCᵀ) G₂.gCC (1 - ε) ∧
    RelLower (A_FF * G₁.schurF * A_FFᵀ) G₂.schurF (1 - ε) ∧ G₂.IsPD := by
  intro G_bar G₂
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hinv := borel_congruence_exact_invariants G₁ A_CC L_FC A_FF hG₁.1 hAC
  have hSF_bar_PD : G_bar.schurF.PosDef := hinv.2.2.1 ▸ congruence_posDef_of_det_ne_zero hG₁.2 hAF
  have hLow : RelLower G_bar.toMatrix G₂.toMatrix (1 - ε) := fun u => by
    rw [BlockMetric.toMatrix_addSymm, quadForm_add]; linarith [(abs_le.mp (hE_bound u)).1]
  have hUp : ∀ u, quadForm G₂.toMatrix u ≤ (1 + ε) * quadForm G_bar.toMatrix u := fun u => by
    rw [BlockMetric.toMatrix_addSymm, quadForm_add]; linarith [(abs_le.mp (hE_bound u)).2]
  have hUpRel : RelLower G₂.toMatrix G_bar.toMatrix (1 + ε)⁻¹ := fun u => by
    have hmul := mul_le_mul_of_nonneg_left (hUp u) (inv_nonneg.mpr h1p.le)
    rwa [← mul_assoc, inv_mul_cancel₀ h1p.ne', one_mul] at hmul
  have hCC₂_PD : G₂.gCC.PosDef := relLower_posDef hinv.2.1 G₂.gCC_isHermitian h1m fun w => by
    simpa only [quadForm_toMatrix_inl] using hLow (Sum.elim w 0)
  have hBlocks := relLower_toMatrix_implies_blocks hinv.2.1 hCC₂_PD h1m.le hLow
  have hSF₂_PD : G₂.schurF.PosDef := relLower_posDef hSF_bar_PD G₂.schurF_isHermitian h1m hBlocks.2
  exact ⟨hLow, hUpRel, hUp, hinv.1 ▸ hBlocks.1, hinv.2.2.1 ▸ hBlocks.2, ⟨hCC₂_PD, hSF₂_PD⟩⟩

/-- **General-Rank Sequential Schur-Quotient Semigroupoid Morphism** `G₁ → G₂`. -/
structure GeneralSeqSchurMorphism {r_C r_F : ℕ} (G₁ G₂ : BlockMetric r_C r_F) (ρ_C ρ_F : ℝ) : Type where
  rhoC_pos : 0 < ρ_C
  rhoF_pos : 0 < ρ_F
  order : GeneralSeqSchurLower G₁ G₂ ρ_C ρ_F

namespace GeneralSeqSchurMorphism

def id {r_C r_F : ℕ} (G : BlockMetric r_C r_F) : GeneralSeqSchurMorphism G G 1 1 :=
  ⟨zero_lt_one, zero_lt_one, generalSeqSchurLower_refl G⟩
def comp {r_C r_F : ℕ} {G₁ G₂ G₃ : BlockMetric r_C r_F} {ρC₁ ρF₁ ρC₂ ρF₂ : ℝ}
    (M₁₂ : GeneralSeqSchurMorphism G₁ G₂ ρC₁ ρF₁) (M₂₃ : GeneralSeqSchurMorphism G₂ G₃ ρC₂ ρF₂) :
    GeneralSeqSchurMorphism G₁ G₃ (ρC₁ * ρC₂) (ρF₁ * ρF₂) :=
  ⟨mul_pos M₁₂.rhoC_pos M₂₃.rhoC_pos, mul_pos M₁₂.rhoF_pos M₂₃.rhoF_pos,
   generalSeqSchurLower_trans M₁₂.order M₂₃.order M₂₃.rhoC_pos.le M₂₃.rhoF_pos.le⟩
def reparam {r_C r_F : ℕ} {G₁ G₂ : BlockMetric r_C r_F} {ρC₁ ρF₁ ρC₂ ρF₂ : ℝ}
    (hC : ρC₁ = ρC₂) (hF : ρF₁ = ρF₂) (M : GeneralSeqSchurMorphism G₁ G₂ ρC₁ ρF₁) :
    GeneralSeqSchurMorphism G₁ G₂ ρC₂ ρF₂ := ⟨hC ▸ M.rhoC_pos, hF ▸ M.rhoF_pos, hC ▸ hF ▸ M.order⟩
def ofRelLower {r_C r_F : ℕ} {G₁ G₂ : BlockMetric r_C r_F} {ρ : ℝ}
    (hG₁ : G₁.IsPD) (hρ : 0 < ρ) (hrel : RelLower G₁.toMatrix G₂.toMatrix ρ) : GeneralSeqSchurMorphism G₁ G₂ ρ ρ :=
  ⟨hρ, hρ, by
    have hCC₂ : G₂.gCC.PosDef := relLower_posDef hG₁.1 G₂.gCC_isHermitian hρ fun w => by
      simpa only [quadForm_toMatrix_inl] using hrel (Sum.elim w 0)
    have hb := relLower_toMatrix_implies_blocks hG₁.1 hCC₂ hρ.le hrel
    exact generalSeqSchurLower_of_blocks hG₁ hρ hρ.le hb.1 hb.2⟩
/-- Construct a `GeneralSeqSchurMorphism` from any invertible block Borel-scaling congruence
`A = [[A_CC, 0], [L_FC, A_FF]]` plus any shear-adapted symmetric defect `E` (`0 ≤ ε < 1`). -/
def ofBorelScalingWithDefect {r_C r_F : ℕ} (G₁ : BlockMetric r_C r_F)
    (A_CC : Matrix (Fin r_C) (Fin r_C) ℝ) (L_FC : Matrix (Fin r_F) (Fin r_C) ℝ)
    (A_FF : Matrix (Fin r_F) (Fin r_F) ℝ) (E : Matrix (Fin r_C ⊕ Fin r_F) (Fin r_C ⊕ Fin r_F) ℝ)
    (ρ_C ρ_F ε : ℝ) (hG₁ : G₁.IsPD) (hAC : A_CC.det ≠ 0) (hAF : A_FF.det ≠ 0) (hCpos : 0 < ρ_C) (hFpos : 0 < ρ_F)
    (hC : RelLower G₁.gCC (A_CC * G₁.gCC * A_CCᵀ) ρ_C) (hF : RelLower G₁.schurF (A_FF * G₁.schurF * A_FFᵀ) ρ_F)
    (hE_symm : Eᵀ = E) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hE_bound : ∀ u, |quadForm E u| ≤ ε * quadForm (G₁.congruence A_CC L_FC A_FF).toMatrix u) :
    GeneralSeqSchurMorphism G₁ ((G₁.congruence A_CC L_FC A_FF).addSymm E hE_symm) (ρ_C * (1 - ε)) (ρ_F * (1 - ε)) :=
  ⟨mul_pos hCpos (by linarith), mul_pos hFpos (by linarith), by
    have hdef := shear_adapted_defect_schur_bounds G₁ A_CC L_FC A_FF E ε hG₁ hAC hAF hE_symm hε0 hε1 hE_bound
    have h1m : 0 < 1 - ε := by linarith
    exact generalSeqSchurLower_of_blocks hG₁ (mul_pos hCpos h1m) (mul_pos hFpos h1m).le
      (relLower_trans hC hdef.2.2.2.1 h1m.le) (relLower_trans hF hdef.2.2.2.2.1 h1m.le)⟩
theorem preserves_isPD {r_C r_F : ℕ} {G₁ G₂ : BlockMetric r_C r_F} {ρ_C ρ_F : ℝ}
    (M : GeneralSeqSchurMorphism G₁ G₂ ρ_C ρ_F) (hG₁ : G₁.IsPD) : G₂.IsPD :=
  ⟨relLower_posDef hG₁.1 G₂.gCC_isHermitian M.rhoC_pos M.order.1,
   relLower_posDef hG₁.2 G₂.schurF_isHermitian M.rhoF_pos M.order.2.1⟩
theorem gCC_growth {r_C r_F : ℕ} {G₁ G₂ : BlockMetric r_C r_F} {ρ_C ρ_F : ℝ}
    (M : GeneralSeqSchurMorphism G₁ G₂ ρ_C ρ_F) : RelLower G₁.gCC G₂.gCC ρ_C := M.order.1
theorem schurF_growth {r_C r_F : ℕ} {G₁ G₂ : BlockMetric r_C r_F} {ρ_C ρ_F : ℝ}
    (M : GeneralSeqSchurMorphism G₁ G₂ ρ_C ρ_F) : RelLower G₁.schurF G₂.schurF ρ_F := M.order.2.1
theorem det_growth {r_C r_F : ℕ} {G₁ G₂ : BlockMetric r_C r_F} {ρ_C ρ_F : ℝ}
    (M : GeneralSeqSchurMorphism G₁ G₂ ρ_C ρ_F) : ρ_C ^ r_C * ρ_F ^ r_F * G₁.det ≤ G₂.det := M.order.2.2
def chain {r_C r_F : ℕ} (G : ℕ → BlockMetric r_C r_F) (ρ_C ρ_F : ℕ → ℝ) :
    (N : ℕ) → (∀ t < N, GeneralSeqSchurMorphism (G t) (G (t + 1)) (ρ_C t) (ρ_F t)) →
      GeneralSeqSchurMorphism (G 0) (G N) (∏ t ∈ Finset.range N, ρ_C t) (∏ t ∈ Finset.range N, ρ_F t)
  | 0, _ => reparam (Finset.prod_range_zero ρ_C).symm (Finset.prod_range_zero ρ_F).symm (id (G 0))
  | N + 1, M => reparam (Finset.prod_range_succ ρ_C N).symm (Finset.prod_range_succ ρ_F N).symm
      ((chain G ρ_C ρ_F N (fun t ht => M t (Nat.lt_succ_of_lt ht))).comp (M N (Nat.lt_succ_self N)))

end GeneralSeqSchurMorphism

/-- **General-Rank Transitive Sequential Schur Semigroupoid Closure** across arbitrary finite chains. -/
theorem generalSeqSchur_chain_closure {r_C r_F : ℕ}
    (G : ℕ → BlockMetric r_C r_F) (ρ_C ρ_F : ℕ → ℝ) (N : ℕ) (hG0 : (G 0).IsPD)
    (M : ∀ t < N, GeneralSeqSchurMorphism (G t) (G (t + 1)) (ρ_C t) (ρ_F t)) :
    (G N).IsPD ∧ RelLower (G 0).gCC (G N).gCC (∏ t ∈ Finset.range N, ρ_C t) ∧
    RelLower (G 0).schurF (G N).schurF (∏ t ∈ Finset.range N, ρ_F t) ∧
    (∏ t ∈ Finset.range N, ρ_C t ^ r_C * ρ_F t ^ r_F) * (G 0).det ≤ (G N).det := by
  let Mc := GeneralSeqSchurMorphism.chain G ρ_C ρ_F N M
  refine ⟨Mc.preserves_isPD hG0, Mc.gCC_growth, Mc.schurF_growth, ?_⟩
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow]; exact Mc.det_growth

/-! ## Section 4 — Concrete `r = 3` (`r_C = 2, r_F = 1`) Nonzero-Shear, Nonzero-Defect Witness -/

def witnessBlockMetric : BlockMetric 2 1 := BlockMetric.id 2 1
def witnessACC : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 3]]
def witnessAFF : Matrix (Fin 1) (Fin 1) ℝ := ![![5]]
def witnessLFC : Matrix (Fin 1) (Fin 2) ℝ := ![![3, 4]]
def witnessDefectDiag : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.diagonal (Sum.elim ![-1 / 5, 1 / 5] ![-1 / 5])
/-- Nonzero indefinite shear-adapted defect `E = A * D_E * Aᵀ` at relative budget `ε = 1 / 5`. -/
def witnessDefect : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  borelBlock witnessACC witnessLFC witnessAFF * witnessDefectDiag * (borelBlock witnessACC witnessLFC witnessAFF)ᵀ
lemma witnessDefect_symm : witnessDefectᵀ = witnessDefect := by
  simp [witnessDefect, witnessDefectDiag, Matrix.transpose_mul, Matrix.mul_assoc]
lemma witnessDefect_bound (u : Fin 2 ⊕ Fin 1 → ℝ) :
    |quadForm witnessDefect u| ≤
      (1 / 5 : ℝ) * quadForm (witnessBlockMetric.congruence witnessACC witnessLFC witnessAFF).toMatrix u := by
  let z : Fin 2 ⊕ Fin 1 → ℝ := (borelBlock witnessACC witnessLFC witnessAFF)ᵀ *ᵥ u
  have h1 : quadForm witnessDefect u = quadForm witnessDefectDiag z := quadForm_congruence _ _ u
  have h2 : quadForm (witnessBlockMetric.congruence witnessACC witnessLFC witnessAFF).toMatrix u =
      quadForm (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) z := by
    rw [BlockMetric.toMatrix_congruence, quadForm_congruence, witnessBlockMetric, BlockMetric.toMatrix_id]
  rw [h1, h2]
  have hzE : quadForm witnessDefectDiag z =
      -(1 / 5) * z (Sum.inl 0) ^ 2 + (1 / 5) * z (Sum.inl 1) ^ 2 - (1 / 5) * z (Sum.inr 0) ^ 2 := by
    simp [quadForm, witnessDefectDiag, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
  have hzI : quadForm (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) z =
      z (Sum.inl 0) ^ 2 + z (Sum.inl 1) ^ 2 + z (Sum.inr 0) ^ 2 := by
    simp [quadForm, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
  rw [hzE, hzI, abs_le]; constructor <;> nlinarith [sq_nonneg (z (Sum.inl 0)), sq_nonneg (z (Sum.inl 1)), sq_nonneg (z (Sum.inr 0))]

/-- Concrete `r = 3` (`r_C = 2, r_F = 1`) `GeneralSeqSchurMorphism` with nonzero shear `L_FC`,
anisotropic scaling `A_CC = diag(2, 3), A_FF = [5]`, and nonzero shear-adapted defect `E`. -/
def witnessGeneralMorphism :
    GeneralSeqSchurMorphism witnessBlockMetric
      ((witnessBlockMetric.congruence witnessACC witnessLFC witnessAFF).addSymm
        witnessDefect witnessDefect_symm) (4 * (1 - 1 / 5)) (25 * (1 - 1 / 5)) :=
  GeneralSeqSchurMorphism.ofBorelScalingWithDefect witnessBlockMetric
    witnessACC witnessLFC witnessAFF witnessDefect 4 25 (1 / 5) (BlockMetric.id_isPD 2 1)
    (by rw [Matrix.det_fin_two]; norm_num [witnessACC]) (by rw [Matrix.det_fin_one]; norm_num [witnessAFF])
    (by norm_num) (by norm_num)
    (fun w => by
      rw [quadForm_congruence]; simp only [witnessBlockMetric, BlockMetric.id, quadForm, Matrix.one_mulVec]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_two]
      simp only [witnessACC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)])
    (fun v => by
      rw [quadForm_congruence]; simp only [witnessBlockMetric, BlockMetric.id, BlockMetric.schurF, Matrix.transpose_zero, Matrix.zero_mul, sub_zero, quadForm, Matrix.one_mulVec]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_one]
      simp only [witnessAFF, Matrix.cons_val_zero]; linarith)
    witnessDefect_symm (by norm_num) (by norm_num) witnessDefect_bound

/-- End-to-end verification on `witnessGeneralMorphism`: nonzero shear `L_FC ≠ 0`, nonzero defect
`E ≠ 0`, preserved `IsPD`, coarse/fine Schur Loewner gains `(16/5, 20)`, and `det` bound `1024/5`. -/
theorem witness_generalSeqSchur_test :
    let G₂ := (witnessBlockMetric.congruence witnessACC witnessLFC witnessAFF).addSymm witnessDefect witnessDefect_symm
    witnessLFC ≠ 0 ∧ witnessDefect ≠ 0 ∧ G₂.IsPD ∧ RelLower witnessBlockMetric.gCC G₂.gCC (16 / 5) ∧
    RelLower witnessBlockMetric.schurF G₂.schurF 20 ∧ (1024 / 5 : ℝ) * witnessBlockMetric.det ≤ G₂.det := by
  dsimp only
  have hL : witnessLFC ≠ 0 := fun h => by have h00 := congrFun (congrFun h 0) 0; simp [witnessLFC] at h00
  have hE : witnessDefect ≠ 0 := fun h => by
    have hq : quadForm witnessDefect (Sum.elim ![1, 0] (0 : Fin 1 → ℝ)) = 0 := by simp [h, quadForm]
    rw [witnessDefect, quadForm_congruence] at hq
    simp [borelBlock, witnessACC, witnessLFC, witnessAFF, witnessDefectDiag, Matrix.fromBlocks,
      quadForm, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two] at hq
  have hPD := witnessGeneralMorphism.preserves_isPD (BlockMetric.id_isPD 2 1)
  have hC := witnessGeneralMorphism.gCC_growth; have hF := witnessGeneralMorphism.schurF_growth; have hD := witnessGeneralMorphism.det_growth
  norm_num at hC hF hD; exact ⟨hL, hE, hPD, hC, hF, hD⟩

end
end
end Paper.Library.RatchetFlow.Semigroupoid.GeneralRankSeqSchur
