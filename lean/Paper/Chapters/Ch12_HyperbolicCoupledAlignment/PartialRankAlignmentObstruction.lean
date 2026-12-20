module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.HyperbolicCoupled.CoupledOptimizerSelfAlignment
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Paper.Chapters.Ch12_HyperbolicCoupledAlignment.PartialRankAlignmentObstruction

Chapter 12:
Partial Rank-Deficiency 1-Step Obstruction (`det(V₀ᵀ C₀) = 0 ∧ V₀ᵀ C₀ ≠ 0`) and
Exact Kernel-Subspace Schur-Complement Characterization of 1-Step Full-Rank Recovery.
-/

namespace Paper.Chapters.Ch12_HyperbolicCoupledAlignment.PartialRankAlignmentObstruction

open Matrix
open scoped BigOperators Matrix
open Paper.Library.RatchetFlow.HyperbolicCoupled.CoupledOptimizerSelfAlignment

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Exact 1-Step Pairing & Kernel-Subspace Schur Characterization -/

/-- **Exact 1-Step Coupled Pairing Identity**:
Under `CV₁ = coupledStep η 1 (C₀, V₀)`, `V₁ᵀ C₁ = V₀ᵀ C₀ + η • (C₀ᵀ C₀ + V₀ᵀ V₀) + η² • (V₀ᵀ C₀)ᵀ`. -/
theorem one_step_pairing_exact {m r : ℕ} (η : ℝ) (C₀ V₀ : Matrix (Fin m) (Fin r) ℝ) :
    let CV₁ := coupledStep η 1 (C₀, V₀)
    pairing CV₁.2 CV₁.1 =
      pairing V₀ C₀ + η • (gram C₀ + gram V₀) + η ^ 2 • (pairing V₀ C₀)ᵀ := by
  intro CV₁
  have hC1 : CV₁.1 = C₀ + η • V₀ := by simp [CV₁, coupledStep]
  have hV1 : CV₁.2 = V₀ + η • C₀ := by simp [CV₁, coupledStep]
  rw [pairing, hC1, hV1]
  simp only [gram, pairing, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_smul, sq]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Right-equivariance of `coupledStep η 1` and congruence of `pairing` under column basis change. -/
lemma coupledStep_right_equivariant {m r k : ℕ} (η : ℝ)
    (C₀ V₀ : Matrix (Fin m) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin k) ℝ) :
    let CV₁ := coupledStep η 1 (C₀, V₀)
    let CV₁' := coupledStep η 1 (C₀ * Q, V₀ * Q)
    CV₁'.1 = CV₁.1 * Q ∧ CV₁'.2 = CV₁.2 * Q ∧
      pairing CV₁'.2 CV₁'.1 = Qᵀ * pairing CV₁.2 CV₁.1 * Q := by
  intro CV₁ CV₁'
  have h1 : CV₁'.1 = CV₁.1 * Q := by simp [CV₁, CV₁', coupledStep, Matrix.add_mul, Matrix.smul_mul]
  have h2 : CV₁'.2 = CV₁.2 * Q := by simp [CV₁, CV₁', coupledStep, Matrix.add_mul, Matrix.smul_mul]
  exact ⟨h1, h2, by rw [pairing, h1, h2, Matrix.transpose_mul]; simp only [pairing, Matrix.mul_assoc]⟩

/-- Left-block (`Fin p`) column extraction from `Fin m × Fin (p + q)`. -/
def leftCols {m p q : ℕ} (X : Matrix (Fin m) (Fin (p + q)) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  X.submatrix id (fun i => finSumFinEquiv (Sum.inl i))

/-- Right-block (`Fin q`) column extraction from `Fin m × Fin (p + q)`. -/
def rightCols {m p q : ℕ} (X : Matrix (Fin m) (Fin (p + q)) ℝ) : Matrix (Fin m) (Fin q) ℝ :=
  X.submatrix id (fun j => finSumFinEquiv (Sum.inr j))

private lemma reindex_mul_eq_fromBlocks {m p q : ℕ} (X Y : Matrix (Fin m) (Fin (p + q)) ℝ) :
    (Xᵀ * Y).reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks
        ((leftCols X)ᵀ * leftCols Y) ((leftCols X)ᵀ * rightCols Y)
        ((rightCols X)ᵀ * leftCols Y) ((rightCols X)ᵀ * rightCols Y) := by
  ext a b; cases a <;> cases b <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      leftCols, rightCols, Matrix.fromBlocks]

/-- **Block Kernel-Subspace Schur-Complement Characterization of 1-Step Recovery**:
If the right `q`-column block lies in `ker(V₀ᵀ C₀)` (`V_Rᵀ C_K = 0`, `V_Kᵀ C_K = 0`), `η > 0`,
and `(gram (bonding (C₀, V₀))).PosDef`, then the kernel block `P₁_KK = η • (gram C_K + gram V_K)`
is strictly `PosDef`, `P₁.det = P₁_KK.det * (P₁_RR - P₁_RK * P₁_KK⁻¹ * P₁_KR).det`, and
`P₁.det ≠ 0 ↔ (P₁_RR - P₁_RK * P₁_KK⁻¹ * P₁_KR).det ≠ 0`. -/
theorem block_kernel_one_step_schur_iff {m p q : ℕ} {η : ℝ} (hη : 0 < η)
    (C₀ V₀ : Matrix (Fin m) (Fin (p + q)) ℝ)
    (hbond : (gram (bonding (C₀, V₀))).PosDef)
    (hker_RK : (leftCols V₀)ᵀ * rightCols C₀ = 0)
    (hker_KK : (rightCols V₀)ᵀ * rightCols C₀ = 0) :
    let C_R := leftCols C₀; let C_K := rightCols C₀
    let V_R := leftCols V₀; let V_K := rightCols V₀
    let P₁ := pairing (coupledStep η 1 (C₀, V₀)).2 (coupledStep η 1 (C₀, V₀)).1
    let P₁_RR := V_Rᵀ * C_R + η • (gram C_R + gram V_R) + η ^ 2 • (V_Rᵀ * C_R)ᵀ
    let P₁_RK := η • (C_Rᵀ * C_K + V_Rᵀ * V_K) + η ^ 2 • (V_Kᵀ * C_R)ᵀ
    let P₁_KR := V_Kᵀ * C_R + η • (C_Kᵀ * C_R + V_Kᵀ * V_R)
    let P₁_KK := η • (gram C_K + gram V_K)
    P₁.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
        Matrix.fromBlocks P₁_RR P₁_RK P₁_KR P₁_KK ∧
      P₁_KK.PosDef ∧ 0 < P₁_KK.det ∧
      P₁.det = P₁_KK.det * (P₁_RR - P₁_RK * P₁_KK⁻¹ * P₁_KR).det ∧
      (P₁.det ≠ 0 ↔ (P₁_RR - P₁_RK * P₁_KK⁻¹ * P₁_KR).det ≠ 0) ∧
      ((P₁_RK = 0 ∨ P₁_KR = 0) → (P₁.det ≠ 0 ↔ P₁_RR.det ≠ 0)) := by
  intro C_R C_K V_R V_K P₁ P₁_RR P₁_RK P₁_KR P₁_KK
  have hblocks : P₁.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks P₁_RR P₁_RK P₁_KR P₁_KK := by
    have hexp : P₁ = V₀ᵀ * C₀ + η • (C₀ᵀ * C₀ + V₀ᵀ * V₀) + η ^ 2 • (C₀ᵀ * V₀) := by
      simpa [P₁, pairing, gram, Matrix.transpose_mul] using one_step_pairing_exact η C₀ V₀
    have hK_T1 : C_Kᵀ * V_R = 0 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hker_RK
    have hK_T2 : C_Kᵀ * V_K = 0 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hker_KK
    rw [hexp]
    simp only [Matrix.reindex_apply, Matrix.submatrix_add, Matrix.submatrix_smul]
    change (V₀ᵀ * C₀).reindex finSumFinEquiv.symm finSumFinEquiv.symm +
        η • ((C₀ᵀ * C₀).reindex finSumFinEquiv.symm finSumFinEquiv.symm +
          (V₀ᵀ * V₀).reindex finSumFinEquiv.symm finSumFinEquiv.symm) +
        η ^ 2 • (C₀ᵀ * V₀).reindex finSumFinEquiv.symm finSumFinEquiv.symm = _
    rw [reindex_mul_eq_fromBlocks V₀ C₀, reindex_mul_eq_fromBlocks C₀ C₀,
      reindex_mul_eq_fromBlocks V₀ V₀, reindex_mul_eq_fromBlocks C₀ V₀]
    ext a b; cases a <;> cases b <;>
      simp [P₁_RR, P₁_RK, P₁_KR, P₁_KK, C_R, C_K, V_R, V_K, gram,
        hker_RK, hker_KK, hK_T1, hK_T2, Matrix.transpose_mul]
  have hbond_K : (gram (C_K + V_K)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (gram_isHermitian (C_K + V_K)) fun w hw => ?_
    let u : Fin (p + q) → ℝ := fun k => match finSumFinEquiv.symm k with
      | Sum.inl _ => 0 | Sum.inr j => w j
    have hu_ne : u ≠ 0 := fun h0 => hw <| funext fun j => by
      simpa [u] using congrFun h0 (finSumFinEquiv (Sum.inr j))
    have hmul_eq : (C_K + V_K) *ᵥ w = bonding (C₀, V₀) *ᵥ u := by
      ext i; simp only [Matrix.mulVec, dotProduct, bonding, Matrix.add_apply]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]; simp [u, C_K, V_K, rightCols]
    have hq_eq : w ⬝ᵥ (gram (C_K + V_K) *ᵥ w) = u ⬝ᵥ (gram (bonding (C₀, V₀)) *ᵥ u) := by
      change quadForm (gram (C_K + V_K)) w = quadForm (gram (bonding (C₀, V₀))) u
      rw [quadForm_gram_eq_sum_sq, quadForm_gram_eq_sum_sq, hmul_eq]
    simpa [hq_eq] using hbond.dotProduct_mulVec_pos hu_ne
  have hKK_pos : P₁_KK.PosDef :=
    relLower_posDef hbond_K
      (Matrix.isHermitian_iff_isSymm.mpr (by simp [P₁_KK, gram, Matrix.IsSymm, Matrix.transpose_mul]))
      (half_pos hη) fun w => by
        have hpar : quadForm (gram (C_K + V_K)) w + quadForm (gram (C_K - V_K)) w =
            2 * (quadForm (gram C_K) w + quadForm (gram V_K) w) := by
          rw [quadForm_gram_eq_sum_sq, quadForm_gram_eq_sum_sq, quadForm_gram_eq_sum_sq,
            quadForm_gram_eq_sum_sq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply]; ring
        have hnn := quadForm_gram_nonneg (C_K - V_K) w
        have hq : quadForm P₁_KK w = η * (quadForm (gram C_K) w + quadForm (gram V_K) w) := by
          simp [P₁_KK, quadForm, Matrix.smul_mulVec, Matrix.add_mulVec,
            dotProduct_smul, dotProduct_add, smul_eq_mul]; ring
        rw [hq]; nlinarith
  have hKK_det_pos : 0 < P₁_KK.det := posDef_det_pos hKK_pos
  have hdet_eq : P₁.det = P₁_KK.det * (P₁_RR - P₁_RK * P₁_KK⁻¹ * P₁_KR).det := by
    have haux : ∀ [Invertible P₁_KK],
        (Matrix.fromBlocks P₁_RR P₁_RK P₁_KR P₁_KK).det =
          P₁_KK.det * (P₁_RR - P₁_RK * P₁_KK⁻¹ * P₁_KR).det := by
      intro _; rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]
    rw [← Matrix.det_reindex_self finSumFinEquiv.symm P₁, hblocks]
    exact @haux (Matrix.invertibleOfIsUnitDet P₁_KK (isUnit_iff_ne_zero.mpr hKK_det_pos.ne'))
  have hiff : P₁.det ≠ 0 ↔ (P₁_RR - P₁_RK * P₁_KK⁻¹ * P₁_KR).det ≠ 0 := by
    rw [hdet_eq, mul_ne_zero_iff]
    exact ⟨fun h => h.2, fun h => ⟨hKK_det_pos.ne', h⟩⟩
  refine ⟨hblocks, hKK_pos, hKK_det_pos, hdet_eq, hiff, fun hdec => ?_⟩
  rcases hdec with hRK | hKR
  · simpa [hRK] using hiff
  · simpa [hKR] using hiff

/-- **Coordinate-Free Kernel-Subspace 1-Step Recovery Characterization (`Fin r`)**:
For any `C₀, V₀ : Matrix (Fin m) (Fin r) ℝ`, `η > 0`, and `(gram (bonding (C₀, V₀))).PosDef`
with `V₀ᵀ C₀ ≠ 0` and `det(V₀ᵀ C₀) = 0`, there exists an adapted invertible column basis
`Q : Matrix (Fin r) (Fin (p + q)) ℝ` (`0 < p`, `0 < q`, `p + q = r`) whose `q`-column block
spans `ker(V₀ᵀ C₀)`, in which `P₁_KK = η • (gram C_K + gram V_K)` is `PosDef` and
`det(V₁ᵀ C₁) ≠ 0 ↔ det(P₁_RR - P₁_RK * P₁_KK⁻¹ * P₁_KR) ≠ 0`. -/
theorem kernel_subspace_one_step_recovery_iff {m r : ℕ} {η : ℝ} (hη : 0 < η)
    (C₀ V₀ : Matrix (Fin m) (Fin r) ℝ)
    (hbond : (gram (bonding (C₀, V₀))).PosDef)
    (hP_ne : pairing V₀ C₀ ≠ 0) (hP_det : (pairing V₀ C₀).det = 0) :
    ∃ (p q : ℕ) (hpq : p + q = r) (Q : Matrix (Fin r) (Fin (p + q)) ℝ),
      0 < p ∧ 0 < q ∧
      (Q.reindex (Equiv.refl (Fin r)) (finCongr hpq)).det ≠ 0 ∧
      let C₀' := C₀ * Q; let V₀' := V₀ * Q
      let C_R := leftCols C₀'; let C_K := rightCols C₀'
      let V_R := leftCols V₀'; let V_K := rightCols V₀'
      let P₁_RR := V_Rᵀ * C_R + η • (gram C_R + gram V_R) + η ^ 2 • (V_Rᵀ * C_R)ᵀ
      let P₁_RK := η • (C_Rᵀ * C_K + V_Rᵀ * V_K) + η ^ 2 • (V_Kᵀ * C_R)ᵀ
      let P₁_KR := V_Kᵀ * C_R + η • (C_Kᵀ * C_R + V_Kᵀ * V_R)
      let P₁_KK := η • (gram C_K + gram V_K)
      V_Rᵀ * C_K = 0 ∧ V_Kᵀ * C_K = 0 ∧ P₁_KK.PosDef ∧ 0 < P₁_KK.det ∧
      ((pairing (coupledStep η 1 (C₀, V₀)).2 (coupledStep η 1 (C₀, V₀)).1).det ≠ 0 ↔
        (P₁_RR - P₁_RK * P₁_KK⁻¹ * P₁_KR).det ≠ 0) := by
  let P₀ : Matrix (Fin r) (Fin r) ℝ := pairing V₀ C₀
  let K : Submodule ℝ (Fin r → ℝ) := LinearMap.ker P₀.mulVecLin
  obtain ⟨R, hRK⟩ := Submodule.exists_isCompl K
  have hK_ne_bot : K ≠ ⊥ := fun hbot =>
    (((Matrix.mulVec_injective_iff_isUnit (A := P₀)).mp
      (LinearMap.ker_eq_bot.mp hbot)).map Matrix.detMonoidHom).ne_zero hP_det
  have hK_ne_top : K ≠ ⊤ := fun htop => hP_ne <| by
    ext i j
    have hmem : Pi.single j (1 : ℝ) ∈ K := by rw [htop]; trivial
    simpa [P₀, Matrix.mulVec_single_one] using congrFun (LinearMap.mem_ker.mp hmem) i
  let p : ℕ := Module.finrank ℝ R; let q : ℕ := Module.finrank ℝ K
  have hq_pos : 0 < q := by by_contra h0; exact hK_ne_bot (Submodule.finrank_eq_zero.mp (by omega))
  have hsum : q + p = r := by
    simpa [p, q, Module.finrank_fin_fun] using Submodule.finrank_add_eq_of_isCompl hRK
  have hpq : p + q = r := by omega
  have hp_pos : 0 < p := by
    by_contra h0; exact hK_ne_top (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
  let bR := Module.finBasis ℝ R; let bK := Module.finBasis ℝ K
  let eRK := Submodule.prodEquivOfIsCompl R K hRK.symm
  let b : Module.Basis (Fin (p + q)) ℝ (Fin r → ℝ) := ((bR.prod bK).map eRK).reindex finSumFinEquiv
  let Q : Matrix (Fin r) (Fin (p + q)) ℝ := Matrix.of fun i j => b j i
  let Q_sq : Matrix (Fin r) (Fin r) ℝ := Q.reindex (Equiv.refl (Fin r)) (finCongr hpq)
  have hQ_sq_unit : IsUnit Q_sq := by
    refine (Matrix.mulVec_injective_iff_isUnit (A := Q_sq)).mp ?_
    change Function.Injective Q_sq.mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hmul : Q_sq *ᵥ v = 0 := LinearMap.mem_ker.mp hv
    have hlin : ∑ j : Fin (p + q), v (finCongr hpq j) • b j = 0 := by
      ext i; have hi := congrFun hmul i
      simp only [Matrix.mulVec, dotProduct, Q_sq, Q, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.of_apply, Pi.zero_apply] at hi
      rw [← Equiv.sum_comp (finCongr hpq)] at hi
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
    have hcoef := Fintype.linearIndependent_iff.mp b.linearIndependent _ hlin
    ext k; simpa using hcoef ((finCongr hpq).symm k)
  have hQ_sq_det : Q_sq.det ≠ 0 := (hQ_sq_unit.map Matrix.detMonoidHom).ne_zero
  have hQ_mulVec_inj : ∀ u : Fin (p + q) → ℝ, Q *ᵥ u = 0 → u = 0 := fun u hu => by
    let u' : Fin r → ℝ := u ∘ (finCongr hpq).symm
    have hu' : Q_sq *ᵥ u' = 0 := by
      ext i; have hi := congrFun hu i
      simp only [Matrix.mulVec, dotProduct, Q_sq, Matrix.reindex_apply, Matrix.submatrix_apply,
        u', Function.comp_apply] at hi ⊢
      rw [← Equiv.sum_comp (finCongr hpq)]; simpa using hi
    have h0 : u' = 0 := ((Matrix.mulVec_injective_iff_isUnit (A := Q_sq)).mpr hQ_sq_unit) (by simpa using hu')
    ext j; simpa [u'] using congrFun h0 (finCongr hpq j)
  have hbond' : (gram (bonding (C₀ * Q, V₀ * Q))).PosDef := by
    rw [show bonding (C₀ * Q, V₀ * Q) = bonding (C₀, V₀) * Q by simp [bonding, Matrix.add_mul]]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (gram_isHermitian _) fun u hu => ?_
    have hgram_eq : gram (bonding (C₀, V₀) * Q) = Qᵀ * gram (bonding (C₀, V₀)) * Q := by
      simp [gram, Matrix.transpose_mul, Matrix.mul_assoc]
    have hq_eq : star u ⬝ᵥ ((Qᵀ * gram (bonding (C₀, V₀)) * Q) *ᵥ u) =
        (Q *ᵥ u) ⬝ᵥ (gram (bonding (C₀, V₀)) *ᵥ (Q *ᵥ u)) := by
      rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hgram_eq, hq_eq]
    exact hbond.dotProduct_mulVec_pos (fun h0 => hu (hQ_mulVec_inj u h0))
  have hP0_right_zero : ∀ (i : Fin (p + q)) (j : Fin q),
      (Qᵀ * P₀ * Q) i (finSumFinEquiv (Sum.inr j)) = 0 := fun i j => by
    have hbj : b (finSumFinEquiv (Sum.inr j)) = (bK j : Fin r → ℝ) := by
      have h1 : b (finSumFinEquiv (Sum.inr j)) = eRK (0, bK j) := by
        simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
          Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
          LinearMap.inr_apply]
      rw [h1]
      change (R.subtype.coprod K.subtype) (0, bK j) = (bK j : Fin r → ℝ)
      simp
    have hcol : P₀ *ᵥ (fun k => Q k (finSumFinEquiv (Sum.inr j))) = 0 :=
      LinearMap.mem_ker.mp (show b (finSumFinEquiv (Sum.inr j)) ∈ K from hbj ▸ (bK j).2)
    have h1 : (P₀ * Q) *ᵥ Pi.single (finSumFinEquiv (Sum.inr j)) (1 : ℝ) = 0 := by
      rw [Matrix.mulVec_single_one]; exact hcol
    have h2 : (Qᵀ * P₀ * Q) *ᵥ Pi.single (finSumFinEquiv (Sum.inr j)) (1 : ℝ) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
    simpa [Matrix.mulVec_single_one] using congrFun h2 i
  have hker_RK : (leftCols (V₀ * Q))ᵀ * rightCols (C₀ * Q) = 0 := by
    ext a j
    have heq : ((V₀ * Q)ᵀ * (C₀ * Q)) (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr j)) =
        (Qᵀ * P₀ * Q) (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr j)) := by
      simp [P₀, pairing, Matrix.transpose_mul, Matrix.mul_assoc]
    have hmul : ((leftCols (V₀ * Q))ᵀ * rightCols (C₀ * Q)) a j =
        ((V₀ * Q)ᵀ * (C₀ * Q)) (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr j)) := by
      simp [leftCols, rightCols, Matrix.mul_apply]
    rw [hmul, heq, hP0_right_zero, Matrix.zero_apply]
  have hker_KK : (rightCols (V₀ * Q))ᵀ * rightCols (C₀ * Q) = 0 := by
    ext a j
    have heq : ((V₀ * Q)ᵀ * (C₀ * Q)) (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr j)) =
        (Qᵀ * P₀ * Q) (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr j)) := by
      simp [P₀, pairing, Matrix.transpose_mul, Matrix.mul_assoc]
    have hmul : ((rightCols (V₀ * Q))ᵀ * rightCols (C₀ * Q)) a j =
        ((V₀ * Q)ᵀ * (C₀ * Q)) (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr j)) := by
      simp [rightCols, Matrix.mul_apply]
    rw [hmul, heq, hP0_right_zero, Matrix.zero_apply]
  have hschur := block_kernel_one_step_schur_iff hη (C₀ * Q) (V₀ * Q) hbond' hker_RK hker_KK
  have hdet_cong : (pairing (coupledStep η 1 (C₀ * Q, V₀ * Q)).2
      (coupledStep η 1 (C₀ * Q, V₀ * Q)).1).det =
      Q_sq.det ^ 2 * (pairing (coupledStep η 1 (C₀, V₀)).2 (coupledStep η 1 (C₀, V₀)).1).det := by
    rw [(coupledStep_right_equivariant η C₀ V₀ Q).2.2, (Matrix.det_reindex_self (finCongr hpq) _).symm]
    have hmat : (Qᵀ * pairing (coupledStep η 1 (C₀, V₀)).2 (coupledStep η 1 (C₀, V₀)).1 * Q).reindex
        (finCongr hpq) (finCongr hpq) =
        Q_sqᵀ * pairing (coupledStep η 1 (C₀, V₀)).2 (coupledStep η 1 (C₀, V₀)).1 * Q_sq := by
      ext i j; simp [Q_sq, Matrix.reindex_apply, Matrix.mul_apply]
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  refine ⟨p, q, hpq, Q, hp_pos, hq_pos, hQ_sq_det, hker_RK, hker_KK, hschur.2.1, hschur.2.2.1, ?_⟩
  rw [← hschur.2.2.2.2.1, hdet_cong, mul_ne_zero_iff]
  exact ⟨fun h => ⟨pow_ne_zero 2 hQ_sq_det, h⟩, fun h => h.2⟩

/-! ## Section 2 — Explicit `r = 2` (`Fin 2`) 1-Step Counterexample & Schur-Coupling Rescue -/

/-- Explicit `r = 2` (`m = 4`) partial-rank obstruction matrix `C₀(η)`. -/
def partialRankC₀ (η : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1 + η ^ 2, 0], ![0, 0], ![0, 1], ![0, 0]]

/-- Explicit `r = 2` (`m = 4`) partial-rank obstruction matrix `V₀(η)`. -/
def partialRankV₀ (η : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![-(2 * η), 0], ![1 - η ^ 2, 0], ![0, 0], ![0, 1]]

private lemma posDef_diagonal_fin2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![a, b]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.diagonal_transpose _)) fun u hu => ?_
  have hq : star u ⬝ᵥ (Matrix.diagonal ![a, b] *ᵥ u) = a * u 0 ^ 2 + b * u 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
  rw [hq]
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h; push Not at h; exact hu (by ext i; fin_cases i <;> simp [h.1, h.2])
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u 0)]

/-- **Exact `r = 2` Partial Rank-Deficiency 1-Step Obstruction Counterexample**:
For every `η > 0, η ≠ 1`, `(partialRankC₀ η, partialRankV₀ η) ∈ ℝ^{4 × 2} × ℝ^{4 × 2}` satisfies
`det(V₀ᵀ C₀) = 0 ∧ V₀ᵀ C₀ ≠ 0` and `PosDef` Grams of `C₀`, `V₀`, `C₀ + V₀`, `C₁`, and `V₁`,
yet `pairing V₁ C₁ = diag(0, 2η)` remains singular (`det(V₁ᵀ C₁) = 0`, `grassmannAlign V₁ C₁ = 0`). -/
theorem partial_rank_one_step_obstruction_witness {η : ℝ} (hη : 0 < η) (hη1 : η ≠ 1) :
    let C₀ := partialRankC₀ η; let V₀ := partialRankV₀ η
    let CV₁ := coupledStep η 1 (C₀, V₀)
    pairing V₀ C₀ = Matrix.diagonal ![-(2 * η * (1 + η ^ 2)), 0] ∧
      (pairing V₀ C₀).det = 0 ∧ pairing V₀ C₀ ≠ 0 ∧
      (gram C₀).PosDef ∧ (gram V₀).PosDef ∧ (gram (bonding (C₀, V₀))).PosDef ∧
      (gram CV₁.1).PosDef ∧ (gram CV₁.2).PosDef ∧
      pairing CV₁.2 CV₁.1 = Matrix.diagonal ![0, 2 * η] ∧
      (pairing CV₁.2 CV₁.1).det = 0 ∧ grassmannAlign CV₁.2 CV₁.1 = 0 := by
  intro C₀ V₀ CV₁
  have hP0 : pairing V₀ C₀ = Matrix.diagonal ![-(2 * η * (1 + η ^ 2)), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C₀, V₀, partialRankC₀, partialRankV₀, pairing, Matrix.mul_apply, Fin.sum_univ_four]
  have hP0_det : (pairing V₀ C₀).det = 0 := by
    rw [hP0, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hP0_ne : pairing V₀ C₀ ≠ 0 := fun h0 => by
    have h00 := congrFun (congrFun h0 0) 0; rw [hP0] at h00
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, Matrix.cons_val_zero] at h00
    nlinarith [sq_nonneg η]
  have hGC0_eq : gram C₀ = Matrix.diagonal ![(1 + η ^ 2) ^ 2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C₀, partialRankC₀, gram, Matrix.mul_apply, Fin.sum_univ_four]; ring
  have hGV0_eq : gram V₀ = Matrix.diagonal ![(1 + η ^ 2) ^ 2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V₀, partialRankV₀, gram, Matrix.mul_apply, Fin.sum_univ_four]; ring
  have hGB_eq : gram (bonding (C₀, V₀)) = Matrix.diagonal ![2 * (1 - η) ^ 2 * (1 + η ^ 2), 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C₀, V₀, partialRankC₀, partialRankV₀, gram, bonding, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have hGC1_eq : gram CV₁.1 = Matrix.diagonal ![(1 - η ^ 2) ^ 2 * (1 + η ^ 2), 1 + η ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [CV₁, C₀, V₀, partialRankC₀, partialRankV₀, coupledStep, gram, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have hGV1_eq : gram CV₁.2 = Matrix.diagonal ![(1 - η ^ 2) ^ 2 * (1 + η ^ 2), 1 + η ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [CV₁, C₀, V₀, partialRankC₀, partialRankV₀, coupledStep, gram, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have hP1 : pairing CV₁.2 CV₁.1 = Matrix.diagonal ![0, 2 * η] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [CV₁, C₀, V₀, partialRankC₀, partialRankV₀, coupledStep, pairing, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have hP1_det : (pairing CV₁.2 CV₁.1).det = 0 := by
    rw [hP1, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have h1_sub_ne : 1 - η ≠ 0 := sub_ne_zero.mpr hη1.symm
  have h1_sub_sq_ne : 1 - η ^ 2 ≠ 0 := by
    rw [show 1 - η ^ 2 = (1 - η) * (1 + η) by ring]; exact mul_ne_zero h1_sub_ne (by linarith)
  have hpos_1p : 0 < 1 + η ^ 2 := by positivity
  exact ⟨hP0, hP0_det, hP0_ne,
    hGC0_eq ▸ posDef_diagonal_fin2 (sq_pos_of_pos hpos_1p) one_pos,
    hGV0_eq ▸ posDef_diagonal_fin2 (sq_pos_of_pos hpos_1p) one_pos,
    hGB_eq ▸ posDef_diagonal_fin2 (mul_pos (mul_pos two_pos (sq_pos_of_ne_zero h1_sub_ne)) hpos_1p) two_pos,
    hGC1_eq ▸ posDef_diagonal_fin2 (mul_pos (sq_pos_of_ne_zero h1_sub_sq_ne) hpos_1p) hpos_1p,
    hGV1_eq ▸ posDef_diagonal_fin2 (mul_pos (sq_pos_of_ne_zero h1_sub_sq_ne) hpos_1p) hpos_1p,
    hP1, hP1_det, by simp [grassmannAlign, areaDet, hP1_det]⟩

/-- Explicit `r = 2` (`m = 3`) witness `C₀` for pure Schur-complement 1-step rescue. -/
def rescueC₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![5, 0], ![0, 1], ![3, 0]]

/-- Explicit `r = 2` (`m = 3`) witness `V₀` for pure Schur-complement 1-step rescue. -/
def rescueV₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![-4, 0], ![0, 0], ![0, 1]]

/-- **Pure Schur-Complement 1-Step Rescue Witness (`P₁_RR = 0`, `det(P₁) ≠ 0`)**:
At `η = 1 / 2`, `(rescueC₀, rescueV₀)` has `det(V₀ᵀ C₀) = 0`, `V₀ᵀ C₀ ≠ 0`,
`(gram (bonding (rescueC₀, rescueV₀))).PosDef`, and exact off-kernel cancellation `P₁ 0 0 = 0`,
yet non-zero off-kernel-to-kernel coupling (`P₁ 0 1 = 3 / 4`, `P₁ 1 0 = 3`) yields
`det(V₁ᵀ C₁) = -9 / 4 ≠ 0` in one step. -/
theorem partial_rank_nonzero_coupling_rescue_witness :
    let CV₁ := coupledStep (1 / 2 : ℝ) 1 (rescueC₀, rescueV₀)
    (pairing rescueV₀ rescueC₀).det = 0 ∧ pairing rescueV₀ rescueC₀ ≠ 0 ∧
      (gram (bonding (rescueC₀, rescueV₀))).PosDef ∧
      pairing CV₁.2 CV₁.1 = Matrix.of ![![0, 3 / 4], ![3, 1]] ∧
      (pairing CV₁.2 CV₁.1).det = -(9 / 4 : ℝ) ∧ (pairing CV₁.2 CV₁.1).det ≠ 0 := by
  intro CV₁
  have hP0 : pairing rescueV₀ rescueC₀ = Matrix.of ![![-20, 0], ![3, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rescueC₀, rescueV₀, pairing, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hP0_det : (pairing rescueV₀ rescueC₀).det = 0 := by rw [hP0, Matrix.det_fin_two]; norm_num
  have hP0_ne : pairing rescueV₀ rescueC₀ ≠ 0 := fun h0 => by
    have := congrFun (congrFun h0 0) 0; rw [hP0] at this; norm_num at this
  have hGB_eq : gram (bonding (rescueC₀, rescueV₀)) = Matrix.of ![![10, 3], ![3, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rescueC₀, rescueV₀, gram, bonding, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hGB : (gram (bonding (rescueC₀, rescueV₀))).PosDef := by
    rw [hGB_eq]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp))
      fun u hu => ?_
    have hq : star u ⬝ᵥ (Matrix.of ![![10, 3], ![3, 2]] *ᵥ u) =
        (3 * u 0 + u 1) ^ 2 + u 0 ^ 2 + u 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h; push Not at h; exact hu (by ext i; fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (3 * u 0 + u 1), sq_nonneg (u 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (3 * u 0 + u 1), sq_nonneg (u 0)]
  have hP1 : pairing CV₁.2 CV₁.1 = Matrix.of ![![0, 3 / 4], ![3, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [CV₁, rescueC₀, rescueV₀, coupledStep, pairing, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hP1_det : (pairing CV₁.2 CV₁.1).det = -(9 / 4 : ℝ) := by rw [hP1, Matrix.det_fin_two]; norm_num
  exact ⟨hP0_det, hP0_ne, hGB, hP1, hP1_det, by rw [hP1_det]; norm_num⟩

end
end
end Paper.Chapters.Ch12_HyperbolicCoupledAlignment.PartialRankAlignmentObstruction
