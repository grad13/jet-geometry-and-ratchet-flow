module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.GramLoewner
public import Paper.Library.RatchetFlow.GrassmannAMGM.SchurComplementInvariance
public import Paper.Chapters.Ch04_ThirdJetCascades.MultidimRankBirth
public import Paper.Library.Common.SchurLDLTAlgebra
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch04_ThirdJetCascades.DiscreteMultidimBirth — Smoothness-Free Finite-Stencil Rank Birth
Formalizes smoothness-free finite-stencil (`h > 0`) multidimensional rank birth on `Φ : (Fin p → ℝ) → (Fin n → ℝ)`,
reusing `SchurComplementInvariance` and `MultidimRankBirth` with minimal hypotheses:
1. Exact remainder-free awakening (`discrete_awakening_mat`, `discrete_awakening_identity`);
2. Exact Schur-complement Gram-determinant factorization (`discrete_gram_schur_factorization`);
3. Two-sided Schur Rayleigh / Loewner / determinant sandwich & rank jump (`discrete_schur_rayleigh_sandwich_and_rank_jump`, `discrete_schur_rayleigh_quotient_sandwich`);
4. Cokernel projector bridge & limit-free finite-`h` agreement (`cokerProjEuc_properties`, `discrete_multidim_finite_t_rank_birth`, `finite_h_quantitative_agreement_with_multidim_rank_birth`). -/

namespace Paper.Chapters.Ch04_ThirdJetCascades.DiscreteMultidimBirth

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M1_RedundantJetFiber Paper.Library.Common.LinearAlgebra
  Paper.Library.Common.GramLoewner Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
  Paper.Chapters.Ch04_ThirdJetCascades.MultidimRankBirth

@[expose] public section
noncomputable section
set_option autoImplicit false

abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-! ## Section 1: Finite-Stencil Operators & Exact Remainder-Free Awakening Identity -/

/-- Forward finite-stencil secant matrix `J_h(θ)_{i,j} = h⁻¹ (Φ(θ + h e_j)_i - Φ(θ)_i)`. -/
def secantMat {p n : ℕ} (Φ : (Fin p → ℝ) → (Fin n → ℝ)) (h : ℝ) (θ : Fin p → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j => h⁻¹ * delta1 Φ (Pi.single j h) θ i
/-- Linear finite-stencil secant operator `D_h Φ(θ)`. -/
def secantMap {p n : ℕ} (Φ : (Fin p → ℝ) → (Fin n → ℝ)) (h : ℝ) (θ : Fin p → ℝ) : (Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (secantMat Φ h θ).mulVecLin
/-- Discrete Porteous second-difference matrix `Q_{t,h}(θ₀, u)_{i,j} = (t h)⁻¹ δ²_{t u, h e_j} Φ(θ₀)_i`. -/
def discretePorteousMat {p n : ℕ} (Φ : (Fin p → ℝ) → (Fin n → ℝ)) (t h : ℝ) (θ₀ u : Fin p → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j => (t * h)⁻¹ * delta2 Φ (t • u) (Pi.single j h) θ₀ i
/-- Linear discrete Porteous operator `Q_{t,h}(θ₀, u)`. -/
def discretePorteousMap {p n : ℕ} (Φ : (Fin p → ℝ) → (Fin n → ℝ)) (t h : ℝ) (θ₀ u : Fin p → ℝ) : (Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (discretePorteousMat Φ t h θ₀ u).mulVecLin
/-- Canonical Euclidean equivalence `Fin m → ℝ ≃ₗ[ℝ] Euc m`. -/
def toEuc {m : ℕ} : (Fin m → ℝ) ≃ₗ[ℝ] Euc m := (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv
/-- Euclidean-norm lift of `secantMap Φ h θ`. -/
def secantMapEuc {p n : ℕ} (Φ : (Fin p → ℝ) → (Fin n → ℝ)) (h : ℝ) (θ : Fin p → ℝ) : Euc p →ₗ[ℝ] Euc n :=
  toEuc.toLinearMap.comp ((secantMap Φ h θ).comp toEuc.symm.toLinearMap)
/-- Euclidean-norm lift of `discretePorteousMap Φ t h θ₀ u`. -/
def discretePorteousMapEuc {p n : ℕ} (Φ : (Fin p → ℝ) → (Fin n → ℝ)) (t h : ℝ) (θ₀ u : Fin p → ℝ) : Euc p →ₗ[ℝ] Euc n :=
  toEuc.toLinearMap.comp ((discretePorteousMap Φ t h θ₀ u).comp toEuc.symm.toLinearMap)
/-- Orthogonal cokernel projector `I - A₀ (A₀ᵀ A₀)⁻¹ A₀ᵀ` lifted to `Euc n`. -/
def cokerProjEuc {n rA : ℕ} (A₀ : Matrix (Fin n) (Fin rA) ℝ) : Euc n →ₗ[ℝ] Euc n :=
  toEuc.toLinearMap.comp ((1 - A₀ * (gram A₀)⁻¹ * A₀ᵀ).mulVecLin.comp toEuc.symm.toLinearMap)

private lemma norm_toEuc {m : ℕ} (v : Fin m → ℝ) : ‖toEuc v‖ = vecNorm v := by
  simp only [toEuc, ContinuousLinearEquiv.coe_toLinearEquiv, EuclideanSpace.norm_eq, vecNorm, vecNormSq, Real.norm_eq_abs, sq_abs]; rfl
private lemma vecNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _
private lemma vecNormSq_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecNormSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
private lemma vecNorm_sq {m : ℕ} (v : Fin m → ℝ) : vecNorm v ^ 2 = vecNormSq v := Real.sq_sqrt (vecNormSq_nonneg v)
private lemma vecNorm_smul {m : ℕ} (c : ℝ) (v : Fin m → ℝ) : vecNorm (c • v) = |c| * vecNorm v := by
  rw [← norm_toEuc, map_smul, norm_smul, Real.norm_eq_abs, norm_toEuc]
private lemma vecNorm_add_le {m : ℕ} (v w : Fin m → ℝ) : vecNorm (v + w) ≤ vecNorm v + vecNorm w := by
  simpa only [← norm_toEuc, map_add] using norm_add_le (toEuc v) (toEuc w)
private lemma vecNorm_sub_le {m : ℕ} (v w : Fin m → ℝ) : vecNorm (v - w) ≤ vecNorm v + vecNorm w := by
  simpa only [← norm_toEuc, map_sub] using norm_sub_le (toEuc v) (toEuc w)
private lemma vecNormSq_mulVec {m : ℕ} {ι : Type*} [Fintype ι] (M : Matrix (Fin m) ι ℝ) (x : ι → ℝ) :
    vecNormSq (M *ᵥ x) = quadForm (gram M) x := by rw [quadForm_gram_eq_sum_sq]; rfl
private lemma vecNorm_pos_of_ne_zero {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) : 0 < vecNorm v := by
  rw [← norm_toEuc]; exact norm_pos_iff.mpr fun h0 => hv (toEuc.injective (by simpa using h0))
private lemma smul_mulVec' {m : ℕ} {ι : Type*} [Fintype ι] (c : ℝ) (M : Matrix (Fin m) ι ℝ) (v : ι → ℝ) :
    (c • M) *ᵥ v = c • (M *ᵥ v) := by ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
private lemma mul_blockCols {n p rA rB : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (V_A : Matrix (Fin p) (Fin rA) ℝ) (V_B : Matrix (Fin p) (Fin rB) ℝ) :
    M * blockCols V_A V_B = blockCols (M * V_A) (M * V_B) := by ext i s; cases s <;> simp [blockCols, Matrix.mul_apply]

/-- **Exact Remainder-Free Discrete Awakening Identity (Matrix Form)**: `J_h(θ₀ + t u) = J_h(θ₀) + t • Q_{t,h}(θ₀, u)`. -/
theorem discrete_awakening_mat {p n : ℕ} (Φ : (Fin p → ℝ) → (Fin n → ℝ)) {t : ℝ} (ht : t ≠ 0) (h : ℝ) (θ₀ u : Fin p → ℝ) :
    secantMat Φ h (θ₀ + t • u) = secantMat Φ h θ₀ + t • discretePorteousMat Φ t h θ₀ u := by
  ext i j; simp only [secantMat, discretePorteousMat, delta1, delta2, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply]
  rw [← mul_assoc, show t * (t * h)⁻¹ = h⁻¹ by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]]; ring

/-- **Exact Remainder-Free Discrete Awakening Identity (Operator, Kernel & Frame Forms)**. -/
theorem discrete_awakening_identity {p n : ℕ} (Φ : (Fin p → ℝ) → (Fin n → ℝ)) {t : ℝ} (ht : t ≠ 0) (h : ℝ) (θ₀ u : Fin p → ℝ) :
    (∀ w : Fin p → ℝ, secantMap Φ h (θ₀ + t • u) w = secantMap Φ h θ₀ w + t • discretePorteousMap Φ t h θ₀ u w) ∧
    (∀ v ∈ LinearMap.ker (secantMap Φ h θ₀), secantMap Φ h (θ₀ + t • u) v = t • discretePorteousMap Φ t h θ₀ u v) ∧
    (∀ {rB : ℕ} (V_B : Matrix (Fin p) (Fin rB) ℝ), secantMat Φ h θ₀ * V_B = 0 →
      secantMat Φ h (θ₀ + t • u) * V_B = t • (discretePorteousMat Φ t h θ₀ u * V_B)) := by
  have hmat := discrete_awakening_mat Φ ht h θ₀ u
  exact ⟨fun w => by simp [secantMap, discretePorteousMap, hmat],
    fun v hv => by simp [secantMap, discretePorteousMap, hmat, show secantMat Φ h θ₀ *ᵥ v = 0 from LinearMap.mem_ker.mp hv],
    fun V_B hVB => by rw [hmat, Matrix.add_mul, hVB, zero_add, Matrix.smul_mul]⟩

/-! ## Section 2: Exact Schur-Complement Gram-Determinant Factorization -/

/-- **Exact Discrete Schur-Complement Gram-Determinant Factorization** (reusing `SchurComplementInvariance`). -/
theorem discrete_gram_schur_factorization {p n rA rB : ℕ}
    (Φ : (Fin p → ℝ) → (Fin n → ℝ)) {t : ℝ} (ht : t ≠ 0) (h : ℝ) (θ₀ u : Fin p → ℝ)
    (V_A : Matrix (Fin p) (Fin rA) ℝ) (V_B : Matrix (Fin p) (Fin rB) ℝ)
    (hVB_ker : secantMat Φ h θ₀ * V_B = 0) (hGA_t : (gram (secantMat Φ h (θ₀ + t • u) * V_A)).PosDef) :
    let A_t := secantMat Φ h (θ₀ + t • u) * V_A; let B_t := secantMat Φ h (θ₀ + t • u) * V_B
    let B_Q := discretePorteousMat Φ t h θ₀ u * V_B; let G_h := gram (secantMat Φ h (θ₀ + t • u) * blockCols V_A V_B)
    G_h = Matrix.fromBlocks (gram A_t) (pairing A_t B_t) (pairing A_t B_t)ᵀ (gram B_t) ∧
    G_h.det = (gram A_t).det * (schurFine A_t B_t).det ∧ schurFine A_t B_t = (t ^ 2) • schurFine A_t B_Q ∧
    G_h.det = (gram A_t).det * (t ^ (2 * rB) * (schurFine A_t B_Q).det) ∧ (G_h.PosDef ↔ (schurFine A_t B_Q).PosDef) := by
  intro A_t B_t B_Q G_h
  have hG_eq : G_h = gram (blockCols A_t B_t) := by dsimp [G_h, A_t, B_t]; rw [mul_blockCols]
  have hBt : B_t = t • B_Q := (discrete_awakening_identity Φ ht h θ₀ u).2.2 V_B hVB_ker
  have hfact := block_gram_det_eq_mul_schurFine A_t B_t hGA_t
  have hborel := multi_stage_borel_schur_invariance A_t B_Q (1 : Matrix (Fin rA) (Fin rA) ℝ)
    (t • (1 : Matrix (Fin rB) (Fin rB) ℝ)) (0 : Matrix (Fin rA) (Fin rB) ℝ) hGA_t (by simp)
  have hB2 : A_t * (0 : Matrix (Fin rA) (Fin rB) ℝ) + B_Q * (t • (1 : Matrix (Fin rB) (Fin rB) ℝ)) = B_t := by
    rw [Matrix.mul_zero, zero_add, Matrix.mul_smul, Matrix.mul_one, hBt]
  have hSchur_eq : schurFine A_t B_t = (t ^ 2) • schurFine A_t B_Q := by
    have h1 := hborel.2.2.1; rw [Matrix.mul_one, hB2] at h1
    rw [h1, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
  have hDet_scale : (schurFine A_t B_t).det = t ^ (2 * rB) * (schurFine A_t B_Q).det := by
    have h1 := hborel.2.2.2.1; rw [Matrix.mul_one, hB2] at h1
    rw [h1, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul, mul_comm rB 2]
  have hPD_iff : G_h.PosDef ↔ (schurFine A_t B_Q).PosDef := by
    rw [hG_eq, ← (orthoFine_orthog_and_gram A_t B_t hGA_t).2.2.2, hSchur_eq]; have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    refine ⟨fun h => posDef_of_quad_pos (orthoFine_orthog_and_gram A_t B_Q hGA_t).2.2.1.isHermitian fun y hy => ?_,
            fun h => posDef_of_quad_pos (hSchur_eq ▸ (orthoFine_orthog_and_gram A_t B_t hGA_t).2.2.1.isHermitian) fun y hy => ?_⟩
    · have hp := h.dotProduct_mulVec_pos hy; simp only [star_trivial, smul_mulVec', dotProduct_smul, smul_eq_mul] at hp; exact pos_of_mul_pos_right hp ht2.le
    · have hp := h.dotProduct_mulVec_pos hy; simp only [star_trivial] at hp; simpa only [smul_mulVec', dotProduct_smul, smul_eq_mul] using mul_pos ht2 hp
  exact ⟨hG_eq ▸ hfact.1, hG_eq ▸ hfact.2, hSchur_eq, by rw [hG_eq, hfact.2, hDet_scale], hPD_iff⟩

/-! ## Section 3: Two-Sided Schur Rayleigh Sandwich & Multidimensional Rank Jump -/

private lemma orthoFine_var_and_proj {n rA rB : ℕ}
    (A : Matrix (Fin n) (Fin rA) ℝ) (B : Matrix (Fin n) (Fin rB) ℝ) (hGA : (gram A).PosDef) (y : Fin rB → ℝ) :
    (∀ x : Fin rA → ℝ, vecNorm (orthoFine A B *ᵥ y) ≤ vecNorm (A *ᵥ x + B *ᵥ y)) ∧
    vecNorm (A *ᵥ (-(((gram A)⁻¹ * pairing A B) *ᵥ y))) ≤ vecNorm (B *ᵥ y) ∧ vecNorm (orthoFine A B *ᵥ y) ≤ vecNorm (B *ᵥ y) := by
  have hpyth : ∀ x : Fin rA → ℝ, vecNormSq (A *ᵥ x + B *ᵥ y) =
      vecNormSq (A *ᵥ (x + ((gram A)⁻¹ * pairing A B) *ᵥ y)) + vecNormSq (orthoFine A B *ᵥ y) := fun x => by
    have hdot : (A *ᵥ (x + ((gram A)⁻¹ * pairing A B) *ᵥ y)) ⬝ᵥ (orthoFine A B *ᵥ y) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]
      change (x + ((gram A)⁻¹ * pairing A B) *ᵥ y) ᵥ* pairing A (orthoFine A B) ⬝ᵥ y = 0
      rw [(orthoFine_orthog_and_gram A B hGA).1, Matrix.vecMul_zero, zero_dotProduct]
    have hexp : ∀ u v : Fin n → ℝ, vecNormSq (u + v) = vecNormSq u + vecNormSq v + 2 * (u ⬝ᵥ v) := fun u v => by
      simp only [vecNormSq, Pi.add_apply, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [show A *ᵥ x + B *ᵥ y = A *ᵥ (x + ((gram A)⁻¹ * pairing A B) *ᵥ y) + orthoFine A B *ᵥ y by
      unfold orthoFine; rw [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.mul_assoc A, Matrix.mulVec_mulVec]; abel, hexp, hdot]; ring
  have hpyth0 := hpyth 0; simp only [Matrix.mulVec_zero, zero_add] at hpyth0
  have hneg : vecNorm (A *ᵥ (-(((gram A)⁻¹ * pairing A B) *ᵥ y))) = vecNorm (A *ᵥ (((gram A)⁻¹ * pairing A B) *ᵥ y)) := by
    rw [show A *ᵥ (-(((gram A)⁻¹ * pairing A B) *ᵥ y)) = (-1 : ℝ) • (A *ᵥ (((gram A)⁻¹ * pairing A B) *ᵥ y)) by simp [Matrix.mulVec_neg],
      vecNorm_smul, abs_neg, abs_one, one_mul]
  exact ⟨fun x => Real.sqrt_le_sqrt (by rw [hpyth x]; linarith [vecNormSq_nonneg (A *ᵥ (x + ((gram A)⁻¹ * pairing A B) *ᵥ y))]),
    hneg.le.trans (Real.sqrt_le_sqrt (by linarith [vecNormSq_nonneg (orthoFine A B *ᵥ y)])),
    Real.sqrt_le_sqrt (by linarith [vecNormSq_nonneg (A *ᵥ (((gram A)⁻¹ * pairing A B) *ᵥ y))])⟩

private lemma orthoFine_perturbation_bounds {n rA rB : ℕ}
    (A₀ E_A : Matrix (Fin n) (Fin rA) ℝ) (B_Q : Matrix (Fin n) (Fin rB) ℝ)
    {t δ : ℝ} (hGA0 : (gram A₀).PosDef) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hEA : ∀ x : Fin rA → ℝ, |t| * vecNorm (E_A *ᵥ x) ≤ δ * vecNorm (A₀ *ᵥ x)) :
    let A_t := A₀ + t • E_A
    (gram A_t).PosDef ∧
    (∀ x : Fin rA → ℝ, (1 - δ) * vecNorm (A₀ *ᵥ x) ≤ vecNorm (A_t *ᵥ x) ∧ vecNorm (A_t *ᵥ x) ≤ (1 + δ) * vecNorm (A₀ *ᵥ x)) ∧
    (∀ y : Fin rB → ℝ, vecNorm (orthoFine A₀ B_Q *ᵥ y) - (δ / (1 - δ)) * vecNorm (B_Q *ᵥ y) ≤ vecNorm (orthoFine A_t B_Q *ᵥ y) ∧
      vecNorm (orthoFine A_t B_Q *ᵥ y) ≤ vecNorm (orthoFine A₀ B_Q *ᵥ y) + δ * vecNorm (B_Q *ᵥ y) ∧
      vecNorm (orthoFine A_t B_Q *ᵥ y) ≤ vecNorm (B_Q *ᵥ y)) := by
  intro A_t
  have hAt_norm : ∀ x, (1 - δ) * vecNorm (A₀ *ᵥ x) ≤ vecNorm (A_t *ᵥ x) ∧ vecNorm (A_t *ᵥ x) ≤ (1 + δ) * vecNorm (A₀ *ᵥ x) := fun x => by
    have hsp : A_t *ᵥ x = A₀ *ᵥ x + t • (E_A *ᵥ x) := by simp [A_t, Matrix.add_mulVec, smul_mulVec']
    have hup : vecNorm (A_t *ᵥ x) ≤ vecNorm (A₀ *ᵥ x) + |t| * vecNorm (E_A *ᵥ x) := by
      rw [hsp]; simpa [vecNorm_smul] using vecNorm_add_le (A₀ *ᵥ x) (t • (E_A *ᵥ x))
    have hlo : vecNorm (A₀ *ᵥ x) ≤ vecNorm (A_t *ᵥ x) + |t| * vecNorm (E_A *ᵥ x) := by
      rw [show A₀ *ᵥ x = A_t *ᵥ x - t • (E_A *ᵥ x) by rw [hsp]; abel]; simpa [vecNorm_smul] using vecNorm_sub_le (A_t *ᵥ x) (t • (E_A *ᵥ x))
    exact ⟨by linarith [hEA x], by linarith [hEA x]⟩
  have hGA_t : (gram A_t).PosDef := relLower_posDef hGA0 (gram_isHermitian A_t) (sq_pos_of_pos (sub_pos.mpr hδ1)) fun x => by
    rw [← vecNormSq_mulVec, ← vecNormSq_mulVec, ← vecNorm_sq, ← vecNorm_sq]
    nlinarith [(hAt_norm x).1, mul_nonneg (sub_nonneg.mpr hδ1.le) (vecNorm_nonneg (A₀ *ᵥ x)), vecNorm_nonneg (A_t *ᵥ x)]
  have hopt : ∀ (A : Matrix (Fin n) (Fin rA) ℝ) (y : Fin rB → ℝ), A *ᵥ (-(((gram A)⁻¹ * pairing A B_Q) *ᵥ y)) + B_Q *ᵥ y = orthoFine A B_Q *ᵥ y := fun A y => by
    simp only [Matrix.mulVec_neg, orthoFine, Matrix.sub_mulVec, Matrix.mul_assoc A, Matrix.mulVec_mulVec]; abel
  refine ⟨hGA_t, hAt_norm, fun y => ⟨?_, ?_, (orthoFine_var_and_proj A_t B_Q hGA_t y).2.2⟩⟩
  · set x_t := -(((gram A_t)⁻¹ * pairing A_t B_Q) *ᵥ y)
    have hA0x : vecNorm (A₀ *ᵥ x_t) ≤ vecNorm (B_Q *ᵥ y) / (1 - δ) :=
      (le_div_iff₀ (sub_pos.mpr hδ1)).mpr (by linarith [(hAt_norm x_t).1, (orthoFine_var_and_proj A_t B_Q hGA_t y).2.1])
    have htri : vecNorm (A₀ *ᵥ x_t + B_Q *ᵥ y) ≤ vecNorm (orthoFine A_t B_Q *ᵥ y) + |t| * vecNorm (E_A *ᵥ x_t) := by
      rw [show A₀ *ᵥ x_t + B_Q *ᵥ y = orthoFine A_t B_Q *ᵥ y - t • (E_A *ᵥ x_t) by rw [← hopt A_t y]; simp [A_t, Matrix.add_mulVec, smul_mulVec', x_t]; abel]
      simpa [vecNorm_smul] using vecNorm_sub_le (orthoFine A_t B_Q *ᵥ y) (t • (E_A *ᵥ x_t))
    linarith [(orthoFine_var_and_proj A₀ B_Q hGA0 y).1 x_t, (hEA x_t).trans (mul_le_mul_of_nonneg_left hA0x hδ0),
      show δ * (vecNorm (B_Q *ᵥ y) / (1 - δ)) = (δ / (1 - δ)) * vecNorm (B_Q *ᵥ y) by ring]
  · set x_0 := -(((gram A₀)⁻¹ * pairing A₀ B_Q) *ᵥ y)
    have htri : vecNorm (A_t *ᵥ x_0 + B_Q *ᵥ y) ≤ vecNorm (orthoFine A₀ B_Q *ᵥ y) + |t| * vecNorm (E_A *ᵥ x_0) := by
      rw [show A_t *ᵥ x_0 + B_Q *ᵥ y = orthoFine A₀ B_Q *ᵥ y + t • (E_A *ᵥ x_0) by rw [← hopt A₀ y]; simp [A_t, Matrix.add_mulVec, smul_mulVec', x_0]; abel]
      simpa [vecNorm_smul] using vecNorm_add_le (orthoFine A₀ B_Q *ᵥ y) (t • (E_A *ᵥ x_0))
    linarith [(orthoFine_var_and_proj A_t B_Q hGA_t y).1 x_0, (hEA x_0).trans (mul_le_mul_of_nonneg_left (orthoFine_var_and_proj A₀ B_Q hGA0 y).2.1 hδ0)]

private lemma relUpper_det_transfer {r : ℕ} {G₁ G₂ : Matrix (Fin r) (Fin r) ℝ} {μ : ℝ}
    (hG₁ : G₁.IsHermitian) (hG₂ : G₂.PosDef) (hμ : 0 < μ) (hup : ∀ u : Fin r → ℝ, quadForm G₂ u ≤ μ * quadForm G₁ u) :
    G₂.det ≤ μ ^ r * G₁.det := by
  have htr := relLower_det_transfer hG₂ hG₁ (inv_nonneg.mpr hμ.le) fun u => by
    calc μ⁻¹ * quadForm G₂ u ≤ μ⁻¹ * (μ * quadForm G₁ u) := mul_le_mul_of_nonneg_left (hup u) (inv_nonneg.mpr hμ.le)
      _ = quadForm G₁ u := by field_simp [hμ.ne']
  rw [inv_pow] at htr; have hpos : 0 < μ ^ r := pow_pos hμ r
  linarith [mul_le_mul_of_nonneg_left htr hpos.le, show μ ^ r * ((μ ^ r)⁻¹ * G₂.det) = G₂.det by field_simp [hpos.ne']]

private lemma finrank_range_of_gram_posDef {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin m) ι ℝ) (hG : (gram M).PosDef) : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Fintype.card ι := by
  have hinj : Function.Injective M.mulVecLin := fun x y hxy => by
    have h0 : M *ᵥ (x - y) = 0 := by simpa [Matrix.mulVec_sub, sub_eq_zero] using hxy
    by_contra hne; have hpos : 0 < quadForm (gram M) (x - y) := by simpa [quadForm] using hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    have hq : quadForm (gram M) (x - y) = 0 := by rw [← vecNormSq_mulVec, h0]; simp [vecNormSq]
    linarith
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]

private lemma finrank_range_blockCols_zero {m rA rB : ℕ} (A : Matrix (Fin m) (Fin rA) ℝ) (hGA : (gram A).PosDef) :
    Module.finrank ℝ (LinearMap.range (blockCols A (0 : Matrix (Fin m) (Fin rB) ℝ)).mulVecLin) = rA := by
  have hrange : LinearMap.range (blockCols A (0 : Matrix (Fin m) (Fin rB) ℝ)).mulVecLin = LinearMap.range A.mulVecLin := by
    ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    exact ⟨fun ⟨z, hz⟩ => ⟨z ∘ Sum.inl, by rw [← hz]; ext i; simp [blockCols, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_apply]⟩,
      fun ⟨x, hx⟩ => ⟨Sum.elim x 0, by rw [← hx]; ext i; simp [blockCols, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]⟩⟩
  rw [hrange, finrank_range_of_gram_posDef A hGA, Fintype.card_fin]

/-- **Two-Sided Relative Schur-Loewner, Gram-Determinant Sandwich & Exact Multidimensional Rank Jump**. -/
theorem discrete_schur_rayleigh_sandwich_and_rank_jump {p n rA rB : ℕ}
    (Φ : (Fin p → ℝ) → (Fin n → ℝ)) {t δ κ_B : ℝ} (ht : t ≠ 0) (h : ℝ) (θ₀ u : Fin p → ℝ)
    (V_A : Matrix (Fin p) (Fin rA) ℝ) (V_B : Matrix (Fin p) (Fin rB) ℝ)
    (hVB_ker : secantMat Φ h θ₀ * V_B = 0) (hGA0 : (gram (secantMat Φ h θ₀ * V_A)).PosDef)
    (hS0 : (schurFine (secantMat Φ h θ₀ * V_A) (discretePorteousMat Φ t h θ₀ u * V_B)).PosDef)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hEA : ∀ x : Fin rA → ℝ, |t| * vecNorm ((discretePorteousMat Φ t h θ₀ u * V_A) *ᵥ x) ≤ δ * vecNorm ((secantMat Φ h θ₀ * V_A) *ᵥ x))
    (hBQ : ∀ y : Fin rB → ℝ, vecNorm ((discretePorteousMat Φ t h θ₀ u * V_B) *ᵥ y) ≤
      κ_B * vecNorm (orthoFine (secantMat Φ h θ₀ * V_A) (discretePorteousMat Φ t h θ₀ u * V_B) *ᵥ y))
    (hδκ : δ * κ_B < 1 - δ) :
    let A₀ := secantMat Φ h θ₀ * V_A; let A_t := secantMat Φ h (θ₀ + t • u) * V_A
    let B_t := secantMat Φ h (θ₀ + t • u) * V_B; let B_Q := discretePorteousMat Φ t h θ₀ u * V_B
    let G_h := gram (secantMat Φ h (θ₀ + t • u) * blockCols V_A V_B)
    let ρ_lo := 1 - δ * κ_B / (1 - δ); let ρ_hi := 1 + δ * κ_B
    0 < ρ_lo ∧ (gram A_t).PosDef ∧ (schurFine A_t B_t).PosDef ∧ G_h.PosDef ∧
    (∀ y : Fin rB → ℝ, t ^ 2 * ρ_lo ^ 2 * quadForm (schurFine A₀ B_Q) y ≤ quadForm (schurFine A_t B_t) y ∧
      quadForm (schurFine A_t B_t) y ≤ t ^ 2 * ρ_hi ^ 2 * quadForm (schurFine A₀ B_Q) y ∧
      quadForm (schurFine A_t B_t) y ≤ t ^ 2 * vecNormSq (B_Q *ᵥ y)) ∧
    (t ^ (2 * rB) * (1 - δ) ^ (2 * rA) * ρ_lo ^ (2 * rB) * (gram A₀).det * (schurFine A₀ B_Q).det ≤ G_h.det ∧
      G_h.det ≤ t ^ (2 * rB) * (1 + δ) ^ (2 * rA) * ρ_hi ^ (2 * rB) * (gram A₀).det * (schurFine A₀ B_Q).det) ∧
    Module.finrank ℝ (LinearMap.range (secantMat Φ h θ₀ * blockCols V_A V_B).mulVecLin) = rA ∧
    Module.finrank ℝ (LinearMap.range (secantMat Φ h (θ₀ + t • u) * blockCols V_A V_B).mulVecLin) = rA + rB := by
  intro A₀ A_t B_t B_Q G_h ρ_lo ρ_hi
  have hAt_eq : A_t = A₀ + t • (discretePorteousMat Φ t h θ₀ u * V_A) := by dsimp [A_t, A₀]; rw [discrete_awakening_mat Φ ht h θ₀ u, Matrix.add_mul, Matrix.smul_mul]
  obtain ⟨hGA_t_raw, hAt_norm, hOrtho_bds⟩ := orthoFine_perturbation_bounds A₀ (discretePorteousMat Φ t h θ₀ u * V_A) B_Q hGA0 hδ0 hδ1 hEA
  have hGA_t : (gram A_t).PosDef := hAt_eq.symm ▸ hGA_t_raw
  obtain ⟨_, hDet_fact, hSchur_scale, _, _⟩ := discrete_gram_schur_factorization Φ ht h θ₀ u V_A V_B hVB_ker hGA_t
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hρ_lo : 0 < ρ_lo := by dsimp [ρ_lo]; rw [sub_pos, div_lt_one h1mδ]; exact hδκ
  have hquad_S0 : ∀ y, quadForm (schurFine A₀ B_Q) y = vecNormSq (orthoFine A₀ B_Q *ᵥ y) := fun y => by rw [← (orthoFine_orthog_and_gram A₀ B_Q hGA0).2.1, vecNormSq_mulVec]
  have hquad_St : ∀ y, quadForm (schurFine A_t B_t) y = t ^ 2 * vecNormSq (orthoFine A_t B_Q *ᵥ y) := fun y => by
    rw [hSchur_scale, quadForm, smul_mulVec', dotProduct_smul, smul_eq_mul, ← (orthoFine_orthog_and_gram A_t B_Q hGA_t).2.1, ← quadForm, vecNormSq_mulVec]
  have hsand : ∀ y : Fin rB → ℝ, t ^ 2 * ρ_lo ^ 2 * quadForm (schurFine A₀ B_Q) y ≤ quadForm (schurFine A_t B_t) y ∧
      quadForm (schurFine A_t B_t) y ≤ t ^ 2 * ρ_hi ^ 2 * quadForm (schurFine A₀ B_Q) y ∧
      quadForm (schurFine A_t B_t) y ≤ t ^ 2 * vecNormSq (B_Q *ᵥ y) := fun y => by
    obtain ⟨hlo_v, hhi_v, hcap_v⟩ := hOrtho_bds y; rw [← hAt_eq] at hlo_v hhi_v hcap_v
    have hlow_lin : ρ_lo * vecNorm (orthoFine A₀ B_Q *ᵥ y) ≤ vecNorm (orthoFine A_t B_Q *ᵥ y) := by
      dsimp [ρ_lo]; linarith [mul_le_mul_of_nonneg_left (hBQ y) (div_nonneg hδ0 h1mδ.le),
        show (δ / (1 - δ)) * (κ_B * vecNorm (orthoFine A₀ B_Q *ᵥ y)) = (δ * κ_B / (1 - δ)) * vecNorm (orthoFine A₀ B_Q *ᵥ y) by ring]
    have hhi_lin : vecNorm (orthoFine A_t B_Q *ᵥ y) ≤ ρ_hi * vecNorm (orthoFine A₀ B_Q *ᵥ y) := by dsimp [ρ_hi]; linarith [mul_le_mul_of_nonneg_left (hBQ y) hδ0]
    rw [hquad_S0, hquad_St, ← vecNorm_sq, ← vecNorm_sq, ← vecNorm_sq]
    have hnn0 := vecNorm_nonneg (orthoFine A₀ B_Q *ᵥ y); have hnnt := vecNorm_nonneg (orthoFine A_t B_Q *ᵥ y)
    have hsq_lo : ρ_lo ^ 2 * vecNorm (orthoFine A₀ B_Q *ᵥ y) ^ 2 ≤ vecNorm (orthoFine A_t B_Q *ᵥ y) ^ 2 := by nlinarith [mul_nonneg hρ_lo.le hnn0]
    have hsq_hi : vecNorm (orthoFine A_t B_Q *ᵥ y) ^ 2 ≤ ρ_hi ^ 2 * vecNorm (orthoFine A₀ B_Q *ᵥ y) ^ 2 := by nlinarith
    have hsq_cap : vecNorm (orthoFine A_t B_Q *ᵥ y) ^ 2 ≤ vecNorm (B_Q *ᵥ y) ^ 2 := by nlinarith [vecNorm_nonneg (B_Q *ᵥ y)]
    exact ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
  have hSt_H := (orthoFine_orthog_and_gram A_t B_t hGA_t).2.2.1.isHermitian
  have hSt_PD := relLower_posDef hS0 hSt_H (mul_pos (sq_pos_of_ne_zero ht) (sq_pos_of_pos hρ_lo)) fun y => (hsand y).1
  have hGh_PD : G_h.PosDef := by
    rw [show G_h = gram (blockCols A_t B_t) by dsimp [G_h, A_t, B_t]; rw [mul_blockCols]]
    exact (orthoFine_orthog_and_gram A_t B_t hGA_t).2.2.2.mp hSt_PD
  have hGA_lo : (1 - δ) ^ (2 * rA) * (gram A₀).det ≤ (gram A_t).det := by
    simpa [pow_mul] using relLower_det_transfer hGA0 (gram_isHermitian A_t) (sq_nonneg _) fun x => by
      rw [← vecNormSq_mulVec, ← vecNormSq_mulVec, ← vecNorm_sq, ← vecNorm_sq]
      have h1 := (hAt_norm x).1; rw [← hAt_eq] at h1; nlinarith [mul_nonneg h1mδ.le (vecNorm_nonneg (A₀ *ᵥ x)), vecNorm_nonneg (A_t *ᵥ x)]
  have hGA_hi : (gram A_t).det ≤ (1 + δ) ^ (2 * rA) * (gram A₀).det := by
    simpa [pow_mul] using relUpper_det_transfer (gram_isHermitian A₀) hGA_t (sq_pos_of_pos (by linarith)) fun x => by
      rw [← vecNormSq_mulVec, ← vecNormSq_mulVec, ← vecNorm_sq, ← vecNorm_sq]
      have h2 := (hAt_norm x).2; rw [← hAt_eq] at h2; nlinarith [vecNorm_nonneg (A_t *ᵥ x)]
  have hS_lo : t ^ (2 * rB) * ρ_lo ^ (2 * rB) * (schurFine A₀ B_Q).det ≤ (schurFine A_t B_t).det := by
    simpa [mul_pow, pow_mul] using relLower_det_transfer hS0 hSt_H (mul_nonneg (sq_nonneg t) (sq_nonneg ρ_lo)) fun y => (hsand y).1
  have hS_hi : (schurFine A_t B_t).det ≤ t ^ (2 * rB) * ρ_hi ^ (2 * rB) * (schurFine A₀ B_Q).det := by
    cases rB with
    | zero => simp [Matrix.det_isEmpty]
    | succ k =>
      have hρ_hi : 0 < ρ_hi := by
        let y0 : Fin (k + 1) → ℝ := fun _ => 1
        have hpos_q : 0 < vecNorm (orthoFine A₀ B_Q *ᵥ y0) ^ 2 := by
          rw [vecNorm_sq, ← hquad_S0]; simpa [quadForm] using hS0.dotProduct_mulVec_pos (fun h0 => one_ne_zero (congrFun h0 ⟨0, Nat.zero_lt_succ k⟩))
        have hpos_v : 0 < vecNorm (orthoFine A₀ B_Q *ᵥ y0) := lt_of_le_of_ne (vecNorm_nonneg _) fun h0 => by rw [← h0] at hpos_q; norm_num at hpos_q
        have hκ_ge1 : 1 ≤ κ_B := by nlinarith [(orthoFine_var_and_proj A₀ B_Q hGA0 y0).2.2.trans (hBQ y0)]
        dsimp [ρ_hi]; nlinarith
      simpa [mul_pow, pow_mul] using relUpper_det_transfer hS0.isHermitian hSt_PD (mul_pos (sq_pos_of_ne_zero ht) (sq_pos_of_pos hρ_hi)) fun y => (hsand y).2.1
  refine ⟨hρ_lo, hGA_t, hSt_PD, hGh_PD, hsand, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hDet_fact]; nlinarith [mul_le_mul hGA_lo hS_lo (mul_nonneg (mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) rB) (pow_nonneg hρ_lo.le _)) (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hS0).le) (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hGA_t).le]
  · rw [hDet_fact]; nlinarith [mul_le_mul hGA_hi hS_hi (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hSt_PD).le (mul_nonneg (pow_nonneg (by linarith) _) (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hGA0).le)]
  · rw [mul_blockCols, hVB_ker]; exact finrank_range_blockCols_zero A₀ hGA0
  · rw [finrank_range_of_gram_posDef _ hGh_PD, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- **Two-Sided Schur Rayleigh Quotient Sandwich & Rank Jump under `(c₂, L₂)`** (zero redundant assumptions). -/
theorem discrete_schur_rayleigh_quotient_sandwich {p n rA rB : ℕ}
    (Φ : (Fin p → ℝ) → (Fin n → ℝ)) {t δ c₂ L₂ : ℝ} (ht : t ≠ 0) (h : ℝ) (θ₀ u : Fin p → ℝ)
    (V_A : Matrix (Fin p) (Fin rA) ℝ) (V_B : Matrix (Fin p) (Fin rB) ℝ)
    (hVB_ker : secantMat Φ h θ₀ * V_B = 0) (hGA0 : (gram (secantMat Φ h θ₀ * V_A)).PosDef)
    (hc2 : 0 < c₂) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hEA : ∀ x : Fin rA → ℝ, |t| * vecNorm ((discretePorteousMat Φ t h θ₀ u * V_A) *ᵥ x) ≤ δ * vecNorm ((secantMat Φ h θ₀ * V_A) *ᵥ x))
    (hV2_coerc : ∀ y : Fin rB → ℝ, c₂ * vecNorm y ≤ vecNorm (orthoFine (secantMat Φ h θ₀ * V_A) (discretePorteousMat Φ t h θ₀ u * V_B) *ᵥ y))
    (hV2_lip : ∀ y : Fin rB → ℝ, vecNorm ((discretePorteousMat Φ t h θ₀ u * V_B) *ᵥ y) ≤ L₂ * vecNorm y)
    (hgap : δ * L₂ < (1 - δ) * c₂) :
    let A_t := secantMat Φ h (θ₀ + t • u) * V_A; let B_t := secantMat Φ h (θ₀ + t • u) * V_B
    let G_h := gram (secantMat Φ h (θ₀ + t • u) * blockCols V_A V_B)
    (gram A_t).PosDef ∧ (schurFine A_t B_t).PosDef ∧ G_h.PosDef ∧
    (∀ y : Fin rB → ℝ, y ≠ 0 → t ^ 2 * (c₂ - (δ / (1 - δ)) * L₂) ^ 2 ≤ quadForm (schurFine A_t B_t) y / vecNormSq y ∧
      quadForm (schurFine A_t B_t) y / vecNormSq y ≤ t ^ 2 * L₂ ^ 2) ∧
    Module.finrank ℝ (LinearMap.range (secantMat Φ h θ₀ * blockCols V_A V_B).mulVecLin) = rA ∧
    Module.finrank ℝ (LinearMap.range (secantMat Φ h (θ₀ + t • u) * blockCols V_A V_B).mulVecLin) = rA + rB := by
  intro A_t B_t G_h; set A₀ := secantMat Φ h θ₀ * V_A; set B_Q := discretePorteousMat Φ t h θ₀ u * V_B
  have hS0 : (schurFine A₀ B_Q).PosDef := posDef_of_quad_pos (orthoFine_orthog_and_gram A₀ B_Q hGA0).2.2.1.isHermitian fun y hy => by
    change 0 < quadForm (schurFine A₀ B_Q) y; rw [← (orthoFine_orthog_and_gram A₀ B_Q hGA0).2.1, ← vecNormSq_mulVec, ← vecNorm_sq]
    exact sq_pos_of_pos (lt_of_lt_of_le (mul_pos hc2 (vecNorm_pos_of_ne_zero hy)) (hV2_coerc y))
  have hBQ : ∀ y : Fin rB → ℝ, vecNorm (B_Q *ᵥ y) ≤ (L₂ / c₂) * vecNorm (orthoFine A₀ B_Q *ᵥ y) := fun y => by
    by_cases hy : y = 0
    · simp [hy, vecNorm, vecNormSq]
    · have hy_pos := vecNorm_pos_of_ne_zero hy
      have hL2_nn : 0 ≤ L₂ := by nlinarith [(hV2_coerc y).trans ((orthoFine_var_and_proj A₀ B_Q hGA0 y).2.2.trans (hV2_lip y))]
      linarith [mul_le_mul_of_nonneg_left (hV2_coerc y) (div_nonneg hL2_nn hc2.le), hV2_lip y, show (L₂ / c₂) * (c₂ * vecNorm y) = L₂ * vecNorm y by field_simp [hc2.ne']]
  obtain ⟨_, hGA_t, hSt_PD, hGh_PD, hsand, _, hrank0, hrankt⟩ := discrete_schur_rayleigh_sandwich_and_rank_jump Φ ht h θ₀ u V_A V_B
    hVB_ker hGA0 hS0 hδ0 hδ1 hEA hBQ (by rw [show δ * (L₂ / c₂) = (δ * L₂) / c₂ by ring, div_lt_iff₀ hc2]; exact hgap)
  refine ⟨hGA_t, hSt_PD, hGh_PD, fun y hy => ?_, hrank0, hrankt⟩
  have hy_sq : 0 < vecNormSq y := by rw [← vecNorm_sq]; exact sq_pos_of_pos (vecNorm_pos_of_ne_zero hy)
  have hq_S0 : c₂ ^ 2 * vecNormSq y ≤ quadForm (schurFine A₀ B_Q) y := by
    rw [← (orthoFine_orthog_and_gram A₀ B_Q hGA0).2.1, ← vecNormSq_mulVec, ← vecNorm_sq, ← vecNorm_sq]
    nlinarith [hV2_coerc y, mul_nonneg hc2.le (vecNorm_nonneg y), vecNorm_nonneg (orthoFine A₀ B_Q *ᵥ y)]
  have hfac : (1 - δ * (L₂ / c₂) / (1 - δ)) * c₂ = c₂ - (δ / (1 - δ)) * L₂ := by
    have h1m : (1 - δ : ℝ) ≠ 0 := by linarith
    field_simp [hc2.ne', h1m]
  refine ⟨(le_div_iff₀ hy_sq).mpr ?_, (div_le_iff₀ hy_sq).mpr ?_⟩
  · have h2 := mul_le_mul_of_nonneg_left hq_S0 (mul_nonneg (sq_nonneg t) (sq_nonneg (1 - δ * (L₂ / c₂) / (1 - δ))))
    linarith [(hsand y).1, show t ^ 2 * (1 - δ * (L₂ / c₂) / (1 - δ)) ^ 2 * (c₂ ^ 2 * vecNormSq y) = t ^ 2 * (c₂ - (δ / (1 - δ)) * L₂) ^ 2 * vecNormSq y by rw [← hfac]; ring]
  · have hlip : vecNormSq (B_Q *ᵥ y) ≤ L₂ ^ 2 * vecNormSq y := by rw [← vecNorm_sq, ← vecNorm_sq]; nlinarith [hV2_lip y, vecNorm_nonneg (B_Q *ᵥ y)]
    nlinarith [(hsand y).2.2, sq_nonneg t]

/-! ## Section 4: Cokernel Projector Bridge & Quantitative Finite-`h` Agreement with `MultidimRankBirth` -/

private lemma discrete_awakening_euc {p n : ℕ} (Φ : (Fin p → ℝ) → (Fin n → ℝ)) {t : ℝ} (ht : t ≠ 0) (h : ℝ) (θ₀ u : Fin p → ℝ) (z : Euc p) :
    secantMapEuc Φ h (θ₀ + t • u) z = secantMapEuc Φ h θ₀ z + t • discretePorteousMapEuc Φ t h θ₀ u z := by
  simp only [secantMapEuc, discretePorteousMapEuc, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [(discrete_awakening_identity Φ ht h θ₀ u).1 (toEuc.symm z), map_add, map_smul]

/-- **Cokernel Projector Bridge (`P_perp` ≅ `orthoFine`)**: `cokerProjEuc A₀` annihilates `im A₀`,
is a Euclidean contraction, and acts on `B *ᵥ v` identically as `orthoFine A₀ B *ᵥ v`. -/
theorem cokerProjEuc_properties {n rA : ℕ} (A₀ : Matrix (Fin n) (Fin rA) ℝ) (hGA0 : (gram A₀).PosDef) :
    (∀ x : Fin rA → ℝ, cokerProjEuc A₀ (toEuc (A₀ *ᵥ x)) = 0) ∧ (∀ y : Euc n, ‖cokerProjEuc A₀ y‖ ≤ ‖y‖) ∧
    (∀ {rB : ℕ} (B : Matrix (Fin n) (Fin rB) ℝ) (v : Fin rB → ℝ), cokerProjEuc A₀ (toEuc (B *ᵥ v)) = toEuc (orthoFine A₀ B *ᵥ v)) := by
  have huG : IsUnit (gram A₀).det := isUnit_iff_ne_zero.mpr (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hGA0).ne'
  have hmul_o : ∀ {rB : ℕ} (B : Matrix (Fin n) (Fin rB) ℝ), (1 - A₀ * (gram A₀)⁻¹ * A₀ᵀ) * B = orthoFine A₀ B := fun B => by
    unfold orthoFine pairing; simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  refine ⟨fun x => ?_, fun y => ?_, fun B v => by simp only [cokerProjEuc, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, Matrix.mulVecLin_apply]; rw [Matrix.mulVec_mulVec, hmul_o B]⟩
  · simp only [cokerProjEuc, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, Matrix.mulVecLin_apply]
    have h0 : (1 - A₀ * (gram A₀)⁻¹ * A₀ᵀ) * A₀ = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc _ A₀ᵀ A₀]; change A₀ - A₀ * (gram A₀)⁻¹ * gram A₀ = 0
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul (gram A₀) huG, Matrix.mul_one, sub_self]
    rw [Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec, map_zero]
  · set v := toEuc.symm y; let C : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => v i; let e1 : Fin 1 → ℝ := fun _ => 1
    have hCe : C *ᵥ e1 = v := by ext i; simp [C, e1, Matrix.mulVec, dotProduct]
    have hle := (orthoFine_var_and_proj A₀ C hGA0 e1).2.2; rw [← hmul_o C, ← Matrix.mulVec_mulVec, hCe] at hle
    change ‖toEuc ((1 - A₀ * (gram A₀)⁻¹ * A₀ᵀ) *ᵥ v)‖ ≤ ‖y‖; rw [norm_toEuc, ← toEuc.apply_symm_apply y, norm_toEuc]; exact hle

/-- **Direct Reduction of Smoothness-Free Finite-Stencil Rank Birth to `MultidimRankBirth`**. -/
theorem discrete_multidim_finite_t_rank_birth {p n : ℕ}
    (Φ : (Fin p → ℝ) → (Fin n → ℝ)) (h : ℝ) (θ₀ u : Fin p → ℝ)
    (Q0 : Euc p →ₗ[ℝ] Euc p →ₗ[ℝ] Euc n) (D2l : Euc n → Euc n → ℝ) (P_perp : Euc n →ₗ[ℝ] Euc n)
    (W0 V2 : Submodule ℝ (Euc p)) (c0 c2 L2 M1 M2 : ℝ)
    (hc0 : 0 < c0) (hc2 : 0 < c2) (hL2 : 0 ≤ L2) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hV2_ker : V2 ≤ LinearMap.ker (secantMapEuc Φ h θ₀)) (hW0_coerc : ∀ w ∈ W0, c0 * ‖w‖ ≤ ‖secantMapEuc Φ h θ₀ w‖)
    (hP_ker : ∀ w ∈ W0, P_perp (secantMapEuc Φ h θ₀ w) = 0) (hP_le : ∀ y : Euc n, ‖P_perp y‖ ≤ ‖y‖)
    (hV2_coerc : ∀ v ∈ V2, c2 * ‖v‖ ≤ ‖P_perp (Q0 (toEuc u) v)‖) (hV2_lip : ∀ v ∈ V2, ‖Q0 (toEuc u) v‖ ≤ L2 * ‖v‖)
    (hQ_W0 : ∀ t : ℝ, t ≠ 0 → ∀ w ∈ W0, ‖discretePorteousMapEuc Φ t h θ₀ u w‖ ≤ M1 * ‖w‖)
    (hQ_V2 : ∀ t : ℝ, t ≠ 0 → ∀ v ∈ V2, ‖discretePorteousMapEuc Φ t h θ₀ u v - Q0 (toEuc u) v‖ ≤ M2 * |t| * ‖v‖)
    (hD2l_pos : ∀ y : Euc n, y ≠ 0 → 0 < D2l y y) :
    W0 ⊓ V2 = ⊥ ∧ ∃ t_birth : ℝ, 0 < t_birth ∧ ∀ (t : ℝ), 0 < |t| → |t| < t_birth → ∀ w ∈ W0, ∀ v ∈ V2, w + v ≠ 0 →
      secantMapEuc Φ h (θ₀ + t • u) (w + v) ≠ 0 ∧ 0 < D2l (secantMapEuc Φ h (θ₀ + t • u) (w + v)) (secantMapEuc Φ h (θ₀ + t • u) (w + v)) := by
  refine multidim_finite_t_rank_birth (secantMapEuc Φ h θ₀) Q0 (fun t => secantMapEuc Φ h (θ₀ + t • u)) D2l P_perp W0 V2 (toEuc u)
    c0 c2 L2 M1 M2 hc0 hc2 hL2 hM1 hM2 hV2_ker hW0_coerc hP_ker hP_le hV2_coerc hV2_lip ?_ hD2l_pos
  intro t w hw v hv; have hv0 : secantMapEuc Φ h θ₀ v = 0 := LinearMap.mem_ker.mp (hV2_ker hv)
  by_cases ht : t = 0
  · subst ht; simp [hv0]
  · rw [show secantMapEuc Φ h (θ₀ + t • u) (w + v) - (secantMapEuc Φ h θ₀ w + t • Q0 (toEuc u) v) =
        t • discretePorteousMapEuc Φ t h θ₀ u w + t • (discretePorteousMapEuc Φ t h θ₀ u v - Q0 (toEuc u) v) by
      rw [map_add, discrete_awakening_euc Φ ht h θ₀ u w, discrete_awakening_euc Φ ht h θ₀ u v, hv0, zero_add, smul_sub]; abel]
    have h1 := norm_add_le (t • discretePorteousMapEuc Φ t h θ₀ u w) (t • (discretePorteousMapEuc Φ t h θ₀ u v - Q0 (toEuc u) v))
    rw [norm_smul, norm_smul, Real.norm_eq_abs] at h1
    linarith [mul_le_mul_of_nonneg_left (hQ_W0 t ht w hw) (abs_nonneg t), mul_le_mul_of_nonneg_left (hQ_V2 t ht v hv) (abs_nonneg t),
      show |t| * (M1 * ‖w‖) = M1 * |t| * ‖w‖ by ring,
      show |t| * (M2 * |t| * ‖v‖) = M2 * t ^ 2 * ‖v‖ by linear_combination M2 * ‖v‖ * (by rw [← sq, sq_abs] : |t| * |t| = t ^ 2)]

/-- **Quantitative Finite-`h` Agreement with `MultidimRankBirth` (Limit-Free)**:
Reuses `multidim_finite_t_rank_birth`, proves finite-`h` (`h > 0`) coercivity transfer and exact
discrepancy bounds against `DPhi0 + t • D2Phi0 u` and `DPhi_t`, and proves simultaneous strict birth
of `D_h Φ(θ₀ + t u)` on `(W0 ⊔ V2) \ {0}` under `(L2 |t| + e_V) e_W < (c0 - e_W)(c2 |t| - e_V)`. -/
theorem finite_h_quantitative_agreement_with_multidim_rank_birth {p n : ℕ}
    (Φ : (Fin p → ℝ) → (Fin n → ℝ)) {h : ℝ} (hh : 0 < h) (θ₀ u : Fin p → ℝ)
    (DPhi0 : Euc p →ₗ[ℝ] Euc n) (D2Phi0 : Euc p →ₗ[ℝ] Euc p →ₗ[ℝ] Euc n)
    (DPhi_t : ℝ → Euc p →ₗ[ℝ] Euc n) (D2l : Euc n → Euc n → ℝ) (P_perp : Euc n →ₗ[ℝ] Euc n)
    (W0 V2 : Submodule ℝ (Euc p)) (c0 c2 L2 M1 M2 K1 K2 M1_h M2_h : ℝ)
    (hc0 : 0 < c0) (hc2 : 0 < c2) (hL2 : 0 ≤ L2) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hM1_h : 0 ≤ M1_h) (hM2_h : 0 ≤ M2_h)
    (hV2_ker : V2 ≤ LinearMap.ker DPhi0) (hW0_coerc : ∀ w ∈ W0, c0 * ‖w‖ ≤ ‖DPhi0 w‖)
    (hP_ker : ∀ w ∈ W0, P_perp (DPhi0 w) = 0) (hP_le : ∀ y : Euc n, ‖P_perp y‖ ≤ ‖y‖)
    (hV2_coerc : ∀ v ∈ V2, c2 * ‖v‖ ≤ ‖P_perp (D2Phi0 (toEuc u) v)‖) (hV2_lip : ∀ v ∈ V2, ‖D2Phi0 (toEuc u) v‖ ≤ L2 * ‖v‖)
    (hrem : ∀ (t : ℝ), ∀ w ∈ W0, ∀ v ∈ V2, ‖DPhi_t t (w + v) - (DPhi0 w + t • D2Phi0 (toEuc u) v)‖ ≤ M1 * |t| * ‖w‖ + M2 * t ^ 2 * ‖v‖)
    (hD2l_pos : ∀ y : Euc n, y ≠ 0 → 0 < D2l y y)
    (hD1_err : ∀ z ∈ W0 ⊔ V2, ‖secantMapEuc Φ h θ₀ z - DPhi0 z‖ ≤ K1 * h * ‖z‖)
    (hQ_W0 : ∀ t : ℝ, t ≠ 0 → ∀ w ∈ W0, ‖discretePorteousMapEuc Φ t h θ₀ u w‖ ≤ M1_h * ‖w‖)
    (hQ_V2_err : ∀ t : ℝ, t ≠ 0 → ∀ v ∈ V2, ‖discretePorteousMapEuc Φ t h θ₀ u v - D2Phi0 (toEuc u) v‖ ≤ (K2 * h + M2_h * |t|) * ‖v‖) :
    (W0 ⊓ V2 = ⊥ ∧ ∃ t_birth : ℝ, 0 < t_birth ∧ ∀ (t : ℝ), 0 < |t| → |t| < t_birth →
      ∀ w ∈ W0, ∀ v ∈ V2, w + v ≠ 0 → DPhi_t t (w + v) ≠ 0 ∧ 0 < D2l (DPhi_t t (w + v)) (DPhi_t t (w + v))) ∧
    (∀ w ∈ W0, (c0 - K1 * h) * ‖w‖ ≤ ‖secantMapEuc Φ h θ₀ w‖) ∧
    (∀ t : ℝ, t ≠ 0 → ∀ v ∈ V2, (c2 - K2 * h - M2_h * |t|) * ‖v‖ ≤ ‖P_perp (discretePorteousMapEuc Φ t h θ₀ u v)‖ ∧
      ‖discretePorteousMapEuc Φ t h θ₀ u v‖ ≤ (L2 + K2 * h + M2_h * |t|) * ‖v‖) ∧
    (∀ t : ℝ, t ≠ 0 → ∀ w ∈ W0, ∀ v ∈ V2,
      ‖secantMapEuc Φ h (θ₀ + t • u) (w + v) - (DPhi0 w + t • D2Phi0 (toEuc u) v)‖ ≤ (K1 * h + M1_h * |t|) * ‖w‖ + (K1 * h + K2 * |t| * h + M2_h * t ^ 2) * ‖v‖ ∧
      ‖secantMapEuc Φ h (θ₀ + t • u) (w + v) - DPhi_t t (w + v)‖ ≤ (K1 * h + (M1 + M1_h) * |t|) * ‖w‖ + (K1 * h + K2 * |t| * h + (M2 + M2_h) * t ^ 2) * ‖v‖) ∧
    (∀ t : ℝ, t ≠ 0 → let e_W := K1 * h + M1_h * |t|; let e_V := K1 * h + K2 * |t| * h + M2_h * t ^ 2
      e_W < c0 → e_V < c2 * |t| → (L2 * |t| + e_V) * e_W < (c0 - e_W) * (c2 * |t| - e_V) →
      ∀ w ∈ W0, ∀ v ∈ V2, w + v ≠ 0 → secantMapEuc Φ h (θ₀ + t • u) (w + v) ≠ 0 ∧
        0 < D2l (secantMapEuc Φ h (θ₀ + t • u) (w + v)) (secantMapEuc Φ h (θ₀ + t • u) (w + v))) := by
  set D0 := secantMapEuc Φ h θ₀; set Dt := fun (t : ℝ) => secantMapEuc Φ h (θ₀ + t • u); set Qt := fun (t : ℝ) => discretePorteousMapEuc Φ t h θ₀ u
  have hcont := multidim_finite_t_rank_birth DPhi0 D2Phi0 DPhi_t D2l P_perp W0 V2 (toEuc u)
    c0 c2 L2 M1 M2 hc0 hc2 hL2 hM1 hM2 hV2_ker hW0_coerc hP_ker hP_le hV2_coerc hV2_lip hrem hD2l_pos
  have hdisc : ∀ t : ℝ, t ≠ 0 → ∀ w ∈ W0, ∀ v ∈ V2,
      ‖Dt t (w + v) - (DPhi0 w + t • D2Phi0 (toEuc u) v)‖ ≤ (K1 * h + M1_h * |t|) * ‖w‖ + (K1 * h + K2 * |t| * h + M2_h * t ^ 2) * ‖v‖ ∧
      ‖Dt t (w + v) - DPhi_t t (w + v)‖ ≤ (K1 * h + (M1 + M1_h) * |t|) * ‖w‖ + (K1 * h + K2 * |t| * h + (M2 + M2_h) * t ^ 2) * ‖v‖ := fun t ht w hw v hv => by
    have hv0 : DPhi0 v = 0 := LinearMap.mem_ker.mp (hV2_ker hv)
    have hlin : ‖Dt t (w + v) - (DPhi0 w + t • D2Phi0 (toEuc u) v)‖ ≤ (K1 * h + M1_h * |t|) * ‖w‖ + (K1 * h + K2 * |t| * h + M2_h * t ^ 2) * ‖v‖ := by
      rw [show Dt t (w + v) - (DPhi0 w + t • D2Phi0 (toEuc u) v) = ((D0 w - DPhi0 w) + t • Qt t w) + ((D0 v - DPhi0 v) + t • (Qt t v - D2Phi0 (toEuc u) v)) by
        rw [map_add, discrete_awakening_euc Φ ht h θ₀ u w, discrete_awakening_euc Φ ht h θ₀ u v, hv0, sub_zero, smul_sub]; abel]
      have h1 := norm_add_le ((D0 w - DPhi0 w) + t • Qt t w) ((D0 v - DPhi0 v) + t • (Qt t v - D2Phi0 (toEuc u) v))
      have h2 := norm_add_le (D0 w - DPhi0 w) (t • Qt t w); have h3 := norm_add_le (D0 v - DPhi0 v) (t • (Qt t v - D2Phi0 (toEuc u) v))
      rw [norm_smul, Real.norm_eq_abs] at h2 h3
      linarith [hD1_err w (Submodule.mem_sup_left hw), hD1_err v (Submodule.mem_sup_right hv),
        mul_le_mul_of_nonneg_left (hQ_W0 t ht w hw) (abs_nonneg t), mul_le_mul_of_nonneg_left (hQ_V2_err t ht v hv) (abs_nonneg t),
        show |t| * (M1_h * ‖w‖) = M1_h * |t| * ‖w‖ by ring,
        show |t| * ((K2 * h + M2_h * |t|) * ‖v‖) = (K2 * |t| * h + M2_h * t ^ 2) * ‖v‖ by linear_combination M2_h * ‖v‖ * (by rw [← sq, sq_abs] : |t| * |t| = t ^ 2)]
    have hrew := norm_sub_le (Dt t (w + v) - (DPhi0 w + t • D2Phi0 (toEuc u) v)) (DPhi_t t (w + v) - (DPhi0 w + t • D2Phi0 (toEuc u) v))
    rw [show (Dt t (w + v) - (DPhi0 w + t • D2Phi0 (toEuc u) v)) - (DPhi_t t (w + v) - (DPhi0 w + t • D2Phi0 (toEuc u) v)) = Dt t (w + v) - DPhi_t t (w + v) by abel] at hrew
    exact ⟨hlin, by linarith [hrem t w hw v hv]⟩
  refine ⟨hcont, fun w hw => by have htri := norm_sub_le (D0 w) (D0 w - DPhi0 w); rw [sub_sub_cancel] at htri; linarith [hW0_coerc w hw, hD1_err w (Submodule.mem_sup_left hw)],
    fun t ht v hv => by
      have h1 := norm_sub_le (P_perp (Qt t v)) (P_perp (Qt t v - D2Phi0 (toEuc u) v)); rw [← map_sub, sub_sub_cancel] at h1
      have h2 := norm_add_le (D2Phi0 (toEuc u) v) (Qt t v - D2Phi0 (toEuc u) v); rw [add_sub_cancel] at h2
      exact ⟨by linarith [hV2_coerc v hv, hP_le (Qt t v - D2Phi0 (toEuc u) v), hQ_V2_err t ht v hv], by linarith [hV2_lip v hv, hQ_V2_err t ht v hv]⟩, hdisc, ?_⟩
  intro t ht e_W e_V heW heV hdet w hw v hv hwv
  set y := Dt t (w + v); set r := y - (DPhi0 w + t • D2Phi0 (toEuc u) v)
  have hr_bd : ‖r‖ ≤ e_W * ‖w‖ + e_V * ‖v‖ := (hdisc t ht w hw v hv).1
  have hest1 : (c2 * |t| - e_V) * ‖v‖ - e_W * ‖w‖ ≤ ‖y‖ := by
    have hPy : P_perp y - P_perp r = t • P_perp (D2Phi0 (toEuc u) v) := by
      rw [show y = DPhi0 w + t • D2Phi0 (toEuc u) v + r by dsimp [r]; abel, map_add, map_add, hP_ker w hw, zero_add, map_smul]; abel
    have htri := norm_sub_le (P_perp y) (P_perp r); rw [hPy, norm_smul, Real.norm_eq_abs] at htri
    linarith [mul_le_mul_of_nonneg_left (hV2_coerc v hv) (abs_nonneg t), hP_le y, hP_le r]
  have hest2 : (c0 - e_W) * ‖w‖ - (L2 * |t| + e_V) * ‖v‖ ≤ ‖y‖ := by
    have htri := norm_sub_le y (t • D2Phi0 (toEuc u) v + r); rw [show y - (t • D2Phi0 (toEuc u) v + r) = DPhi0 w by dsimp [r]; abel] at htri
    have hadd := norm_add_le (t • D2Phi0 (toEuc u) v) r; rw [norm_smul, Real.norm_eq_abs] at hadd
    linarith [mul_le_mul_of_nonneg_left (hV2_lip v hv) (abs_nonneg t), hW0_coerc w hw]
  have heW_nn : 0 ≤ e_W := add_nonneg (mul_nonneg hK1 hh.le) (mul_nonneg hM1_h (abs_nonneg t))
  have heV_nn : 0 ≤ e_V := add_nonneg (add_nonneg (mul_nonneg hK1 hh.le) (mul_nonneg (mul_nonneg hK2 (abs_nonneg t)) hh.le)) (mul_nonneg hM2_h (sq_nonneg t))
  have hb_nn : 0 ≤ L2 * |t| + e_V := add_nonneg (mul_nonneg hL2 (abs_nonneg t)) heV_nn
  have hwv_pos : 0 < ‖w‖ + ‖v‖ := lt_of_lt_of_le (norm_pos_iff.mpr hwv) (norm_add_le w v)
  have hy_pos : 0 < ‖y‖ := by
    set a := c0 - e_W; set b := L2 * |t| + e_V; set c := e_W; set d := c2 * |t| - e_V
    have h1 : (a * d - b * c) * ‖w‖ ≤ (d + b) * ‖y‖ := by nlinarith
    have h2 : (a * d - b * c) * ‖v‖ ≤ (c + a) * ‖y‖ := by nlinarith
    exact pos_of_mul_pos_right (by nlinarith : 0 < (a + b + c + d) * ‖y‖) (by linarith)
  have hy_ne : y ≠ 0 := fun h0 => by rw [h0, norm_zero] at hy_pos; exact lt_irrefl 0 hy_pos
  exact ⟨hy_ne, hD2l_pos y hy_ne⟩

end
end
end Paper.Chapters.Ch04_ThirdJetCascades.DiscreteMultidimBirth
