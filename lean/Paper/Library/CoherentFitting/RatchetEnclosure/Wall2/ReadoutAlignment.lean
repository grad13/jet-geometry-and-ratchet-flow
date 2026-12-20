module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.ScaleInvariantSNR
public import Paper.Library.Common.SchurLDLTAlgebra
public import Paper.Library.RatchetFlow.GrassmannAMGM.MatrixTraceDetAMGM

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.ReadoutAlignment`

Rank-`r` readout factorization alignment margin floor via pure-rational 1-step Schur elimination
(zero eigenvalues, zero spectral theorem, zero polar decomposition, zero square roots):
- `proj_sandwich_schur_loewner_floor`: for `PosDef` `G, K` with `K ⪯ G` and `ρ · det G ≤ det K`,
  `ρ · wᵀ G w ≤ wᵀ K w` for all `w`.
- `readout_alignment_margin_floor_of_loewner_sandwich`: primary eigenvalue-free, square-root-free
  theorem taking direct Loewner sandwiches on `gram V_out` and `gram H_coh`.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner
  (gram pairing quadForm gram_isHermitian quadForm_gram_eq_sum_sq quadForm_gram_nonneg)
open Paper.Library.RatchetFlow.GrassmannAMGM.MatrixAMGMFloor
  (posDef_det_gt_zero posDef_of_posSemidef_det_pos)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (grassmannAlign_le_one)
open Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_add_le)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
  (spatialLayerAct spatialChainEval)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Frobenius, Gram & Sandwich Helpers -/

private lemma trace_gram_eq_frobSq {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) :
    (gram X).trace = frobSq X := by
  unfold gram frobSq Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (sq _).symm

private lemma frobSq_transpose_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq Aᵀ = frobSq A := by
  unfold frobSq
  rw [Finset.sum_comm]
  rfl

private lemma quadForm_congr_mat {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) (G : Matrix (Fin q) (Fin q) ℝ) (v : Fin p → ℝ) :
    quadForm (M * G * Mᵀ) v = quadForm G (Mᵀ *ᵥ v) := by
  unfold quadForm
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma frobSq_mul_ge_of_gram_lower {p r s : ℕ}
    (B : Matrix (Fin p) (Fin r) ℝ) (M : Matrix (Fin r) (Fin s) ℝ) {μ : ℝ}
    (hcoerc : ∀ u : Fin r → ℝ, μ * (u ⬝ᵥ u) ≤ quadForm (gram B) u) :
    μ * frobSq M ≤ frobSq (B * M) := by
  have hcol : ∀ j : Fin s,
      μ * ∑ k : Fin r, (M k j) ^ 2 ≤ ∑ c : Fin p, ((B * M) c j) ^ 2 := fun j => by
    let u : Fin r → ℝ := fun k => M k j
    have hdot : u ⬝ᵥ u = ∑ k : Fin r, (M k j) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => (sq _).symm
    have hquad : quadForm (gram B) u = ∑ c : Fin p, ((B * M) c j) ^ 2 := by
      rw [quadForm_gram_eq_sum_sq]
      exact Finset.sum_congr rfl fun _ _ => by simp [u, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    simpa [hdot, hquad] using hcoerc u
  calc μ * frobSq M = ∑ j : Fin s, μ * ∑ k : Fin r, (M k j) ^ 2 := by
        unfold frobSq; rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ j : Fin s, ∑ c : Fin p, ((B * M) c j) ^ 2 := Finset.sum_le_sum fun j _ => hcol j
    _ = frobSq (B * M) := by unfold frobSq; exact Finset.sum_comm

private lemma frobSq_mul_le_of_gram_upper {p r s : ℕ}
    (A : Matrix (Fin p) (Fin r) ℝ) (M : Matrix (Fin r) (Fin s) ℝ) {Λ : ℝ}
    (hup : ∀ u : Fin r → ℝ, quadForm (gram A) u ≤ Λ * (u ⬝ᵥ u)) :
    frobSq (A * M) ≤ Λ * frobSq M := by
  have hcol : ∀ j : Fin s,
      ∑ c : Fin p, ((A * M) c j) ^ 2 ≤ Λ * ∑ k : Fin r, (M k j) ^ 2 := fun j => by
    let u : Fin r → ℝ := fun k => M k j
    have hdot : u ⬝ᵥ u = ∑ k : Fin r, (M k j) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => (sq _).symm
    have hquad : quadForm (gram A) u = ∑ c : Fin p, ((A * M) c j) ^ 2 := by
      rw [quadForm_gram_eq_sum_sq]
      exact Finset.sum_congr rfl fun _ _ => by simp [u, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    simpa [hdot, hquad] using hup u
  calc frobSq (A * M) = ∑ j : Fin s, ∑ c : Fin p, ((A * M) c j) ^ 2 := by
        unfold frobSq; exact Finset.sum_comm
    _ ≤ ∑ j : Fin s, Λ * ∑ k : Fin r, (M k j) ^ 2 := Finset.sum_le_sum fun j _ => hcol j
    _ = Λ * frobSq M := by unfold frobSq; rw [Finset.sum_comm, Finset.mul_sum]

private lemma frobSq_le_of_quadForm_le {p q r : ℕ}
    (X : Matrix (Fin p) (Fin r) ℝ) (Y : Matrix (Fin q) (Fin r) ℝ) {α : ℝ}
    (h : ∀ u : Fin r → ℝ, α * quadForm (gram X) u ≤ quadForm (gram Y) u) :
    α * frobSq X ≤ frobSq Y := by
  rw [← trace_gram_eq_frobSq X, ← trace_gram_eq_frobSq Y]
  calc α * (gram X).trace = ∑ i : Fin r, α * (gram X) i i := by
        unfold Matrix.trace Matrix.diag
        exact Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin r, (gram Y) i i := Finset.sum_le_sum fun i _ => by
        simpa [quadForm, dotProduct, Matrix.mulVec, Pi.single_apply] using h (Pi.single i 1)
    _ = (gram Y).trace := rfl

private lemma frobSq_mul_le_frobSq_mul {p q r s : ℕ}
    (X : Matrix (Fin p) (Fin r) ℝ) (Y : Matrix (Fin q) (Fin r) ℝ) (M : Matrix (Fin r) (Fin s) ℝ)
    {α : ℝ} (h : ∀ u : Fin r → ℝ, α * quadForm (gram X) u ≤ quadForm (gram Y) u) :
    α * frobSq (X * M) ≤ frobSq (Y * M) := by
  have hcol : ∀ j : Fin s,
      α * ∑ c : Fin p, ((X * M) c j) ^ 2 ≤ ∑ c : Fin q, ((Y * M) c j) ^ 2 := fun j => by
    let u : Fin r → ℝ := fun k => M k j
    have hX : quadForm (gram X) u = ∑ c : Fin p, ((X * M) c j) ^ 2 := by
      rw [quadForm_gram_eq_sum_sq]
      exact Finset.sum_congr rfl fun _ _ => by simp [u, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have hY : quadForm (gram Y) u = ∑ c : Fin q, ((Y * M) c j) ^ 2 := by
      rw [quadForm_gram_eq_sum_sq]
      exact Finset.sum_congr rfl fun _ _ => by simp [u, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    simpa [hX, hY] using h u
  calc α * frobSq (X * M) = ∑ j : Fin s, α * ∑ c : Fin p, ((X * M) c j) ^ 2 := by
        unfold frobSq; rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ j : Fin s, ∑ c : Fin q, ((Y * M) c j) ^ 2 := Finset.sum_le_sum fun j _ => hcol j
    _ = frobSq (Y * M) := by unfold frobSq; exact Finset.sum_comm

private lemma mul_lo_le_frobSq {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) {μ : ℝ}
    (hlo : ∀ u : Fin r → ℝ, μ * (u ⬝ᵥ u) ≤ quadForm (gram X) u) :
    (r : ℝ) * μ ≤ frobSq X := by
  calc (r : ℝ) * μ = ∑ _i : Fin r, μ := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i : Fin r, (gram X) i i := Finset.sum_le_sum fun i _ => by
        simpa [quadForm, dotProduct, Matrix.mulVec, Pi.single_apply] using hlo (Pi.single i 1)
    _ = (gram X).trace := rfl
    _ = frobSq X := trace_gram_eq_frobSq X

private lemma frobSq_le_mul_hi {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) {Λ : ℝ}
    (hhi : ∀ u : Fin r → ℝ, quadForm (gram X) u ≤ Λ * (u ⬝ᵥ u)) :
    frobSq X ≤ (r : ℝ) * Λ := by
  calc frobSq X = (gram X).trace := (trace_gram_eq_frobSq X).symm
    _ = ∑ i : Fin r, (gram X) i i := rfl
    _ ≤ ∑ _i : Fin r, Λ := Finset.sum_le_sum fun i _ => by
        simpa [quadForm, dotProduct, Matrix.mulVec, Pi.single_apply] using hhi (Pi.single i 1)
    _ = (r : ℝ) * Λ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **Pure-Rational Projection Sandwich Schur Loewner Floor** (zero eigenvalues, zero `√`):
for positive-definite `G, K : Matrix (Fin r) (Fin r) ℝ` with `K ⪯ G` and `ρ · det G ≤ det K`,
`ρ · wᵀ G w ≤ wᵀ K w` holds for every vector `w : Fin r → ℝ`. -/
theorem proj_sandwich_schur_loewner_floor {r : ℕ}
    {G K : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) (hK : K.PosDef)
    (hKG : ∀ u : Fin r → ℝ, quadForm K u ≤ quadForm G u)
    {ρ : ℝ} (hρ_det : ρ * G.det ≤ K.det) :
    ∀ w : Fin r → ℝ, ρ * quadForm G w ≤ quadForm K w :=
  Paper.Library.RatchetFlow.GrassmannAMGM.MatrixAMGMFloor.proj_sandwich_schur_loewner_floor
    hG hK hKG hρ_det

/-! ## Section 2 — Pure-Polynomial Projection Floor & Primary Alignment Theorem -/

private lemma posDef_of_loewner_lower {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ)
    {μ : ℝ} (hμ : 0 < μ) (hlo : ∀ u : Fin r → ℝ, μ * (u ⬝ᵥ u) ≤ quadForm (gram X) u) :
    (gram X).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gram_isHermitian X) fun u hu => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have hu_pos : 0 < u ⬝ᵥ u :=
    Finset.sum_pos' (fun j _ => mul_self_nonneg (u j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  simpa only [star_trivial, quadForm] using lt_of_lt_of_le (mul_pos hμ hu_pos) (hlo u)

private lemma proj_bounds_of_loewner_lower {m r : ℕ} (H : Matrix (Fin m) (Fin r) ℝ)
    {μ : ℝ} (hμ : 0 < μ) (hlo : ∀ u : Fin r → ℝ, μ * (u ⬝ᵥ u) ≤ quadForm (gram H) u)
    (z : Fin m → ℝ) :
    z ⬝ᵥ ((H * (gram H)⁻¹ * Hᵀ) *ᵥ z) ≤ z ⬝ᵥ z ∧
      μ * (z ⬝ᵥ ((H * (gram H)⁻¹ * Hᵀ) *ᵥ z)) ≤ z ⬝ᵥ ((H * Hᵀ) *ᵥ z) := by
  let A := gram H
  have hA_pd : A.PosDef := posDef_of_loewner_lower H hμ hlo
  have hA_sym : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA_pd.isHermitian
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (posDef_det_gt_zero hA_pd).ne'
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_unit
  have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_unit
  let v : Fin r → ℝ := A⁻¹ *ᵥ (Hᵀ *ᵥ z)
  have hAv : A *ᵥ v = Hᵀ *ᵥ z := by dsimp [v]; rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
  have hzP : z ⬝ᵥ ((H * A⁻¹ * Hᵀ) *ᵥ z) = v ⬝ᵥ (A *ᵥ v) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hAv, dotProduct_comm,
      Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]
  have hzH : z ⬝ᵥ ((H * Hᵀ) *ᵥ z) = v ⬝ᵥ ((A * A) *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hAv,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_sym, Matrix.mulVec_mulVec,
      dotProduct_comm]
  have hle1 : z ⬝ᵥ ((H * A⁻¹ * Hᵀ) *ᵥ z) ≤ z ⬝ᵥ z := by
    let p : Fin m → ℝ := H *ᵥ v
    have hpp : p ⬝ᵥ p = v ⬝ᵥ (A *ᵥ v) := by
      dsimp [p]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
      rfl
    have hzp : z ⬝ᵥ p = v ⬝ᵥ (A *ᵥ v) := by
      dsimp [p]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hAv, dotProduct_comm]
    have hnn : 0 ≤ (z - p) ⬝ᵥ (z - p) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hexp : (z - p) ⬝ᵥ (z - p) = z ⬝ᵥ z - v ⬝ᵥ (A *ᵥ v) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm p z, hzp, hpp]
      ring
    linarith
  have hle2 : μ * (z ⬝ᵥ ((H * A⁻¹ * Hᵀ) *ᵥ z)) ≤ z ⬝ᵥ ((H * Hᵀ) *ᵥ z) := by
    let Δ : Matrix (Fin r) (Fin r) ℝ := A - μ • 1
    have hΔ_sym : Δᵀ = Δ := by
      rw [Matrix.transpose_sub, hA_sym, Matrix.transpose_smul, Matrix.transpose_one]
    have hpoly : A * A - μ • A = μ • Δ + Δ * Δ := by
      dsimp [Δ]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_sub]
      abel
    have hΔ_nn : 0 ≤ v ⬝ᵥ (Δ *ᵥ v) := by
      have h := hlo v
      simp only [Δ, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, quadForm] at h ⊢
      linarith
    have hΔsq_nn : 0 ≤ v ⬝ᵥ ((Δ * Δ) *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΔ_sym]
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hpoly_v : v ⬝ᵥ ((A * A) *ᵥ v) - μ * (v ⬝ᵥ (A *ᵥ v)) =
        μ * (v ⬝ᵥ (Δ *ᵥ v)) + v ⬝ᵥ ((Δ * Δ) *ᵥ v) := by
      have h := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => v ⬝ᵥ (M *ᵥ v)) hpoly
      simpa only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_add, dotProduct_smul, smul_eq_mul] using h
    rw [hzP, hzH]
    linarith [mul_nonneg hμ.le hΔ_nn]
  exact ⟨hle1, hle2⟩

private lemma pair_quadForm_lower_of_align {m r : ℕ}
    (X Y : Matrix (Fin m) (Fin r) ℝ) {μ_Y ρ : ℝ}
    (hX_pd : (gram X).PosDef) (hμY : 0 < μ_Y) (hρ_pos : 0 < ρ)
    (hY_lo : ∀ u : Fin r → ℝ, μ_Y * (u ⬝ᵥ u) ≤ quadForm (gram Y) u)
    (hρ_det : ρ * ((gram X).det * (gram Y).det) ≤ (pairing X Y).det ^ 2) :
    ∀ w : Fin r → ℝ, μ_Y * ρ * quadForm (gram X) w ≤ quadForm (gram (pairing X Y)ᵀ) w := by
  let A := gram Y
  let G := gram X
  let P := pairing X Y
  have hA_pd : A.PosDef := posDef_of_loewner_lower Y hμY hY_lo
  have hA_sym : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA_pd.isHermitian
  have hA_det_pos : 0 < A.det := posDef_det_gt_zero hA_pd
  have hG_det_pos : 0 < G.det := posDef_det_gt_zero hX_pd
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_det_pos.ne'
  let K : Matrix (Fin r) (Fin r) ℝ := P * A⁻¹ * Pᵀ
  have hK_eq_M : K = (Y * A⁻¹ * Pᵀ)ᵀ * (Y * A⁻¹ * Pᵀ) := by
    have hAinv_sym : A⁻¹ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hA_sym]
    calc K = P * (A⁻¹ * A) * A⁻¹ * Pᵀ := by rw [Matrix.nonsing_inv_mul A hA_unit, Matrix.mul_one]
      _ = (Y * A⁻¹ * Pᵀ)ᵀ * (Y * A⁻¹ * Pᵀ) := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAinv_sym]
            simp only [A, gram, Matrix.mul_assoc]
  have hK_psd : K.PosSemidef := by
    have hK_sym : Kᵀ = K := by rw [hK_eq_M, Matrix.transpose_mul, Matrix.transpose_transpose]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hK_sym) fun u => ?_
    rw [star_trivial, hK_eq_M, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hK_det_mul : K.det * A.det = P.det ^ 2 := by
    simp only [K, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    calc P.det * A.det⁻¹ * P.det * A.det = P.det ^ 2 * (A.det⁻¹ * A.det) := by ring
      _ = P.det ^ 2 := by rw [inv_mul_cancel₀ hA_det_pos.ne', mul_one]
  have hρ_G_le_K : ρ * G.det ≤ K.det :=
    le_of_mul_le_mul_right (by rw [hK_det_mul]; simpa [mul_assoc] using hρ_det) hA_det_pos
  have hK_pd : K.PosDef :=
    posDef_of_posSemidef_det_pos hK_psd (lt_of_lt_of_le (mul_pos hρ_pos hG_det_pos) hρ_G_le_K)
  have hK_mat : K = Xᵀ * (Y * A⁻¹ * Yᵀ) * X := by
    simp only [K, P, pairing, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hKG : ∀ u : Fin r → ℝ, quadForm K u ≤ quadForm G u := fun u => by
    have hb := (proj_bounds_of_loewner_lower Y hμY hY_lo (X *ᵥ u)).1
    have hKq : quadForm K u = (X *ᵥ u) ⬝ᵥ ((Y * A⁻¹ * Yᵀ) *ᵥ (X *ᵥ u)) := by
      have h := quadForm_congr_mat Xᵀ (Y * A⁻¹ * Yᵀ) u
      rw [Matrix.transpose_transpose] at h
      rw [hK_mat, h]
      rfl
    have hGq : quadForm G u = (X *ᵥ u) ⬝ᵥ (X *ᵥ u) := by
      unfold quadForm G gram
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]
    dsimp only [A] at hKq
    rw [hKq, hGq]
    exact hb
  have hfloor := proj_sandwich_schur_loewner_floor hX_pd hK_pd hKG hρ_G_le_K
  intro w
  have hb := (proj_bounds_of_loewner_lower Y hμY hY_lo (X *ᵥ w)).2
  have hKq : quadForm K w = (X *ᵥ w) ⬝ᵥ ((Y * A⁻¹ * Yᵀ) *ᵥ (X *ᵥ w)) := by
    have h := quadForm_congr_mat Xᵀ (Y * A⁻¹ * Yᵀ) w
    rw [Matrix.transpose_transpose] at h
    rw [hK_mat, h]
    rfl
  have hPq : quadForm (gram Pᵀ) w = (X *ᵥ w) ⬝ᵥ ((Y * Yᵀ) *ᵥ (X *ᵥ w)) := by
    have hPt : gram Pᵀ = Xᵀ * (Y * Yᵀ) * X := by
      simp only [gram, P, pairing, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have h := quadForm_congr_mat Xᵀ (Y * Yᵀ) w
    rw [Matrix.transpose_transpose] at h
    rw [hPt, h]
    rfl
  dsimp only [A] at hKq
  calc μ_Y * ρ * quadForm G w = μ_Y * (ρ * quadForm G w) := by ring
    _ ≤ μ_Y * quadForm K w := mul_le_mul_of_nonneg_left (hfloor w) hμY.le
    _ ≤ quadForm (gram Pᵀ) w := by
        rw [hKq, hPq]
        exact hb

/-- **Primary Eigenvalue-Free, Square-Root-Free Readout Alignment Margin Floor**:
derives the alignment margin floor directly from pure-quadratic Loewner sandwiches
`μ_V • 1 ⪯ gram V_out ⪯ Λ_V • 1` and `μ_H • 1 ⪯ gram H_coh ⪯ Λ_H • 1` via 1-step rational Schur
elimination (`proj_sandwich_schur_loewner_floor`). -/
theorem readout_alignment_margin_floor_of_loewner_sandwich
    {C m r : ℕ} (hr : 0 < r)
    (W_out : Matrix (Fin C) (Fin m) ℝ) (B_C : Matrix (Fin C) (Fin r) ℝ)
    (V_out H_coh : Matrix (Fin m) (Fin r) ℝ)
    (hfact : W_out = B_C * V_outᵀ)
    (hB_pos : 0 < frobSq B_C)
    {ρ_align_VH κ_V κ_H μ_V Λ_V μ_H Λ_H c_B c_marg γ_tr γ_test : ℝ}
    (hρ_pos : 0 < ρ_align_VH) (hκV : 1 ≤ κ_V) (hκH : 1 ≤ κ_H)
    (hcB : 0 < c_B) (hcmarg : 0 < c_marg)
    (hμV_pos : 0 < μ_V) (hΛV_le : Λ_V ≤ κ_V * μ_V)
    (hV_lo : ∀ u : Fin r → ℝ, μ_V * (u ⬝ᵥ u) ≤ quadForm (gram V_out) u)
    (hV_hi : ∀ u : Fin r → ℝ, quadForm (gram V_out) u ≤ Λ_V * (u ⬝ᵥ u))
    (hμH_pos : 0 < μ_H) (hΛH_le : Λ_H ≤ κ_H * μ_H)
    (hH_lo : ∀ u : Fin r → ℝ, μ_H * (u ⬝ᵥ u) ≤ quadForm (gram H_coh) u)
    (hH_hi : ∀ u : Fin r → ℝ, quadForm (gram H_coh) u ≤ Λ_H * (u ⬝ᵥ u))
    (hρ_VH : ρ_align_VH ≤ (pairing V_out H_coh).det ^ 2 / ((gram V_out).det * (gram H_coh).det))
    (hB_coerc : ∀ u : Fin r → ℝ, c_B * frobSq B_C * (u ⬝ᵥ u) ≤ quadForm (gram B_C) u)
    (hmarg : c_marg * frobSq (W_out * H_coh) ≤ (γ_tr - γ_test) ^ 2) :
    let G_coh : ℝ := frobSq H_coh
    let ρ_align : ℝ := c_marg * c_B * ρ_align_VH / min κ_V κ_H
    0 < frobSq W_out ∧
    0 < G_coh ∧
    0 < ρ_align ∧
    (ρ_align_VH / ((r : ℝ) * min κ_V κ_H)) * frobSq V_out * frobSq H_coh ≤ frobSq (pairing V_out H_coh) ∧
    c_B * (ρ_align_VH / min κ_V κ_H) * frobSq W_out * G_coh ≤ frobSq (W_out * H_coh) ∧
    ρ_align * frobSq W_out * G_coh ≤ (γ_tr - γ_test) ^ 2 := by
  intro G_coh ρ_align
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hκV_pos : 0 < κ_V := lt_of_lt_of_le zero_lt_one hκV
  have hκH_pos : 0 < κ_H := lt_of_lt_of_le zero_lt_one hκH
  have hmin_pos : 0 < min κ_V κ_H := lt_min hκV_pos hκH_pos
  have hρ_align_pos : 0 < ρ_align := by dsimp [ρ_align]; positivity
  have hV_pd : (gram V_out).PosDef := posDef_of_loewner_lower V_out hμV_pos hV_lo
  have hH_pd : (gram H_coh).PosDef := posDef_of_loewner_lower H_coh hμH_pos hH_lo
  have hV_frob_lo := mul_lo_le_frobSq V_out hV_lo
  have hV_frob_hi := frobSq_le_mul_hi V_out hV_hi
  have hH_frob_lo := mul_lo_le_frobSq H_coh hH_lo
  have hH_frob_hi := frobSq_le_mul_hi H_coh hH_hi
  have hV_frob_pos : 0 < frobSq V_out := lt_of_lt_of_le (mul_pos hrpos hμV_pos) hV_frob_lo
  have hH_frob_pos : 0 < frobSq H_coh := lt_of_lt_of_le (mul_pos hrpos hμH_pos) hH_frob_lo
  have hW_lo : c_B * frobSq B_C * frobSq V_out ≤ frobSq W_out := by
    rw [hfact, ← frobSq_transpose_eq V_out]
    exact frobSq_mul_ge_of_gram_lower B_C V_outᵀ hB_coerc
  have hfrob_W_pos : 0 < frobSq W_out := lt_of_lt_of_le (by positivity) hW_lo
  have h_r_cB_le_one : (r : ℝ) * c_B ≤ 1 :=
    le_of_mul_le_mul_right (by linarith [mul_lo_le_frobSq B_C hB_coerc]) hB_pos
  have hdet_prod_pos : 0 < (gram V_out).det * (gram H_coh).det :=
    mul_pos (posDef_det_gt_zero hV_pd) (posDef_det_gt_zero hH_pd)
  have hρ_mul : ρ_align_VH * ((gram V_out).det * (gram H_coh).det) ≤
      (pairing V_out H_coh).det ^ 2 := (le_div_iff₀ hdet_prod_pos).mp hρ_VH
  have hρ_swap : ρ_align_VH * ((gram H_coh).det * (gram V_out).det) ≤
      (pairing H_coh V_out).det ^ 2 := by
    have ht : pairing H_coh V_out = (pairing V_out H_coh)ᵀ := by
      unfold pairing
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [ht, Matrix.det_transpose, mul_comm (gram H_coh).det]
    exact hρ_mul
  have hquad_H := pair_quadForm_lower_of_align V_out H_coh hV_pd hμH_pos hρ_pos hH_lo hρ_mul
  have hquad_V : ∀ w : Fin r → ℝ,
      μ_V * ρ_align_VH * quadForm (gram H_coh) w ≤ quadForm (gram (pairing V_out H_coh)) w := by
    have ht : (pairing H_coh V_out)ᵀ = pairing V_out H_coh := by
      unfold pairing
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    intro w
    have h := pair_quadForm_lower_of_align H_coh V_out hH_pd hμV_pos hρ_pos hV_lo hρ_swap w
    rw [ht] at h
    exact h
  have hpair_V : μ_V * ρ_align_VH * frobSq H_coh ≤ frobSq (pairing V_out H_coh) :=
    frobSq_le_of_quadForm_le H_coh (pairing V_out H_coh) hquad_V
  have hpair_H : μ_H * ρ_align_VH * frobSq V_out ≤ frobSq (pairing V_out H_coh) := by
    rw [← frobSq_transpose_eq (pairing V_out H_coh)]
    exact frobSq_le_of_quadForm_le V_out (pairing V_out H_coh)ᵀ hquad_H
  have hμV_ge : frobSq V_out / ((r : ℝ) * κ_V) ≤ μ_V :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [hV_frob_hi, hΛV_le, hrpos])
  have hμH_ge : frobSq H_coh / ((r : ℝ) * κ_H) ≤ μ_H :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [hH_frob_hi, hΛH_le, hrpos])
  have hpair_frob : (ρ_align_VH / ((r : ℝ) * min κ_V κ_H)) * frobSq V_out * frobSq H_coh ≤
      frobSq (pairing V_out H_coh) := by
    rcases le_total κ_V κ_H with hVH | hHV
    · rw [min_eq_left hVH]
      calc (ρ_align_VH / ((r : ℝ) * κ_V)) * frobSq V_out * frobSq H_coh
          = (frobSq V_out / ((r : ℝ) * κ_V)) * ρ_align_VH * frobSq H_coh := by ring
        _ ≤ μ_V * ρ_align_VH * frobSq H_coh :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμV_ge hρ_pos.le) hH_frob_pos.le
        _ ≤ frobSq (pairing V_out H_coh) := hpair_V
    · rw [min_eq_right hHV]
      calc (ρ_align_VH / ((r : ℝ) * κ_H)) * frobSq V_out * frobSq H_coh
          = (frobSq H_coh / ((r : ℝ) * κ_H)) * ρ_align_VH * frobSq V_out := by ring
        _ ≤ μ_H * ρ_align_VH * frobSq V_out :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμH_ge hρ_pos.le) hV_frob_pos.le
        _ ≤ frobSq (pairing V_out H_coh) := hpair_H
  have hWT : W_outᵀ = V_out * B_Cᵀ := by rw [hfact, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hWH_V : c_B * (ρ_align_VH / κ_V) * frobSq W_out * frobSq H_coh ≤ frobSq (W_out * H_coh) := by
    have hW_hi : frobSq W_out ≤ Λ_V * frobSq B_C := by
      rw [← frobSq_transpose_eq W_out, hWT, ← frobSq_transpose_eq B_C]
      exact frobSq_mul_le_of_gram_upper V_out B_Cᵀ hV_hi
    have hWH_lo : c_B * frobSq B_C * frobSq (pairing V_out H_coh) ≤ frobSq (W_out * H_coh) := by
      rw [show W_out * H_coh = B_C * pairing V_out H_coh by rw [hfact, Matrix.mul_assoc]; rfl]
      exact frobSq_mul_ge_of_gram_lower B_C (pairing V_out H_coh) hB_coerc
    have hΛV_div : Λ_V / κ_V ≤ μ_V := (div_le_iff₀ hκV_pos).mpr (by linarith [hΛV_le])
    calc c_B * (ρ_align_VH / κ_V) * frobSq W_out * frobSq H_coh
        ≤ c_B * (ρ_align_VH / κ_V) * (Λ_V * frobSq B_C) * frobSq H_coh :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_hi (by positivity)) hH_frob_pos.le
      _ = c_B * frobSq B_C * ((Λ_V / κ_V) * ρ_align_VH * frobSq H_coh) := by ring
      _ ≤ c_B * frobSq B_C * (μ_V * ρ_align_VH * frobSq H_coh) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛV_div hρ_pos.le) hH_frob_pos.le)
            (by positivity)
      _ ≤ c_B * frobSq B_C * frobSq (pairing V_out H_coh) :=
          mul_le_mul_of_nonneg_left hpair_V (by positivity)
      _ ≤ frobSq (W_out * H_coh) := hWH_lo
  have hWH_H : c_B * (ρ_align_VH / κ_H) * frobSq W_out * frobSq H_coh ≤ frobSq (W_out * H_coh) := by
    have hWHT : (W_out * H_coh)ᵀ = (pairing V_out H_coh)ᵀ * B_Cᵀ := by
      rw [hfact, Matrix.mul_assoc, Matrix.transpose_mul]; rfl
    have hWH_μ : μ_H * ρ_align_VH * frobSq W_out ≤ frobSq (W_out * H_coh) := by
      have h := frobSq_mul_le_frobSq_mul V_out (pairing V_out H_coh)ᵀ B_Cᵀ hquad_H
      rwa [← hWT, ← hWHT, frobSq_transpose_eq, frobSq_transpose_eq] at h
    calc c_B * (ρ_align_VH / κ_H) * frobSq W_out * frobSq H_coh
        = ((r : ℝ) * c_B) * ((frobSq H_coh / ((r : ℝ) * κ_H)) * ρ_align_VH * frobSq W_out) := by
            field_simp [hrpos.ne', hκH_pos.ne']
      _ ≤ 1 * ((frobSq H_coh / ((r : ℝ) * κ_H)) * ρ_align_VH * frobSq W_out) :=
            mul_le_mul_of_nonneg_right h_r_cB_le_one (by positivity)
      _ = (frobSq H_coh / ((r : ℝ) * κ_H)) * ρ_align_VH * frobSq W_out := one_mul _
      _ ≤ μ_H * ρ_align_VH * frobSq W_out :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμH_ge hρ_pos.le) hfrob_W_pos.le
      _ ≤ frobSq (W_out * H_coh) := hWH_μ
  have hreadout_floor : c_B * (ρ_align_VH / min κ_V κ_H) * frobSq W_out * G_coh ≤
      frobSq (W_out * H_coh) := by
    dsimp [G_coh]
    rcases le_total κ_V κ_H with hVH | hHV
    · rwa [min_eq_left hVH]
    · rwa [min_eq_right hHV]
  have halign_out : ρ_align * frobSq W_out * G_coh ≤ (γ_tr - γ_test) ^ 2 := by
    calc ρ_align * frobSq W_out * G_coh
        = c_marg * (c_B * (ρ_align_VH / min κ_V κ_H) * frobSq W_out * G_coh) := by
          dsimp [ρ_align]; ring
      _ ≤ c_marg * frobSq (W_out * H_coh) := mul_le_mul_of_nonneg_left hreadout_floor hcmarg.le
      _ ≤ (γ_tr - γ_test) ^ 2 := hmarg
  exact ⟨hfrob_W_pos, hH_frob_pos, hρ_align_pos, hpair_frob, hreadout_floor, halign_out⟩

end
end Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
