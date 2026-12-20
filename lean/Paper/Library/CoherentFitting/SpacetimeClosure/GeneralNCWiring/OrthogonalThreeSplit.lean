module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCWiring.ValleyContrastBasis

/-!
# `GeneralNCWiring.OrthogonalThreeSplit`

General `(M1)+(M2)` multi-stage trace adapters (`generalStageZTrace`, `generalStageHTrace`,
`generalStageLogit`), exact `L^2(μ)` orthogonal 3-split & within-valley Poincaré
absorption (`general_stage_orthogonal_three_split_and_poincare`), and minibatch bridge.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_zero vecNorm_smul
    vecNorm_add_le vecNorm_sub_le dotProduct_le_vecNorm_mul)
open Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
  (weightedLSE lse_bregman_nonneg_0p10 lse_quad_upper_0p10)
open Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
  (HasClassMargin)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
  (m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.MiniBatchLaplacianVariance
  (powersetCard_linear_avg powersetCard_centered_sq_avg)
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel

noncomputable section
set_option autoImplicit false

/-- General `(M1)+(M2)` multi-stage pre-activation trace across arbitrary heterogeneous widths
`m : ℕ → ℕ`, arbitrary linear stage operators `(A_in, A_stage)`, and arbitrary trainable biases
`(b_in, b_stage)` (`0` `P_⊥`, `0` frozen `z_2 1_m`). -/
def generalStageZTrace (σ : ℝ → ℝ) {d : ℕ} {m : ℕ → ℕ}
    (A_in : (Fin d → ℝ) →ₗ[ℝ] (Fin (m 0) → ℝ)) (b_in : Fin (m 0) → ℝ)
    (A_stage : ∀ ℓ : ℕ, (Fin (m ℓ) → ℝ) →ₗ[ℝ] (Fin (m (ℓ + 1)) → ℝ))
    (b_stage : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (x : Fin d → ℝ) : ∀ ℓ : ℕ, Fin (m ℓ) → ℝ
  | 0 => A_in x + b_in
  | ℓ + 1 => A_stage ℓ (fun j => σ (generalStageZTrace σ A_in b_in A_stage b_stage x ℓ j)) + b_stage ℓ

/-- General `(M1)+(M2)` multi-stage post-activation trace `h_ℓ(x) = σ ∘ z_ℓ(x)`. -/
def generalStageHTrace (σ : ℝ → ℝ) {d : ℕ} {m : ℕ → ℕ}
    (A_in : (Fin d → ℝ) →ₗ[ℝ] (Fin (m 0) → ℝ)) (b_in : Fin (m 0) → ℝ)
    (A_stage : ∀ ℓ : ℕ, (Fin (m ℓ) → ℝ) →ₗ[ℝ] (Fin (m (ℓ + 1)) → ℝ))
    (b_stage : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (x : Fin d → ℝ) (ℓ : ℕ) : Fin (m ℓ) → ℝ :=
  fun i => σ (generalStageZTrace σ A_in b_in A_stage b_stage x ℓ i)

/-- General `(M1)+(M2)` multi-stage readout logits at depth `L_hid` via arbitrary linear readout
`A_out` and trainable bias `b_out`. -/
def generalStageLogit (σ : ℝ → ℝ) {d C : ℕ} {m : ℕ → ℕ}
    (A_in : (Fin d → ℝ) →ₗ[ℝ] (Fin (m 0) → ℝ)) (b_in : Fin (m 0) → ℝ)
    (A_stage : ∀ ℓ : ℕ, (Fin (m ℓ) → ℝ) →ₗ[ℝ] (Fin (m (ℓ + 1)) → ℝ))
    (b_stage : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (L_hid : ℕ) (A_out : (Fin (m L_hid) → ℝ) →ₗ[ℝ] (Fin C → ℝ)) (b_out : Fin C → ℝ)
    (x : Fin d → ℝ) : Fin C → ℝ :=
  A_out (generalStageHTrace σ A_in b_in A_stage b_stage x L_hid) + b_out

/-- Linear-stage operator adapter embedding `BareMLPParam k m d C` into `generalStageZTrace`. -/
def bareMLPStageOp {k m d C : ℕ} (θ : BareMLPParam k m d C) (ℓ : ℕ) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  if h : ℓ < k + 1 then (θ.W_hid ⟨ℓ, h⟩).mulVecLin else 0

/-- Stage bias adapter embedding `BareMLPParam k m d C` into `generalStageZTrace`. -/
def bareMLPStageBias {k m d C : ℕ} (θ : BareMLPParam k m d C) (ℓ : ℕ) : Fin m → ℝ :=
  if h : ℓ < k + 1 then θ.b_hid ⟨ℓ, h⟩ else 0

lemma bareMLPTrace_eq_generalStageTrace (σ : ℝ → ℝ) {k m d C : ℕ}
    (θ : BareMLPParam k m d C) (x : Fin d → ℝ) (ℓ : Fin (k + 2)) :
    bareMLPZTrace σ θ x ℓ =
      generalStageZTrace σ θ.W₁.mulVecLin θ.b₁ (bareMLPStageOp θ) (bareMLPStageBias θ) x ℓ.val ∧
    bareMLPHTrace σ θ x ℓ =
      generalStageHTrace σ θ.W₁.mulVecLin θ.b₁ (bareMLPStageOp θ) (bareMLPStageBias θ) x ℓ.val := by
  have hz : ∀ r : Fin (k + 2), bareMLPZTrace σ θ x r =
      generalStageZTrace σ θ.W₁.mulVecLin θ.b₁ (bareMLPStageOp θ) (bareMLPStageBias θ) x r.val := by
    refine Fin.induction ?_ fun j ih => ?_
    · rw [Fin.val_zero, bareMLPZTrace_zero]; rfl
    · rw [Fin.val_castSucc] at ih
      rw [Fin.val_succ, bareMLPZTrace_succ]
      change θ.W_hid j *ᵥ bareMLPHTrace σ θ x j.castSucc + θ.b_hid j =
        bareMLPStageOp θ j.val (fun r => σ (generalStageZTrace σ θ.W₁.mulVecLin θ.b₁
          (bareMLPStageOp θ) (bareMLPStageBias θ) x j.val r)) + bareMLPStageBias θ j.val
      simp only [bareMLPStageOp, bareMLPStageBias, j.isLt, ↓reduceDIte, Matrix.mulVecLin_apply]
      congr 2; ext r; unfold bareMLPHTrace; rw [ih]
  refine ⟨hz ℓ, ?_⟩
  ext i; simp only [bareMLPHTrace, generalStageHTrace, hz ℓ]

lemma bareMLPLogit_eq_generalStageLogit (σ : ℝ → ℝ) {k m d C : ℕ}
    (θ : BareMLPParam k m d C) (x : Fin d → ℝ) :
    bareMLPLogit σ θ x =
      generalStageLogit σ θ.W₁.mulVecLin θ.b₁ (bareMLPStageOp θ) (bareMLPStageBias θ)
        (k + 1) θ.W_out.mulVecLin θ.b_out x := by
  unfold bareMLPLogit generalStageLogit
  rw [(bareMLPTrace_eq_generalStageTrace σ θ x (Fin.last (k + 1))).2, Fin.val_last]
  rfl


/-- **General `(M1)+(M2)` Orthogonal 3-Split, Energy Conservation & Within-Valley Poincaré Absorption**:
for ANY `N ≥ 2`, `C ≥ 2`, valley partition `y : Fin N → Fin C` (`N_c ≥ 1`), orthonormal contrast basis
`U_μ : Matrix (Fin N) (Fin r) ℝ`, and ANY heterogeneous-fiber matrices `D : m_out × N`, `H : m_in × N`:
1. `(1 / N) • (D * Hᵀ) = (d_bar ⊗ h_bar) + D_coh * H_cohᵀ + (1 / N) • (D_intra * H_intraᵀ)`,
2. Pythagorean energy conservation `(1 / N) frobSq = vecNormSq mean + frobSq coh + (1 / N) frobSq intra`,
3. Within-valley Poincaré gap `λ_tr > 0` bounds `‖(1 / N) (D_intra * H_intraᵀ)‖_F ≤ (1 / λ_tr) √(E_dir_D E_dir_H)`,
4. Any linear stage operator matrix update `ΔW = (-η) • ((1 / N) • (D * Hᵀ))` inherits the exact
   3-split and `(|η| / λ_tr) √(E_dir_D E_dir_H)` intra-valley error ceiling. -/
theorem general_stage_orthogonal_three_split_and_poincare
    {N C r m_out m_in : ℕ} (hN : 2 ≤ N) (_hC : 2 ≤ C)
    (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c)
    (U_μ : Matrix (Fin N) (Fin r) ℝ)
    (hU_orth : (1 / (N : ℝ)) • (U_μᵀ * U_μ) = 1)
    (hU_zero : ∀ a : Fin r, ∑ s : Fin N, U_μ s a = 0)
    (hU_complete : ∀ (v : Fin N → ℝ) (s : Fin N),
      valleyAvgProj y v s =
        globalAvg v + (1 / (N : ℝ)) * ∑ a : Fin r, (∑ s' : Fin N, U_μ s' a * v s') * U_μ s a)
    (D : Matrix (Fin m_out) (Fin N) ℝ) (H : Matrix (Fin m_in) (Fin N) ℝ) :
    let d_bar : Fin m_out → ℝ := fun i => globalAvg (D i)
    let h_bar : Fin m_in → ℝ := fun j => globalAvg (H j)
    let D_coh : Matrix (Fin m_out) (Fin r) ℝ := (1 / (N : ℝ)) • (D * U_μ)
    let H_coh : Matrix (Fin m_in) (Fin r) ℝ := (1 / (N : ℝ)) • (H * U_μ)
    let D_intra : Matrix (Fin m_out) (Fin N) ℝ := Matrix.of fun i s => D i s - valleyAvgProj y (D i) s
    let H_intra : Matrix (Fin m_in) (Fin N) ℝ := Matrix.of fun j s => H j s - valleyAvgProj y (H j) s
    (1 / (N : ℝ)) • (D * Hᵀ) =
      Matrix.of (fun i j => d_bar i * h_bar j) + D_coh * H_cohᵀ +
        (1 / (N : ℝ)) • (D_intra * H_intraᵀ) ∧
    (1 / (N : ℝ)) * frobSq D = vecNormSq d_bar + frobSq D_coh + (1 / (N : ℝ)) * frobSq D_intra ∧
    (1 / (N : ℝ)) * frobSq H = vecNormSq h_bar + frobSq H_coh + (1 / (N : ℝ)) * frobSq H_intra ∧
    (∀ {lam_tr E_dir_D E_dir_H : ℝ}, 0 < lam_tr →
      lam_tr * ((1 / (N : ℝ)) * frobSq D_intra) ≤ E_dir_D →
      lam_tr * ((1 / (N : ℝ)) * frobSq H_intra) ≤ E_dir_H →
      Real.sqrt (frobSq ((1 / (N : ℝ)) • (D_intra * H_intraᵀ))) ≤
        (1 / lam_tr) * Real.sqrt (E_dir_D * E_dir_H)) ∧
    (∀ {η lam_tr E_dir_D E_dir_H : ℝ}, 0 < lam_tr →
      lam_tr * ((1 / (N : ℝ)) * frobSq D_intra) ≤ E_dir_D →
      lam_tr * ((1 / (N : ℝ)) * frobSq H_intra) ≤ E_dir_H →
      (-η) • ((1 / (N : ℝ)) • (D * Hᵀ)) =
        (-η) • (Matrix.of (fun i j => d_bar i * h_bar j) + D_coh * H_cohᵀ) +
          (-η) • ((1 / (N : ℝ)) • (D_intra * H_intraᵀ)) ∧
      Real.sqrt (frobSq ((-η) • ((1 / (N : ℝ)) • (D_intra * H_intraᵀ)))) ≤
        (|η| / lam_tr) * Real.sqrt (E_dir_D * E_dir_H)) := by
  intro d_bar h_bar D_coh H_coh D_intra H_intra
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hU_orth_entry : ∀ a b : Fin r, (1 / (N : ℝ)) * ∑ s : Fin N, U_μ s a * U_μ s b =
      if a = b then 1 else 0 := fun a b => by
    have h := congrFun (congrFun hU_orth a) b
    simpa [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul] using h
  have hval_intra_zero : ∀ {p q : ℕ} (A : Matrix (Fin p) (Fin N) ℝ) (B : Matrix (Fin q) (Fin N) ℝ),
      (Matrix.of fun i s => valleyAvgProj y (A i) s) *
        (Matrix.of fun j s => B j s - valleyAvgProj y (B j) s)ᵀ = 0 := by
    intro p q A B
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Matrix.of_apply]
    have hadj := valleyAvgProj_selfAdjoint y (A i) (fun s => B j s - valleyAvgProj y (B j) s)
    have hsub : ∀ s : Fin N, valleyAvgProj y (fun s' => B j s' - valleyAvgProj y (B j) s') s = 0 := fun s => by
      have hid := valleyAvgProj_idem y (B j) hNc s
      unfold valleyAvgProj valleyAvg at hid ⊢
      simp_rw [Finset.sum_sub_distrib, mul_sub] at hid ⊢
      linarith
    rw [hadj]
    exact Finset.sum_eq_zero fun s _ => by rw [hsub s, mul_zero]
  have hintra_val_zero : ∀ {p q : ℕ} (A : Matrix (Fin p) (Fin N) ℝ) (B : Matrix (Fin q) (Fin N) ℝ),
      (Matrix.of fun i s => A i s - valleyAvgProj y (A i) s) *
        (Matrix.of fun j s => valleyAvgProj y (B j) s)ᵀ = 0 := fun A B => by
    calc (Matrix.of fun i s => A i s - valleyAvgProj y (A i) s) *
          (Matrix.of fun j s => valleyAvgProj y (B j) s)ᵀ
      _ = ((Matrix.of fun j s => valleyAvgProj y (B j) s) *
            (Matrix.of fun i s => A i s - valleyAvgProj y (A i) s)ᵀ)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (0 : Matrix _ _ ℝ)ᵀ := by rw [hval_intra_zero B A]
      _ = 0 := Matrix.transpose_zero
  have hgen_three_split : ∀ {p q : ℕ} (A : Matrix (Fin p) (Fin N) ℝ) (B : Matrix (Fin q) (Fin N) ℝ),
      (1 / (N : ℝ)) • (A * Bᵀ) =
        Matrix.of (fun i j => globalAvg (A i) * globalAvg (B j)) +
          ((1 / (N : ℝ)) • (A * U_μ)) * ((1 / (N : ℝ)) • (B * U_μ))ᵀ +
          (1 / (N : ℝ)) • ((Matrix.of fun i s => A i s - valleyAvgProj y (A i) s) *
            (Matrix.of fun j s => B j s - valleyAvgProj y (B j) s)ᵀ) := by
    intro p q A B
    let A_val : Matrix (Fin p) (Fin N) ℝ := Matrix.of fun i s => valleyAvgProj y (A i) s
    let B_val : Matrix (Fin q) (Fin N) ℝ := Matrix.of fun j s => valleyAvgProj y (B j) s
    let A_intra : Matrix (Fin p) (Fin N) ℝ := Matrix.of fun i s => A i s - valleyAvgProj y (A i) s
    let B_intra : Matrix (Fin q) (Fin N) ℝ := Matrix.of fun j s => B j s - valleyAvgProj y (B j) s
    let a_bar : Fin p → ℝ := fun i => globalAvg (A i)
    let b_bar : Fin q → ℝ := fun j => globalAvg (B j)
    let A_coh : Matrix (Fin p) (Fin r) ℝ := (1 / (N : ℝ)) • (A * U_μ)
    let B_coh : Matrix (Fin q) (Fin r) ℝ := (1 / (N : ℝ)) • (B * U_μ)
    have hval_eq : ∀ {t : ℕ} (M : Matrix (Fin t) (Fin N) ℝ) (i : Fin t) (s : Fin N),
        valleyAvgProj y (M i) s =
          globalAvg (M i) + ∑ a : Fin r, ((1 / (N : ℝ)) • (M * U_μ)) i a * U_μ s a := fun M i s => by
      rw [hU_complete (M i) s, Finset.mul_sum]
      refine congrArg (globalAvg (M i) + ·) (Finset.sum_congr rfl fun a _ => ?_)
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hval_prod : (1 / (N : ℝ)) • (A_val * B_valᵀ) =
        Matrix.of (fun i j => a_bar i * b_bar j) + A_coh * B_cohᵀ := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
        Matrix.of_apply, smul_eq_mul, A_val, B_val]
      have hpt : ∀ s : Fin N, valleyAvgProj y (A i) s * valleyAvgProj y (B j) s =
          a_bar i * b_bar j + a_bar i * (∑ b : Fin r, B_coh j b * U_μ s b) +
            b_bar j * (∑ a : Fin r, A_coh i a * U_μ s a) +
            ∑ a : Fin r, ∑ b : Fin r, (A_coh i a * B_coh j b) * (U_μ s a * U_μ s b) := fun s => by
        rw [hval_eq A i s, hval_eq B j s]
        change (a_bar i + ∑ a : Fin r, A_coh i a * U_μ s a) *
            (b_bar j + ∑ b : Fin r, B_coh j b * U_μ s b) = _
        simp_rw [add_mul, mul_add, Finset.mul_sum, Finset.sum_mul]
        have hswap : (∑ b : Fin r, ∑ a : Fin r, A_coh i a * U_μ s a * (B_coh j b * U_μ s b)) =
            ∑ a : Fin r, ∑ b : Fin r, A_coh i a * B_coh j b * (U_μ s a * U_μ s b) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hswap]; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : ∑ s : Fin N, a_bar i * ∑ b : Fin r, B_coh j b * U_μ s b = 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hU_zero, mul_zero, Finset.sum_const_zero, mul_zero]
      have h2 : ∑ s : Fin N, b_bar j * ∑ a : Fin r, A_coh i a * U_μ s a = 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hU_zero, mul_zero, Finset.sum_const_zero, mul_zero]
      have h3 : (1 / (N : ℝ)) * ∑ s : Fin N, ∑ a : Fin r, ∑ b : Fin r,
          A_coh i a * B_coh j b * (U_μ s a * U_μ s b) = ∑ a : Fin r, A_coh i a * B_coh j a := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_eq_single a]
        · rw [← Finset.mul_sum, show (1 / (N : ℝ)) * (A_coh i a * B_coh j a * ∑ s : Fin N, U_μ s a * U_μ s a) =
              (A_coh i a * B_coh j a) * ((1 / (N : ℝ)) * ∑ s : Fin N, U_μ s a * U_μ s a) by ring,
            hU_orth_entry a a]; simp
        · intro b _ hba
          rw [← Finset.mul_sum, show (1 / (N : ℝ)) * (A_coh i a * B_coh j b * ∑ s : Fin N, U_μ s a * U_μ s b) =
              (A_coh i a * B_coh j b) * ((1 / (N : ℝ)) * ∑ s : Fin N, U_μ s a * U_μ s b) by ring,
            hU_orth_entry a b]; simp [hba.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [h1, h2, add_zero, add_zero, mul_add, h3]
      congr 1; field_simp [hN_pos.ne']
    have hA_eq : A = A_val + A_intra := by ext i s; simp [A_val, A_intra]
    have hB_eq : B = B_val + B_intra := by ext j s; simp [B_val, B_intra]
    have hdecomp : (1 / (N : ℝ)) • (A * Bᵀ) =
        (1 / (N : ℝ)) • (A_val * B_valᵀ) + (1 / (N : ℝ)) • (A_intra * B_intraᵀ) := by
      calc (1 / (N : ℝ)) • (A * Bᵀ)
        _ = (1 / (N : ℝ)) • ((A_val + A_intra) * (B_val + B_intra)ᵀ) := by rw [← hA_eq, ← hB_eq]
        _ = (1 / (N : ℝ)) • (A_val * B_valᵀ + A_val * B_intraᵀ +
              (A_intra * B_valᵀ + A_intra * B_intraᵀ)) := by
            rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        _ = (1 / (N : ℝ)) • (A_val * B_valᵀ + A_intra * B_intraᵀ) := by
            rw [hval_intra_zero A B, hintra_val_zero A B, add_zero, zero_add]
        _ = (1 / (N : ℝ)) • (A_val * B_valᵀ) + (1 / (N : ℝ)) • (A_intra * B_intraᵀ) := smul_add _ _ _
    rw [hdecomp, hval_prod]
  have hmain : (1 / (N : ℝ)) • (D * Hᵀ) =
      Matrix.of (fun i j => d_bar i * h_bar j) + D_coh * H_cohᵀ + (1 / (N : ℝ)) • (D_intra * H_intraᵀ) :=
    hgen_three_split D H
  have hpyth : ∀ {p : ℕ} (A : Matrix (Fin p) (Fin N) ℝ),
      (1 / (N : ℝ)) * frobSq A =
        vecNormSq (fun i => globalAvg (A i)) + frobSq ((1 / (N : ℝ)) • (A * U_μ)) +
          (1 / (N : ℝ)) * frobSq (Matrix.of fun i s => A i s - valleyAvgProj y (A i) s) := by
    intro p A
    have hmat := hgen_three_split A A
    have htr : ∀ i : Fin p, ((1 / (N : ℝ)) • (A * Aᵀ)) i i =
        (Matrix.of (fun i j => globalAvg (A i) * globalAvg (A j)) +
          ((1 / (N : ℝ)) • (A * U_μ)) * ((1 / (N : ℝ)) • (A * U_μ))ᵀ +
          (1 / (N : ℝ)) • ((Matrix.of fun i s => A i s - valleyAvgProj y (A i) s) *
            (Matrix.of fun j s => A j s - valleyAvgProj y (A j) s)ᵀ)) i i :=
      fun i => congrFun (congrFun hmat i) i
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => htr i
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, smul_eq_mul, ← sq, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum
  have hpoinc : ∀ {lam_tr E_dir_D E_dir_H : ℝ}, 0 < lam_tr →
      lam_tr * ((1 / (N : ℝ)) * frobSq D_intra) ≤ E_dir_D →
      lam_tr * ((1 / (N : ℝ)) * frobSq H_intra) ≤ E_dir_H →
      Real.sqrt (frobSq ((1 / (N : ℝ)) • (D_intra * H_intraᵀ))) ≤
        (1 / lam_tr) * Real.sqrt (E_dir_D * E_dir_H) := by
    intro lam_tr E_dir_D E_dir_H hlam hPD hPH
    have hfrob_mul : frobSq (D_intra * H_intraᵀ) ≤ frobSq D_intra * frobSq H_intra := by
      unfold frobSq; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => D_intra i s) (fun s => H_intra j s)
    have hscaled : frobSq ((1 / (N : ℝ)) • (D_intra * H_intraᵀ)) ≤
        ((1 / (N : ℝ)) * frobSq D_intra) * ((1 / (N : ℝ)) * frobSq H_intra) := by
      have heq : frobSq ((1 / (N : ℝ)) • (D_intra * H_intraᵀ)) =
          (1 / (N : ℝ)) ^ 2 * frobSq (D_intra * H_intraᵀ) := by
        unfold frobSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [Matrix.smul_apply, mul_pow]
      rw [heq]
      exact (mul_le_mul_of_nonneg_left hfrob_mul (sq_nonneg _)).trans_eq (by ring)
    have hfD_nn : 0 ≤ (1 / (N : ℝ)) * frobSq D_intra :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hfH_nn : 0 ≤ (1 / (N : ℝ)) * frobSq H_intra :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hED_nn : 0 ≤ E_dir_D := (mul_nonneg hlam.le hfD_nn).trans hPD
    have hPD' : (1 / (N : ℝ)) * frobSq D_intra ≤ E_dir_D / lam_tr := (le_div_iff₀ hlam).mpr (by linarith)
    have hPH' : (1 / (N : ℝ)) * frobSq H_intra ≤ E_dir_H / lam_tr := (le_div_iff₀ hlam).mpr (by linarith)
    have hprod_le : frobSq ((1 / (N : ℝ)) • (D_intra * H_intraᵀ)) ≤
        (1 / lam_tr) ^ 2 * (E_dir_D * E_dir_H) :=
      hscaled.trans ((mul_le_mul hPD' hPH' hfH_nn (div_nonneg hED_nn hlam.le)).trans_eq (by ring))
    exact (Real.sqrt_le_sqrt hprod_le).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
  refine ⟨hmain, hpyth D, hpyth H,
    fun hlam hPD hPH => hpoinc hlam hPD hPH, fun {η lam_tr E_dir_D E_dir_H} hlam hPD hPH => ⟨?_, ?_⟩⟩
  · rw [hmain, smul_add]
  · have hfs : frobSq ((-η) • ((1 / (N : ℝ)) • (D_intra * H_intraᵀ))) =
        |η| ^ 2 * frobSq ((1 / (N : ℝ)) • (D_intra * H_intraᵀ)) := by
      unfold frobSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, sq_abs]; ring
    rw [hfs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hpoinc hlam hPD hPH) (abs_nonneg _)).trans_eq (by ring)

/-- Concrete dense-MLP specialization of `general_stage_orthogonal_three_split_and_poincare`
to every hidden weight step `θ'.W_hid ℓ - θ.W_hid ℓ` of `bareMLPCESGDStep`. -/
theorem bareMLP_step_orthogonal_three_split_and_poincare
    (W : OrderKJetMotherWavelet) {k m d C N r : ℕ} (hN : 2 ≤ N) (hC : 2 ≤ C)
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c)
    (U_μ : Matrix (Fin N) (Fin r) ℝ)
    (hU_orth : (1 / (N : ℝ)) • (U_μᵀ * U_μ) = 1)
    (hU_zero : ∀ a : Fin r, ∑ s : Fin N, U_μ s a = 0)
    (hU_complete : ∀ (v : Fin N → ℝ) (s : Fin N),
      valleyAvgProj y v s =
        globalAvg v + (1 / (N : ℝ)) * ∑ a : Fin r, (∑ s' : Fin N, U_μ s' a * v s') * U_μ s a)
    (η₁ η_b1 : ℝ) (η_hid η_bhid : Fin (k + 1) → ℝ) (η_out η_bout : ℝ)
    (θ : BareMLPParam k m d C) (ℓ : Fin (k + 1)) :
    let θ' := bareMLPCESGDStep W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ
    let D : Matrix (Fin m) (Fin N) ℝ := Matrix.of fun i s => bareMLPDeltaTrace W θ (X s) (y s) ℓ.succ i
    let H : Matrix (Fin m) (Fin N) ℝ := Matrix.of fun j s => bareMLPHTrace W.σ θ (X s) ℓ.castSucc j
    let d_bar : Fin m → ℝ := fun i => globalAvg (D i)
    let h_bar : Fin m → ℝ := fun j => globalAvg (H j)
    let D_coh : Matrix (Fin m) (Fin r) ℝ := (1 / (N : ℝ)) • (D * U_μ)
    let H_coh : Matrix (Fin m) (Fin r) ℝ := (1 / (N : ℝ)) • (H * U_μ)
    let D_intra : Matrix (Fin m) (Fin N) ℝ := Matrix.of fun i s => D i s - valleyAvgProj y (D i) s
    let H_intra : Matrix (Fin m) (Fin N) ℝ := Matrix.of fun j s => H j s - valleyAvgProj y (H j) s
    (1 / (N : ℝ)) • (D * Hᵀ) =
      Matrix.of (fun i j => d_bar i * h_bar j) + D_coh * H_cohᵀ +
        (1 / (N : ℝ)) • (D_intra * H_intraᵀ) ∧
    θ'.W_hid ℓ - θ.W_hid ℓ =
      (-η_hid ℓ) • (Matrix.of (fun i j => d_bar i * h_bar j) + D_coh * H_cohᵀ) +
        (-η_hid ℓ) • ((1 / (N : ℝ)) • (D_intra * H_intraᵀ)) ∧
    (∀ {lam_tr E_dir_D E_dir_H : ℝ}, 0 < lam_tr →
      lam_tr * ((1 / (N : ℝ)) * frobSq D_intra) ≤ E_dir_D →
      lam_tr * ((1 / (N : ℝ)) * frobSq H_intra) ≤ E_dir_H →
      Real.sqrt (frobSq ((1 / (N : ℝ)) • (D_intra * H_intraᵀ))) ≤
        (1 / lam_tr) * Real.sqrt (E_dir_D * E_dir_H) ∧
      Real.sqrt (frobSq ((-η_hid ℓ) • ((1 / (N : ℝ)) • (D_intra * H_intraᵀ)))) ≤
        (|η_hid ℓ| / lam_tr) * Real.sqrt (E_dir_D * E_dir_H)) := by
  intro θ' D H d_bar h_bar D_coh H_coh D_intra H_intra
  have hgen := general_stage_orthogonal_three_split_and_poincare hN hC y hNc U_μ
    hU_orth hU_zero hU_complete D H
  have hdiff := (bareMLPCESGDStep_diff_eq W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ).2.2.1 ℓ
  refine ⟨hgen.1, ?_, fun hlam hPD hPH => ⟨hgen.2.2.2.1 hlam hPD hPH, (hgen.2.2.2.2 hlam hPD hPH).2⟩⟩
  rw [hdiff]; exact (hgen.2.2.2.2 (lam_tr := 1) (E_dir_D := (1 / (N : ℝ)) * frobSq D_intra)
    (E_dir_H := (1 / (N : ℝ)) * frobSq H_intra) zero_lt_one (by rw [one_mul]) (by rw [one_mul])).1

lemma valleyIntra_row_sum_eq_zero {N C : ℕ} (y : Fin N → Fin C)
    (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c) (v : Fin N → ℝ) :
    ∑ s : Fin N, (v s - valleyAvgProj y v s) = 0 := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
    (t := (Finset.univ : Finset (Fin C))) (fun s _ => Finset.mem_univ (y s))
    (fun s => v s - valleyAvgProj y v s)
  rw [← hfib]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hcon : ∑ s ∈ valleyFinset y c, (v s - valleyAvgProj y v s) =
      ∑ s ∈ valleyFinset y c, (v s - valleyAvg y v c) :=
    Finset.sum_congr rfl fun s hs => by simp [valleyAvgProj, (Finset.mem_filter.mp hs).2]
  change ∑ s ∈ valleyFinset y c, (v s - valleyAvgProj y v s) = 0
  rw [hcon]
  exact sum_valley_sub_valleyAvg_eq_zero y v c (hNc c)

/-- Direct connection from Step 1's within-valley Poincaré gap `λ_tr * ((1/N) frobSq D_intra) ≤ E_dir_D`
to the exact Lemma A.22(1)(a) (`minibatch_within_valley_variance_poincare_bound`) mini-batch Poincaré
inequality (`∑ s, ∑ i, (D_intra i s)^2` form, zero intra row-sum, coherent mean preservation, and
`(N - B) / (B (N - 1))` finite-population variance damping for any `1 ≤ B < N`). -/
theorem within_valley_poincare_minibatch_bridge
    {N C m_out : ℕ} (hN : 2 ≤ N) (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c)
    (D : Matrix (Fin m_out) (Fin N) ℝ) {lam_tr E_dir_D : ℝ} (hlam : 0 < lam_tr)
    (hpoinc : lam_tr * ((1 / (N : ℝ)) *
      ∑ s : Fin N, ∑ i : Fin m_out, (D i s - valleyAvgProj y (D i) s) ^ 2) ≤ E_dir_D) :
    let D_intra : Matrix (Fin m_out) (Fin N) ℝ := Matrix.of fun i s => D i s - valleyAvgProj y (D i) s
    (∀ i : Fin m_out, ∑ s : Fin N, D_intra i s = 0) ∧
    lam_tr * ((1 / (N : ℝ)) * frobSq D_intra) ≤ E_dir_D ∧
    (1 / (N : ℝ)) * frobSq D_intra ≤ E_dir_D / lam_tr ∧
    (∀ {B : ℕ}, 1 ≤ B → B < N →
      let F_B := (Finset.univ : Finset (Fin N)).powersetCard B
      (∀ i : Fin m_out,
        (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B, ((1 / (B : ℝ)) * ∑ s ∈ S, D i s) =
          (1 / (N : ℝ)) * ∑ s : Fin N, D i s) ∧
      (1 / (F_B.card : ℝ)) *
        ∑ S ∈ F_B, ∑ i : Fin m_out, ((1 / (B : ℝ)) * ∑ s ∈ S, D_intra i s) ^ 2 ≤
          (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) * (E_dir_D / lam_tr)) := by
  intro D_intra
  have hmean : ∀ i : Fin m_out, ∑ s : Fin N, D_intra i s = 0 :=
    fun i => valleyIntra_row_sum_eq_zero y hNc (D i)
  have hfrob_eq : frobSq D_intra =
      ∑ s : Fin N, ∑ i : Fin m_out, (D i s - valleyAvgProj y (D i) s) ^ 2 := by
    unfold frobSq; rw [Finset.sum_comm]; rfl
  have hpoinc_frob : lam_tr * ((1 / (N : ℝ)) * frobSq D_intra) ≤ E_dir_D := by
    rwa [hfrob_eq]
  have hdiv : (1 / (N : ℝ)) * frobSq D_intra ≤ E_dir_D / lam_tr :=
    (le_div_iff₀ hlam).mpr (by linarith)
  refine ⟨hmean, hpoinc_frob, hdiv, fun {B} hB_pos hB_lt => ?_⟩
  intro F_B
  refine ⟨fun i => powersetCard_linear_avg (by omega) hB_pos hB_lt.le (D i), ?_⟩
  have hexact : (1 / (F_B.card : ℝ)) *
      ∑ S ∈ F_B, ∑ i : Fin m_out, ((1 / (B : ℝ)) * ∑ s ∈ S, D_intra i s) ^ 2 =
      (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) * ((1 / (N : ℝ)) * frobSq D_intra) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    calc ∑ i : Fin m_out, (1 / (F_B.card : ℝ)) *
          ∑ S ∈ F_B, ((1 / (B : ℝ)) * ∑ s ∈ S, D_intra i s) ^ 2
        = ∑ i : Fin m_out, (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) *
            ((1 / (N : ℝ)) * ∑ s : Fin N, (D_intra i s) ^ 2) :=
            Finset.sum_congr rfl fun i _ =>
              powersetCard_centered_sq_avg hN hB_pos hB_lt (D_intra i) (hmean i)
      _ = (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) * ((1 / (N : ℝ)) * frobSq D_intra) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]; rfl
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
  have hBN : (B : ℝ) < (N : ℝ) := by exact_mod_cast hB_lt
  have hcB_nn : 0 ≤ ((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1)) :=
    div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  rw [hexact]
  exact mul_le_mul_of_nonneg_left hdiv hcB_nn


end
end Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
