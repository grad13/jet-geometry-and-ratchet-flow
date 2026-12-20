module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
public import Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.LogitSpaceCELossBounds
public import Paper.Library.CoherentFitting.SpacetimeClosure.TwoPhaseJetRatchetClosure
public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
public import Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.TemporalRatchetBridge
public import Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze


/-!
# `BregmanDischarge.ActiveShellStability`

Frobenius norm/inner-product algebra and active-subspace coercivity, leakage, and
operator-norm stability on a Frobenius ball (`active_shell_coercivity_stable_on_ball`,
`active_shell_gram_posDef_and_det`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner
  (gram pairing quadForm RelLower gram_isHermitian posDef_of_quad_pos relLower_posDef relLower_det_transfer)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
  (frobInner frobInner_self frobInner_comm frobInner_sub_right frobSq_nonneg
   frobInner_sq_le_mul_frobSq frobInner_mul_left active_laplacian_pythagorean_energy_floor
   active_shell_coercivity_gradient_floor underparam_full_ntk_det_zero)
open Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
  (lse_quad_upper_0p10 logistic_dpo_is_bregman_margin_loss_and_self_attenuates)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (empirical_ce_quad_descent_upper_0p10 baseResidual_normSq_le_two_div logitProb_pos logitProb_sum_one)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_zero vecNorm_smul vecNorm_add_le
   vecNorm_sub_le dotProduct_le_vecNorm_mul)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
  (meanZeroProj meanZeroProj_sub vecNorm_meanZeroProj_le)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze (logisticResidual_bounds)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Frobenius Algebra & Active-Subspace Coercivity Ball Stability -/

lemma frob_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (frobSq (c • A)) = |c| * Real.sqrt (frobSq A) := by
  have hsq : frobSq (c • A) = c ^ 2 * frobSq A := by
    unfold frobSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [Matrix.smul_apply, mul_pow]
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma frob_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (frobSq (A + B)) ≤ Real.sqrt (frobSq A) + Real.sqrt (frobSq B) := by
  let a : Fin m → ℝ := fun i => vecNorm (A i)
  let b : Fin m → ℝ := fun i => vecNorm (B i)
  have hfa : vecNormSq a = frobSq A := by
    unfold vecNormSq frobSq a; exact Finset.sum_congr rfl fun i _ => sq_vecNorm (A i)
  have hfb : vecNormSq b = frobSq B := by
    unfold vecNormSq frobSq b; exact Finset.sum_congr rfl fun i _ => sq_vecNorm (B i)
  have hfab : frobSq (A + B) ≤ vecNormSq (a + b) := by
    unfold frobSq vecNormSq; refine Finset.sum_le_sum fun i _ => ?_
    calc ∑ j : Fin n, ((A + B) i j) ^ 2 = vecNorm (A i + B i) ^ 2 := (sq_vecNorm (A i + B i)).symm
      _ ≤ (a i + b i) ^ 2 := pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_add_le (A i) (B i)) 2
  simpa [vecNorm, hfa, hfb] using (Real.sqrt_le_sqrt hfab).trans (vecNorm_add_le a b)

lemma frob_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (frobSq (A - B)) ≤ Real.sqrt (frobSq A) + Real.sqrt (frobSq B) := by
  have hneg : frobSq (-B) = frobSq B := by unfold frobSq; simp
  simpa [sub_eq_add_neg, hneg] using frob_add_le A (-B)

lemma frobSq_add_le_two {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (A + B) ≤ 2 * frobSq A + 2 * frobSq B := by
  unfold frobSq; simp only [Matrix.add_apply]
  have hpt : ∀ i j, (A i j + B i j) ^ 2 ≤ 2 * (A i j) ^ 2 + 2 * (B i j) ^ 2 := fun i j => by
    nlinarith [sq_nonneg (A i j - B i j)]
  calc ∑ i : Fin m, ∑ j : Fin n, (A i j + B i j) ^ 2
      ≤ ∑ i : Fin m, ∑ j : Fin n, (2 * (A i j) ^ 2 + 2 * (B i j) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = 2 * (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) +
          2 * (∑ i : Fin m, ∑ j : Fin n, (B i j) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]

lemma frobSq_mul_le {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    frobSq (A * B) ≤ frobSq A * frobSq B := by
  unfold frobSq
  have hpt : ∀ i : Fin m, ∀ c : Fin n, ((A * B) i c) ^ 2 ≤
      (∑ j : Fin k, (A i j) ^ 2) * (∑ j : Fin k, (B j c) ^ 2) := fun i c => by
    rw [Matrix.mul_apply]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => B j c)
  calc ∑ i : Fin m, ∑ c : Fin n, ((A * B) i c) ^ 2
      ≤ ∑ i : Fin m, ∑ c : Fin n, (∑ j : Fin k, (A i j) ^ 2) * (∑ j : Fin k, (B j c) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => hpt i c
    _ = (∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2) * (∑ c : Fin n, ∑ j : Fin k, (B j c) ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2) * (∑ j : Fin k, ∑ c : Fin n, (B j c) ^ 2) := by
          congr 1; exact Finset.sum_comm

lemma frob_mul_le {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    Real.sqrt (frobSq (A * B)) ≤ Real.sqrt (frobSq A) * Real.sqrt (frobSq B) := by
  rw [← Real.sqrt_mul (frobSq_nonneg A)]; exact Real.sqrt_le_sqrt (frobSq_mul_le A B)

lemma frobSq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : frobSq Aᵀ = frobSq A := by
  unfold frobSq; simp only [Matrix.transpose_apply]; exact Finset.sum_comm

protected lemma frobInner_add_right {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp only [frobInner, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

protected lemma frobInner_smul_right {m n : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  simp only [frobInner, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

protected lemma frob_sum_le {m n : ℕ} {ι : Type*} (S : Finset ι) (F : ι → Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (frobSq (∑ s ∈ S, F s)) ≤ ∑ s ∈ S, Real.sqrt (frobSq (F s)) := by
  classical
  refine Finset.induction_on S (by simp [frobSq]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (frob_add_le (F a) (∑ b ∈ s, F b)).trans (add_le_add_right ih _)

private lemma vecNorm_iso_mulVec {N r : ℕ} (U : Matrix (Fin N) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (v : Fin r → ℝ) : vecNorm (U *ᵥ v) = vecNorm v := by
  have hsq : vecNormSq (U *ᵥ v) = vecNormSq v := by
    have hdot : (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    simpa [vecNormSq, dotProduct, sq] using hdot
  unfold vecNorm; rw [hsq]

/-- **Active-Shell Coercivity, Leakage, and Operator-Norm Stability on a Frobenius Ball**:
whenever `‖H - H_0‖_F ≤ B_H ≤ (1 / 4) √μ_act`, active-subspace coercivity stays at least
`(9 / 16) μ_act`, leakage grows by at most `B_H`, and operator norm grows by at most `B_H`. -/
theorem active_shell_coercivity_stable_on_ball {N m r_task C : ℕ}
    (U : Matrix (Fin N) (Fin r_task) ℝ) (H_0 H : Matrix (Fin N) (Fin m) ℝ)
    {μ_act δ_0 Λ_0 B_H : ℝ} (hU : Uᵀ * U = 1) (hμ : 0 < μ_act) (hδ0 : 0 ≤ δ_0) (hΛ0 : 0 ≤ Λ_0)
    (hBH0 : 0 ≤ B_H) (hBH_act : B_H ≤ (1 / 4 : ℝ) * Real.sqrt μ_act)
    (hDiff : Real.sqrt (frobSq (H - H_0)) ≤ B_H)
    (hCoerc0 : ∀ v : Fin r_task → ℝ, μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * H_0)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H_0)ᵀ *ᵥ v))
    (hLeak0 : ∀ Z : Matrix (Fin N) (Fin C) ℝ, frobSq ((H_0 - U * (Uᵀ * H_0))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z)
    (hOp0 : ∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (H_0 * G) ≤ Λ_0 ^ 2 * frobSq G) :
    (∀ v : Fin r_task → ℝ,
      ((9 / 16 : ℝ) * μ_act) * (v ⬝ᵥ v) ≤ ((Uᵀ * H)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H)ᵀ *ᵥ v)) ∧
    (∀ Z : Matrix (Fin N) (Fin C) ℝ,
      frobSq ((H - U * (Uᵀ * H))ᵀ * Z) ≤ (δ_0 + B_H) ^ 2 * frobSq Z) ∧
    (∀ G : Matrix (Fin m) (Fin C) ℝ,
      frobSq (H * G) ≤ (Λ_0 + B_H) ^ 2 * frobSq G) := by
  let Δ : Matrix (Fin N) (Fin m) ℝ := H - H_0
  have hΔT : Real.sqrt (frobSq Δᵀ) ≤ B_H := by rwa [frobSq_transpose]
  refine ⟨fun v => ?_, fun Z => ?_, fun G => ?_⟩
  · have hsplit : (Uᵀ * H_0)ᵀ *ᵥ v = (Uᵀ * H)ᵀ *ᵥ v + (-((Uᵀ * Δ)ᵀ *ᵥ v)) := by
      rw [show H = H_0 + Δ by dsimp [Δ]; abel, Matrix.mul_add, Matrix.transpose_add, Matrix.add_mulVec]; abel
    have h0_lo : Real.sqrt μ_act * vecNorm v ≤ vecNorm ((Uᵀ * H_0)ᵀ *ᵥ v) := by
      have hsq : (Real.sqrt μ_act * vecNorm v) ^ 2 ≤ vecNormSq ((Uᵀ * H_0)ᵀ *ᵥ v) := by
        rw [mul_pow, Real.sq_sqrt hμ.le, sq_vecNorm]
        simpa [vecNormSq, dotProduct, sq] using hCoerc0 v
      exact (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg v))).symm.trans_le
        (Real.sqrt_le_sqrt hsq)
    have hpert : vecNorm (-((Uᵀ * Δ)ᵀ *ᵥ v)) ≤ B_H * vecNorm v := by
      have heq : (Uᵀ * Δ)ᵀ *ᵥ v = Δᵀ *ᵥ (U *ᵥ v) := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
      rw [show vecNorm (-((Uᵀ * Δ)ᵀ *ᵥ v)) = vecNorm ((Uᵀ * Δ)ᵀ *ᵥ v) by
        unfold vecNorm vecNormSq; simp, heq]
      exact (mat_mulVec_norm_le_frob Δᵀ (U *ᵥ v)).trans
        ((mul_le_mul hΔT (vecNorm_iso_mulVec U hU v).le (vecNorm_nonneg _) hBH0).trans_eq rfl)
    have htri := vecNorm_add_le ((Uᵀ * H)ᵀ *ᵥ v) (-((Uᵀ * Δ)ᵀ *ᵥ v))
    rw [← hsplit] at htri
    have hlo : ((3 / 4 : ℝ) * Real.sqrt μ_act) * vecNorm v ≤ vecNorm ((Uᵀ * H)ᵀ *ᵥ v) := by
      nlinarith [mul_le_mul_of_nonneg_right hBH_act (vecNorm_nonneg v)]
    have hlo_nn : 0 ≤ ((3 / 4 : ℝ) * Real.sqrt μ_act) * vecNorm v :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (vecNorm_nonneg v)
    have hsq := pow_le_pow_left₀ hlo_nn hlo 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hμ.le, sq_vecNorm, sq_vecNorm] at hsq
    have h9 : (9 / 16 : ℝ) * μ_act * (v ⬝ᵥ v) ≤ vecNormSq ((Uᵀ * H)ᵀ *ᵥ v) := by
      rw [show (v ⬝ᵥ v) = vecNormSq v by unfold dotProduct vecNormSq; simp_rw [sq]]
      nlinarith
    exact h9.trans_eq (by unfold vecNormSq dotProduct; simp_rw [sq])
  · have hH1 : H - U * (Uᵀ * H) = (H_0 - U * (Uᵀ * H_0)) + (Δ - U * (Uᵀ * Δ)) := by
      rw [show H = H_0 + Δ by dsimp [Δ]; abel, Matrix.mul_add, Matrix.mul_add]; abel
    have hEq : (H - U * (Uᵀ * H))ᵀ * Z = (H_0 - U * (Uᵀ * H_0))ᵀ * Z + Δᵀ * (Z - U * (Uᵀ * Z)) := by
      rw [hH1, Matrix.transpose_add, Matrix.add_mul]
      congr 1
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    have hPyth := (active_laplacian_pythagorean_energy_floor U Z hU).1
    have hZ_perp : Real.sqrt (frobSq (Z - U * (Uᵀ * Z))) ≤ Real.sqrt (frobSq Z) :=
      Real.sqrt_le_sqrt (by linarith [frobSq_nonneg (Uᵀ * Z)])
    have h0_le : Real.sqrt (frobSq ((H_0 - U * (Uᵀ * H_0))ᵀ * Z)) ≤ δ_0 * Real.sqrt (frobSq Z) :=
      (Real.sqrt_le_sqrt (hLeak0 Z)).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg δ_0), Real.sqrt_sq hδ0])
    have h1_le : Real.sqrt (frobSq (Δᵀ * (Z - U * (Uᵀ * Z)))) ≤ B_H * Real.sqrt (frobSq Z) :=
      (frob_mul_le Δᵀ _).trans (mul_le_mul hΔT hZ_perp (Real.sqrt_nonneg _) hBH0)
    have htot : Real.sqrt (frobSq ((H - U * (Uᵀ * H))ᵀ * Z)) ≤ (δ_0 + B_H) * Real.sqrt (frobSq Z) := by
      rw [hEq]; exact (frob_add_le _ _).trans (by linarith [h0_le, h1_le])
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htot 2
    rwa [Real.sq_sqrt (frobSq_nonneg _), mul_pow, Real.sq_sqrt (frobSq_nonneg Z)] at hsq
  · have hEq : H * G = H_0 * G + Δ * G := by rw [show H = H_0 + Δ by dsimp [Δ]; abel, Matrix.add_mul]
    have h0_le : Real.sqrt (frobSq (H_0 * G)) ≤ Λ_0 * Real.sqrt (frobSq G) :=
      (Real.sqrt_le_sqrt (hOp0 G)).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg Λ_0), Real.sqrt_sq hΛ0])
    have h1_le : Real.sqrt (frobSq (Δ * G)) ≤ B_H * Real.sqrt (frobSq G) :=
      (frob_mul_le Δ G).trans (mul_le_mul_of_nonneg_right hDiff (Real.sqrt_nonneg _))
    have htot : Real.sqrt (frobSq (H * G)) ≤ (Λ_0 + B_H) * Real.sqrt (frobSq G) := by
      rw [hEq]; exact (frob_add_le _ _).trans (by linarith [h0_le, h1_le])
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htot 2
    rwa [Real.sq_sqrt (frobSq_nonneg _), mul_pow, Real.sq_sqrt (frobSq_nonneg G)] at hsq

lemma active_shell_gram_posDef_and_det {N m r_task : ℕ}
    (U : Matrix (Fin N) (Fin r_task) ℝ) (H : Matrix (Fin N) (Fin m) ℝ) {μ_eff : ℝ} (hμ : 0 < μ_eff)
    (hCoerc : ∀ v : Fin r_task → ℝ, μ_eff * (v ⬝ᵥ v) ≤ ((Uᵀ * H)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H)ᵀ *ᵥ v)) :
    let G_coh := gram (Uᵀ * H)ᵀ
    G_coh.PosDef ∧ μ_eff ^ r_task ≤ G_coh.det := by
  intro G_coh
  have hQuad : ∀ v : Fin r_task → ℝ, μ_eff * (v ⬝ᵥ v) ≤ quadForm G_coh v := fun v => by
    have heq : ((Uᵀ * H)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H)ᵀ *ᵥ v) = quadForm G_coh v := by
      unfold quadForm G_coh gram
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, Matrix.transpose_transpose, dotProduct_comm]
    rw [← heq]; exact hCoerc v
  have hPD : G_coh.PosDef := posDef_of_quad_pos (gram_isHermitian _) fun v hv => by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hv_pos : 0 < v ⬝ᵥ v := by
      simpa [dotProduct, sq] using lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))
    exact lt_of_lt_of_le (mul_pos hμ hv_pos) (hQuad v)
  let D : Matrix (Fin r_task) (Fin r_task) ℝ := μ_eff • (1 : Matrix (Fin r_task) (Fin r_task) ℝ)
  have hDPD : D.PosDef := posDef_of_quad_pos (by
      ext i j; simp [D, Matrix.one_apply, eq_comm]) fun v hv => by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hv_pos : 0 < v ⬝ᵥ v := by
      simpa [dotProduct, sq] using lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))
    have hqd : quadForm D v = μ_eff * (v ⬝ᵥ v) := by
      simp [D, quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    change 0 < quadForm D v; rw [hqd]; exact mul_pos hμ hv_pos
  have hrel : RelLower D G_coh 1 := fun v => by
    have hqd : quadForm D v = μ_eff * (v ⬝ᵥ v) := by
      simp [D, quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [one_mul, hqd]; exact hQuad v
  have hdet := relLower_det_transfer hDPD (gram_isHermitian _) zero_le_one hrel
  have hDdet : D.det = μ_eff ^ r_task := by
    simp [D, Matrix.det_one, smul_eq_mul]
  rw [one_pow, one_mul, hDdet] at hdet
  exact ⟨hPD, hdet⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
