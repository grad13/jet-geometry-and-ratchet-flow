module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.SecantJetAgreement
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.OneStepExpectedDescent
public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.PerturbedDescentLemmas`

Shared algebraic and 1-step Bregman descent lemmas for `perturbed_minibatch_bregman_ce_trajectory_discharge`.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
  (frobInner frobInner_self frobInner_comm frobInner_mul_left frobSq_nonneg
   frobInner_sq_le_mul_frobSq)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (empirical_ce_quad_descent_upper_0p10 baseResidual_normSq_le_two_div logitProb_pos logitProb_sum_one)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring (valleyCard)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (frob_smul frob_add_le frob_mul_le)

noncomputable section
set_option autoImplicit false

lemma frobInner_add_right_mb {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp only [frobInner, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma frobSq_add_three_le {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (A + B + C) ≤ 3 * frobSq A + 3 * frobSq B + 3 * frobSq C := by
  unfold frobSq; simp only [Matrix.add_apply]
  have hpt : ∀ i j, (A i j + B i j + C i j) ^ 2 ≤ 3 * (A i j) ^ 2 + 3 * (B i j) ^ 2 + 3 * (C i j) ^ 2 :=
    fun i j => by nlinarith [sq_nonneg (A i j - B i j), sq_nonneg (B i j - C i j), sq_nonneg (C i j - A i j)]
  calc ∑ i : Fin m, ∑ j : Fin n, (A i j + B i j + C i j) ^ 2
      ≤ ∑ i : Fin m, ∑ j : Fin n, (3 * (A i j) ^ 2 + 3 * (B i j) ^ 2 + 3 * (C i j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = 3 * (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) + 3 * (∑ i : Fin m, ∑ j : Fin n, (B i j) ^ 2) +
          3 * (∑ i : Fin m, ∑ j : Fin n, (C i j) ^ 2) := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]

lemma frobInner_neg_le_young {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    -frobInner A B ≤ (1 / 8 : ℝ) * frobSq A + 2 * frobSq B := by
  unfold frobInner frobSq
  have hpt : ∀ i j, -(A i j * B i j) ≤ (1 / 8 : ℝ) * (A i j) ^ 2 + 2 * (B i j) ^ 2 :=
    fun i j => by nlinarith [sq_nonneg ((1 / 2 : ℝ) * A i j + 2 * B i j)]
  calc -(∑ i : Fin m, ∑ j : Fin n, A i j * B i j)
      = ∑ i : Fin m, ∑ j : Fin n, -(A i j * B i j) := by simp_rw [← Finset.sum_neg_distrib]
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, ((1 / 8 : ℝ) * (A i j) ^ 2 + 2 * (B i j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = (1 / 8 : ℝ) * (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) +
          2 * (∑ i : Fin m, ∑ j : Fin n, (B i j) ^ 2) := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]

lemma scaled_empiricalCELoss_nonneg {N C : ℕ} (hC : 1 ≤ C) (y : Fin N → Fin C)
    (F : Matrix (Fin N) (Fin C) ℝ) :
    0 ≤ empiricalCELoss (fun i c => Real.sqrt (N : ℝ) * F i c) y := by
  unfold empiricalCELoss empiricalCELossFromProb
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  have hprob_nn : 0 ≤ logitProb (fun i c => Real.sqrt (N : ℝ) * F i c) i (y i) :=
    (logitProb_pos hC _ i (y i)).le
  have hprob_le : logitProb (fun i c => Real.sqrt (N : ℝ) * F i c) i (y i) ≤ 1 :=
    (Finset.single_le_sum (fun c _ => (logitProb_pos hC _ i c).le) (Finset.mem_univ (y i))).trans_eq
      (logitProb_sum_one hC _ i)
  exact neg_nonneg.mpr (Real.log_nonpos hprob_nn hprob_le)

lemma scaled_empiricalCELoss_bregman_upper {N C : ℕ} (hN : 1 ≤ N) (hC : 1 ≤ C)
    (y : Fin N → Fin C) (F Δ : Matrix (Fin N) (Fin C) ℝ) :
    let R_grad : Matrix (Fin N) (Fin C) ℝ := Matrix.of fun i c =>
      Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => Real.sqrt (N : ℝ) * F i' c')) y i c
    empiricalCELoss (fun i c => Real.sqrt (N : ℝ) * (F + Δ) i c) y ≤
      empiricalCELoss (fun i c => Real.sqrt (N : ℝ) * F i c) y + frobInner R_grad Δ + frobSq Δ := by
  intro R_grad
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let f : LogitSpace N C := fun i c => Real.sqrt (N : ℝ) * F i c
  let f' : LogitSpace N C := fun i c => Real.sqrt (N : ℝ) * (F + Δ) i c
  have hq := (empirical_ce_quad_descent_upper_0p10 hN hC f f' y).2
  have hf_sub : ∀ i c, (f' - f) i c = Real.sqrt (N : ℝ) * Δ i c := fun i c => by
    change Real.sqrt (N : ℝ) * (F + Δ) i c - Real.sqrt (N : ℝ) * F i c = Real.sqrt (N : ℝ) * Δ i c
    simp only [Matrix.add_apply]; ring
  have hin : baseInner (baseResidual (logitProb f) y) (f' - f) = frobInner R_grad Δ := by
    unfold baseInner frobInner R_grad
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hf_sub i c]; simp only [Matrix.of_apply]; ring
  have hns : (1 / (N : ℝ)) * baseNormSq (f' - f) = frobSq Δ := by
    unfold baseNormSq frobSq
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [hf_sub i c, mul_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
  rw [hin, hns] at hq
  linarith only [hq]

lemma perturbed_minibatch_noise_ball_bound {N B C m : ℕ}
    (hN : 2 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N)
    (H_raw : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (Fin m) (Fin C) ℝ)
    (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c)
    (S : Finset (Fin N)) (hS_card : S.card = B)
    {lam_tr E_W κ_mb σ_bal : ℝ} (hlam_tr : 0 < lam_tr) (hκ_mb : 0 ≤ κ_mb)
    (hpoinc : lam_tr * ((1 / (N : ℝ)) *
      ∑ s : Fin N, frobSq (sampleCEReadoutGradIntra H_raw W y s)) ≤ E_W)
    (htyp_intra :
      let F_B := (Finset.univ : Finset (Fin N)).powersetCard B
      frobSq ((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra H_raw W y s) ≤
        κ_mb ^ 2 * ((1 / (F_B.card : ℝ)) * ∑ S' ∈ F_B,
          frobSq ((1 / (B : ℝ)) • ∑ s ∈ S', sampleCEReadoutGradIntra H_raw W y s)))
    (htyp_coh :
      Real.sqrt (frobSq (((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradCoh H_raw W y s) -
        ((1 / (N : ℝ)) • ∑ s : Fin N, sampleCEReadoutGradCoh H_raw W y s))) ≤ σ_bal) :
    Real.sqrt (frobSq (minibatchCEReadoutGrad S H_raw W y - fullbatchCEReadoutGrad H_raw W y)) ≤
      κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal := by
  have hmb_poinc := minibatch_readout_poincare_variance_bound hN hB1 hBN H_raw W y hNc hlam_tr hpoinc
  rw [minibatchCEReadoutGrad_sub_fullbatch_decomp S hS_card H_raw W y hNc]
  have hintra_sq : frobSq ((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra H_raw W y s) ≤
      κ_mb ^ 2 * (minibatchSamplingFactor N B * (E_W / lam_tr)) :=
    htyp_intra.trans (mul_le_mul_of_nonneg_left hmb_poinc.2.1 (sq_nonneg κ_mb))
  have hintra_rn : Real.sqrt (frobSq ((1 / (B : ℝ)) •
      ∑ s ∈ S, sampleCEReadoutGradIntra H_raw W y s)) ≤
      κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) := by
    have hrt := Real.sqrt_le_sqrt hintra_sq
    rwa [Real.sqrt_mul (sq_nonneg κ_mb), Real.sqrt_sq hκ_mb] at hrt
  exact (frob_add_le _ _).trans (add_le_add hintra_rn htyp_coh)

lemma perturbed_fullbatch_grad_upper {N C m : ℕ}
    (H_emp : Matrix (Fin N) (Fin m) ℝ) (R : Matrix (Fin N) (Fin C) ℝ)
    {Λ_eff : ℝ} (hΛeff_nn : 0 ≤ Λ_eff)
    (hOp : ∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (H_emp * G) ≤ Λ_eff ^ 2 * frobSq G)
    (hR2 : frobSq R ≤ 2) :
    Real.sqrt (frobSq (H_empᵀ * R)) ≤ Λ_eff * Real.sqrt 2 := by
  have hOpT : frobSq (H_empᵀ * R) ≤ Λ_eff ^ 2 * frobSq R := by
    have hid : frobSq (H_empᵀ * R) = frobInner R (H_emp * (H_empᵀ * R)) := by
      rw [frobInner_comm, frobInner_mul_left, frobInner_self]
    have hcs := frobInner_sq_le_mul_frobSq R (H_emp * (H_empᵀ * R))
    have hprod : frobSq (H_empᵀ * R) ^ 2 ≤ (Λ_eff ^ 2 * frobSq R) * frobSq (H_empᵀ * R) := by
      calc frobSq (H_empᵀ * R) ^ 2
          = frobInner R (H_emp * (H_empᵀ * R)) ^ 2 := by rw [hid]
        _ ≤ frobSq R * frobSq (H_emp * (H_empᵀ * R)) := hcs
        _ ≤ frobSq R * (Λ_eff ^ 2 * frobSq (H_empᵀ * R)) := mul_le_mul_of_nonneg_left (hOp _) (frobSq_nonneg _)
        _ = (Λ_eff ^ 2 * frobSq R) * frobSq (H_empᵀ * R) := by ring
    by_cases hg0 : frobSq (H_empᵀ * R) = 0
    · rw [hg0]; exact mul_nonneg (sq_nonneg _) (frobSq_nonneg _)
    · have hg_pos : 0 < frobSq (H_empᵀ * R) := lt_of_le_of_ne (frobSq_nonneg _) (Ne.symm hg0)
      rw [sq] at hprod; exact le_of_mul_le_mul_right hprod hg_pos
  have hsq : frobSq (H_empᵀ * R) ≤ (Λ_eff * Real.sqrt 2) ^ 2 :=
    hOpT.trans ((mul_le_mul_of_nonneg_left hR2 (sq_nonneg Λ_eff)).trans_eq
      (by rw [mul_pow, Real.sq_sqrt zero_le_two]))
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hΛeff_nn (Real.sqrt_nonneg 2)))

lemma perturbed_step_bregman_drop {N C m : ℕ}
    (H_emp_t H_emp_next : Matrix (Fin N) (Fin m) ℝ)
    (W_t W_next g_full_t ξ_t : Matrix (Fin m) (Fin C) ℝ)
    (R_grad : Matrix (Fin N) (Fin C) ℝ)
    {loss_t loss_next η_out Λ_eff σ_mb C_H η_hid c_act : ℝ}
    (hη_out_pos : 0 < η_out) (hη_out_curv : η_out * 6 * Λ_eff ^ 2 ≤ 1 / 2)
    (hR2_t : frobSq R_grad ≤ 2) (hg_id : H_emp_tᵀ * R_grad = g_full_t)
    (hOp_t : ∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (H_emp_t * G) ≤ Λ_eff ^ 2 * frobSq G)
    (hξ_norm : Real.sqrt (frobSq ξ_t) ≤ σ_mb)
    (hE_norm : Real.sqrt (frobSq ((H_emp_next - H_emp_t) * W_next)) ≤ η_hid * C_H)
    (hW_eq : W_next - W_t = (-η_out) • g_full_t + (-η_out) • ξ_t)
    (hBreg : loss_next ≤ loss_t + frobInner R_grad (H_emp_next * W_next - H_emp_t * W_t) +
      frobSq (H_emp_next * W_next - H_emp_t * W_t))
    (hNoise_margin : 9 * σ_mb ^ 2 ≤ c_act)
    (hHid_margin : Real.sqrt 2 * C_H * η_hid + 3 * C_H ^ 2 * η_hid ^ 2 ≤ (η_out / 8) * c_act)
    (hc_le_g : c_act ≤ frobSq g_full_t) :
    loss_next ≤ loss_t - (η_out / 4) * frobSq g_full_t := by
  have hξ_sq : frobSq ξ_t ≤ σ_mb ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hξ_norm 2
    rwa [Real.sq_sqrt (frobSq_nonneg _)] at hsq
  have hE_sq : frobSq ((H_emp_next - H_emp_t) * W_next) ≤ (η_hid * C_H) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hE_norm 2
    rwa [Real.sq_sqrt (frobSq_nonneg _)] at hsq
  let Δ_full : Matrix (Fin N) (Fin C) ℝ := (-η_out) • (H_emp_t * g_full_t)
  let Δ_mb : Matrix (Fin N) (Fin C) ℝ := (-η_out) • (H_emp_t * ξ_t)
  let E_hid : Matrix (Fin N) (Fin C) ℝ := (H_emp_next - H_emp_t) * W_next
  have hF_diff : H_emp_next * W_next - H_emp_t * W_t = Δ_full + Δ_mb + E_hid := by
    have hMat : H_emp_next * W_next - H_emp_t * W_t =
        H_emp_t * (W_next - W_t) + (H_emp_next - H_emp_t) * W_next := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hMat, hW_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  rw [hF_diff] at hBreg
  have hInner_full : frobInner R_grad Δ_full = -η_out * frobSq g_full_t := by
    dsimp [Δ_full]; rw [frobInner_smul_right_mb, frobInner_comm, frobInner_mul_left, hg_id, frobInner_self]
  have hInner_mb : frobInner R_grad Δ_mb ≤ (η_out / 8) * frobSq g_full_t + 2 * η_out * σ_mb ^ 2 := by
    dsimp [Δ_mb]; rw [frobInner_smul_right_mb, frobInner_comm, frobInner_mul_left, hg_id, frobInner_comm]
    rw [show (-η_out) * frobInner g_full_t ξ_t = η_out * (-frobInner g_full_t ξ_t) by ring]
    have hy : -frobInner g_full_t ξ_t ≤ (1 / 8 : ℝ) * frobSq g_full_t + 2 * σ_mb ^ 2 :=
      (frobInner_neg_le_young g_full_t ξ_t).trans (by linarith [hξ_sq])
    exact (mul_le_mul_of_nonneg_left hy hη_out_pos.le).trans_eq (by ring)
  have hInner_E : frobInner R_grad E_hid ≤ Real.sqrt 2 * C_H * η_hid := by
    have hab : frobInner R_grad E_hid ≤ Real.sqrt (frobSq R_grad) * Real.sqrt (frobSq E_hid) := by
      rw [← Real.sqrt_mul (frobSq_nonneg _)]
      exact (le_abs_self _).trans (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact frobInner_sq_le_mul_frobSq _ _))
    exact hab.trans ((mul_le_mul (Real.sqrt_le_sqrt hR2_t) hE_norm (Real.sqrt_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (by ring))
  have hQuad_smul : ∀ M : Matrix (Fin m) (Fin C) ℝ,
      3 * frobSq ((-η_out) • (H_emp_t * M)) ≤ (η_out / 4) * frobSq M := fun M => by
    have hf : frobSq ((-η_out) • (H_emp_t * M)) = η_out ^ 2 * frobSq (H_emp_t * M) := by
      unfold frobSq; simp only [Matrix.smul_apply, smul_eq_mul, neg_mul, mul_pow, neg_sq]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hf]
    have h1 : 3 * (η_out ^ 2 * frobSq (H_emp_t * M)) ≤ (η_out * 6 * Λ_eff ^ 2) * ((η_out / 2) * frobSq M) := by
      calc 3 * (η_out ^ 2 * frobSq (H_emp_t * M))
          ≤ 3 * (η_out ^ 2 * (Λ_eff ^ 2 * frobSq M)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hOp_t M) (sq_nonneg _)) (by norm_num)
        _ = (η_out * 6 * Λ_eff ^ 2) * ((η_out / 2) * frobSq M) := by ring
    exact h1.trans ((mul_le_mul_of_nonneg_right hη_out_curv (mul_nonneg (by positivity) (frobSq_nonneg _))).trans_eq (by ring))
  have hQuad_mb : 3 * frobSq Δ_mb ≤ (η_out / 4) * σ_mb ^ 2 :=
    (hQuad_smul ξ_t).trans (mul_le_mul_of_nonneg_left hξ_sq (by positivity))
  have hQuad_E : 3 * frobSq E_hid ≤ 3 * C_H ^ 2 * η_hid ^ 2 :=
    (mul_le_mul_of_nonneg_left hE_sq (by norm_num)).trans_eq (by ring)
  have hQuad_tot : frobSq (Δ_full + Δ_mb + E_hid) ≤
      (η_out / 4) * frobSq g_full_t + (η_out / 4) * σ_mb ^ 2 + 3 * C_H ^ 2 * η_hid ^ 2 :=
    (frobSq_add_three_le Δ_full Δ_mb E_hid).trans (by linarith [hQuad_smul g_full_t, hQuad_mb, hQuad_E])
  have hNoise_drop : (9 / 4 : ℝ) * η_out * σ_mb ^ 2 ≤ (η_out / 4) * frobSq g_full_t := by
    have h1 : (9 / 4 : ℝ) * σ_mb ^ 2 ≤ (1 / 4 : ℝ) * c_act := by linarith
    have h2 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hc_le_g (by norm_num))) hη_out_pos.le
    linarith
  have hHid_drop : Real.sqrt 2 * C_H * η_hid + 3 * C_H ^ 2 * η_hid ^ 2 ≤ (η_out / 8) * frobSq g_full_t :=
    hHid_margin.trans (mul_le_mul_of_nonneg_left hc_le_g (by positivity))
  rw [frobInner_add_right_mb, frobInner_add_right_mb, hInner_full] at hBreg
  linarith [hInner_mb, hInner_E, hQuad_tot, hNoise_drop, hHid_drop]

lemma perturbed_readout_ball_cs_bound {m C : ℕ} (t : ℕ)
    (g_full g_mb : ℕ → Matrix (Fin m) (Fin C) ℝ)
    {η_out L_T1 c_act σ_mb : ℝ} (hη_out_pos : 0 < η_out) (hc_pos : 0 < c_act) (hσmb_nn : 0 ≤ σ_mb)
    (ht1_η_le : ((t + 1 : ℕ) : ℝ) * η_out ≤ 4 * L_T1 / c_act + 1)
    (hSum_le : ∑ s ∈ Finset.range (t + 1), η_out * frobSq (g_full s) ≤ 4 * L_T1)
    (hNoise : ∀ s < t + 1, Real.sqrt (frobSq (g_mb s - g_full s)) ≤ σ_mb) :
    Real.sqrt (frobSq (∑ s ∈ Finset.range (t + 1), (-η_out) • g_mb s)) ≤
      Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb := by
  have _ := hc_pos
  have htri : Real.sqrt (frobSq (∑ s ∈ Finset.range (t + 1), (-η_out) • g_mb s)) ≤
      (∑ s ∈ Finset.range (t + 1), η_out * Real.sqrt (frobSq (g_full s))) +
        (∑ s ∈ Finset.range (t + 1), η_out * σ_mb) := by
    refine (frob_sum_finset_le (Finset.range (t + 1)) _).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [frob_smul, abs_neg, abs_of_pos hη_out_pos]
    have hsp : g_mb s = g_full s + (g_mb s - g_full s) := by abel
    have hadd : Real.sqrt (frobSq (g_mb s)) ≤ Real.sqrt (frobSq (g_full s)) + σ_mb := by
      rw [hsp]; exact (frob_add_le _ _).trans (add_le_add le_rfl (hNoise s (Finset.mem_range.mp hs)))
    exact (mul_le_mul_of_nonneg_left hadd hη_out_pos.le).trans_eq (by ring)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (t + 1))
    (fun _ => Real.sqrt η_out) (fun s => Real.sqrt η_out * Real.sqrt (frobSq (g_full s)))
  have hL_eq : (∑ s ∈ Finset.range (t + 1), Real.sqrt η_out *
      (Real.sqrt η_out * Real.sqrt (frobSq (g_full s)))) =
      ∑ s ∈ Finset.range (t + 1), η_out * Real.sqrt (frobSq (g_full s)) :=
    Finset.sum_congr rfl fun s _ => by rw [← mul_assoc, ← sq, Real.sq_sqrt hη_out_pos.le]
  have hR1 : (∑ _s ∈ Finset.range (t + 1), Real.sqrt η_out ^ 2) = ((t + 1 : ℕ) : ℝ) * η_out := by
    simp [Real.sq_sqrt hη_out_pos.le, Finset.sum_const, nsmul_eq_mul]
  have hR2 : (∑ s ∈ Finset.range (t + 1), (Real.sqrt η_out * Real.sqrt (frobSq (g_full s))) ^ 2) =
      ∑ s ∈ Finset.range (t + 1), η_out * frobSq (g_full s) :=
    Finset.sum_congr rfl fun s _ => by rw [mul_pow, Real.sq_sqrt hη_out_pos.le, Real.sq_sqrt (frobSq_nonneg _)]
  rw [hL_eq, hR1, hR2] at hcs
  have hsq_le : (∑ s ∈ Finset.range (t + 1), η_out * Real.sqrt (frobSq (g_full s))) ^ 2 ≤
      (4 * L_T1 / c_act + 1) * (4 * L_T1) :=
    hcs.trans (mul_le_mul ht1_η_le hSum_le
      (Finset.sum_nonneg fun s _ => mul_nonneg hη_out_pos.le (frobSq_nonneg _))
      ((mul_nonneg (Nat.cast_nonneg _) hη_out_pos.le).trans ht1_η_le))
  have hterm1 : ∑ s ∈ Finset.range (t + 1), η_out * Real.sqrt (frobSq (g_full s)) ≤
      Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) :=
    (Real.sqrt_sq (Finset.sum_nonneg fun s _ =>
      mul_nonneg hη_out_pos.le (Real.sqrt_nonneg _))).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
  have hterm2 : ∑ s ∈ Finset.range (t + 1), η_out * σ_mb ≤ (4 * L_T1 / c_act + 1) * σ_mb := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht1_η_le hσmb_nn
  exact htri.trans (add_le_add hterm1 hterm2)

end
end Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
