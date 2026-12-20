module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.OneStepExpectedDescent
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.PerturbedDescentLemmas

/-! # `StoppedMartingaleArrival`: Unconditional finite-probability without-replacement mini-batch CE-SGD over `Fin T → F_B`. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.TrainingAxioms.T1_DataLaplacian Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
  (frobInner frobInner_self frobInner_comm frobInner_mul_left frobSq_nonneg frobInner_sq_le_mul_frobSq)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (baseResidual_normSq_le_two_div logitProb_pos logitProb_sum_one)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.MiniBatchLaplacianVariance
  (powersetCard_pos powersetCard_centered_sq_avg)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (valleyFinset valleyCard valleyAvg valleyAvgProj sum_valley_sub_valleyAvg_eq_zero valleyIntra_row_sum_eq_zero)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge (frob_add_le frobSq_mul_le)
noncomputable section
set_option autoImplicit false
abbrev batchFam (N B : ℕ) := (Finset.univ : Finset (Fin N)).powersetCard B
abbrev frobN {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) := Real.sqrt (frobSq A)
abbrev empH {N m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) := (1 / Real.sqrt (N : ℝ)) • H
abbrev empCE {N C m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) :=
  empiricalCELoss (fun i c => (H * W) i c) y
abbrev avgB (N B : ℕ) (f : Finset (Fin N) → ℝ) := (1 / ((batchFam N B).card : ℝ)) * ∑ S ∈ batchFam N B, f S
abbrev avgT {α : Type*} [Fintype α] (T : ℕ) (f : (Fin T → α) → ℝ) := (1 / ((Fintype.card α : ℝ) ^ T)) * ∑ ω : Fin T → α, f ω
abbrev probT {α : Type*} [Fintype α] (T : ℕ) (P : (Fin T → α) → Prop) [DecidablePred P] :=
  ((Finset.univ.filter P).card : ℝ) / ((Fintype.card α : ℝ) ^ T)
abbrev mbStep {N C m : ℕ} (η : ℝ) (H : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (Fin m) (Fin C) ℝ)
    (y : Fin N → Fin C) (S : Finset (Fin N)) := W - η • minibatchCEReadoutGrad S H W y
abbrev mbVIntra {N C m : ℕ} (B : ℕ) (H : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) :=
  avgB N B fun S => frobSq ((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra H W y s)
abbrev mbVCoh {N C m : ℕ} (B : ℕ) (H : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) :=
  avgB N B fun S => frobSq (((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradCoh H W y s) -
    ((1 / (N : ℝ)) • ∑ s : Fin N, sampleCEReadoutGradCoh H W y s))
abbrev mbVTot (N B : ℕ) (lam_tr E_W V_coh_cap : ℝ) := minibatchSamplingFactor N B * (E_W / lam_tr) + V_coh_cap
abbrev intraPoinc {N C m : ℕ} (H : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C)
    (lam_tr E_W : ℝ) := lam_tr * ((1 / (N : ℝ)) * ∑ s : Fin N, frobSq (sampleCEReadoutGradIntra H W y s)) ≤ E_W
abbrev unfrozenCEff (η_out Λ_eff δ_H : ℝ) := 1 - η_out * Λ_eff ^ 2 - δ_H - 2 * η_out * δ_H ^ 2
abbrev unfrozenDriftHid (η_out δ_H R_W : ℝ) := Real.sqrt 2 * δ_H * R_W + (1 / 2 : ℝ) * η_out * δ_H + 2 * (δ_H * R_W) ^ 2

/-! ## Section 1 — Exact Sample-Space Orthogonality & Factor-1 One-Step Expected Descent -/
private lemma powersetCard_centered_cov_eq {N B : ℕ} (hN : 2 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N)
    (u v : Fin N → ℝ) (hu : ∑ s : Fin N, u s = 0) (hv : ∑ s : Fin N, v s = 0) :
    avgB N B (fun S => ((1 / (B : ℝ)) * ∑ s ∈ S, u s) * ((1 / (B : ℝ)) * ∑ s ∈ S, v s)) =
      minibatchSamplingFactor N B * ((1 / (N : ℝ)) * ∑ s : Fin N, u s * v s) := by
  rcases lt_or_eq_of_le hBN with hB_lt | hBN_eq
  · have hu2 := powersetCard_centered_sq_avg hN hB1 hB_lt u hu
    have hv2 := powersetCard_centered_sq_avg hN hB1 hB_lt v hv
    have huv2 := powersetCard_centered_sq_avg hN hB1 hB_lt (fun s => u s + v s)
      (by rw [Finset.sum_add_distrib, hu, hv, add_zero])
    dsimp only at hu2 hv2 huv2
    rw [Finset.sum_congr rfl fun S (_ : S ∈ (Finset.univ : Finset (Fin N)).powersetCard B) =>
          show ((1 / (B : ℝ)) * ∑ i ∈ S, (u i + v i)) ^ 2 = ((1 / (B : ℝ)) * ∑ i ∈ S, u i) ^ 2 +
            2 * (((1 / (B : ℝ)) * ∑ i ∈ S, u i) * ((1 / (B : ℝ)) * ∑ i ∈ S, v i)) + ((1 / (B : ℝ)) * ∑ i ∈ S, v i) ^ 2 by
            rw [Finset.sum_add_distrib]; ring,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_congr rfl fun s _ => show (u s + v s) ^ 2 = (u s) ^ 2 + 2 * (u s * v s) + (v s) ^ 2 by ring,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at huv2
    dsimp only [avgB, batchFam, minibatchSamplingFactor]; linarith only [hu2, hv2, huv2]
  · subst hBN_eq
    have hEq : batchFam B B = {Finset.univ} := by
      ext S; simp only [batchFam, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Finset.eq_univ_of_card S (by simpa using h), fun h => by subst h; simp⟩
    rw [avgB, hEq, minibatchSamplingFactor_self, zero_mul]; simp [hu]
private lemma frobSq_smul_eq {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : frobSq (c • A) = c ^ 2 * frobSq A := by
  unfold frobSq; simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
private lemma empH_mul_scale {N C m : ℕ} (hN : 1 ≤ N) (H : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (Fin m) (Fin C) ℝ) :
    (fun i c => Real.sqrt (N : ℝ) * (empH H * W) i c) = (fun i c => (H * W) i c) := by
  have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))).ne'
  ext i c; simp only [empH, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; field_simp [hsqN]
private lemma empH_T_res_eq {N C m : ℕ} (hN : 1 ≤ N) (H : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) :
    (empH H)ᵀ * Matrix.of (fun i c => Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H * W) i' c')) y i c) =
      fullbatchCEReadoutGrad H W y := by
  have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))).ne'
  ext j c; simp only [empH, fullbatchCEReadoutGrad, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by field_simp [hsqN]
private lemma mb_grad_inner_avg {N B C m : ℕ} (hN : 2 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N)
    (H : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c) :
    avgB N B (fun S => frobInner (fullbatchCEReadoutGrad H W y) (minibatchCEReadoutGrad S H W y)) = frobSq (fullbatchCEReadoutGrad H W y) := by
  have hlin := (minibatch_readout_poincare_variance_bound hN hB1 hBN H W y hNc zero_lt_one le_rfl).1
  dsimp only [avgB]; unfold frobInner frobSq; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum, mul_left_comm, hlin j c, sq]

/-- **Theorem 1a (Exact Sample-Space Orthogonality & 3-Way Pythagorean Split)**: `E_B[⟨ξ_intra, ξ_coh⟩_F] = 0`. -/
theorem minibatch_intra_coh_sample_space_orthogonality {N B C m : ℕ} (hN : 2 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N)
    (H_raw : Matrix (Fin N) (Fin m) ℝ) (W_out : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c) :
    let g_full := fullbatchCEReadoutGrad H_raw W_out y
    let ξ_intra := fun S => (1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra H_raw W_out y s
    let ξ_coh := fun S => ((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradCoh H_raw W_out y s) -
      ((1 / (N : ℝ)) • ∑ s : Fin N, sampleCEReadoutGradCoh H_raw W_out y s)
    avgB N B (fun S => frobInner (ξ_intra S) (ξ_coh S)) = 0 ∧
    avgB N B (fun S => frobSq (minibatchCEReadoutGrad S H_raw W_out y - g_full)) = mbVIntra B H_raw W_out y + mbVCoh B H_raw W_out y ∧
    avgB N B (fun S => frobSq (minibatchCEReadoutGrad S H_raw W_out y)) = frobSq g_full + mbVIntra B H_raw W_out y + mbVCoh B H_raw W_out y := by
  intro g_full ξ_intra ξ_coh
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hFB_pos : (0 : ℝ) < ((batchFam N B).card : ℝ) := by exact_mod_cast powersetCard_pos hBN
  have horth : avgB N B (fun S => frobInner (ξ_intra S) (ξ_coh S)) = 0 := by
    rw [show avgB N B (fun S => frobInner (ξ_intra S) (ξ_coh S)) = ∑ j : Fin m, ∑ c : Fin C, avgB N B (fun S => ξ_intra S j c * ξ_coh S j c) by
      dsimp only [avgB]; unfold frobInner; rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm, Finset.mul_sum]]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun c _ => ?_
    let g := fun s => sampleCEReadoutGrad H_raw W_out y s j c; let u := fun s => g s - valleyAvgProj y g s
    let v := fun s => valleyAvgProj y g s - (1 / (N : ℝ)) * ∑ t : Fin N, valleyAvgProj y g t
    have hv_sum : ∑ s : Fin N, v s = 0 := by
      dsimp [v]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']; ring
    have huv : ∑ s : Fin N, u s * v s = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (fun s _ => Finset.mem_univ (y s))]
      refine Finset.sum_eq_zero fun k _ => ?_; change ∑ s ∈ valleyFinset y k, u s * v s = 0
      rw [Finset.sum_congr rfl fun s hs => show u s * v s = (g s - valleyAvg y g k) *
            (valleyAvg y g k - (1 / (N : ℝ)) * ∑ t : Fin N, valleyAvgProj y g t) by
            dsimp [u, v, valleyAvgProj]; rw [(Finset.mem_filter.mp hs).2],
        ← Finset.sum_mul, sum_valley_sub_valleyAvg_eq_zero y g k (hNc k), zero_mul]
    have hcov := powersetCard_centered_cov_eq hN hB1 hBN u v (valleyIntra_row_sum_eq_zero y hNc g) hv_sum
    rw [huv, mul_zero, mul_zero] at hcov
    refine (congrArg _ (Finset.sum_congr rfl fun S hS => ?_)).trans hcov
    have hcard : (S.card : ℝ) = (B : ℝ) := by exact_mod_cast (Finset.mem_powersetCard.mp hS).2
    dsimp only
    rw [show ξ_intra S j c = (1 / (B : ℝ)) * ∑ s ∈ S, u s by
          simp only [ξ_intra, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, sampleCEReadoutGradIntra,
            sampleCEReadoutGradCoh, Matrix.sub_apply, Matrix.of_apply, u, g],
        show ξ_coh S j c = (1 / (B : ℝ)) * ∑ s ∈ S, v s by
          simp only [ξ_coh, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, sampleCEReadoutGradCoh, Matrix.of_apply]
          dsimp [v, g]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hB_pos.ne']]
  have hvar : avgB N B (fun S => frobSq (minibatchCEReadoutGrad S H_raw W_out y - g_full)) = mbVIntra B H_raw W_out y + mbVCoh B H_raw W_out y := by
    dsimp only [avgB, mbVIntra, mbVCoh] at horth ⊢
    rw [Finset.sum_congr rfl fun S hS => show frobSq (minibatchCEReadoutGrad S H_raw W_out y - g_full) =
          frobSq (ξ_intra S) + 2 * frobInner (ξ_intra S) (ξ_coh S) + frobSq (ξ_coh S) by
          rw [minibatchCEReadoutGrad_sub_fullbatch_decomp S (Finset.mem_powersetCard.mp hS).2 H_raw W_out y hNc]
          unfold frobSq frobInner; simp only [Matrix.add_apply, add_sq, Finset.sum_add_distrib,
            show ∀ a b : ℝ, 2 * a * b = 2 * (a * b) from fun _ _ => by ring, ← Finset.mul_sum]; rfl,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith only [horth]
  refine ⟨horth, hvar, ?_⟩
  have hgi := mb_grad_inner_avg hN hB1 hBN H_raw W_out y hNc
  dsimp only [avgB] at hvar hgi ⊢
  rw [Finset.sum_congr rfl fun S _ => show frobSq (minibatchCEReadoutGrad S H_raw W_out y) =
        frobSq (minibatchCEReadoutGrad S H_raw W_out y - g_full) + 2 * frobInner g_full (minibatchCEReadoutGrad S H_raw W_out y) - frobSq g_full by
        unfold frobSq frobInner; simp only [Matrix.sub_apply,
          show ∀ a b : ℝ, (a - b) ^ 2 = a ^ 2 - 2 * (b * a) + b ^ 2 from fun _ _ => by ring,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_sub, mul_add,
      show (1 / ((batchFam N B).card : ℝ)) * (((batchFam N B).card : ℝ) * frobSq g_full) = frobSq g_full by field_simp [hFB_pos.ne'],
      mul_left_comm (1 / ((batchFam N B).card : ℝ)) 2, hgi, hvar]; ring

/-- **Theorem 1b (Exact Factor-1 Sharpened One-Step Expected CE Descent)**: sharpens `2 → 1` even when `V_coh > 0`. -/
theorem minibatch_one_step_expected_ce_descent_sharp {N B C m : ℕ} (hN : 2 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N) (hC : 1 ≤ C)
    (H_raw : Matrix (Fin N) (Fin m) ℝ) (W_out : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c)
    (η_out : ℝ) {Λ_eff : ℝ} (hOp : ∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (empH H_raw * G) ≤ Λ_eff ^ 2 * frobSq G) :
    let g_full := fullbatchCEReadoutGrad H_raw W_out y
    avgB N B (fun S => empCE H_raw (mbStep η_out H_raw W_out y S) y) ≤
      empCE H_raw W_out y - η_out * (1 - η_out * Λ_eff ^ 2) * frobSq g_full +
        η_out ^ 2 * Λ_eff ^ 2 * (mbVIntra B H_raw W_out y + mbVCoh B H_raw W_out y) ∧
    (∀ {lam_tr E_W : ℝ}, 0 < lam_tr → intraPoinc H_raw W_out y lam_tr E_W →
      avgB N B (fun S => empCE H_raw (mbStep η_out H_raw W_out y S) y) ≤
        empCE H_raw W_out y - η_out * (1 - η_out * Λ_eff ^ 2) * frobSq g_full +
          η_out ^ 2 * Λ_eff ^ 2 * mbVTot N B lam_tr E_W (mbVCoh B H_raw W_out y)) := by
  intro g_full
  have hFB_pos : (0 : ℝ) < ((batchFam N B).card : ℝ) := by exact_mod_cast powersetCard_pos hBN
  have hstep : ∀ S, empCE H_raw (mbStep η_out H_raw W_out y S) y ≤ empCE H_raw W_out y -
      η_out * frobInner g_full (minibatchCEReadoutGrad S H_raw W_out y) +
      η_out ^ 2 * Λ_eff ^ 2 * frobSq (minibatchCEReadoutGrad S H_raw W_out y) := fun S => by
    let g_S := minibatchCEReadoutGrad S H_raw W_out y
    have hq := scaled_empiricalCELoss_bregman_upper (by omega : 1 ≤ N) hC y (empH H_raw * W_out) ((-η_out) • (empH H_raw * g_S))
    dsimp only at hq
    rw [show empH H_raw * W_out + (-η_out) • (empH H_raw * g_S) = empH H_raw * (W_out - η_out • g_S) by
      rw [Matrix.mul_sub, Matrix.mul_smul, neg_smul, sub_eq_add_neg], empH_mul_scale (by omega), empH_mul_scale (by omega),
      frobInner_smul_right_mb, frobInner_comm, frobInner_mul_left, empH_T_res_eq (by omega), frobInner_comm, frobSq_smul_eq, neg_sq] at hq
    nlinarith [hq, hOp g_S, sq_nonneg η_out]
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S (_ : S ∈ batchFam N B) => hstep S) (one_div_nonneg.mpr hFB_pos.le)
  have hgi := mb_grad_inner_avg hN hB1 hBN H_raw W_out y hNc
  have hor := (minibatch_intra_coh_sample_space_orthogonality hN hB1 hBN H_raw W_out y hNc).2.2
  dsimp only [avgB] at hgi hor
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_add, mul_sub] at hsum
  rw [show (1 / ((batchFam N B).card : ℝ)) * (((batchFam N B).card : ℝ) * empCE H_raw W_out y) = empCE H_raw W_out y by field_simp [hFB_pos.ne'],
      mul_left_comm (1 / ((batchFam N B).card : ℝ)) η_out, hgi,
      mul_left_comm (1 / ((batchFam N B).card : ℝ)) (η_out ^ 2 * Λ_eff ^ 2), hor] at hsum
  have hexact : avgB N B (fun S => empCE H_raw (mbStep η_out H_raw W_out y S) y) ≤ empCE H_raw W_out y -
      η_out * (1 - η_out * Λ_eff ^ 2) * frobSq g_full + η_out ^ 2 * Λ_eff ^ 2 * (mbVIntra B H_raw W_out y + mbVCoh B H_raw W_out y) := by
    dsimp only [avgB]; linarith only [hsum]
  exact ⟨hexact, fun {lam_tr E_W} hlam hpoinc => by
    nlinarith [hexact, (minibatch_readout_poincare_variance_bound hN hB1 hBN H_raw W_out y hNc hlam hpoinc).2.1,
      mul_nonneg (sq_nonneg η_out) (sq_nonneg Λ_eff)]⟩

/-! ## Section 2 — Stopped Supermartingale, Markov & Readout-Norm Primitives -/

/-- Stopped Markov iterate `x_{t ∧ τ}`: freezes once `stop x` holds. -/
def stoppedIter {State α : Type*} (stop : State → Prop) [DecidablePred stop] (step : State → α → State) (x₀ : State) : ∀ t : ℕ, (Fin t → α) → State
  | 0, _ => x₀
  | t + 1, ω => let x := stoppedIter stop step x₀ t (fun i => ω i.castSucc); if stop x then x else step x (ω (Fin.last t))
/-- Truncated stopping time `τ ∧ t = ∑_{k < t} 1_{¬ stop x_k}`. -/
def stoppedSteps {State α : Type*} (stop : State → Prop) [DecidablePred stop] (step : State → α → State) (x₀ : State) : ∀ t : ℕ, (Fin t → α) → ℝ
  | 0, _ => 0
  | t + 1, ω => stoppedSteps stop step x₀ t (fun i => ω i.castSucc) + if stop (stoppedIter stop step x₀ t (fun i => ω i.castSucc)) then 0 else 1
private lemma empCE_nonneg {N C m : ℕ} (hN : 1 ≤ N) (hC : 1 ≤ C) (H : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) :
    0 ≤ empCE H W y := by have h := scaled_empiricalCELoss_nonneg hC y (empH H * W); rwa [empH_mul_scale hN] at h
private lemma emp_res_frobSq_le_two {N C m : ℕ} (hN : 1 ≤ N) (hC : 2 ≤ C) (H : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) :
    frobSq (Matrix.of fun i c => Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H * W) i' c')) y i c) ≤ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbr := baseResidual_normSq_le_two_div hN hC (logitProb (fun i' c' => (H * W) i' c')) y
    (fun i c => (logitProb_pos (by omega) _ i c).le) (logitProb_sum_one (by omega) _)
  rw [show frobSq (Matrix.of fun i c => Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H * W) i' c')) y i c) =
      (N : ℝ) * baseNormSq (baseResidual (logitProb (fun i' c' => (H * W) i' c')) y) by
    unfold frobSq baseNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by simp [mul_pow, Real.sq_sqrt hN_pos.le]]
  exact (mul_le_mul_of_nonneg_left hbr hN_pos.le).trans_eq (by field_simp [hN_pos.ne'])
private lemma mbV_le_tot {N B C m : ℕ} (hN : 2 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N) (H : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (Fin m) (Fin C) ℝ)
    (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c) {lam_tr E_W V_coh_cap : ℝ} (hlam : 0 < lam_tr)
    (hP : intraPoinc H W y lam_tr E_W) (hVc : mbVCoh B H W y ≤ V_coh_cap) : mbVIntra B H W y + mbVCoh B H W y ≤ mbVTot N B lam_tr E_W V_coh_cap := by
  have hV := (minibatch_readout_poincare_variance_bound hN hB1 hBN H W y hNc hlam hP).2.1; dsimp [mbVTot, mbVIntra]; linarith only [hV, hVc]
private lemma avgB_mbStep_norm_le {N B C m : ℕ} (hN : 2 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N) (hC : 2 ≤ C)
    (H : Matrix (Fin N) (Fin m) ℝ) (W : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c)
    {η Λ_eff V_tot : ℝ} (hη : 0 < η) (hOp : ∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (empH H * G) ≤ Λ_eff ^ 2 * frobSq G)
    (hvv : mbVIntra B H W y + mbVCoh B H W y ≤ V_tot) :
    avgB N B (fun S => frobN (mbStep η H W y S - W)) ≤ η * Real.sqrt (2 * Λ_eff ^ 2 + V_tot) := by
  have hFBp : (0 : ℝ) < ((batchFam N B).card : ℝ) := by exact_mod_cast powersetCard_pos hBN
  have hg_le : frobSq (fullbatchCEReadoutGrad H W y) ≤ 2 * Λ_eff ^ 2 := by
    let g := fullbatchCEReadoutGrad H W y
    have h1 : (frobSq g) ^ 2 ≤ (Λ_eff ^ 2 * frobSq g) * 2 := by
      conv_lhs => rw [show frobSq g = frobInner (empH H * g) (Matrix.of fun i c => Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H * W) i' c')) y i c) by
        rw [frobInner_mul_left, empH_T_res_eq (by omega), frobInner_self]]
      exact (frobInner_sq_le_mul_frobSq _ _).trans (mul_le_mul (hOp g) (emp_res_frobSq_le_two (by omega) hC H W y) (frobSq_nonneg _) (mul_nonneg (sq_nonneg _) (frobSq_nonneg _)))
    nlinarith [h1, frobSq_nonneg g]
  have hsq : avgB N B (fun S => (frobN (mbStep η H W y S - W)) ^ 2) ≤ η ^ 2 * (2 * Λ_eff ^ 2 + V_tot) := by
    have hor := (minibatch_intra_coh_sample_space_orthogonality hN hB1 hBN H W y hNc).2.2
    dsimp only [avgB] at hor ⊢
    rw [Finset.sum_congr rfl fun S _ => show (frobN (mbStep η H W y S - W)) ^ 2 = η ^ 2 * frobSq (minibatchCEReadoutGrad S H W y) by
          dsimp only [frobN]; rw [Real.sq_sqrt (frobSq_nonneg _), show mbStep η H W y S - W = (-η) • minibatchCEReadoutGrad S H W y by
            unfold mbStep; rw [sub_sub_cancel_left, neg_smul], frobSq_smul_eq, neg_sq],
        ← Finset.mul_sum, mul_left_comm, hor]
    nlinarith only [hg_le, hvv, sq_nonneg η]
  have hcs : (avgB N B fun S => frobN (mbStep η H W y S - W)) ^ 2 ≤ avgB N B (fun S => (frobN (mbStep η H W y S - W)) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (batchFam N B) (fun _ => (1 : ℝ)) (fun S => frobN (mbStep η H W y S - W))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h; dsimp only [avgB]; rw [mul_pow, _root_.one_div_pow]
    have hm := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (sq_nonneg ((batchFam N B).card : ℝ)))
    rwa [← one_div, show (1 / ((batchFam N B).card : ℝ) ^ 2) * (((batchFam N B).card : ℝ) * ∑ S ∈ batchFam N B, frobN (mbStep η H W y S - W) ^ 2) =
      (1 / ((batchFam N B).card : ℝ)) * ∑ S ∈ batchFam N B, frobN (mbStep η H W y S - W) ^ 2 by field_simp [hFBp.ne']] at hm
  have hann : 0 ≤ avgB N B (fun S => frobN (mbStep η H W y S - W)) := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hann, show η * Real.sqrt (2 * Λ_eff ^ 2 + V_tot) = Real.sqrt (η ^ 2 * (2 * Λ_eff ^ 2 + V_tot)) by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη.le]]
  exact Real.sqrt_le_sqrt (hcs.trans hsq)
private lemma avgT_succ {α : Type*} [Fintype α] {t : ℕ} (hα : 0 < Fintype.card α) (f : (Fin (t + 1) → α) → ℝ) :
    avgT (t + 1) f = avgT t fun ω' => (1 / (Fintype.card α : ℝ)) * ∑ a : α, f (Fin.snoc ω' a) := by
  let e : (Fin t → α) × α ≃ (Fin (t + 1) → α) :=
    ⟨fun p => Fin.snoc p.1 p.2, fun ω => (fun i => ω i.castSucc, ω (Fin.last t)),
     fun p => Prod.ext (funext fun i => by simp [Fin.snoc_castSucc]) (by simp [Fin.snoc_last]),
     fun ω => funext fun i => Fin.lastCases (by simp) (fun j => by simp) i⟩
  have hsum : ∑ ω : Fin (t + 1) → α, f ω = ∑ ω' : Fin t → α, ∑ a : α, f (Fin.snoc ω' a) := by
    rw [← Fintype.sum_prod_type']; exact (Fintype.sum_equiv e (fun p => f (Fin.snoc p.1 p.2)) f (fun _ => rfl)).symm
  have hαp : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hα
  unfold avgT; rw [hsum, ← Finset.mul_sum, pow_succ]; field_simp [hαp.ne', (pow_pos hαp t).ne']
private lemma probT_markov {α : Type*} [Fintype α] {T : ℕ} (hα : 0 < Fintype.card α) (f : (Fin T → α) → ℝ) (P : (Fin T → α) → Prop) [DecidablePred P]
    {M θ : ℝ} (hf : ∀ ω, 0 ≤ f ω) (hθ : 0 < θ) (hP : ∀ ω, P ω → θ ≤ f ω) (havg : avgT T f ≤ M) : probT T P ≤ M / θ := by
  have hC : (0 : ℝ) < (Fintype.card α : ℝ) ^ T := pow_pos (by exact_mod_cast hα) T
  have h1 : ((Finset.univ.filter P).card : ℝ) * θ ≤ ∑ ω : Fin T → α, f ω :=
    (by rw [Finset.sum_const, nsmul_eq_mul] : ((Finset.univ.filter P).card : ℝ) * θ = ∑ _ω ∈ Finset.univ.filter P, θ).trans_le
      ((Finset.sum_le_sum fun ω hω => hP ω (Finset.mem_filter.mp hω).2).trans (Finset.sum_le_univ_sum_of_nonneg hf))
  have h2 := mul_le_mul_of_nonneg_right havg hC.le
  rw [show avgT T f * (Fintype.card α : ℝ) ^ T = ∑ ω : Fin T → α, f ω by unfold avgT; field_simp [hC.ne']] at h2
  rw [probT, div_le_iff₀ hC]; exact le_of_mul_le_mul_right (by rw [show (M / θ) * (Fintype.card α : ℝ) ^ T * θ = M * (Fintype.card α : ℝ) ^ T by field_simp [hθ.ne']]; linarith only [h1, h2]) hθ
private lemma probT_union_markov {α : Type*} [Fintype α] [DecidableEq α] {T : ℕ} (hα : 0 < Fintype.card α) (G Q : (Fin T → α) → Prop) [DecidablePred G] [DecidablePred Q]
    (f₁ f₂ : (Fin T → α) → ℝ) {a : ℝ} (M₁ R₁ M₂ R₂ : ℝ) {δ : ℝ} (hQ : probT T Q ≤ a) (hf₁ : ∀ ω, 0 ≤ f₁ ω) (hf₂ : ∀ ω, 0 ≤ f₂ ω) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (havg₁ : avgT T f₁ ≤ M₁) (havg₂ : avgT T f₂ ≤ M₂) (himp : ∀ ω, ¬ Q ω → f₁ ω ≤ R₁ → f₂ ω ≤ R₂ → G ω) (hbud : a + M₁ / R₁ + M₂ / R₂ ≤ δ) : 1 - δ ≤ probT T G := by
  have hC : (0 : ℝ) < (Fintype.card α : ℝ) ^ T := pow_pos (by exact_mod_cast hα) T
  have h1 := probT_markov hα f₁ (fun ω => ¬ f₁ ω ≤ R₁) hf₁ hR₁ (fun _ h => (lt_of_not_ge h).le) havg₁
  have h2 := probT_markov hα f₂ (fun ω => ¬ f₂ ω ≤ R₂) hf₂ hR₂ (fun _ h => (lt_of_not_ge h).le) havg₂
  have hsub : (Finset.univ.filter fun ω => ¬ G ω) ⊆ Finset.univ.filter Q ∪ (Finset.univ.filter (fun ω => ¬ f₁ ω ≤ R₁) ∪ Finset.univ.filter (fun ω => ¬ f₂ ω ≤ R₂)) := fun ω hω => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; by_contra h; push Not at h; exact hω (himp ω h.1 h.2.1 h.2.2)
  have hcard : ((Finset.univ.filter fun ω => ¬ G ω).card : ℝ) ≤ ((Finset.univ.filter Q).card : ℝ) +
      ((Finset.univ.filter fun ω => ¬ f₁ ω ≤ R₁).card : ℝ) + ((Finset.univ.filter fun ω => ¬ f₂ ω ≤ R₂).card : ℝ) := by
    have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)); exact_mod_cast (by omega : (Finset.univ.filter fun ω => ¬ G ω).card ≤ _)
  have hp : ((Finset.univ.filter G).card : ℝ) + ((Finset.univ.filter fun ω => ¬ G ω).card : ℝ) = (Fintype.card α : ℝ) ^ T := by
    rw [← show (Fintype.card (Fin T → α) : ℝ) = (Fintype.card α : ℝ) ^ T by rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl, ← Finset.card_univ]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T → α))) G
  rw [probT, div_le_iff₀ hC] at hQ h1 h2; rw [probT, le_div_iff₀ hC]; nlinarith only [hcard, hp, hQ, h1, h2, hbud, hC]
private lemma stoppedSteps_props {State α : Type*} (stop : State → Prop) [DecidablePred stop] (step : State → α → State) (x₀ : State) :
    ∀ t ω, 0 ≤ stoppedSteps stop step x₀ t ω ∧ (¬ stop (stoppedIter stop step x₀ t ω) → stoppedSteps stop step x₀ t ω = (t : ℝ))
  | 0, _ => ⟨le_rfl, fun _ => by simp [stoppedSteps]⟩
  | t + 1, ω => by
      have ih := stoppedSteps_props stop step x₀ t (fun i => ω i.castSucc); refine ⟨add_nonneg ih.1 (by split_ifs <;> norm_num), fun hns => ?_⟩
      have hp : ¬ stop (stoppedIter stop step x₀ t (fun i => ω i.castSucc)) := fun hs => hns (by simp [stoppedIter, hs])
      simp [stoppedSteps, hp, ih.2 hp]
private lemma stopped_supermartingale_potential {State α : Type*} [Fintype α] (hα : 0 < Fintype.card α) (stop : State → Prop) [DecidablePred stop]
    (step : State → α → State) (x₀ : State) (Φ : State → ℝ) (c : ℝ) (hstep : ∀ x, ¬ stop x → (1 / (Fintype.card α : ℝ)) * ∑ a : α, Φ (step x a) ≤ Φ x + c) :
    ∀ t : ℕ, avgT t (fun ω => Φ (stoppedIter stop step x₀ t ω)) ≤ Φ x₀ + c * avgT t (stoppedSteps stop step x₀ t) := by
  have hαp : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hα
  have h1c : ∀ r : ℝ, (1 / (Fintype.card α : ℝ)) * ((Fintype.card α : ℝ) * r) = r := fun _ => by field_simp [hαp.ne']
  intro t; induction t with
  | zero => simp [avgT, stoppedIter, stoppedSteps]
  | succ t ih =>
    let xt := stoppedIter stop step x₀ t; let Ind : (Fin t → α) → ℝ := fun ω' => if stop (xt ω') then 0 else 1
    have hEτ : avgT (t + 1) (stoppedSteps stop step x₀ (t + 1)) = avgT t (stoppedSteps stop step x₀ t) + avgT t Ind := by
      rw [avgT_succ hα]; dsimp only [avgT]
      rw [Finset.sum_congr rfl fun ω' _ => show (1 / (Fintype.card α : ℝ)) * ∑ a : α, stoppedSteps stop step x₀ (t + 1) (Fin.snoc ω' a) =
            stoppedSteps stop step x₀ t ω' + Ind ω' by
            rw [Finset.sum_congr rfl fun a _ => show stoppedSteps stop step x₀ (t + 1) (Fin.snoc ω' a) =
                  stoppedSteps stop step x₀ t ω' + Ind ω' by simp [stoppedSteps, Fin.snoc_castSucc, Ind, xt],
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1c], Finset.sum_add_distrib, mul_add]
    have hcond : ∀ ω' : Fin t → α, (1 / (Fintype.card α : ℝ)) * ∑ a : α, Φ (stoppedIter stop step x₀ (t + 1) (Fin.snoc ω' a)) ≤ Φ (xt ω') + c * Ind ω' := fun ω' => by
      by_cases hst : stop (xt ω')
      · rw [Finset.sum_congr rfl fun a _ => show Φ (stoppedIter stop step x₀ (t + 1) (Fin.snoc ω' a)) = Φ (xt ω') by
              simp [stoppedIter, Fin.snoc_castSucc, xt, hst], Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1c]; simp [Ind, hst]
      · rw [Finset.sum_congr rfl fun a _ => show Φ (stoppedIter stop step x₀ (t + 1) (Fin.snoc ω' a)) = Φ (step (xt ω') a) by
              simp [stoppedIter, Fin.snoc_castSucc, Fin.snoc_last, xt, hst]]; simp only [Ind, hst, ↓reduceIte, mul_one]; exact hstep (xt ω') hst
    have havg := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun ω' _ => hcond ω') (one_div_nonneg.mpr (pow_pos hαp t).le)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at havg
    rw [avgT_succ hα, hEτ]; dsimp only [avgT, xt] at ih havg ⊢; rw [← Finset.mul_sum]
    rw [mul_left_comm (1 / ((Fintype.card α : ℝ) ^ t)) c] at havg; linarith only [ih, havg]
private lemma stopped_mb_core {State : Type*} {N B : ℕ} (hBN : B ≤ N) (stop : State → Prop) [DecidablePred stop]
    (step : State → Finset (Fin N) → State) (loss : State → ℝ) (x₀ : State) (T : ℕ) (hT : 1 ≤ T) (hL_nn : ∀ x, 0 ≤ loss x)
    {Δ_step : ℝ} (hΔ : 0 < Δ_step) (hdrop : ∀ x, ¬ stop x → avgB N B (fun S => loss (step x S)) ≤ loss x - Δ_step) :
    let x_T := stoppedIter stop (fun s (a : ↥(batchFam N B)) => step s a.1) x₀ T
    let τ_T := stoppedSteps stop (fun s (a : ↥(batchFam N B)) => step s a.1) x₀ T
    avgT T (fun ω => loss (x_T ω)) + Δ_step * avgT T τ_T ≤ loss x₀ ∧ avgT T τ_T ≤ loss x₀ / Δ_step ∧ probT T (fun ω => ¬ stop (x_T ω)) ≤ loss x₀ / ((T : ℝ) * Δ_step) := by
  intro x_T τ_T; have hα : 0 < Fintype.card ↥(batchFam N B) := by rw [Fintype.card_coe]; exact powersetCard_pos hBN
  have hL_pot := stopped_supermartingale_potential hα stop (fun s (a : ↥(batchFam N B)) => step s a.1) x₀ loss (-Δ_step)
    (fun x hx => by rw [Fintype.card_coe, Finset.sum_coe_sort (batchFam N B) (fun S => loss (step x S))]; linarith only [hdrop x hx]) T
  have hEτ_le : avgT T τ_T ≤ loss x₀ / Δ_step := (le_div_iff₀ hΔ).mpr
    (by linarith only [hL_pot, show 0 ≤ avgT T (fun ω => loss (x_T ω)) from mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hL_nn _)])
  have hm := probT_markov hα τ_T (fun ω => ¬ stop (x_T ω)) (fun ω => (stoppedSteps_props stop _ x₀ T ω).1)
    (by exact_mod_cast (by omega : 0 < T)) (fun ω hω => ((stoppedSteps_props stop _ x₀ T ω).2 hω).ge) hEτ_le
  rw [show (loss x₀ / Δ_step) / (T : ℝ) = loss x₀ / ((T : ℝ) * Δ_step) by ring] at hm; exact ⟨by linarith only [hL_pot], hEτ_le, hm⟩
private lemma stopped_mb_linear_drift {State : Type*} {N B p q : ℕ} (hBN : B ≤ N) (stop : State → Prop) [DecidablePred stop]
    (step : State → Finset (Fin N) → State) (proj : State → Matrix (Fin p) (Fin q) ℝ) (x₀ : State) (T : ℕ) (c : ℝ) {Eτ_cap : ℝ} (hc : 0 ≤ c)
    (hEτ : avgT T (stoppedSteps stop (fun s (a : ↥(batchFam N B)) => step s a.1) x₀ T) ≤ Eτ_cap)
    (hstep : ∀ x, ¬ stop x → avgB N B (fun S => frobN (proj (step x S) - proj x)) ≤ c) :
    avgT T (fun ω : Fin T → ↥(batchFam N B) => frobN (proj (stoppedIter stop (fun s a => step s a.1) x₀ T ω) - proj x₀)) ≤ c * Eτ_cap := by
  have hα : 0 < Fintype.card ↥(batchFam N B) := by rw [Fintype.card_coe]; exact powersetCard_pos hBN
  have hFBp : (0 : ℝ) < ((batchFam N B).card : ℝ) := by exact_mod_cast powersetCard_pos hBN
  have hpot := stopped_supermartingale_potential hα stop (fun s (a : ↥(batchFam N B)) => step s a.1) x₀ (fun x => frobN (proj x - proj x₀)) c (fun x hx => by
    rw [Fintype.card_coe, Finset.sum_coe_sort (batchFam N B) (fun S => frobN (proj (step x S) - proj x₀))]
    have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S (_ : S ∈ batchFam N B) => by
      simpa [sub_add_sub_cancel] using frob_add_le (proj (step x S) - proj x) (proj x - proj x₀)) (one_div_nonneg.mpr hFBp.le)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add] at hs
    rw [show (1 / ((batchFam N B).card : ℝ)) * (((batchFam N B).card : ℝ) * frobN (proj x - proj x₀)) = frobN (proj x - proj x₀) by field_simp [hFBp.ne']] at hs
    linarith only [hs, hstep x hx]) T
  simp only [sub_self, frobN, show frobSq (0 : Matrix (Fin p) (Fin q) ℝ) = 0 by simp [frobSq], Real.sqrt_zero, zero_add] at hpot
  exact hpot.trans (mul_le_mul_of_nonneg_left hEτ hc)

/-! ## Section 3 — Theorems 2, 3, & 4 (Frozen Arrival, Multiplicative Dispersion, Un-Frozen Exit) -/

/-- **Theorem 2 (Unconditional Stopped-Martingale Markov Arrival & Horizon-Free Readout Displacement)** (`≥ 1 - δ_mb`). -/
theorem minibatch_stopped_martingale_markov_arrival {N B C m : ℕ} (hN : 2 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N) (hC : 2 ≤ C) (T : ℕ) (hT : 1 ≤ T)
    (H_raw : Matrix (Fin N) (Fin m) ℝ) (W_0 : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c)
    {η_out Λ_eff ε_goal g_min lam_tr E_W V_coh_cap δ_mb : ℝ} (hη : 0 < η_out) (hlam : 0 < lam_tr)
    (hδ_pos : 0 < δ_mb) (hδ_lt : δ_mb < 1) (hOp : ∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (empH H_raw * G) ≤ Λ_eff ^ 2 * frobSq G)
    (hActive : ∀ W, ε_goal < empCE H_raw W y → g_min ≤ frobSq (fullbatchCEReadoutGrad H_raw W y) ∧ intraPoinc H_raw W y lam_tr E_W ∧ mbVCoh B H_raw W y ≤ V_coh_cap)
    (hc_lin : 0 < 1 - η_out * Λ_eff ^ 2) (hγ_eff : 0 < (1 - η_out * Λ_eff ^ 2) * g_min - η_out * Λ_eff ^ 2 * mbVTot N B lam_tr E_W V_coh_cap) :
    let F_B := batchFam N B; let step : Matrix (Fin m) (Fin C) ℝ → ↥F_B → Matrix (Fin m) (Fin C) ℝ := fun W S => mbStep η_out H_raw W y S.1
    let V_tot := mbVTot N B lam_tr E_W V_coh_cap; let γ_eff := (1 - η_out * Λ_eff ^ 2) * g_min - η_out * Λ_eff ^ 2 * V_tot
    let Δ_step := η_out * γ_eff; let B_disp := (empCE H_raw W_0 y / γ_eff) * Real.sqrt (2 * Λ_eff ^ 2 + V_tot)
    let W_T := stoppedIter (fun W => empCE H_raw W y ≤ ε_goal) step W_0 T; let τ_T := stoppedSteps (fun W => empCE H_raw W y ≤ ε_goal) step W_0 T
    avgT T (fun ω => empCE H_raw (W_T ω) y) + Δ_step * avgT T τ_T ≤ empCE H_raw W_0 y ∧ avgT T (fun ω => frobN (W_T ω - W_0)) ≤ B_disp ∧
    (empCE H_raw W_0 y / ((T : ℝ) * Δ_step) ≤ δ_mb → 1 - δ_mb ≤ probT T (fun ω => empCE H_raw (W_T ω) y ≤ ε_goal)) ∧
    (∀ {R_out : ℝ}, 0 < R_out → empCE H_raw W_0 y / ((T : ℝ) * Δ_step) + B_disp / R_out ≤ δ_mb →
      1 - δ_mb ≤ probT T (fun ω => empCE H_raw (W_T ω) y ≤ ε_goal ∧ frobN (W_T ω - W_0) ≤ R_out)) := by
  intro F_B step V_tot γ_eff Δ_step B_disp W_T τ_T
  have hFB_pos : 0 < Fintype.card ↥F_B := by rw [Fintype.card_coe]; exact powersetCard_pos hBN
  have hcore := stopped_mb_core hBN (fun W => empCE H_raw W y ≤ ε_goal) (fun W S => mbStep η_out H_raw W y S)
    (fun W => empCE H_raw W y) W_0 T hT (fun _ => empCE_nonneg (by omega) (by omega) _ _ y) (mul_pos hη hγ_eff) (fun W hns => by
      obtain ⟨hG, hP, hVc⟩ := hActive W (lt_of_not_ge hns)
      have hd := (minibatch_one_step_expected_ce_descent_sharp hN hB1 hBN (by omega) H_raw W y hNc η_out hOp).2 hlam hP
      dsimp [Δ_step, γ_eff, V_tot, mbVTot] at *; nlinarith only [hd, hG, hVc, mul_nonneg hη.le hc_lin.le, mul_nonneg (sq_nonneg η_out) (sq_nonneg Λ_eff)])
  have hdisp := stopped_mb_linear_drift hBN (fun W => empCE H_raw W y ≤ ε_goal) (fun W S => mbStep η_out H_raw W y S) id W_0 T
    (η_out * Real.sqrt (2 * Λ_eff ^ 2 + V_tot)) (by positivity) hcore.2.1 (fun W hns => by
      obtain ⟨_, hP, hVc⟩ := hActive W (lt_of_not_ge hns)
      exact avgB_mbStep_norm_le hN hB1 hBN hC H_raw W y hNc hη hOp (mbV_le_tot hN hB1 hBN H_raw W y hNc hlam hP hVc))
  rw [show η_out * Real.sqrt (2 * Λ_eff ^ 2 + V_tot) * (empCE H_raw W_0 y / Δ_step) = B_disp by dsimp [Δ_step, B_disp]; field_simp [hη.ne', hγ_eff.ne']] at hdisp
  have _ : 0 < δ_mb ∧ δ_mb < 1 := ⟨hδ_pos, hδ_lt⟩
  refine ⟨hcore.1, hdisp, fun hbud => probT_union_markov hFB_pos _ _ (fun _ => 0) (fun _ => 0) 0 1 0 1 hcore.2.2 (fun _ => le_rfl) (fun _ => le_rfl)
      zero_lt_one zero_lt_one (by simp [avgT]) (by simp [avgT]) (fun _ h _ _ => not_not.mp h) (by simpa using hbud),
    fun {R_out} hR hbud => probT_union_markov hFB_pos _ _ (fun ω => frobN (W_T ω - W_0)) (fun _ => 0) B_disp R_out 0 1 hcore.2.2 (fun _ => Real.sqrt_nonneg _)
      (fun _ => le_rfl) hR zero_lt_one hdisp (by simp [avgT]) (fun _ h hW _ => ⟨not_not.mp h, hW⟩) (by simpa using hbud)⟩

/-- **Theorem 3 (Multiplicative Dispersion Regime)**: unconditional strict descent & `≥ 1 - δ_mb` arrival for arbitrary `ε_goal > 0`. -/
theorem minibatch_multiplicative_dispersion_descent_and_arrival {N B C m : ℕ} (hN : 2 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N) (hC : 1 ≤ C)
    (H_raw : Matrix (Fin N) (Fin m) ℝ) (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c) {η_out Λ_eff M_mb : ℝ}
    (hη : 0 < η_out) (hc_mult : 0 < 1 - η_out * Λ_eff ^ 2 * (1 + M_mb)) (hOp : ∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (empH H_raw * G) ≤ Λ_eff ^ 2 * frobSq G) :
    let F_B := batchFam N B; let step : Matrix (Fin m) (Fin C) ℝ → ↥F_B → Matrix (Fin m) (Fin C) ℝ := fun W S => mbStep η_out H_raw W y S.1
    let c_mult := 1 - η_out * Λ_eff ^ 2 * (1 + M_mb)
    (∀ W, mbVIntra B H_raw W y + mbVCoh B H_raw W y ≤ M_mb * frobSq (fullbatchCEReadoutGrad H_raw W y) →
      avgB N B (fun S => empCE H_raw (mbStep η_out H_raw W y S) y) ≤ empCE H_raw W y - η_out * c_mult * frobSq (fullbatchCEReadoutGrad H_raw W y) ∧
      (0 < frobSq (fullbatchCEReadoutGrad H_raw W y) → avgB N B (fun S => empCE H_raw (mbStep η_out H_raw W y S) y) < empCE H_raw W y)) ∧
    (∀ (W_0 : Matrix (Fin m) (Fin C) ℝ) (T : ℕ), 1 ≤ T → ∀ {ε_goal g_min δ_mb : ℝ}, 0 < ε_goal → 0 < g_min → 0 < δ_mb → δ_mb < 1 →
      (∀ W, ε_goal < empCE H_raw W y → mbVIntra B H_raw W y + mbVCoh B H_raw W y ≤ M_mb * frobSq (fullbatchCEReadoutGrad H_raw W y) ∧
        g_min ≤ frobSq (fullbatchCEReadoutGrad H_raw W y)) →
      let Δ_mult := η_out * c_mult * g_min
      let W_T := stoppedIter (fun W => empCE H_raw W y ≤ ε_goal) step W_0 T; let τ_T := stoppedSteps (fun W => empCE H_raw W y ≤ ε_goal) step W_0 T
      avgT T (fun ω => empCE H_raw (W_T ω) y) + Δ_mult * avgT T τ_T ≤ empCE H_raw W_0 y ∧
      (empCE H_raw W_0 y / ((T : ℝ) * Δ_mult) ≤ δ_mb → 1 - δ_mb ≤ probT T (fun ω => empCE H_raw (W_T ω) y ≤ ε_goal))) := by
  intro F_B step c_mult
  have h1s : ∀ W, mbVIntra B H_raw W y + mbVCoh B H_raw W y ≤ M_mb * frobSq (fullbatchCEReadoutGrad H_raw W y) →
      avgB N B (fun S => empCE H_raw (mbStep η_out H_raw W y S) y) ≤ empCE H_raw W y - η_out * c_mult * frobSq (fullbatchCEReadoutGrad H_raw W y) := fun W hd => by
    dsimp [c_mult]; nlinarith only [(minibatch_one_step_expected_ce_descent_sharp hN hB1 hBN hC H_raw W y hNc η_out hOp).1, hd, mul_nonneg (sq_nonneg η_out) (sq_nonneg Λ_eff)]
  refine ⟨fun W hd => ⟨h1s W hd, fun hg => by nlinarith only [h1s W hd, mul_pos (mul_pos hη hc_mult) hg]⟩, ?_⟩
  intro W_0 T hT ε_goal g_min δ_mb _hε hg_min _hδ_pos _hδ_lt hAct Δ_mult W_T τ_T
  have hFB_pos : 0 < Fintype.card ↥F_B := by rw [Fintype.card_coe]; exact powersetCard_pos hBN
  have hcore := stopped_mb_core hBN (fun W => empCE H_raw W y ≤ ε_goal) (fun W S => mbStep η_out H_raw W y S)
    (fun W => empCE H_raw W y) W_0 T hT (fun _ => empCE_nonneg (by omega) hC _ _ y) (mul_pos (mul_pos hη hc_mult) hg_min)
    (fun W hns => by obtain ⟨hD, hG⟩ := hAct W (lt_of_not_ge hns); nlinarith only [h1s W hD, hG, mul_nonneg hη.le hc_mult.le])
  exact ⟨hcore.1, fun hbud => probT_union_markov hFB_pos _ _ (fun _ => 0) (fun _ => 0) 0 1 0 1 hcore.2.2 (fun _ => le_rfl) (fun _ => le_rfl)
    zero_lt_one zero_lt_one (by simp [avgT]) (by simp [avgT]) (fun _ h _ _ => not_not.mp h) (by simpa using hbud)⟩
private lemma empCE_moving_feature_step_upper {N C m : ℕ} (hN : 1 ≤ N) (hC : 2 ≤ C) (H H' : Matrix (Fin N) (Fin m) ℝ)
    (W g_S : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) {η δ_H R_W : ℝ} (hη : 0 < η) (hδH : 0 ≤ δ_H) (hWn : frobN W ≤ R_W)
    (hΔH : frobN (empH H' - empH H) ≤ δ_H) :
    empCE H' (W - η • g_S) y ≤ empCE H (W - η • g_S) y + unfrozenDriftHid η δ_H R_W + (η * δ_H + 2 * η ^ 2 * δ_H ^ 2) * frobSq g_S := by
  let W' := W - η • g_S; let Δ := (empH H' - empH H) * W'
  have hq := scaled_empiricalCELoss_bregman_upper hN (by omega) y (empH H * W') Δ; dsimp only at hq
  rw [show empH H * W' + Δ = empH H' * W' by dsimp [Δ]; rw [Matrix.sub_mul, add_sub_cancel], empH_mul_scale hN, empH_mul_scale hN] at hq
  have hΔ_sq : frobSq Δ ≤ δ_H ^ 2 * frobSq W' := (frobSq_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((Real.sq_sqrt (frobSq_nonneg _)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hΔH 2)) (frobSq_nonneg _))
  have hin : frobInner (Matrix.of fun i c => Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H * W') i' c')) y i c) Δ ≤ Real.sqrt 2 * δ_H * frobN W' :=
    (le_abs_self _).trans (by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * δ_H * frobN W')]
      refine Real.sqrt_le_sqrt ((frobInner_sq_le_mul_frobSq _ _).trans ?_)
      have hm := mul_le_mul (emp_res_frobSq_le_two hN hC H W' y) hΔ_sq (frobSq_nonneg _) zero_le_two
      rw [show (Real.sqrt 2 * δ_H * frobN W') ^ 2 = 2 * (δ_H ^ 2 * frobSq W') by
        dsimp only [frobN]; rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (frobSq_nonneg W')]; ring]; exact hm)
  have hWn' : frobN W' ≤ R_W + η * frobN g_S := by
    have h1 : frobN ((-η) • g_S) = η * frobN g_S := by rw [frobN, frobSq_smul_eq, neg_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη.le]
    rw [show W' = W + (-η) • g_S by dsimp [W']; rw [neg_smul, sub_eq_add_neg]]; linarith [frob_add_le W ((-η) • g_S), hWn, h1]
  have hWsq2 : frobSq W' ≤ 2 * R_W ^ 2 + 2 * η ^ 2 * frobSq g_S := by
    have h1 : frobSq W' ≤ (R_W + η * frobN g_S) ^ 2 := by rw [← Real.sq_sqrt (frobSq_nonneg _)]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hWn' 2
    nlinarith [h1, sq_nonneg (R_W - η * frobN g_S), Real.sq_sqrt (frobSq_nonneg g_S)]
  have hR1 : Real.sqrt 2 * δ_H * frobN W' ≤ Real.sqrt 2 * δ_H * R_W + (1 / 2 : ℝ) * η * δ_H + η * δ_H * frobSq g_S := by
    have hlin : Real.sqrt 2 * frobN g_S ≤ 1 / 2 + frobSq g_S := by
      nlinarith [sq_nonneg (frobN g_S - Real.sqrt 2 / 2), Real.sq_sqrt (frobSq_nonneg g_S), Real.sq_sqrt zero_le_two]
    nlinarith [mul_le_mul_of_nonneg_left hWn' (mul_nonneg (Real.sqrt_nonneg 2) hδH), hlin, mul_nonneg hη.le hδH]
  dsimp [empCE, unfrozenDriftHid, W'] at hq hin hΔ_sq hR1 hWsq2 ⊢; nlinarith [hq, hin, hΔ_sq, hR1, hWsq2, sq_nonneg δ_H]

/-- **Theorem 4 (Un-Frozen Moving-Feature Stopped-Martingale Exit Arrival `≥ 1 - δ_mb`)**: simultaneous all-layer drift `‖ΔH_t‖_F ≤ η_hid C_H`. -/
theorem unfrozen_minibatch_stopped_martingale_arrival {N B C m : ℕ} {Θ_hid : Type*} (hN : 2 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N) (hC : 2 ≤ C)
    (T : ℕ) (hT : 1 ≤ T) (H_raw : Θ_hid → Matrix (Fin N) (Fin m) ℝ) (step_hid : Θ_hid → Matrix (Fin m) (Fin C) ℝ → Finset (Fin N) → Θ_hid)
    (θ_0 : Θ_hid) (W_0 : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c)
    {η_out η_hid C_H Λ_eff B_H B_out ε_goal c_act lam_tr E_W V_coh_cap δ_mb : ℝ}
    (hη : 0 < η_out) (hηh : 0 ≤ η_hid) (hCH : 0 ≤ C_H) (hBH : 0 < B_H) (hBout : 0 < B_out) (hlam : 0 < lam_tr)
    (hδ_pos : 0 < δ_mb) (hδ_lt : δ_mb < 1)
    (hBall : ∀ θ W, ε_goal < empCE (H_raw θ) W y → frobN (W - W_0) ≤ B_out → frobN (empH (H_raw θ) - empH (H_raw θ_0)) ≤ B_H →
      (∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (empH (H_raw θ) * G) ≤ Λ_eff ^ 2 * frobSq G) ∧
      (∀ S ∈ batchFam N B, frobN (empH (H_raw (step_hid θ W S)) - empH (H_raw θ)) ≤ η_hid * C_H) ∧
      c_act ≤ frobSq (fullbatchCEReadoutGrad (H_raw θ) W y) ∧ intraPoinc (H_raw θ) W y lam_tr E_W ∧ mbVCoh B (H_raw θ) W y ≤ V_coh_cap)
    (hc_eff : 0 < unfrozenCEff η_out Λ_eff (η_hid * C_H))
    (hΔ_unfr : 0 < η_out * unfrozenCEff η_out Λ_eff (η_hid * C_H) * c_act - unfrozenDriftHid η_out (η_hid * C_H) (frobN W_0 + B_out) -
      η_out * (1 - unfrozenCEff η_out Λ_eff (η_hid * C_H)) * mbVTot N B lam_tr E_W V_coh_cap) :
    let F_B := batchFam N B; let loss : Θ_hid × Matrix (Fin m) (Fin C) ℝ → ℝ := fun p => empCE (H_raw p.1) p.2 y
    let stop : Θ_hid × Matrix (Fin m) (Fin C) ℝ → Prop := fun p => loss p ≤ ε_goal ∨ B_out < frobN (p.2 - W_0) ∨ B_H < frobN (empH (H_raw p.1) - empH (H_raw θ_0))
    let step : Θ_hid × Matrix (Fin m) (Fin C) ℝ → ↥F_B → Θ_hid × Matrix (Fin m) (Fin C) ℝ := fun p S => (step_hid p.1 p.2 S.1, mbStep η_out (H_raw p.1) p.2 y S.1)
    let δ_H := η_hid * C_H; let c_eff := unfrozenCEff η_out Λ_eff δ_H; let drift_hid := unfrozenDriftHid η_out δ_H (frobN W_0 + B_out)
    let V_tot := mbVTot N B lam_tr E_W V_coh_cap; let Δ_unfr := η_out * c_eff * c_act - drift_hid - η_out * (1 - c_eff) * V_tot
    let B_disp := η_out * Real.sqrt (2 * Λ_eff ^ 2 + V_tot) * (loss (θ_0, W_0) / Δ_unfr)
    let x_T := stoppedIter stop step (θ_0, W_0) T; let τ_T := stoppedSteps stop step (θ_0, W_0) T
    avgT T (fun ω => loss (x_T ω)) + Δ_unfr * avgT T τ_T ≤ loss (θ_0, W_0) ∧ avgT T (fun ω => frobN ((x_T ω).2 - W_0)) ≤ B_disp ∧
    avgT T (fun ω => frobN (empH (H_raw (x_T ω).1) - empH (H_raw θ_0))) ≤ δ_H * (loss (θ_0, W_0) / Δ_unfr) ∧
    (loss (θ_0, W_0) / ((T : ℝ) * Δ_unfr) + B_disp / B_out + δ_H * loss (θ_0, W_0) / (B_H * Δ_unfr) ≤ δ_mb →
      1 - δ_mb ≤ probT T (fun ω => loss (x_T ω) ≤ ε_goal ∧ frobN ((x_T ω).2 - W_0) ≤ B_out ∧ frobN (empH (H_raw (x_T ω).1) - empH (H_raw θ_0)) ≤ B_H)) := by
  intro F_B loss stop step δ_H c_eff drift_hid V_tot Δ_unfr B_disp x_T τ_T
  have hFB_pos : 0 < Fintype.card ↥F_B := by rw [Fintype.card_coe]; exact powersetCard_pos hBN
  have hFB_posR : (0 : ℝ) < (F_B.card : ℝ) := by exact_mod_cast powersetCard_pos hBN
  have hδH_nn : 0 ≤ δ_H := mul_nonneg hηh hCH
  have hcore := stopped_mb_core hBN stop (fun p S => (step_hid p.1 p.2 S, mbStep η_out (H_raw p.1) p.2 y S))
    loss (θ_0, W_0) T hT (fun _ => empCE_nonneg (by omega) (by omega) _ _ y) hΔ_unfr (fun ⟨θ, W⟩ hns => by
      have hWb : frobN (W - W_0) ≤ B_out := not_lt.mp fun h => hns (Or.inr (Or.inl h))
      obtain ⟨hOp_θ, hHid, hG, hP, hVc⟩ := hBall θ W (lt_of_not_ge fun h => hns (Or.inl h)) hWb (not_lt.mp fun h => hns (Or.inr (Or.inr h)))
      have hvv := mbV_le_tot hN hB1 hBN (H_raw θ) W y hNc hlam hP hVc
      have hW_n : frobN W ≤ frobN W_0 + B_out := by rw [show W = W_0 + (W - W_0) by abel]; linarith only [frob_add_le W_0 (W - W_0), hWb]
      have hfrz := (minibatch_one_step_expected_ce_descent_sharp hN hB1 hBN (by omega) (H_raw θ) W y hNc η_out hOp_θ).1
      have hor := (minibatch_intra_coh_sample_space_orthogonality hN hB1 hBN (H_raw θ) W y hNc).2.2
      dsimp only [avgB] at hfrz hor
      have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS =>
        empCE_moving_feature_step_upper (by omega) hC (H_raw θ) (H_raw (step_hid θ W S)) W (minibatchCEReadoutGrad S (H_raw θ) W y) y hη hδH_nn hW_n (hHid S hS)) (one_div_nonneg.mpr hFB_posR.le)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_add, mul_add,
          show (1 / (F_B.card : ℝ)) * (((batchFam N B).card : ℝ) * drift_hid) = drift_hid by dsimp only [F_B] at hFB_posR ⊢; field_simp [hFB_posR.ne'],
          mul_left_comm (1 / (F_B.card : ℝ)) (η_out * δ_H + 2 * η_out ^ 2 * δ_H ^ 2), hor] at hsum
      dsimp [loss, drift_hid, c_eff, unfrozenCEff, Δ_unfr, avgB] at *
      nlinarith only [hsum, hfrz, hvv, hG, mul_nonneg hη.le hc_eff.le, mul_nonneg (sq_nonneg η_out) (sq_nonneg Λ_eff), show 0 ≤ η_out * δ_H + 2 * η_out ^ 2 * δ_H ^ 2 by positivity])
  have hdisp := stopped_mb_linear_drift hBN stop (fun p S => (step_hid p.1 p.2 S, mbStep η_out (H_raw p.1) p.2 y S)) Prod.snd (θ_0, W_0) T
    (η_out * Real.sqrt (2 * Λ_eff ^ 2 + V_tot)) (by positivity) hcore.2.1 (fun ⟨θ, W⟩ hns => by
      obtain ⟨hOp_θ, _, _, hP, hVc⟩ := hBall θ W (lt_of_not_ge fun h => hns (Or.inl h)) (not_lt.mp fun h => hns (Or.inr (Or.inl h))) (not_lt.mp fun h => hns (Or.inr (Or.inr h)))
      exact avgB_mbStep_norm_le hN hB1 hBN hC (H_raw θ) W y hNc hη hOp_θ (mbV_le_tot hN hB1 hBN (H_raw θ) W y hNc hlam hP hVc))
  have hEH := stopped_mb_linear_drift hBN stop (fun p S => (step_hid p.1 p.2 S, mbStep η_out (H_raw p.1) p.2 y S)) (fun p => empH (H_raw p.1)) (θ_0, W_0) T δ_H hδH_nn hcore.2.1 (fun ⟨θ, W⟩ hns => by
    obtain ⟨_, hHid, _, _, _⟩ := hBall θ W (lt_of_not_ge fun h => hns (Or.inl h)) (not_lt.mp fun h => hns (Or.inr (Or.inl h))) (not_lt.mp fun h => hns (Or.inr (Or.inr h)))
    dsimp only [avgB]; have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hHid) (one_div_nonneg.mpr hFB_posR.le)
    rw [Finset.sum_const, nsmul_eq_mul] at hs; exact hs.trans_eq (by dsimp only [F_B, δ_H] at hFB_posR ⊢; field_simp [hFB_posR.ne']))
  have _ : 0 < δ_mb ∧ δ_mb < 1 := ⟨hδ_pos, hδ_lt⟩
  refine ⟨hcore.1, hdisp, hEH, fun hbud => probT_union_markov hFB_pos _ _ (fun ω => frobN ((x_T ω).2 - W_0)) (fun ω => frobN (empH (H_raw (x_T ω).1) - empH (H_raw θ_0)))
    B_disp B_out (δ_H * (loss (θ_0, W_0) / Δ_unfr)) B_H hcore.2.2 (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) hBout hBH hdisp hEH
    (fun ω hs hW hH => ⟨(not_not.mp hs).elim id fun h => h.elim (fun h1 => absurd h1 (not_lt.mpr hW)) (fun h2 => absurd h2 (not_lt.mpr hH)), hW, hH⟩)
    (by linarith only [hbud, show (δ_H * (loss (θ_0, W_0) / Δ_unfr)) / B_H = δ_H * loss (θ_0, W_0) / (B_H * Δ_unfr) by ring])⟩
end
end Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
