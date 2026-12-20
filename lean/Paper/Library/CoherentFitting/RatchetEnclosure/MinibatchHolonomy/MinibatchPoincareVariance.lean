module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.MinibatchPoincareVariance`

Rock 5a: True without-replacement mini-batch sampling (`1 ≤ B ≤ N`), valley-stratified zero
coherent imbalance, Poincaré variance damping, unconditional 1-step expected CE descent, and Law 4 conservation.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
  (frobInner frobInner_self frobInner_comm frobInner_mul_left frobSq_nonneg)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (empirical_ce_quad_descent_upper_0p10 baseResidual_normSq_le_two_div logitProb_sum_one)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (valleyFinset valleyCard valleyAvg valleyAvgProj sum_valley_sub_valleyAvg_eq_zero
   valleyIntra_row_sum_eq_zero within_valley_poincare_minibatch_bridge)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (frobSq_add_le_two frobSq_mul_le)
noncomputable section
set_option autoImplicit false

/-! ## Section 2 — Rock 5: True Without-Replacement Mini-Batch CE-SGD Ratchet Enclosure (`1 ≤ B ≤ N`) -/

/-- Without-replacement finite-population mini-batch sampling factor `(N - B) / (B (N - 1))`.
Strictly positive for `1 ≤ B < N` and identically `0` for full-batch `B = N`. -/
def minibatchSamplingFactor (N B : ℕ) : ℝ :=
  ((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))

lemma minibatchSamplingFactor_nonneg {N B : ℕ} (hN : 2 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N) :
    0 ≤ minibatchSamplingFactor N B := by
  unfold minibatchSamplingFactor
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hB1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
  have hBNR : (B : ℝ) ≤ (N : ℝ) := by exact_mod_cast hBN
  exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))

lemma minibatchSamplingFactor_pos {N B : ℕ} (hN : 2 ≤ N) (hB1 : 1 ≤ B) (hB_lt : B < N) :
    0 < minibatchSamplingFactor N B := by
  unfold minibatchSamplingFactor
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hB1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
  have hBNR : (B : ℝ) < (N : ℝ) := by exact_mod_cast hB_lt
  exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))

lemma minibatchSamplingFactor_self (N : ℕ) : minibatchSamplingFactor N N = 0 := by
  simp [minibatchSamplingFactor]

/-- Unscaled per-sample softmax cross-entropy residual `p_{s,c} - 1_{c = y_s}`. -/
def sampleCEResidual {N C : ℕ} (F : Matrix (Fin N) (Fin C) ℝ) (y : Fin N → Fin C)
    (s : Fin N) (c : Fin C) : ℝ :=
  logitProb (fun i c' => F i c') s c - if c = y s then (1 : ℝ) else 0

/-- Per-sample readout CE gradient matrix `h_s ⊗ (p_s - e_{y_s})`. -/
def sampleCEReadoutGrad {N C m : ℕ} (H_raw : Matrix (Fin N) (Fin m) ℝ)
    (W_out : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) (s : Fin N) :
    Matrix (Fin m) (Fin C) ℝ :=
  Matrix.of fun j c => H_raw s j * sampleCEResidual (H_raw * W_out) y s c

/-- Without-replacement mini-batch readout CE gradient `(1 / |S|) ∑_{s ∈ S} G_sample s`. -/
def minibatchCEReadoutGrad {N C m : ℕ} (S : Finset (Fin N)) (H_raw : Matrix (Fin N) (Fin m) ℝ)
    (W_out : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) :
    Matrix (Fin m) (Fin C) ℝ :=
  (1 / (S.card : ℝ)) • ∑ s ∈ S, sampleCEReadoutGrad H_raw W_out y s

/-- Full-batch readout CE gradient `(H_raw)ᵀ * R_raw`. -/
def fullbatchCEReadoutGrad {N C m : ℕ} (H_raw : Matrix (Fin N) (Fin m) ℝ)
    (W_out : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) :
    Matrix (Fin m) (Fin C) ℝ :=
  H_rawᵀ * Matrix.of fun i c =>
    baseResidual (logitProb (fun i' c' => (H_raw * W_out) i' c')) y i c

/-- Valley-coherent mean projection of the per-sample readout gradient `sampleCEReadoutGrad`. -/
def sampleCEReadoutGradCoh {N C m : ℕ} (H_raw : Matrix (Fin N) (Fin m) ℝ)
    (W_out : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) (s : Fin N) :
    Matrix (Fin m) (Fin C) ℝ :=
  Matrix.of fun j c => valleyAvgProj y (fun s' => sampleCEReadoutGrad H_raw W_out y s' j c) s

/-- Within-valley private component `G_sample - G_coh` of the per-sample readout gradient. -/
def sampleCEReadoutGradIntra {N C m : ℕ} (H_raw : Matrix (Fin N) (Fin m) ℝ)
    (W_out : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) (s : Fin N) :
    Matrix (Fin m) (Fin C) ℝ :=
  sampleCEReadoutGrad H_raw W_out y s - sampleCEReadoutGradCoh H_raw W_out y s

lemma fullbatchCEReadoutGrad_eq_avg {N C m : ℕ}
    (H_raw : Matrix (Fin N) (Fin m) ℝ) (W_out : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) :
    fullbatchCEReadoutGrad H_raw W_out y =
      (1 / (N : ℝ)) • ∑ s : Fin N, sampleCEReadoutGrad H_raw W_out y s := by
  ext j c
  simp only [fullbatchCEReadoutGrad, sampleCEReadoutGrad, sampleCEResidual, baseResidual,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

lemma minibatchCEReadoutGrad_univ_eq_fullbatch {N C m : ℕ}
    (H_raw : Matrix (Fin N) (Fin m) ℝ) (W_out : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C) :
    minibatchCEReadoutGrad (Finset.univ : Finset (Fin N)) H_raw W_out y =
      fullbatchCEReadoutGrad H_raw W_out y := by
  rw [fullbatchCEReadoutGrad_eq_avg]
  simp [minibatchCEReadoutGrad]

/-- Exact mini-batch perturbation split into within-valley private noise `ξ_intra(S)` and
inter-valley class-proportion sampling imbalance `ξ_coh(S)`. -/
lemma minibatchCEReadoutGrad_sub_fullbatch_decomp {N B C m : ℕ}
    (S : Finset (Fin N)) (hS_card : S.card = B)
    (H_raw : Matrix (Fin N) (Fin m) ℝ) (W_out : Matrix (Fin m) (Fin C) ℝ)
    (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c) :
    minibatchCEReadoutGrad S H_raw W_out y - fullbatchCEReadoutGrad H_raw W_out y =
      ((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra H_raw W_out y s) +
      (((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradCoh H_raw W_out y s) -
        ((1 / (N : ℝ)) • ∑ s : Fin N, sampleCEReadoutGradCoh H_raw W_out y s)) := by
  rw [fullbatchCEReadoutGrad_eq_avg]
  have hintra_sum_zero : ∑ s : Fin N, sampleCEReadoutGradIntra H_raw W_out y s = 0 := by
    ext j c
    simp only [Matrix.sum_apply, Matrix.zero_apply, sampleCEReadoutGradIntra,
      sampleCEReadoutGradCoh, Matrix.sub_apply, Matrix.of_apply]
    exact valleyIntra_row_sum_eq_zero y hNc (fun s => sampleCEReadoutGrad H_raw W_out y s j c)
  have hfull_eq : ∑ s : Fin N, sampleCEReadoutGrad H_raw W_out y s =
      ∑ s : Fin N, sampleCEReadoutGradCoh H_raw W_out y s := by
    have hsplit : ∀ s : Fin N, sampleCEReadoutGrad H_raw W_out y s =
        sampleCEReadoutGradIntra H_raw W_out y s + sampleCEReadoutGradCoh H_raw W_out y s := fun s => by
      simp [sampleCEReadoutGradIntra]
    simp_rw [hsplit, Finset.sum_add_distrib, hintra_sum_zero, zero_add]
  have hS_split : ∑ s ∈ S, sampleCEReadoutGrad H_raw W_out y s =
      (∑ s ∈ S, sampleCEReadoutGradIntra H_raw W_out y s) +
        (∑ s ∈ S, sampleCEReadoutGradCoh H_raw W_out y s) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by simp [sampleCEReadoutGradIntra]
  unfold minibatchCEReadoutGrad
  rw [hS_card, hS_split, hfull_eq, smul_add]
  abel

/-- **Valley-Stratified Zero Coherent Imbalance Identity**:
for any without-replacement mini-batch `S` matching the dataset valley class proportions
`|(S ∩ V_c)| / B = |V_c| / N`, the coherent inter-valley sampling imbalance vanishes identically. -/
lemma minibatch_stratified_coherent_imbalance_zero {N B C m : ℕ}
    (S : Finset (Fin N)) (H_raw : Matrix (Fin N) (Fin m) ℝ)
    (W_out : Matrix (Fin m) (Fin C) ℝ) (y : Fin N → Fin C)
    (hstrat : ∀ c : Fin C, ((S.filter fun s => y s = c).card : ℝ) / (B : ℝ) =
      (valleyCard y c : ℝ) / (N : ℝ)) :
    ((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradCoh H_raw W_out y s) -
      ((1 / (N : ℝ)) • ∑ s : Fin N, sampleCEReadoutGradCoh H_raw W_out y s) = 0 := by
  ext j c
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.zero_apply,
    sampleCEReadoutGradCoh, Matrix.of_apply, smul_eq_mul]
  let g : Fin N → ℝ := fun s => sampleCEReadoutGrad H_raw W_out y s j c
  have hS : (1 / (B : ℝ)) * ∑ s ∈ S, valleyAvgProj y g s =
      ∑ k : Fin C, (((S.filter fun s => y s = k).card : ℝ) / (B : ℝ)) * valleyAvg y g k := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (Fin C)))
      (g := y) (fun s _ => Finset.mem_univ _) (fun s => valleyAvgProj y g s)
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcon : ∑ s ∈ S.filter (fun s => y s = k), valleyAvgProj y g s =
        ((S.filter fun s => y s = k).card : ℝ) * valleyAvg y g k := by
      have hconst : ∑ s ∈ S.filter (fun s => y s = k), valleyAvgProj y g s =
          ∑ _s ∈ S.filter (fun s => y s = k), valleyAvg y g k :=
        Finset.sum_congr rfl fun s hs => by simp [valleyAvgProj, (Finset.mem_filter.mp hs).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hcon]; ring
  have hN : (1 / (N : ℝ)) * ∑ s : Fin N, valleyAvgProj y g s =
      ∑ k : Fin C, ((valleyCard y k : ℝ) / (N : ℝ)) * valleyAvg y g k := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
      (t := (Finset.univ : Finset (Fin C))) (g := y) (fun s _ => Finset.mem_univ _)
      (fun s => valleyAvgProj y g s)
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcon : ∑ s ∈ valleyFinset y k, valleyAvgProj y g s =
        (valleyCard y k : ℝ) * valleyAvg y g k := by
      have hconst : ∑ s ∈ valleyFinset y k, valleyAvgProj y g s =
          ∑ _s ∈ valleyFinset y k, valleyAvg y g k :=
        Finset.sum_congr rfl fun s hs => by simp [valleyAvgProj, (Finset.mem_filter.mp hs).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]; rfl
    change (1 / (N : ℝ)) * ∑ s ∈ valleyFinset y k, valleyAvgProj y g s = _
    rw [hcon]; ring
  change (1 / (B : ℝ)) * ∑ s ∈ S, valleyAvgProj y g s -
    (1 / (N : ℝ)) * ∑ s : Fin N, valleyAvgProj y g s = 0
  rw [hS, hN]
  have heq : ∑ k : Fin C, (((S.filter fun s => y s = k).card : ℝ) / (B : ℝ)) * valleyAvg y g k =
      ∑ k : Fin C, ((valleyCard y k : ℝ) / (N : ℝ)) * valleyAvg y g k :=
    Finset.sum_congr rfl fun k _ => by rw [hstrat k]
  linarith

/-- **Without-Replacement Mini-Batch Readout Unbiasedness, Poincaré Variance Bound & Good-Batch
Existence (`1 ≤ B ≤ N`)**:
invokes `within_valley_poincare_minibatch_bridge` (Lemma A.22(2)) directly in the proof term for
strict sub-batches `1 ≤ B < N` (and gives exact `0` variance at full-batch `B = N`), certifying:
1. exact unbiasedness across `F_B = (Finset.univ : Finset (Fin N)).powersetCard B`,
2. exact Poincaré within-valley variance bound `≤ minibatchSamplingFactor N B * (E_W / λ_tr)`,
3. finite-population existence of a Poincaré-typical mini-batch `S ∈ F_B` with variance
   `≤ minibatchSamplingFactor N B * (E_W / λ_tr)`, and finite Markov concentration
   `(1 - 1 / κ_mb^2) * |F_B| ≤ |Good(κ_mb)|` for every `κ_mb > 1`. -/
theorem minibatch_readout_poincare_variance_bound {N B C m : ℕ}
    (hN : 2 ≤ N) (hB1 : 1 ≤ B) (hBN : B ≤ N)
    (H_raw : Matrix (Fin N) (Fin m) ℝ) (W_out : Matrix (Fin m) (Fin C) ℝ)
    (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c)
    {lam_tr E_W : ℝ} (hlam : 0 < lam_tr)
    (hpoinc : lam_tr * ((1 / (N : ℝ)) *
      ∑ s : Fin N, frobSq (sampleCEReadoutGradIntra H_raw W_out y s)) ≤ E_W) :
    let F_B := (Finset.univ : Finset (Fin N)).powersetCard B
    let ξ_intra : Finset (Fin N) → Matrix (Fin m) (Fin C) ℝ :=
      fun S => (1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra H_raw W_out y s
    (∀ j : Fin m, ∀ c : Fin C,
      (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B, minibatchCEReadoutGrad S H_raw W_out y j c =
        fullbatchCEReadoutGrad H_raw W_out y j c) ∧
    (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B, frobSq (ξ_intra S) ≤
      minibatchSamplingFactor N B * (E_W / lam_tr) ∧
    (∃ S ∈ F_B, frobSq (ξ_intra S) ≤ minibatchSamplingFactor N B * (E_W / lam_tr)) ∧
    (∀ κ_mb : ℝ, 1 < κ_mb →
      (1 - 1 / κ_mb ^ 2) * (F_B.card : ℝ) ≤
        ((F_B.filter fun S =>
          frobSq (ξ_intra S) ≤ κ_mb ^ 2 * (minibatchSamplingFactor N B * (E_W / lam_tr))).card : ℝ)) := by
  intro F_B ξ_intra
  have hFB_pos : 0 < F_B.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hBN
  have hFB_posR : (0 : ℝ) < (F_B.card : ℝ) := by exact_mod_cast hFB_pos
  have hFB_ne : F_B.Nonempty := Finset.card_pos.mp hFB_pos
  have hmain : (∀ j : Fin m, ∀ c : Fin C,
      (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B, minibatchCEReadoutGrad S H_raw W_out y j c =
        fullbatchCEReadoutGrad H_raw W_out y j c) ∧
      (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B, frobSq (ξ_intra S) ≤
        minibatchSamplingFactor N B * (E_W / lam_tr) := by
    rcases lt_or_eq_of_le hBN with hB_lt | rfl
    · let e := finProdFinEquiv (m := m) (n := C)
      let D : Matrix (Fin (m * C)) (Fin N) ℝ :=
        Matrix.of fun idx s => sampleCEReadoutGrad H_raw W_out y s (e.symm idx).1 (e.symm idx).2
      have hpoinc_D : lam_tr * ((1 / (N : ℝ)) *
          ∑ s : Fin N, ∑ idx : Fin (m * C), (D idx s - valleyAvgProj y (D idx) s) ^ 2) ≤ E_W := by
        refine (Eq.le ?_).trans hpoinc
        congr 2
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold frobSq
        rw [← Fintype.sum_prod_type']
        refine (Finset.sum_congr rfl fun idx _ => ?_).trans
          (Equiv.sum_comp e.symm (fun p : Fin m × Fin C =>
            (sampleCEReadoutGradIntra H_raw W_out y s p.1 p.2) ^ 2))
        rfl
      have hbr := (within_valley_poincare_minibatch_bridge hN y hNc D hlam hpoinc_D).2.2.2 hB1 hB_lt
      dsimp only at hbr
      refine ⟨fun j c => ?_, ?_⟩
      · have h1 := hbr.1 (e (j, c))
        have hLHS : ∑ S ∈ F_B, minibatchCEReadoutGrad S H_raw W_out y j c =
            ∑ S ∈ F_B, ((1 / (B : ℝ)) * ∑ s ∈ S, D (e (j, c)) s) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hcard : S.card = B := (Finset.mem_powersetCard.mp hS).2
          simp only [minibatchCEReadoutGrad, hcard, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
            D, Matrix.of_apply, Equiv.symm_apply_apply]
        have hRHS : fullbatchCEReadoutGrad H_raw W_out y j c =
            (1 / (N : ℝ)) * ∑ s : Fin N, D (e (j, c)) s := by
          rw [fullbatchCEReadoutGrad_eq_avg]
          simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, D, Matrix.of_apply,
            Equiv.symm_apply_apply]
        rw [hLHS, hRHS]; exact h1
      · have hLHS_eq : ∑ S ∈ F_B, frobSq (ξ_intra S) =
            ∑ S ∈ F_B, ∑ idx : Fin (m * C),
              ((1 / (B : ℝ)) * ∑ s ∈ S, (D idx s - valleyAvgProj y (D idx) s)) ^ 2 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          unfold frobSq
          rw [← Fintype.sum_prod_type']
          refine (Equiv.sum_comp e.symm (fun p : Fin m × Fin C =>
            (ξ_intra S p.1 p.2) ^ 2)).symm.trans ?_
          refine Finset.sum_congr rfl fun idx _ => ?_
          simp only [ξ_intra, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
            sampleCEReadoutGradIntra, sampleCEReadoutGradCoh, Matrix.sub_apply, Matrix.of_apply]
          rfl
        rw [hLHS_eq]
        exact hbr.2
    · have hFB_eq : F_B = {Finset.univ} := by
        ext S
        dsimp only [F_B]
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hcard => Finset.eq_univ_of_card S (by simpa using hcard),
          fun hEq => by subst hEq; simp⟩
      have hintra_zero : ξ_intra Finset.univ = 0 := by
        ext j c
        simp only [ξ_intra, Matrix.smul_apply, Matrix.sum_apply, Matrix.zero_apply, smul_eq_mul,
          sampleCEReadoutGradIntra, sampleCEReadoutGradCoh, Matrix.sub_apply, Matrix.of_apply]
        rw [valleyIntra_row_sum_eq_zero y hNc (fun s => sampleCEReadoutGrad H_raw W_out y s j c),
          mul_zero]
      refine ⟨fun j c => ?_, ?_⟩
      · rw [hFB_eq]
        simp [minibatchCEReadoutGrad_univ_eq_fullbatch]
      · rw [hFB_eq, minibatchSamplingFactor_self, zero_mul]
        simp [hintra_zero, frobSq]
  refine ⟨hmain.1, hmain.2, ?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hlt : ∑ S ∈ F_B, minibatchSamplingFactor N B * (E_W / lam_tr) <
        ∑ S ∈ F_B, frobSq (ξ_intra S) :=
      Finset.sum_lt_sum_of_nonempty hFB_ne hno
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt (one_div_pos.mpr hFB_posR)
    have hcancel : (1 / (F_B.card : ℝ)) * ((F_B.card : ℝ) * (minibatchSamplingFactor N B * (E_W / lam_tr))) =
        minibatchSamplingFactor N B * (E_W / lam_tr) := by
      field_simp [hFB_posR.ne']
    linarith [hmain.2]
  · intro κ_mb hκ
    set V_bar : ℝ := minibatchSamplingFactor N B * (E_W / lam_tr)
    have hV_nn : 0 ≤ V_bar :=
      (mul_nonneg (one_div_nonneg.mpr hFB_posR.le)
        (Finset.sum_nonneg fun S _ => frobSq_nonneg (ξ_intra S))).trans hmain.2
    let Good := F_B.filter fun S => frobSq (ξ_intra S) ≤ κ_mb ^ 2 * V_bar
    let Bad := F_B.filter fun S => ¬ (frobSq (ξ_intra S) ≤ κ_mb ^ 2 * V_bar)
    have hcard_nat : Good.card + Bad.card = F_B.card :=
      Finset.card_filter_add_card_filter_not (s := F_B)
        (fun S => frobSq (ξ_intra S) ≤ κ_mb ^ 2 * V_bar)
    have hcard_sum : (Good.card : ℝ) + (Bad.card : ℝ) = (F_B.card : ℝ) := by
      exact_mod_cast hcard_nat
    have hbad_bound : (Bad.card : ℝ) * (κ_mb ^ 2 * V_bar) ≤ ∑ S ∈ F_B, frobSq (ξ_intra S) := by
      calc (Bad.card : ℝ) * (κ_mb ^ 2 * V_bar)
          = ∑ _S ∈ Bad, (κ_mb ^ 2 * V_bar) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ S ∈ Bad, frobSq (ξ_intra S) := Finset.sum_le_sum fun S hS =>
            le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hS).2)
        _ ≤ ∑ S ∈ F_B, frobSq (ξ_intra S) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun S _ _ => frobSq_nonneg _
    have hsum_le : ∑ S ∈ F_B, frobSq (ξ_intra S) ≤ (F_B.card : ℝ) * V_bar := by
      have h := mul_le_mul_of_nonneg_left hmain.2 hFB_posR.le
      have hcancel : (F_B.card : ℝ) * ((1 / (F_B.card : ℝ)) * ∑ S ∈ F_B, frobSq (ξ_intra S)) =
          ∑ S ∈ F_B, frobSq (ξ_intra S) := by field_simp [hFB_posR.ne']
      linarith
    have hκ2_pos : 0 < κ_mb ^ 2 := sq_pos_of_pos (by linarith)
    rcases eq_or_lt_of_le hV_nn with hV0 | hV_pos
    · have hbad0 : Bad.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS
        push Not
        have hzero_sum : ∑ S' ∈ F_B, frobSq (ξ_intra S') = 0 :=
          le_antisymm (by rw [← hV0, mul_zero] at hsum_le; exact hsum_le)
            (Finset.sum_nonneg fun S' _ => frobSq_nonneg _)
        have hS0 : frobSq (ξ_intra S) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun S' _ => frobSq_nonneg _).mp hzero_sum S hS
        rw [hS0, ← hV0, mul_zero]
      have hgood_eq : (Good.card : ℝ) = (F_B.card : ℝ) := by
        rw [hbad0, Nat.cast_zero, add_zero] at hcard_sum; exact hcard_sum
      have hle1 : 1 - 1 / κ_mb ^ 2 ≤ 1 := by
        have : 0 < 1 / κ_mb ^ 2 := one_div_pos.mpr hκ2_pos
        linarith
      rw [hgood_eq]
      exact (mul_le_mul_of_nonneg_right hle1 hFB_posR.le).trans_eq (one_mul _)
    · have hbad_le : (Bad.card : ℝ) ≤ (1 / κ_mb ^ 2) * (F_B.card : ℝ) := by
        have h1 : (Bad.card : ℝ) * κ_mb ^ 2 ≤ (F_B.card : ℝ) :=
          le_of_mul_le_mul_right (by linarith : ((Bad.card : ℝ) * κ_mb ^ 2) * V_bar ≤ (F_B.card : ℝ) * V_bar) hV_pos
        calc (Bad.card : ℝ) = ((Bad.card : ℝ) * κ_mb ^ 2) * (1 / κ_mb ^ 2) := by
              field_simp [hκ2_pos.ne']
          _ ≤ (F_B.card : ℝ) * (1 / κ_mb ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (1 / κ_mb ^ 2) * (F_B.card : ℝ) := by ring
      linarith


end
end Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
