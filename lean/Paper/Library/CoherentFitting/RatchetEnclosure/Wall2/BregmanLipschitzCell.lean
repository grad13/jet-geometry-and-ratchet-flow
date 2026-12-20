module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.ScaleInvariantSNR

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.BregmanLipschitzCell`

Stage 2a `(M1)+(M2)` effective-Lipschitz & Bregman intra-cell enclosures (`x_rep`, `cellMeanVec`,
ResNet skip, dense MLP, and `L²(π_X)` intra-cell variance relaxation).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (gram pairing quadForm gram_isHermitian quadForm_gram_eq_sum_sq quadForm_gram_nonneg)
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

/-! ## Section 2 — (Stage 2a) General `(M1)+(M2)` Effective Lipschitz & Bregman Intra-Cell Enclosure -/

/-- General `(M1) + (M2)` multi-stage redundant affine + skip hidden evaluation across arbitrary
heterogeneous widths `m : ℕ → ℕ` and arbitrary linear stage operators `A_lay ℓ` (`S_skip ℓ` skip),
covering dense MLPs (`α_skip = 0`), CNN conv/Toeplitz operators, attention projections, and ResNets. -/
def skipStageHiddenEval (W : OrderKJetMotherWavelet) {m : ℕ → ℕ} (α_skip : ℕ → ℝ)
    (S_skip A_lay : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) (x : Fin (m 0) → ℝ) : ∀ ℓ : ℕ, Fin (m ℓ) → ℝ
  | 0 => x
  | ℓ + 1 =>
      let h := skipStageHiddenEval W α_skip S_skip A_lay b_lay x ℓ
      fun i => α_skip ℓ * (S_skip ℓ *ᵥ h) i + W.σ ((A_lay ℓ *ᵥ h) i + b_lay ℓ i)

/-- General `(M1) + (M2)` multi-stage affine + skip network readout `W_out *ᵥ h_L(x) + b_out`. -/
def skipStageNetworkEval (W : OrderKJetMotherWavelet) {m : ℕ → ℕ} {C : ℕ} (L : ℕ)
    (α_skip : ℕ → ℝ) (S_skip A_lay : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (W_out : Matrix (Fin C) (Fin (m L)) ℝ) (b_out : Fin C → ℝ) (x : Fin (m 0) → ℝ) : Fin C → ℝ :=
  fun c => (W_out *ᵥ skipStageHiddenEval W α_skip S_skip A_lay b_lay x L) c + b_out c

/-- Plain `(M1) + (M2)` multi-stage affine hidden evaluation (`α_skip = 0`, `ZERO P_⊥`): covers
dense MLPs, CNN Toeplitz/conv maps, and attention linear projections. -/
def stageHiddenEval (W : OrderKJetMotherWavelet) {m : ℕ → ℕ}
    (A_lay : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) (x : Fin (m 0) → ℝ) : ∀ ℓ : ℕ, Fin (m ℓ) → ℝ
  | 0 => x
  | ℓ + 1 => fun i => W.σ ((A_lay ℓ *ᵥ stageHiddenEval W A_lay b_lay x ℓ) i + b_lay ℓ i)

/-- Plain `(M1) + (M2)` multi-stage affine network readout `W_out *ᵥ h_L(x) + b_out`. -/
def stageNetworkEval (W : OrderKJetMotherWavelet) {m : ℕ → ℕ} {C : ℕ} (L : ℕ)
    (A_lay : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (W_out : Matrix (Fin C) (Fin (m L)) ℝ) (b_out : Fin C → ℝ) (x : Fin (m 0) → ℝ) : Fin C → ℝ :=
  fun c => (W_out *ᵥ stageHiddenEval W A_lay b_lay x L) c + b_out c

/-- Dense-MLP specializations (`bareHiddenEval`, `bareMLPEval`) of `stageHiddenEval` / `stageNetworkEval`. -/
abbrev bareHiddenEval := @stageHiddenEval
abbrev bareMLPEval := @stageNetworkEval

lemma skipStageHiddenEval_zero_skip (W : OrderKJetMotherWavelet) {m : ℕ → ℕ}
    (S_skip A_lay : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) (x : Fin (m 0) → ℝ) (ℓ : ℕ) :
    skipStageHiddenEval W (fun _ => 0) S_skip A_lay b_lay x ℓ = stageHiddenEval W A_lay b_lay x ℓ := by
  induction ℓ with | zero => rfl | succ ℓ ih => ext i; simp [skipStageHiddenEval, stageHiddenEval, ih]

private lemma stage_lipschitz_step (W : OrderKJetMotherWavelet) {m₁ m₂ : ℕ}
    (α : ℝ) (S M : Matrix (Fin m₂) (Fin m₁) ℝ) (b : Fin m₂ → ℝ) {S_op B : ℝ}
    (hS : ∀ u : Fin m₁ → ℝ, vecNorm (S *ᵥ u) ≤ S_op * vecNorm u)
    (hM : ∀ u : Fin m₁ → ℝ, vecNorm (M *ᵥ u) ≤ B * vecNorm u) (h₁ h₂ : Fin m₁ → ℝ) :
    vecNorm ((fun i => α * (S *ᵥ h₁) i + W.σ ((M *ᵥ h₁) i + b i)) -
        (fun i => α * (S *ᵥ h₂) i + W.σ ((M *ᵥ h₂) i + b i))) ≤
      (|α| * S_op + W.L_σ * B) * vecNorm (h₁ - h₂) := by
  have hact_sq : vecNormSq ((fun i => W.σ ((M *ᵥ h₁) i + b i)) - (fun i => W.σ ((M *ᵥ h₂) i + b i))) ≤
      W.L_σ ^ 2 * vecNormSq (M *ᵥ (h₁ - h₂)) := by
    unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    have hl := W.hσ_lip ((M *ᵥ h₁) i + b i) ((M *ᵥ h₂) i + b i)
    rw [show ((M *ᵥ h₁) i + b i) - ((M *ᵥ h₂) i + b i) = (M *ᵥ (h₁ - h₂)) i by
      rw [Matrix.mulVec_sub, Pi.sub_apply]; ring] at hl
    have hp := pow_le_pow_left₀ (abs_nonneg _) hl 2; rwa [sq_abs, mul_pow, sq_abs] at hp
  have hact : vecNorm ((fun i => W.σ ((M *ᵥ h₁) i + b i)) - (fun i => W.σ ((M *ᵥ h₂) i + b i))) ≤
      W.L_σ * B * vecNorm (h₁ - h₂) :=
    ((Real.sqrt_le_sqrt hact_sq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq W.hL_pos.le]; rfl)).trans
      ((mul_le_mul_of_nonneg_left (hM (h₁ - h₂)) W.hL_pos.le).trans_eq (by ring))
  have hskip : vecNorm (α • (S *ᵥ (h₁ - h₂))) ≤ |α| * S_op * vecNorm (h₁ - h₂) := by
    have hsq : vecNormSq (α • (S *ᵥ (h₁ - h₂))) = α ^ 2 * vecNormSq (S *ᵥ (h₁ - h₂)) := by
      unfold vecNormSq; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    have hn : vecNorm (α • (S *ᵥ (h₁ - h₂))) = |α| * vecNorm (S *ᵥ (h₁ - h₂)) := by
      unfold vecNorm; rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rw [hn]; exact (mul_le_mul_of_nonneg_left (hS (h₁ - h₂)) (abs_nonneg α)).trans_eq (by ring)
  have hsplit : (fun i => α * (S *ᵥ h₁) i + W.σ ((M *ᵥ h₁) i + b i)) -
      (fun i => α * (S *ᵥ h₂) i + W.σ ((M *ᵥ h₂) i + b i)) =
      α • (S *ᵥ (h₁ - h₂)) + ((fun i => W.σ ((M *ᵥ h₁) i + b i)) - (fun i => W.σ ((M *ᵥ h₂) i + b i))) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub]; ring
  rw [hsplit]; exact (vecNorm_add_le _ _).trans ((add_le_add hskip hact).trans_eq (by ring))

/-- `(N, m)`-independent effective Lipschitz constant for general `(M1) + (M2)` multi-stage affine +
skip networks under time-indexed trajectory displacement budgets `(B_Δ, B_Δ_out)`. -/
lemma skipStageNetwork_lipschitz_of_op (W : OrderKJetMotherWavelet) {m : ℕ → ℕ} {C : ℕ} (L τ : ℕ)
    (α_skip : ℕ → ℝ) (S_skip : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (A_lay : ∀ ℓ : ℕ, ℕ → Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ) (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (W_out : ℕ → Matrix (Fin C) (Fin (m L)) ℝ) (b_out : Fin C → ℝ)
    {S_op G_0 B_Δ : ℕ → ℝ} {G_out0 B_Δ_out : ℝ}
    (hSop : ∀ ℓ, ℓ < L → 0 ≤ S_op ℓ) (hG0 : ∀ ℓ, ℓ < L → 0 ≤ G_0 ℓ) (hBΔ : ∀ ℓ, ℓ < L → 0 ≤ B_Δ ℓ)
    (hGout0 : 0 ≤ G_out0) (hBΔout : 0 ≤ B_Δ_out)
    (hS_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (S_skip ℓ *ᵥ u) ≤ S_op ℓ * vecNorm u)
    (hW0_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_lay ℓ 0 *ᵥ u) ≤ G_0 ℓ * vecNorm u)
    (hΔ_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm ((A_lay ℓ τ - A_lay ℓ 0) *ᵥ u) ≤ B_Δ ℓ * vecNorm u)
    (hWout0_op : ∀ u : Fin (m L) → ℝ, vecNorm (W_out 0 *ᵥ u) ≤ G_out0 * vecNorm u)
    (hΔout_op : ∀ u : Fin (m L) → ℝ, vecNorm ((W_out τ - W_out 0) *ᵥ u) ≤ B_Δ_out * vecNorm u)
    (x₁ x₂ : Fin (m 0) → ℝ) :
    let L_eff : ℝ := (G_out0 + B_Δ_out) * ∏ ℓ ∈ Finset.range L, (|α_skip ℓ| * S_op ℓ + W.L_σ * (G_0 ℓ + B_Δ ℓ))
    vecNorm (skipStageNetworkEval W L α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out x₁ -
        skipStageNetworkEval W L α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out x₂) ≤
      L_eff * vecNorm (x₁ - x₂) := by
  intro L_eff
  have hhid : ∀ K, K ≤ L →
      vecNorm (skipStageHiddenEval W α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay x₁ K -
          skipStageHiddenEval W α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay x₂ K) ≤
        (∏ ℓ ∈ Finset.range K, (|α_skip ℓ| * S_op ℓ + W.L_σ * (G_0 ℓ + B_Δ ℓ))) * vecNorm (x₁ - x₂) := by
    intro K; induction K with
    | zero => intro _; simp [skipStageHiddenEval]
    | succ K ih =>
      intro hKL; have hK : K < L := Nat.lt_of_succ_le hKL
      have hAK : ∀ u : Fin (m K) → ℝ, vecNorm (A_lay K τ *ᵥ u) ≤ (G_0 K + B_Δ K) * vecNorm u := fun u => by
        rw [show A_lay K τ *ᵥ u = A_lay K 0 *ᵥ u + (A_lay K τ - A_lay K 0) *ᵥ u by rw [← Matrix.add_mulVec, add_sub_cancel]]
        linarith [vecNorm_add_le (A_lay K 0 *ᵥ u) ((A_lay K τ - A_lay K 0) *ᵥ u), hW0_op K hK u, hΔ_op K hK u]
      have hstep := stage_lipschitz_step W (α_skip K) (S_skip K) (A_lay K τ) (b_lay K) (hS_op K hK) hAK
        (skipStageHiddenEval W α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay x₁ K)
        (skipStageHiddenEval W α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay x₂ K)
      have hfac_nn : 0 ≤ |α_skip K| * S_op K + W.L_σ * (G_0 K + B_Δ K) :=
        add_nonneg (mul_nonneg (abs_nonneg _) (hSop K hK)) (mul_nonneg W.hL_pos.le (add_nonneg (hG0 K hK) (hBΔ K hK)))
      calc vecNorm (skipStageHiddenEval W α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay x₁ (K + 1) -
              skipStageHiddenEval W α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay x₂ (K + 1))
          ≤ (|α_skip K| * S_op K + W.L_σ * (G_0 K + B_Δ K)) *
              vecNorm (skipStageHiddenEval W α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay x₁ K -
                skipStageHiddenEval W α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay x₂ K) := hstep
        _ ≤ (|α_skip K| * S_op K + W.L_σ * (G_0 K + B_Δ K)) *
              ((∏ ℓ ∈ Finset.range K, (|α_skip ℓ| * S_op ℓ + W.L_σ * (G_0 ℓ + B_Δ ℓ))) * vecNorm (x₁ - x₂)) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hK)) hfac_nn
        _ = (∏ ℓ ∈ Finset.range (K + 1), (|α_skip ℓ| * S_op ℓ + W.L_σ * (G_0 ℓ + B_Δ ℓ))) * vecNorm (x₁ - x₂) := by
            rw [Finset.prod_range_succ]; ring
  have hWout : ∀ u : Fin (m L) → ℝ, vecNorm (W_out τ *ᵥ u) ≤ (G_out0 + B_Δ_out) * vecNorm u := fun u => by
    rw [show W_out τ *ᵥ u = W_out 0 *ᵥ u + (W_out τ - W_out 0) *ᵥ u by rw [← Matrix.add_mulVec, add_sub_cancel]]
    linarith [vecNorm_add_le (W_out 0 *ᵥ u) ((W_out τ - W_out 0) *ᵥ u), hWout0_op u, hΔout_op u]
  have hout_eq : skipStageNetworkEval W L α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out x₁ -
      skipStageNetworkEval W L α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out x₂ =
      W_out τ *ᵥ (skipStageHiddenEval W α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay x₁ L -
        skipStageHiddenEval W α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay x₂ L) := by
    ext c; simp only [skipStageNetworkEval, Pi.sub_apply, Matrix.mulVec_sub]; ring
  rw [hout_eq]
  exact (hWout _).trans ((mul_le_mul_of_nonneg_left (hhid L le_rfl) (add_nonneg hGout0 hBΔout)).trans_eq
    (by dsimp [L_eff]; ring))

/-- Finite-step GD Frobenius displacement ceiling (`0` division by `η`, cf. `p4_frob_disp_le`). -/
lemma gd_frob_disp_le {d₁ d₂ : ℕ} (M g : ℕ → Matrix (Fin d₁) (Fin d₂) ℝ) {η B : ℝ} (hη : 0 ≤ η) (τ : ℕ)
    (hstep : ∀ t, t < τ → M (t + 1) = M t - η • g t) (hsum : ∑ t ∈ Finset.range τ, η * frobSq (g t) ≤ B) :
    Real.sqrt (frobSq (M τ - M 0)) ≤ Real.sqrt (η * (τ : ℝ) * B) := by
  have htel : ∀ s, s ≤ τ → ∀ i j, M s i j - M 0 i j = -η * ∑ t ∈ Finset.range s, g t i j := by
    intro s; induction s with | zero => intro _ i j; simp | succ s ih =>
      intro hs i j; have hlt : s < τ := Nat.lt_of_succ_le hs
      have hentry := congrFun (congrFun (hstep s hlt) i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hentry
      rw [hentry, Finset.sum_range_succ, show M s i j - η * g s i j - M 0 i j = (M s i j - M 0 i j) - η * g s i j by ring, ih (Nat.le_of_lt hlt) i j]; ring
  have hpt : ∀ i j, (M τ i j - M 0 i j) ^ 2 ≤ (η ^ 2 * (τ : ℝ)) * ∑ t ∈ Finset.range τ, (g t i j) ^ 2 := fun i j => by
    have hcs : (∑ t ∈ Finset.range τ, g t i j) ^ 2 ≤ (τ : ℝ) * ∑ t ∈ Finset.range τ, (g t i j) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range τ) (fun _ => (1 : ℝ)) (fun t => g t i j)
    rw [htel τ le_rfl i j, mul_pow, neg_sq, mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg η)
  have hswap : (∑ i : Fin d₁, ∑ j : Fin d₂, ∑ t ∈ Finset.range τ, (g t i j) ^ 2) = ∑ t ∈ Finset.range τ, frobSq (g t) :=
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  have h1 : frobSq (M τ - M 0) ≤ (η * (τ : ℝ)) * ∑ t ∈ Finset.range τ, η * frobSq (g t) := by
    calc frobSq (M τ - M 0)
        ≤ ∑ i : Fin d₁, ∑ j : Fin d₂, (η ^ 2 * (τ : ℝ)) * ∑ t ∈ Finset.range τ, (g t i j) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
      _ = (η ^ 2 * (τ : ℝ)) * ∑ t ∈ Finset.range τ, frobSq (g t) := by simp only [← Finset.mul_sum]; rw [hswap]
      _ = (η * (τ : ℝ)) * ∑ t ∈ Finset.range τ, η * frobSq (g t) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  exact Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg hη (Nat.cast_nonneg τ))))

private lemma sqrt_frob_to_sq {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ) {B : ℝ}
    (h : Real.sqrt (frobSq M) ≤ B) : frobSq M ≤ B ^ 2 := by
  rw [← Real.sq_sqrt (frobSq_nonneg M)]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2


private lemma bregman_disp_op_bounds {m : ℕ → ℕ} {C : ℕ} (L τ : ℕ)
    (A_lay g_lay : ∀ ℓ : ℕ, ℕ → Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (W_out g_out : ℕ → Matrix (Fin C) (Fin (m L)) ℝ) {η B_loss : ℝ} (hη : 0 ≤ η)
    (hstep_lay : ∀ ℓ, ℓ < L → ∀ t, t < τ → A_lay ℓ (t + 1) = A_lay ℓ t - η • g_lay ℓ t)
    (hstep_out : ∀ t, t < τ → W_out (t + 1) = W_out t - η • g_out t)
    (hbregman : ∑ t ∈ Finset.range τ, η * (frobSq (g_out t) + ∑ ℓ ∈ Finset.range L, frobSq (g_lay ℓ t)) ≤ B_loss) :
    let B_disp := Real.sqrt (η * (τ : ℝ) * B_loss)
    (∀ ℓ, ℓ < L → Real.sqrt (frobSq (A_lay ℓ τ - A_lay ℓ 0)) ≤ B_disp) ∧
    Real.sqrt (frobSq (W_out τ - W_out 0)) ≤ B_disp ∧
    (∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm ((A_lay ℓ τ - A_lay ℓ 0) *ᵥ u) ≤ B_disp * vecNorm u) ∧
    (∀ u : Fin (m L) → ℝ, vecNorm ((W_out τ - W_out 0) *ᵥ u) ≤ B_disp * vecNorm u) := by
  have hsum_out : ∑ t ∈ Finset.range τ, η * frobSq (g_out t) ≤ B_loss := (Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Finset.sum_nonneg fun ℓ _ => frobSq_nonneg (g_lay ℓ t))) hη).trans hbregman
  have hsum_lay : ∀ ℓ, ℓ < L → ∑ t ∈ Finset.range τ, η * frobSq (g_lay ℓ t) ≤ B_loss := fun ℓ hℓ => (Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun ℓ' _ => frobSq_nonneg (g_lay ℓ' t)) (Finset.mem_range.mpr hℓ)).trans
      (le_add_of_nonneg_left (frobSq_nonneg (g_out t)))) hη).trans hbregman
  have hdisp_out := gd_frob_disp_le W_out g_out hη τ hstep_out hsum_out
  have hdisp_lay : ∀ ℓ, ℓ < L → Real.sqrt (frobSq (A_lay ℓ τ - A_lay ℓ 0)) ≤ Real.sqrt (η * (τ : ℝ) * B_loss) :=
    fun ℓ hℓ => gd_frob_disp_le (A_lay ℓ) (g_lay ℓ) hη τ (hstep_lay ℓ hℓ) (hsum_lay ℓ hℓ)
  have hnn : 0 ≤ Real.sqrt (η * (τ : ℝ) * B_loss) := Real.sqrt_nonneg _
  exact ⟨hdisp_lay, hdisp_out,
    fun ℓ hℓ u => opNorm_le_of_frobSq_le _ hnn (sqrt_frob_to_sq _ (hdisp_lay ℓ hℓ)) u,
    fun u => opNorm_le_of_frobSq_le _ hnn (sqrt_frob_to_sq _ hdisp_out) u⟩

/-- Generic `(B_Δ, B_Δ_out)` intra-cell & unseen test-risk helper for any `(M1)+(M2)` multi-stage
affine trajectory `(A_lay, W_out)` at `τ` (`x_rep` and `cellMeanVec`; admits `√(η τ B_loss)` or `ℓ₁`). -/
theorem effective_lipschitz_intra_cell_enclosure_of_budget
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell]
    {m : ℕ → ℕ} {C : ℕ} (L τ : ℕ) (W : OrderKJetMotherWavelet)
    (cellOf : X → A_cell) (π_X : X → ℝ) (feat : X → Fin (m 0) → ℝ)
    (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1)
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a)
    {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N') (ω : Fin N → X)
    (A_lay : ∀ ℓ : ℕ, ℕ → Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ) (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (W_out : ℕ → Matrix (Fin C) (Fin (m L)) ℝ) (b_out : Fin C → ℝ)
    {G_0 B_Δ : ℕ → ℝ} {G_out0 B_Δ_out δ_cell : ℝ}
    (hG0 : ∀ ℓ, ℓ < L → 0 ≤ G_0 ℓ) (hBΔ : ∀ ℓ, ℓ < L → 0 ≤ B_Δ ℓ) (hGout0 : 0 ≤ G_out0) (hBΔout : 0 ≤ B_Δ_out)
    (hW0_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_lay ℓ 0 *ᵥ u) ≤ G_0 ℓ * vecNorm u)
    (hΔ_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm ((A_lay ℓ τ - A_lay ℓ 0) *ᵥ u) ≤ B_Δ ℓ * vecNorm u)
    (hWout0_op : ∀ u : Fin (m L) → ℝ, vecNorm (W_out 0 *ᵥ u) ≤ G_out0 * vecNorm u)
    (hΔout_op : ∀ u : Fin (m L) → ℝ, vecNorm ((W_out τ - W_out 0) *ᵥ u) ≤ B_Δ_out * vecNorm u)
    (K : A_cell → A_cell → ℝ) (y_val : Fin C) {κ_pop K_max lam_pop γ_tr γ_test Δ_cell : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hΔ : 0 < Δ_cell) (hγ : γ_test + Δ_cell < γ_tr)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellDist cellOf π_X a * K a b) :
    let L_eff : ℝ := (G_out0 + B_Δ_out) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_0 ℓ + B_Δ ℓ))
    let f : X → Fin C → ℝ := fun x => stageNetworkEval W L (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out (feat x)
    let μ_cell := empMeasure (cellOf ∘ ω)
    (∀ x x' : X, vecNorm (f x - f x') ≤ L_eff * vecNorm (feat x - feat x')) ∧
    (∀ (x_rep : A_cell → X), (∀ x : X, vecNorm (feat x - feat (x_rep (cellOf x))) ≤ δ_cell) →
      let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a)
      let E_intra := ∑ x : X, π_X x * vecSq (fun c => f x c - f_bar (cellOf x) c)
      let R_lip := (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
          ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) +
        (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell ^ 2)
      E_intra ≤ L_eff ^ 2 * δ_cell ^ 2 ∧
      ((let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
        lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
          kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar) →
       (let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, μ_cell a * f_bar a c
        HasClassMargin f_mean_μ y_val γ_tr) →
       ∑ x : X, π_X x * marginErrInd (f x) y_val γ_test ≤ R_lip ∧
       ∑ ω' : Fin N' → X, prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (f x') y_val γ_test) ≤ R_lip)) ∧
    ((∀ x x' : X, cellOf x = cellOf x' → vecNorm (feat x - feat x') ≤ δ_cell) →
      let f_bar : A_cell → Fin C → ℝ := cellMeanVec cellOf π_X f
      let E_intra := ∑ x : X, π_X x * vecSq (fun c => f x c - f_bar (cellOf x) c)
      let R_lip := (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
          ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) +
        (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell ^ 2)
      E_intra ≤ L_eff ^ 2 * δ_cell ^ 2 ∧
      ((let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
        lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
          kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar) →
       (let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, μ_cell a * f_bar a c
        HasClassMargin f_mean_μ y_val γ_tr) →
       ∑ x : X, π_X x * marginErrInd (f x) y_val γ_test ≤ R_lip ∧
       ∑ ω' : Fin N' → X,
         prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (f x') y_val γ_test) ≤ R_lip)) := by
  intro L_eff f μ_cell
  have hLeff_nn : 0 ≤ L_eff :=
    mul_nonneg (add_nonneg hGout0 hBΔout)
      (Finset.prod_nonneg fun ℓ hℓ =>
        mul_nonneg W.hL_pos.le (add_nonneg (hG0 ℓ (Finset.mem_range.mp hℓ)) (hBΔ ℓ (Finset.mem_range.mp hℓ))))
  have hlip : ∀ x x' : X, vecNorm (f x - f x') ≤ L_eff * vecNorm (feat x - feat x') := fun x x' => by
    have h := skipStageNetwork_lipschitz_of_op W L τ (fun _ => 0) (fun _ => 0) A_lay b_lay W_out b_out
      (S_op := fun _ => 0) (fun _ _ => le_rfl) hG0 hBΔ hGout0 hBΔout
      (fun _ _ u => by simp [vecNorm, vecNormSq]) hW0_op hΔ_op hWout0_op hΔout_op (feat x) (feat x')
    have heq : ∀ z, skipStageNetworkEval W L (fun _ => 0) (fun _ => 0) (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out z =
        stageNetworkEval W L (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out z := fun z => by
      ext c; simp [skipStageNetworkEval, stageNetworkEval, skipStageHiddenEval_zero_skip]
    simpa [f, L_eff, heq] using h
  have hsq_pair : ∀ x x' : X, vecNorm (feat x - feat x') ≤ δ_cell → vecNormSq (f x - f x') ≤ L_eff ^ 2 * δ_cell ^ 2 :=
    fun x x' hdx => by
      rw [← sq_vecNorm (f x - f x'), ← mul_pow]
      exact pow_le_pow_left₀ (vecNorm_nonneg _) ((hlip x x').trans (mul_le_mul_of_nonneg_left hdx hLeff_nn)) 2
  refine ⟨hlip, ?_, ?_⟩
  · intro x_rep hrep f_bar E_intra R_lip
    have hE : E_intra ≤ L_eff ^ 2 * δ_cell ^ 2 :=
      intraCellEnergy_le_of_rep_bound cellOf π_X hπX_nn hπX_sum f x_rep (fun x => hsq_pair x (x_rep (cellOf x)) (hrep x))
    exact ⟨hE, fun hP hM => end_to_end_l2_of_intra_bound cellOf π_X hπX_nn hπX_sum hπ_cell_pos hN hN' ω f f_bar K y_val hK_nn hKmax_nn hK_max hκ hlam hΔ hγ hgood hcov_pop hP hM hE⟩
  · intro hdiam f_bar E_intra R_lip
    have hE : E_intra ≤ L_eff ^ 2 * δ_cell ^ 2 := (intraCellEnergy_le_of_cellMean_bound cellOf π_X hπX_nn hπX_sum hπ_cell_pos f (fun x x' hcell => hsq_pair x x' (hdiam x x' hcell))).2
    exact ⟨hE, fun hP hM => end_to_end_l2_of_intra_bound cellOf π_X hπX_nn hπX_sum hπ_cell_pos hN hN' ω f f_bar K y_val hK_nn hKmax_nn hK_max hκ hlam hΔ hγ hgood hcov_pop hP hM hE⟩

/-- **(Stage 2a — Minimal Closure) Bregman Effective-Lipschitz `(M1)+(M2)` Multi-Stage Intra-Cell Enclosure**:
Applies to **any** `(M1)+(M2)` redundant heterogeneous-width multi-stage affine network `stageNetworkEval`
(`A_ℓ : Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ`, `ZERO P_⊥`) — covering dense MLPs (`bareMLPEval`),
CNN conv/Toeplitz operators, and attention linear projections — trained by `A_ℓ(t + 1) = A_ℓ(t) - η g_ℓ(t)`,
`W_out(t + 1) = W_out(t) - η g_out(t)` under Bregman total update energy `≤ B_loss`. -/
theorem bregman_effective_lipschitz_intra_cell_enclosure
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell]
    {m : ℕ → ℕ} {C : ℕ} (L τ : ℕ) (W : OrderKJetMotherWavelet)
    (cellOf : X → A_cell) (π_X : X → ℝ) (feat : X → Fin (m 0) → ℝ)
    (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1)
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a)
    {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N') (ω : Fin N → X)
    (A_lay g_lay : ∀ ℓ : ℕ, ℕ → Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ) (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (W_out g_out : ℕ → Matrix (Fin C) (Fin (m L)) ℝ) (b_out : Fin C → ℝ)
    {η B_loss G_out0 δ_cell : ℝ} {G_0 : ℕ → ℝ}
    (hη : 0 ≤ η) (hG0 : ∀ ℓ, ℓ < L → 0 ≤ G_0 ℓ) (hGout0 : 0 ≤ G_out0)
    (hstep_lay : ∀ ℓ, ℓ < L → ∀ t, t < τ → A_lay ℓ (t + 1) = A_lay ℓ t - η • g_lay ℓ t)
    (hstep_out : ∀ t, t < τ → W_out (t + 1) = W_out t - η • g_out t)
    (hbregman : ∑ t ∈ Finset.range τ, η * (frobSq (g_out t) + ∑ ℓ ∈ Finset.range L, frobSq (g_lay ℓ t)) ≤ B_loss)
    (hW0_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_lay ℓ 0 *ᵥ u) ≤ G_0 ℓ * vecNorm u)
    (hWout0_op : ∀ u : Fin (m L) → ℝ, vecNorm (W_out 0 *ᵥ u) ≤ G_out0 * vecNorm u)
    (K : A_cell → A_cell → ℝ) (y_val : Fin C) {κ_pop K_max lam_pop γ_tr γ_test Δ_cell : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hΔ : 0 < Δ_cell) (hγ : γ_test + Δ_cell < γ_tr)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellDist cellOf π_X a * K a b) :
    let B_disp : ℝ := Real.sqrt (η * (τ : ℝ) * B_loss)
    let L_eff : ℝ := (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_0 ℓ + B_disp))
    let f : X → Fin C → ℝ := fun x => stageNetworkEval W L (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out (feat x)
    let μ_cell := empMeasure (cellOf ∘ ω)
    (∀ ℓ, ℓ < L → Real.sqrt (frobSq (A_lay ℓ τ - A_lay ℓ 0)) ≤ B_disp) ∧
    Real.sqrt (frobSq (W_out τ - W_out 0)) ≤ B_disp ∧
    (∀ x x' : X, vecNorm (f x - f x') ≤ L_eff * vecNorm (feat x - feat x')) ∧
    (∀ (x_rep : A_cell → X), (∀ x : X, vecNorm (feat x - feat (x_rep (cellOf x))) ≤ δ_cell) →
      let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a)
      let E_intra := ∑ x : X, π_X x * vecSq (fun c => f x c - f_bar (cellOf x) c)
      let R_lip := (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
          ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) +
        (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell ^ 2)
      E_intra ≤ L_eff ^ 2 * δ_cell ^ 2 ∧
      ((let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
        lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
          kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar) →
       (let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, μ_cell a * f_bar a c
        HasClassMargin f_mean_μ y_val γ_tr) →
       ∑ x : X, π_X x * marginErrInd (f x) y_val γ_test ≤ R_lip ∧
       ∑ ω' : Fin N' → X, prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (f x') y_val γ_test) ≤ R_lip)) ∧
    ((∀ x x' : X, cellOf x = cellOf x' → vecNorm (feat x - feat x') ≤ δ_cell) →
      let f_bar : A_cell → Fin C → ℝ := cellMeanVec cellOf π_X f
      let E_intra := ∑ x : X, π_X x * vecSq (fun c => f x c - f_bar (cellOf x) c)
      let R_lip := (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
          ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) +
        (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell ^ 2)
      E_intra ≤ L_eff ^ 2 * δ_cell ^ 2 ∧
      ((let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
        lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
          kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar) →
       (let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, μ_cell a * f_bar a c
        HasClassMargin f_mean_μ y_val γ_tr) →
       ∑ x : X, π_X x * marginErrInd (f x) y_val γ_test ≤ R_lip ∧
       ∑ ω' : Fin N' → X,
         prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (f x') y_val γ_test) ≤ R_lip)) := by
  intro B_disp L_eff f μ_cell
  obtain ⟨hdisp_lay, hdisp_out, hΔ_op, hΔout_op⟩ :=
    bregman_disp_op_bounds L τ A_lay g_lay W_out g_out hη hstep_lay hstep_out hbregman
  have hBdisp_nn : 0 ≤ B_disp := Real.sqrt_nonneg _
  exact ⟨hdisp_lay, hdisp_out, effective_lipschitz_intra_cell_enclosure_of_budget L τ W cellOf π_X feat hπX_nn hπX_sum
    hπ_cell_pos hN hN' ω A_lay b_lay W_out b_out hG0 (fun _ _ => hBdisp_nn) hGout0 hBdisp_nn hW0_op hΔ_op hWout0_op
    hΔout_op K y_val hK_nn hKmax_nn hK_max hκ hlam hΔ hγ hgood hcov_pop⟩

/-- **ResNet Skip Generalization (`α_skip ℓ • (S_skip ℓ *ᵥ h_ℓ) + W.σ.(A_lay ℓ *ᵥ h_ℓ + b_lay ℓ)`)**
of `bregman_effective_lipschitz_intra_cell_enclosure`. -/
theorem skip_stage_bregman_effective_lipschitz_intra_cell_enclosure
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell]
    {m : ℕ → ℕ} {C : ℕ} (L τ : ℕ) (W : OrderKJetMotherWavelet) (cellOf : X → A_cell) (π_X : X → ℝ)
    (feat : X → Fin (m 0) → ℝ) (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1)
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a) {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N')
    (ω : Fin N → X) (α_skip : ℕ → ℝ) (S_skip : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (A_lay g_lay : ∀ ℓ : ℕ, ℕ → Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ) (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (W_out g_out : ℕ → Matrix (Fin C) (Fin (m L)) ℝ) (b_out : Fin C → ℝ)
    {η B_loss G_out0 δ_cell : ℝ} {S_op G_0 : ℕ → ℝ}
    (hη : 0 ≤ η) (hSop : ∀ ℓ, ℓ < L → 0 ≤ S_op ℓ) (hG0 : ∀ ℓ, ℓ < L → 0 ≤ G_0 ℓ) (hGout0 : 0 ≤ G_out0)
    (hstep_lay : ∀ ℓ, ℓ < L → ∀ t, t < τ → A_lay ℓ (t + 1) = A_lay ℓ t - η • g_lay ℓ t)
    (hstep_out : ∀ t, t < τ → W_out (t + 1) = W_out t - η • g_out t)
    (hbregman : ∑ t ∈ Finset.range τ, η * (frobSq (g_out t) + ∑ ℓ ∈ Finset.range L, frobSq (g_lay ℓ t)) ≤ B_loss)
    (hS_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (S_skip ℓ *ᵥ u) ≤ S_op ℓ * vecNorm u)
    (hW0_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_lay ℓ 0 *ᵥ u) ≤ G_0 ℓ * vecNorm u)
    (hWout0_op : ∀ u : Fin (m L) → ℝ, vecNorm (W_out 0 *ᵥ u) ≤ G_out0 * vecNorm u)
    (x_rep : A_cell → X) (hrep : ∀ x : X, vecNorm (feat x - feat (x_rep (cellOf x))) ≤ δ_cell)
    (K : A_cell → A_cell → ℝ) (y_val : Fin C) {κ_pop K_max lam_pop γ_tr γ_test Δ_cell : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hΔ : 0 < Δ_cell) (hγ : γ_test + Δ_cell < γ_tr)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellDist cellOf π_X a * K a b)
    (hPoinc_pop :
      let f : X → Fin C → ℝ := fun x => skipStageNetworkEval W L α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out (feat x)
      let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a)
      let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
      lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
        kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar)
    (hMargin :
      let f : X → Fin C → ℝ := fun x => skipStageNetworkEval W L α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out (feat x)
      let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a)
      let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, empMeasure (cellOf ∘ ω) a * f_bar a c
      HasClassMargin f_mean_μ y_val γ_tr) :
    let B_disp : ℝ := Real.sqrt (η * (τ : ℝ) * B_loss)
    let L_eff : ℝ := (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L, (|α_skip ℓ| * S_op ℓ + W.L_σ * (G_0 ℓ + B_disp))
    let f : X → Fin C → ℝ := fun x => skipStageNetworkEval W L α_skip S_skip (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out (feat x)
    let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a)
    let E_intra := ∑ x : X, π_X x * vecSq (fun c => f x c - f_bar (cellOf x) c)
    let R_lip := (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
        ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K (empMeasure (cellOf ∘ ω)) f_bar) +
      (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell ^ 2)
    (∀ x x' : X, vecNorm (f x - f x') ≤ L_eff * vecNorm (feat x - feat x')) ∧
    E_intra ≤ L_eff ^ 2 * δ_cell ^ 2 ∧ ∑ x : X, π_X x * marginErrInd (f x) y_val γ_test ≤ R_lip ∧
    ∑ ω' : Fin N' → X, prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (f x') y_val γ_test) ≤ R_lip := by
  intro B_disp L_eff f f_bar E_intra R_lip
  obtain ⟨_, _, hΔ_op, hΔout_op⟩ :=
    bregman_disp_op_bounds L τ A_lay g_lay W_out g_out hη hstep_lay hstep_out hbregman
  have hBdisp_nn : 0 ≤ B_disp := Real.sqrt_nonneg _
  have hLeff_nn : 0 ≤ L_eff := mul_nonneg (add_nonneg hGout0 hBdisp_nn) (Finset.prod_nonneg fun ℓ hℓ => add_nonneg
    (mul_nonneg (abs_nonneg _) (hSop ℓ (Finset.mem_range.mp hℓ)))
    (mul_nonneg W.hL_pos.le (add_nonneg (hG0 ℓ (Finset.mem_range.mp hℓ)) hBdisp_nn)))
  have hlip : ∀ x x' : X, vecNorm (f x - f x') ≤ L_eff * vecNorm (feat x - feat x') := fun x x' =>
    skipStageNetwork_lipschitz_of_op W L τ α_skip S_skip A_lay b_lay W_out b_out
      hSop hG0 (fun _ _ => hBdisp_nn) hGout0 hBdisp_nn hS_op hW0_op hΔ_op hWout0_op hΔout_op (feat x) (feat x')
  have hE : E_intra ≤ L_eff ^ 2 * δ_cell ^ 2 :=
    intraCellEnergy_le_of_rep_bound cellOf π_X hπX_nn hπX_sum f x_rep fun x => by
      rw [← sq_vecNorm (f x - f (x_rep (cellOf x))), ← mul_pow]
      exact pow_le_pow_left₀ (vecNorm_nonneg _) ((hlip x _).trans (mul_le_mul_of_nonneg_left (hrep x) hLeff_nn)) 2
  exact ⟨hlip, hE, end_to_end_l2_of_intra_bound cellOf π_X hπX_nn hπX_sum hπ_cell_pos hN hN' ω f f_bar K y_val hK_nn hKmax_nn hK_max hκ hlam hΔ hγ hgood hcov_pop hPoinc_pop hMargin hE⟩

/-- **Dense-MLP Corollary** of `bregman_effective_lipschitz_intra_cell_enclosure` (`bareMLPEval = stageNetworkEval`). -/
abbrev dense_mlp_bregman_effective_lipschitz_intra_cell_enclosure :=
  @bregman_effective_lipschitz_intra_cell_enclosure


/-- **`L²(π_X)` Intra-Cell Variance & Horizon-Free `B_disp` Stage 2a Enclosure**:
Relaxes the pointwise `L^∞` cell-diameter bound in `bregman_effective_lipschitz_intra_cell_enclosure`
to the pure `L²(π_X)` intra-cell variance `∑ x, π_X x * vecNormSq (feat x - feat (x_rep (cellOf x))) ≤ δ_cell_sq`
(tolerating arbitrary outlier diameter!) and parameterizes weight displacement by any horizon-free
budget `B_disp ≥ 0` (admitting `ℓ₁` CE residual budgets `Σ_τ`, `C_bud * √Σ_τ`, or `√(η τ B_loss)` via
`gd_frob_disp_le` + `opNorm_le_of_frobSq_le`), closing both `x_rep` and `cellMeanVec` intra-cell
energies `≤ L_eff ^ 2 * δ_cell_sq` directly through `stopped_predictor_end_to_end_l2_core`. -/
theorem bregman_effective_lipschitz_intra_cell_enclosure_l2_cell
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell]
    {m : ℕ → ℕ} {C : ℕ} (L τ : ℕ) (W : OrderKJetMotherWavelet)
    (cellOf : X → A_cell) (π_X : X → ℝ) (feat : X → Fin (m 0) → ℝ)
    (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1)
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a)
    {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N') (ω : Fin N → X)
    (A_lay : ∀ ℓ : ℕ, ℕ → Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ) (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (W_out : ℕ → Matrix (Fin C) (Fin (m L)) ℝ) (b_out : Fin C → ℝ)
    {G_0 : ℕ → ℝ} {G_out0 B_disp δ_cell_sq : ℝ}
    (hG0 : ∀ ℓ, ℓ < L → 0 ≤ G_0 ℓ) (hGout0 : 0 ≤ G_out0) (hBdisp : 0 ≤ B_disp)
    (hW0_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_lay ℓ 0 *ᵥ u) ≤ G_0 ℓ * vecNorm u)
    (hΔ_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm ((A_lay ℓ τ - A_lay ℓ 0) *ᵥ u) ≤ B_disp * vecNorm u)
    (hWout0_op : ∀ u : Fin (m L) → ℝ, vecNorm (W_out 0 *ᵥ u) ≤ G_out0 * vecNorm u)
    (hΔout_op : ∀ u : Fin (m L) → ℝ, vecNorm ((W_out τ - W_out 0) *ᵥ u) ≤ B_disp * vecNorm u)
    (x_rep : A_cell → X)
    (hrep_l2 : ∑ x : X, π_X x * vecNormSq (feat x - feat (x_rep (cellOf x))) ≤ δ_cell_sq)
    (K : A_cell → A_cell → ℝ) (y_val : Fin C) {κ_pop K_max lam_pop γ_tr γ_test Δ_cell : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hΔ : 0 < Δ_cell) (hγ : γ_test + Δ_cell < γ_tr)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellDist cellOf π_X a * K a b)
    (hPoinc_pop :
      let f : X → Fin C → ℝ := fun x => stageNetworkEval W L (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out (feat x)
      let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a)
      let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
      lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
        kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar)
    (hMargin :
      let f : X → Fin C → ℝ := fun x => stageNetworkEval W L (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out (feat x)
      let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a)
      let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, empMeasure (cellOf ∘ ω) a * f_bar a c
      HasClassMargin f_mean_μ y_val γ_tr) :
    let L_eff : ℝ := (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_0 ℓ + B_disp))
    let f : X → Fin C → ℝ := fun x => stageNetworkEval W L (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out (feat x)
    let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a)
    let μ_cell := empMeasure (cellOf ∘ ω)
    let E_intra := ∑ x : X, π_X x * vecSq (fun c => f x c - f_bar (cellOf x) c)
    let E_intra_mean := ∑ x : X, π_X x * vecSq (fun c => f x c - cellMeanVec cellOf π_X f (cellOf x) c)
    let R_lip := (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
        ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) +
      (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell_sq)
    (∀ x x' : X, vecNorm (f x - f x') ≤ L_eff * vecNorm (feat x - feat x')) ∧
    E_intra ≤ L_eff ^ 2 * δ_cell_sq ∧
    E_intra_mean ≤ L_eff ^ 2 * δ_cell_sq ∧
    ∑ x : X, π_X x * marginErrInd (f x) y_val γ_test ≤ R_lip ∧
    ∑ ω' : Fin N' → X,
      prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (f x') y_val γ_test) ≤ R_lip := by
  intro L_eff f f_bar μ_cell E_intra E_intra_mean R_lip
  have hlip : ∀ x x' : X, vecNorm (f x - f x') ≤ L_eff * vecNorm (feat x - feat x') := fun x x' => by
    have h := skipStageNetwork_lipschitz_of_op W L τ (fun _ => 0) (fun _ => 0) A_lay b_lay W_out b_out
      (S_op := fun _ => 0) (fun _ _ => le_rfl) hG0 (fun _ _ => hBdisp) hGout0 hBdisp
      (fun _ _ u => by simp [vecNorm, vecNormSq]) hW0_op hΔ_op hWout0_op hΔout_op (feat x) (feat x')
    have heq : ∀ z, skipStageNetworkEval W L (fun _ => 0) (fun _ => 0) (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out z =
        stageNetworkEval W L (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out z := fun z => by
      ext c; simp [skipStageNetworkEval, stageNetworkEval, skipStageHiddenEval_zero_skip]
    simpa [f, L_eff, heq] using h
  have hpt_sq : ∀ x : X, vecSq (fun c => f x c - f_bar (cellOf x) c) ≤ L_eff ^ 2 * vecNormSq (feat x - feat (x_rep (cellOf x))) := fun x => by
    have hsq := pow_le_pow_left₀ (vecNorm_nonneg _) (hlip x (x_rep (cellOf x))) 2
    rw [sq_vecNorm, mul_pow, sq_vecNorm] at hsq; simpa [f_bar, vecSq, vecNormSq, Pi.sub_apply] using hsq
  have hE : E_intra ≤ L_eff ^ 2 * δ_cell_sq :=
    (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt_sq x) (hπX_nn x)).trans
      ((by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring :
        ∑ x : X, π_X x * (L_eff ^ 2 * vecNormSq (feat x - feat (x_rep (cellOf x)))) =
          L_eff ^ 2 * ∑ x : X, π_X x * vecNormSq (feat x - feat (x_rep (cellOf x)))).trans_le
        (mul_le_mul_of_nonneg_left hrep_l2 (sq_nonneg L_eff)))
  have hE_mean : E_intra_mean ≤ L_eff ^ 2 * δ_cell_sq :=
    (intraCellEnergy_cellMean_le_rep cellOf π_X hπ_cell_pos f f_bar).trans hE
  obtain ⟨hpop, htest⟩ := end_to_end_l2_of_intra_bound cellOf π_X hπX_nn hπX_sum hπ_cell_pos
    hN hN' ω f f_bar K y_val hK_nn hKmax_nn hK_max hκ hlam hΔ hγ hgood hcov_pop hPoinc_pop hMargin hE
  exact ⟨hlip, hE, hE_mean, hpop, htest⟩


end
end Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
