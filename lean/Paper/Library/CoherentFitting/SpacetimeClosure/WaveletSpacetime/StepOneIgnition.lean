module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.HidGradDriftBound

/-!
# `WaveletSpacetime.StepOneIgnition`

Hidden distance triangle-inequality helpers, independence of hidden traces on `W_out`,
and Step-1 bare-MLP non-lazy ignition identity (`bareMLP_step1_nonlazy_ignition`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
  (logisticResidual binaryLogisticLoss logitProb baseResidual empiricalCELoss empiricalCELossFromProb)
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss (infoNCELoss infoNCEProb infoNCEGrad)
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (gram)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_add_le vecNorm_sub_le vecNorm_smul)
open Paper.Library.CoherentFitting.PillarNecessity.WaveletAbsorbedRatchetClosure
  (waveletDual tailOutliers waveletOutlierPairing)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (pairing)
open Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle (RatchetState RatchetFlowCocycle)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame (unifProb unifProb_mono radMatrix radRow)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopMGFPrimitives (unifProb_eq_zero_of_false)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
  (meanZeroProj meanZeroProj_zero meanZeroProj_sub vecNormSq_meanZeroProj_le abs_dot_le_vecNorm_mul)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
  (BareRandomEnsemble m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration
  Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
  Paper.Library.CoherentFitting.SpacetimeClosure.WaveletRatchetClosure
  Paper.Library.CoherentFitting.PillarNecessity.WaveletNecessityBarriers
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
  Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra
  Paper.Library.CoherentFitting.SpacetimeClosure.TemporalRatchetChain
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (bareMLPStageOp bareMLPStageBias bareMLPTrace_eq_generalStageTrace)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (base_residual_frobenius_floor_of_loss_gt logitProb_pos logitProb_sum_one)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobSq_nonneg)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (bareMLPHidDist bareMLP_hidden_lipschitz_l2_on_ball m2_multistage_hidden_lipschitz_on_ball
   m2StageZCap m2StageHCap m2StageLipCoeff m2StageZCap_nonneg m2StageLipCoeff_nonneg
   bregman_empirical_ce_trajectory_discharge frob_add_le frob_smul frobSq_transpose frobSq_mul_le)
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze
  (logisticResidual_bounds log_one_add_exp_neg_le_exp)

noncomputable section
set_option autoImplicit false

protected lemma bareMLPHidDist_nn {k m d C : ℕ} (θ₁ θ₂ : BareMLPParam k m d C) :
    0 ≤ bareMLPHidDist θ₁ θ₂ := Real.sqrt_nonneg _

protected lemma bareMLPHidDist_self {k m d C : ℕ} (θ : BareMLPParam k m d C) :
    bareMLPHidDist θ θ = 0 := by
  simp [bareMLPHidDist, frobSq, vecNormSq]

protected lemma bareMLPHidDist_tri {k m d C : ℕ} (θ₁ θ₂ θ₃ : BareMLPParam k m d C) :
    bareMLPHidDist θ₁ θ₃ ≤ bareMLPHidDist θ₁ θ₂ + bareMLPHidDist θ₂ θ₃ := by
  have hfW1 : Real.sqrt (frobSq (θ₁.W₁ - θ₃.W₁)) ≤
      Real.sqrt (frobSq (θ₁.W₁ - θ₂.W₁)) + Real.sqrt (frobSq (θ₂.W₁ - θ₃.W₁)) := by
    simpa [sub_add_sub_cancel] using frob_add_le (θ₁.W₁ - θ₂.W₁) (θ₂.W₁ - θ₃.W₁)
  have hfb1 : vecNorm (θ₁.b₁ - θ₃.b₁) ≤ vecNorm (θ₁.b₁ - θ₂.b₁) + vecNorm (θ₂.b₁ - θ₃.b₁) := by
    simpa [sub_add_sub_cancel] using vecNorm_add_le (θ₁.b₁ - θ₂.b₁) (θ₂.b₁ - θ₃.b₁)
  have hfWh : ∀ ℓ : Fin (k + 1), Real.sqrt (frobSq (θ₁.W_hid ℓ - θ₃.W_hid ℓ)) ≤
      Real.sqrt (frobSq (θ₁.W_hid ℓ - θ₂.W_hid ℓ)) + Real.sqrt (frobSq (θ₂.W_hid ℓ - θ₃.W_hid ℓ)) := fun ℓ => by
    simpa [sub_add_sub_cancel] using frob_add_le (θ₁.W_hid ℓ - θ₂.W_hid ℓ) (θ₂.W_hid ℓ - θ₃.W_hid ℓ)
  have hfbh : ∀ ℓ : Fin (k + 1), vecNorm (θ₁.b_hid ℓ - θ₃.b_hid ℓ) ≤
      vecNorm (θ₁.b_hid ℓ - θ₂.b_hid ℓ) + vecNorm (θ₂.b_hid ℓ - θ₃.b_hid ℓ) := fun ℓ => by
    simpa [sub_add_sub_cancel] using vecNorm_add_le (θ₁.b_hid ℓ - θ₂.b_hid ℓ) (θ₂.b_hid ℓ - θ₃.b_hid ℓ)
  let packVec : BareMLPParam k m d C → BareMLPParam k m d C → Fin ((2 + (k + 1)) + (k + 1)) → ℝ :=
    fun φ₁ φ₂ idx =>
      if h0 : idx.val = 0 then Real.sqrt (frobSq (φ₁.W₁ - φ₂.W₁))
      else if h1 : idx.val = 1 then vecNorm (φ₁.b₁ - φ₂.b₁)
      else if h2 : idx.val < 2 + (k + 1) then
        Real.sqrt (frobSq (φ₁.W_hid ⟨idx.val - 2, by omega⟩ - φ₂.W_hid ⟨idx.val - 2, by omega⟩))
      else
        vecNorm (φ₁.b_hid ⟨idx.val - (2 + (k + 1)), by omega⟩ - φ₂.b_hid ⟨idx.val - (2 + (k + 1)), by omega⟩)
  have hnorm_eq : ∀ φ₁ φ₂, vecNorm (packVec φ₁ φ₂) = bareMLPHidDist φ₁ φ₂ := fun φ₁ φ₂ => by
    unfold vecNorm vecNormSq bareMLPHidDist
    congr 1
    rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_two]
    have h0 : packVec φ₁ φ₂ (Fin.castAdd (k + 1) (Fin.castAdd (k + 1) 0)) ^ 2 = frobSq (φ₁.W₁ - φ₂.W₁) := by
      simp only [packVec, Fin.val_castAdd, Fin.val_zero, ↓reduceDIte, Real.sq_sqrt (frobSq_nonneg _)]
    have h1 : packVec φ₁ φ₂ (Fin.castAdd (k + 1) (Fin.castAdd (k + 1) 1)) ^ 2 = vecNormSq (φ₁.b₁ - φ₂.b₁) := by
      simp only [packVec, Fin.val_castAdd, Fin.val_one, Nat.one_ne_zero, ↓reduceDIte, sq_vecNorm]
    have hW : ∑ ℓ : Fin (k + 1), packVec φ₁ φ₂ (Fin.castAdd (k + 1) (Fin.natAdd 2 ℓ)) ^ 2 =
        ∑ ℓ : Fin (k + 1), frobSq (φ₁.W_hid ℓ - φ₂.W_hid ℓ) := by
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hne0 : 2 + ℓ.val ≠ 0 := by omega
      have hne1 : 2 + ℓ.val ≠ 1 := by omega
      have hlt : 2 + ℓ.val < 2 + (k + 1) := by omega
      simp only [packVec, Fin.val_castAdd, Fin.val_natAdd, hne0, hne1, hlt, ↓reduceDIte,
        Nat.add_sub_cancel_left, Real.sq_sqrt (frobSq_nonneg _)]
    have hb : ∑ ℓ : Fin (k + 1), packVec φ₁ φ₂ (Fin.natAdd (2 + (k + 1)) ℓ) ^ 2 =
        ∑ ℓ : Fin (k + 1), vecNormSq (φ₁.b_hid ℓ - φ₂.b_hid ℓ) := by
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hne0 : 2 + (k + 1) + ℓ.val ≠ 0 := by omega
      have hne1 : 2 + (k + 1) + ℓ.val ≠ 1 := by omega
      have hnot : ¬ (2 + (k + 1) + ℓ.val < 2 + (k + 1)) := by omega
      simp only [packVec, Fin.val_natAdd, hne0, hne1, hnot, ↓reduceDIte,
        Nat.add_sub_cancel_left, sq_vecNorm]
    rw [h0, h1, hW, hb, Finset.sum_add_distrib]; ring
  have hle : vecNormSq (packVec θ₁ θ₃) ≤ vecNormSq (packVec θ₁ θ₂ + packVec θ₂ θ₃) := by
    unfold vecNormSq; refine Finset.sum_le_sum fun idx _ => ?_
    have hnn : 0 ≤ packVec θ₁ θ₃ idx := by
      dsimp only [packVec]
      split_ifs <;> exact Real.sqrt_nonneg _
    have hpt : packVec θ₁ θ₃ idx ≤ (packVec θ₁ θ₂ + packVec θ₂ θ₃) idx := by
      dsimp only [packVec, Pi.add_apply]
      split_ifs
      · exact hfW1
      · exact hfb1
      · exact hfWh _
      · exact hfbh _
    exact pow_le_pow_left₀ hnn hpt 2
  rw [← hnorm_eq θ₁ θ₃, ← hnorm_eq θ₁ θ₂, ← hnorm_eq θ₂ θ₃]
  exact (Real.sqrt_le_sqrt hle).trans (vecNorm_add_le _ _)

protected lemma bareMLPZTrace_hid_indep {k m d C : ℕ} (σ : ℝ → ℝ)
    (θ₁ θ₂ : BareMLPParam k m d C) (hW1 : θ₁.W₁ = θ₂.W₁) (hb1 : θ₁.b₁ = θ₂.b₁)
    (hWh : θ₁.W_hid = θ₂.W_hid) (hbh : θ₁.b_hid = θ₂.b_hid)
    (x : Fin d → ℝ) (ℓ : Fin (k + 2)) :
    bareMLPZTrace σ θ₁ x ℓ = bareMLPZTrace σ θ₂ x ℓ := by
  induction ℓ using Fin.induction with
  | zero => rw [bareMLPZTrace_zero, bareMLPZTrace_zero, hW1, hb1]
  | succ j ih =>
    rw [bareMLPZTrace_succ, bareMLPZTrace_succ, hWh, hbh]
    congr 2; ext i; unfold bareMLPHTrace; rw [ih]

protected lemma bareMLPHTrace_hid_indep {k m d C : ℕ} (σ : ℝ → ℝ)
    (θ₁ θ₂ : BareMLPParam k m d C) (hW1 : θ₁.W₁ = θ₂.W₁) (hb1 : θ₁.b₁ = θ₂.b₁)
    (hWh : θ₁.W_hid = θ₂.W_hid) (hbh : θ₁.b_hid = θ₂.b_hid)
    (x : Fin d → ℝ) (ℓ : Fin (k + 2)) :
    bareMLPHTrace σ θ₁ x ℓ = bareMLPHTrace σ θ₂ x ℓ := by
  unfold bareMLPHTrace; rw [WaveletSpacetimeClosure.bareMLPZTrace_hid_indep σ θ₁ θ₂ hW1 hb1 hWh hbh x ℓ]

protected lemma bareMLP_logitGrad_eq_N_mul_baseResidual {k m d C N : ℕ} (σ : ℝ → ℝ)
    (θ : BareMLPParam k m d C) (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C)
    (s : Fin N) (c : Fin C) :
    (1 / (N : ℝ)) * bareMLPLogitGrad σ θ (X s) (y s) c =
      baseResidual (logitProb fun i' c' => bareMLPLogit σ θ (X i') c') y s c := by
  unfold bareMLPLogitGrad infoNCEGrad infoNCEProb baseResidual logitProb
  simp only [div_one, one_div, one_mul]

/-- **`T_1 = 1` Step-1 Bare-MLP Non-Lazy Ignition Identity**:
after one unmodified `bareMLPCESGDStep`, the Layer-1 Frobenius displacement equals `|η₁_I|` times
the exact norm of the empirical Layer-1 CE gradient `(1 / N) (D₀ * X_matᵀ)`. Whenever `0 < η₁_I`
and the Step-1 Layer-1 gradient is non-zero, strict non-lazy displacement `0 < Δ_1` holds directly. -/
theorem bareMLP_step1_nonlazy_ignition (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C)
    (η₁_I η_b1_I : ℝ) (η_hid_I η_bhid_I : Fin (k + 1) → ℝ) (η_out_I η_bout_I : ℝ)
    (θ_0 : BareMLPParam k m d C)
    (hη₁_I : 0 < η₁_I)
    (hgrad_pos : 0 < Real.sqrt (frobSq ((1 / (N : ℝ)) •
      ((Matrix.of fun j s => bareMLPDeltaTrace W θ_0 (X s) (y s) 0 j) *
       (Matrix.of fun c s => X s c)ᵀ)))) :
    let θ_1 := bareMLPCESGDTraj W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0 1
    let Δ_1 := η₁_I * Real.sqrt (frobSq ((1 / (N : ℝ)) •
      ((Matrix.of fun j s => bareMLPDeltaTrace W θ_0 (X s) (y s) 0 j) *
       (Matrix.of fun c s => X s c)ᵀ)))
    0 < Δ_1 ∧ Real.sqrt (frobSq (θ_1.W₁ - θ_0.W₁)) = Δ_1 ∧ θ_1.W₁ ≠ θ_0.W₁ := by
  intro θ_1 Δ_1
  have hΔ_pos : 0 < Δ_1 := mul_pos hη₁_I hgrad_pos
  have hdiff := (bareMLPCESGDStep_diff_eq W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0).1
  have hnorm : Real.sqrt (frobSq (θ_1.W₁ - θ_0.W₁)) = Δ_1 := by
    change Real.sqrt (frobSq ((bareMLPCESGDStep W X y η₁_I η_b1_I η_hid_I η_bhid_I η_out_I η_bout_I θ_0).W₁ - θ_0.W₁)) = Δ_1
    rw [hdiff, frob_smul, abs_neg, abs_of_pos hη₁_I]
  refine ⟨hΔ_pos, hnorm, fun heq => ?_⟩
  rw [heq, sub_self, show frobSq (0 : Matrix (Fin m) (Fin d) ℝ) = 0 by simp [frobSq], Real.sqrt_zero] at hnorm
  linarith


end
end Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure
