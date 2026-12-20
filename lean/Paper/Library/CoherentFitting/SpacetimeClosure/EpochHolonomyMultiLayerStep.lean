module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerAlgebra

/-! # `EpochHolonomyMultiLayerStep` — Scale-Normalized Coordinates, Adjoint & Operator Bounds
Pure `(M2)` coordinate layer for the two-hidden-layer `relu` witness (`N = 8, K = 2, B_sz = 4, L = 2`):
active-cone evaluation, `y = f^(1/3)` readout/hidden maps, global Bregman smoothness (`L_breg = 5`),
exact adjointness, operator bounds, and step-cap bounds on `StateInv`. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerStep

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (logisticResidual)
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss (dpoLoss)
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobInner)
open Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
  (batchGrad fullGrad epochInnerTraj epochStep epochHolonomyDefect
   epoch_partition_sum_eq_full_grad witnessPartition8)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerBounds
  (wVec vec2 xInp z1Net h1Net z2Net h2Net fNet gRaw StateInv InCone piCone cbrtLoss cbrtGrad
   cbrtLoss_quad_upper cbrt_cube)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerCone
  (inCone_of_stateInv piCone_eq_self_of_inCone gRaw_eq_of_inCone)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerAlgebra
  (batchGrad_gRaw_eq stateInv_epoch_step)

noncomputable section
set_option autoImplicit false

def nOut (_ : Fin 2) : ℕ := 1

def nIn : Fin 2 → ℕ
  | 0 => 1
  | 1 => 2

def ηEp : ℝ := 1 / (2 ^ 19 : ℝ)

def ηBatch : ℝ := ηEp / (2 : ℝ)

def FMap (θ : Fin 4 → ℝ) : Matrix (Fin 8) (Fin 1) ℝ :=
  Matrix.of fun i _ => (max 0 (fNet θ i)) ^ ((1 : ℝ) / 3)

def meanCbrtLoss (F : Matrix (Fin 8) (Fin 1) ℝ) : ℝ :=
  (1 / 8 : ℝ) * ∑ i : Fin 8, cbrtLoss (F i 0)

def RGrad (F : Matrix (Fin 8) (Fin 1) ℝ) : Matrix (Fin 8) (Fin 1) ℝ :=
  Matrix.of fun i _ => (1 / 8 : ℝ) * cbrtGrad (F i 0)

def HMap (θ : Fin 4 → ℝ) : Matrix (Fin 8) (Fin 1) ℝ :=
  Matrix.of fun i _ => h2Net θ i / (3 * (max 0 (fNet θ i) ^ ((1 : ℝ) / 3)) ^ 2)

def JHid (θ : Fin 4 → ℝ) (ℓ : Fin 2) :
    Matrix (Fin (nOut ℓ)) (Fin (nIn ℓ)) ℝ → Matrix (Fin 8) (Fin 1) ℝ :=
  match ℓ with
  | 0 => fun u => Matrix.of fun i _ =>
      θ 0 * h1Net θ i / (3 * (max 0 (fNet θ i) ^ ((1 : ℝ) / 3)) ^ 2) *
        u ⟨0, by decide⟩ ⟨0, by decide⟩
  | 1 => fun u => Matrix.of fun i _ =>
      θ 0 * θ 1 / (3 * (max 0 (fNet θ i) ^ ((1 : ℝ) / 3)) ^ 2) *
        (u ⟨0, by decide⟩ ⟨0, by decide⟩ * xInp i 0 +
          u ⟨0, by decide⟩ ⟨1, by decide⟩ * xInp i 1)

def GCoh (θ : Fin 4 → ℝ) (ℓ : Fin 2) : Matrix (Fin (nOut ℓ)) (Fin (nIn ℓ)) ℝ :=
  match ℓ with
  | 0 => Matrix.of fun _ _ => fullGrad (fun i => gRaw i θ) 1
  | 1 => Matrix.of fun _ k =>
      if k.val = 0 then fullGrad (fun i => gRaw i θ) 2 else fullGrad (fun i => gRaw i θ) 3

def gCone (i : Fin 8) (θ : Fin 4 → ℝ) : Fin 4 → ℝ := gRaw i (piCone θ)

def gBatchRaw (j : Fin 2) (θ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  batchGrad witnessPartition8 (fun i => gRaw i θ) j

def gFullRaw (θ : Fin 4 → ℝ) : Fin 4 → ℝ := fullGrad (fun i => gRaw i θ)

def stepRaw (θ : Fin 4 → ℝ) : Fin 4 → ℝ := epochStep gBatchRaw ηBatch θ

def θFStep (θ : Fin 4 → ℝ) : Fin 4 → ℝ := θ + (-ηEp) • gFullRaw θ

def ΔFOut (θ : Fin 4 → ℝ) : Matrix (Fin 8) (Fin 1) ℝ :=
  (-ηEp) • (HMap θ * ((HMap θ)ᵀ * RGrad (FMap θ)))

def ΔFHid (θ : Fin 4 → ℝ) : Matrix (Fin 8) (Fin 1) ℝ :=
  ∑ ℓ : Fin 2, (-ηEp) • JHid θ ℓ (GCoh θ ℓ)

def ΔFCarry (θ : Fin 4 → ℝ) : Matrix (Fin 8) (Fin 1) ℝ :=
  FMap (θFStep θ) - (FMap θ + ΔFOut θ + ΔFHid θ)

def ΔFHol (θ : Fin 4 → ℝ) : Matrix (Fin 8) (Fin 1) ℝ :=
  FMap (stepRaw θ) - FMap (θFStep θ)

def EGrad (θ : Fin 4 → ℝ) : ℝ := frobSq ((HMap θ)ᵀ * RGrad (FMap θ))

lemma inCone_active_eval {θ : Fin 4 → ℝ} (hC : InCone θ) (i : Fin 8) :
    0 < z1Net θ i ∧ h1Net θ i = z1Net θ i ∧ h2Net θ i = θ 0 * z1Net θ i ∧
    fNet θ i = (θ 0) ^ 2 * z1Net θ i ∧ 0 < fNet θ i := by
  obtain ⟨heq, hw, hu, hv, _, _, _, _⟩ := hC
  have hz1 : 0 < z1Net θ i := by
    dsimp only [z1Net, xInp]; split_ifs <;> (dsimp only [vec2]; linarith only [hu, hv])
  have hh1 : h1Net θ i = z1Net θ i := max_eq_right hz1.le
  have hh2 : h2Net θ i = θ 0 * z1Net θ i := by
    rw [h2Net, z2Net, hh1, ← heq]; exact max_eq_right (mul_pos (by linarith only [hw]) hz1).le
  have hf : fNet θ i = (θ 0) ^ 2 * z1Net θ i := by rw [fNet, hh2]; ring
  exact ⟨hz1, hh1, hh2, hf, by rw [hf]; exact mul_pos (sq_pos_of_pos (by linarith only [hw])) hz1⟩

lemma inCone_batch_same {θ : Fin 4 → ℝ} (hC : InCone θ) (i : Fin 8) :
    (i.val < 4 → z1Net θ i = z1Net θ 0 ∧ fNet θ i = fNet θ 0 ∧
      h2Net θ i = θ 0 * z1Net θ 0 ∧ xInp i 0 = 3 / 2 ∧ xInp i 1 = 1 / 2) ∧
    (4 ≤ i.val → z1Net θ i = z1Net θ 4 ∧ fNet θ i = fNet θ 4 ∧
      h2Net θ i = θ 0 * z1Net θ 4 ∧ xInp i 0 = 1 / 2 ∧ xInp i 1 = 3 / 2) := by
  have ha := inCone_active_eval hC i
  have h0 := inCone_active_eval hC 0
  have h4 := inCone_active_eval hC 4
  constructor
  · intro hi
    have hz : z1Net θ i = z1Net θ 0 := by
      dsimp only [z1Net, xInp, vec2]
      simp only [hi, show (0 : Fin 8).val < 4 by norm_num, ↓reduceIte]
    exact ⟨hz, by rw [ha.2.2.2.1, h0.2.2.2.1, hz], by rw [ha.2.2.1, hz],
      by simp only [xInp, hi, ↓reduceIte, vec2], by simp only [xInp, hi, ↓reduceIte, vec2]⟩
  · intro hi
    have hz : z1Net θ i = z1Net θ 4 := by
      dsimp only [z1Net, xInp, vec2]
      simp only [Nat.not_lt.mpr hi, show ¬((4 : Fin 8).val < 4) by norm_num, ↓reduceIte]
    exact ⟨hz, by rw [ha.2.2.2.1, h4.2.2.2.1, hz], by rw [ha.2.2.1, hz],
      by simp only [xInp, Nat.not_lt.mpr hi, ↓reduceIte, vec2],
      by simp only [xInp, Nat.not_lt.mpr hi, ↓reduceIte, vec2]⟩

lemma meanCbrtLoss_raw (θ : Fin 4 → ℝ) (hf : ∀ i : Fin 8, 0 ≤ fNet θ i) :
    meanCbrtLoss (FMap θ) = (1 / 8 : ℝ) * ∑ i : Fin 8, dpoLoss 1 (fNet θ i) := by
  dsimp only [meanCbrtLoss, FMap, cbrtLoss]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.of_apply, max_eq_right (hf i),
    max_eq_right (Real.rpow_nonneg (hf i) _), cbrt_cube (hf i)]

lemma meanCbrtLoss_pair {θ : Fin 4 → ℝ} (hC : InCone θ) :
    meanCbrtLoss (FMap θ) = (1 / 2 : ℝ) * (dpoLoss 1 (fNet θ 0) + dpoLoss 1 (fNet θ 4)) := by
  rw [meanCbrtLoss_raw θ (fun i => (inCone_active_eval hC i).2.2.2.2.le), Fin.sum_univ_eight]
  rw [((inCone_batch_same hC 1).1 (by norm_num)).2.1,
    ((inCone_batch_same hC 2).1 (by norm_num)).2.1,
    ((inCone_batch_same hC 3).1 (by norm_num)).2.1,
    ((inCone_batch_same hC 5).2 (by norm_num)).2.1,
    ((inCone_batch_same hC 6).2 (by norm_num)).2.1,
    ((inCone_batch_same hC 7).2 (by norm_num)).2.1]
  ring

lemma meanCbrtLoss_breg (F Δ : Matrix (Fin 8) (Fin 1) ℝ) :
    meanCbrtLoss (F + Δ) ≤ meanCbrtLoss F + frobInner (RGrad F) Δ + ((5 : ℝ) / 2) * frobSq Δ := by
  have hsum := Finset.sum_le_sum fun (i : Fin 8) (_ : i ∈ Finset.univ) =>
    cbrtLoss_quad_upper (F i 0) (Δ i 0)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hR : frobInner (RGrad F) Δ = (1 / 8 : ℝ) * ∑ i : Fin 8, cbrtGrad (F i 0) * Δ i 0 := by
    simp only [frobInner, RGrad, Fin.sum_univ_one, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hQ : frobSq Δ = ∑ i : Fin 8, (Δ i 0) ^ 2 := by simp only [frobSq, Fin.sum_univ_one]
  change (1 / 8 : ℝ) * ∑ i : Fin 8, cbrtLoss (F i 0 + Δ i 0) ≤
    (1 / 8 : ℝ) * ∑ i : Fin 8, cbrtLoss (F i 0) + frobInner (RGrad F) Δ + ((5 : ℝ) / 2) * frobSq Δ
  rw [hR, hQ]
  linarith only [hsum, Finset.mul_sum (Finset.univ : Finset (Fin 8)) (fun i => (Δ i 0) ^ 2) 20]

lemma gFullRaw_inCone {θ : Fin 4 → ℝ} (hC : InCone θ) :
    gFullRaw θ = wVec
      (-(1 / 2 : ℝ) * θ 0 * (logisticResidual (fNet θ 0) * z1Net θ 0 +
        logisticResidual (fNet θ 4) * z1Net θ 4))
      (-(1 / 2 : ℝ) * θ 0 * (logisticResidual (fNet θ 0) * z1Net θ 0 +
        logisticResidual (fNet θ 4) * z1Net θ 4))
      (-(1 / 2 : ℝ) * (θ 0) ^ 2 * ((3 / 2 : ℝ) * logisticResidual (fNet θ 0) +
        (1 / 2 : ℝ) * logisticResidual (fNet θ 4)))
      (-(1 / 2 : ℝ) * (θ 0) ^ 2 * ((1 / 2 : ℝ) * logisticResidual (fNet θ 0) +
        (3 / 2 : ℝ) * logisticResidual (fNet θ 4))) := by
  have h2 := epoch_partition_sum_eq_full_grad witnessPartition8 (fun i => gRaw i θ)
  rw [Fin.sum_univ_two, batchGrad_gRaw_eq 0 θ, batchGrad_gRaw_eq 1 θ] at h2
  simp only [↓reduceIte, one_ne_zero] at h2
  rw [gRaw_eq_of_inCone 0 hC, gRaw_eq_of_inCone 4 hC,
    ← (inCone_active_eval hC 0).2.2.2.1, ← (inCone_active_eval hC 4).2.2.2.1] at h2
  ext k
  have hk := congr_fun h2 k
  fin_cases k <;> (
    simp only [gFullRaw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat, wVec, xInp, vec2,
      show (0 : Fin 8).val < 4 by norm_num, show ¬((4 : Fin 8).val < 4) by norm_num, ↓reduceIte] at hk ⊢
    linarith only [hk])

lemma RGrad_inCone_eq {θ : Fin 4 → ℝ} (hC : InCone θ) (i : Fin 8) :
    RGrad (FMap θ) i 0 = -(3 / 8 : ℝ) * (FMap θ i 0) ^ 2 * logisticResidual (fNet θ i) := by
  have hfp := (inCone_active_eval hC i).2.2.2.2
  have hy_eq : FMap θ i 0 = (fNet θ i) ^ ((1 : ℝ) / 3) := by
    dsimp only [FMap]; simp only [Matrix.of_apply, max_eq_right hfp.le]
  have hyp : 0 < FMap θ i 0 := by rw [hy_eq]; exact Real.rpow_pos_of_pos hfp _
  have hyc : (FMap θ i 0) ^ 3 = fNet θ i := by rw [hy_eq]; exact cbrt_cube hfp.le
  dsimp only [RGrad, cbrtGrad]
  simp only [Matrix.of_apply, max_eq_right hyp.le, hyc]
  ring

lemma HMap_mul_RGrad_eq {θ : Fin 4 → ℝ} (hC : InCone θ) :
    (HMap θ)ᵀ * RGrad (FMap θ) = Matrix.of fun _ _ => gFullRaw θ 0 := by
  have hHR : ∀ i : Fin 8, HMap θ i 0 * RGrad (FMap θ) i 0 =
      -(1 / 8 : ℝ) * logisticResidual (fNet θ i) * h2Net θ i := fun i => by
    have hfp := (inCone_active_eval hC i).2.2.2.2
    have hy_eq : FMap θ i 0 = (fNet θ i) ^ ((1 : ℝ) / 3) := by
      dsimp only [FMap]; simp only [Matrix.of_apply, max_eq_right hfp.le]
    have hFp : 0 < FMap θ i 0 := by rw [hy_eq]; exact Real.rpow_pos_of_pos hfp _
    have hne : FMap θ i 0 ≠ 0 := hFp.ne'
    dsimp only [HMap]
    simp only [Matrix.of_apply, max_eq_right hfp.le, ← hy_eq, RGrad_inCone_eq hC i]
    field_simp [hne]
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, gFullRaw_inCone hC]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hHR,
    Fin.sum_univ_eight, wVec]
  rw [((inCone_batch_same hC 0).1 (by norm_num)).2.1,
    ((inCone_batch_same hC 0).1 (by norm_num)).2.2.1,
    ((inCone_batch_same hC 1).1 (by norm_num)).2.1,
    ((inCone_batch_same hC 1).1 (by norm_num)).2.2.1,
    ((inCone_batch_same hC 2).1 (by norm_num)).2.1,
    ((inCone_batch_same hC 2).1 (by norm_num)).2.2.1,
    ((inCone_batch_same hC 3).1 (by norm_num)).2.1,
    ((inCone_batch_same hC 3).1 (by norm_num)).2.2.1,
    ((inCone_batch_same hC 4).2 (by norm_num)).2.1,
    ((inCone_batch_same hC 4).2 (by norm_num)).2.2.1,
    ((inCone_batch_same hC 5).2 (by norm_num)).2.1,
    ((inCone_batch_same hC 5).2 (by norm_num)).2.2.1,
    ((inCone_batch_same hC 6).2 (by norm_num)).2.1,
    ((inCone_batch_same hC 6).2 (by norm_num)).2.2.1,
    ((inCone_batch_same hC 7).2 (by norm_num)).2.1,
    ((inCone_batch_same hC 7).2 (by norm_num)).2.2.1]
  ring

lemma stepRaw_eq_cone {θ : Fin 4 → ℝ} (hS : StateInv θ) :
    let gcb : Fin 2 → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
      fun j u => batchGrad witnessPartition8 (fun i => gCone i u) j
    stepRaw θ = epochStep gcb ηBatch θ ∧
    epochHolonomyDefect gcb ηBatch θ = epochHolonomyDefect gBatchRaw ηBatch θ := by
  intro gcb
  have hη_p : 0 < ηBatch := by dsimp only [ηBatch, ηEp]; norm_num
  have hη_64 : ηBatch ≤ 1 / 64 := by dsimp only [ηBatch, ηEp]; norm_num
  have hC := inCone_of_stateInv hS
  have hC1 : InCone (θ - ηBatch • gBatchRaw 0 θ) := (stateInv_epoch_step hS hη_p hη_64).1
  have h1 : stepRaw θ = (θ - ηBatch • gBatchRaw 0 θ) -
      ηBatch • gBatchRaw 1 (θ - ηBatch • gBatchRaw 0 θ) := by
    simp only [stepRaw, epochStep, epochInnerTraj, show (0 : ℕ) < 2 by norm_num,
      show (1 : ℕ) < 2 by norm_num, ↓reduceDIte]; rfl
  have h2 : epochStep gcb ηBatch θ = (θ - ηBatch • gcb 0 θ) -
      ηBatch • gcb 1 (θ - ηBatch • gcb 0 θ) := by
    simp only [epochStep, epochInnerTraj, show (0 : ℕ) < 2 by norm_num,
      show (1 : ℕ) < 2 by norm_num, ↓reduceDIte]; rfl
  have hi1 : epochInnerTraj gcb ηBatch θ 1 = θ - ηBatch • gBatchRaw 0 θ := by
    simp only [epochInnerTraj, show (0 : ℕ) < 2 by norm_num, ↓reduceDIte]
    change θ - ηBatch • gBatchRaw 0 (piCone θ) = _
    rw [piCone_eq_self_of_inCone hC]
  have hi2 : epochInnerTraj gBatchRaw ηBatch θ 1 = θ - ηBatch • gBatchRaw 0 θ := by
    simp only [epochInnerTraj, show (0 : ℕ) < 2 by norm_num, ↓reduceDIte]; rfl
  constructor
  · rw [h1, h2]
    change _ = (θ - ηBatch • gBatchRaw 0 (piCone θ)) -
      ηBatch • gBatchRaw 1 (piCone (θ - ηBatch • gBatchRaw 0 (piCone θ)))
    rw [piCone_eq_self_of_inCone hC, piCone_eq_self_of_inCone hC1]
  · rw [epochHolonomyDefect, epochHolonomyDefect, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one,
      show epochInnerTraj gcb ηBatch θ 0 = θ from rfl,
      show epochInnerTraj gBatchRaw ηBatch θ 0 = θ from rfl, hi1, hi2]
    change (gBatchRaw 0 (piCone θ) - gBatchRaw 0 (piCone θ)) +
      (gBatchRaw 1 (piCone (θ - ηBatch • gBatchRaw 0 θ)) - gBatchRaw 1 (piCone θ)) = _
    rw [piCone_eq_self_of_inCone hC, piCone_eq_self_of_inCone hC1]

end
end Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerStep
