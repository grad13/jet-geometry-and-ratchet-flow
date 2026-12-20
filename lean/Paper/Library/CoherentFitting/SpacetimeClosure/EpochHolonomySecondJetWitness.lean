module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerDischarge

/-! # `EpochHolonomySecondJetWitness` — Multiplicative Two-Hidden-Layer `relu` Witness
Pure `(M2)` concrete witness instantiating `epoch_nonfrozen_second_jet_ally_arrival` on a genuine
multiplicative two-hidden-layer `relu` MLP (`N = 8, K = 2, B_sz = 4, L = 2, p = 4`) over
`witnessPartition8` with non-collinear 2D inputs `(3 / 2, 1 / 2)` and `(1 / 2, 3 / 2)`, exact
backprop gradients, scale-normalized `y = f^(1/3)` DPO Bregman coordinates, Phase Ib readout
alignment, strictly positive cross-layer 2nd-jet Carry, hidden-layer holonomy defect, batch-order
non-commutativity, strict speedup over frozen-hidden readout descent, and unbounded macroscopic
movement on all parameters. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomySecondJetWitness

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (logisticResidual)
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss (dpoLoss)
open Paper.Library.Common.LinearAlgebra (frobSq vecNorm)
open Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
  (batchGrad fullGrad epochInnerTraj epochStep epochTraj epochHolonomyDefect
   epoch_partition_sum_eq_full_grad witnessPartition8)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomySecondJetAlly
  (epoch_nonfrozen_second_jet_ally_arrival)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerBounds
  (wVec vec2 relu reluSlope xInp z1Net h1Net z2Net h2Net fNet gRaw StateInv InCone piCone logisticResidual_bounds
   exp_ge_quad dpoLoss_one_nonneg dpoLoss_one_two_gt_tenth logisticResidual_ge_of_dpoLoss_gt
   dpoLoss_one_lt_implies_gt)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerCone
  (stateInv_bounds inCone_of_stateInv gRaw_eq_of_inCone gRaw_cone_lip)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerAlgebra
  (batchGrad_gRaw_eq stateInv_epoch_step)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerStep
  (nOut nIn ηEp ηBatch FMap meanCbrtLoss RGrad HMap JHid GCoh gCone gBatchRaw gFullRaw stepRaw
   ΔFHid ΔFCarry ΔFHol EGrad inCone_active_eval meanCbrtLoss_raw meanCbrtLoss_pair
   meanCbrtLoss_breg gFullRaw_inCone HMap_mul_RGrad_eq)
open Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomyMultiLayerDischarge
  (stateInv_step_discharge)

noncomputable section
set_option autoImplicit false

private lemma epochStep_two (g : Fin 2 → (Fin 4 → ℝ) → (Fin 4 → ℝ)) (η : ℝ) (θ : Fin 4 → ℝ) :
    epochStep g η θ = (θ - η • g 0 θ) - η • g 1 (θ - η • g 0 θ) := by
  simp only [epochStep, epochInnerTraj, show (0 : ℕ) < 2 by norm_num,
    show (1 : ℕ) < 2 by norm_num, ↓reduceDIte]
  rfl

private lemma xInp_pair : (xInp 0 0 = 3 / 2 ∧ xInp 0 1 = 1 / 2) ∧ (xInp 4 0 = 1 / 2 ∧ xInp 4 1 = 3 / 2) :=
  ⟨by simp only [xInp, show (0 : Fin 8).val < 4 by norm_num, ↓reduceIte]; exact ⟨rfl, rfl⟩,
   by simp only [xInp, show ¬((4 : Fin 8).val < 4) by norm_num, ↓reduceIte]; exact ⟨rfl, rfl⟩⟩

private lemma z1Net_zero (θ : Fin 4 → ℝ) : z1Net θ 0 = θ 2 * (3 / 2) + θ 3 * (1 / 2) := by
  rw [z1Net, xInp_pair.1.1, xInp_pair.1.2]

private lemma z1Net_four (θ : Fin 4 → ℝ) : z1Net θ 4 = θ 2 * (1 / 2) + θ 3 * (3 / 2) := by
  rw [z1Net, xInp_pair.2.1, xInp_pair.2.2]

/-- **Concrete Non-Vacuous Two-Hidden-Layer `relu` Witness (`N = 8, K = 2, B_sz = 4, L = 2`)**:
over `witnessPartition8` with non-collinear 2D inputs, exact multi-layer `relu` forward evaluation
`fNet θ i = θ 0 * relu (θ 1 * relu (θ 2 * xInp i 0 + θ 3 * xInp i 1))`, exact backprop gradients,
and equal `1 : 1` epoch rates `η_out_ep = η_hid_ep = 1 / 2 ^ 19` (`η_batch = 1 / 2 ^ 20`), proves
Phase Ib readout alignment from `w_out = 0`, strictly positive cross-layer 2nd-jet Carry, nonzero
hidden-layer holonomy defect and order non-commutativity, strict speedup over frozen-hidden readout
descent, finite-epoch arrival at `ε_goal = 1 / 10`, and unbounded movement on all `4` parameters. -/
theorem epoch_nonfrozen_second_jet_ally_nonvacuous_witness :
    let η_out_ep : ℝ := ηEp
    let η_hid_ep : ℝ := ηEp
    let η_batch : ℝ := max η_out_ep η_hid_ep / (2 : ℝ)
    let F_map : (Fin 4 → ℝ) → Matrix (Fin 8) (Fin 1) ℝ := FMap
    let loss : Matrix (Fin 8) (Fin 1) ℝ → ℝ := meanCbrtLoss
    let g_samp : Fin 8 → (Fin 4 → ℝ) → (Fin 4 → ℝ) := gRaw
    let g_batch : Fin 2 → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
      fun j θ => batchGrad witnessPartition8 (fun i => g_samp i θ) j
    let g_rev : Fin 2 → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
      fun j θ => if j = 0 then g_batch 1 θ else g_batch 0 θ
    let g_full : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun θ => fullGrad (fun i => g_samp i θ)
    let θ_0 : Fin 4 → ℝ := wVec 1 1 1 1
    let θ_align0 : Fin 4 → ℝ := wVec 0 1 1 1
    let traj : ℕ → (Fin 4 → ℝ) := epochTraj g_batch η_batch θ_0
    let L_0 : ℝ := loss (F_map θ_0)
    let c_out : ℝ := (1 / 11 : ℝ) ^ 2
    let c_hid : ℝ := (1 / 11 : ℝ) ^ 2
    let c_ally : ℝ := 7 / 6
    (∀ θ i, fNet θ i = θ 0 * relu (θ 1 * relu (θ 2 * xInp i 0 + θ 3 * xInp i 1))) ∧
    (∀ θ, (∀ i, 0 ≤ fNet θ i) → loss (F_map θ) = (1 / 8 : ℝ) * ∑ i : Fin 8, dpoLoss 1 (fNet θ i)) ∧
    0 < epochStep g_batch η_batch θ_align0 0 ∧
    (let δ := (-η_out_ep) • g_full θ_0
     ∀ i : Fin 8, ∃ Δf_carry : ℝ, 0 < Δf_carry ∧
       fNet (θ_0 + δ) i - fNet θ_0 i =
         δ 0 * h2Net θ_0 i +
         (δ 1 * θ_0 0 * h1Net θ_0 i + θ_0 0 * θ_0 1 * (δ 2 * xInp i 0 + δ 3 * xInp i 1)) +
         Δf_carry) ∧
    (∀ θ, (∑ j : Fin 2, g_batch j θ) = (2 : ℝ) • g_full θ) ∧
    epochHolonomyDefect g_batch η_batch θ_0 ≠ 0 ∧
    epochStep g_batch η_batch θ_0 ≠ epochStep g_rev η_batch θ_0 ∧
    (1 / 10 : ℝ) < L_0 ∧
    (∃ e_star ≤ Nat.ceil (4 * L_0 / (η_out_ep * c_out + η_hid_ep * c_ally * c_hid)) + 1,
      loss (F_map (traj e_star)) ≤ 1 / 10 ∧
      (∀ k : Fin 4, 0 < traj e_star k - traj 0 k) ∧
      4 * L_0 / (η_out_ep * c_out + η_hid_ep * c_ally * c_hid) < 2 * L_0 / (η_out_ep * c_out)) ∧
    (∀ M_macro : ℝ, 0 < M_macro → ∃ e_M : ℕ, ∀ k : Fin 4, M_macro < traj e_M k - traj 0 k) := by
  intro η_out_ep η_hid_ep η_batch F_map loss g_samp g_batch g_rev g_full θ_0 θ_align0 traj L_0
    c_out c_hid c_ally
  have hη_ep_pos : 0 < ηEp := by dsimp only [ηEp]; norm_num
  have hη_b_eq : η_batch = ηBatch := by dsimp only [η_batch, η_out_ep, η_hid_ep, ηBatch]; rw [max_self]
  have hη_b_pos : 0 < ηBatch := by dsimp only [ηBatch, ηEp]; norm_num
  have hη_b_64 : ηBatch ≤ 1 / 64 := by dsimp only [ηBatch, ηEp]; norm_num
  have hpart : ∀ θ, (∑ j : Fin 2, g_batch j θ) = (2 : ℝ) • g_full θ :=
    fun θ => epoch_partition_sum_eq_full_grad witnessPartition8 (fun i => g_samp i θ)
  have hS0 : StateInv θ_0 := by
    refine ⟨rfl, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_⟩ <;> (dsimp only [θ_0, wVec]; norm_num)
  have hC0 : InCone θ_0 := inCone_of_stateInv hS0
  have hAlign : 0 < epochStep g_batch η_batch θ_align0 0 := by
    rw [hη_b_eq, epochStep_two]
    have hg0 : g_batch 0 θ_align0 = wVec (-1) 0 0 0 := by
      change batchGrad witnessPartition8 (fun i => gRaw i θ_align0) 0 = _
      rw [batchGrad_gRaw_eq 0 θ_align0]
      simp only [↓reduceIte, gRaw, z1Net_zero, h1Net, z2Net, h2Net, fNet, relu, reluSlope,
        xInp_pair.1.1, xInp_pair.1.2, θ_align0, wVec]
      ext k; fin_cases k <;> (
        simp only [Pi.smul_apply, smul_eq_mul, wVec, logisticResidual]; norm_num [Real.exp_zero])
    let θ_m := θ_align0 - ηBatch • g_batch 0 θ_align0
    have hθm : θ_m = wVec ηBatch 1 1 1 := by
      dsimp only [θ_m]; rw [hg0]; ext k
      fin_cases k <;> (simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, θ_align0, wVec]; ring)
    have hg1_0 : g_batch 1 θ_m 0 = -2 * logisticResidual (2 * ηBatch) := by
      change batchGrad witnessPartition8 (fun i => gRaw i θ_m) 1 0 = _
      rw [batchGrad_gRaw_eq 1 θ_m, hθm]
      simp only [one_ne_zero, ↓reduceIte, gRaw, z1Net_four, h1Net, z2Net, h2Net, fNet, relu,
        wVec, Pi.smul_apply, smul_eq_mul]
      norm_num; rw [show ηBatch * (2 : ℝ) = 2 * ηBatch by ring]; ring
    change 0 < θ_m 0 - ηBatch * g_batch 1 θ_m 0
    rw [hg1_0, hθm]; dsimp only [wVec]
    nlinarith only [hη_b_pos, (logisticResidual_bounds (2 * ηBatch)).1]
  have hCarry_pos : let δ := (-η_out_ep) • g_full θ_0
      ∀ i : Fin 8, ∃ Δf_carry : ℝ, 0 < Δf_carry ∧ fNet (θ_0 + δ) i - fNet θ_0 i =
        δ 0 * h2Net θ_0 i + (δ 1 * θ_0 0 * h1Net θ_0 i + θ_0 0 * θ_0 1 * (δ 2 * xInp i 0 + δ 3 * xInp i 1)) +
        Δf_carry := by
    intro δ i
    have hr0_p := (logisticResidual_bounds (fNet θ_0 0)).1
    have hr4_p := (logisticResidual_bounds (fNet θ_0 4)).1
    have hz0 : z1Net θ_0 0 = 2 := by rw [z1Net_zero]; dsimp only [θ_0, wVec]; norm_num
    have hz4 : z1Net θ_0 4 = 2 := by rw [z1Net_four]; dsimp only [θ_0, wVec]; norm_num
    have hδ_pos : ∀ k : Fin 4, 0 < δ k := fun k => by
      change 0 < ((-ηEp) • gFullRaw θ_0) k
      rw [gFullRaw_inCone hC0]
      fin_cases k <;>
        (simp only [Pi.smul_apply, smul_eq_mul, wVec, θ_0, hz0, hz4];
          nlinarith only [hη_ep_pos, hr0_p, hr4_p])
    have ha0 := inCone_active_eval hC0 i
    have hdzi_p : 0 < δ 2 * xInp i 0 + δ 3 * xInp i 1 := by
      dsimp only [xInp]; split_ifs <;> (dsimp only [vec2]; linarith only [hδ_pos 2, hδ_pos 3])
    have hnew_z1 : z1Net (θ_0 + δ) i = z1Net θ_0 i + (δ 2 * xInp i 0 + δ 3 * xInp i 1) := by
      dsimp only [z1Net]; simp only [Pi.add_apply]; ring
    have hnew_h1 : h1Net (θ_0 + δ) i = z1Net θ_0 i + (δ 2 * xInp i 0 + δ 3 * xInp i 1) := by
      rw [h1Net, hnew_z1]; exact max_eq_right (by linarith only [ha0.1, hdzi_p])
    have hnew_h2 : h2Net (θ_0 + δ) i = (1 + δ 1) * (z1Net θ_0 i + (δ 2 * xInp i 0 + δ 3 * xInp i 1)) := by
      rw [h2Net, z2Net, hnew_h1, Pi.add_apply]
      have h1d : 0 ≤ θ_0 1 + δ 1 := by dsimp only [θ_0, wVec]; linarith only [hδ_pos 1]
      exact max_eq_right (mul_nonneg h1d (by linarith only [ha0.1, hdzi_p]))
    have hΔf_p : 0 < δ 0 * δ 1 * z1Net θ_0 i + (δ 0 + δ 1 + δ 0 * δ 1) * (δ 2 * xInp i 0 + δ 3 * xInp i 1) :=
      add_pos (mul_pos (mul_pos (hδ_pos 0) (hδ_pos 1)) ha0.1)
        (mul_pos (add_pos (add_pos (hδ_pos 0) (hδ_pos 1)) (mul_pos (hδ_pos 0) (hδ_pos 1))) hdzi_p)
    refine ⟨_, hΔf_p, ?_⟩
    rw [fNet, hnew_h2, fNet, ha0.2.2.1, ha0.2.1, Pi.add_apply]
    change (1 + δ 0) * ((1 + δ 1) * (z1Net θ_0 i + (δ 2 * xInp i 0 + δ 3 * xInp i 1))) -
      1 * (1 * z1Net θ_0 i) = δ 0 * (1 * z1Net θ_0 i) +
        (δ 1 * 1 * z1Net θ_0 i + 1 * 1 * (δ 2 * xInp i 0 + δ 3 * xInp i 1)) + _
    ring
  have hf0_pair : fNet θ_0 0 = 2 ∧ fNet θ_0 4 = 2 := by
    refine ⟨?_, ?_⟩
    · rw [fNet, h2Net, z2Net, h1Net, relu, relu, z1Net_zero]; dsimp only [θ_0, wVec]; norm_num
    · rw [fNet, h2Net, z2Net, h1Net, relu, relu, z1Net_four]; dsimp only [θ_0, wVec]; norm_num
  have hhol_core : let r0 := logisticResidual 2
      let wA := 1 + 2 * ηBatch * r0
      let z1A := 2 + (3 / 2 : ℝ) * ηBatch * r0
      logisticResidual (wA ^ 2 * z1A) * wA ^ 2 < r0 := by
    intro r0 wA z1A
    have hr0_b := logisticResidual_bounds 2
    have hdiff : (19 / 2 : ℝ) * ηBatch * r0 ≤ wA ^ 2 * z1A - 2 := by
      dsimp only [wA, z1A]; nlinarith only [mul_pos hη_b_pos hr0_b.1, sq_nonneg (ηBatch * r0),
        pow_nonneg (mul_pos hη_b_pos hr0_b.1).le 3]
    have hwA_le : wA ^ 2 ≤ 1 + 5 * ηBatch * r0 := by
      set t := ηBatch * r0
      have ht0 : 0 < t := mul_pos hη_b_pos hr0_b.1
      have ht1 : t ≤ 1 / 64 := by dsimp only [t]; nlinarith only [hη_b_pos, hη_b_64, hr0_b.2]
      rw [show wA = 1 + 2 * t by dsimp only [wA, t]; ring,
        show 1 + 5 * ηBatch * r0 = 1 + 5 * t by dsimp only [t]; ring]
      nlinarith only [ht0, ht1]
    unfold r0 logisticResidual
    rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    have he2 : 5 ≤ Real.exp 2 := by nlinarith only [exp_ge_quad (show (0 : ℝ) ≤ 2 by norm_num)]
    have hef : (1 + (19 / 2 : ℝ) * ηBatch * r0) * Real.exp 2 ≤ Real.exp (wA ^ 2 * z1A) := by
      calc (1 + (19 / 2 : ℝ) * ηBatch * r0) * Real.exp 2
          ≤ Real.exp (wA ^ 2 * z1A - 2) * Real.exp 2 := mul_le_mul_of_nonneg_right
              (by linarith only [Real.add_one_le_exp (wA ^ 2 * z1A - 2), hdiff]) (Real.exp_pos 2).le
        _ = Real.exp (wA ^ 2 * z1A) := by rw [← Real.exp_add]; congr 1; ring
    have ht := mul_le_mul_of_nonneg_right hwA_le (show (0 : ℝ) ≤ 1 + Real.exp 2 by positivity)
    nlinarith only [he2, hef, ht, mul_pos hη_b_pos hr0_b.1]
  have hθA_eq : let r0 := logisticResidual 2
      θ_0 - ηBatch • g_batch 0 θ_0 = wVec (1 + 2 * ηBatch * r0) (1 + 2 * ηBatch * r0)
        (1 + (3 / 2 : ℝ) * ηBatch * r0) (1 + (1 / 2 : ℝ) * ηBatch * r0) := by
    intro r0
    change θ_0 - ηBatch • batchGrad witnessPartition8 (fun i => gRaw i θ_0) 0 = _
    rw [batchGrad_gRaw_eq 0 θ_0]; simp only [↓reduceIte]
    rw [gRaw_eq_of_inCone 0 hC0, z1Net_zero, xInp_pair.1.1, xInp_pair.1.2]
    ext k; fin_cases k <;> (
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, θ_0, wVec, r0]; norm_num; ring)
  have hCA : InCone (θ_0 - ηBatch • g_batch 0 θ_0) := (stateInv_epoch_step hS0 hη_b_pos hη_b_64).1
  have hhol_ne : epochHolonomyDefect g_batch η_batch θ_0 ≠ 0 := by
    rw [hη_b_eq]; intro heq
    have hk := congr_fun heq 2
    rw [epochHolonomyDefect, Fin.sum_univ_two] at hk
    have hi1 : epochInnerTraj g_batch ηBatch θ_0 1 = θ_0 - ηBatch • g_batch 0 θ_0 := by
      simp only [epochInnerTraj, show (0 : ℕ) < 2 by norm_num, ↓reduceDIte]; rfl
    change (g_batch 0 (epochInnerTraj g_batch ηBatch θ_0 0) - g_batch 0 θ_0) 2 +
      (g_batch 1 (epochInnerTraj g_batch ηBatch θ_0 1) - g_batch 1 θ_0) 2 = 0 at hk
    rw [show epochInnerTraj g_batch ηBatch θ_0 0 = θ_0 from rfl, hi1, sub_self, Pi.zero_apply, zero_add] at hk
    change (batchGrad witnessPartition8 (fun i => gRaw i (θ_0 - ηBatch • g_batch 0 θ_0)) 1 -
      batchGrad witnessPartition8 (fun i => gRaw i θ_0) 1) 2 = 0 at hk
    rw [batchGrad_gRaw_eq 1 _, batchGrad_gRaw_eq 1 θ_0] at hk; simp only [one_ne_zero, ↓reduceIte] at hk
    rw [gRaw_eq_of_inCone 4 hCA, gRaw_eq_of_inCone 4 hC0, hθA_eq,
      z1Net_four, z1Net_four, xInp_pair.2.1, xInp_pair.2.2] at hk
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, θ_0, wVec] at hk
    have hsimp : (1 + (3 / 2 : ℝ) * ηBatch * logisticResidual 2) * (1 / 2) +
        (1 + (1 / 2 : ℝ) * ηBatch * logisticResidual 2) * (3 / 2) =
        2 + (3 / 2 : ℝ) * ηBatch * logisticResidual 2 := by ring
    rw [hsimp, show (1 : ℝ) ^ 2 * (1 * (1 / 2) + 1 * (3 / 2)) = 2 by norm_num,
      show (1 : ℝ) ^ 2 * (1 / 2) = 1 / 2 by norm_num] at hk
    linarith only [hk, hhol_core]
  have hrev_ne : epochStep g_batch η_batch θ_0 ≠ epochStep g_rev η_batch θ_0 := by
    rw [hη_b_eq]
    let r0 := logisticResidual 2
    let wA := 1 + 2 * ηBatch * r0
    let uA := 1 + (3 / 2 : ℝ) * ηBatch * r0
    let vA := 1 + (1 / 2 : ℝ) * ηBatch * r0
    have hθB_eq : θ_0 - ηBatch • g_batch 1 θ_0 = wVec wA wA vA uA := by
      change θ_0 - ηBatch • batchGrad witnessPartition8 (fun i => gRaw i θ_0) 1 = _
      rw [batchGrad_gRaw_eq 1 θ_0]; simp only [one_ne_zero, ↓reduceIte]
      rw [gRaw_eq_of_inCone 4 hC0, z1Net_four, xInp_pair.2.1, xInp_pair.2.2]
      ext k; fin_cases k <;> (
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, θ_0, wVec, wA, uA, vA, r0]; norm_num; ring)
    have hCB : InCone (θ_0 - ηBatch • g_batch 1 θ_0) := by
      rw [hθB_eq]; obtain ⟨_, hwA, huA, hvA, hul, huh, hvl, hvh⟩ := hθA_eq ▸ hCA
      exact ⟨rfl, hwA, hvA, huA, hvl, hvh, hul, huh⟩
    intro heq
    have hk := congr_fun heq 2
    rw [epochStep_two, epochStep_two] at hk
    have hg_r : g_rev 0 θ_0 = g_batch 1 θ_0 ∧ ∀ θ, g_rev 1 θ = g_batch 0 θ :=
      ⟨by dsimp only [g_rev]; simp only [↓reduceIte],
       fun θ => by dsimp only [g_rev]; simp only [one_ne_zero, ↓reduceIte]⟩
    rw [hg_r.1, hg_r.2] at hk
    change ((θ_0 - ηBatch • g_batch 0 θ_0) -
        ηBatch • batchGrad witnessPartition8 (fun i => gRaw i (θ_0 - ηBatch • g_batch 0 θ_0)) 1) 2 =
      ((θ_0 - ηBatch • g_batch 1 θ_0) -
        ηBatch • batchGrad witnessPartition8 (fun i => gRaw i (θ_0 - ηBatch • g_batch 1 θ_0)) 0) 2 at hk
    rw [batchGrad_gRaw_eq 1 _, batchGrad_gRaw_eq 0 _] at hk; simp only [one_ne_zero, ↓reduceIte] at hk
    rw [gRaw_eq_of_inCone 4 hCA, gRaw_eq_of_inCone 0 hCB, hθA_eq, hθB_eq,
      z1Net_four, z1Net_zero, xInp_pair.2.1, xInp_pair.1.1] at hk
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, wVec] at hk
    have hzA : uA * (1 / 2) + vA * (3 / 2) = 2 + (3 / 2 : ℝ) * ηBatch * r0 := by dsimp only [uA, vA]; ring
    have hzB : vA * (3 / 2) + uA * (1 / 2) = 2 + (3 / 2 : ℝ) * ηBatch * r0 := by dsimp only [uA, vA]; ring
    have hdiff_eq :
        (uA - ηBatch * (-(logisticResidual (wA ^ 2 * (2 + (3 / 2 : ℝ) * ηBatch * r0))) * (wA ^ 2 * (1 / 2)))) -
        (vA - ηBatch * (-(logisticResidual (wA ^ 2 * (2 + (3 / 2 : ℝ) * ηBatch * r0))) * (wA ^ 2 * (3 / 2)))) =
        ηBatch * (r0 - logisticResidual (wA ^ 2 * (2 + (3 / 2 : ℝ) * ηBatch * r0)) * wA ^ 2) := by
      dsimp only [uA, vA]; ring
    change uA - ηBatch * (-(logisticResidual (wA ^ 2 * (uA * (1 / 2) + vA * (3 / 2)))) * (wA ^ 2 * (1 / 2))) =
      vA - ηBatch * (-(logisticResidual (wA ^ 2 * (vA * (3 / 2) + uA * (1 / 2)))) * (wA ^ 2 * (3 / 2))) at hk
    rw [hzA, hzB] at hk
    linarith only [hk, hdiff_eq, mul_pos hη_b_pos (sub_pos.mpr hhol_core)]
  have hL0_gt : (1 / 10 : ℝ) < L_0 := by
    dsimp only [L_0, loss, F_map]; rw [meanCbrtLoss_pair hC0, hf0_pair.1, hf0_pair.2]
    linarith only [dpoLoss_one_two_gt_tenth]
  have hLip : ∀ (j : Fin 2) (θ₁ θ₂ : Fin 4 → ℝ),
      vecNorm (batchGrad witnessPartition8 (fun i => gCone i θ₁) j -
        batchGrad witnessPartition8 (fun i => gCone i θ₂) j) ≤ (92 : ℝ) * vecNorm (θ₁ - θ₂) :=
    fun j θ₁ θ₂ => by
      change vecNorm (gBatchRaw j (piCone θ₁) - gBatchRaw j (piCone θ₂)) ≤ _
      dsimp only [gBatchRaw]; rw [batchGrad_gRaw_eq j _, batchGrad_gRaw_eq j _]
      exact gRaw_cone_lip (if j = 0 then 0 else 4) θ₁ θ₂
  have hSqrtM : Real.sqrt (1 + (5 / 4 : ℝ)) = 3 / 2 := by
    rw [show (1 + 5 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hArr := epoch_nonfrozen_second_jet_ally_arrival (n_out := nOut) (n_in := nIn)
    witnessPartition8 gCone stepRaw θ_0 id StateInv hS0 HMap FMap meanCbrtLoss RGrad JHid GCoh
    ΔFHid (fun _ => 0) ΔFCarry ΔFHol EGrad (fun _ => 0)
    (L_breg := 5) (η_out_ep := ηEp) (η_hid_ep := ηEp) (Λ_out := 3 / 2) (Λ_hid := 5 / 2)
    (C_carry := 128) (R_max := 1) (B_step := 1 / 128) (c_ally := 7 / 6) (ε_ally := 0)
    (L_g := 92) (L_jac := 22) (M_var := 5 / 4) (C_R := 2) (C_g := 4) (by norm_num)
    (fun F => mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => dpoLoss_one_nonneg _))
    meanCbrtLoss_breg hη_ep_pos hη_ep_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by dsimp only [ηEp]; norm_num) (by dsimp only [ηEp]; norm_num)
    (by dsimp only [ηEp]; norm_num) (by dsimp only [ηEp]; norm_num) hLip
    (by rw [max_self]; dsimp only [ηEp]; norm_num)
    (by rw [hSqrtM, max_self]; dsimp only [ηEp]; norm_num)
    (by rw [hSqrtM, max_self]; dsimp only [ηEp]; norm_num) stateInv_step_discharge
  have htraj_rel : ∀ e : ℕ, Nat.rec θ_0 (fun _ θ => stepRaw θ) e = traj e := fun e => by
    induction e with
    | zero => dsimp only [traj, epochTraj]; rfl
    | succ k ih =>
      change stepRaw (Nat.rec θ_0 (fun _ θ => stepRaw θ) k) = epochStep g_batch η_batch (traj k)
      rw [ih, hη_b_eq]; rfl
  have hS_traj : ∀ e : ℕ, StateInv (traj e) := fun e => by
    have h := (hArr.1 e).1; dsimp only at h; rwa [htraj_rel e] at h
  have hmono_traj : ∀ e : ℕ, 0 < e → ∀ k : Fin 4, traj 0 k < traj e k := fun e he => by
    induction e with
    | zero => omega
    | succ m ih =>
      intro k
      have hs := stateInv_epoch_step (hS_traj m) hη_b_pos hη_b_64
      have hnext : ∀ j : Fin 4, traj m j < traj (m + 1) j := fun j => by
        change traj m j < epochStep g_batch η_batch (traj m) j; rw [hη_b_eq, epochStep_two]
        fin_cases j
        · exact hs.2.2.1
        · exact hs.2.2.2.2.2.2.2.2
        · exact hs.2.2.2.2.1
        · exact hs.2.2.2.2.2.2.1
      rcases Nat.eq_zero_or_pos m with rfl | hm <;> [exact hnext k; exact (ih hm k).trans (hnext k)]
  have hArrive_eps : ∀ (ε : ℝ), 0 < ε → let c_ε : ℝ := (ε / (1 + ε)) ^ 2
      ∃ e_star ≤ Nat.ceil (4 * L_0 / (η_out_ep * c_ε + η_hid_ep * c_ally * c_ε)) + 1,
        loss (F_map (traj e_star)) ≤ ε ∧
        4 * L_0 / (η_out_ep * c_ε + η_hid_ep * c_ally * c_ε) < 2 * L_0 / (η_out_ep * c_ε) := by
    intro ε hε; dsimp only
    let c_ε : ℝ := (ε / (1 + ε)) ^ 2
    have hc_pos : 0 < c_ε := by positivity
    obtain ⟨e_star, heE, he_le, _, _, _, _⟩ := hArr.2.2 ε c_ε c_ε hε hc_pos.le hc_pos.le (by positivity)
      (fun θ hS hlt => by
        have hC := inCone_of_stateInv hS; rw [meanCbrtLoss_pair hC] at hlt
        have hpair : ε < dpoLoss 1 (fNet θ 0) ∨ ε < dpoLoss 1 (fNet θ 4) := by
          by_contra hno; push Not at hno; linarith only [hlt, hno.1, hno.2]
        have hsq : c_ε ≤ frobSq ((HMap θ)ᵀ * RGrad (FMap θ)) := by
          rw [HMap_mul_RGrad_eq hC]; dsimp only [frobSq]; simp only [Fin.sum_univ_one, Matrix.of_apply]
          rw [gFullRaw_inCone hC]; dsimp only [wVec, c_ε]
          have hz0 : 2 ≤ z1Net θ 0 := by rw [z1Net_zero]; linarith only [hS.2.2.1, hS.2.2.2.1]
          have hz4 : 2 ≤ z1Net θ 4 := by rw [z1Net_four]; linarith only [hS.2.2.1, hS.2.2.2.1]
          have hsum_ge : 2 * (ε / (1 + ε)) ≤
              logisticResidual (fNet θ 0) * z1Net θ 0 + logisticResidual (fNet θ 4) * z1Net θ 4 := by
            rcases hpair with h0 | h4
            · have hm := mul_le_mul (logisticResidual_ge_of_dpoLoss_gt hε h0) hz0
                (by norm_num) (logisticResidual_bounds _).1.le
              have hn := mul_nonneg (logisticResidual_bounds (fNet θ 4)).1.le (by linarith only [hz4])
              linarith only [hm, hn]
            · have hm := mul_le_mul (logisticResidual_ge_of_dpoLoss_gt hε h4) hz4
                (by norm_num) (logisticResidual_bounds _).1.le
              have hn := mul_nonneg (logisticResidual_bounds (fNet θ 0)).1.le (by linarith only [hz0])
              linarith only [hm, hn]
          have hge : ε / (1 + ε) ≤ (1 / 2 : ℝ) * θ 0 *
              (logisticResidual (fNet θ 0) * z1Net θ 0 + logisticResidual (fNet θ 4) * z1Net θ 4) := by
            have hm2 := mul_le_mul_of_nonneg_left hsum_ge (by linarith only [hS.2.1] : 0 ≤ (1 / 2 : ℝ) * θ 0)
            have hm3 := mul_le_mul_of_nonneg_right (by linarith only [hS.2.1] : (1 : ℝ) ≤ θ 0)
              (by positivity : 0 ≤ ε / (1 + ε))
            linarith only [hm2, hm3]
          nlinarith only [pow_le_pow_left₀ (by positivity) hge 2]
        exact ⟨hsq, hsq⟩)
    dsimp only at he_le; rw [htraj_rel e_star] at he_le; refine ⟨e_star, heE, he_le, ?_⟩
    rw [show η_out_ep * c_ε + η_hid_ep * c_ally * c_ε = (13 / 6 : ℝ) * (η_out_ep * c_ε) by
      dsimp only [η_out_ep, η_hid_ep, c_ally]; ring,
      show 4 * L_0 / ((13 / 6 : ℝ) * (η_out_ep * c_ε)) = (24 / 13 : ℝ) * (L_0 / (η_out_ep * c_ε)) by ring,
      show 2 * L_0 / (η_out_ep * c_ε) = 2 * (L_0 / (η_out_ep * c_ε)) by ring]
    exact mul_lt_mul_of_pos_right (by norm_num) (div_pos (by linarith only [hL0_gt]) (mul_pos hη_ep_pos hc_pos))
  obtain ⟨e_star, heE, he_le, hsp⟩ := hArrive_eps (1 / 10) (by norm_num)
  rw [show ((1 / 10 : ℝ) / (1 + 1 / 10)) ^ 2 = c_out by dsimp only [c_out]; norm_num] at heE hsp
  have he_pos : 0 < e_star := by
    by_contra h0
    have hz : e_star = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
    subst hz
    rw [show loss (F_map (traj 0)) = L_0 from rfl] at he_le
    linarith only [hL0_gt, he_le]
  refine ⟨fun _ _ => rfl, meanCbrtLoss_raw, hAlign, hCarry_pos, hpart, hhol_ne, hrev_ne, hL0_gt,
    ⟨e_star, heE, he_le, fun k => sub_pos.mpr (hmono_traj e_star he_pos k), hsp⟩, fun M _ => ?_⟩
  let R := 3 * max M 1 + 3
  have hlossR_pos : 0 < dpoLoss 1 (3 * R ^ 3) :=
    Real.log_pos (by linarith only [Real.exp_pos (-1 * (3 * R ^ 3))])
  obtain ⟨e_M, _, hle, _⟩ := hArrive_eps (dpoLoss 1 (3 * R ^ 3) / 4) (by positivity)
  have hSM := hS_traj e_M
  have hCM := inCone_of_stateInv hSM
  dsimp only [loss, F_map] at hle; rw [meanCbrtLoss_pair hCM] at hle
  have hf0_gt : 3 * R ^ 3 < fNet (traj e_M) 0 :=
    dpoLoss_one_lt_implies_gt (by linarith only [hle, hlossR_pos, dpoLoss_one_nonneg (fNet (traj e_M) 4)])
  have hbM := stateInv_bounds hSM
  have hf0_hi : fNet (traj e_M) 0 ≤ 3 * (traj e_M 0) ^ 3 := by
    rw [(inCone_active_eval hCM 0).2.2.2.1]
    have hz0_hi : z1Net (traj e_M) 0 ≤ 3 * traj e_M 0 := by rw [z1Net_zero]; linarith only [hbM.2.1, hbM.2.2.2]
    nlinarith only [hz0_hi, sq_nonneg (traj e_M 0)]
  have hw_gt : R < traj e_M 0 := by
    by_contra hle_w; push Not at hle_w
    linarith only [hf0_gt, hf0_hi, pow_le_pow_left₀ (by linarith only [hSM.2.1]) hle_w 3]
  refine ⟨e_M, fun k => ?_⟩
  have hM1 : M ≤ max M 1 := le_max_left M 1
  have hM2 : 1 ≤ max M 1 := le_max_right M 1
  dsimp only [R] at hw_gt
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    (rw [show traj 0 _ = 1 from rfl]; linarith only [hw_gt, hSM.1, hbM.1, hbM.2.2.1, hM1, hM2])

end
end Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomySecondJetWitness
