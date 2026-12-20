module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.DeterministicEpochHolonomyDescent
public import Paper.Library.CoherentFitting.SpacetimeClosure.NonFrozenSecondJetCoherentAlly

/-! # `EpochHolonomySecondJetAlly` — Coupled Epoch Holonomy & Non-Frozen 2nd-Jet Coherent Ally
Pure `(M2)` (limit-free, derivative-free, measure-free, zero concrete activations, zero Grönwall
exponentials, zero hidden freezing): couples without-replacement `K`-batch epoch partitions
(`EpochPartition`, `epochHolonomyDefect`, `K`-free epoch step rate `η_ep`) with simultaneous
non-frozen 2nd-jet coherent hidden ally descent under `(T2)` bulk secant agreement. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomySecondJetAlly

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm frobInner_le_frobNorm_mul)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNorm_nonneg sq_vecNorm vecNorm_smul)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
  (frobInner frobSq_nonneg)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (frobSq_add_le_two frobInner_add_right)
open Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
  (EpochPartition batchGrad fullGrad epochStep epochTraj epochHolonomyDefect
   epoch_macro_step_commutator_identity epoch_commutator_multiplicative_bound)
open Paper.Library.CoherentFitting.SpacetimeClosure.NonFrozenSecondJetCoherentAlly
  (frobNorm second_jet_t2_secant_agreement_ally_one_step)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Coupled One-Epoch Non-Frozen 2nd-Jet Ally Descent -/

/-- **One-Epoch Coupled Holonomy & Non-Frozen 2nd-Jet Ally Descent**:
over one without-replacement `K`-batch epoch (`P : EpochPartition N K B_sz`) with `K`-free epoch
rates `(η_out_ep, η_hid_ep)` and `η_ep = max η_out_ep η_hid_ep` (batch step `η_ep / K`), splits
the logit update into readout, `(T2)` symmetric-secant ally, 2nd-jet Carry, bulk secant error
`ΔF_sec_err`, and Lévy-area defect `ΔF_hol`. Yields `1 / 4`-rate ally descent and recovers the
`1 / 2`-rate law at `ε_ally = 0 ∧ ΔF_hol = 0`. -/
theorem epoch_nonfrozen_second_jet_ally_one_step {N K B_sz p m C L : ℕ} {n_out n_in : Fin L → ℕ}
    (P : EpochPartition N K B_sz) (g_samp : Fin N → (Fin p → ℝ) → (Fin p → ℝ)) (θ_0 : Fin p → ℝ)
    (loss : Matrix (Fin N) (Fin C) ℝ → ℝ) (F R : Matrix (Fin N) (Fin C) ℝ) (H : Matrix (Fin N) (Fin m) ℝ)
    (J_hid : ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (n_in ℓ)) ℝ → Matrix (Fin N) (Fin C) ℝ)
    (g_coh : ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (n_in ℓ)) ℝ)
    (ΔF_hid_true ΔF_sec_err ΔF_carry ΔF_hol : Matrix (Fin N) (Fin C) ℝ)
    {L_breg η_out_ep η_hid_ep Λ_out Λ_hid C_carry R_max B_step c_ally E_grad ε_ally G_hid
     L_g L_jac M_var C_R C_g : ℝ}
    (hL_breg : 0 ≤ L_breg) (hη_out : 0 < η_out_ep) (hη_hid : 0 < η_hid_ep) (hC_carry : 0 ≤ C_carry)
    (hc_ally : 0 ≤ c_ally) (hE_grad_nn : 0 ≤ E_grad) (hLg : 0 ≤ L_g) (hL_jac : 0 ≤ L_jac)
    (hM_var : 0 ≤ M_var) (hC_R : 0 ≤ C_R)
    (hBreg : ∀ Δ : Matrix (Fin N) (Fin C) ℝ, loss (F + Δ) ≤ loss F + frobInner R Δ + (L_breg / 2) * frobSq Δ)
    (hOp_out : frobSq (H * (Hᵀ * R)) ≤ Λ_out ^ 2 * frobSq (Hᵀ * R))
    (hAdj : ∀ ℓ : Fin L, frobInner R (J_hid ℓ (g_coh ℓ)) = frobSq (g_coh ℓ))
    (hOp_hid : ∀ ℓ : Fin L, frobSq (J_hid ℓ (g_coh ℓ)) ≤ Λ_hid ^ 2 * frobSq (g_coh ℓ))
    (hR_bound : frobNorm R ≤ R_max) (hStep_cap : ∑ ℓ : Fin L, η_hid_ep * frobNorm (g_coh ℓ) ≤ B_step)
    (hCarry_bound : frobNorm ΔF_carry ≤ C_carry * (∑ ℓ : Fin L, η_hid_ep * frobNorm (g_coh ℓ)) ^ 2)
    (hCarry_lin_budget : R_max * C_carry * ((L : ℝ) * η_hid_ep) ≤ 1 / 8)
    (hOut_curv : 4 * L_breg * η_out_ep * Λ_out ^ 2 ≤ 3 / 16)
    (hHid_curv : 4 * L_breg * Λ_hid ^ 2 * ((L : ℝ) * η_hid_ep) ≤ 1 / 8)
    (hCarry_curv : 4 * L_breg * (C_carry * B_step) ^ 2 * ((L : ℝ) * η_hid_ep) ≤ 1 / 16)
    (hSplit : ΔF_hid_true = (∑ ℓ : Fin L, (-η_hid_ep) • J_hid ℓ (g_coh ℓ)) + ΔF_sec_err)
    (hAlly_floor : c_ally * E_grad ≤ ∑ ℓ : Fin L, frobSq (g_coh ℓ))
    (hSec_err : frobNorm ΔF_sec_err ≤ ε_ally * G_hid)
    (hSec_lin : R_max * (ε_ally * G_hid) ≤ (1 / 8 : ℝ) * (η_hid_ep * c_ally * E_grad))
    (hSec_quad : 4 * L_breg * (ε_ally * G_hid) ^ 2 ≤ (1 / 16 : ℝ) * (η_hid_ep * c_ally * E_grad))
    (hLip : ∀ (j : Fin K) (θ₁ θ₂ : Fin p → ℝ),
      vecNorm (batchGrad P (fun i => g_samp i θ₁) j - batchGrad P (fun i => g_samp i θ₂) j) ≤
        L_g * vecNorm (θ₁ - θ₂))
    (hvar : (∑ j : Fin K, vecNormSq (batchGrad P (fun i => g_samp i θ_0) j)) ≤
      (K : ℝ) * (1 + M_var) * vecNormSq (fullGrad (fun i => g_samp i θ_0)))
    (hHol_boot : max η_out_ep η_hid_ep * L_g ≤ 1 / 2)
    (hHol_push : frobNorm ΔF_hol ≤ L_jac * vecNorm ((max η_out_ep η_hid_ep / (K : ℝ)) •
      epochHolonomyDefect (fun j θ => batchGrad P (fun i => g_samp i θ) j)
        (max η_out_ep η_hid_ep / (K : ℝ)) θ_0))
    (hR_coerc : frobNorm R ≤ C_R * vecNorm (fullGrad (fun i => g_samp i θ_0)))
    (hGrad_to_E : max η_out_ep η_hid_ep * vecNormSq (fullGrad (fun i => g_samp i θ_0)) ≤
      C_g * (η_out_ep * frobSq (Hᵀ * R) + η_hid_ep * c_ally * E_grad))
    (hHol_lin_budget : C_R * (2 * L_jac * L_g * Real.sqrt (1 + M_var)) * C_g * max η_out_ep η_hid_ep ≤ 1 / 8)
    (hHol_quad_budget :
      L_breg * (2 * L_jac * L_g * Real.sqrt (1 + M_var)) ^ 2 * C_g * (max η_out_ep η_hid_ep) ^ 3 ≤ 1 / 8) :
    let η_ep := max η_out_ep η_hid_ep
    let g_batch : Fin K → (Fin p → ℝ) → (Fin p → ℝ) := fun j θ => batchGrad P (fun i => g_samp i θ) j
    let g_full : (Fin p → ℝ) → (Fin p → ℝ) := fun θ => fullGrad (fun i => g_samp i θ)
    let g_out := Hᵀ * R
    let ΔF_out := (-η_out_ep) • (H * g_out)
    let ΔF_hid_sym := ∑ ℓ : Fin L, (-η_hid_ep) • J_hid ℓ (g_coh ℓ)
    let E_tot := η_out_ep * frobSq g_out + ∑ ℓ : Fin L, η_hid_ep * frobSq (g_coh ℓ)
    let E_ally := η_out_ep * frobSq g_out + η_hid_ep * c_ally * E_grad
    let L_hol := 2 * L_jac * L_g * Real.sqrt (1 + M_var)
    epochStep g_batch (η_ep / (K : ℝ)) θ_0 - θ_0 =
      -η_ep • g_full θ_0 - (η_ep / (K : ℝ)) • epochHolonomyDefect g_batch (η_ep / (K : ℝ)) θ_0 ∧
    frobNorm ΔF_hol ≤ L_hol * η_ep ^ 2 * vecNorm (g_full θ_0) ∧
    frobInner R ΔF_hid_sym ≤ -η_hid_ep * c_ally * E_grad ∧
    loss (F + (ΔF_out + ΔF_hid_true + ΔF_carry + ΔF_hol)) ≤ loss F - (1 / 4 : ℝ) * E_tot ∧
    loss (F + (ΔF_out + ΔF_hid_true + ΔF_carry + ΔF_hol)) ≤ loss F - (1 / 4 : ℝ) * E_ally ∧
    (ε_ally = 0 → ΔF_hol = 0 → ΔF_sec_err = 0 ∧ ΔF_hid_true = ΔF_hid_sym ∧
      loss (F + (ΔF_out + ΔF_hid_true + ΔF_carry + ΔF_hol)) ≤ loss F - (1 / 2 : ℝ) * E_ally) := by
  intro η_ep g_batch g_full g_out ΔF_out ΔF_hid_sym E_tot E_ally L_hol
  have hK_nat : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one P.hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_nat
  have hη_ep_pos : 0 < η_ep := lt_of_lt_of_le hη_out (le_max_left _ _)
  have hη_batch_nn : 0 ≤ η_ep / (K : ℝ) := div_nonneg hη_ep_pos.le hK_pos.le
  have hK_mul : (K : ℝ) * (η_ep / (K : ℝ)) = η_ep := mul_div_cancel₀ η_ep hK_pos.ne'
  have hMacro : epochStep g_batch (η_ep / (K : ℝ)) θ_0 - θ_0 =
      -η_ep • g_full θ_0 - (η_ep / (K : ℝ)) • epochHolonomyDefect g_batch (η_ep / (K : ℝ)) θ_0 := by
    have h := epoch_macro_step_commutator_identity P g_samp (η_ep / (K : ℝ)) θ_0
    rwa [hK_mul] at h
  have hHol_bound : frobNorm ΔF_hol ≤ L_hol * η_ep ^ 2 * vecNorm (g_full θ_0) := by
    have hcm := epoch_commutator_multiplicative_bound P.hK g_batch g_full θ_0
      hη_ep_pos.le hLg hM_var hHol_boot hLip hvar
    have hsm : vecNorm ((η_ep / (K : ℝ)) • epochHolonomyDefect g_batch (η_ep / (K : ℝ)) θ_0) ≤
        2 * L_g * η_ep ^ 2 * Real.sqrt (1 + M_var) * vecNorm (g_full θ_0) := by
      rw [vecNorm_smul, abs_of_nonneg hη_batch_nn]
      have hm := mul_le_mul_of_nonneg_left hcm hη_batch_nn
      have hre : (η_ep / (K : ℝ)) * (2 * L_g * η_ep * (K : ℝ) * Real.sqrt (1 + M_var) * vecNorm (g_full θ_0)) =
          2 * L_g * η_ep * ((K : ℝ) * (η_ep / (K : ℝ))) * Real.sqrt (1 + M_var) * vecNorm (g_full θ_0) := by
        ring
      rw [hre, hK_mul] at hm
      exact hm.trans_eq (by ring)
    exact hHol_push.trans ((mul_le_mul_of_nonneg_left hsm hL_jac).trans_eq (by dsimp only [L_hol]; ring))
  let ΔF_base := ΔF_out + ΔF_hid_true + ΔF_carry
  let loss_base : Matrix (Fin N) (Fin C) ℝ → ℝ :=
    fun M => loss F + frobInner R (M - F) + L_breg * frobSq (M - F)
  have hloss_base_F : loss_base F = loss F := by
    dsimp only [loss_base]
    rw [sub_self]
    unfold frobInner frobSq
    simp
  have hBreg_base : ∀ Δ : Matrix (Fin N) (Fin C) ℝ,
      loss_base (F + Δ) ≤ loss_base F + frobInner R Δ + (2 * L_breg / 2) * frobSq Δ := fun Δ => by
    rw [hloss_base_F]
    dsimp only [loss_base]
    rw [add_sub_cancel_left]
    exact le_of_eq (by ring)
  have hBase := second_jet_t2_secant_agreement_ally_one_step loss_base F R H J_hid g_coh
    ΔF_hid_true ΔF_sec_err ΔF_carry (L_breg := 2 * L_breg)
    (by linarith only [hL_breg]) hη_out hη_hid hC_carry hBreg_base hOp_out hAdj hOp_hid hR_bound hStep_cap
    hCarry_bound hCarry_lin_budget (by linarith only [hOut_curv]) (by linarith only [hHid_curv])
    (by linarith only [hCarry_curv]) hSplit hAlly_floor hSec_err hSec_lin (by linarith only [hSec_quad])
  have hE_ally_nn : 0 ≤ E_ally :=
    add_nonneg (mul_nonneg hη_out.le (frobSq_nonneg _)) (mul_nonneg (mul_nonneg hη_hid.le hc_ally) hE_grad_nn)
  have hE_ally_le : E_ally ≤ E_tot := by
    have hA : η_hid_ep * c_ally * E_grad ≤ ∑ ℓ : Fin L, η_hid_ep * frobSq (g_coh ℓ) := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left hAlly_floor hη_hid.le
    dsimp only [E_ally, E_tot]
    linarith only [hA]
  have hHol_in : frobInner R ΔF_hol ≤ (1 / 8 : ℝ) * E_ally := by
    have h1 := (frobInner_le_frobNorm_mul R ΔF_hol).trans
      (mul_le_mul hR_coerc hHol_bound (Real.sqrt_nonneg _) (mul_nonneg hC_R (vecNorm_nonneg _)))
    have h2 : (C_R * vecNorm (g_full θ_0)) * (L_hol * η_ep ^ 2 * vecNorm (g_full θ_0)) =
        (C_R * L_hol * η_ep) * (η_ep * vecNormSq (g_full θ_0)) := by
      rw [← sq_vecNorm (g_full θ_0)]
      ring
    have h3 : (C_R * L_hol * η_ep) * (η_ep * vecNormSq (g_full θ_0)) ≤
        (C_R * L_hol * η_ep) * (C_g * E_ally) :=
      mul_le_mul_of_nonneg_left hGrad_to_E (by dsimp only [L_hol]; positivity)
    have h4 : (C_R * L_hol * η_ep) * (C_g * E_ally) =
        (C_R * (2 * L_jac * L_g * Real.sqrt (1 + M_var)) * C_g * η_ep) * E_ally := by
      dsimp only [L_hol]
      ring
    exact h1.trans (h2.trans_le (h3.trans (h4.trans_le (mul_le_mul_of_nonneg_right hHol_lin_budget hE_ally_nn))))
  have hHol_q : L_breg * frobSq ΔF_hol ≤ (1 / 8 : ℝ) * E_ally := by
    have hsq : frobSq ΔF_hol ≤ (L_hol * η_ep ^ 2 * vecNorm (g_full θ_0)) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hHol_bound 2
      rwa [Real.sq_sqrt (frobSq_nonneg ΔF_hol)] at h
    have h1 := mul_le_mul_of_nonneg_left hsq hL_breg
    have h2 : L_breg * (L_hol * η_ep ^ 2 * vecNorm (g_full θ_0)) ^ 2 =
        (L_breg * L_hol ^ 2 * η_ep ^ 3) * (η_ep * vecNormSq (g_full θ_0)) := by
      rw [mul_pow, mul_pow, sq_vecNorm]
      ring
    have h3 : (L_breg * L_hol ^ 2 * η_ep ^ 3) * (η_ep * vecNormSq (g_full θ_0)) ≤
        (L_breg * L_hol ^ 2 * η_ep ^ 3) * (C_g * E_ally) :=
      mul_le_mul_of_nonneg_left hGrad_to_E (by positivity)
    have h4 : (L_breg * L_hol ^ 2 * η_ep ^ 3) * (C_g * E_ally) =
        (L_breg * (2 * L_jac * L_g * Real.sqrt (1 + M_var)) ^ 2 * C_g * η_ep ^ 3) * E_ally := by
      dsimp only [L_hol]
      ring
    exact h1.trans (h2.trans_le (h3.trans (h4.trans_le (mul_le_mul_of_nonneg_right hHol_quad_budget hE_ally_nn))))
  have hstep_le : loss (F + (ΔF_out + ΔF_hid_true + ΔF_carry + ΔF_hol)) ≤
      loss_base (F + ΔF_base) + frobInner R ΔF_hol + L_breg * frobSq ΔF_hol := by
    have hB := hBreg (ΔF_base + ΔF_hol)
    rw [frobInner_add_right] at hB
    have hsq2 := mul_le_mul_of_nonneg_left (frobSq_add_le_two ΔF_base ΔF_hol)
      (show 0 ≤ L_breg / 2 by linarith only [hL_breg])
    rw [show ΔF_out + ΔF_hid_true + ΔF_carry + ΔF_hol = ΔF_base + ΔF_hol from rfl]
    dsimp only [loss_base]
    rw [add_sub_cancel_left]
    linarith only [hB, hsq2]
  have hBase_drop : loss_base (F + ΔF_base) ≤ loss F - (1 / 2 : ℝ) * E_tot := by
    have h := hBase.2.2.2.1
    rwa [hloss_base_F] at h
  have hDesc_step : loss (F + (ΔF_out + ΔF_hid_true + ΔF_carry + ΔF_hol)) ≤ loss F - (1 / 4 : ℝ) * E_tot := by
    linarith only [hstep_le, hBase_drop, hHol_in, hHol_q, hE_ally_le]
  have hDesc_ally : loss (F + (ΔF_out + ΔF_hid_true + ΔF_carry + ΔF_hol)) ≤ loss F - (1 / 4 : ℝ) * E_ally := by
    linarith only [hDesc_step, hE_ally_le]
  refine ⟨hMacro, hHol_bound, hBase.1, hDesc_step, hDesc_ally, fun hε0 hH0 => ?_⟩
  have hHo1 : 2 * L_breg * η_out_ep * Λ_out ^ 2 ≤ 3 / 16 := by
    linarith only [hOut_curv, mul_nonneg (mul_nonneg hL_breg hη_out.le) (sq_nonneg Λ_out)]
  have hHh1 : 2 * L_breg * Λ_hid ^ 2 * ((L : ℝ) * η_hid_ep) ≤ 1 / 8 := by
    linarith only [hHid_curv, mul_nonneg (mul_nonneg hL_breg (sq_nonneg Λ_hid))
      (mul_nonneg (Nat.cast_nonneg L) hη_hid.le)]
  have hHc1 : 2 * L_breg * (C_carry * B_step) ^ 2 * ((L : ℝ) * η_hid_ep) ≤ 1 / 16 := by
    linarith only [hCarry_curv, mul_nonneg (mul_nonneg hL_breg (sq_nonneg (C_carry * B_step)))
      (mul_nonneg (Nat.cast_nonneg L) hη_hid.le)]
  have hHs1 : 2 * L_breg * (ε_ally * G_hid) ^ 2 ≤ (1 / 16 : ℝ) * (η_hid_ep * c_ally * E_grad) := by
    linarith only [hSec_quad, mul_nonneg hL_breg (sq_nonneg (ε_ally * G_hid))]
  have hRecov := second_jet_t2_secant_agreement_ally_one_step loss F R H J_hid g_coh
    ΔF_hid_true ΔF_sec_err ΔF_carry (L_breg := L_breg) hL_breg hη_out hη_hid hC_carry hBreg hOp_out hAdj
    hOp_hid hR_bound hStep_cap hCarry_bound hCarry_lin_budget hHo1 hHh1 hHc1 hSplit hAlly_floor hSec_err
    hSec_lin hHs1
  exact ⟨(hRecov.2.1 hε0).1, (hRecov.2.1 hε0).2, by rw [hH0, add_zero]; exact hRecov.2.2.2.2⟩

/-! ## Section 2 — Finite-Epoch Arrival with Constant `ε_goal`-Free Rates -/

private lemma bregman_quarter_arrival {loss_t E_t : ℕ → ℝ} (hnn : ∀ e, 0 ≤ loss_t e)
    (hdrop : ∀ e, loss_t (e + 1) ≤ loss_t e - (1 / 4 : ℝ) * E_t e) :
    (∀ T : ℕ, ∑ s ∈ Finset.range T, E_t s ≤ 4 * loss_t 0) ∧
    (∀ {ε_goal c_step : ℝ}, 0 < c_step → (∀ e, ε_goal < loss_t e → c_step ≤ E_t e) →
      ∃ e_star ≤ Nat.ceil (4 * loss_t 0 / c_step) + 1,
        loss_t e_star ≤ ε_goal ∧ ∀ e < e_star, ε_goal < loss_t e) := by
  have hTele : ∀ T : ℕ, loss_t T + (1 / 4 : ℝ) * (∑ s ∈ Finset.range T, E_t s) ≤ loss_t 0 := fun T => by
    induction T with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, hdrop k]
  have hQuench : ∀ T : ℕ, ∑ s ∈ Finset.range T, E_t s ≤ 4 * loss_t 0 := fun T => by
    linarith only [hTele T, hnn T]
  refine ⟨hQuench, fun {ε_goal c_step} hc hFloor => ?_⟩
  let E_max : ℕ := Nat.ceil (4 * loss_t 0 / c_step) + 1
  have hex : ∃ e ≤ E_max, loss_t e ≤ ε_goal := by
    by_contra hno
    push Not at hno
    have hsum_lb : (E_max : ℝ) * c_step ≤ ∑ s ∈ Finset.range E_max, E_t s := by
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum fun s (hs : s ∈ Finset.range E_max) =>
          hFloor s (hno s (Finset.mem_range.mp hs).le)
    have hceil : 4 * loss_t 0 / c_step < (E_max : ℝ) := by
      have h := Nat.le_ceil (4 * loss_t 0 / c_step)
      push_cast [E_max]
      linarith only [h]
    linarith only [hQuench E_max, hsum_lb, (div_lt_iff₀ hc).mp hceil]
  classical
  obtain ⟨e_arr, heE, he_le⟩ := hex
  have hexP : ∃ e, loss_t e ≤ ε_goal := ⟨e_arr, he_le⟩
  exact ⟨Nat.find hexP, (Nat.find_min' hexP he_le).trans heE, Nat.find_spec hexP,
    fun e he => lt_of_not_ge (Nat.find_min hexP he)⟩

/-- **Finite-Epoch Coupled Holonomy & Non-Frozen 2nd-Jet Ally Arrival (`Nat.rec`)**:
ONE constant `ε_goal`-free, `K`-free epoch step pair `(η_out_ep, η_hid_ep)` iterated along
`traj e = Nat.rec θ_0 (fun _ θ => step θ) e` yields exact `epochTraj` tracking, cumulative Bregman
energy `≤ 4 L_0`, arrival `e_star ≤ ⌈4 L_0 / (η_out_ep c_out + η_hid_ep c_ally c_hid)⌉ + 1`, and
strict speedup over frozen-hidden readout-only descent whenever `0 < η_hid_ep * c_ally * c_hid`. -/
theorem epoch_nonfrozen_second_jet_ally_arrival {N K B_sz p m C L : ℕ} {n_out n_in : Fin L → ℕ} {Θ : Type*}
    (P : EpochPartition N K B_sz) (g_samp : Fin N → (Fin p → ℝ) → (Fin p → ℝ))
    (step : Θ → Θ) (θ_0 : Θ) (θ_param : Θ → (Fin p → ℝ)) (StateInv : Θ → Prop) (hState0 : StateInv θ_0)
    (H_map : Θ → Matrix (Fin N) (Fin m) ℝ) (F_map : Θ → Matrix (Fin N) (Fin C) ℝ)
    (loss : Matrix (Fin N) (Fin C) ℝ → ℝ) (R_grad : Matrix (Fin N) (Fin C) ℝ → Matrix (Fin N) (Fin C) ℝ)
    (J_hid : Θ → ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (n_in ℓ)) ℝ → Matrix (Fin N) (Fin C) ℝ)
    (g_coh : Θ → ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (n_in ℓ)) ℝ)
    (ΔF_hid_true ΔF_sec_err ΔF_carry ΔF_hol : Θ → Matrix (Fin N) (Fin C) ℝ) (E_grad G_hid : Θ → ℝ)
    {L_breg η_out_ep η_hid_ep Λ_out Λ_hid C_carry R_max B_step c_ally ε_ally L_g L_jac M_var C_R C_g : ℝ}
    (hL_breg : 0 ≤ L_breg) (hLoss_nn : ∀ F, 0 ≤ loss F)
    (hBreg_loss : ∀ F Δ, loss (F + Δ) ≤ loss F + frobInner (R_grad F) Δ + (L_breg / 2) * frobSq Δ)
    (hη_out : 0 < η_out_ep) (hη_hid : 0 < η_hid_ep) (hC_carry : 0 ≤ C_carry) (hc_ally : 0 ≤ c_ally)
    (hLg : 0 ≤ L_g) (hL_jac : 0 ≤ L_jac) (hM_var : 0 ≤ M_var) (hC_R : 0 ≤ C_R)
    (hCarry_lin_budget : R_max * C_carry * ((L : ℝ) * η_hid_ep) ≤ 1 / 8)
    (hOut_curv : 4 * L_breg * η_out_ep * Λ_out ^ 2 ≤ 3 / 16)
    (hHid_curv : 4 * L_breg * Λ_hid ^ 2 * ((L : ℝ) * η_hid_ep) ≤ 1 / 8)
    (hCarry_curv : 4 * L_breg * (C_carry * B_step) ^ 2 * ((L : ℝ) * η_hid_ep) ≤ 1 / 16)
    (hLip : ∀ (j : Fin K) (θ₁ θ₂ : Fin p → ℝ),
      vecNorm (batchGrad P (fun i => g_samp i θ₁) j - batchGrad P (fun i => g_samp i θ₂) j) ≤
        L_g * vecNorm (θ₁ - θ₂))
    (hHol_boot : max η_out_ep η_hid_ep * L_g ≤ 1 / 2)
    (hHol_lin_budget : C_R * (2 * L_jac * L_g * Real.sqrt (1 + M_var)) * C_g * max η_out_ep η_hid_ep ≤ 1 / 8)
    (hHol_quad_budget :
      L_breg * (2 * L_jac * L_g * Real.sqrt (1 + M_var)) ^ 2 * C_g * (max η_out_ep η_hid_ep) ^ 3 ≤ 1 / 8)
    (hStep_inv : ∀ θ, StateInv θ →
      let η_ep := max η_out_ep η_hid_ep
      let g_batch : Fin K → (Fin p → ℝ) → (Fin p → ℝ) := fun j u => batchGrad P (fun i => g_samp i u) j
      let g_full : (Fin p → ℝ) → (Fin p → ℝ) := fun u => fullGrad (fun i => g_samp i u)
      let R := R_grad (F_map θ)
      let g_o := (H_map θ)ᵀ * R
      StateInv (step θ) ∧ θ_param (step θ) = epochStep g_batch (η_ep / (K : ℝ)) (θ_param θ) ∧
      F_map (step θ) = F_map θ + ((-η_out_ep) • (H_map θ * g_o) + ΔF_hid_true θ + ΔF_carry θ + ΔF_hol θ) ∧
      0 ≤ E_grad θ ∧ frobSq (H_map θ * g_o) ≤ Λ_out ^ 2 * frobSq g_o ∧
      (∀ ℓ : Fin L, frobInner R (J_hid θ ℓ (g_coh θ ℓ)) = frobSq (g_coh θ ℓ)) ∧
      (∀ ℓ : Fin L, frobSq (J_hid θ ℓ (g_coh θ ℓ)) ≤ Λ_hid ^ 2 * frobSq (g_coh θ ℓ)) ∧
      frobNorm R ≤ R_max ∧ ∑ ℓ : Fin L, η_hid_ep * frobNorm (g_coh θ ℓ) ≤ B_step ∧
      frobNorm (ΔF_carry θ) ≤ C_carry * (∑ ℓ : Fin L, η_hid_ep * frobNorm (g_coh θ ℓ)) ^ 2 ∧
      ΔF_hid_true θ = (∑ ℓ : Fin L, (-η_hid_ep) • J_hid θ ℓ (g_coh θ ℓ)) + ΔF_sec_err θ ∧
      c_ally * E_grad θ ≤ ∑ ℓ : Fin L, frobSq (g_coh θ ℓ) ∧ frobNorm (ΔF_sec_err θ) ≤ ε_ally * G_hid θ ∧
      R_max * (ε_ally * G_hid θ) ≤ (1 / 8 : ℝ) * (η_hid_ep * c_ally * E_grad θ) ∧
      4 * L_breg * (ε_ally * G_hid θ) ^ 2 ≤ (1 / 16 : ℝ) * (η_hid_ep * c_ally * E_grad θ) ∧
      (∑ j : Fin K, vecNormSq (g_batch j (θ_param θ))) ≤
        (K : ℝ) * (1 + M_var) * vecNormSq (g_full (θ_param θ)) ∧
      frobNorm (ΔF_hol θ) ≤ L_jac * vecNorm ((η_ep / (K : ℝ)) •
        epochHolonomyDefect g_batch (η_ep / (K : ℝ)) (θ_param θ)) ∧
      frobNorm R ≤ C_R * vecNorm (g_full (θ_param θ)) ∧
      η_ep * vecNormSq (g_full (θ_param θ)) ≤
        C_g * (η_out_ep * frobSq g_o + η_hid_ep * c_ally * E_grad θ)) :
    let η_ep := max η_out_ep η_hid_ep
    let g_batch : Fin K → (Fin p → ℝ) → (Fin p → ℝ) := fun j u => batchGrad P (fun i => g_samp i u) j
    let traj : ℕ → Θ := fun e => Nat.rec θ_0 (fun _ θ => step θ) e
    let L_0 := loss (F_map θ_0)
    let g_out := fun e => (H_map (traj e))ᵀ * R_grad (F_map (traj e))
    let E_ally := fun e => η_out_ep * frobSq (g_out e) + η_hid_ep * c_ally * E_grad (traj e)
    (∀ e : ℕ, StateInv (traj e) ∧ θ_param (traj e) = epochTraj g_batch (η_ep / (K : ℝ)) (θ_param θ_0) e ∧
      loss (F_map (traj (e + 1))) ≤ loss (F_map (traj e)) - (1 / 4 : ℝ) * E_ally e) ∧
    (∀ T : ℕ, ∑ s ∈ Finset.range T, E_ally s ≤ 4 * L_0) ∧
    (∀ (ε_goal c_out c_hid : ℝ), 0 < ε_goal → 0 ≤ c_out → 0 ≤ c_hid →
      0 < η_out_ep * c_out + η_hid_ep * c_ally * c_hid →
      (∀ θ, StateInv θ → ε_goal < loss (F_map θ) →
        c_out ≤ frobSq ((H_map θ)ᵀ * R_grad (F_map θ)) ∧ c_hid ≤ E_grad θ) →
      ∃ e_star ≤ Nat.ceil (4 * L_0 / (η_out_ep * c_out + η_hid_ep * c_ally * c_hid)) + 1,
        loss (F_map (traj e_star)) ≤ ε_goal ∧ (∀ e < e_star, ε_goal < loss (F_map (traj e))) ∧
        ∑ s ∈ Finset.range e_star, E_ally s ≤ 4 * L_0 ∧
        (∀ ℓ : Fin L, ∑ s ∈ Finset.range e_star, η_hid_ep * frobSq (g_coh (traj s) ℓ) ≤ 4 * L_0) ∧
        (0 < c_out → 0 < η_hid_ep * c_ally * c_hid → 0 < L_0 →
          4 * L_0 / (η_out_ep * c_out + η_hid_ep * c_ally * c_hid) < 4 * L_0 / (η_out_ep * c_out))) := by
  intro η_ep g_batch traj L_0 g_out E_ally
  let E_step := fun e => η_out_ep * frobSq (g_out e) + ∑ ℓ : Fin L, η_hid_ep * frobSq (g_coh (traj e) ℓ)
  have hInv : ∀ e : ℕ, StateInv (traj e) :=
    fun e => Nat.rec hState0 (fun k ih => (hStep_inv (traj k) ih).1) e
  have hParam : ∀ e : ℕ, θ_param (traj e) = epochTraj g_batch (η_ep / (K : ℝ)) (θ_param θ_0) e :=
    fun e => Nat.rec rfl (fun k ih => by
      change θ_param (step (traj k)) = epochStep g_batch (η_ep / (K : ℝ)) _
      rw [(hStep_inv (traj k) (hInv k)).2.1, ih]) e
  have hDrops : ∀ e : ℕ,
      loss (F_map (traj (e + 1))) ≤ loss (F_map (traj e)) - (1 / 4 : ℝ) * E_step e ∧
      loss (F_map (traj (e + 1))) ≤ loss (F_map (traj e)) - (1 / 4 : ℝ) * E_ally e := fun e => by
    obtain ⟨_, _, hF_eq, hEg_nn, hOp_o, hAdj, hOp_h, hRb, hSc, hCb, hSp, hAf,
      hSe, hSl, hSq, hvr, hHp, hRc, hGE⟩ := hStep_inv (traj e) (hInv e)
    have h1 := epoch_nonfrozen_second_jet_ally_one_step P g_samp (θ_param (traj e)) loss
      (F_map (traj e)) (R_grad (F_map (traj e))) (H_map (traj e)) (J_hid (traj e))
      (g_coh (traj e)) (ΔF_hid_true (traj e)) (ΔF_sec_err (traj e)) (ΔF_carry (traj e))
      (ΔF_hol (traj e)) hL_breg hη_out hη_hid hC_carry hc_ally hEg_nn hLg hL_jac hM_var hC_R
      (hBreg_loss (F_map (traj e))) hOp_o hAdj hOp_h hRb hSc hCb hCarry_lin_budget
      hOut_curv hHid_curv hCarry_curv hSp hAf hSe hSl hSq hLip hvr hHol_boot hHp hRc hGE
      hHol_lin_budget hHol_quad_budget
    change loss (F_map (step (traj e))) ≤ _ ∧ loss (F_map (step (traj e))) ≤ _
    rw [hF_eq]
    exact ⟨h1.2.2.2.1, h1.2.2.2.2.1⟩
  obtain ⟨hQuench_step, _⟩ :=
    bregman_quarter_arrival (fun e => hLoss_nn (F_map (traj e))) (fun e => (hDrops e).1)
  obtain ⟨hQuench_ally, hArr⟩ :=
    bregman_quarter_arrival (fun e => hLoss_nn (F_map (traj e))) (fun e => (hDrops e).2)
  refine ⟨fun e => ⟨hInv e, hParam e, (hDrops e).2⟩, hQuench_ally,
    fun ε_goal c_out c_hid _ _ _ hc_pos hFloor => ?_⟩
  obtain ⟨e_star, heE, he_le, he_min⟩ := hArr hc_pos (fun e hlt => by
    obtain ⟨ho, hh⟩ := hFloor (traj e) (hInv e) hlt
    dsimp only [E_ally]
    linarith only [mul_le_mul_of_nonneg_left ho hη_out.le,
      mul_le_mul_of_nonneg_left hh (mul_nonneg hη_hid.le hc_ally)])
  refine ⟨e_star, heE, he_le, he_min, hQuench_ally e_star, fun ℓ =>
    (Finset.sum_le_sum fun s _ => ?_).trans (hQuench_step e_star),
    fun hco hch hL0 => div_lt_div_of_pos_left (by linarith only [hL0]) (mul_pos hη_out hco)
      (by linarith only [hch])⟩
  have hs := Finset.single_le_sum
    (fun j _ => mul_nonneg hη_hid.le (frobSq_nonneg (g_coh (traj s) j))) (Finset.mem_univ ℓ)
  dsimp only [E_step]
  linarith only [hs, mul_nonneg hη_out.le (frobSq_nonneg (g_out s))]

end
end Paper.Library.CoherentFitting.SpacetimeClosure.EpochHolonomySecondJetAlly
