module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCWitness.ValleyDataBasis

/-!
# `GeneralNCWitness.Phase1Init`

General `(N = K * C, C ≥ 2, K ≥ 1, D_perp ≥ 0, k : ℕ)` Phase-I bare-MLP initialization witness
(`generalNCInit_phase1`): constructs `θ_0 : BareMLPParam k (C + 1) (C + K) C` with `0 < frobSq θ_0.W₁`,
`(1 / 4 : ℝ) < bareMLPEmpCELoss W.σ θ_0 X y`, strict Step-1 non-lazy displacement `0 < Δ_1`,
exact zero transverse leak (`δ_0 = 0`) at `θ_1`, and closed-form active-shell coercivity `μ_act > 0`.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCNonlazyWitness

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss (infoNCEProb infoNCEGrad)
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
  (m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
open Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure

noncomputable section
set_option autoImplicit false

lemma generalNCInit_phase1 (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) (k C K : ℕ) (hC : 2 ≤ C) (hK : 1 ≤ K) (D_perp : ℝ) :
    let X := generalNCData (K := K) hC D_perp
    let y := generalNCLabel (K := K) hC
    let U := generalNCValleyBasis (K := K) hC
    ∃ θ_0 : BareMLPParam k (C + 1) (C + K) C,
      let θ_1 := bareMLPCESGDTraj W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0 1
      0 < frobSq θ_0.W₁ ∧
      (1 / 4 : ℝ) < bareMLPEmpCELoss W.σ θ_0 X y ∧
      (∃ Δ_1 : ℝ, 0 < Δ_1 ∧ Δ_1 ≤ Real.sqrt (frobSq (θ_1.W₁ - θ_0.W₁))) ∧
      (∀ Z : Matrix (Fin (K * C)) (Fin C) ℝ,
        frobSq ((((1 / Real.sqrt ((K * C : ℕ) : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1) -
          U * (Uᵀ * ((1 / Real.sqrt ((K * C : ℕ) : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1)))ᵀ * Z) ≤
          (0 : ℝ) ^ 2 * frobSq Z) ∧
      (∃ μ_act : ℝ, 0 < μ_act ∧ ∀ v : Fin C → ℝ, μ_act * (v ⬝ᵥ v) ≤
        ((Uᵀ * ((1 / Real.sqrt ((K * C : ℕ) : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1))ᵀ *ᵥ v) ⬝ᵥ
        ((Uᵀ * ((1 / Real.sqrt ((K * C : ℕ) : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1))ᵀ *ᵥ v)) := by
  intro X y U
  obtain ⟨hΔ_pos, hw_pos, hr_act_pos, _, hgap, _, hball⟩ := m2ActiveCenter_spec W hz_star
  set z_2 := m2ActiveCenter W hz_star
  set w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
  set r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
  set s_0 := (W.σ (z_2 + W.h) + W.σ (z_2 - W.h)) / 2
  set Δ_0 := (W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) / 2
  have hΔ0_pos : 0 < Δ_0 := lt_of_lt_of_le hΔ_pos hgap
  set w_small := 1 / (2 * W.L_σ)
  have hws_pos : 0 < w_small := by dsimp [w_small]; have := W.hL_pos; positivity
  set δ_out := 1 / (4 * (|W.σ z_2| + W.L_σ * r_act + 1))
  have hδout_pos : 0 < δ_out := by dsimp [δ_out]; have := W.hL_pos; positivity
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hN_pos : (0 : ℝ) < ((K * C : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  have hy_idx : ∀ (c : Fin C) (j : Fin K), y (generalNCValleyIdx c j) = c := generalNCLabel_idx hC
  let c0 : Fin C := ⟨0, by omega⟩
  let θ_0 : BareMLPParam k (C + 1) (C + K) C :=
    { W₁ := Matrix.of fun i r =>
        Fin.lastCases
          (Fin.addCases (fun c' => if c' = c0 then r_act else 0) (fun _ => 0) r)
          (fun c => Fin.addCases (fun c' => if c = c' then 2 * W.h else 0) (fun _ => 0) r) i
      b₁ := Fin.snoc (fun _ : Fin C => z_2 - W.h) z_2
      W_hid := fun _ => Matrix.of fun i j =>
        if i = j then Fin.lastCases w_small (fun _ => W.h / Δ_0) i else 0
      b_hid := fun _ =>
        Fin.snoc (fun _ : Fin C => z_2 - (W.h / Δ_0) * s_0) (z_2 - w_small * W.σ z_2)
      W_out := Matrix.of fun c j => if j = Fin.last C ∧ c = c0 then δ_out else 0
      b_out := 0 }
  have hstep_pos : (W.h / Δ_0) * W.σ (z_2 + W.h) + (z_2 - (W.h / Δ_0) * s_0) = z_2 + W.h := by
    rw [show W.σ (z_2 + W.h) = s_0 + Δ_0 by dsimp [s_0, Δ_0]; ring]
    field_simp [hΔ0_pos.ne']
    ring
  have hstep_neg : (W.h / Δ_0) * W.σ (z_2 - W.h) + (z_2 - (W.h / Δ_0) * s_0) = z_2 - W.h := by
    rw [show W.σ (z_2 - W.h) = s_0 - Δ_0 by dsimp [s_0, Δ_0]; ring]
    field_simp [hΔ0_pos.ne']
    ring
  let θ_1 := bareMLPCESGDTraj W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0 1
  -- (A) Strictly positive `W₁`
  have hW1_pos : 0 < frobSq θ_0.W₁ := by
    have hentry : θ_0.W₁ (Fin.last C) (Fin.castAdd K c0) = r_act := by simp [θ_0]
    have hle : r_act ^ 2 ≤ frobSq θ_0.W₁ := by
      rw [← hentry]
      unfold frobSq
      refine (Finset.single_le_sum (fun _ _ => sq_nonneg _)
        (Finset.mem_univ (Fin.castAdd K c0))).trans
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ (Fin.last C)))
    exact lt_of_lt_of_le (sq_pos_of_pos hr_act_pos) hle
  -- (B) Exact `W₁ *ᵥ X s` & forward trace of `θ_0`
  have hW1X0_cls : ∀ (s : Fin (K * C)) (c : Fin C),
      (θ_0.W₁ *ᵥ X s) c.castSucc = if c = y s then 2 * W.h else 0 := fun s c => by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, θ_0, Matrix.of_apply,
      Fin.lastCases_castSucc, Fin.addCases_left, Fin.addCases_right, zero_mul,
      Finset.sum_const_zero, add_zero, X, generalNCData]
    rw [Finset.sum_congr rfl fun c' _ => (by
      by_cases h1 : c' = y s <;> simp [y, h1] :
      (if c = c' then 2 * W.h else 0) * (if c' = generalNCLabel hC s then (1 : ℝ) else 0) =
        if c' = y s then (if c = y s then 2 * W.h else 0) else 0)]
    simp
  have hW1X0_last : ∀ s : Fin (K * C),
      (θ_0.W₁ *ᵥ X s) (Fin.last C) = if y s = c0 then r_act else 0 := fun s => by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, θ_0, Matrix.of_apply,
      Fin.lastCases_last, Fin.addCases_left, Fin.addCases_right, zero_mul,
      Finset.sum_const_zero, add_zero, X, generalNCData]
    rw [Finset.sum_congr rfl fun c' _ => (by
      by_cases h1 : c' = c0 <;> simp [y, h1, eq_comm] :
      (if c' = c0 then r_act else 0) * (if c' = generalNCLabel hC s then (1 : ℝ) else 0) =
        if c' = c0 then (if y s = c0 then r_act else 0) else 0)]
    simp
  have hW1X0_eq : ∀ s₁ s₂ : Fin (K * C), y s₁ = y s₂ →
      θ_0.W₁ *ᵥ X s₁ = θ_0.W₁ *ᵥ X s₂ := fun s₁ s₂ hy => by
    ext i
    induction i using Fin.lastCases with
    | last => rw [hW1X0_last, hW1X0_last, hy]
    | cast c => rw [hW1X0_cls, hW1X0_cls, hy]
  have hfwd0 : ∀ (s : Fin (K * C)) (ℓ : Fin (k + 2)),
      (∀ c : Fin C, bareMLPZTrace W.σ θ_0 (X s) ℓ c.castSucc =
        if y s = c then z_2 + W.h else z_2 - W.h) ∧
      |bareMLPZTrace W.σ θ_0 (X s) ℓ (Fin.last C) - z_2| ≤ r_act := fun s => by
    refine Fin.induction ?_ fun j ih => ?_
    · refine ⟨fun c => ?_, ?_⟩
      · rw [bareMLPZTrace_zero, Pi.add_apply, hW1X0_cls]
        simp only [θ_0, Fin.snoc_castSucc]
        by_cases hc : y s = c
        · subst hc; simp; ring
        · have hne : c ≠ y s := fun h => hc h.symm
          simp [hc, hne]
      · rw [bareMLPZTrace_zero, Pi.add_apply, hW1X0_last]
        simp only [θ_0, Fin.snoc_last]
        split_ifs <;> simp [abs_of_pos hr_act_pos, hr_act_pos.le]
    · obtain ⟨ih_cls, ih_last⟩ := ih
      refine ⟨fun c => ?_, ?_⟩
      · rw [bareMLPZTrace_succ, Pi.add_apply]
        have hmv : (θ_0.W_hid j *ᵥ bareMLPHTrace W.σ θ_0 (X s) j.castSucc) c.castSucc =
            (W.h / Δ_0) * bareMLPHTrace W.σ θ_0 (X s) j.castSucc c.castSucc := by
          simp only [Matrix.mulVec, dotProduct, θ_0, Matrix.of_apply, Fin.lastCases_castSucc]
          rw [Finset.sum_congr rfl fun r _ => (by
            by_cases hr : r = c.castSucc
            · subst hr; simp [θ_0]
            · simp [hr, eq_comm] :
            (if c.castSucc = r then W.h / Δ_0 else 0) * bareMLPHTrace W.σ θ_0 (X s) j.castSucc r =
              if r = c.castSucc then
                (W.h / Δ_0) * bareMLPHTrace W.σ θ_0 (X s) j.castSucc c.castSucc else 0)]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rfl
        rw [hmv]
        simp only [θ_0, Fin.snoc_castSucc, bareMLPHTrace, ih_cls c]
        split_ifs
        · exact hstep_pos
        · exact hstep_neg
      · rw [bareMLPZTrace_succ, Pi.add_apply]
        have hmv : (θ_0.W_hid j *ᵥ bareMLPHTrace W.σ θ_0 (X s) j.castSucc) (Fin.last C) =
            w_small * bareMLPHTrace W.σ θ_0 (X s) j.castSucc (Fin.last C) := by
          simp only [Matrix.mulVec, dotProduct, θ_0, Matrix.of_apply, Fin.lastCases_last]
          rw [Finset.sum_congr rfl fun r _ => (by
            by_cases hr : r = Fin.last C
            · subst hr; simp [θ_0]
            · simp [hr, eq_comm] :
            (if Fin.last C = r then w_small else 0) * bareMLPHTrace W.σ θ_0 (X s) j.castSucc r =
              if r = Fin.last C then
                w_small * bareMLPHTrace W.σ θ_0 (X s) j.castSucc (Fin.last C) else 0)]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rfl
        rw [hmv]
        simp only [θ_0, Fin.snoc_last]
        rw [show w_small * bareMLPHTrace W.σ θ_0 (X s) j.castSucc (Fin.last C) +
            (z_2 - w_small * W.σ z_2) - z_2 =
          w_small * (W.σ (bareMLPZTrace W.σ θ_0 (X s) j.castSucc (Fin.last C)) - W.σ z_2) by
          unfold bareMLPHTrace; ring]
        rw [abs_mul, abs_of_pos hws_pos]
        have hlip := W.hσ_lip (bareMLPZTrace W.σ θ_0 (X s) j.castSucc (Fin.last C)) z_2
        have h1 : w_small * (W.L_σ * r_act) = r_act / 2 := by
          dsimp [w_small]; field_simp [W.hL_pos.ne']
        nlinarith [mul_le_mul_of_nonneg_left
          (hlip.trans (mul_le_mul_of_nonneg_left ih_last W.hL_pos.le)) hws_pos.le]
  -- (C) Initial logits & strictly un-converged loss `(1 / 4 : ℝ) < bareMLPEmpCELoss W.σ θ_0 X y`
  have hlogit0 : ∀ s : Fin (K * C),
      let u := δ_out * bareMLPHTrace W.σ θ_0 (X s) (Fin.last (k + 1)) (Fin.last C)
      (∀ c : Fin C, bareMLPLogit W.σ θ_0 (X s) c = if c = c0 then u else 0) ∧ |u| ≤ 1 / 4 := fun s => by
    dsimp only
    have hlog : ∀ c : Fin C, bareMLPLogit W.σ θ_0 (X s) c =
        if c = c0 then δ_out * bareMLPHTrace W.σ θ_0 (X s) (Fin.last (k + 1)) (Fin.last C) else 0 := fun c => by
      simp only [bareMLPLogit, Pi.add_apply, Matrix.mulVec, dotProduct, θ_0, Matrix.of_apply,
        Pi.zero_apply, add_zero]
      rw [Finset.sum_congr rfl fun r _ => (by
        by_cases hr : r = Fin.last C
        · subst hr; by_cases hc : c = c0 <;> simp [hc, θ_0]
        · simp [hr] :
        (if r = Fin.last C ∧ c = c0 then δ_out else 0) * bareMLPHTrace W.σ θ_0 (X s) (Fin.last (k + 1)) r =
          if r = Fin.last C then
            (if c = c0 then δ_out * bareMLPHTrace W.σ θ_0 (X s) (Fin.last (k + 1)) (Fin.last C) else 0)
          else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    have hz_bd := (hfwd0 s (Fin.last (k + 1))).2
    have hh_bd : |bareMLPHTrace W.σ θ_0 (X s) (Fin.last (k + 1)) (Fin.last C)| ≤
        |W.σ z_2| + W.L_σ * r_act := by
      unfold bareMLPHTrace
      have hlip := W.hσ_lip (bareMLPZTrace W.σ θ_0 (X s) (Fin.last (k + 1)) (Fin.last C)) z_2
      have htri := abs_add_le
        (W.σ (bareMLPZTrace W.σ θ_0 (X s) (Fin.last (k + 1)) (Fin.last C)) - W.σ z_2) (W.σ z_2)
      rw [sub_add_cancel] at htri
      nlinarith [mul_le_mul_of_nonneg_left hz_bd W.hL_pos.le]
    have hu_bd : |δ_out * bareMLPHTrace W.σ θ_0 (X s) (Fin.last (k + 1)) (Fin.last C)| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hδout_pos]
      have hden : (0 : ℝ) < 4 * (|W.σ z_2| + W.L_σ * r_act + 1) := by have := W.hL_pos; positivity
      dsimp only [δ_out]
      rw [one_div, inv_mul_le_iff₀ hden]
      linarith
    exact ⟨hlog, hu_bd⟩
  have hloss0_gt : (1 / 4 : ℝ) < bareMLPEmpCELoss W.σ θ_0 X y := by
    unfold bareMLPEmpCELoss
    have hsum_gt : ((K * C : ℕ) : ℝ) * (1 / 4 : ℝ) <
        ∑ s : Fin (K * C), bareMLPSampleCELoss W.σ θ_0 (X s) (y s) := by
      have hne : (Finset.univ : Finset (Fin (K * C))).Nonempty :=
        ⟨⟨0, Nat.mul_pos (by omega) (by omega)⟩, Finset.mem_univ _⟩
      simpa [bareMLPSampleCELoss, Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_lt_sum_of_nonempty hne fun s _ =>
          (generalNC_small_one_logit_bounds hC c0 _ (hlogit0 s).2 (hlogit0 s).1).1 (y s)
    rw [show (1 / 4 : ℝ) = (1 / ((K * C : ℕ) : ℝ)) * (((K * C : ℕ) : ℝ) * (1 / 4 : ℝ)) by
      field_simp [hN_pos.ne']]
    exact mul_lt_mul_of_pos_left hsum_gt (by positivity)
  -- (D) Exact backward trace of `θ_0`: frozen class neurons `δ = 0`; ignition neuron `δ < 0` on class `c0`
  have hδ_cls_zero : ∀ (s : Fin (K * C)) (ℓ : Fin (k + 2)) (c : Fin C),
      bareMLPDeltaTrace W θ_0 (X s) (y s) ℓ c.castSucc = 0 := fun s => by
    have hrev : ∀ (r : Fin (k + 2)) (c : Fin C),
        bareMLPDeltaTrace W θ_0 (X s) (y s) r.rev c.castSucc = 0 := by
      refine Fin.induction ?_ fun r ih c => ?_
      · intro c
        rw [Fin.rev_zero, bareMLPDeltaTrace_last]
        have hW : ((θ_0.W_out)ᵀ *ᵥ bareMLPLogitGrad W.σ θ_0 (X s) (y s)) c.castSucc = 0 := by
          simp [Matrix.mulVec, dotProduct, θ_0, Fin.castSucc_ne_last c]
        dsimp only; rw [hW, mul_zero]
      · rw [Fin.rev_castSucc] at ih
        rw [Fin.rev_succ, bareMLPDeltaTrace_castSucc]
        have hM : ((θ_0.W_hid r.rev)ᵀ *ᵥ
            bareMLPDeltaTrace W θ_0 (X s) (y s) r.rev.succ) c.castSucc = 0 := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, θ_0, Matrix.of_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          split_ifs with hi
          · rw [hi, ih c, mul_zero]
          · simp
        dsimp only; rw [hM, mul_zero]
    intro ℓ c; simpa using hrev ℓ.rev c
  have hδ_c0_neg : ∀ (s : Fin (K * C)), y s = c0 → ∀ r : Fin (k + 2),
      bareMLPDeltaTrace W θ_0 (X s) (y s) r.rev (Fin.last C) ≤
        -((1 / 4 : ℝ) * δ_out * w_small ^ r.val * w_min ^ (r.val + 1)) := fun s hys => by
    refine Fin.induction ?_ fun r ih => ?_
    · rw [Fin.rev_zero, Fin.val_zero, pow_zero, mul_one, zero_add, pow_one, bareMLPDeltaTrace_last]
      have hsec : w_min ≤ symSecant W.σ W.h
          (bareMLPZTrace W.σ θ_0 (X s) (Fin.last (k + 1)) (Fin.last C)) :=
        hball _ (hfwd0 s (Fin.last (k + 1))).2
      obtain ⟨hlog, hu⟩ := hlogit0 s
      set f := bareMLPLogit W.σ θ_0 (X s)
      have hW : ((θ_0.W_out)ᵀ *ᵥ bareMLPLogitGrad W.σ θ_0 (X s) (y s)) (Fin.last C) =
          -δ_out * (1 - infoNCEProb 1 f c0) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, θ_0, Matrix.of_apply, true_and]
        rw [Finset.sum_congr rfl fun c _ => (by
          by_cases hc : c = c0 <;> simp [hc] :
          (if c = c0 then δ_out else 0) * bareMLPLogitGrad W.σ θ_0 (X s) (y s) c =
            if c = c0 then δ_out * bareMLPLogitGrad W.σ θ_0 (X s) (y s) c0 else 0)]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          bareMLPLogitGrad, infoNCEGrad, hys, one_div, inv_one, one_mul]
        dsimp only [f]
        ring
      have hq_ge : (1 / 4 : ℝ) ≤ 1 - infoNCEProb 1 f c0 :=
        (generalNC_small_one_logit_bounds hC c0 f hu hlog).2
      dsimp only; rw [hW]
      have h1 : (1 / 4 : ℝ) * δ_out ≤ δ_out * (1 - infoNCEProb 1 f c0) := by
        nlinarith [hq_ge, hδout_pos]
      have h2 := mul_le_mul hsec h1 (by positivity) (W.symSecant_regularity _ 0).1.1
      linarith
    · rw [Fin.rev_castSucc, Fin.val_castSucc] at ih
      rw [Fin.rev_succ, Fin.val_succ, bareMLPDeltaTrace_castSucc]
      have hsec : w_min ≤ symSecant W.σ W.h
          (bareMLPZTrace W.σ θ_0 (X s) r.rev.castSucc (Fin.last C)) :=
        hball _ (hfwd0 s r.rev.castSucc).2
      have hM : ((θ_0.W_hid r.rev)ᵀ *ᵥ
          bareMLPDeltaTrace W θ_0 (X s) (y s) r.rev.succ) (Fin.last C) =
          w_small * bareMLPDeltaTrace W θ_0 (X s) (y s) r.rev.succ (Fin.last C) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, θ_0, Matrix.of_apply]
        rw [Finset.sum_congr rfl fun i _ => (by
          by_cases hi : i = Fin.last C
          · subst hi; simp [θ_0]
          · simp [hi] :
          (if i = Fin.last C then Fin.lastCases w_small (fun _ => W.h / Δ_0) i else 0) *
              bareMLPDeltaTrace W θ_0 (X s) (y s) r.rev.succ i =
            if i = Fin.last C then
              w_small * bareMLPDeltaTrace W θ_0 (X s) (y s) r.rev.succ (Fin.last C) else 0)]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      dsimp only; rw [hM]
      have hle1 : w_small * bareMLPDeltaTrace W θ_0 (X s) (y s) r.rev.succ (Fin.last C) ≤
          -((1 / 4 : ℝ) * δ_out * w_small ^ (r.val + 1) * w_min ^ (r.val + 1)) :=
        (mul_le_mul_of_nonneg_left ih hws_pos.le).trans_eq (by rw [pow_succ]; ring)
      have hpos_m : 0 ≤ (1 / 4 : ℝ) * δ_out * w_small ^ (r.val + 1) * w_min ^ (r.val + 1) := by positivity
      calc symSecant W.σ W.h (bareMLPZTrace W.σ θ_0 (X s) r.rev.castSucc (Fin.last C)) *
            (w_small * bareMLPDeltaTrace W θ_0 (X s) (y s) r.rev.succ (Fin.last C))
          ≤ symSecant W.σ W.h (bareMLPZTrace W.σ θ_0 (X s) r.rev.castSucc (Fin.last C)) *
              (-((1 / 4 : ℝ) * δ_out * w_small ^ (r.val + 1) * w_min ^ (r.val + 1))) :=
            mul_le_mul_of_nonneg_left hle1 (W.symSecant_regularity _ 0).1.1
        _ ≤ w_min * (-((1 / 4 : ℝ) * δ_out * w_small ^ (r.val + 1) * w_min ^ (r.val + 1))) := by nlinarith
        _ = -((1 / 4 : ℝ) * δ_out * w_small ^ (r.val + 1) * w_min ^ (r.val + 1 + 1)) := by
            rw [pow_succ]; ring
  -- (E) Step-1 non-lazy displacement `Δ_1 > 0`
  let Δ_1 : ℝ := (1 / (4 * (C : ℝ))) * δ_out * w_small ^ (k + 1) * w_min ^ (k + 2)
  have hΔ1_pos : 0 < Δ_1 := by dsimp [Δ_1]; positivity
  have hPhase1_disp : Δ_1 ≤ Real.sqrt (frobSq (θ_1.W₁ - θ_0.W₁)) := by
    have hdiff_entry : Δ_1 ≤ (θ_1.W₁ - θ_0.W₁) (Fin.last C) (Fin.castAdd K c0) := by
      change Δ_1 ≤ (bareMLPCESGDStep W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0).W₁
        (Fin.last C) (Fin.castAdd K c0) - θ_0.W₁ (Fin.last C) (Fin.castAdd K c0)
      simp only [bareMLPCESGDStep, Matrix.of_apply, one_mul, sub_sub_cancel_left]
      rw [← mul_neg, ← Finset.sum_neg_distrib, sum_valleyIdx_eq hC]
      have hinner : ∀ c : Fin C,
          (∑ j : Fin K, -(bareMLPDeltaTrace W θ_0 (X (generalNCValleyIdx c j))
              (y (generalNCValleyIdx c j)) 0 (Fin.last C) *
              X (generalNCValleyIdx c j) (Fin.castAdd K c0))) =
          if c = c0 then ∑ j : Fin K, -bareMLPDeltaTrace W θ_0 (X (generalNCValleyIdx c0 j))
              (y (generalNCValleyIdx c0 j)) 0 (Fin.last C) else 0 := fun c => by
        by_cases hc : c = c0
        · subst hc
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun j _ => by simp [X, generalNCData, generalNCLabel_idx]
        · simp only [hc, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : c0 ≠ c := fun h => hc h.symm
          simp [X, generalNCData, generalNCLabel_idx, hne]
      simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hge : (K : ℝ) * ((1 / 4 : ℝ) * δ_out * w_small ^ (k + 1) * w_min ^ (k + 2)) ≤
          ∑ j : Fin K, -bareMLPDeltaTrace W θ_0 (X (generalNCValleyIdx c0 j))
            (y (generalNCValleyIdx c0 j)) 0 (Fin.last C) := by
        calc (K : ℝ) * ((1 / 4 : ℝ) * δ_out * w_small ^ (k + 1) * w_min ^ (k + 2))
            = ∑ _j : Fin K, ((1 / 4 : ℝ) * δ_out * w_small ^ (k + 1) * w_min ^ (k + 2)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun j _ => by
              have hb := hδ_c0_neg (generalNCValleyIdx c0 j) (hy_idx c0 j) (Fin.last (k + 1))
              rw [Fin.rev_last, Fin.val_last] at hb; linarith
      have hcast : ((K * C : ℕ) : ℝ) = (K : ℝ) * (C : ℝ) := by push_cast; ring
      calc Δ_1 = (1 / ((K * C : ℕ) : ℝ)) *
              ((K : ℝ) * ((1 / 4 : ℝ) * δ_out * w_small ^ (k + 1) * w_min ^ (k + 2))) := by
            dsimp [Δ_1]; rw [hcast]; field_simp [hK_pos.ne', hC_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hge (by positivity)
    have hsq : Δ_1 ^ 2 ≤ frobSq (θ_1.W₁ - θ_0.W₁) := by
      refine (pow_le_pow_left₀ hΔ1_pos.le hdiff_entry 2).trans ?_
      unfold frobSq
      exact (Finset.single_le_sum (fun _ _ => sq_nonneg _)
        (Finset.mem_univ (Fin.castAdd K c0))).trans
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ (Fin.last C)))
    exact (Real.sqrt_sq hΔ1_pos.le).symm.trans_le (Real.sqrt_le_sqrt hsq)
  -- (F) Zero transverse leak at `θ_1` (`θ_1.W₁` vanishes on `Fin.natAdd C q`)
  have hθ1_trans_zero : ∀ (i : Fin (C + 1)) (q : Fin K), θ_1.W₁ i (Fin.natAdd C q) = 0 := fun i q => by
    change (bareMLPCESGDStep W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0).W₁ i (Fin.natAdd C q) = 0
    simp only [bareMLPCESGDStep, Matrix.of_apply, one_mul]
    have h0 : θ_0.W₁ i (Fin.natAdd C q) = 0 := by induction i using Fin.lastCases <;> simp [θ_0]
    rw [h0, zero_sub, neg_eq_zero, mul_eq_zero]
    right
    rw [sum_valleyIdx_eq hC]
    refine Finset.sum_eq_zero fun c _ => ?_
    let j0 : Fin K := ⟨0, by omega⟩
    have hconst_δ : ∀ j : Fin K,
        bareMLPDeltaTrace W θ_0 (X (generalNCValleyIdx c j)) (y (generalNCValleyIdx c j)) 0 i =
        bareMLPDeltaTrace W θ_0 (X (generalNCValleyIdx c j0)) c 0 i := fun j => by
      rw [hy_idx c j]
      exact congrFun (bareMLPDeltaTrace_eq_of_W1_mulVec_eq W θ_0
        (hW1X0_eq _ _ (by rw [hy_idx, hy_idx])) c 0) i
    rw [Finset.sum_congr rfl fun j _ => by rw [hconst_δ j], ← Finset.mul_sum]
    rw [generalNCData_transverse_sum_zero hC hK D_perp c q, mul_zero]
  have hW1X1_eq : ∀ s₁ s₂ : Fin (K * C), y s₁ = y s₂ →
      θ_1.W₁ *ᵥ X s₁ = θ_1.W₁ *ᵥ X s₂ := fun s₁ s₂ hy => by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    have htr : ∀ s : Fin (K * C),
        ∑ q : Fin K, θ_1.W₁ i (Fin.natAdd C q) * X s (Fin.natAdd C q) = 0 :=
      fun s => Finset.sum_eq_zero fun q _ => by rw [hθ1_trans_zero i q, zero_mul]
    rw [htr s₁, htr s₂, add_zero, add_zero]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hy' : generalNCLabel hC s₁ = generalNCLabel hC s₂ := hy
    simp [X, generalNCData, hy']
  have hfeat1_const : ∀ (s : Fin (K * C)) (r : Fin (C + 2)),
      bareMLPAugFeatRaw W.σ X θ_1 s r =
        bareMLPAugFeatRaw W.σ X θ_1 (generalNCValleyIdx (y s) ⟨0, by omega⟩) r := fun s r => by
    have hz := bareMLPZTrace_eq_of_W1_mulVec_eq W.σ θ_1
      (hW1X1_eq s (generalNCValleyIdx (y s) ⟨0, by omega⟩) (hy_idx (y s) ⟨0, by omega⟩).symm)
      (Fin.last (k + 1))
    have hh : bareMLPHTrace W.σ θ_1 (X s) (Fin.last (k + 1)) =
        bareMLPHTrace W.σ θ_1 (X (generalNCValleyIdx (y s) ⟨0, by omega⟩)) (Fin.last (k + 1)) := by
      ext i; unfold bareMLPHTrace; rw [hz]
    simp only [bareMLPAugFeatRaw, Matrix.of_apply, hh]
  have hLeak1 : ∀ Z : Matrix (Fin (K * C)) (Fin C) ℝ,
      frobSq ((((1 / Real.sqrt ((K * C : ℕ) : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1) -
        U * (Uᵀ * ((1 / Real.sqrt ((K * C : ℕ) : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1)))ᵀ * Z) ≤
        (0 : ℝ) ^ 2 * frobSq Z := fun Z => by
    have hproj := (generalNCValleyBasis_valleyConst (r := C + 2) hC hK
      ((1 / Real.sqrt ((K * C : ℕ) : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1)
      (fun c r => (1 / Real.sqrt ((K * C : ℕ) : ℝ)) *
        bareMLPAugFeatRaw W.σ X θ_1 (generalNCValleyIdx c ⟨0, by omega⟩) r)
      (fun s r => by
        simp only [Matrix.smul_apply, smul_eq_mul]
        rw [hfeat1_const s r])).2
    rw [hproj, sub_self, Matrix.transpose_zero, Matrix.zero_mul]
    simp [frobSq]
  -- (G) Class neurons are frozen in `θ_1`, yielding closed-form coercivity `μ_act > 0`
  have hθ1_cls : ∀ c : Fin C,
      θ_1.W₁ c.castSucc = θ_0.W₁ c.castSucc ∧ θ_1.b₁ c.castSucc = θ_0.b₁ c.castSucc ∧
      (∀ ℓ : Fin (k + 1), θ_1.W_hid ℓ c.castSucc = θ_0.W_hid ℓ c.castSucc ∧
        θ_1.b_hid ℓ c.castSucc = θ_0.b_hid ℓ c.castSucc) := fun c => by
    refine ⟨?_, ?_, fun ℓ => ⟨?_, ?_⟩⟩
    · ext r; change (bareMLPCESGDStep W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0).W₁ c.castSucc r = _
      simp [bareMLPCESGDStep, hδ_cls_zero]
    · change (bareMLPCESGDStep W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0).b₁ c.castSucc = _
      simp [bareMLPCESGDStep, hδ_cls_zero]
    · ext r; change (bareMLPCESGDStep W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0).W_hid ℓ c.castSucc r = _
      simp [bareMLPCESGDStep, hδ_cls_zero]
    · change (bareMLPCESGDStep W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0).b_hid ℓ c.castSucc = _
      simp [bareMLPCESGDStep, hδ_cls_zero]
  have hfwd1_cls : ∀ (s : Fin (K * C)) (ℓ : Fin (k + 2)) (c : Fin C),
      bareMLPZTrace W.σ θ_1 (X s) ℓ c.castSucc =
        if y s = c then z_2 + W.h else z_2 - W.h := fun s => by
    refine Fin.induction ?_ fun j ih c => ?_
    · intro c
      rw [bareMLPZTrace_zero, Pi.add_apply]
      have hmv : (θ_1.W₁ *ᵥ X s) c.castSucc = (θ_0.W₁ *ᵥ X s) c.castSucc := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun r _ => by rw [congrFun (hθ1_cls c).1 r]
      rw [hmv, hW1X0_cls, (hθ1_cls c).2.1]
      simp only [θ_0, Fin.snoc_castSucc]
      by_cases hc : y s = c
      · subst hc; simp; ring
      · have hne : c ≠ y s := fun h => hc h.symm
        simp [hc, hne]
    · rw [bareMLPZTrace_succ, Pi.add_apply]
      have hmv : (θ_1.W_hid j *ᵥ bareMLPHTrace W.σ θ_1 (X s) j.castSucc) c.castSucc =
          (W.h / Δ_0) * bareMLPHTrace W.σ θ_1 (X s) j.castSucc c.castSucc := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_congr rfl fun r _ => (by
          rw [congrFun ((hθ1_cls c).2.2 j).1 r]
          simp only [θ_0, Matrix.of_apply, Fin.lastCases_castSucc]
          by_cases hr : r = c.castSucc <;> simp [hr, eq_comm] :
          θ_1.W_hid j c.castSucc r * bareMLPHTrace W.σ θ_1 (X s) j.castSucc r =
            if r = c.castSucc then
              (W.h / Δ_0) * bareMLPHTrace W.σ θ_1 (X s) j.castSucc c.castSucc else 0)]
        simp
      rw [hmv, ((hθ1_cls c).2.2 j).2]
      simp only [θ_0, Fin.snoc_castSucc, bareMLPHTrace, ih c]
      split_ifs
      · exact hstep_pos
      · exact hstep_neg
  let h_row : Fin C → Fin (C + 1) → ℝ := fun c =>
    bareMLPHTrace W.σ θ_1 (X (generalNCValleyIdx c ⟨0, by omega⟩)) (Fin.last (k + 1))
  let μ_act : ℝ := (2 * Δ_0) ^ 2 / ((C : ℝ) * (2 + (C : ℝ) * (W.σ (z_2 - W.h)) ^ 2))
  have hμ_act_pos : 0 < μ_act := by dsimp [μ_act]; positivity
  have hCoerc1 : ∀ v : Fin C → ℝ, μ_act * (v ⬝ᵥ v) ≤
      ((Uᵀ * ((1 / Real.sqrt ((K * C : ℕ) : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1))ᵀ *ᵥ v) ⬝ᵥ
      ((Uᵀ * ((1 / Real.sqrt ((K * C : ℕ) : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1))ᵀ *ᵥ v) := fun v => by
    let M : Matrix (Fin C) (Fin (C + 2)) ℝ := Matrix.of fun c => Fin.snoc (h_row c) (1 : ℝ)
    have hUtH : Uᵀ * ((1 / Real.sqrt ((K * C : ℕ) : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1) =
        (1 / Real.sqrt (C : ℝ)) • M := by
      have hvc := (generalNCValleyBasis_valleyConst (r := C + 2) hC hK
        ((1 / Real.sqrt ((K * C : ℕ) : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1)
        (fun c r => (1 / Real.sqrt ((K * C : ℕ) : ℝ)) * M c r)
        (fun s r => by simp only [Matrix.smul_apply, smul_eq_mul, hfeat1_const s r]; rfl)).1
      ext c r
      rw [hvc c r, Matrix.smul_apply, smul_eq_mul]
      have hcast : ((K * C : ℕ) : ℝ) = (K : ℝ) * (C : ℝ) := by push_cast; ring
      rw [hcast, Real.sqrt_mul hK_pos.le]
      field_simp [(Real.sqrt_pos.mpr hK_pos).ne', (Real.sqrt_pos.mpr hC_pos).ne']
    rw [hUtH, Matrix.transpose_smul, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hsqC : (1 / Real.sqrt (C : ℝ)) * (1 / Real.sqrt (C : ℝ)) = 1 / (C : ℝ) := by
      rw [one_div, ← mul_inv, Real.mul_self_sqrt hC_pos.le, one_div]
    rw [hsqC]
    have hcls : ∀ c c' : Fin C, h_row c c'.castSucc =
        if c = c' then W.σ (z_2 - W.h) + 2 * Δ_0 else W.σ (z_2 - W.h) := fun c c' => by
      dsimp only [h_row, bareMLPHTrace]
      rw [hfwd1_cls _ (Fin.last (k + 1)) c', hy_idx]
      split_ifs
      · dsimp [Δ_0]; ring
      · rfl
    have hbc := generalNC_aug_valley_coercivity hC (W.σ (z_2 - W.h)) (2 * Δ_0) (by linarith)
      h_row hcls v
    have hmul := mul_le_mul_of_nonneg_left hbc (by positivity : (0 : ℝ) ≤ 1 / (C : ℝ))
    refine le_trans ?_ hmul
    dsimp [μ_act]
    field_simp [hC_pos.ne']
    exact le_rfl
  exact ⟨θ_0, hW1_pos, hloss0_gt, ⟨Δ_1, hΔ1_pos, hPhase1_disp⟩, hLeak1, ⟨μ_act, hμ_act_pos, hCoerc1⟩⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCNonlazyWitness
