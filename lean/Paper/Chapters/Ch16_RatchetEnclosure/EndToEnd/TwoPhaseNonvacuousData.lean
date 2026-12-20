module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseDischargeLemmas

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseNonvacuousData`

Modular geometric, Lipschitz, and residual-floor lemmas supporting
`two_phase_general_nc_bregman_discharge_nonvacuous_witness`:
1. `nonvacuous_witness_valley_coercivity`: orthonormal valley-indicator basis `Uᵀ * U = 1`,
   zero leakage `U * (Uᵀ * H_emp_ign) = H_emp_ign`, and exact coercivity `μ_act = (a_1 - a_0)^2 / (2 * C^2)`.
2. `nonvacuous_witness_hidden_lipschitz`: global `L = 1` hidden-matrix Lipschitz constant
   `L_H = W.L_σ * √(1 + D_perp^2)`.
3. `nonvacuous_witness_active_subspace_residual_floor`: universal active-subspace residual floor
   `c_U = ((1 - exp(-ε_goal)) / N)^2 ≤ frobSq (Uᵀ * R_emp)` whenever `ε_goal < empiricalCELoss F y`.
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix Classical RealInnerProductSpace
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (valleyFinset valleyCard)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (logitProb_pos logitProb_sum_one)
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
  (stageHiddenEval)

noncomputable section
set_option autoImplicit false

/-- Orthonormal valley-indicator basis `U`, zero leakage of `H_ign`, and exact coercivity
`μ_act = (a_1 - a_0)^2 / (2 * C^2)` for the non-vacuity witness. -/
lemma nonvacuous_witness_valley_coercivity
    {C K : ℕ} (hC : 2 ≤ C) (hK : 1 ≤ K)
    (y : Fin (K * C) → Fin C) (hCard : ∀ c : Fin C, valleyCard y c = K)
    (H_ign : Matrix (Fin (K * C)) (Fin (C + 1)) ℝ) (a_0 a_1 : ℝ)
    (hH_ign_eval : ∀ s : Fin (K * C), ∀ j : Fin (C + 1),
      H_ign s j = if hj : j.val < C then (if y s = ⟨j.val, hj⟩ then a_1 else a_0) else a_0) :
    let N : ℕ := K * C
    let U : Matrix (Fin N) (Fin C) ℝ := Matrix.of fun s c =>
      if y s = c then 1 / Real.sqrt (K : ℝ) else 0
    Uᵀ * U = 1 ∧
    U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_ign)) = (1 / Real.sqrt (N : ℝ)) • H_ign ∧
    (∀ v : Fin C → ℝ,
      ((a_1 - a_0) ^ 2 / (2 * (C : ℝ) ^ 2)) * (v ⬝ᵥ v) ≤
        ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_ign))ᵀ *ᵥ v) ⬝ᵥ
          ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_ign))ᵀ *ᵥ v)) := by
  intro N U
  have hC_pos : 0 < C := by omega
  have hK_pos : 0 < K := by omega
  have hC_rpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
  have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hsqK : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_rpos).ne'
  let Δ_σ : ℝ := a_1 - a_0
  let μ_act : ℝ := Δ_σ ^ 2 / (2 * (C : ℝ) ^ 2)
  have hU : Uᵀ * U = 1 := by
    ext c₁ c₂
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hcc : c₁ = c₂
    · subst hcc
      simp only [↓reduceIte]
      have hterm : ∀ s : Fin N, (if y s = c₁ then 1 / Real.sqrt (K : ℝ) else 0) *
          (if y s = c₁ then 1 / Real.sqrt (K : ℝ) else 0) =
          if y s = c₁ then (1 / (K : ℝ)) else 0 := fun s => by
        by_cases hy : y s = c₁
        · simp only [hy, ↓reduceIte, one_div_mul_one_div, Real.mul_self_sqrt hK_rpos.le]
        · simp [hy]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      change ∑ _s ∈ valleyFinset y c₁, (1 / (K : ℝ)) = 1
      rw [Finset.sum_const, nsmul_eq_mul]
      change (valleyCard y c₁ : ℝ) * (1 / (K : ℝ)) = 1
      rw [hCard c₁]
      field_simp [hK_rpos.ne']
    · simp only [hcc, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hy : y s = c₁
      · simp only [hy, hcc, ↓reduceIte, mul_zero]
      · simp only [hy, ↓reduceIte, zero_mul]
  have hH_ign_in_U : U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_ign)) = (1 / Real.sqrt (N : ℝ)) • H_ign := by
    ext s j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, U, Matrix.of_apply]
    rw [Finset.sum_eq_single (y s)]
    · simp only [↓reduceIte]
      have hterm : ∀ i : Fin N, (if y i = y s then 1 / Real.sqrt (K : ℝ) else 0) *
          ((1 / Real.sqrt (N : ℝ)) * H_ign i j) =
          if y i = y s then (1 / Real.sqrt (K : ℝ)) * ((1 / Real.sqrt (N : ℝ)) * H_ign s j) else 0 := fun i => by
        by_cases hy : y i = y s
        · simp only [hy, ↓reduceIte]
          congr 2
          rw [hH_ign_eval i j, hH_ign_eval s j, hy]
        · simp [hy]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      change (1 / Real.sqrt (K : ℝ)) * ∑ _i ∈ valleyFinset y (y s),
        (1 / Real.sqrt (K : ℝ)) * ((1 / Real.sqrt (N : ℝ)) * H_ign s j) = _
      rw [Finset.sum_const, nsmul_eq_mul]
      change (1 / Real.sqrt (K : ℝ)) * ((valleyCard y (y s) : ℝ) *
        ((1 / Real.sqrt (K : ℝ)) * ((1 / Real.sqrt (N : ℝ)) * H_ign s j))) = _
      rw [hCard (y s)]
      field_simp [hsqK, hK_rpos.ne']
      rw [Real.sq_sqrt hK_rpos.le]
    · intro c _ hne
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hCoerc_ign : ∀ v : Fin C → ℝ,
      μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_ign))ᵀ *ᵥ v) ⬝ᵥ
        ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_ign))ᵀ *ᵥ v) := fun v => by
    let S : ℝ := ∑ c : Fin C, v c
    have hM_entry : ∀ c : Fin C, ∀ j : Fin (C + 1),
        (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_ign)) c j =
        (1 / Real.sqrt (C : ℝ)) * (if hj : j.val < C then (if c = ⟨j.val, hj⟩ then a_1 else a_0) else a_0) := fun c j => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, U, Matrix.of_apply]
      have hterm : ∀ s : Fin N, (if y s = c then 1 / Real.sqrt (K : ℝ) else 0) *
          ((1 / Real.sqrt (N : ℝ)) * H_ign s j) =
          if y s = c then (1 / Real.sqrt (K : ℝ)) * ((1 / Real.sqrt (N : ℝ)) *
            (if hj : j.val < C then (if c = ⟨j.val, hj⟩ then a_1 else a_0) else a_0)) else 0 := fun s => by
        by_cases hy : y s = c
        · simp only [hy, ↓reduceIte]
          rw [hH_ign_eval s j, hy]
        · simp [hy]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      change ∑ _s ∈ valleyFinset y c, _ = _
      rw [Finset.sum_const, nsmul_eq_mul]
      change (valleyCard y c : ℝ) * _ = _
      rw [hCard c]
      have hN_eq : (N : ℝ) = (K : ℝ) * (C : ℝ) := by dsimp [N]; push_cast; rfl
      rw [hN_eq, Real.sqrt_mul hK_rpos.le]
      have hsqC : Real.sqrt (C : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hC_rpos).ne'
      field_simp [hsqK, hsqC]
      rw [Real.sq_sqrt hK_rpos.le]
    have hcoord_lt : ∀ c : Fin C,
        ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_ign))ᵀ *ᵥ v) ⟨c.val, by omega⟩ =
        (1 / Real.sqrt (C : ℝ)) * (a_0 * S + Δ_σ * v c) := fun c => by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      simp_rw [hM_entry]
      have hlt : c.val < C := c.isLt
      simp only [hlt, ↓reduceDIte]
      have hpt : ∀ c' : Fin C, (1 / Real.sqrt (C : ℝ)) * (if c' = c then a_1 else a_0) * v c' =
          (1 / Real.sqrt (C : ℝ)) * (a_0 * v c' + if c' = c then Δ_σ * v c' else 0) := fun c' => by
        by_cases hc' : c' = c
        · simp only [hc', ↓reduceIte, Δ_σ]; ring
        · simp only [hc', ↓reduceIte, add_zero]; ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    have hcoord_last :
        ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_ign))ᵀ *ᵥ v) ⟨C, by omega⟩ =
        (1 / Real.sqrt (C : ℝ)) * (a_0 * S) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      simp_rw [hM_entry]
      have hnot : ¬ (C < C) := lt_irrefl C
      simp only [hnot, ↓reduceDIte]
      have hpt : ∀ c' : Fin C, (1 / Real.sqrt (C : ℝ)) * a_0 * v c' =
          (1 / Real.sqrt (C : ℝ)) * (a_0 * v c') := fun _ => by ring
      simp_rw [hpt, ← Finset.mul_sum]
      rfl
    let w : Fin (C + 1) → ℝ := (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_ign))ᵀ *ᵥ v
    have hdot_eq : w ⬝ᵥ w = (1 / (C : ℝ)) * ((∑ c : Fin C, (a_0 * S + Δ_σ * v c) ^ 2) + (a_0 * S) ^ 2) := by
      unfold dotProduct
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ c : Fin C, w c.castSucc * w c.castSucc =
          (1 / (C : ℝ)) * ∑ c : Fin C, (a_0 * S + Δ_σ * v c) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hcc : w c.castSucc = (1 / Real.sqrt (C : ℝ)) * (a_0 * S + Δ_σ * v c) := hcoord_lt c
        rw [hcc]
        have hsqC : (1 / Real.sqrt (C : ℝ)) * (1 / Real.sqrt (C : ℝ)) = 1 / (C : ℝ) := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt hC_rpos.le]
        calc (1 / Real.sqrt (C : ℝ)) * (a_0 * S + Δ_σ * v c) *
              ((1 / Real.sqrt (C : ℝ)) * (a_0 * S + Δ_σ * v c))
            = (1 / Real.sqrt (C : ℝ)) * (1 / Real.sqrt (C : ℝ)) * (a_0 * S + Δ_σ * v c) ^ 2 := by ring
          _ = 1 / (C : ℝ) * (a_0 * S + Δ_σ * v c) ^ 2 := by rw [hsqC]
      have h2 : w (Fin.last C) * w (Fin.last C) = (1 / (C : ℝ)) * (a_0 * S) ^ 2 := by
        have hl : w (Fin.last C) = (1 / Real.sqrt (C : ℝ)) * (a_0 * S) := hcoord_last
        rw [hl]
        have hsqC : (1 / Real.sqrt (C : ℝ)) * (1 / Real.sqrt (C : ℝ)) = 1 / (C : ℝ) := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt hC_rpos.le]
        calc (1 / Real.sqrt (C : ℝ)) * (a_0 * S) * ((1 / Real.sqrt (C : ℝ)) * (a_0 * S))
            = (1 / Real.sqrt (C : ℝ)) * (1 / Real.sqrt (C : ℝ)) * (a_0 * S) ^ 2 := by ring
          _ = 1 / (C : ℝ) * (a_0 * S) ^ 2 := by rw [hsqC]
      rw [h1, h2, mul_add]
    change μ_act * (v ⬝ᵥ v) ≤ w ⬝ᵥ w
    rw [hdot_eq]
    have hpt_sq : ∀ c : Fin C, (Δ_σ * v c) ^ 2 ≤ 2 * (a_0 * S + Δ_σ * v c) ^ 2 + 2 * (a_0 * S) ^ 2 := fun c => by
      nlinarith [sq_nonneg ((a_0 * S + Δ_σ * v c) + a_0 * S)]
    have hsum_sq : Δ_σ ^ 2 * (v ⬝ᵥ v) ≤ 2 * (∑ c : Fin C, (a_0 * S + Δ_σ * v c) ^ 2) +
        2 * (C : ℝ) * (a_0 * S) ^ 2 := by
      have h1 : Δ_σ ^ 2 * (v ⬝ᵥ v) = ∑ c : Fin C, (Δ_σ * v c) ^ 2 := by
        unfold dotProduct; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [h1]
      calc ∑ c : Fin C, (Δ_σ * v c) ^ 2
          ≤ ∑ c : Fin C, (2 * (a_0 * S + Δ_σ * v c) ^ 2 + 2 * (a_0 * S) ^ 2) :=
            Finset.sum_le_sum fun c _ => hpt_sq c
        _ = 2 * (∑ c : Fin C, (a_0 * S + Δ_σ * v c) ^ 2) + 2 * (C : ℝ) * (a_0 * S) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; ring
    have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (by omega : 1 ≤ C)
    have hsum_nn : 0 ≤ ∑ c : Fin C, (a_0 * S + Δ_σ * v c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcomb : Δ_σ ^ 2 * (v ⬝ᵥ v) ≤
        2 * (C : ℝ) * ((∑ c : Fin C, (a_0 * S + Δ_σ * v c) ^ 2) + (a_0 * S) ^ 2) := by
      nlinarith only [hsum_sq, hC1, hsum_nn]
    have hdiv := div_le_div_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ 2 * (C : ℝ) ^ 2)
    have hrhs : 2 * (C : ℝ) * ((∑ c : Fin C, (a_0 * S + Δ_σ * v c) ^ 2) + (a_0 * S) ^ 2) / (2 * (C : ℝ) ^ 2) =
        1 / (C : ℝ) * ((∑ c : Fin C, (a_0 * S + Δ_σ * v c) ^ 2) + (a_0 * S) ^ 2) := by
      field_simp [hC_rpos.ne']
    have hlhs : Δ_σ ^ 2 * (v ⬝ᵥ v) / (2 * (C : ℝ) ^ 2) = μ_act * (v ⬝ᵥ v) := by
      dsimp [μ_act]; ring
    linarith only [hdiv, hlhs, hrhs]
  exact ⟨hU, hH_ign_in_U, hCoerc_ign⟩

/-- Global `L = 1` hidden-matrix Lipschitz constant `L_H = W.L_σ * √(1 + D_perp^2)` on any dataset
with empirical second moment `≤ 1 + D_perp^2`. -/
lemma nonvacuous_witness_hidden_lipschitz
    (W : OrderKJetMotherWavelet) {m : ℕ → ℕ} {N : ℕ} (hN1 : 1 ≤ N)
    (X : Fin N → Fin (m 0) → ℝ) (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    {D_perp : ℝ} (hMom2_X : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ 1 + D_perp ^ 2)
    (A₁ A₂ : MultiStageOps m) :
    let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m 1)) ℝ :=
      fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X s) 1 j
    Real.sqrt (frobSq ((1 / Real.sqrt (N : ℝ)) • (H_raw A₁ - H_raw A₂))) ≤
      (W.L_σ * Real.sqrt (1 + D_perp ^ 2)) * multiStageFrobDist 1 A₁ A₂ := by
  intro H_raw
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let L_H : ℝ := W.L_σ * Real.sqrt (1 + D_perp ^ 2)
  have hLH_nn : 0 ≤ L_H := mul_nonneg W.hL_pos.le (Real.sqrt_nonneg _)
  have hdist_eq : multiStageFrobDist 1 A₁ A₂ = Real.sqrt (frobSq (A₁ 0 - A₂ 0)) := by
    unfold multiStageFrobDist
    simp
  rw [hdist_eq]
  have hsq : frobSq ((1 / Real.sqrt (N : ℝ)) • (H_raw A₁ - H_raw A₂)) ≤
      (L_H * Real.sqrt (frobSq (A₁ 0 - A₂ 0))) ^ 2 := by
    have hlhs : frobSq ((1 / Real.sqrt (N : ℝ)) • (H_raw A₁ - H_raw A₂)) =
        (1 / (N : ℝ)) * ∑ s : Fin N, ∑ j : Fin (m 1), (H_raw A₁ s j - H_raw A₂ s j) ^ 2 := by
      unfold frobSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      rw [mul_pow, _root_.one_div_pow, Real.sq_sqrt hN_pos.le]
    rw [hlhs]
    have hrow : ∀ s : Fin N, ∑ j : Fin (m 1), (H_raw A₁ s j - H_raw A₂ s j) ^ 2 ≤
        W.L_σ ^ 2 * frobSq (A₁ 0 - A₂ 0) * vecNormSq (X s) := fun s => by
      have hpt : ∀ j : Fin (m 1), (H_raw A₁ s j - H_raw A₂ s j) ^ 2 ≤
          W.L_σ ^ 2 * (((A₁ 0 - A₂ 0) *ᵥ X s) j) ^ 2 := fun j => by
        have hlip := W.hσ_lip ((A₁ 0 *ᵥ X s) j + b_lay 0 j) ((A₂ 0 *ᵥ X s) j + b_lay 0 j)
        have hsub : ((A₁ 0 *ᵥ X s) j + b_lay 0 j) - ((A₂ 0 *ᵥ X s) j + b_lay 0 j) =
            ((A₁ 0 - A₂ 0) *ᵥ X s) j := by
          rw [Matrix.sub_mulVec, Pi.sub_apply]; ring
        rw [hsub] at hlip
        have hsq' := pow_le_pow_left₀ (abs_nonneg _) hlip 2
        rw [sq_abs, mul_pow, sq_abs] at hsq'
        simpa only [H_raw, stageHiddenEval, Matrix.of_apply] using hsq'
      have hcs : ∀ j : Fin (m 1), (((A₁ 0 - A₂ 0) *ᵥ X s) j) ^ 2 ≤
          (∑ idx : Fin (m 0), ((A₁ 0 - A₂ 0) j idx) ^ 2) * vecNormSq (X s) := fun j => by
        unfold Matrix.mulVec dotProduct vecNormSq
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun idx => (A₁ 0 - A₂ 0) j idx) (X s)
      calc ∑ j : Fin (m 1), (H_raw A₁ s j - H_raw A₂ s j) ^ 2
          ≤ ∑ j : Fin (m 1), W.L_σ ^ 2 * (((A₁ 0 - A₂ 0) *ᵥ X s) j) ^ 2 :=
            Finset.sum_le_sum fun j _ => hpt j
        _ ≤ ∑ j : Fin (m 1), W.L_σ ^ 2 * ((∑ idx : Fin (m 0), ((A₁ 0 - A₂ 0) j idx) ^ 2) * vecNormSq (X s)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcs j) (sq_nonneg _)
        _ = W.L_σ ^ 2 * frobSq (A₁ 0 - A₂ 0) * vecNormSq (X s) := by
            unfold frobSq
            rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    have hsum_le : (1 / (N : ℝ)) * ∑ s : Fin N, ∑ j : Fin (m 1), (H_raw A₁ s j - H_raw A₂ s j) ^ 2 ≤
        W.L_σ ^ 2 * frobSq (A₁ 0 - A₂ 0) * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s)) := by
      calc (1 / (N : ℝ)) * ∑ s : Fin N, ∑ j : Fin (m 1), (H_raw A₁ s j - H_raw A₂ s j) ^ 2
          ≤ (1 / (N : ℝ)) * ∑ s : Fin N, W.L_σ ^ 2 * frobSq (A₁ 0 - A₂ 0) * vecNormSq (X s) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hrow s) (by positivity)
        _ = W.L_σ ^ 2 * frobSq (A₁ 0 - A₂ 0) * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s)) := by
            rw [← Finset.mul_sum]; ring
    have hfrob_nn : 0 ≤ frobSq (A₁ 0 - A₂ 0) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrhs_eq : (L_H * Real.sqrt (frobSq (A₁ 0 - A₂ 0))) ^ 2 =
        W.L_σ ^ 2 * frobSq (A₁ 0 - A₂ 0) * (1 + D_perp ^ 2) := by
      dsimp [L_H]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + D_perp ^ 2), Real.sq_sqrt hfrob_nn]
      ring
    rw [hrhs_eq]
    exact hsum_le.trans (mul_le_mul_of_nonneg_left hMom2_X (mul_nonneg (sq_nonneg _) hfrob_nn))
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hLH_nn (Real.sqrt_nonneg _), hsq⟩

/-- Universal active-subspace residual floor `c_U = ((1 - exp(-ε_goal)) / N)^2 ≤ frobSq (Uᵀ * R_emp)`
for the valley-indicator basis `U` whenever `ε_goal < empiricalCELoss F y`. -/
lemma nonvacuous_witness_active_subspace_residual_floor
    {C K : ℕ} (hC : 2 ≤ C) (hK : 1 ≤ K)
    (y : Fin (K * C) → Fin C) {ε_goal : ℝ} (hε_pos : 0 < ε_goal)
    (F : LogitSpace (K * C) C) (hF : ε_goal < empiricalCELoss F y) :
    let N : ℕ := K * C
    let U : Matrix (Fin N) (Fin C) ℝ := Matrix.of fun s c =>
      if y s = c then 1 / Real.sqrt (K : ℝ) else 0
    ((1 - Real.exp (-ε_goal)) / (N : ℝ)) ^ 2 ≤
      frobSq (Uᵀ * Matrix.of fun i c => Real.sqrt (N : ℝ) * baseResidual (logitProb F) y i c) := by
  intro N U
  have hC1 : 1 ≤ C := by omega
  have hC_pos : 0 < C := by omega
  have hK_pos : 0 < K := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by dsimp [N]; nlinarith : 0 < N)
  have hC_rpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
  have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hsqK : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_rpos).ne'
  have hex : ∃ s₀ : Fin N, ε_goal < -Real.log (logitProb F s₀ (y s₀)) := by
    by_contra hno
    push Not at hno
    have hle : empiricalCELoss F y ≤ ε_goal := by
      unfold empiricalCELoss empiricalCELossFromProb
      calc (1 / (N : ℝ)) * ∑ i : Fin N, (-Real.log (logitProb F i (y i)))
          ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, ε_goal :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hno i) (by positivity)
        _ = ε_goal := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hN_pos.ne']
    linarith only [hF, hle]
  obtain ⟨s₀, hs₀⟩ := hex
  have hp_le : ∀ s : Fin N, logitProb F s (y s) ≤ 1 := fun s =>
    (Finset.single_le_sum (fun c _ => (logitProb_pos hC1 F s c).le) (Finset.mem_univ (y s))).trans_eq
      (logitProb_sum_one hC1 F s)
  have h1m_s0 : 1 - Real.exp (-ε_goal) ≤ 1 - logitProb F s₀ (y s₀) := by
    have hp0 : 0 < logitProb F s₀ (y s₀) := logitProb_pos hC1 F s₀ (y s₀)
    have hlog : Real.log (logitProb F s₀ (y s₀)) < -ε_goal := by linarith only [hs₀]
    have hexp := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log hp0] at hexp
    linarith only [hexp]
  have hsum_1m : 1 - Real.exp (-ε_goal) ≤ ∑ s : Fin N, (1 - logitProb F s (y s)) :=
    h1m_s0.trans (Finset.single_le_sum (f := fun s : Fin N => 1 - logitProb F s (y s))
      (fun s _ => by linarith only [hp_le s]) (Finset.mem_univ s₀))
  let R_emp : Matrix (Fin N) (Fin C) ℝ :=
    Matrix.of fun i c => Real.sqrt (N : ℝ) * baseResidual (logitProb F) y i c
  have hdiag : ∀ c : Fin C, (Uᵀ * R_emp) c c =
      -(1 / Real.sqrt ((K : ℝ) * (N : ℝ))) * ∑ s ∈ valleyFinset y c, (1 - logitProb F s c) := fun c => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, R_emp, Matrix.of_apply, baseResidual]
    have hterm : ∑ s : Fin N, (if y s = c then 1 / Real.sqrt (K : ℝ) else 0) *
        (Real.sqrt (N : ℝ) * ((1 / (N : ℝ)) * (logitProb F s c - if c = y s then 1 else 0))) =
        ∑ s : Fin N, if y s = c then -(1 / Real.sqrt ((K : ℝ) * (N : ℝ))) * (1 - logitProb F s c) else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hy : y s = c
      · rw [hy]
        simp only [↓reduceIte]
        rw [Real.sqrt_mul hK_rpos.le]
        field_simp [hsqK, hsqN, hN_pos.ne']
        rw [Real.sq_sqrt hN_pos.le]; ring
      · simp only [hy, ↓reduceIte, zero_mul]
    rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
    rfl
  have hdiag_le : ∑ c : Fin C, ((Uᵀ * R_emp) c c) ^ 2 ≤ frobSq (Uᵀ * R_emp) := by
    unfold frobSq
    refine Finset.sum_le_sum fun c _ => ?_
    exact Finset.single_le_sum (fun c' _ => sq_nonneg _) (Finset.mem_univ c)
  have hfib_sum : ∑ c : Fin C, (∑ s ∈ valleyFinset y c, (1 - logitProb F s c)) =
      ∑ s : Fin N, (1 - logitProb F s (y s)) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
      (t := (Finset.univ : Finset (Fin C))) (g := y) (fun _ _ => Finset.mem_univ _)
      (fun s => 1 - logitProb F s (y s))
    rw [← hfib]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s hs => ?_
    rw [(Finset.mem_filter.mp hs).2]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin C))
    (fun _ => (1 : ℝ)) (fun c => ∑ s ∈ valleyFinset y c, (1 - logitProb F s c))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  rw [hfib_sum] at hcs
  have hsum_diag : ∑ c : Fin C, ((Uᵀ * R_emp) c c) ^ 2 =
      (1 / ((K : ℝ) * (N : ℝ))) * ∑ c : Fin C, (∑ s ∈ valleyFinset y c, (1 - logitProb F s c)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hdiag c, mul_pow, neg_sq, _root_.one_div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (K : ℝ) * (N : ℝ))]
  have hnum_nn : 0 ≤ 1 - Real.exp (-ε_goal) := by
    have : Real.exp (-ε_goal) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hε_pos])
    linarith only [this]
  have hsq_1m : (1 - Real.exp (-ε_goal)) ^ 2 ≤ (∑ s : Fin N, (1 - logitProb F s (y s))) ^ 2 :=
    pow_le_pow_left₀ hnum_nn hsum_1m 2
  have hN_eq : (N : ℝ) = (K : ℝ) * (C : ℝ) := by dsimp [N]; push_cast; rfl
  have hbound : ((1 - Real.exp (-ε_goal)) / (N : ℝ)) ^ 2 ≤ ∑ c : Fin C, ((Uᵀ * R_emp) c c) ^ 2 := by
    rw [hsum_diag]
    have h1 : (1 - Real.exp (-ε_goal)) ^ 2 / ((C : ℝ) * ((K : ℝ) * (N : ℝ))) ≤
        (1 / ((K : ℝ) * (N : ℝ))) * ∑ c : Fin C, (∑ s ∈ valleyFinset y c, (1 - logitProb F s c)) ^ 2 := by
      have hmul : (1 - Real.exp (-ε_goal)) ^ 2 ≤ (C : ℝ) * ∑ c : Fin C, (∑ s ∈ valleyFinset y c, (1 - logitProb F s c)) ^ 2 :=
        hsq_1m.trans hcs
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (C : ℝ) * ((K : ℝ) * (N : ℝ)))
      have hrw : (C : ℝ) * (∑ c : Fin C, (∑ s ∈ valleyFinset y c, (1 - logitProb F s c)) ^ 2) /
          ((C : ℝ) * ((K : ℝ) * (N : ℝ))) =
          1 / ((K : ℝ) * (N : ℝ)) * ∑ c : Fin C, (∑ s ∈ valleyFinset y c, (1 - logitProb F s c)) ^ 2 := by
        field_simp [hC_rpos.ne', hK_rpos.ne', hN_pos.ne']
      linarith only [hdiv, hrw]
    have hcu_eq : ((1 - Real.exp (-ε_goal)) / (N : ℝ)) ^ 2 = (1 - Real.exp (-ε_goal)) ^ 2 / ((C : ℝ) * ((K : ℝ) * (N : ℝ))) := by
      rw [div_pow, sq (N : ℝ)]
      conv_lhs => rhs; lhs; rw [hN_eq]
      ring
    linarith only [h1, hcu_eq]
  exact hbound.trans hdiag_le

end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
