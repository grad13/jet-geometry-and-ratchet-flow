module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Definition.TrainingAxioms.T1_DataLaplacian
public import Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
public import Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.GramLoewner
public import Paper.Library.CoherentFitting.SpacetimeClosure.TwoPhaseJetRatchetClosure
public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
public import Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
public import Paper.Chapters.AppA_SupportingLemmas.TwoPhaseJetClosure
public import Paper.Library.Common.SchurLDLTAlgebra

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BregmanCELoewnerCone`

Empirical cross-entropy `BregmanMarginLoss` instance (`empiricalCEBregmanLoss`), Law 4 exact readout
common-mode conservation (`bregman_empirical_ce_Wout_common_mode_conserved`), eigenvalue-floor
corollary of Lemma A.23(2) (`unified_two_phase_loewner_cone_corollary`), direct trajectory wiring
of Lemma A.23(2) (`trajectory_loewner_cone_and_ratchet`), and pure `L^2`
cell-representative margin transfer (`valley_margin_from_cell_rep_l2`).
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix Classical RealInnerProductSpace
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (gram pairing quadForm RelLower grassmannAlign)
open Paper.Library.CoherentFitting.SpacetimeClosure.TwoPhaseJetRatchetClosure
  (InBilateralLoewnerCone bulkNeurons outlierPairing outlierProj ratchetDropSum)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNorm_nonneg sq_vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (active_shell_gram_posDef_and_det)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (empirical_ce_quad_descent_upper_0p10 logitProb_pos logitProb_sum_one)
open Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
  (l2_logit_perturbation_sqrt_two_margin_transfer)
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
  (empMeasure)
open Paper.Chapters.AppA_SupportingLemmas.TwoPhaseJetClosure
  (unified_two_phase_jet_ratchet_closure)

noncomputable section
set_option autoImplicit false


/-- Exact `BregmanMarginLoss (Fin N × Fin C)` instance for empirical softmax cross-entropy
(with `L_smooth = 2` on `N`-normalized logit matrix `F = (1 / √N) • f`), proved directly from
`empirical_ce_quad_descent_upper_0p10`. -/
def empiricalCEBregmanLoss {N C : ℕ} (hN : 1 ≤ N) (hC : 2 ≤ C) (y : Fin N → Fin C) :
    BregmanMarginLoss (Fin N × Fin C) where
  loss F := empiricalCELoss (fun i c => Real.sqrt (N : ℝ) * F (i, c)) y
  grad F := fun ic => Real.sqrt (N : ℝ) *
    baseResidual (logitProb (fun i' c' => Real.sqrt (N : ℝ) * F (i', c'))) y ic.1 ic.2
  L_smooth := 2
  hL_pos := by norm_num
  loss_nonneg F := by
    have hC1 : 1 ≤ C := by omega
    unfold empiricalCELoss empiricalCELossFromProb
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
    have hprob_nn : 0 ≤ logitProb (fun i' c' => Real.sqrt (N : ℝ) * F (i', c')) i (y i) :=
      (logitProb_pos hC1 _ i (y i)).le
    have hprob_le : logitProb (fun i' c' => Real.sqrt (N : ℝ) * F (i', c')) i (y i) ≤ 1 :=
      (Finset.single_le_sum (fun c _ => (logitProb_pos hC1 _ i c).le) (Finset.mem_univ (y i))).trans_eq
        (logitProb_sum_one hC1 _ i)
    exact neg_nonneg.mpr (Real.log_nonpos hprob_nn hprob_le)
  bregman_nonneg F U := by
    have hC1 : 1 ≤ C := by omega
    let f : LogitSpace N C := fun i c => Real.sqrt (N : ℝ) * F (i, c)
    let f' : LogitSpace N C := fun i c => Real.sqrt (N : ℝ) * (F + U) (i, c)
    have hq := (empirical_ce_quad_descent_upper_0p10 hN hC1 f f' y).1
    have hf_sub : ∀ i c, (f' - f) i c = Real.sqrt (N : ℝ) * U (i, c) := fun i c => by
      change Real.sqrt (N : ℝ) * (F (i, c) + U (i, c)) - Real.sqrt (N : ℝ) * F (i, c) = _
      ring
    have hin : baseInner (baseResidual (logitProb f) y) (f' - f) =
        dotProduct (fun ic : Fin N × Fin C => Real.sqrt (N : ℝ) * baseResidual (logitProb f) y ic.1 ic.2) U := by
      unfold baseInner dotProduct
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hf_sub i c]
      ring
    rw [hin] at hq
    exact hq
  bregman_quad_upper F U := by
    have hC1 : 1 ≤ C := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let f : LogitSpace N C := fun i c => Real.sqrt (N : ℝ) * F (i, c)
    let f' : LogitSpace N C := fun i c => Real.sqrt (N : ℝ) * (F + U) (i, c)
    have hq := (empirical_ce_quad_descent_upper_0p10 hN hC1 f f' y).2
    have hf_sub : ∀ i c, (f' - f) i c = Real.sqrt (N : ℝ) * U (i, c) := fun i c => by
      change Real.sqrt (N : ℝ) * (F (i, c) + U (i, c)) - Real.sqrt (N : ℝ) * F (i, c) = _
      ring
    have hin : baseInner (baseResidual (logitProb f) y) (f' - f) =
        dotProduct (fun ic : Fin N × Fin C => Real.sqrt (N : ℝ) * baseResidual (logitProb f) y ic.1 ic.2) U := by
      unfold baseInner dotProduct
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hf_sub i c]
      ring
    have hns : (1 / (N : ℝ)) * baseNormSq (f' - f) = dotProduct U U := by
      unfold baseNormSq dotProduct
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hf_sub i c, mul_pow, Real.sq_sqrt hN_pos.le]
      field_simp [hN_pos.ne']
    rw [hin, hns] at hq
    linarith

/-- **Law 4 Exact Readout Common-Mode Conservation (`bregman_empirical_ce_Wout_common_mode_conserved`)**:
For any general `(N, C)` coupled readout-hidden trajectory whose readout update is
`W_{t+1} = W_t - η_out • ((H_raw θ_t)ᵀ * R_raw_t)`, the common-mode vector `W_out *ᵥ 1_C`
(equivalently `(W_outᵀ)ᵀ *ᵥ 1_C`) is conserved identically for every `t : ℕ`. -/
theorem bregman_empirical_ce_Wout_common_mode_conserved
    {N C m : ℕ} (hC : 2 ≤ C) (y : Fin N → Fin C) {Θ_hid : Type*}
    (H_raw : Θ_hid → Matrix (Fin N) (Fin m) ℝ)
    (step_hid : Θ_hid → Matrix (Fin m) (Fin C) ℝ → Θ_hid)
    (θ_hid_0 : Θ_hid) (W_out_0 : Matrix (Fin m) (Fin C) ℝ) (η_out : ℝ) :
    let step : Θ_hid × Matrix (Fin m) (Fin C) ℝ → Θ_hid × Matrix (Fin m) (Fin C) ℝ := fun p =>
      let R_raw : Matrix (Fin N) (Fin C) ℝ :=
        Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw p.1 * p.2) i' c')) y i c
      (step_hid p.1 p.2, p.2 - η_out • ((H_raw p.1)ᵀ * R_raw))
    let traj : ℕ → Θ_hid × Matrix (Fin m) (Fin C) ℝ :=
      fun t => Nat.rec (θ_hid_0, W_out_0) (fun _ p => step p) t
    ∀ t : ℕ, (traj t).2 *ᵥ (fun _ : Fin C => (1 : ℝ)) = W_out_0 *ᵥ (fun _ : Fin C => (1 : ℝ)) := by
  intro step traj t
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((step (traj t)).2) *ᵥ (fun _ : Fin C => (1 : ℝ)) = W_out_0 *ᵥ (fun _ : Fin C => (1 : ℝ))
    have hsum_R : ∀ i : Fin N,
        ∑ c : Fin C, baseResidual (logitProb (fun i' c' => (H_raw (traj t).1 * (traj t).2) i' c')) y i c = 0 :=
      fun i => by
        unfold baseResidual
        have hC1 : 1 ≤ C := by omega
        let F : LogitSpace N C := fun i' c' => (H_raw (traj t).1 * (traj t).2) i' c'
        have h1 : ∑ c : Fin C, (1 / (N : ℝ)) * (logitProb F i c - if c = y i then (1 : ℝ) else 0) =
            (1 / (N : ℝ)) * (∑ c : Fin C, logitProb F i c - ∑ c : Fin C, (if c = y i then (1 : ℝ) else 0)) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        change ∑ c : Fin C, (1 / (N : ℝ)) * (logitProb F i c - if c = y i then (1 : ℝ) else 0) = 0
        rw [h1, logitProb_sum_one hC1 F i]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self, mul_zero]
    have hgrad_zero : (((H_raw (traj t).1)ᵀ *
        Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw (traj t).1 * (traj t).2) i' c')) y i c) *ᵥ
        (fun _ : Fin C => (1 : ℝ))) = 0 := by
      let F : LogitSpace N C := fun i' c' => (H_raw (traj t).1 * (traj t).2) i' c'
      change (((H_raw (traj t).1)ᵀ * Matrix.of fun i c => baseResidual (logitProb F) y i c) *ᵥ
        (fun _ : Fin C => (1 : ℝ))) = 0
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, mul_one, Pi.zero_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum, hsum_R i, mul_zero]
    dsimp [step]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hgrad_zero, smul_zero, sub_zero]
    exact ih

/-- **Eigenvalue-Floor Corollary of Lemma A.23(2) (`unified_two_phase_loewner_cone_corollary`)**:
Derives the `δ_G ^ r * δ_D ^ r` determinant floor and `InBilateralLoewnerCone` premises of
`unified_two_phase_jet_ratchet_closure` directly from minimum-eigenvalue (quadratic-form) floors
`δ_G > 0`, `δ_D > 0` at `T₁` via `active_shell_gram_posDef_and_det`. -/
theorem unified_two_phase_loewner_cone_corollary (Act : OrderKJetMotherWavelet)
    {z_2 : ℝ} (hz2 : z_2 ∈ Act.S_active)
    {L r r_samp : ℕ} (m : Fin (L + 1) → ℕ) (T₁ T : ℕ) (hT : T₁ ≤ T)
    (C : ℕ → ∀ l : Fin (L + 1), Matrix (Fin (m l)) (Fin r) ℝ)
    (V : ℕ → ∀ l : Fin L, Matrix (Fin (m l.succ)) (Fin r) ℝ)
    (z : ℕ → ∀ l : Fin L, Fin r_samp → Fin (m l.succ) → ℝ)
    (K4_phase1 E_l2 : ℕ → Fin L → ℝ) (loss : ℕ → ℝ)
    {ρ₀ δ_G δ_D θ_out c_step κ_read ε_goal : ℝ} {κ_G κ_D : Fin L → ℝ}
    (hρ₀ : 0 < ρ₀) (hδG : 0 < δ_G) (hδD : 0 < δ_D)
    (hθ0 : 0 ≤ θ_out) (hθ1 : θ_out < 1) (hc : 0 < c_step) (hκr : 0 ≤ κ_read) (hε : 0 < ε_goal)
    (hκG : ∀ l, 0 ≤ κ_G l) (hκD : ∀ l, 0 ≤ κ_D l)
    (hEigG : ∀ l : Fin L, ∀ v : Fin r → ℝ, δ_G * (v ⬝ᵥ v) ≤ quadForm (gram (C T₁ l.succ)) v)
    (hEigD : ∀ l : Fin L, ∀ v : Fin r → ℝ, δ_D * (v ⬝ᵥ v) ≤ quadForm (gram (V T₁ l)) v)
    (hAlignT1 : ∀ l : Fin L, ρ₀ ≤ grassmannAlign (V T₁ l) (C T₁ l.succ))
    (hStepG : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ (δ_G ^ r) (δ_D ^ r) →
      RelLower (gram (C t l.succ)) (gram (C (t + 1) l.succ)) (1 + κ_G l))
    (hStepD : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ (δ_G ^ r) (δ_D ^ r) →
      RelLower (gram (V t l)) (gram (V (t + 1) l)) (1 + κ_D l))
    (hStepAlign : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ (δ_G ^ r) (δ_D ^ r) →
      ρ₀ ≤ grassmannAlign (V (t + 1) l) (C (t + 1) l.succ))
    (hDescent : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t →
      loss (t + 1) ≤ loss t - c_step * (1 + κ_read) ^ (t - T₁) * (1 - Real.exp (-loss t)) ^ 2) :
    let w_min : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.h)
    let r_act : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.L_σ)
    0 < w_min ∧ 0 < r_act ∧
      ∃ r_shift ≤ Act.k_star - 2,
        let z_c : ℝ := z_2 + ((r_shift : ℝ) + 1) * Act.h
        (∀ t ≤ T₁, ∀ l : Fin L,
          ∑ a : Fin r_samp, ∑ j : Fin (m l.succ), (z t l a j - z_c) ^ 4 ≤ K4_phase1 t l * (m l.succ : ℝ)) →
        (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L, ∀ u : Fin r → ℝ,
          ∑ i : Fin r, ((outlierPairing (V t l) (C t l.succ) (bulkNeurons (z t l) z_c r_act)).mulVec u i) ^ 2 ≤
            θ_out ^ 2 * ∑ i : Fin r, ((pairing (V t l) (C t l.succ)).mulVec u i) ^ 2) →
        (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L,
          ∑ a : Fin r_samp, ∑ j : Fin (m l.succ), (z t l a j - z_c) ^ 2 ≤ E_l2 t l) →
        (∀ t ≤ T₁, ∀ l : Fin L,
          let U₁ := bulkNeurons (z t l) z_c r_act
          ((Finset.univ \ U₁).card : ℝ) ≤ (K4_phase1 t l * (m l.succ : ℝ)) / r_act ^ 4 ∧
            ∀ j ∈ U₁, ∀ a : Fin r_samp, w_min ≤ symSecant Act.σ Act.h (z t l a j)) ∧
        (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L,
          let U := bulkNeurons (z t l) z_c r_act
          InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ (δ_G ^ r) (δ_D ^ r) ∧
            ((Finset.univ \ U).card : ℝ) ≤ E_l2 t l / r_act ^ 2 ∧
            (1 - θ_out) ^ (2 * r) * ρ₀ * (1 + κ_G l) ^ (r * (t - T₁)) *
                (1 + κ_D l) ^ (r * (t - T₁)) * δ_G ^ r * δ_D ^ r ≤
              (pairing (V t l) (C t l.succ) - outlierPairing (V t l) (C t l.succ) U).det ^ 2) ∧
        ((∃ t ≤ T, loss t ≤ ε_goal) ∨
          (∀ t ≤ T, ε_goal < loss t) ∧
            Paper.Library.CoherentFitting.SpacetimeClosure.TwoPhaseJetRatchetClosure.ratchetDropSum
              (T - T₁) c_step κ_read ε_goal < loss T₁ - ε_goal) ∧
        (loss T₁ - ε_goal ≤
            Paper.Library.CoherentFitting.SpacetimeClosure.TwoPhaseJetRatchetClosure.ratchetDropSum
              (T - T₁) c_step κ_read ε_goal →
          ∃ t ≤ T, loss t ≤ ε_goal) := by
  have hIgnite : ∀ l : Fin L, InBilateralLoewnerCone (V T₁ l) (C T₁ l.succ) ρ₀ (δ_G ^ r) (δ_D ^ r) := fun l => by
    have hGram_of_eig : ∀ {q : ℕ} (M : Matrix (Fin q) (Fin r) ℝ) {δ : ℝ}, 0 < δ →
        (∀ v : Fin r → ℝ, δ * (v ⬝ᵥ v) ≤ quadForm (gram M) v) →
        (gram M).PosDef ∧ δ ^ r ≤ (gram M).det := by
      intro q M δ hδ hq
      have hco : ∀ v : Fin r → ℝ, δ * (v ⬝ᵥ v) ≤
          (((1 : Matrix (Fin r) (Fin r) ℝ)ᵀ * Mᵀ)ᵀ *ᵥ v) ⬝ᵥ
            (((1 : Matrix (Fin r) (Fin r) ℝ)ᵀ * Mᵀ)ᵀ *ᵥ v) := fun v => by
        have hid : (((1 : Matrix (Fin r) (Fin r) ℝ)ᵀ * Mᵀ)ᵀ *ᵥ v) ⬝ᵥ
            (((1 : Matrix (Fin r) (Fin r) ℝ)ᵀ * Mᵀ)ᵀ *ᵥ v) = quadForm (gram M) v := by
          rw [Matrix.transpose_one, Matrix.one_mul, Matrix.transpose_transpose]
          unfold quadForm gram
          symm
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [hid]
        exact hq v
      have hres := active_shell_gram_posDef_and_det (1 : Matrix (Fin r) (Fin r) ℝ) Mᵀ hδ hco
      simpa only [Matrix.transpose_one, Matrix.one_mul, Matrix.transpose_transpose] using hres
    obtain ⟨hPDG, hDetG⟩ := hGram_of_eig (C T₁ l.succ) hδG (hEigG l)
    obtain ⟨hPDD, hDetD⟩ := hGram_of_eig (V T₁ l) hδD (hEigD l)
    exact ⟨hPDG, hPDD, hDetG, hDetD, hAlignT1 l⟩
  exact unified_two_phase_jet_ratchet_closure Act hz2 m T₁ T hT C V z K4_phase1 E_l2 loss
    hρ₀ (pow_pos hδG r) (pow_pos hδD r) hθ0 hθ1 hc hκr hε hκG hκD
    hIgnite hStepG hStepD hStepAlign hDescent


/-- **Direct Trajectory Wiring of Lemma A.23(2) (`trajectory_loewner_cone_and_ratchet`)**:
Invokes `unified_two_phase_loewner_cone_corollary` directly on EVERY actual Phase-II trajectory
matrix `G_of t = (Uᵀ * H_emp (traj t).1)ᵀ` (`T_1 ≤ t ≤ τ_star`) and on the actual shifted trajectory
loss `fun s => loss_t (T_1 + s)`, extracting `0 < w_min`, `0 < r_act`, `InBilateralLoewnerCone`,
the `μ_eff ^ r_task * μ_eff ^ r_task ≤ (pairing (G_of t) (G_of t)).det ^ 2` determinant floor, the
per-step exponential-tail ratchet stopping dichotomy, and the full-horizon `ratchetDropSum` stopping
clause directly from `unified_two_phase_loewner_cone_corollary` with ZERO discarded cone,
determinant, or ratchet-drop outputs. -/
theorem trajectory_loewner_cone_and_ratchet
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {m_L r_task : ℕ} {T_1 τ_star : ℕ} (hT1_le_τ : T_1 ≤ τ_star)
    (G_of : ℕ → Matrix (Fin m_L) (Fin r_task) ℝ) (loss_t : ℕ → ℝ)
    {μ_eff c_step ε_goal : ℝ}
    (hμ_eff_pos : 0 < μ_eff) (hc_step_pos : 0 < c_step) (hε_goal : 0 < ε_goal)
    (hCoerc_all : ∀ t, T_1 ≤ t → t ≤ τ_star →
      (∀ v : Fin r_task → ℝ, μ_eff * (v ⬝ᵥ v) ≤ ((G_of t) *ᵥ v) ⬝ᵥ ((G_of t) *ᵥ v)) ∧
      (gram (G_of t)).PosDef)
    (hLoss_pre : ∀ t, T_1 ≤ t → t < τ_star → ε_goal < loss_t t)
    (hDesc_step : ∀ t, T_1 ≤ t → t < τ_star → loss_t (t + 1) ≤ loss_t t - c_step) :
    let w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    0 < w_min ∧ 0 < r_act ∧
    (∃ r_shift ≤ W.k_star - 2,
      let z_c := z_star + ((r_shift : ℝ) + 1) * W.h
      ∀ z : ℝ, |z - z_c| ≤ r_act → w_min ≤ symSecant W.σ W.h z) ∧
    (∀ t, T_1 ≤ t → t ≤ τ_star →
      InBilateralLoewnerCone (G_of t) (G_of t) 1 (μ_eff ^ r_task) (μ_eff ^ r_task) ∧
      μ_eff ^ r_task * μ_eff ^ r_task ≤ (pairing (G_of t) (G_of t)).det ^ 2) ∧
    (∀ t, T_1 ≤ t → t < τ_star →
      loss_t (t + 1) ≤ loss_t t - c_step * (1 - Real.exp (-loss_t t)) ^ 2 ∧
      ((∃ s ≤ t - T_1 + 1, loss_t (T_1 + s) ≤ ε_goal) ∨
        ((∀ s ≤ t - T_1 + 1, ε_goal < loss_t (T_1 + s)) ∧
          c_step * (1 - Real.exp (-ε_goal)) ^ 2 < loss_t t - ε_goal))) ∧
    (loss_t T_1 - ε_goal ≤ ratchetDropSum (τ_star - T_1) c_step 0 ε_goal →
      ∃ s ≤ τ_star - T_1, loss_t (T_1 + s) ≤ ε_goal) := by
  let m_bil : Fin 2 → ℕ := fun _ => m_L
  let loss_p2 : ℕ → ℝ := fun s => loss_t (T_1 + s)
  have hDesc_ratchet : ∀ t, T_1 ≤ t → t < τ_star →
      loss_t (t + 1) ≤ loss_t t - c_step * (1 - Real.exp (-loss_t t)) ^ 2 := fun t ht1 ht2 => by
    have hdrop : loss_t (t + 1) ≤ loss_t t - c_step := hDesc_step t ht1 ht2
    have hlt : 0 < loss_t t := lt_trans hε_goal (hLoss_pre t ht1 ht2)
    have hexp_pos : 0 < Real.exp (-loss_t t) := Real.exp_pos _
    have hexp_lt1 : Real.exp (-loss_t t) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hlt])
    have hsq_le1 : (1 - Real.exp (-loss_t t)) ^ 2 ≤ 1 := by nlinarith only [hexp_pos, hexp_lt1]
    have hmul : c_step * (1 - Real.exp (-loss_t t)) ^ 2 ≤ c_step := by
      nlinarith only [hc_step_pos, hsq_le1]
    linarith only [hdrop, hmul]
  have hEig_t : ∀ t, T_1 ≤ t → t ≤ τ_star → ∀ _l : Fin 1, ∀ v : Fin r_task → ℝ,
      μ_eff * (v ⬝ᵥ v) ≤ quadForm (gram (G_of t)) v := fun t ht1 ht2 _ v => by
    have hid : quadForm (gram (G_of t)) v = ((G_of t) *ᵥ v) ⬝ᵥ ((G_of t) *ᵥ v) := by
      unfold quadForm gram
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hid]
    exact (hCoerc_all t ht1 ht2).1 v
  have hAlign_t : ∀ t, T_1 ≤ t → t ≤ τ_star → ∀ _l : Fin 1,
      (1 : ℝ) ≤ grassmannAlign (G_of t) (G_of t) := fun t ht1 ht2 _ => by
    have hdet_pos : 0 < (gram (G_of t)).det := (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (hCoerc_all t ht1 ht2).2)
    have hpair_eq : pairing (G_of t) (G_of t) = gram (G_of t) := rfl
    unfold grassmannAlign Paper.Library.Common.GramLoewner.areaDet
    rw [hpair_eq]
    have hne : (gram (G_of t)).det ≠ 0 := hdet_pos.ne'
    rw [sq, div_self (mul_ne_zero hne hne)]
  have hOut_zero : ∀ (M : Matrix (Fin m_L) (Fin r_task) ℝ) (z_c r_act : ℝ),
      outlierPairing M M (bulkNeurons (fun i : Fin 0 => Fin.elim0 i) z_c r_act) = 0 := fun M z_c r_act => by
    have hbulk : bulkNeurons (m := m_L) (fun i : Fin 0 => Fin.elim0 i) z_c r_act =
        (Finset.univ : Finset (Fin m_L)) := by
      ext j
      simp [bulkNeurons]
    have hproj : outlierProj (Finset.univ : Finset (Fin m_L)) = 0 := by
      ext i j
      simp [outlierProj, Matrix.diagonal]
    unfold outlierPairing
    rw [hbulk, hproj, Matrix.mul_zero, Matrix.zero_mul]
  -- (A) Per-step `T_1 ≤ t ≤ τ_star` invocation directly on actual `G_of t` and `loss_p2`
  have hCone_all : ∀ t, T_1 ≤ t → t ≤ τ_star →
      InBilateralLoewnerCone (G_of t) (G_of t) 1 (μ_eff ^ r_task) (μ_eff ^ r_task) ∧
      μ_eff ^ r_task * μ_eff ^ r_task ≤ (pairing (G_of t) (G_of t)).det ^ 2 := fun t ht1 ht2 => by
    have hA23_t := unified_two_phase_loewner_cone_corollary W hz_star (L := 1) (r := r_task) (r_samp := 0)
      m_bil (t - T_1) (t - T_1) le_rfl (fun _ _ => G_of t) (fun _ _ => G_of t)
      (fun _ _ i => Fin.elim0 i) (fun _ _ => 0) (fun _ _ => 0) loss_p2
      (ρ₀ := 1) (δ_G := μ_eff) (δ_D := μ_eff) (θ_out := 0) (c_step := c_step)
      (κ_read := 0) (ε_goal := ε_goal) (κ_G := fun _ => 0) (κ_D := fun _ => 0)
      zero_lt_one hμ_eff_pos hμ_eff_pos le_rfl zero_lt_one hc_step_pos le_rfl hε_goal
      (fun _ => le_rfl) (fun _ => le_rfl)
      (hEig_t t ht1 ht2) (hEig_t t ht1 ht2) (hAlign_t t ht1 ht2)
      (fun _ hs1 hs2 _ _ _ => by omega)
      (fun _ hs1 hs2 _ _ _ => by omega)
      (fun _ hs1 hs2 _ _ _ => by omega)
      (fun _ hs1 hs2 _ => by omega)
    obtain ⟨_, _, _, _, hImp_t⟩ := hA23_t
    have hOut_t := hImp_t
      (fun _ _ _ => by simp)
      (fun _ _ _ _ _ u => by rw [hOut_zero]; simp)
      (fun _ _ _ _ _ => by simp)
    have hpre_t : ∀ s < t - T_1, ε_goal < loss_p2 s := fun s hs =>
      hLoss_pre (T_1 + s) (Nat.le_add_right _ _) (by omega)
    obtain ⟨hCone_t, _, hDetSq_t⟩ := hOut_t.2.1 (t - T_1) le_rfl le_rfl hpre_t ⟨0, by omega⟩
    rw [hOut_zero, sub_zero, Nat.sub_self, mul_zero, pow_zero, sub_zero, one_pow,
      one_mul, mul_one, mul_one, one_mul] at hDetSq_t
    exact ⟨hCone_t, hDetSq_t⟩
  -- (B) Per-step `T_1 ≤ t < τ_star` invocation directly on actual `G_of t` and 1-step `loss_p2`
  have hStep_all : ∀ t, T_1 ≤ t → t < τ_star →
      loss_t (t + 1) ≤ loss_t t - c_step * (1 - Real.exp (-loss_t t)) ^ 2 ∧
      ((∃ s ≤ t - T_1 + 1, loss_t (T_1 + s) ≤ ε_goal) ∨
        ((∀ s ≤ t - T_1 + 1, ε_goal < loss_t (T_1 + s)) ∧
          c_step * (1 - Real.exp (-ε_goal)) ^ 2 < loss_t t - ε_goal)) := fun t ht1 ht2 => by
    have hA23_step := unified_two_phase_loewner_cone_corollary W hz_star (L := 1) (r := r_task) (r_samp := 0)
      m_bil (t - T_1) (t - T_1 + 1) (Nat.le_succ _) (fun _ _ => G_of t) (fun _ _ => G_of t)
      (fun _ _ i => Fin.elim0 i) (fun _ _ => 0) (fun _ _ => 0) loss_p2
      (ρ₀ := 1) (δ_G := μ_eff) (δ_D := μ_eff) (θ_out := 0) (c_step := c_step)
      (κ_read := 0) (ε_goal := ε_goal) (κ_G := fun _ => 0) (κ_D := fun _ => 0)
      zero_lt_one hμ_eff_pos hμ_eff_pos le_rfl zero_lt_one hc_step_pos le_rfl hε_goal
      (fun _ => le_rfl) (fun _ => le_rfl)
      (hEig_t t ht1 ht2.le) (hEig_t t ht1 ht2.le) (hAlign_t t ht1 ht2.le)
      (fun _ _ _ _ _ _ v => by simp)
      (fun _ _ _ _ _ _ v => by simp)
      (fun _ _ _ _ l _ => hAlign_t t ht1 ht2.le l)
      (fun s hs1 hs2 _ => by
        have hs_eq : s = t - T_1 := by omega
        subst hs_eq
        have hts : T_1 + (t - T_1) = t := Nat.add_sub_of_le ht1
        have hts1 : T_1 + (t - T_1 + 1) = t + 1 := by omega
        simpa only [loss_p2, hts, hts1, add_zero, one_pow, mul_one] using hDesc_ratchet t ht1 ht2)
    obtain ⟨_, _, _, _, hImp_s⟩ := hA23_step
    have hOut_s := hImp_s
      (fun _ _ _ => by simp)
      (fun _ _ _ _ _ u => by rw [hOut_zero]; simp)
      (fun _ _ _ _ _ => by simp)
    have hStop_s := hOut_s.2.2.1
    have hdrop1 : ratchetDropSum ((t - T_1 + 1) - (t - T_1)) c_step 0 ε_goal =
        c_step * (1 - Real.exp (-ε_goal)) ^ 2 := by
      have hsub1 : (t - T_1 + 1) - (t - T_1) = 1 := by omega
      rw [hsub1]
      unfold ratchetDropSum
      simp
    have hts : loss_p2 (t - T_1) = loss_t t := by
      dsimp [loss_p2]
      rw [Nat.add_sub_of_le ht1]
    rw [hdrop1, hts] at hStop_s
    exact ⟨hDesc_ratchet t ht1 ht2, hStop_s⟩
  -- (C) Full Phase-II horizon `0 → τ_star - T_1` invocation extracting `hw_pos`, `hr_pos`, and `ratchetDropSum` stopping
  have hA23_full := unified_two_phase_loewner_cone_corollary W hz_star (L := 1) (r := r_task) (r_samp := 0)
    m_bil 0 (τ_star - T_1) (Nat.zero_le _) (fun _ _ => G_of T_1) (fun _ _ => G_of T_1)
    (fun _ _ i => Fin.elim0 i) (fun _ _ => 0) (fun _ _ => 0) loss_p2
    (ρ₀ := 1) (δ_G := μ_eff) (δ_D := μ_eff) (θ_out := 0) (c_step := c_step)
    (κ_read := 0) (ε_goal := ε_goal) (κ_G := fun _ => 0) (κ_D := fun _ => 0)
    zero_lt_one hμ_eff_pos hμ_eff_pos le_rfl zero_lt_one hc_step_pos le_rfl hε_goal
    (fun _ => le_rfl) (fun _ => le_rfl)
    (hEig_t T_1 le_rfl hT1_le_τ) (hEig_t T_1 le_rfl hT1_le_τ) (hAlign_t T_1 le_rfl hT1_le_τ)
    (fun _ _ _ _ _ _ v => by simp)
    (fun _ _ _ _ _ _ v => by simp)
    (fun _ _ _ _ l _ => hAlign_t T_1 le_rfl hT1_le_τ l)
    (fun s _ hs2 _ => by
      have h1 : T_1 + (s + 1) = (T_1 + s) + 1 := by omega
      simpa only [loss_p2, h1, add_zero, one_pow, mul_one] using
        hDesc_ratchet (T_1 + s) (Nat.le_add_right _ _) (by omega))
  obtain ⟨hw_pos, hr_pos, _, _, hImp_full⟩ := hA23_full
  have hOut_full := hImp_full
    (fun _ _ _ => by simp)
    (fun _ _ _ _ _ u => by rw [hOut_zero]; simp)
    (fun _ _ _ _ _ => by simp)
  have hCap_full : loss_t T_1 - ε_goal ≤ ratchetDropSum (τ_star - T_1) c_step 0 ε_goal →
      ∃ s ≤ τ_star - T_1, loss_t (T_1 + s) ≤ ε_goal := by
    simpa only [loss_p2, Nat.add_zero, Nat.sub_zero] using hOut_full.2.2.2
  obtain ⟨_, _, r_s, hr_s_le, _, _, hball⟩ := W.derived_active_ball_secant_floor hz_star
  exact ⟨hw_pos, hr_pos, ⟨r_s, hr_s_le, fun z hz => hball z hz⟩, hCone_all, hStep_all, hCap_full⟩

/-- **Pure `L^2` Cell-Representative Margin Transfer (`valley_margin_from_cell_rep_l2`)**:
ZERO `L^∞` sample cap! Transfers valley-average margin `HasClassMargin f_emp y_val γ_raw`
to cell-representative average `f_mean_μ` using global Lipschitz `L_eff` and pure empirical `L^2`
cell variance `(1 / N_val) * ∑ s, vecNormSq (feat (ω_val s) - feat (x_rep (cellOf (ω_val s)))) ≤ δ_emp_sq`. -/
lemma valley_margin_from_cell_rep_l2
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell] {C d N_val : ℕ}
    (hN_val : 0 < N_val) (cellOf : X → A_cell) (ω_val : Fin N_val → X) (x_rep : A_cell → X)
    (feat : X → Fin d → ℝ) (f : X → Fin C → ℝ) (f_emp : Fin C → ℝ) (y_val : Fin C)
    {γ_raw L_eff δ_emp_sq : ℝ}
    (hL_nn : 0 ≤ L_eff) (hδ_nn : 0 ≤ δ_emp_sq)
    (hLip : ∀ x x' : X, vecNorm (f x - f x') ≤ L_eff * vecNorm (feat x - feat x'))
    (hAvg : ∀ c' : Fin C, (1 / (N_val : ℝ)) * ∑ s : Fin N_val, f (ω_val s) c' = f_emp c')
    (hEmpL2 : (1 / (N_val : ℝ)) * ∑ s : Fin N_val,
        vecNormSq (feat (ω_val s) - feat (x_rep (cellOf (ω_val s)))) ≤ δ_emp_sq)
    (hMargin : HasClassMargin f_emp y_val γ_raw) :
    let f_mean_μ : Fin C → ℝ := fun c' =>
      ∑ a : A_cell, empMeasure (cellOf ∘ ω_val) a * f (x_rep a) c'
    HasClassMargin f_mean_μ y_val (γ_raw - Real.sqrt 2 * L_eff * Real.sqrt δ_emp_sq) := by
  intro f_mean_μ
  have hNv_pos : (0 : ℝ) < (N_val : ℝ) := Nat.cast_pos.mpr hN_val
  have hf_mean_eq : ∀ c' : Fin C,
      f_mean_μ c' = (1 / (N_val : ℝ)) * ∑ s : Fin N_val, f (x_rep (cellOf (ω_val s))) c' := by
    intro c'
    dsimp [f_mean_μ]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N_val)))
      (t := (Finset.univ : Finset A_cell)) (g := cellOf ∘ ω_val)
      (fun s _ => Finset.mem_univ _) (fun s => f (x_rep (cellOf (ω_val s))) c')
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcon : ∑ s ∈ Finset.univ.filter (fun s : Fin N_val => (cellOf ∘ ω_val) s = a),
        f (x_rep (cellOf (ω_val s))) c' =
        ((Finset.univ.filter (fun s : Fin N_val => (cellOf ∘ ω_val) s = a)).card : ℝ) * f (x_rep a) c' := by
      have h1 : ∑ s ∈ Finset.univ.filter (fun s : Fin N_val => (cellOf ∘ ω_val) s = a),
          f (x_rep (cellOf (ω_val s))) c' =
          ∑ _s ∈ Finset.univ.filter (fun s : Fin N_val => (cellOf ∘ ω_val) s = a), f (x_rep a) c' :=
        Finset.sum_congr rfl fun s hs => by rw [show cellOf (ω_val s) = a from (Finset.mem_filter.mp hs).2]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    rw [hcon]
    unfold empMeasure
    rw [mul_assoc]
    exact congrArg (fun x => (1 / (N_val : ℝ)) * (x * f (x_rep a) c'))
      (congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (Finset.ext fun s => by simp)))
  have hdiff_sq : vecSq (fun c' => f_mean_μ c' - f_emp c') ≤ (L_eff * Real.sqrt δ_emp_sq) ^ 2 := by
    unfold vecSq
    have hcoord : ∀ c' : Fin C,
        (f_mean_μ c' - f_emp c') ^ 2 ≤
          (1 / (N_val : ℝ)) * ∑ s : Fin N_val, (f (x_rep (cellOf (ω_val s))) c' - f (ω_val s) c') ^ 2 := fun c' => by
      have hsub : f_mean_μ c' - f_emp c' =
          (1 / (N_val : ℝ)) * ∑ s : Fin N_val, (f (x_rep (cellOf (ω_val s))) c' - f (ω_val s) c') := by
        rw [hf_mean_eq c', ← hAvg c', ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hsub]
      have hcs : (∑ s : Fin N_val, (f (x_rep (cellOf (ω_val s))) c' - f (ω_val s) c')) ^ 2 ≤
          (N_val : ℝ) * ∑ s : Fin N_val, (f (x_rep (cellOf (ω_val s))) c' - f (ω_val s) c') ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N_val))
          (fun _ => (1 : ℝ)) (fun s => f (x_rep (cellOf (ω_val s))) c' - f (ω_val s) c')
      rw [mul_pow, _root_.one_div_pow]
      calc (1 / (N_val : ℝ) ^ 2) * (∑ s : Fin N_val, (f (x_rep (cellOf (ω_val s))) c' - f (ω_val s) c')) ^ 2
          ≤ (1 / (N_val : ℝ) ^ 2) * ((N_val : ℝ) * ∑ s : Fin N_val,
              (f (x_rep (cellOf (ω_val s))) c' - f (ω_val s) c') ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (1 / (N_val : ℝ)) * ∑ s : Fin N_val, (f (x_rep (cellOf (ω_val s))) c' - f (ω_val s) c') ^ 2 := by
            field_simp [hNv_pos.ne']
    have hsum_c : ∑ c' : Fin C, (f_mean_μ c' - f_emp c') ^ 2 ≤
        (1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (f (x_rep (cellOf (ω_val s))) - f (ω_val s)) := by
      calc ∑ c' : Fin C, (f_mean_μ c' - f_emp c') ^ 2
          ≤ ∑ c' : Fin C, (1 / (N_val : ℝ)) * ∑ s : Fin N_val,
              (f (x_rep (cellOf (ω_val s))) c' - f (ω_val s) c') ^ 2 :=
            Finset.sum_le_sum fun c' _ => hcoord c'
        _ = (1 / (N_val : ℝ)) * ∑ s : Fin N_val,
              ∑ c' : Fin C, (f (x_rep (cellOf (ω_val s))) c' - f (ω_val s) c') ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ = (1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (f (x_rep (cellOf (ω_val s))) - f (ω_val s)) := rfl
    have hpt : ∀ s : Fin N_val,
        vecNormSq (f (x_rep (cellOf (ω_val s))) - f (ω_val s)) ≤
          L_eff ^ 2 * vecNormSq (feat (ω_val s) - feat (x_rep (cellOf (ω_val s)))) := fun s => by
      have h1 := hLip (x_rep (cellOf (ω_val s))) (ω_val s)
      have h2 := pow_le_pow_left₀ (vecNorm_nonneg _) h1 2
      rw [sq_vecNorm, mul_pow, sq_vecNorm] at h2
      have hsym : vecNormSq (feat (x_rep (cellOf (ω_val s))) - feat (ω_val s)) =
          vecNormSq (feat (ω_val s) - feat (x_rep (cellOf (ω_val s)))) := by
        unfold vecNormSq
        refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
      rw [hsym] at h2
      exact h2
    calc ∑ c' : Fin C, (f_mean_μ c' - f_emp c') ^ 2
        ≤ (1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (f (x_rep (cellOf (ω_val s))) - f (ω_val s)) := hsum_c
      _ ≤ (1 / (N_val : ℝ)) * ∑ s : Fin N_val,
            L_eff ^ 2 * vecNormSq (feat (ω_val s) - feat (x_rep (cellOf (ω_val s)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hpt s) (by positivity)
      _ = L_eff ^ 2 * ((1 / (N_val : ℝ)) * ∑ s : Fin N_val,
            vecNormSq (feat (ω_val s) - feat (x_rep (cellOf (ω_val s))))) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ L_eff ^ 2 * δ_emp_sq := mul_le_mul_of_nonneg_left hEmpL2 (sq_nonneg _)
      _ = (L_eff * Real.sqrt δ_emp_sq) ^ 2 := by rw [mul_pow, Real.sq_sqrt hδ_nn]
  have htr := (l2_logit_perturbation_sqrt_two_margin_transfer f_emp f_mean_μ y_val).1
    (γ₀ := γ_raw) (Δ := Real.sqrt 2 * L_eff * Real.sqrt δ_emp_sq)
    (by positivity) hMargin
    (by
      have hsq : (Real.sqrt 2 * L_eff * Real.sqrt δ_emp_sq) ^ 2 = 2 * (L_eff * Real.sqrt δ_emp_sq) ^ 2 := by
        rw [mul_assoc, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hsq]
      exact mul_le_mul_of_nonneg_left hdiff_sq (by norm_num))
  exact htr


end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
