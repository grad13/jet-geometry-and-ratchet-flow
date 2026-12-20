module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.OneStepExpectedDescent
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.PerturbedPathwiseDischarge
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.MinibatchRatchetEnclosure`

Rock 5b Flagship (`minibatch_cesgd_valley_poincare_ratchet_enclosure`): Phase-I non-lazy coupling →
Phase-II bounded-noise mini-batch CE-SGD arrival → Wall 2 population & unseen test risk ceiling.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
  (frobSq_nonneg active_shell_coercivity_gradient_floor)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_add_le)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel (infoNCELoss_nonneg_unit)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (valleyFinset valleyCard valleyAvg within_valley_poincare_minibatch_bridge
   lse_valley_quotient_identity_and_margin_discharge)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (frob_add_le frob_sub_le frobSq_transpose)
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
  (prodWeight empMeasure pushCellDist InGoodCellCoverage)
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
  (stageHiddenEval stageNetworkEval skipStageNetworkEval skipStageHiddenEval_zero_skip
   skipStageNetwork_lipschitz_of_op cellMeanVec
   bregman_effective_lipschitz_intra_cell_enclosure_l2_cell)

noncomputable section
set_option autoImplicit false

/-- Multi-stage hidden affine weight family `A_ℓ : Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ`. -/
abbrev MultiStageWeights (m : ℕ → ℕ) :=
  ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ

/-- Multi-stage hidden layer Frobenius sum distance `∑_{ℓ < L} ‖A₁ ℓ - A₂ ℓ‖_F`. -/
def multiStageFrobDist {m : ℕ → ℕ} (L : ℕ) (A₁ A₂ : MultiStageWeights m) : ℝ :=
  ∑ ℓ ∈ Finset.range L, Real.sqrt (frobSq (A₁ ℓ - A₂ ℓ))

/-- Legacy alias for `multiStageFrobDist`. -/
abbrev stageOpsFrobDist := @multiStageFrobDist

private lemma multiStageFrobDist_nonneg {m : ℕ → ℕ} (L : ℕ) (A₁ A₂ : MultiStageWeights m) :
    0 ≤ multiStageFrobDist L A₁ A₂ :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

private lemma multiStageFrobDist_self {m : ℕ → ℕ} (L : ℕ) (A : MultiStageWeights m) :
    multiStageFrobDist L A A = 0 := by
  simp [multiStageFrobDist, frobSq]

private lemma multiStageFrobDist_symm {m : ℕ → ℕ} (L : ℕ) (A₁ A₂ : MultiStageWeights m) :
    multiStageFrobDist L A₁ A₂ = multiStageFrobDist L A₂ A₁ := by
  unfold multiStageFrobDist
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  congr 1
  unfold frobSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.sub_apply]
  ring

private lemma multiStageFrobDist_tri {m : ℕ → ℕ} (L : ℕ) (A₁ A₂ A₃ : MultiStageWeights m) :
    multiStageFrobDist L A₁ A₃ ≤ multiStageFrobDist L A₁ A₂ + multiStageFrobDist L A₂ A₃ := by
  unfold multiStageFrobDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  simpa [sub_add_sub_cancel] using frob_add_le (A₁ ℓ - A₂ ℓ) (A₂ ℓ - A₃ ℓ)

private lemma empiricalCELoss_eq_avg_infoNCELoss_mb {N C : ℕ} (hC : 1 ≤ C)
    (f : Fin N → Fin C → ℝ) (y : Fin N → Fin C) :
    empiricalCELoss f y = (1 / (N : ℝ)) * ∑ s : Fin N, infoNCELoss 1 (y s) (f s) := by
  unfold empiricalCELoss empiricalCELossFromProb infoNCELoss
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hS_pos : 0 < ∑ c : Fin C, Real.exp (f s c) :=
    Finset.sum_pos (fun c _ => Real.exp_pos (f s c)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  simp only [logitProb, div_one]
  rw [Real.log_div (Real.exp_pos _).ne' hS_pos.ne', Real.log_exp]
  ring

private lemma margin_transfer_of_vecNorm_le {C : ℕ} (u v : Fin C → ℝ) (y : Fin C) {γ δ : ℝ}
    (hM : HasClassMargin u y γ) (hdiff : vecNorm (v - u) ≤ δ) :
    HasClassMargin v y (γ - Real.sqrt 2 * δ) := by
  intro c hc
  have huc : γ ≤ u y - u c := hM c hc
  have hsq : ((v y - u y) - (v c - u c)) ^ 2 ≤ 2 * vecNormSq (v - u) := by
    have h2 : ((v y - u y) - (v c - u c)) ^ 2 ≤ 2 * (v y - u y) ^ 2 + 2 * (v c - u c) ^ 2 := by
      nlinarith [sq_nonneg ((v y - u y) + (v c - u c))]
    have hpair : (v y - u y) ^ 2 + (v c - u c) ^ 2 ≤ ∑ k : Fin C, (v k - u k) ^ 2 := by
      have hsub : ({y, c} : Finset (Fin C)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg (v k - u k))
      rwa [Finset.sum_pair hc.symm] at hsum
    unfold vecNormSq; simp only [Pi.sub_apply]; linarith
  have habs : |(v y - u y) - (v c - u c)| ≤ Real.sqrt 2 * δ := by
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul zero_le_two] at hrt
    exact hrt.trans (mul_le_mul_of_nonneg_left hdiff (Real.sqrt_nonneg 2))
  have hlo := (abs_le.mp habs).1
  linarith

/-- **Rock 5 Flagship Theorem (`minibatch_cesgd_valley_poincare_ratchet_enclosure`)**:
Phase-II (`T_1 → τ_*`) post-ignition without-replacement mini-batch CE-SGD (`1 ≤ L`, `1 ≤ B ≤ N`,
strictly covering `1 ≤ B < N` and full-batch `B = N`) end-to-end Ratchet Enclosure with
**ZERO `∀ t` / `traj t` premises (Lock 1)** and **ZERO `t = 0` coercivity or lazy ball at `t = 0`**:
1. Requires **`1 ≤ L`** (genuine `(M2)` hidden feature evaluation `W.σ` at depth `L ≥ 1`, excluding
   hidden-free `L = 0` trivializations);
2. Enters at Phase-I ignited weights `(A_T1, W_out_T1)` at step `T_1` with macroscopic Phase-I
   displacement `0 < c_macro ≤ multiStageFrobDist L A_T1 A_0` and Phase-II radius
   `B_hid ≤ (1 / 2) * c_macro`, preserving non-lazy displacement
   `(1 / 2) * c_macro ≤ multiStageFrobDist L (traj τ_star).1 A_0` and `(traj τ_star).1 ≠ A_0`
   at arrival;
3. **Pathwise event conditioning vs. unconditional expectation**: this pathwise arrival enclosure
   is conditioned explicitly on the Poincaré-typical batch event `hBatch_typical` along the
   post-ignition mini-batch stream `S_seq (T_1 + t)`, whereas the **unconditional** one-step
   expected CE descent over all uniform without-replacement `B`-subsets `F_B` (zero event
   conditioning) is proved directly in `minibatch_one_step_expected_ce_descent` above;
4. Invokes Lemma A.22(2) (`within_valley_poincare_minibatch_bridge` via
   `minibatch_readout_poincare_variance_bound`) directly in the proof term, discharges finite
   arrival `empiricalCELoss ≤ ε_goal` in `τ_star ≤ T_max` Phase-II steps, automatically converts
   `empiricalCELoss ≤ ε_goal` into valley-`y_val` cell-mean class margin
   `γ_tr_eff = log(π_min / (2 ε_goal)) - √2 * L_eff * δ_tr_rep`, and feeds the stopped mini-batch
   predictor `traj τ_star` directly into Wall 2
   (`bregman_effective_lipschitz_intra_cell_enclosure_l2_cell`, pure `L^2(π_X)` intra-cell
   variance `δ_cell_sq`) to yield explicit population and unseen `N'`-sample test-risk ceilings `R_lip`. -/
theorem minibatch_cesgd_valley_poincare_ratchet_enclosure
    {X_val A_cell : Type*} [Fintype X_val] [Fintype A_cell] [DecidableEq A_cell]
    {m : ℕ → ℕ} {N N_val N' B C r_task : ℕ} (L : ℕ) (hL : 1 ≤ L) (W : OrderKJetMotherWavelet)
    (hN : 2 ≤ N) (hN_val : 0 < N_val) (hN' : 0 < N') (hB1 : 1 ≤ B) (hBN : B ≤ N) (hC : 2 ≤ C)
    (X_tr : Fin N → Fin (m 0) → ℝ) (y_tr : Fin N → Fin C)
    (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (T_1 : ℕ) (A_0 A_T1 : MultiStageWeights m)
    (W_out_T1 : Matrix (Fin (m L)) (Fin C) ℝ)
    (step_hid : MultiStageWeights m → Matrix (Fin (m L)) (Fin C) ℝ → MultiStageWeights m)
    (S_seq : ℕ → Finset (Fin N))
    (hS_mem : ∀ n : ℕ, S_seq n ∈ (Finset.univ : Finset (Fin N)).powersetCard B)
    (U : Matrix (Fin N) (Fin r_task) ℝ)
    {G_T1 : ℕ → ℝ} {G_outT1 c_macro η_out η_hid μ_act δ_0 Λ_0 B_H L_H B_hid G_hid_cap c_U θ_leak
      ε_goal π_min lam_tr E_W κ_mb σ_bal : ℝ}
    (hc_macro : 0 < c_macro)
    (hPhase1_disp : c_macro ≤ multiStageFrobDist L A_T1 A_0)
    (hBhid_macro : B_hid ≤ (1 / 2 : ℝ) * c_macro)
    (hGT1 : ∀ ℓ, ℓ < L → 0 ≤ G_T1 ℓ) (hGoutT1 : 0 ≤ G_outT1)
    (hWT1_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_T1 ℓ *ᵥ u) ≤ G_T1 ℓ * vecNorm u)
    (hWoutT1_op : ∀ u : Fin (m L) → ℝ, vecNorm (W_out_T1ᵀ *ᵥ u) ≤ G_outT1 * vecNorm u)
    (hU : Uᵀ * U = 1) (hμ : 0 < μ_act) (hδ0 : 0 ≤ δ_0) (hΛ0 : 0 ≤ Λ_0)
    (hBH0 : 0 ≤ B_H) (hBH_act : B_H ≤ (1 / 4 : ℝ) * Real.sqrt μ_act)
    (hcU : 0 < c_U) (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1)
    (hε_goal : 0 < ε_goal) (hπ_min : 0 < π_min) (hεπ : 2 * ε_goal < π_min)
    (hNc_pi : ∀ c : Fin C, π_min * (N : ℝ) ≤ (valleyCard y_tr c : ℝ))
    (hGhid_nn : 0 ≤ G_hid_cap) (hlam_tr : 0 < lam_tr) (hEW_nn : 0 ≤ E_W)
    (hκ_mb : 1 ≤ κ_mb) (hσ_bal : 0 ≤ σ_bal)
    (hCoerc_T1 : ∀ v : Fin r_task → ℝ,
      let H_raw := fun (A : MultiStageWeights m) =>
        Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
      μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw A_T1))ᵀ *ᵥ v) ⬝ᵥ
        ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw A_T1))ᵀ *ᵥ v))
    (hLeak_T1 : ∀ Z : Matrix (Fin N) (Fin C) ℝ,
      let H_raw := fun (A : MultiStageWeights m) =>
        Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
      frobSq ((((1 / Real.sqrt (N : ℝ)) • H_raw A_T1) -
        U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw A_T1)))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z)
    (hOp_T1 : ∀ G : Matrix (Fin (m L)) (Fin C) ℝ,
      let H_raw := fun (A : MultiStageWeights m) =>
        Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
      frobSq (((1 / Real.sqrt (N : ℝ)) • H_raw A_T1) * G) ≤ Λ_0 ^ 2 * frobSq G)
    (hLeakCap : (δ_0 + B_H) ^ 2 * 2 ≤ θ_leak ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U))
    (hLH_nn : 0 ≤ L_H) (hBhid_nn : 0 ≤ B_hid) (hBH_hid : L_H * B_hid ≤ B_H)
    (hLip_H : ∀ A₁ A₂ : MultiStageWeights m,
      let H_raw := fun (A : MultiStageWeights m) =>
        Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
      multiStageFrobDist L A₁ A_T1 ≤ B_hid → multiStageFrobDist L A₂ A_T1 ≤ B_hid →
      Real.sqrt (frobSq ((1 / Real.sqrt (N : ℝ)) • (H_raw A₁ - H_raw A₂))) ≤
        L_H * multiStageFrobDist L A₁ A₂)
    (hStep_hid : ∀ A : MultiStageWeights m,
      ∀ W_m : Matrix (Fin (m L)) (Fin C) ℝ,
      let H_raw := fun (A' : MultiStageWeights m) =>
        Matrix.of fun s j => stageHiddenEval W A' b_lay (X_tr s) L j
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let L_T1 := empiricalCELoss (fun i c => (H_raw A_T1 * W_out_T1) i c) y_tr
      let σ_mb := κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal
      let B_out := Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb
      multiStageFrobDist L A A_T1 ≤ B_hid →
      Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq W_out_T1) + B_out →
      multiStageFrobDist L (step_hid A W_m) A ≤ η_hid * G_hid_cap)
    (hSub_floor : ∀ A : MultiStageWeights m,
      ∀ W_m : Matrix (Fin (m L)) (Fin C) ℝ,
      let H_raw := fun (A' : MultiStageWeights m) =>
        Matrix.of fun s j => stageHiddenEval W A' b_lay (X_tr s) L j
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let L_T1 := empiricalCELoss (fun i c => (H_raw A_T1 * W_out_T1) i c) y_tr
      let σ_mb := κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal
      let B_out := Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb
      multiStageFrobDist L A A_T1 ≤ B_hid →
      Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq W_out_T1) + B_out →
      ε_goal < empiricalCELoss (fun i c => (H_raw A * W_m) i c) y_tr →
      c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
        Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw A * W_m) i' c')) y_tr i c))
    (hPoinc_grad : ∀ A : MultiStageWeights m,
      ∀ W_m : Matrix (Fin (m L)) (Fin C) ℝ,
      let H_raw := fun (A' : MultiStageWeights m) =>
        Matrix.of fun s j => stageHiddenEval W A' b_lay (X_tr s) L j
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let L_T1 := empiricalCELoss (fun i c => (H_raw A_T1 * W_out_T1) i c) y_tr
      let σ_mb := κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal
      let B_out := Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb
      multiStageFrobDist L A A_T1 ≤ B_hid →
      Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq W_out_T1) + B_out →
      lam_tr * ((1 / (N : ℝ)) *
        ∑ s : Fin N, frobSq (sampleCEReadoutGradIntra (H_raw A) W_m y_tr s)) ≤ E_W)
    (hBatch_typical : ∀ n : ℕ, ∀ A : MultiStageWeights m,
      ∀ W_m : Matrix (Fin (m L)) (Fin C) ℝ,
      let H_raw := fun (A' : MultiStageWeights m) =>
        Matrix.of fun s j => stageHiddenEval W A' b_lay (X_tr s) L j
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let L_T1 := empiricalCELoss (fun i c => (H_raw A_T1 * W_out_T1) i c) y_tr
      let σ_mb := κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal
      let B_out := Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb
      let F_B := (Finset.univ : Finset (Fin N)).powersetCard B
      multiStageFrobDist L A A_T1 ≤ B_hid →
      Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq W_out_T1) + B_out →
      frobSq ((1 / (B : ℝ)) • ∑ s ∈ S_seq (T_1 + n), sampleCEReadoutGradIntra (H_raw A) W_m y_tr s) ≤
        κ_mb ^ 2 * ((1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
          frobSq ((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra (H_raw A) W_m y_tr s)) ∧
      Real.sqrt (frobSq (((1 / (B : ℝ)) • ∑ s ∈ S_seq (T_1 + n), sampleCEReadoutGradCoh (H_raw A) W_m y_tr s) -
        ((1 / (N : ℝ)) • ∑ s : Fin N, sampleCEReadoutGradCoh (H_raw A) W_m y_tr s))) ≤ σ_bal)
    (hNoise_margin :
      9 * (κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal) ^ 2 ≤
        (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U)
    (hη_out_pos : 0 < η_out) (hη_out_1 : η_out ≤ 1)
    (hη_out_curv : η_out * 6 * (Λ_0 + B_H) ^ 2 ≤ 1 / 2)
    (hη_out_W : η_out * ((Λ_0 + B_H) * Real.sqrt 2 +
      (κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal)) ≤ 1)
    (hη_hid_nn : 0 ≤ η_hid)
    (hη_hid_drift :
      let H_raw_T1 : Matrix (Fin N) (Fin (m L)) ℝ :=
        Matrix.of fun s j => stageHiddenEval W A_T1 b_lay (X_tr s) L j
      (4 * empiricalCELoss (fun i c => (H_raw_T1 * W_out_T1) i c) y_tr /
        ((1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
        (η_hid * G_hid_cap) ≤ η_out * B_hid)
    (hη_hid_lin :
      let H_raw_T1 : Matrix (Fin N) (Fin (m L)) ℝ :=
        Matrix.of fun s j => stageHiddenEval W A_T1 b_lay (X_tr s) L j
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let L_T1 := empiricalCELoss (fun i c => (H_raw_T1 * W_out_T1) i c) y_tr
      let σ_mb := κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal
      let B_out := Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb
      Real.sqrt 2 * (L_H * (Real.sqrt (frobSq W_out_T1) + B_out + 1) * G_hid_cap) * η_hid ≤
        (η_out / 16) * c_act)
    (hη_hid_quad :
      let H_raw_T1 : Matrix (Fin N) (Fin (m L)) ℝ :=
        Matrix.of fun s j => stageHiddenEval W A_T1 b_lay (X_tr s) L j
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let L_T1 := empiricalCELoss (fun i c => (H_raw_T1 * W_out_T1) i c) y_tr
      let σ_mb := κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal
      let B_out := Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb
      3 * (L_H * (Real.sqrt (frobSq W_out_T1) + B_out + 1) * G_hid_cap) ^ 2 * η_hid ^ 2 ≤
        (η_out / 16) * c_act)
    (cellOf : X_val → A_cell) (π_X : X_val → ℝ) (feat : X_val → Fin (m 0) → ℝ)
    (hπX_nn : ∀ x : X_val, 0 ≤ π_X x) (hπX_sum : ∑ x : X_val, π_X x = 1)
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a)
    (ω : Fin N_val → X_val) (x_rep : A_cell → X_val)
    (K : A_cell → A_cell → ℝ) (y_val : Fin C)
    (hvalley_embed : ∃ e_val : Fin N_val ≃ {s : Fin N // y_tr s = y_val},
      ∀ k : Fin N_val, feat (ω k) = X_tr (e_val k).1)
    {δ_cell_sq δ_tr_rep κ_pop K_max lam_pop γ_test Δ_cell : ℝ}
    (hδ_tr_rep_nn : 0 ≤ δ_tr_rep)
    (hrep_l2 : ∑ x : X_val, π_X x * vecNormSq (feat x - feat (x_rep (cellOf x))) ≤ δ_cell_sq)
    (hrep_tr_l2 : (1 / (N_val : ℝ)) *
      ∑ k : Fin N_val, vecNormSq (feat (x_rep (cellOf (ω k))) - feat (ω k)) ≤ δ_tr_rep ^ 2)
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam_pop : 0 < lam_pop) (hΔ : 0 < Δ_cell)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellDist cellOf π_X a * K a b)
    (hPoinc_pop : ∀ f_bar : A_cell → Fin C → ℝ,
      let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
      lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
        kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar)
    (hγ_gap :
      let H_raw_T1 : Matrix (Fin N) (Fin (m L)) ℝ :=
        Matrix.of fun s j => stageHiddenEval W A_T1 b_lay (X_tr s) L j
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let L_T1 := empiricalCELoss (fun i c => (H_raw_T1 * W_out_T1) i c) y_tr
      let σ_mb := κ_mb * Real.sqrt (minibatchSamplingFactor N B * (E_W / lam_tr)) + σ_bal
      let B_out := Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb
      let B_disp := max B_hid B_out
      let L_eff := (G_outT1 + B_disp) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_T1 ℓ + B_disp))
      γ_test + Δ_cell < Real.log (π_min / (2 * ε_goal)) - Real.sqrt 2 * L_eff * δ_tr_rep) :
    let H_raw := fun (A : MultiStageWeights m) =>
      Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
    let μ_eff := (9 / 16 : ℝ) * μ_act
    let c_act := (1 - θ_leak) ^ 2 * μ_eff * c_U
    let L_T1 := empiricalCELoss (fun i c => (H_raw A_T1 * W_out_T1) i c) y_tr
    let c_B := minibatchSamplingFactor N B
    let σ_mb := κ_mb * Real.sqrt (c_B * (E_W / lam_tr)) + σ_bal
    let B_out := Real.sqrt ((4 * L_T1 / c_act + 1) * (4 * L_T1)) + (4 * L_T1 / c_act + 1) * σ_mb
    let B_disp := max B_hid B_out
    let L_eff := (G_outT1 + B_disp) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_T1 ℓ + B_disp))
    let T_max := Nat.ceil (4 * L_T1 / (η_out * c_act)) + 1
    let step : ℕ →
        MultiStageWeights m × Matrix (Fin (m L)) (Fin C) ℝ →
        MultiStageWeights m × Matrix (Fin (m L)) (Fin C) ℝ :=
      fun t p => (step_hid p.1 p.2,
        p.2 - η_out • minibatchCEReadoutGrad (S_seq (T_1 + t)) (H_raw p.1) p.2 y_tr)
    let traj : ℕ → MultiStageWeights m × Matrix (Fin (m L)) (Fin C) ℝ :=
      fun t => Nat.rec (A_T1, W_out_T1) step t
    let γ_tr_eff := Real.log (π_min / (2 * ε_goal)) - Real.sqrt 2 * L_eff * δ_tr_rep
    1 ≤ L ∧
    0 < c_act ∧
    ((B < N → 0 < c_B) ∧ (B = N → c_B = 0)) ∧
    ∃ τ_star : ℕ, τ_star ≤ T_max ∧
      let A_st := (traj τ_star).1
      let W_st := (traj τ_star).2
      let f_st : X_val → Fin C → ℝ := fun x =>
        stageNetworkEval W L A_st b_lay W_stᵀ (fun _ => 0) (feat x)
      let f_bar : A_cell → Fin C → ℝ := fun a => f_st (x_rep a)
      let μ_cell := empMeasure (cellOf ∘ ω)
      let F_B := (Finset.univ : Finset (Fin N)).powersetCard B
      let R_lip := (8 / (κ_pop * (γ_tr_eff - Δ_cell - γ_test) ^ 2)) *
          ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K μ_cell f_bar) +
        (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell_sq)
      (1 / 2 : ℝ) * c_macro ≤ multiStageFrobDist L A_st A_0 ∧
      A_st ≠ A_0 ∧
      empiricalCELoss (fun i c => (H_raw A_st * W_st) i c) y_tr ≤ ε_goal ∧
      (∀ t : ℕ, t < τ_star → ε_goal < empiricalCELoss (fun i c => (H_raw (traj t).1 * (traj t).2) i c) y_tr) ∧
      (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B,
        frobSq ((1 / (B : ℝ)) • ∑ s ∈ S, sampleCEReadoutGradIntra (H_raw A_st) W_st y_tr s) ≤
          c_B * (E_W / lam_tr) ∧
      (∀ x x' : X_val, vecNorm (f_st x - f_st x') ≤ L_eff * vecNorm (feat x - feat x')) ∧
      (∑ x : X_val, π_X x * vecSq (fun c => f_st x c - f_bar (cellOf x) c) ≤ L_eff ^ 2 * δ_cell_sq) ∧
      (∑ x : X_val, π_X x * vecSq (fun c => f_st x c - cellMeanVec cellOf π_X f_st (cellOf x) c) ≤
        L_eff ^ 2 * δ_cell_sq) ∧
      (∑ x : X_val, π_X x * marginErrInd (f_st x) y_val γ_test ≤ R_lip) ∧
      (∑ ω' : Fin N' → X_val,
        prodWeight π_X ω' * (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') y_val γ_test) ≤ R_lip) := by
  intro H_raw μ_eff c_act L_T1 c_B σ_mb B_out B_disp L_eff T_max step traj γ_tr_eff
  have hN1 : 1 ≤ N := by omega
  have hC1 : 1 ≤ C := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNc : ∀ c : Fin C, 1 ≤ valleyCard y_tr c := fun c => by
    have hpos : (0 : ℝ) < (valleyCard y_tr c : ℝ) := lt_of_lt_of_le (mul_pos hπ_min hN_pos) (hNc_pi c)
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.cast_zero] at hpos; exact lt_irrefl 0 hpos
  let S_seq_p2 : ℕ → Finset (Fin N) := fun t => S_seq (T_1 + t)
  have hS_p2_mem : ∀ n : ℕ, S_seq_p2 n ∈ (Finset.univ : Finset (Fin N)).powersetCard B :=
    fun n => hS_mem (T_1 + n)
  have hDisch := perturbed_minibatch_bregman_ce_trajectory_discharge hN hB1 hBN hC y_tr hNc U H_raw
    (multiStageFrobDist L) (multiStageFrobDist_nonneg L) (multiStageFrobDist_self L) (multiStageFrobDist_tri L)
    step_hid S_seq_p2 hS_p2_mem A_T1 W_out_T1
    hU hμ hδ0 hΛ0 hBH0 hBH_act hcU hθ0 hθ1 hε_goal hGhid_nn hlam_tr hEW_nn hκ_mb hσ_bal
    hCoerc_T1 hLeak_T1 hOp_T1 hLeakCap hLH_nn hBhid_nn hBH_hid hLip_H hStep_hid hSub_floor hPoinc_grad
    hBatch_typical hNoise_margin hη_out_pos hη_out_1 hη_out_curv hη_out_W hη_hid_nn
    hη_hid_drift hη_hid_lin hη_hid_quad
  dsimp only at hDisch
  obtain ⟨hc_act_pos, hcB_spec, _, τ_star, hτ_le, hτ_loss, hτ_min, _, _, hτ_hid, hτ_out, _⟩ := hDisch
  refine ⟨hL, hc_act_pos, hcB_spec, τ_star, hτ_le, ?_⟩
  intro A_st W_st f_st f_bar μ_cell F_B R_lip
  have hPersist : (1 / 2 : ℝ) * c_macro ≤ multiStageFrobDist L A_st A_0 := by
    have htri := multiStageFrobDist_tri L A_T1 A_st A_0
    rw [multiStageFrobDist_symm L A_T1 A_st] at htri
    linarith [hPhase1_disp, hτ_hid, hBhid_macro]
  have hNe_A0 : A_st ≠ A_0 := by
    intro hEq
    rw [hEq, multiStageFrobDist_self] at hPersist
    linarith
  have hBdisp_nn : 0 ≤ B_disp := le_trans hBhid_nn (le_max_left B_hid B_out)
  have hW_st_norm : Real.sqrt (frobSq W_st) ≤ Real.sqrt (frobSq W_out_T1) + B_out := by
    have hsp : W_st = W_out_T1 + (W_st - W_out_T1) := by abel
    calc Real.sqrt (frobSq W_st) = Real.sqrt (frobSq (W_out_T1 + (W_st - W_out_T1))) := by rw [← hsp]
      _ ≤ Real.sqrt (frobSq W_out_T1) + Real.sqrt (frobSq (W_st - W_out_T1)) := frob_add_le _ _
      _ ≤ Real.sqrt (frobSq W_out_T1) + B_out := add_le_add le_rfl hτ_out
  have hPoinc_st := (minibatch_readout_poincare_variance_bound hN hB1 hBN (H_raw A_st) W_st y_tr hNc
    hlam_tr (hPoinc_grad A_st W_st hτ_hid hW_st_norm)).2.1
  let A_lay_t : ∀ ℓ : ℕ, ℕ → Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ := fun ℓ t => (traj t).1 ℓ
  let W_out_t : ℕ → Matrix (Fin C) (Fin (m L)) ℝ := fun t => (traj t).2ᵀ
  have hΔ_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ,
      vecNorm ((A_lay_t ℓ τ_star - A_lay_t ℓ 0) *ᵥ u) ≤ B_disp * vecNorm u := fun ℓ hℓ u => by
    have hsingle : Real.sqrt (frobSq (A_st ℓ - A_T1 ℓ)) ≤ B_hid :=
      (Finset.single_le_sum (f := fun j => Real.sqrt (frobSq (A_st j - A_T1 j)))
        (fun j _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr hℓ)).trans hτ_hid
    exact (mat_mulVec_norm_le_frob _ u).trans
      (mul_le_mul_of_nonneg_right (hsingle.trans (le_max_left B_hid B_out)) (vecNorm_nonneg u))
  have hΔout_op : ∀ u : Fin (m L) → ℝ,
      vecNorm ((W_out_t τ_star - W_out_t 0) *ᵥ u) ≤ B_disp * vecNorm u := fun u => by
    have htr : frobSq (W_stᵀ - W_out_T1ᵀ) = frobSq (W_st - W_out_T1) := by
      rw [← Matrix.transpose_sub, frobSq_transpose]
    have hnorm : Real.sqrt (frobSq (W_stᵀ - W_out_T1ᵀ)) ≤ B_disp := by
      rw [htr]; exact hτ_out.trans (le_max_right B_hid B_out)
    exact (mat_mulVec_norm_le_frob _ u).trans (mul_le_mul_of_nonneg_right hnorm (vecNorm_nonneg u))
  have hLip_st : ∀ x x' : X_val, vecNorm (f_st x - f_st x') ≤ L_eff * vecNorm (feat x - feat x') := fun x x' => by
    have h := skipStageNetwork_lipschitz_of_op W L τ_star (fun _ => 0) (fun _ => 0) A_lay_t b_lay
      W_out_t (fun _ => 0) (S_op := fun _ => 0) (fun _ _ => le_rfl) hGT1 (fun _ _ => hBdisp_nn)
      hGoutT1 hBdisp_nn (fun _ _ u => by simp [vecNorm, vecNormSq]) hWT1_op hΔ_op hWoutT1_op hΔout_op
      (feat x) (feat x')
    have heq : ∀ z, skipStageNetworkEval W L (fun _ => 0) (fun _ => 0) (fun ℓ => A_lay_t ℓ τ_star)
        b_lay (W_out_t τ_star) (fun _ => 0) z =
        stageNetworkEval W L (fun ℓ => A_lay_t ℓ τ_star) b_lay (W_out_t τ_star) (fun _ => 0) z := fun z => by
      ext c; simp [skipStageNetworkEval, stageNetworkEval, skipStageHiddenEval_zero_skip]
    simpa [f_st, L_eff, A_lay_t, W_out_t, A_st, W_st, heq] using h
  have hf_tr_eq : ∀ s : Fin N, ∀ c : Fin C, (H_raw A_st * W_st) s c =
      stageNetworkEval W L A_st b_lay W_stᵀ (fun _ => 0) (X_tr s) c := fun s c => by
    simp only [H_raw, stageNetworkEval, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply, add_zero]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hLSE_loss : (1 / (N : ℝ)) * ∑ s : Fin N,
      infoNCELoss 1 (y_tr s) (fun c => (H_raw A_st * W_st) s c) ≤ ε_goal := by
    rwa [← empiricalCELoss_eq_avg_infoNCELoss_mb hC1 _ y_tr]
  have hMargin_tr : HasClassMargin
      (fun c => valleyAvg y_tr (fun s => (H_raw A_st * W_st) s c) y_val)
      y_val (Real.log (π_min / (2 * ε_goal))) :=
    ((lse_valley_quotient_identity_and_margin_discharge hN1 hC y_tr
      (fun s c => (H_raw A_st * W_st) s c)).2 hε_goal hπ_min hNc_pi hLSE_loss y_val).2.2
      ((div_le_iff₀ hπ_min).mpr (by linarith))
  obtain ⟨e_val, he_val⟩ := hvalley_embed
  have hNval_eq : (N_val : ℝ) = (valleyCard y_tr y_val : ℝ) := by
    have hcard : Fintype.card (Fin N_val) = Fintype.card {s : Fin N // y_tr s = y_val} :=
      Fintype.card_congr e_val
    have hcard2 : Fintype.card {s : Fin N // y_tr s = y_val} = valleyCard y_tr y_val := by
      unfold valleyCard valleyFinset
      rw [Fintype.card_subtype]
    exact_mod_cast (by simpa using hcard.trans hcard2 : N_val = valleyCard y_tr y_val)
  have hNval_pos : (0 : ℝ) < (N_val : ℝ) := by exact_mod_cast hN_val
  have hmean_val_eq : ∀ c : Fin C,
      valleyAvg y_tr (fun s => (H_raw A_st * W_st) s c) y_val =
        (1 / (N_val : ℝ)) * ∑ k : Fin N_val, f_st (ω k) c := fun c => by
    unfold valleyAvg
    rw [← hNval_eq, div_eq_inv_mul, ← one_div]
    congr 1
    have hsum1 : ∑ s ∈ valleyFinset y_tr y_val, (H_raw A_st * W_st) s c =
        ∑ s : {s : Fin N // y_tr s = y_val}, (H_raw A_st * W_st) s.1 c := by
      unfold valleyFinset
      exact Finset.sum_subtype (Finset.univ.filter fun s : Fin N => y_tr s = y_val)
        (p := fun s : Fin N => y_tr s = y_val)
        (fun s => by simp) (fun s => (H_raw A_st * W_st) s c)
    rw [hsum1]
    refine (Equiv.sum_comp e_val (fun s : {s : Fin N // y_tr s = y_val} =>
      (H_raw A_st * W_st) s.1 c)).symm.trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hf_tr_eq, ← he_val k]
  have hmean_cell_eq : ∀ c : Fin C,
      (∑ a : A_cell, μ_cell a * f_bar a c) =
        (1 / (N_val : ℝ)) * ∑ k : Fin N_val, f_st (x_rep (cellOf (ω k))) c := fun c => by
    dsimp [μ_cell, empMeasure, f_bar]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N_val)))
      (t := (Finset.univ : Finset A_cell)) (g := cellOf ∘ ω) (fun k _ => Finset.mem_univ _)
      (fun k => f_st (x_rep (cellOf (ω k))) c)
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcon : ∑ k ∈ Finset.univ.filter (fun k : Fin N_val => (cellOf ∘ ω) k = a),
        f_st (x_rep (cellOf (ω k))) c =
        ((Finset.univ.filter (fun k : Fin N_val => (cellOf ∘ ω) k = a)).card : ℝ) * f_st (x_rep a) c := by
      have hc : ∑ k ∈ Finset.univ.filter (fun k : Fin N_val => (cellOf ∘ ω) k = a),
          f_st (x_rep (cellOf (ω k))) c =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin N_val => (cellOf ∘ ω) k = a), f_st (x_rep a) c :=
        Finset.sum_congr rfl fun k hk => by
          have hmem : cellOf (ω k) = a := (Finset.mem_filter.mp hk).2
          rw [hmem]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    rw [hcon, mul_assoc]
    exact congrArg (fun n : ℕ => (1 / (N_val : ℝ)) * ((n : ℝ) * f_st (x_rep a) c))
      (congrArg Finset.card (Finset.ext fun k => by simp))
  have hLeff_nn : 0 ≤ L_eff := by
    dsimp [L_eff]
    refine mul_nonneg (add_nonneg hGoutT1 hBdisp_nn) (Finset.prod_nonneg fun ℓ hℓ => ?_)
    exact mul_nonneg W.hL_pos.le (add_nonneg (hGT1 ℓ (Finset.mem_range.mp hℓ)) hBdisp_nn)
  have hmean_diff : vecNorm ((fun c => ∑ a : A_cell, μ_cell a * f_bar a c) -
      (fun c => valleyAvg y_tr (fun s => (H_raw A_st * W_st) s c) y_val)) ≤ L_eff * δ_tr_rep := by
    have hvec : (fun c => ∑ a : A_cell, μ_cell a * f_bar a c) -
        (fun c => valleyAvg y_tr (fun s => (H_raw A_st * W_st) s c) y_val) =
        (1 / (N_val : ℝ)) • ∑ k : Fin N_val, (f_st (x_rep (cellOf (ω k))) - f_st (ω k)) := by
      ext c
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [hmean_cell_eq c, hmean_val_eq c, ← mul_sub, ← Finset.sum_sub_distrib]
    have hvn_sum : ∀ S : Finset (Fin N_val), ∀ g : Fin N_val → Fin C → ℝ,
        vecNorm (∑ k ∈ S, g k) ≤ ∑ k ∈ S, vecNorm (g k) := fun S g => by
      refine Finset.induction_on S (by simp [vecNorm, vecNormSq]) fun a s ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (vecNorm_add_le (g a) (∑ b ∈ s, g b)).trans (add_le_add_right ih _)
    have hsmul_vn : ∀ (α : ℝ) (v : Fin C → ℝ), 0 ≤ α → vecNorm (α • v) = α * vecNorm v := fun α v hα => by
      unfold vecNorm vecNormSq
      have heq : ∑ c : Fin C, ((α • v) c) ^ 2 = α ^ 2 * ∑ c : Fin C, (v c) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by simp [mul_pow]
      rw [heq, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]
    rw [hvec, hsmul_vn _ _ (one_div_nonneg.mpr hNval_pos.le)]
    have hstep1 : (1 / (N_val : ℝ)) * vecNorm (∑ k : Fin N_val, (f_st (x_rep (cellOf (ω k))) - f_st (ω k))) ≤
        L_eff * ((1 / (N_val : ℝ)) * ∑ k : Fin N_val, vecNorm (feat (x_rep (cellOf (ω k))) - feat (ω k))) := by
      calc (1 / (N_val : ℝ)) * vecNorm (∑ k : Fin N_val, (f_st (x_rep (cellOf (ω k))) - f_st (ω k)))
          ≤ (1 / (N_val : ℝ)) * ∑ k : Fin N_val, vecNorm (f_st (x_rep (cellOf (ω k))) - f_st (ω k)) :=
            mul_le_mul_of_nonneg_left (hvn_sum Finset.univ _) (one_div_nonneg.mpr hNval_pos.le)
        _ ≤ (1 / (N_val : ℝ)) * ∑ k : Fin N_val, L_eff * vecNorm (feat (x_rep (cellOf (ω k))) - feat (ω k)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hLip_st _ _) (one_div_nonneg.mpr hNval_pos.le)
        _ = L_eff * ((1 / (N_val : ℝ)) * ∑ k : Fin N_val, vecNorm (feat (x_rep (cellOf (ω k))) - feat (ω k))) := by
            rw [← Finset.mul_sum]; ring
    have havg_le : (1 / (N_val : ℝ)) * ∑ k : Fin N_val, vecNorm (feat (x_rep (cellOf (ω k))) - feat (ω k)) ≤
        δ_tr_rep := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N_val))
        (fun _ => (1 : ℝ)) (fun k => vecNorm (feat (x_rep (cellOf (ω k))) - feat (ω k)))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_vecNorm] at hcs
      have hsq : ((1 / (N_val : ℝ)) * ∑ k : Fin N_val,
          vecNorm (feat (x_rep (cellOf (ω k))) - feat (ω k))) ^ 2 ≤ δ_tr_rep ^ 2 := by
        calc ((1 / (N_val : ℝ)) * ∑ k : Fin N_val,
                vecNorm (feat (x_rep (cellOf (ω k))) - feat (ω k))) ^ 2
            = (1 / (N_val : ℝ)) ^ 2 * (∑ k : Fin N_val,
                vecNorm (feat (x_rep (cellOf (ω k))) - feat (ω k))) ^ 2 := by ring
          _ ≤ (1 / (N_val : ℝ)) ^ 2 * ((N_val : ℝ) * ∑ k : Fin N_val,
                vecNormSq (feat (x_rep (cellOf (ω k))) - feat (ω k))) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = (1 / (N_val : ℝ)) * ∑ k : Fin N_val,
                vecNormSq (feat (x_rep (cellOf (ω k))) - feat (ω k)) := by field_simp [hNval_pos.ne']
          _ ≤ δ_tr_rep ^ 2 := hrep_tr_l2
      have hnn : 0 ≤ (1 / (N_val : ℝ)) * ∑ k : Fin N_val,
          vecNorm (feat (x_rep (cellOf (ω k))) - feat (ω k)) :=
        mul_nonneg (one_div_nonneg.mpr hNval_pos.le) (Finset.sum_nonneg fun k _ => vecNorm_nonneg _)
      exact (Real.sqrt_sq hnn).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hδ_tr_rep_nn))
    exact hstep1.trans (mul_le_mul_of_nonneg_left havg_le hLeff_nn)
  have hMargin_cell : HasClassMargin (fun c => ∑ a : A_cell, μ_cell a * f_bar a c) y_val γ_tr_eff := by
    simpa [γ_tr_eff, mul_assoc] using margin_transfer_of_vecNorm_le _ _ y_val hMargin_tr hmean_diff
  have hWall2 := bregman_effective_lipschitz_intra_cell_enclosure_l2_cell
    L τ_star W cellOf π_X feat hπX_nn hπX_sum hπ_cell_pos hN_val hN' ω A_lay_t b_lay W_out_t
    (fun _ => 0) hGT1 hGoutT1 hBdisp_nn hWT1_op hΔ_op hWoutT1_op hΔout_op x_rep hrep_l2 K y_val
    hK_nn hKmax_nn hK_max hκ hlam_pop hΔ hγ_gap hgood hcov_pop (hPoinc_pop f_bar) hMargin_cell
  dsimp only at hWall2
  exact ⟨hPersist, hNe_A0, hτ_loss, hτ_min, hPoinc_st, hWall2.1, hWall2.2.1, hWall2.2.2.1,
    hWall2.2.2.2.1, hWall2.2.2.2.2⟩


end
end Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
