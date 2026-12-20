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
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
public import Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra
public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition
public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
public import Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BalancedScaleRegime
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.OuterProductProbability
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseDischargeLemmas
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.UnifiedOuterProbCorollary

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.OuterProbEnclosureEntry`

Design Law 5 unified multi-class outer probabilistic unseen-risk clause
(`OuterProbEnclProp`, `outer_prob_enclosure_entry`) extracted from
`ch15_16_end_to_end_dependency_closure`.
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix Classical RealInnerProductSpace
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (BareRandomEnsemble)
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra (multihopPullbackGram)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition
  (multihopMultiClassGoodEvent)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (valleyCard valleyAvg)
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
  (prodWeight empMeasure pushCellDist InGoodCellCoverage)
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
  (stageHiddenEval stageNetworkEval)

noncomputable section
set_option autoImplicit false

/-- Design Law 5 outer probabilistic unseen-risk clause of `ch15_16_end_to_end_dependency_closure`. -/
abbrev OuterProbEnclProp (W : OrderKJetMotherWavelet) : Prop :=
  ∀ (reg : BalancedRatchetScaleRegime W)
      {X_val A_cell : Type*} [Fintype X_val] [Fintype A_cell] [DecidableEq A_cell]
      {k m_w d r_task L N C' N_val N' : ℕ} {m : ℕ → ℕ},
      0 < d → 1 ≤ r_task → 1 ≤ L → 2 ≤ N → 2 ≤ C' → 0 < N_val → 0 < N' →
      ∀ (μ_init : Fin r_task → Fin d → ℝ)
      {R_mu σ_out ρ_out δ_init δ_data R_X_pi : ℝ},
      0 ≤ R_mu → 0 < σ_out → 0 < ρ_out → ρ_out ≤ 1 →
      0 < δ_init → 0 < δ_data → δ_init + δ_data < 1 →
      (∀ a : Fin r_task, vecNormSq (μ_init a) ≤ R_mu ^ 2) →
      m_star k r_task ρ_out δ_init ≤ m_w →
      ∀ (cellOf : X_val → A_cell) (π_cls : Fin C' → ℝ) (π_X : Fin C' → X_val → ℝ)
      (embed : X_val → Fin d → ℝ) (feat : X_val → Fin (m 0) → ℝ) (x_rep : A_cell → X_val),
      (∀ c : Fin C', 0 ≤ π_cls c) →
      (∀ c : Fin C', ∀ x : X_val, 0 ≤ π_X c x) →
      (∀ c : Fin C', ∑ x : X_val, π_X c x = 1) →
      (∀ c : Fin C', ∀ a : A_cell, 0 < pushCellDist cellOf (π_X c) a) →
      (∑ c : Fin C', 2 * ∑ a : A_cell,
        Real.exp (-((N_val : ℝ) * pushCellDist cellOf (π_X c) a) / 12) ≤ (5 / 6 : ℝ) * δ_data) →
      (∑ c : Fin C', π_cls c * (∑ x : X_val, π_X c x * vecNormSq (embed x)) ≤ R_X_pi ^ 2) →
      ∀ (X_tr_of : (Fin C' → Fin N_val → X_val) → Fin N → Fin (m 0) → ℝ),
      reg.R_X ^ 2 = (6 / δ_data) * R_X_pi ^ 2 →
      (∀ ω_data : Fin C' → Fin N_val → X_val,
        (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X_tr_of ω_data s) ≤
          ∑ c : Fin C', π_cls c * ((1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (embed (ω_data c s)))) →
      ∀ (y_tr : Fin N → Fin C') (U : Matrix (Fin N) (Fin r_task) ℝ)
      (A_0_of : BareRandomEnsemble k m_w d r_task → MultiStageOps m)
      (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
      (W_out_0_of : BareRandomEnsemble k m_w d r_task → Matrix (Fin (m L)) (Fin C') ℝ)
      (g_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C') ℝ → MultiStageOps m)
      (φ_ig : MultiStageOps m → ℝ)
      (K_ker : Fin C' → A_cell → A_cell → ℝ)
      {π_min lam_tr δ_ig C_ig B_p1 B_out1 G_p1_hid G_p1_out c_macro L_T1_cap
       μ_act δ_0 Λ_0 B_H2 L_H B_hid2 G_hid_cap c_U θ_leak ε_goal γ_test Δ_cell : ℝ}
      {G_0 : ℕ → ℝ} {G_out0 : ℝ} {κ_pop K_max lam_pop δ_cell_sq δ_cell_emp_sq : Fin C' → ℝ},
      0 < π_min → 0 < lam_tr →
      (∀ c : Fin C', π_min * (N : ℝ) ≤ (valleyCard y_tr c : ℝ)) →
      Uᵀ * U = 1 →
      0 < δ_ig → 0 ≤ B_p1 → 0 ≤ B_out1 → 0 ≤ G_p1_hid → 0 ≤ G_p1_out → 0 < c_macro →
      0 < μ_act → 0 ≤ δ_0 → 0 ≤ Λ_0 → 0 ≤ B_H2 → B_H2 ≤ (1 / 4 : ℝ) * Real.sqrt μ_act →
      0 < c_U → 0 ≤ θ_leak → θ_leak < 1 → 0 < ε_goal → ε_goal / π_min ≤ 1 / 2 →
      0 ≤ G_hid_cap → 0 ≤ L_H → 0 ≤ B_hid2 → L_H * B_hid2 ≤ B_H2 → B_hid2 ≤ (1 / 2 : ℝ) * c_macro →
      (∀ ℓ, ℓ < L → 0 ≤ G_0 ℓ) → 0 ≤ G_out0 →
      (δ_0 + B_H2) ^ 2 * 2 ≤ θ_leak ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U) →
      reg.η_out * 2 * (Λ_0 + B_H2) ^ 2 ≤ 1 / 2 →
      reg.η_out * (Λ_0 + B_H2) * Real.sqrt 2 ≤ 1 →
      (let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
       (4 * L_T1_cap / c_act + 1) * (reg.η_hid * G_hid_cap) ≤ reg.η_out * B_hid2) →
      (∀ c : Fin C', ∀ a b : A_cell, 0 ≤ K_ker c a b) →
      (∀ c : Fin C', 0 ≤ K_max c) → (∀ c : Fin C', ∀ a b : A_cell, K_ker c a b ≤ K_max c) →
      (∀ c : Fin C', 0 < κ_pop c) → (∀ c : Fin C', 0 < lam_pop c) →
      (∀ c : Fin C', 0 ≤ δ_cell_emp_sq c) → 0 < Δ_cell →
      (∀ c : Fin C', ∑ x : X_val, π_X c x * vecNormSq (feat x - feat (x_rep (cellOf x))) ≤ δ_cell_sq c) →
      (∀ c : Fin C', ∀ b : A_cell, κ_pop c ≤ ∑ a : A_cell, pushCellDist cellOf (π_X c) a * K_ker c a b) →
      (∀ c : Fin C', ∀ g : A_cell → Fin C' → ℝ,
        let g_mean_π : Fin C' → ℝ := fun c' => ∑ a : A_cell, pushCellDist cellOf (π_X c) a * g a c'
        lam_pop c * (∑ a : A_cell, pushCellDist cellOf (π_X c) a * vecSq (fun c' => g a c' - g_mean_π c')) ≤
          kernelSelfDirichlet (K_ker c) (pushCellDist cellOf (π_X c)) g) →
      (let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
       let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
       let B_disp := max (B_p1 + B_hid2) (B_out1 + B_out2_cap)
       let L_eff := (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_0 ℓ + B_disp))
       ∀ c : Fin C', γ_test + Δ_cell < Real.log (π_min / (2 * ε_goal)) -
         Real.sqrt 2 * L_eff * Real.sqrt (δ_cell_emp_sq c)) →
      (∀ ω_init : BareRandomEnsemble k m_w d r_task,
        multihopMultiClassGoodEvent μ_init R_mu reg.σ_1 reg.σ_hid σ_out ρ_out ω_init →
        (∀ ℓ : Fin (k + 2),
          let G_ℓ := multihopPullbackGram reg.σ_hid σ_out ω_init ℓ
          G_ℓ.PosDef ∧ ((1 / 3 : ℝ) * reg.σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2) ^ r_task ≤ G_ℓ.det) →
        let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
        let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
        (∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_0_of ω_init ℓ *ᵥ u) ≤ G_0 ℓ * vecNorm u) ∧
        (∀ u : Fin (m L) → ℝ, vecNorm ((W_out_0_of ω_init)ᵀ *ᵥ u) ≤ G_out0 * vecNorm u) ∧
        (((Nat.ceil ((C_ig - φ_ig (A_0_of ω_init)) / δ_ig) + 1 : ℕ) : ℝ) * G_p1_hid ≤ B_p1) ∧
        (((Nat.ceil ((C_ig - φ_ig (A_0_of ω_init)) / δ_ig) + 1 : ℕ) : ℝ) * G_p1_out ≤ B_out1) ∧
        (Real.sqrt 2 * (L_H * (Real.sqrt (frobSq (W_out_0_of ω_init)) + B_out1 + B_out2_cap + 1) * G_hid_cap) *
            reg.η_hid ≤ (reg.η_out / 8) * c_act) ∧
        (2 * (L_H * (Real.sqrt (frobSq (W_out_0_of ω_init)) + B_out1 + B_out2_cap + 1) * G_hid_cap) ^ 2 *
            reg.η_hid ^ 2 ≤ (reg.η_out / 8) * c_act)) →
      (∀ (ω_init : BareRandomEnsemble k m_w d r_task) (ω_data : Fin C' → Fin N_val → X_val),
        multihopMultiClassGoodEvent μ_init R_mu reg.σ_1 reg.σ_hid σ_out ρ_out ω_init →
        (∀ ℓ : Fin (k + 2),
          let G_ℓ := multihopPullbackGram reg.σ_hid σ_out ω_init ℓ
          G_ℓ.PosDef ∧ ((1 / 3 : ℝ) * reg.σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2) ^ r_task ≤ G_ℓ.det) →
        (∀ c : Fin C', InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω_data c))) →
        (∑ c : Fin C', π_cls c * ((1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (embed (ω_data c s))) ≤
          (6 / δ_data) * R_X_pi ^ 2) →
        let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
          fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr_of ω_data s) L j
        let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
        let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
        (∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C') ℝ,
          multiStageFrobDist L A (A_0_of ω_init) ≤ B_p1 →
          Real.sqrt (frobSq (W_m - W_out_0_of ω_init)) ≤ B_out1 →
          let R_raw : Matrix (Fin N) (Fin C') ℝ :=
            Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw A * W_m) i' c')) y_tr i c
          let A_next : MultiStageOps m := fun ℓ => A ℓ - reg.η_hid • g_hid A W_m ℓ
          let W_next : Matrix (Fin (m L)) (Fin C') ℝ := W_m - reg.η_out • ((H_raw A)ᵀ * R_raw)
          (φ_ig A < C_ig → C_ig ≤ φ_ig A_next ∨ δ_ig ≤ φ_ig A_next - φ_ig A) ∧
          (C_ig ≤ φ_ig A → C_ig ≤ φ_ig A_next) ∧
          multiStageFrobDist L A_next A ≤ G_p1_hid ∧
          Real.sqrt (frobSq (W_next - W_m)) ≤ G_p1_out) ∧
        (∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C') ℝ,
          multiStageFrobDist L A (A_0_of ω_init) ≤ B_p1 →
          Real.sqrt (frobSq (W_m - W_out_0_of ω_init)) ≤ B_out1 →
          C_ig ≤ φ_ig A →
          c_macro ≤ multiStageFrobDist L A (A_0_of ω_init) ∧
          empiricalCELoss (fun i c => (H_raw A * W_m) i c) y_tr ≤ L_T1_cap ∧
          (∀ v : Fin r_task → ℝ,
            μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw A))ᵀ *ᵥ v) ⬝ᵥ
              ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw A))ᵀ *ᵥ v)) ∧
          (∀ Z : Matrix (Fin N) (Fin C') ℝ,
            frobSq ((((1 / Real.sqrt (N : ℝ)) • H_raw A) -
              U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw A)))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z) ∧
          (∀ G : Matrix (Fin (m L)) (Fin C') ℝ,
            frobSq (((1 / Real.sqrt (N : ℝ)) • H_raw A) * G) ≤ Λ_0 ^ 2 * frobSq G)) ∧
        (∀ A₁ A₂ : MultiStageOps m,
          multiStageFrobDist L A₁ (A_0_of ω_init) ≤ B_p1 + B_hid2 →
          multiStageFrobDist L A₂ (A_0_of ω_init) ≤ B_p1 + B_hid2 →
          Real.sqrt (frobSq ((1 / Real.sqrt (N : ℝ)) • (H_raw A₁ - H_raw A₂))) ≤
            L_H * multiStageFrobDist L A₁ A₂) ∧
        (∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C') ℝ,
          multiStageFrobDist L A (A_0_of ω_init) ≤ B_p1 + B_hid2 →
          Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq (W_out_0_of ω_init)) + B_out1 + B_out2_cap →
          C_ig ≤ φ_ig A →
          ∑ ℓ ∈ Finset.range L, Real.sqrt (frobSq (g_hid A W_m ℓ)) ≤ G_hid_cap ∧
          C_ig ≤ φ_ig (fun ℓ => A ℓ - reg.η_hid • g_hid A W_m ℓ)) ∧
        (∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C') ℝ,
          multiStageFrobDist L A (A_0_of ω_init) ≤ B_p1 + B_hid2 →
          Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq (W_out_0_of ω_init)) + B_out1 + B_out2_cap →
          ε_goal < empiricalCELoss (fun i c => (H_raw A * W_m) i c) y_tr →
          c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
            Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw A * W_m) i' c')) y_tr i c)) ∧
        (∀ c : Fin C',
          (1 / (N_val : ℝ)) * ∑ s : Fin N_val,
            vecNormSq (feat (ω_data c s) - feat (x_rep (cellOf (ω_data c s)))) ≤ δ_cell_emp_sq c) ∧
        (∀ (c : Fin C') (A : MultiStageOps m) (W_m : Matrix (Fin (m L)) (Fin C') ℝ) (c' : Fin C'),
          (1 / (N_val : ℝ)) * ∑ s : Fin N_val,
            stageNetworkEval W L A b_lay W_mᵀ 0 (feat (ω_data c s)) c' =
          valleyAvg y_tr (fun s => stageNetworkEval W L A b_lay W_mᵀ 0 (X_tr_of ω_data s) c') c)) →
      let w_outer : BareRandomEnsemble k m_w d r_task × (Fin C' → Fin N_val → X_val) → ℝ :=
        fun p => (1 / (Fintype.card (BareRandomEnsemble k m_w d r_task) : ℝ)) * prodClassWeight π_X p.2
      let μ_eff := (9 / 16 : ℝ) * μ_act
      let c_act := (1 - θ_leak) ^ 2 * μ_eff * c_U
      let T_max2 := Nat.ceil (4 * L_T1_cap / (reg.η_out * c_act)) + 1
      let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
      let B_disp := max (B_p1 + B_hid2) (B_out1 + B_out2_cap)
      let L_eff := (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_0 ℓ + B_disp))
      1 - δ_init - δ_data ≤
        ∑ p ∈ Finset.univ.filter (fun p : BareRandomEnsemble k m_w d r_task × (Fin C' → Fin N_val → X_val) =>
          let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
            fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr_of p.2 s) L j
          let T_1 := Nat.ceil ((C_ig - φ_ig (A_0_of p.1)) / δ_ig) + 1
          let step_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C') ℝ → MultiStageOps m :=
            fun A W_m ℓ => A ℓ - reg.η_hid • g_hid A W_m ℓ
          let step : MultiStageOps m × Matrix (Fin (m L)) (Fin C') ℝ →
              MultiStageOps m × Matrix (Fin (m L)) (Fin C') ℝ := fun q =>
            let R_raw : Matrix (Fin N) (Fin C') ℝ :=
              Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw q.1 * q.2) i' c')) y_tr i c
            (step_hid q.1 q.2, q.2 - reg.η_out • ((H_raw q.1)ᵀ * R_raw))
          let traj : ℕ → MultiStageOps m × Matrix (Fin (m L)) (Fin C') ℝ :=
            fun t => Nat.rec (A_0_of p.1, W_out_0_of p.1) (fun _ q => step q) t
          ∃ τ_star : ℕ, T_1 ≤ τ_star ∧ τ_star ≤ T_1 + T_max2 ∧
            let f_st : X_val → Fin C' → ℝ := fun x => stageNetworkEval W L (traj τ_star).1 b_lay (traj τ_star).2ᵀ 0 (feat x)
            let f_bar_cell : A_cell → Fin C' → ℝ := fun a => f_st (x_rep a)
            let γ_eff : Fin C' → ℝ := fun c =>
              Real.log (π_min / (2 * ε_goal)) - Real.sqrt 2 * L_eff * Real.sqrt (δ_cell_emp_sq c)
            let R_lip : Fin C' → ℝ := fun c =>
              (8 / (κ_pop c * (γ_eff c - Δ_cell - γ_test) ^ 2)) *
                ((4 + 6 * K_max c / lam_pop c) *
                  kernelSelfDirichlet (K_ker c) (empMeasure (cellOf ∘ p.2 c)) f_bar_cell) +
              (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell_sq c)
            empiricalCELoss (fun i c => (H_raw (traj τ_star).1 * (traj τ_star).2) i c) y_tr ≤ ε_goal ∧
            (∑ c : Fin C', π_cls c * (∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test) ≤
              ∑ c : Fin C', π_cls c * R_lip c) ∧
            (∑ c : Fin C', π_cls c * (∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' *
                (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test)) ≤
              ∑ c : Fin C', π_cls c * R_lip c)),
        w_outer p

/-- Proof of `OuterProbEnclProp W` via `unified_multiclass_outer_prob_unseen_risk_enclosure`. -/
lemma outer_prob_enclosure_entry (W : OrderKJetMotherWavelet)
    {z_star : ℝ} (hz_star : z_star ∈ W.S_active) :
    OuterProbEnclProp W := by
  intro reg X_val A_cell _ _ _ k m_w d r_task L N C' N_val N' m hd hr_task hL hN hC' hNv hN'
      μ_init R_mu σ_out ρ_out δ_init δ_data R_X_pi hR_mu hσ_out hρ0 hρ1 hδi hδd hδsum hμ_init hm_star
      cellOf π_cls π_X embed feat x_rep hπcls_nn hπX_nn hπX_sum hπ_cell_pos hChernoff hMom2
      X_tr_of hRX_eq hX_tr_mom_link y_tr U A_0_of b_lay W_out_0_of g_hid φ_ig K_ker
      π_min lam_tr δ_ig C_ig B_p1 B_out1 G_p1_hid G_p1_out c_macro L_T1_cap
      μ_act δ_0 Λ_0 B_H2 L_H B_hid2 G_hid_cap c_U θ_leak ε_goal γ_test Δ_cell
      G_0 G_out0 κ_pop K_max lam_pop δ_cell_sq δ_cell_emp_sq
      hπ hlam_tr hNc hU hδig hBp1 hBout1 hGp1h hGp1o hcmacro
      hμ hδ0 hΛ0 hBH2 hBH2_act hcU hθ0 hθ1 hε_goal hεπ
      hGhid_nn hLH_nn hBhid2_nn hBH2_hid hBhid2_nonlazy hG0 hGout0
      hLeakCap hη_out_curv hη_out_W hη_hid_drift
      hK_nn hKmax_nn hK_max hκ hlam_pop hδ_emp_nn hΔ
      hrep_l2 hcov_pop hPoinc_pop hγ_gap hInit_good hPair_good
  exact unified_multiclass_outer_prob_unseen_risk_enclosure W hz_star reg
      hd hr_task hL hN hC' hNv hN' μ_init hR_mu hσ_out hρ0 hρ1 hδi hδd hδsum hμ_init hm_star
      cellOf π_cls π_X embed feat x_rep hπcls_nn hπX_nn hπX_sum hπ_cell_pos hChernoff hMom2
      X_tr_of hRX_eq hX_tr_mom_link y_tr U A_0_of b_lay W_out_0_of g_hid φ_ig K_ker
      hπ hlam_tr hNc hU hδig hBp1 hBout1 hGp1h hGp1o hcmacro
      hμ hδ0 hΛ0 hBH2 hBH2_act hcU hθ0 hθ1 hε_goal hεπ
      hGhid_nn hLH_nn hBhid2_nn hBH2_hid hBhid2_nonlazy hG0 hGout0
      hLeakCap hη_out_curv hη_out_W hη_hid_drift
      hK_nn hKmax_nn hK_max hκ hlam_pop hδ_emp_nn hΔ
      hrep_l2 hcov_pop hPoinc_pop hγ_gap hInit_good hPair_good

end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
