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
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.FlagshipRatchetCorollary

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.UnifiedOuterProbCorollary`

Design Law 5 + Lock 2 + Multi-Class Ignition Unified Probabilistic Unseen-Risk Theorem
(`unified_multiclass_outer_prob_unseen_risk_enclosure`).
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

/-! ## Section 5 — Design Law 5 Unified Multi-Class Outer Probabilistic Unseen-Risk Theorem -/

/-- **Design Law 5 + Lock 2 + Multi-Class Ignition Unified Probabilistic Unseen-Risk Theorem
(`unified_multiclass_outer_prob_unseen_risk_enclosure`)**:
Single outer product probability union bound (`1 - δ_init - δ_data`) on
`BareRandomEnsemble k m_w d r_task × (Fin C → Fin N_val → X_val)` at the `(N, d, ε_goal)`-free
critical width `m_star k r_task ρ_out δ_init ≤ m_w`, connecting:
- `multihopMultiClassGoodEvent_prob` + `multihopMultiClassGoodEvent_gram_coercive_and_posDef`,
- `outer_product_probability_union_bound` (all-class Chernoff coverage + pure `L^2(π)` Markov moment),
- the deterministic two-phase + Wall-2 L2-cell chain (`end_to_end_general_nc_ratchet_enclosure_corollary`),
yielding `1 - δ_init - δ_data ≤ P_outer[ ∃ τ_star, CE ≤ ε_goal ∧ all_class_unseen_risk ≤ R_bound ]`! -/
theorem unified_multiclass_outer_prob_unseen_risk_enclosure
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    (reg : BalancedRatchetScaleRegime W)
    {X_val A_cell : Type*} [Fintype X_val] [Fintype A_cell] [DecidableEq A_cell]
    {k m_w d r_task L N C N_val N' : ℕ} {m : ℕ → ℕ}
    (hd : 0 < d) (hr_task : 1 ≤ r_task) (hL : 1 ≤ L) (hN : 2 ≤ N) (hC : 2 ≤ C)
    (hN_val : 0 < N_val) (hN' : 0 < N')
    -- Outer initialization probability inputs (`σ_1 = reg.σ_1`, `σ_hid = reg.σ_hid`, `m_star` free of `N, d, ε_goal`!)
    (μ_init : Fin r_task → Fin d → ℝ)
    {R_mu σ_out ρ_out δ_init δ_data R_X_pi : ℝ}
    (hR_mu : 0 ≤ R_mu) (hσ_out : 0 < σ_out)
    (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1)
    (hδi : 0 < δ_init) (hδd : 0 < δ_data) (hδsum : δ_init + δ_data < 1)
    (hμ_init : ∀ a : Fin r_task, vecNormSq (μ_init a) ≤ R_mu ^ 2)
    (hm_star : m_star k r_task ρ_out δ_init ≤ m_w)
    -- Outer multi-class data distribution inputs
    (cellOf : X_val → A_cell) (π_cls : Fin C → ℝ) (π_X : Fin C → X_val → ℝ)
    (embed : X_val → Fin d → ℝ) (feat : X_val → Fin (m 0) → ℝ) (x_rep : A_cell → X_val)
    (hπcls_nn : ∀ c : Fin C, 0 ≤ π_cls c)
    (hπX_nn : ∀ c : Fin C, ∀ x : X_val, 0 ≤ π_X c x)
    (hπX_sum : ∀ c : Fin C, ∑ x : X_val, π_X c x = 1)
    (hπ_cell_pos : ∀ c : Fin C, ∀ a : A_cell, 0 < pushCellDist cellOf (π_X c) a)
    (hChernoff_all : ∑ c : Fin C, 2 * ∑ a : A_cell,
        Real.exp (-((N_val : ℝ) * pushCellDist cellOf (π_X c) a) / 12) ≤ (5 / 6 : ℝ) * δ_data)
    (hMom2_pi : ∑ c : Fin C, π_cls c * (∑ x : X_val, π_X c x * vecNormSq (embed x)) ≤ R_X_pi ^ 2)
    -- Deterministic realization & `L^2(π)` moment coupling (`R_X^2 = (6 / δ_data) * R_X_pi^2`)
    (X_tr_of : (Fin C → Fin N_val → X_val) → Fin N → Fin (m 0) → ℝ)
    (hRX_eq : reg.R_X ^ 2 = (6 / δ_data) * R_X_pi ^ 2)
    (hX_tr_mom_link : ∀ ω_data : Fin C → Fin N_val → X_val,
      (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X_tr_of ω_data s) ≤
        ∑ c : Fin C, π_cls c * ((1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (embed (ω_data c s))))
    (y_tr : Fin N → Fin C) (U : Matrix (Fin N) (Fin r_task) ℝ)
    (A_0_of : BareRandomEnsemble k m_w d r_task → MultiStageOps m)
    (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (W_out_0_of : BareRandomEnsemble k m_w d r_task → Matrix (Fin (m L)) (Fin C) ℝ)
    (g_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C) ℝ → MultiStageOps m)
    (φ_ig : MultiStageOps m → ℝ)
    (K_ker : Fin C → A_cell → A_cell → ℝ)
    {π_min lam_tr δ_ig C_ig B_p1 B_out1 G_p1_hid G_p1_out c_macro L_T1_cap
     μ_act δ_0 Λ_0 B_H2 L_H B_hid2 G_hid_cap c_U θ_leak ε_goal γ_test Δ_cell : ℝ}
    {G_0 : ℕ → ℝ} {G_out0 : ℝ} {κ_pop K_max lam_pop δ_cell_sq δ_cell_emp_sq : Fin C → ℝ}
    -- Deterministic scalar & geometry preconditions of `end_to_end_general_nc_ratchet_enclosure_corollary`
    (hπ : 0 < π_min) (hlam_tr : 0 < lam_tr)
    (hNc : ∀ c : Fin C, π_min * (N : ℝ) ≤ (valleyCard y_tr c : ℝ))
    (hU : Uᵀ * U = 1)
    (hδig : 0 < δ_ig) (hBp1 : 0 ≤ B_p1) (hBout1 : 0 ≤ B_out1)
    (hGp1h : 0 ≤ G_p1_hid) (hGp1o : 0 ≤ G_p1_out) (hcmacro : 0 < c_macro)
    (hμ : 0 < μ_act) (hδ0 : 0 ≤ δ_0) (hΛ0 : 0 ≤ Λ_0)
    (hBH2 : 0 ≤ B_H2) (hBH2_act : B_H2 ≤ (1 / 4 : ℝ) * Real.sqrt μ_act)
    (hcU : 0 < c_U) (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1)
    (hε_goal : 0 < ε_goal) (hεπ : ε_goal / π_min ≤ 1 / 2)
    (hGhid_nn : 0 ≤ G_hid_cap) (hLH_nn : 0 ≤ L_H) (hBhid2_nn : 0 ≤ B_hid2)
    (hBH2_hid : L_H * B_hid2 ≤ B_H2) (hBhid2_nonlazy : B_hid2 ≤ (1 / 2 : ℝ) * c_macro)
    (hG0 : ∀ ℓ, ℓ < L → 0 ≤ G_0 ℓ) (hGout0 : 0 ≤ G_out0)
    (hLeakCap : (δ_0 + B_H2) ^ 2 * 2 ≤ θ_leak ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U))
    (hη_out_curv : reg.η_out * 2 * (Λ_0 + B_H2) ^ 2 ≤ 1 / 2)
    (hη_out_W : reg.η_out * (Λ_0 + B_H2) * Real.sqrt 2 ≤ 1)
    (hη_hid_drift :
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      (4 * L_T1_cap / c_act + 1) * (reg.η_hid * G_hid_cap) ≤ reg.η_out * B_hid2)
    (hK_nn : ∀ c : Fin C, ∀ a b : A_cell, 0 ≤ K_ker c a b)
    (hKmax_nn : ∀ c : Fin C, 0 ≤ K_max c)
    (hK_max : ∀ c : Fin C, ∀ a b : A_cell, K_ker c a b ≤ K_max c)
    (hκ : ∀ c : Fin C, 0 < κ_pop c) (hlam_pop : ∀ c : Fin C, 0 < lam_pop c)
    (hδ_emp_nn : ∀ c : Fin C, 0 ≤ δ_cell_emp_sq c) (hΔ : 0 < Δ_cell)
    (hrep_l2 : ∀ c : Fin C,
      ∑ x : X_val, π_X c x * vecNormSq (feat x - feat (x_rep (cellOf x))) ≤ δ_cell_sq c)
    (hcov_pop : ∀ c : Fin C, ∀ b : A_cell, κ_pop c ≤ ∑ a : A_cell, pushCellDist cellOf (π_X c) a * K_ker c a b)
    (hPoinc_pop : ∀ c : Fin C, ∀ g : A_cell → Fin C → ℝ,
      let g_mean_π : Fin C → ℝ := fun c' => ∑ a : A_cell, pushCellDist cellOf (π_X c) a * g a c'
      lam_pop c * (∑ a : A_cell, pushCellDist cellOf (π_X c) a * vecSq (fun c' => g a c' - g_mean_π c')) ≤
        kernelSelfDirichlet (K_ker c) (pushCellDist cellOf (π_X c)) g)
    (hγ_gap :
      let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
      let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
      let B_disp := max (B_p1 + B_hid2) (B_out1 + B_out2_cap)
      let L_eff := (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_0 ℓ + B_disp))
      ∀ c : Fin C,
        γ_test + Δ_cell < Real.log (π_min / (2 * ε_goal)) -
          Real.sqrt 2 * L_eff * Real.sqrt (δ_cell_emp_sq c))
    -- Initialization-event preconditions on `E_init` (receiving `multihopMultiClassGoodEvent` + multihop Gram `.PosDef`/det floor)
    (hInit_good :
      ∀ ω_init : BareRandomEnsemble k m_w d r_task,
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
            reg.η_hid ^ 2 ≤ (reg.η_out / 8) * c_act))
    -- Joint good-event deterministic preconditions on `E_init ×ˢ E_data` (ZERO existential `∃ τ_star` assumed;
    -- `InGoodCellCoverage` and `L^2` moment `hX_mom2` are discharged directly from `E_cov` and `E_mom`!)
    (hPair_good :
      ∀ (ω_init : BareRandomEnsemble k m_w d r_task) (ω_data : Fin C → Fin N_val → X_val),
        multihopMultiClassGoodEvent μ_init R_mu reg.σ_1 reg.σ_hid σ_out ρ_out ω_init →
        (∀ ℓ : Fin (k + 2),
          let G_ℓ := multihopPullbackGram reg.σ_hid σ_out ω_init ℓ
          G_ℓ.PosDef ∧ ((1 / 3 : ℝ) * reg.σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2) ^ r_task ≤ G_ℓ.det) →
        (∀ c : Fin C, InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω_data c))) →
        (∑ c : Fin C, π_cls c * ((1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (embed (ω_data c s))) ≤
          (6 / δ_data) * R_X_pi ^ 2) →
        let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
          fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr_of ω_data s) L j
        let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
        let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
        (∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C) ℝ,
          multiStageFrobDist L A (A_0_of ω_init) ≤ B_p1 →
          Real.sqrt (frobSq (W_m - W_out_0_of ω_init)) ≤ B_out1 →
          let R_raw : Matrix (Fin N) (Fin C) ℝ :=
            Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw A * W_m) i' c')) y_tr i c
          let A_next : MultiStageOps m := fun ℓ => A ℓ - reg.η_hid • g_hid A W_m ℓ
          let W_next : Matrix (Fin (m L)) (Fin C) ℝ := W_m - reg.η_out • ((H_raw A)ᵀ * R_raw)
          (φ_ig A < C_ig → C_ig ≤ φ_ig A_next ∨ δ_ig ≤ φ_ig A_next - φ_ig A) ∧
          (C_ig ≤ φ_ig A → C_ig ≤ φ_ig A_next) ∧
          multiStageFrobDist L A_next A ≤ G_p1_hid ∧
          Real.sqrt (frobSq (W_next - W_m)) ≤ G_p1_out) ∧
        (∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C) ℝ,
          multiStageFrobDist L A (A_0_of ω_init) ≤ B_p1 →
          Real.sqrt (frobSq (W_m - W_out_0_of ω_init)) ≤ B_out1 →
          C_ig ≤ φ_ig A →
          c_macro ≤ multiStageFrobDist L A (A_0_of ω_init) ∧
          empiricalCELoss (fun i c => (H_raw A * W_m) i c) y_tr ≤ L_T1_cap ∧
          (∀ v : Fin r_task → ℝ,
            μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw A))ᵀ *ᵥ v) ⬝ᵥ
              ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw A))ᵀ *ᵥ v)) ∧
          (∀ Z : Matrix (Fin N) (Fin C) ℝ,
            frobSq ((((1 / Real.sqrt (N : ℝ)) • H_raw A) -
              U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw A)))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z) ∧
          (∀ G : Matrix (Fin (m L)) (Fin C) ℝ,
            frobSq (((1 / Real.sqrt (N : ℝ)) • H_raw A) * G) ≤ Λ_0 ^ 2 * frobSq G)) ∧
        (∀ A₁ A₂ : MultiStageOps m,
          multiStageFrobDist L A₁ (A_0_of ω_init) ≤ B_p1 + B_hid2 →
          multiStageFrobDist L A₂ (A_0_of ω_init) ≤ B_p1 + B_hid2 →
          Real.sqrt (frobSq ((1 / Real.sqrt (N : ℝ)) • (H_raw A₁ - H_raw A₂))) ≤
            L_H * multiStageFrobDist L A₁ A₂) ∧
        (∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C) ℝ,
          multiStageFrobDist L A (A_0_of ω_init) ≤ B_p1 + B_hid2 →
          Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq (W_out_0_of ω_init)) + B_out1 + B_out2_cap →
          C_ig ≤ φ_ig A →
          ∑ ℓ ∈ Finset.range L, Real.sqrt (frobSq (g_hid A W_m ℓ)) ≤ G_hid_cap ∧
          C_ig ≤ φ_ig (fun ℓ => A ℓ - reg.η_hid • g_hid A W_m ℓ)) ∧
        (∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C) ℝ,
          multiStageFrobDist L A (A_0_of ω_init) ≤ B_p1 + B_hid2 →
          Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq (W_out_0_of ω_init)) + B_out1 + B_out2_cap →
          ε_goal < empiricalCELoss (fun i c => (H_raw A * W_m) i c) y_tr →
          c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
            Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw A * W_m) i' c')) y_tr i c)) ∧
        (∀ c : Fin C,
          (1 / (N_val : ℝ)) * ∑ s : Fin N_val,
            vecNormSq (feat (ω_data c s) - feat (x_rep (cellOf (ω_data c s)))) ≤ δ_cell_emp_sq c) ∧
        (∀ (c : Fin C) (A : MultiStageOps m) (W_m : Matrix (Fin (m L)) (Fin C) ℝ) (c' : Fin C),
          (1 / (N_val : ℝ)) * ∑ s : Fin N_val,
            stageNetworkEval W L A b_lay W_mᵀ 0 (feat (ω_data c s)) c' =
          valleyAvg y_tr (fun s => stageNetworkEval W L A b_lay W_mᵀ 0 (X_tr_of ω_data s) c') c)) :
    let w_outer : BareRandomEnsemble k m_w d r_task × (Fin C → Fin N_val → X_val) → ℝ :=
      fun p => (1 / (Fintype.card (BareRandomEnsemble k m_w d r_task) : ℝ)) * prodClassWeight π_X p.2
    let μ_eff := (9 / 16 : ℝ) * μ_act
    let c_act := (1 - θ_leak) ^ 2 * μ_eff * c_U
    let T_max2 := Nat.ceil (4 * L_T1_cap / (reg.η_out * c_act)) + 1
    let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
    let B_disp := max (B_p1 + B_hid2) (B_out1 + B_out2_cap)
    let L_eff := (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_0 ℓ + B_disp))
    1 - δ_init - δ_data ≤
      ∑ p ∈ Finset.univ.filter (fun p : BareRandomEnsemble k m_w d r_task × (Fin C → Fin N_val → X_val) =>
        let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
          fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr_of p.2 s) L j
        let T_1 := Nat.ceil ((C_ig - φ_ig (A_0_of p.1)) / δ_ig) + 1
        let step_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C) ℝ → MultiStageOps m :=
          fun A W_m ℓ => A ℓ - reg.η_hid • g_hid A W_m ℓ
        let step : MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ →
            MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ := fun q =>
          let R_raw : Matrix (Fin N) (Fin C) ℝ :=
            Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw q.1 * q.2) i' c')) y_tr i c
          (step_hid q.1 q.2, q.2 - reg.η_out • ((H_raw q.1)ᵀ * R_raw))
        let traj : ℕ → MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ :=
          fun t => Nat.rec (A_0_of p.1, W_out_0_of p.1) (fun _ q => step q) t
        ∃ τ_star : ℕ, T_1 ≤ τ_star ∧ τ_star ≤ T_1 + T_max2 ∧
          let f_st : X_val → Fin C → ℝ := fun x => stageNetworkEval W L (traj τ_star).1 b_lay (traj τ_star).2ᵀ 0 (feat x)
          let f_bar_cell : A_cell → Fin C → ℝ := fun a => f_st (x_rep a)
          let γ_eff : Fin C → ℝ := fun c =>
            Real.log (π_min / (2 * ε_goal)) - Real.sqrt 2 * L_eff * Real.sqrt (δ_cell_emp_sq c)
          let R_lip : Fin C → ℝ := fun c =>
            (8 / (κ_pop c * (γ_eff c - Δ_cell - γ_test) ^ 2)) *
              ((4 + 6 * K_max c / lam_pop c) *
                kernelSelfDirichlet (K_ker c) (empMeasure (cellOf ∘ p.2 c)) f_bar_cell) +
            (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell_sq c)
          empiricalCELoss (fun i c => (H_raw (traj τ_star).1 * (traj τ_star).2) i c) y_tr ≤ ε_goal ∧
          (∑ c : Fin C, π_cls c * (∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test) ≤
            ∑ c : Fin C, π_cls c * R_lip c) ∧
          (∑ c : Fin C, π_cls c * (∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' *
              (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test)) ≤
            ∑ c : Fin C, π_cls c * R_lip c)),
      w_outer p := by
  intro w_outer μ_eff c_act T_max2 B_out2_cap B_disp L_eff
  have hOuter := outer_product_probability_union_bound hd hr_task (by omega : 1 ≤ N_val)
    μ_init hR_mu reg.hσ1_pos reg.hσhid_pos hσ_out hρ0 hρ1 hδi hδd hδsum hμ_init hm_star
    cellOf π_cls π_X embed hπcls_nn hπX_nn hπX_sum hπ_cell_pos hChernoff_all hMom2_pi
  have hP_good := hOuter.2.2.2.2.2
  have hsub :
      Finset.univ.filter (fun p : BareRandomEnsemble k m_w d r_task × (Fin C → Fin N_val → X_val) =>
        multihopMultiClassGoodEvent μ_init R_mu reg.σ_1 reg.σ_hid σ_out ρ_out p.1 ∧
        (∀ c : Fin C, InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ p.2 c))) ∧
        (∑ c : Fin C, π_cls c * ((1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (embed (p.2 c s))) ≤
          (6 / δ_data) * R_X_pi ^ 2)) ⊆
      Finset.univ.filter (fun p : BareRandomEnsemble k m_w d r_task × (Fin C → Fin N_val → X_val) =>
        let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
          fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr_of p.2 s) L j
        let T_1 := Nat.ceil ((C_ig - φ_ig (A_0_of p.1)) / δ_ig) + 1
        let step_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C) ℝ → MultiStageOps m :=
          fun A W_m ℓ => A ℓ - reg.η_hid • g_hid A W_m ℓ
        let step : MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ →
            MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ := fun q =>
          let R_raw : Matrix (Fin N) (Fin C) ℝ :=
            Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw q.1 * q.2) i' c')) y_tr i c
          (step_hid q.1 q.2, q.2 - reg.η_out • ((H_raw q.1)ᵀ * R_raw))
        let traj : ℕ → MultiStageOps m × Matrix (Fin (m L)) (Fin C) ℝ :=
          fun t => Nat.rec (A_0_of p.1, W_out_0_of p.1) (fun _ q => step q) t
        ∃ τ_star : ℕ, T_1 ≤ τ_star ∧ τ_star ≤ T_1 + T_max2 ∧
          let f_st : X_val → Fin C → ℝ := fun x => stageNetworkEval W L (traj τ_star).1 b_lay (traj τ_star).2ᵀ 0 (feat x)
          let f_bar_cell : A_cell → Fin C → ℝ := fun a => f_st (x_rep a)
          let γ_eff : Fin C → ℝ := fun c =>
            Real.log (π_min / (2 * ε_goal)) - Real.sqrt 2 * L_eff * Real.sqrt (δ_cell_emp_sq c)
          let R_lip : Fin C → ℝ := fun c =>
            (8 / (κ_pop c * (γ_eff c - Δ_cell - γ_test) ^ 2)) *
              ((4 + 6 * K_max c / lam_pop c) *
                kernelSelfDirichlet (K_ker c) (empMeasure (cellOf ∘ p.2 c)) f_bar_cell) +
            (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell_sq c)
          empiricalCELoss (fun i c => (H_raw (traj τ_star).1 * (traj τ_star).2) i c) y_tr ≤ ε_goal ∧
          (∑ c : Fin C, π_cls c * (∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test) ≤
            ∑ c : Fin C, π_cls c * R_lip c) ∧
          (∑ c : Fin C, π_cls c * (∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' *
              (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test)) ≤
            ∑ c : Fin C, π_cls c * R_lip c)) := by
    intro p hp
    have ⟨hi, hc, hm⟩ := (Finset.mem_filter.mp hp).2
    have hGram_p := hOuter.2.1 p.1 hi
    have hX_mom2_p : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X_tr_of p.2 s) ≤ reg.R_X ^ 2 :=
      (hX_tr_mom_link p.2).trans (hm.trans hRX_eq.symm.le)
    obtain ⟨hA0_op_p, hWout0_op_p, hT1_hid_p, hT1_out_p, hη_hid_lin_p, hη_hid_quad_p⟩ :=
      hInit_good p.1 hi hGram_p
    obtain ⟨hPhase1_ball_p, hIgnite_P1_p, hLip_H_p, hStep_hid_P2_p, hSub_floor_P2_p,
      hrep_emp_l2_p, hValSamples_p⟩ := hPair_good p.1 p.2 hi hGram_p hc hm
    have hCore := end_to_end_general_nc_ratchet_enclosure_corollary W hz_star reg
      hL hN hC (by omega : 0 < r_task) hN_val hN'
      (X_tr_of p.2) y_tr U (A_0_of p.1) b_lay (W_out_0_of p.1) g_hid φ_ig
      hπ hlam_tr hNc hX_mom2_p
      hU hδig hBp1 hBout1 hGp1h hGp1o hcmacro
      hμ hδ0 hΛ0 hBH2 hBH2_act hcU hθ0 hθ1 hε_goal hεπ
      hGhid_nn hLH_nn hBhid2_nn hBH2_hid hBhid2_nonlazy
      hG0 hGout0 hA0_op_p hWout0_op_p hT1_hid_p hT1_out_p
      hPhase1_ball_p hIgnite_P1_p hLeakCap hLip_H_p hStep_hid_P2_p hSub_floor_P2_p
      hη_out_curv hη_out_W hη_hid_drift hη_hid_lin_p hη_hid_quad_p
      cellOf π_cls π_X feat p.2 x_rep hπcls_nn hπX_nn hπX_sum hπ_cell_pos K_ker
      hK_nn hKmax_nn hK_max hκ hlam_pop hδ_emp_nn hΔ
      hrep_l2 hrep_emp_l2_p hc hcov_pop hPoinc_pop hValSamples_p hγ_gap
    obtain ⟨τ_star, hT1_le, hτ_le, hτ_loss, _, _, _, _, _, hPop_all, hTest_all, _⟩ := hCore.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨τ_star, hT1_le, hτ_le, hτ_loss, hPop_all, hTest_all⟩⟩
  have hw_nn : ∀ p : BareRandomEnsemble k m_w d r_task × (Fin C → Fin N_val → X_val), 0 ≤ w_outer p :=
    fun p => mul_nonneg (by positivity) (prodClassWeight_nonneg π_X hπX_nn p.2)
  exact hP_good.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hw_nn p)


end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
