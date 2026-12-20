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
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.GramLoewner
public import Paper.Library.Common.SchurLDLTAlgebra
public import Paper.Library.Common.SchurRationalMatrixLemmas
public import Paper.Library.Common.RationalLyapunovCone
public import Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition
public import Paper.Library.CoherentFitting.RatchetEnclosure.PopulationMomentClosure
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.BregmanLipschitzCell
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.ScaleInvariantSNR
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.ReadoutAlignment
public import Paper.Library.CoherentFitting.SpacetimeClosure.BareMLP.ModelDef
public import Paper.Chapters.Ch15_SpacetimeRatchetClosure.UnfrozenEulerRatchetClosure

/-!
# `MasterCompositionTheorem` — Shared-Architecture End-to-End Composition

Threads depth `L = k + 2 ≥ 3`, width `m ≥ 2`, rank `r_task ≥ 1` (`C = r_task + 1`),
activation `W`, and stopped block `θ_stop : BareMLPParam k m m (r_task + 1)` across Stages 0--3:
wavelet floor/tail silencing → multihop ignition, dispersion & bulk-tail moments →
`9/10` rational Lyapunov cone + Loewner readout alignment (`ρ_align`, `G_coh`) →
`stopped_predictor_scale_invariant_snr_risk_ceiling`.
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.MasterCompositionTheorem

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Library.Common.LinearAlgebra
open Paper.Library.Common.GramLoewner
open Paper.Library.Common.RationalLyapunovCone
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame (unifProb radMatrix)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra
open Paper.Library.CoherentFitting.RatchetEnclosure.PopulationMomentClosure
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel

export Paper.Chapters.Ch15_SpacetimeRatchetClosure.UnfrozenEulerRatchetClosure
  (equal_rate_relu_macroscopic_ball_test_enclosure)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Arbitrary-Depth `BareMLPParam` ↔ `stageHiddenEval` Bridge -/

/-- Layer-indexed hidden weight extraction from `BareMLPParam k m m C`. -/
def bareMLPLayA {k m C : ℕ} (θ : BareMLPParam k m m C) (ℓ : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  if ℓ = 0 then θ.W₁ else if hℓ : ℓ - 1 < k + 1 then θ.W_hid ⟨ℓ - 1, hℓ⟩ else 0

/-- Layer-indexed hidden bias extraction from `BareMLPParam k m m C`. -/
def bareMLPLayB {k m C : ℕ} (θ : BareMLPParam k m m C) (ℓ : ℕ) : Fin m → ℝ :=
  if ℓ = 0 then θ.b₁ else if hℓ : ℓ - 1 < k + 1 then θ.b_hid ⟨ℓ - 1, hℓ⟩ else 0

lemma bareMLPHTrace_eq_stageHiddenEval {k m C : ℕ} (W : OrderKJetMotherWavelet)
    (θ : BareMLPParam k m m C) (x : Fin m → ℝ) (j : Fin (k + 2)) :
    bareMLPHTrace W.σ θ x j =
      stageHiddenEval (m := fun _ => m) W (bareMLPLayA θ) (bareMLPLayB θ) x (j.val + 1) := by
  induction j using Fin.induction with
  | zero =>
    ext i
    simp [bareMLPHTrace, bareMLPZTrace_zero, stageHiddenEval, bareMLPLayA, bareMLPLayB]
  | succ t ih =>
    ext i
    have hA : bareMLPLayA θ (t.val + 1) = θ.W_hid t := by
      unfold bareMLPLayA
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, t.isLt, ↓reduceDIte]
    have hB : bareMLPLayB θ (t.val + 1) = θ.b_hid t := by
      unfold bareMLPLayB
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, t.isLt, ↓reduceDIte]
    change W.σ (bareMLPZTrace W.σ θ x t.succ i) =
      W.σ ((bareMLPLayA θ (t.val + 1) *ᵥ
        stageHiddenEval (m := fun _ => m) W (bareMLPLayA θ) (bareMLPLayB θ) x (t.val + 1)) i +
        bareMLPLayB θ (t.val + 1) i)
    rw [Fin.val_castSucc] at ih
    rw [bareMLPZTrace_succ, hA, hB, ← ih]
    rfl

lemma bareMLPLogit_eq_stageHiddenEval {k m C : ℕ} (W : OrderKJetMotherWavelet)
    (θ : BareMLPParam k m m C) (x : Fin m → ℝ) :
    bareMLPLogit W.σ θ x =
      θ.W_out *ᵥ stageHiddenEval (m := fun _ => m) W (bareMLPLayA θ) (bareMLPLayB θ) x (k + 2) +
        θ.b_out := by
  unfold bareMLPLogit
  rw [bareMLPHTrace_eq_stageHiddenEval]
  rfl

private lemma posDef_of_quad_lo {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) (hH : G.IsHermitian)
    {μ : ℝ} (hμ : 0 < μ) (hlo : ∀ u : Fin r → ℝ, μ * (u ⬝ᵥ u) ≤ quadForm G u) : G.PosDef :=
  posDef_of_quad_pos hH fun u hu => by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    exact lt_of_lt_of_le (mul_pos hμ (Finset.sum_pos' (fun j _ => mul_self_nonneg (u j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩)) (hlo u)

/-! ## Section 2 — Shared-Architecture End-to-End Composition Theorem (Stages 0--3) -/

/-- **Master End-to-End Composition Theorem (Stages 0--3)**:
Threads `(k, m, r_task, C = r_task + 1)`, `W`, and `θ_stop : BareMLPParam k m m (r_task + 1)`
from Stage 0 through Stage 3. -/
theorem master_ratchet_enclosure_composition
    {X_dom A_cell : Type*} [Fintype X_dom] [Fintype A_cell] [DecidableEq A_cell]
    {k m r_task N N' : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (hr_task : 1 ≤ r_task)
    (hN : 0 < N) (hN' : 0 < N')
    (W : OrderKJetMotherWavelet) {z_act : ℝ} (hz_act : z_act ∈ W.S_active)
    (μ_ig : Fin r_task → Fin m → ℝ) {R_mu σ_1 σ_hid σ_out ρ_out δ_ig : ℝ}
    (hR_mu : 0 ≤ R_mu) (hσ_1 : 0 ≤ σ_1) (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1) (hδ0 : 0 < δ_ig) (hδ1 : δ_ig < 1)
    (hμ_ig : ∀ a, vecNormSq (μ_ig a) ≤ R_mu ^ 2)
    (hm_crit : multihopMultiClassCriticalWidth k r_task ρ_out δ_ig ≤ m)
    (cellOf : X_dom → A_cell) (π_X : X_dom → ℝ)
    (hπX_nn : ∀ x, 0 ≤ π_X x) (hπX_sum : ∑ x, π_X x = 1)
    (hπ_cell_pos : ∀ a, 0 < pushCellDist cellOf π_X a) (ω_tr : Fin N → X_dom)
    (feat : X_dom → Fin m → ℝ) (θ_stop : BareMLPParam k m m (r_task + 1))
    {R_X_pi R_tail V_4 δ_disp : ℝ} {Λ_mom B_b_mom : ℕ → ℝ} (hR_tail : 0 < R_tail)
    (hΛ_mom : ∀ ℓ, ℓ ≤ k + 1 → ∀ u, vecNorm (bareMLPLayA θ_stop ℓ *ᵥ u) ≤ Λ_mom ℓ * vecNorm u)
    (hb_mom : ∀ ℓ, ℓ ≤ k + 1 → vecNormSq (bareMLPLayB θ_stop ℓ) ≤ (B_b_mom ℓ) ^ 2)
    (hX_mom : ∑ x, π_X x * vecNormSq (feat x) ≤ R_X_pi ^ 2) (hV4_nn : 0 ≤ V_4)
    (hμ2_pos : 0 < ∑ x, π_X x * vecNormSq (feat x))
    (hδ_disp0 : 0 < δ_disp) (hδ_disp1 : δ_disp < 1)
    (hN_disp : V_4 / ((∑ x, π_X x * vecNormSq (feat x)) ^ 2 * δ_disp) ≤ (N : ℝ))
    (hvar_disp : ∑ x, π_X x * (vecNormSq (feat x) - ∑ x', π_X x' * vecNormSq (feat x')) ^ 2 ≤ V_4)
    {a_c b_c c_eff η_c lam_coh : ℝ} {δ_par δ_perp z_cone : ℕ → ℝ}
    (hlam_coh_pos : 0 < lam_coh) (hη_c : 0 ≤ η_c) (hc_eff_lt : c_eff < 9 / 10)
    (hcouple : b_c * η_c ≤ (9 / 10 - a_c) * (9 / 10 - c_eff))
    (hδ_par_nn : ∀ ℓ, ℓ ≤ k + 2 → 0 ≤ δ_par ℓ) (hδ_perp_nn : ∀ ℓ, ℓ ≤ k + 2 → 0 ≤ δ_perp ℓ)
    (hstep_par : ∀ ℓ, ℓ < k + 2 → δ_par (ℓ + 1) ≤ a_c * δ_par ℓ + η_c * δ_perp ℓ)
    (hstep_perp : ∀ ℓ, ℓ < k + 2 → δ_perp (ℓ + 1) ≤ b_c * δ_par ℓ + c_eff * δ_perp ℓ)
    (hz_step : ∀ ℓ, ℓ < k + 2 → lam_coh * z_cone ℓ ≤ z_cone (ℓ + 1)) (hz0_pos : 0 < z_cone 0)
    (B_C : Matrix (Fin (r_task + 1)) (Fin r_task) ℝ) (V_out H_coh : Matrix (Fin m) (Fin r_task) ℝ)
    (hfact : θ_stop.W_out = B_C * V_outᵀ) (hB_pos : 0 < frobSq B_C)
    {ρ_align_VH κ_V κ_H μ_V Λ_V μ_H Λ_H c_B c_marg θ_margin γ_tr γ_test κ_pop K_max lam_valley : ℝ}
    (hρ_pos : 0 < ρ_align_VH) (hκV : 1 ≤ κ_V) (hκH : 1 ≤ κ_H)
    (hcB : 0 < c_B) (hcmarg : 0 < c_marg)
    (hμV_pos : 0 < μ_V) (hΛV_le : Λ_V ≤ κ_V * μ_V)
    (hV_lo : ∀ u, μ_V * (u ⬝ᵥ u) ≤ quadForm (gram V_out) u)
    (hV_hi : ∀ u, quadForm (gram V_out) u ≤ Λ_V * (u ⬝ᵥ u))
    (hμH_pos : 0 < μ_H) (hΛH_le : Λ_H ≤ κ_H * μ_H)
    (hH_lo : ∀ u, μ_H * (u ⬝ᵥ u) ≤ quadForm (gram H_coh) u)
    (hH_hi : ∀ u, quadForm (gram H_coh) u ≤ Λ_H * (u ⬝ᵥ u))
    (hρ_VH : ρ_align_VH ≤ (pairing V_out H_coh).det ^ 2 / ((gram V_out).det * (gram H_coh).det))
    (hB_coerc : ∀ u, c_B * frobSq B_C * (u ⬝ᵥ u) ≤ quadForm (gram B_C) u)
    (hmarg : c_marg * frobSq (θ_stop.W_out * H_coh) ≤ (γ_tr - γ_test) ^ 2)
    (h_bar : A_cell → Fin m → ℝ)
    (hcone_feat : ∑ x, π_X x * vecNormSq (stageHiddenEval (m := fun _ => m) W (bareMLPLayA θ_stop)
        (bareMLPLayB θ_stop) (feat x) (k + 2) - h_bar (cellOf x)) ≤
      rationalLyapunovCone (9 / 10) c_eff η_c (δ_par (k + 2)) (δ_perp (k + 2)))
    (hz_coh : z_cone (k + 2) ≤ frobSq H_coh)
    (K : A_cell → A_cell → ℝ) (y_val : Fin (r_task + 1))
    (hK_nn : ∀ a b, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_valley)
    (hθ0 : 0 < θ_margin) (hθ1 : θ_margin < 1) (hγ : γ_test < γ_tr)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω_tr)))
    (hcov_pop : ∀ b, κ_pop ≤ ∑ a, pushCellDist cellOf π_X a * K a b)
    (hPoinc_pop :
      let f_bar : A_cell → Fin (r_task + 1) → ℝ :=
        fun a c => (θ_stop.W_out *ᵥ h_bar a) c + θ_stop.b_out c
      let f_mean_π : Fin (r_task + 1) → ℝ := fun c => ∑ a, pushCellDist cellOf π_X a * f_bar a c
      lam_valley * (∑ a, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
        kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar)
    (hMargin :
      let f_bar : A_cell → Fin (r_task + 1) → ℝ :=
        fun a c => (θ_stop.W_out *ᵥ h_bar a) c + θ_stop.b_out c
      let f_mean_μ : Fin (r_task + 1) → ℝ :=
        fun c => ∑ a, empMeasure (cellOf ∘ ω_tr) a * f_bar a c
      HasClassMargin f_mean_μ y_val γ_tr) :
    let A_lay := bareMLPLayA θ_stop
    let b_lay := bareMLPLayB θ_stop
    let E_pop := prodWeightExpectation (N := N) π_X hπX_nn hπX_sum
    let μ_2 := ∑ x, π_X x * vecNormSq (feat x)
    let Φ := fun ℓ => rationalLyapunovCone (9 / 10) c_eff η_c (δ_par ℓ) (δ_perp ℓ)
    let G_coh := frobSq H_coh
    let ρ_align := c_marg * c_B * ρ_align_VH / min κ_V κ_H
    let μ_cell := empMeasure (cellOf ∘ ω_tr)
    let h_L := fun x => stageHiddenEval (m := fun _ => m) W A_lay b_lay (feat x) (k + 2)
    let f_st := fun x => bareMLPLogit W.σ θ_stop (feat x)
    let f_bar : A_cell → Fin (r_task + 1) → ℝ :=
      fun a c => (θ_stop.W_out *ᵥ h_bar a) c + θ_stop.b_out c
    let R_snr := (8 / (κ_pop * (1 - θ_margin) ^ 2 * ρ_align)) *
        ((4 + 6 * K_max / lam_valley) * (kernelSelfDirichlet K μ_cell h_bar / G_coh)) +
      (2 / (θ_margin ^ 2 * ρ_align)) *
        ((∑ x, π_X x * vecNormSq (h_L x - h_bar (cellOf x))) / G_coh)
    let R_cone := (8 / (κ_pop * (1 - θ_margin) ^ 2 * ρ_align)) *
        ((4 + 6 * K_max / lam_valley) * (kernelSelfDirichlet K μ_cell h_bar / G_coh)) +
      (2 / (θ_margin ^ 2 * ρ_align)) * (((9 / 10 : ℝ) / lam_coh) ^ (k + 2) * (Φ 0 / z_cone 0))
    (1 ≤ k ∧ 2 ≤ m ∧ 0 < W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h) ∧
      W.κ_wave ≤ |jetK W.σ W.h W.k_star z_act| ∧
      (∀ α β : ℝ, W.σ ≠ affineAct α β) ∧
      (∀ z : ℝ, W.Z_tail ≤ |z| → |jetK W.σ W.h W.k_star z| ≤ W.φ_tail |z|)) ∧
    (1 - δ_ig ≤ unifProb (fun ω : BareRandomEnsemble k m m r_task =>
        multihopMultiClassGoodEvent μ_ig R_mu σ_1 σ_hid σ_out ρ_out ω) ∧
      (∀ ω : BareRandomEnsemble k m m r_task,
        multihopMultiClassGoodEvent μ_ig R_mu σ_1 σ_hid σ_out ρ_out ω →
          (∀ ℓ : Fin (k + 2), (multihopPullbackGram σ_hid σ_out ω ℓ).PosDef ∧
            ((1 / 3 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2) ^ r_task ≤
              (multihopPullbackGram σ_hid σ_out ω ℓ).det) ∧
          (∀ ω_s : Fin N → X_dom, empAvg (fun i ω' => vecNormSq (feat (ω' i))) ω_s ≤ 2 * μ_2 →
            (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (radMatrix m m σ_1 ω.1 *ᵥ feat (ω_s s)) ≤
              (m : ℝ) * σ_1 ^ 2 * (2 * μ_2))) ∧
      1 - δ_disp ≤ E_pop.prob (fun ω => empAvg (fun i ω' => vecNormSq (feat (ω' i))) ω ≤ 2 * μ_2) ∧
      (∀ ℓ, ℓ ≤ k + 1 → E_pop.prob (fun ω =>
          R_tail ≤ vecNorm (stagePreactEval (m := fun _ => m) W A_lay b_lay (feat (ω ⟨0, hN⟩)) ℓ)) ≤
        closedPreactMomentBound R_X_pi Λ_mom B_b_mom (fun _ => m) W.L_σ |W.σ 0| ℓ / R_tail ^ 2)) ∧
    (0 < (gram V_out).det ∧ 0 < (gram H_coh).det ∧
      0 < (gram V_out).det / (gram V_out).trace ^ (r_task - 1) ∧
      0 < (gram H_coh).det / (gram H_coh).trace ^ (r_task - 1) ∧
      Φ (k + 2) ≤ (9 / 10 : ℝ) ^ (k + 2) * Φ 0 ∧
      Φ (k + 2) / z_cone (k + 2) ≤ ((9 / 10 : ℝ) / lam_coh) ^ (k + 2) * (Φ 0 / z_cone 0) ∧
      0 < frobSq θ_stop.W_out ∧ 0 < G_coh ∧ 0 < ρ_align ∧
      ρ_align * frobSq θ_stop.W_out * G_coh ≤ (γ_tr - γ_test) ^ 2) ∧
    ((∀ x, f_st x = θ_stop.W_out *ᵥ h_L x + θ_stop.b_out) ∧
      (∀ x, vecSq (fun c => f_st x c - f_bar (cellOf x) c) ≤
        frobSq θ_stop.W_out * vecNormSq (h_L x - h_bar (cellOf x))) ∧
      kernelSelfDirichlet K μ_cell f_bar ≤ frobSq θ_stop.W_out * kernelSelfDirichlet K μ_cell h_bar ∧
      R_snr ≤ R_cone ∧ ∑ x, π_X x * marginErrInd (f_st x) y_val γ_test ≤ R_cone ∧
      ∑ ω' : Fin N' → X_dom, prodWeight π_X ω' *
        (∑ x', empMeasure ω' x' * marginErrInd (f_st x') y_val γ_test) ≤ R_cone) := by
  intro A_lay b_lay E_pop μ_2 Φ G_coh ρ_align μ_cell h_L f_st f_bar R_snr R_cone
  have hS0_pos : 0 < W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h) :=
    div_pos W.hκ_pos (mul_pos (pow_pos (by norm_num) _) W.hh_pos)
  have hS0_act : W.κ_wave ≤ |jetK W.σ W.h W.k_star z_act| := W.hactive_floor z_act hz_act
  have hS0_na : ∀ α β : ℝ, W.σ ≠ affineAct α β :=
    W.active_nonempty_not_affine_and_tail_vanishing.2.1
  have hProb := multihopMultiClassGoodEvent_prob (by omega : 0 < m) hr_task μ_ig
    hR_mu hσ_1 hσ_hid hσ_out hρ0 hρ1 hδ0 hδ1 hμ_ig hm_crit
  have hGram : ∀ ω : BareRandomEnsemble k m m r_task,
      multihopMultiClassGoodEvent μ_ig R_mu σ_1 σ_hid σ_out ρ_out ω →
        (∀ ℓ : Fin (k + 2), (multihopPullbackGram σ_hid σ_out ω ℓ).PosDef ∧
          ((1 / 3 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2) ^ r_task ≤
            (multihopPullbackGram σ_hid σ_out ω ℓ).det) ∧
        (∀ ω_s : Fin N → X_dom, empAvg (fun i ω' => vecNormSq (feat (ω' i))) ω_s ≤ 2 * μ_2 →
          (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (radMatrix m m σ_1 ω.1 *ᵥ feat (ω_s s)) ≤
            (m : ℝ) * σ_1 ^ 2 * (2 * μ_2)) := fun ω hω =>
    ⟨fun ℓ => by
        have hg := multihopMultiClassGoodEvent_gram_coercive_and_posDef
          hr_task μ_ig hσ_hid hσ_out hω ℓ
        exact ⟨hg.2.2.1, hg.2.2.2⟩,
      fun ω_s hX => by
        have h := (multihopMultiClassGoodEvent_sample_avg_energy_le μ_ig hω
          (fun s => feat (ω_s s)) (R_X := Real.sqrt (2 * μ_2))
          (by rwa [Real.sq_sqrt (by positivity : 0 ≤ 2 * μ_2)])).1
        rwa [Real.sq_sqrt (by positivity : 0 ≤ 2 * μ_2)] at h⟩
  have hiid := prodWeightExpectation_iid_laws (N := N) π_X hπX_nn hπX_sum
    (fun x => vecNormSq (feat x))
  have hviid := prodWeightExpectation_iid_laws (N := N) π_X hπX_nn hπX_sum
    (fun x => (vecNormSq (feat x) - μ_2) ^ 2)
  have hDisp := empirical_dispersion_twice_mean_of_sample_size E_pop hN
    (fun i ω => vecNormSq (feat (ω i))) hV4_nn hμ2_pos hδ_disp0 hδ_disp1 hN_disp
    (fun _ => trivial) (fun _ _ => trivial) (fun i => (hviid.1 i).le.trans hvar_disp) hiid.2.1
  have hTail := closed_population_l2_markov_bulk_tail E_pop W (m := fun _ => m) (k + 1) A_lay b_lay
    (fun ω => feat (ω ⟨0, hN⟩)) hR_tail hΛ_mom hb_mom trivial
    ((hiid.1 ⟨0, hN⟩).le.trans hX_mom) (fun _ _ => trivial)
  have hV_pd := posDef_of_quad_lo (gram V_out) (gram_isHermitian V_out) hμV_pos hV_lo
  have hH_pd := posDef_of_quad_lo (gram H_coh) (gram_isHermitian H_coh) hμH_pos hH_lo
  have hCone := rationalLyapunovCone_nine_tenths_le hlam_coh_pos hη_c hc_eff_lt hcouple
    hδ_par_nn hδ_perp_nn hstep_par hstep_perp hz_step hz0_pos
  have hzL : 0 < z_cone (k + 2) := lt_of_lt_of_le (mul_pos (pow_pos hlam_coh_pos _) hz0_pos)
    (rationalLyapunovCone_ratio_depth_le (by norm_num : (0 : ℝ) ≤ 9 / 10)
      hlam_coh_pos hη_c hc_eff_lt hcouple hδ_par_nn hδ_perp_nn hstep_par hstep_perp
      hz_step hz0_pos).1
  have hS2b := readout_alignment_margin_floor_of_loewner_sandwich hr_task
    θ_stop.W_out B_C V_out H_coh hfact hB_pos hρ_pos hκV hκH hcB hcmarg
    hμV_pos hΛV_le hV_lo hV_hi hμH_pos hΛH_le hH_lo hH_hi hρ_VH hB_coerc hmarg
  have hS3 := stopped_predictor_scale_invariant_snr_risk_ceiling
    cellOf π_X hπX_nn hπX_sum hπ_cell_pos hN hN'
    (fun _ x => bareMLPLogit W.σ θ_stop (feat x)) ω_tr θ_stop.W_out θ_stop.b_out h_L h_bar
    (fun x c => congrFun (bareMLPLogit_eq_stageHiddenEval W θ_stop (feat x)) c)
    K y_val hK_nn hKmax_nn hK_max hκ hlam hS2b.1 hS2b.2.1 hS2b.2.2.1 hθ0 hθ1 hγ
    hS2b.2.2.2.2.2 hgood hcov_pop hPoinc_pop hMargin
  have hE_nn : 0 ≤ ∑ x, π_X x * vecNormSq (h_L x - h_bar (cellOf x)) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hπX_nn x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hrat := ((div_le_div_of_nonneg_right hcone_feat hS2b.2.1.le).trans
    (div_le_div_of_nonneg_left (hE_nn.trans hcone_feat) hzL hz_coh)).trans hCone.2.2.2
  have hρp := hS2b.2.2.1
  have hR_le : R_snr ≤ R_cone :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hrat (by positivity))
  exact ⟨⟨hk, hm, hS0_pos, hS0_act, hS0_na, W.htail_localized⟩,
    ⟨hProb, hGram, hDisp, hTail⟩,
    ⟨Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hV_pd,
      Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hH_pd,
      (Paper.Library.Common.SchurRationalMatrixLemmas.posDef_rational_floor hr_task hV_pd).1,
      (Paper.Library.Common.SchurRationalMatrixLemmas.posDef_rational_floor hr_task hH_pd).1,
      hCone.1, hCone.2.2.2, hS2b.1, hS2b.2.1, hS2b.2.2.1, hS2b.2.2.2.2.2⟩,
    ⟨fun x => bareMLPLogit_eq_stageHiddenEval W θ_stop (feat x),
      hS3.1, hS3.2.1, hR_le, hS3.2.2.1.trans hR_le, hS3.2.2.2.trans hR_le⟩⟩

end
end Paper.Chapters.Ch16_RatchetEnclosure.MasterCompositionTheorem
