module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration
public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletRatchetClosure
public import Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
public import Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.MultihopWaveletIgnition`

Pure-`(M2)` (`OrderKJetMotherWavelet`) and abstract `RatchetFlowCocycle` arbitrary-depth
(`L = k + 2 ≥ 2`) `$t = 0$` bare-random-initialization spatial ignition (`0 sorry`, `0` concrete
activation splits, `0` limits / `sSup` / `HasDerivAt`, `0` all-neuron `ℓ_∞` caps):
1. `initLayerRMS`, `multihopSpatialState`, `multihopSpatialIgnitionCocycle` (depth-`(k + 1)`
   spatial `RatchetFlowCocycle` with carrier `multihopCarrierChain σ_hid ω`).
2. `simMultiBareInit_forward_rms_le`: deterministic `$t = 0$` forward RMS envelope across all `k + 2` layers.
3. `simMultiBareInit_delta_alignment`: deterministic `$t = 0$` backward discrete-jet alignment across
   all `k + 2` layers via Markov + `multihopGoodEvent` subset energy (zero `ℓ_∞` cap).
4. `MultihopWaveletIgnitionProp`, `multihopGoodEvent_imp_ignition`, and
   `multihop_wavelet_spatial_ignition_prob` at linear-in-`(k + 1)`, `ε_goal`-free width.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.MultihopWaveletIgnition

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (gram pairing quadForm)
open Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle (RatchetState RatchetFlowCocycle)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame (unifProb unifProb_mono)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
  (meanZeroProj meanZeroProj_zero meanZeroProj_sub meanZeroProj_smul meanZeroProj_add
    vecNorm_meanZeroProj_le vecNormSq_meanZeroProj_le abs_dot_le_vecNorm_mul
    subsetEntropy subsetEntropy_pos)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
  (BareRandomEnsemble m2ActiveCenter)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration
open Paper.Library.CoherentFitting.SpacetimeClosure.WaveletRatchetClosure
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra

noncomputable section
set_option autoImplicit false

/-- Layerwise `$t = 0$` forward pre-activation RMS envelope `(4 σ_hid L_σ)^ℓ (σ_1 R_mu)`. -/
def initLayerRMS (W : OrderKJetMotherWavelet) (σ_1 σ_hid R_mu : ℝ) (ℓ : ℕ) : ℝ :=
  (4 * σ_hid * W.L_σ) ^ ℓ * (σ_1 * R_mu)

/-- Layerwise `$t = 0$` dual-carrier `RatchetState m 1` built from `multihopGoodEvent`. -/
def multihopSpatialState {k m d : ℕ} (hm : 0 < m) (μ : Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    {ω : BareRandomEnsemble k m d 1}
    (hω : multihopGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω) (ℓ : ℕ) : RatchetState m 1 :=
  let idx : Fin (k + 2) := if h : ℓ < k + 2 then ⟨ℓ, h⟩ else Fin.last (k + 1)
  { H_coh := multihopDualFrame σ_hid σ_out ω idx
    H_perp := 0
    V := multihopDualFrame σ_hid σ_out ω idx
    norm_perp := 0
    coh_posDef := by
      have hG : gram (multihopDualFrame σ_hid σ_out ω idx) = multihopPullbackGram σ_hid σ_out ω idx := by
        ext a b; simp [gram, multihopDualFrame, multihopPullbackGram, Matrix.mul_apply, dotProduct]
      rw [hG]; exact ((multihopGoodEvent_consequences hm μ hσ_hid hσ_out hω).2.2.1 idx).2.2.1
    dual_annihilates := by simp [pairing]
    perp_frob_le := by simp [frobSq]
    norm_perp_nonneg := le_rfl }

private lemma multihopSpatial_gram_entry {k m d : ℕ} (hm : 0 < m) (μ : Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    {ω : BareRandomEnsemble k m d 1} (hω : multihopGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω)
    {ℓ : ℕ} (hℓ : ℓ < k + 2) :
    gram (multihopSpatialState hm μ hσ_hid hσ_out hω ℓ).H_coh 0 0 =
      vecNormSq (multihopPullbackVec σ_hid σ_out ω 0 ⟨ℓ, hℓ⟩) := by
  simp only [multihopSpatialState, hℓ, ↓reduceDIte, gram, multihopDualFrame, vecNormSq,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, sq]

/-- Single-layer `$t = 0$` spatial `RatchetFlowCocycle` step `ℓ → ℓ + 1`. -/
def multihopSpatialStep {k m d : ℕ} (hm : 0 < m) (μ : Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    {ω : BareRandomEnsemble k m d 1} (hω : multihopGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω)
    (ℓ : ℕ) (hℓ : ℓ < k + 1) :
    RatchetFlowCocycle (multihopSpatialState hm μ hσ_hid hσ_out hω ℓ)
      (multihopSpatialState hm μ hσ_hid hσ_out hω (ℓ + 1)) (1 / (3 * σ_hid ^ 2)) 0 where
  W_0 := multihopCarrierMat σ_hid ω ⟨ℓ, hℓ⟩
  dual_pullback := by
    have h1 : ℓ < k + 2 := Nat.lt_succ_of_lt hℓ
    have h2 : ℓ + 1 < k + 2 := Nat.succ_lt_succ hℓ
    simpa [multihopSpatialState, h1, h2] using multihopDualFrame_pullback σ_hid σ_out ω ⟨ℓ, hℓ⟩
  rho_pos := by positivity
  beta_nonneg := le_rfl
  coh_relLower := fun u => by
    have h1 : ℓ < k + 2 := Nat.lt_succ_of_lt hℓ
    have h2 : ℓ + 1 < k + 2 := Nat.succ_lt_succ hℓ
    have hup := (hω.2.2.2.1 ⟨ℓ, h1⟩).2
    have hlo := (hω.2.2.2.1 ⟨ℓ + 1, h2⟩).1
    have hpow : σ_hid ^ (2 * (k + 1 - ℓ)) = σ_hid ^ 2 * σ_hid ^ (2 * (k + 1 - (ℓ + 1))) := by
      rw [show 2 * (k + 1 - ℓ) = 2 + 2 * (k + 1 - (ℓ + 1)) by omega, pow_add]
    have hrat : (1 / (3 * σ_hid ^ 2)) * vecNormSq (multihopPullbackVec σ_hid σ_out ω 0 ⟨ℓ, h1⟩) ≤
        vecNormSq (multihopPullbackVec σ_hid σ_out ω 0 ⟨ℓ + 1, h2⟩) := by
      calc (1 / (3 * σ_hid ^ 2)) * vecNormSq (multihopPullbackVec σ_hid σ_out ω 0 ⟨ℓ, h1⟩)
          ≤ (1 / (3 * σ_hid ^ 2)) * ((3 / 2 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ)) * σ_out ^ 2) :=
            mul_le_mul_of_nonneg_left hup (by positivity)
        _ = (1 / 2 : ℝ) * σ_hid ^ (2 * (k + 1 - (ℓ + 1))) * σ_out ^ 2 := by
            rw [hpow]; field_simp [hσ_hid.ne']
        _ ≤ vecNormSq (multihopPullbackVec σ_hid σ_out ω 0 ⟨ℓ + 1, h2⟩) := hlo
    unfold quadForm; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one]
    rw [multihopSpatial_gram_entry hm μ hσ_hid hσ_out hω h1,
      multihopSpatial_gram_entry hm μ hσ_hid hσ_out hω h2]
    nlinarith [sq_nonneg (u 0)]
  perp_contraction := by simp [multihopSpatialState]

/-- Depth-`(k + 1)` spatial `RatchetFlowCocycle` from layer `0` to `k + 1` at `$t = 0$`. -/
def multihopSpatialIgnitionCocycle {k m d : ℕ} (hm : 0 < m) (μ : Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    {ω : BareRandomEnsemble k m d 1}
    (hω : multihopGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω) :
    RatchetFlowCocycle (multihopSpatialState hm μ hσ_hid hσ_out hω 0)
      (multihopSpatialState hm μ hσ_hid hσ_out hω (k + 1))
      (∏ _ℓ ∈ Finset.range (k + 1), (1 / (3 * σ_hid ^ 2)))
      (∏ _ℓ ∈ Finset.range (k + 1), (0 : ℝ)) :=
  RatchetFlowCocycle.chainCocycle (multihopSpatialState hm μ hσ_hid hσ_out hω)
    (fun _ => 1 / (3 * σ_hid ^ 2)) (fun _ => 0) (k + 1)
    (multihopSpatialStep hm μ hσ_hid hσ_out hω)

lemma multihopSpatialIgnitionCocycle_W0 {k m d : ℕ} (hm : 0 < m) (μ : Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    {ω : BareRandomEnsemble k m d 1}
    (hω : multihopGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω) :
    (multihopSpatialIgnitionCocycle hm μ hσ_hid hσ_out hω).W_0 = multihopCarrierChain σ_hid ω := by
  have haux : ∀ (n : ℕ) (hn : n ≤ k + 1),
      (RatchetFlowCocycle.chainCocycle (multihopSpatialState hm μ hσ_hid hσ_out hω)
        (fun _ => 1 / (3 * σ_hid ^ 2)) (fun _ => 0) n
        (fun ℓ hℓ => multihopSpatialStep hm μ hσ_hid hσ_out hω ℓ (lt_of_lt_of_le hℓ hn))).W_0 =
      multihopCarrierPrefix σ_hid ω ⟨n, Nat.lt_succ_of_le hn⟩ := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      dsimp [RatchetFlowCocycle.chainCocycle, RatchetFlowCocycle.reparam, RatchetFlowCocycle.comp]
      rw [ih (Nat.le_of_succ_le hn)]
      change multihopCarrierMat σ_hid ω ⟨n, hn⟩ *
        multihopCarrierPrefix σ_hid ω (⟨n, hn⟩ : Fin (k + 1)).castSucc =
        multihopCarrierPrefix σ_hid ω (⟨n, hn⟩ : Fin (k + 1)).succ
      unfold multihopCarrierPrefix; rw [Fin.induction_succ]
  exact haux (k + 1) le_rfl

/-- **Deterministic `$t = 0$` Forward RMS Envelope**: purely from `multihopGoodEvent`, every layer
`ℓ : Fin (k + 2)` of `simMultiBareInit` satisfies `vecNormSq (z_ℓ(±μ) - z_2) ≤ m * (initLayerRMS ℓ)^2`. -/
theorem simMultiBareInit_forward_rms_le (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (μ : Fin d → ℝ) {R_mu σ_1 σ_hid σ_out ρ_out : ℝ} (hR_mu : 0 ≤ R_mu) (hσ_1 : 0 ≤ σ_1)
    (hσ_hid : 0 < σ_hid) {ω : BareRandomEnsemble k m d 1}
    (hω : multihopGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω) (x : Fin d → ℝ)
    (hx : x = μ ∨ x = -μ) (ℓ : Fin (k + 2)) :
    let θ_0 := simMultiBareInit σ_1 σ_hid σ_out ω
    vecNormSq (fun i => simMultiZTrace W.σ z_2 θ_0 x ℓ i - z_2) ≤
      (m : ℝ) * (initLayerRMS W σ_1 σ_hid R_mu ℓ.val) ^ 2 := by
  intro θ_0
  have hnorm : ∀ r : Fin (k + 2),
      vecNorm (fun i => simMultiZTrace W.σ z_2 θ_0 x r i - z_2) ≤
        Real.sqrt (m : ℝ) * initLayerRMS W σ_1 σ_hid R_mu r.val := fun r => by
    induction r using Fin.induction with
    | zero =>
      have hsq : vecNormSq (fun i => simMultiZTrace W.σ z_2 θ_0 x 0 i - z_2) ≤
          (m : ℝ) * (σ_1 * R_mu) ^ 2 := by
        rw [simMultiZTrace_zero]; simp_rw [add_sub_cancel_right]
        have hW1 : vecNormSq (θ_0.W₁ *ᵥ x) ≤ (m : ℝ) * (σ_1 * R_mu) ^ 2 := by
          rcases hx with rfl | rfl
          · exact hω.2.1.trans_eq (by ring)
          · rw [Matrix.mulVec_neg, show vecNormSq (-(θ_0.W₁ *ᵥ μ)) = vecNormSq (θ_0.W₁ *ᵥ μ) by
              unfold vecNormSq; simp]; exact hω.2.1.trans_eq (by ring)
        exact (vecNormSq_meanZeroProj_le _).trans hW1
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (mul_nonneg hσ_1 hR_mu)] at hrt
      simpa [initLayerRMS, vecNorm] using hrt
    | succ j ih =>
      have hstep : vecNorm (fun i => simMultiZTrace W.σ z_2 θ_0 x j.succ i - z_2) ≤
          4 * σ_hid * W.L_σ * vecNorm (fun i => simMultiZTrace W.σ z_2 θ_0 x j.castSucc i - z_2) := by
        rw [simMultiZTrace_succ]; simp_rw [add_sub_cancel_right]
        calc vecNorm (meanZeroProj (θ_0.W_hid j *ᵥ simMultiHTrace W.σ z_2 θ_0 x j.castSucc))
            ≤ vecNorm (θ_0.W_hid j *ᵥ simMultiHTrace W.σ z_2 θ_0 x j.castSucc) := vecNorm_meanZeroProj_le _
          _ ≤ 4 * σ_hid * vecNorm (simMultiHTrace W.σ z_2 θ_0 x j.castSucc) := (hω.1 j).1 _
          _ ≤ 4 * σ_hid * (W.L_σ * vecNorm (fun i => simMultiZTrace W.σ z_2 θ_0 x j.castSucc i - z_2)) :=
              mul_le_mul_of_nonneg_left (simMultiHTrace_norm_le W z_2 θ_0 x j.castSucc) (by positivity)
          _ = 4 * σ_hid * W.L_σ * vecNorm (fun i => simMultiZTrace W.σ z_2 θ_0 x j.castSucc i - z_2) := by ring
      exact (hstep.trans (mul_le_mul_of_nonneg_left ih (by have := W.hL_pos; positivity))).trans_eq
        (by simp [initLayerRMS, pow_succ]; ring)
  rw [← sq_vecNorm]
  exact (pow_le_pow_left₀ (vecNorm_nonneg _) (hnorm ℓ) 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)])

private lemma multihop_secant_pert_norm_le (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    {k m d : ℕ} (μ : Fin d → ℝ) {R_mu σ_1 σ_hid σ_out ρ_out B : ℝ}
    (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1) (hB : 0 ≤ B)
    {ω : BareRandomEnsemble k m d 1} (hω : multihopGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω)
    (ℓ : Fin (k + 2)) (z : Fin m → ℝ) (hz : vecNormSq (fun i => z i - z_2) ≤ (m : ℝ) * B ^ 2) :
    let v := multihopPullbackVec σ_hid σ_out ω 0 ℓ
    let s_0 := symSecant W.σ W.h z_2
    vecNorm (meanZeroProj (fun i => (symSecant W.σ W.h (z i) - s_0) * v i)) ≤
      ((W.L_σ / W.h) * (B / Real.sqrt ρ_out) + W.L_σ * Real.sqrt (66 * subsetEntropy ρ_out)) *
        vecNorm v := by
  classical
  intro v s_0
  have hL : 0 < W.L_σ := W.hL_pos; have hh : 0 < W.h := W.hh_pos
  have hsrρ : 0 < Real.sqrt ρ_out := Real.sqrt_pos.mpr hρ0
  by_cases hB0 : B = 0
  · subst hB0
    have hzeq : ∀ i : Fin m, z i = z_2 := fun i => by
      have h0 : vecNormSq (fun j => z j - z_2) = 0 :=
        le_antisymm (by simpa using hz) (vecNormSq_nonneg _)
      have hi : (z i - z_2) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0 i (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.mp hi]
    have hzero : (fun i => (symSecant W.σ W.h (z i) - s_0) * v i) = 0 := by
      ext i; simp [hzeq i, s_0]
    rw [hzero, meanZeroProj_zero, show vecNorm (0 : Fin m → ℝ) = 0 by simp [vecNorm, vecNormSq]]
    exact mul_nonneg (by positivity) (vecNorm_nonneg v)
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    set r_cut : ℝ := B / Real.sqrt ρ_out
    have hrcut : 0 < r_cut := div_pos hBpos hsrρ
    let S_bad : Finset (Fin m) := Finset.univ.filter fun i : Fin m => r_cut < |z i - z_2|
    have hcard : (S_bad.card : ℝ) ≤ ρ_out * (m : ℝ) := by
      have hmul : (S_bad.card : ℝ) * r_cut ^ 2 ≤ (ρ_out * (m : ℝ)) * r_cut ^ 2 := by
        calc (S_bad.card : ℝ) * r_cut ^ 2 = ∑ _i ∈ S_bad, r_cut ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ S_bad, (z i - z_2) ^ 2 := Finset.sum_le_sum fun i hi =>
              (pow_le_pow_left₀ hrcut.le (Finset.mem_filter.mp hi).2.le 2).trans_eq (sq_abs _)
          _ ≤ vecNormSq (fun i => z i - z_2) := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
          _ ≤ (m : ℝ) * B ^ 2 := hz
          _ = (ρ_out * (m : ℝ)) * r_cut ^ 2 := by dsimp [r_cut]; rw [div_pow, Real.sq_sqrt hρ0.le]; field_simp [hρ0.ne']
      exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hrcut)
    have hbad_v : ∑ j ∈ S_bad, v j ^ 2 ≤ 66 * subsetEntropy ρ_out * vecNormSq v := by
      nlinarith [hω.2.2.2.2.2 ℓ S_bad hcard, (hω.2.2.2.1 ℓ).1, subsetEntropy_pos hρ0 hρ1]
    have hgood_term : ∑ j ∈ S_badᶜ, ((symSecant W.σ W.h (z j) - s_0) * v j) ^ 2 ≤
        ((W.L_σ / W.h) * r_cut) ^ 2 * vecNormSq v := by
      have hpt : ∀ j ∈ S_badᶜ, ((symSecant W.σ W.h (z j) - s_0) * v j) ^ 2 ≤
          ((W.L_σ / W.h) * r_cut) ^ 2 * v j ^ 2 := fun j hj => by
        have hnot : |z j - z_2| ≤ r_cut := not_lt.mp (by simpa [S_bad] using hj)
        have hl : |symSecant W.σ W.h (z j) - s_0| ≤ (W.L_σ / W.h) * r_cut :=
          ((W.symSecant_regularity z_2 (z j)).2).trans (mul_le_mul_of_nonneg_left hnot (by positivity))
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right
          ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hl 2)) (sq_nonneg _)
      exact (Finset.sum_le_sum hpt).trans ((Finset.mul_sum ..).symm.trans_le
        (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (sq_nonneg _)))
    have hbad_term : ∑ j ∈ S_bad, ((symSecant W.σ W.h (z j) - s_0) * v j) ^ 2 ≤
        (W.L_σ * Real.sqrt (66 * subsetEntropy ρ_out)) ^ 2 * vecNormSq v := by
      have hpt : ∀ j ∈ S_bad, ((symSecant W.σ W.h (z j) - s_0) * v j) ^ 2 ≤ W.L_σ ^ 2 * v j ^ 2 := fun j _ => by
        have h1 := (W.symSecant_regularity (z j) 0).1; have h2 := (W.symSecant_regularity z_2 0).1
        have habs : |symSecant W.σ W.h (z j) - s_0| ≤ W.L_σ := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right
          ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)) (sq_nonneg _)
      calc ∑ j ∈ S_bad, ((symSecant W.σ W.h (z j) - s_0) * v j) ^ 2
          ≤ W.L_σ ^ 2 * ∑ j ∈ S_bad, v j ^ 2 := (Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum ..).symm
        _ ≤ W.L_σ ^ 2 * (66 * subsetEntropy ρ_out * vecNormSq v) := mul_le_mul_of_nonneg_left hbad_v (sq_nonneg _)
        _ = (W.L_σ * Real.sqrt (66 * subsetEntropy ρ_out)) ^ 2 * vecNormSq v := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (subsetEntropy_pos hρ0 hρ1).le)]; ring
    have htot : vecNormSq (fun i => (symSecant W.σ W.h (z i) - s_0) * v i) ≤
        (((W.L_σ / W.h) * r_cut) ^ 2 + (W.L_σ * Real.sqrt (66 * subsetEntropy ρ_out)) ^ 2) * vecNormSq v := by
      unfold vecNormSq; rw [← Finset.sum_add_sum_compl S_bad, add_mul]
      exact (add_le_add hbad_term hgood_term).trans_eq (add_comm _ _)
    refine (vecNorm_meanZeroProj_le _).trans ((Real.sqrt_le_sqrt htot).trans ?_)
    rw [Real.sqrt_mul (by positivity)]
    have hsq_le : ((W.L_σ / W.h) * r_cut) ^ 2 + (W.L_σ * Real.sqrt (66 * subsetEntropy ρ_out)) ^ 2 ≤
        ((W.L_σ / W.h) * r_cut + W.L_σ * Real.sqrt (66 * subsetEntropy ρ_out)) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (W.L_σ / W.h) * r_cut by positivity,
        show (0 : ℝ) ≤ W.L_σ * Real.sqrt (66 * subsetEntropy ρ_out) by positivity]
    exact mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))) (vecNorm_nonneg v)

/-- **Deterministic `$t = 0$` Backward Discrete-Jet Alignment Across All `k + 2` Layers** (zero `ℓ_∞` cap). -/
theorem simMultiBareInit_delta_alignment (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (μ : Fin d → ℝ) {R_mu σ_1 σ_hid σ_out ρ_out ε_max : ℝ}
    (hR_mu : 0 ≤ R_mu) (hσ_1 : 0 ≤ σ_1) (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1) (hε_max : ∀ ℓ : Fin (k + 2),
      (W.L_σ / W.h) * (initLayerRMS W σ_1 σ_hid R_mu ℓ.val / Real.sqrt ρ_out) +
        W.L_σ * Real.sqrt (66 * subsetEntropy ρ_out) ≤ ε_max)
    {ω : BareRandomEnsemble k m d 1} (hω : multihopGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω)
    (x : Fin d → ℝ) (hx : x = μ ∨ x = -μ) :
    let θ_0 := simMultiBareInit σ_1 σ_hid σ_out ω
    let s_0 := symSecant W.σ W.h z_2
    let v := fun ℓ => multihopPullbackVec σ_hid σ_out ω 0 ℓ
    (∀ ℓ : Fin (k + 2),
      vecNorm (simMultiDeltaTrace W z_2 θ_0 x ℓ - s_0 ^ (k + 2 - ℓ.val) • v ℓ) ≤
        ((k + 1 - ℓ.val : ℕ) + 1 : ℝ) * (4 * W.L_σ) ^ (k + 1 - ℓ.val) * ε_max *
          Real.sqrt (3 / 2 : ℝ) * σ_hid ^ (k + 1 - ℓ.val) * σ_out) ∧
    (4 * ((k : ℝ) + 2) * (4 * W.L_σ) ^ (k + 1) * ε_max ≤ s_0 ^ (k + 2) →
      (1 / 2 : ℝ) * s_0 ^ (k + 2) * vecNormSq (v 0) ≤
        v 0 ⬝ᵥ simMultiDeltaTrace W z_2 θ_0 x 0) := by
  intro θ_0 s_0 v
  have hs0_bd := (W.symSecant_regularity z_2 0).1
  have hrms_nn : ∀ n : ℕ, 0 ≤ initLayerRMS W σ_1 σ_hid R_mu n := fun n => by
    unfold initLayerRMS; have := W.hL_pos; positivity
  have hε_nn : 0 ≤ ε_max := (by have := W.hL_pos; have := W.hh_pos; have := hrms_nn 0; positivity :
    0 ≤ (W.L_σ / W.h) * (initLayerRMS W σ_1 σ_hid R_mu 0 / Real.sqrt ρ_out) +
      W.L_σ * Real.sqrt (66 * subsetEntropy ρ_out)).trans (hε_max 0)
  have hvn_up : ∀ ℓ : Fin (k + 2), vecNorm (v ℓ) ≤ Real.sqrt (3 / 2 : ℝ) * σ_hid ^ (k + 1 - ℓ.val) * σ_out := fun ℓ => by
    have h1 := (hω.2.2.2.1 ℓ).2
    rw [show (3 / 2 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2 =
      (Real.sqrt (3 / 2 : ℝ) * σ_hid ^ (k + 1 - ℓ.val) * σ_out) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm 2]] at h1
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hrev : ∀ r : Fin (k + 2),
      vecNorm (simMultiDeltaTrace W z_2 θ_0 x r.rev - s_0 ^ (r.val + 1) • v r.rev) ≤
        ((r.val : ℝ) + 1) * (4 * W.L_σ) ^ r.val * ε_max * Real.sqrt (3 / 2 : ℝ) * σ_hid ^ r.val * σ_out := by
    intro r; induction r using Fin.induction with
    | zero =>
      rw [Fin.rev_zero, Fin.val_zero, zero_add, pow_one, pow_zero, pow_zero]
      have hdiff : simMultiDeltaTrace W z_2 θ_0 x (Fin.last (k + 1)) - s_0 • v (Fin.last (k + 1)) =
          meanZeroProj (fun i => (symSecant W.σ W.h (simMultiZTrace W.σ z_2 θ_0 x (Fin.last (k + 1)) i) - s_0) *
            v (Fin.last (k + 1)) i) := by
        have hvlast : meanZeroProj θ_0.w_out = v (Fin.last (k + 1)) :=
          (multihopPullbackVec_last σ_hid σ_out ω 0).symm
        have hs0v : s_0 • v (Fin.last (k + 1)) = meanZeroProj (fun i => s_0 * v (Fin.last (k + 1)) i) := by
          rw [show (fun i => s_0 * v (Fin.last (k + 1)) i) = s_0 • v (Fin.last (k + 1)) from rfl,
            meanZeroProj_smul, multihopPullbackVec_meanZero]
        rw [simMultiDeltaTrace_last, hvlast, hs0v, ← meanZeroProj_sub]
        exact congrArg meanZeroProj (funext fun i => by simp only [Pi.sub_apply]; ring)
      rw [hdiff]
      have hpert := (multihop_secant_pert_norm_le W z_2 μ hρ0 hρ1 (hrms_nn _) hω (Fin.last (k + 1)) _
        (simMultiBareInit_forward_rms_le W z_2 μ hR_mu hσ_1 hσ_hid hω x hx (Fin.last (k + 1)))).trans
        (mul_le_mul_of_nonneg_right (hε_max (Fin.last (k + 1))) (vecNorm_nonneg _))
      have hv0 := hvn_up (Fin.last (k + 1))
      simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one] at hv0
      exact (hpert.trans (mul_le_mul_of_nonneg_left hv0 hε_nn)).trans_eq (by ring)
    | succ q ih =>
      set j : Fin (k + 1) := q.rev
      have hj_eq : q.succ.rev = j.castSucc := Fin.rev_succ q
      rw [hj_eq]; rw [Fin.rev_castSucc q] at ih
      set δ_nxt := simMultiDeltaTrace W z_2 θ_0 x j.succ
      set e_nxt := δ_nxt - s_0 ^ (q.val + 1) • v j.succ
      have hpb : meanZeroProj ((θ_0.W_hid j)ᵀ *ᵥ δ_nxt) =
          s_0 ^ (q.val + 1) • v j.castSucc + meanZeroProj ((θ_0.W_hid j)ᵀ *ᵥ e_nxt) := by
        rw [show δ_nxt = s_0 ^ (q.val + 1) • v j.succ + e_nxt by dsimp [e_nxt]; abel,
          Matrix.mulVec_add, Matrix.mulVec_smul, meanZeroProj_add, meanZeroProj_smul]
        congr 2; exact (multihopPullbackVec_step σ_hid σ_out ω 0 j).symm
      have hsplit : simMultiDeltaTrace W z_2 θ_0 x j.castSucc - s_0 ^ (q.val + 2) • v j.castSucc =
          s_0 ^ (q.val + 1) • meanZeroProj (fun r =>
            (symSecant W.σ W.h (simMultiZTrace W.σ z_2 θ_0 x j.castSucc r) - s_0) * v j.castSucc r) +
          meanZeroProj (fun r => symSecant W.σ W.h (simMultiZTrace W.σ z_2 θ_0 x j.castSucc r) *
            meanZeroProj ((θ_0.W_hid j)ᵀ *ᵥ e_nxt) r) := by
        rw [simMultiDeltaTrace_castSucc, hpb,
          show s_0 ^ (q.val + 2) • v j.castSucc = meanZeroProj (fun r => s_0 * (s_0 ^ (q.val + 1) * v j.castSucc r)) by
            rw [show (fun r => s_0 * (s_0 ^ (q.val + 1) * v j.castSucc r)) = s_0 ^ (q.val + 2) • v j.castSucc by
              ext r; simp only [Pi.smul_apply, smul_eq_mul, pow_succ]; ring,
              meanZeroProj_smul, multihopPullbackVec_meanZero],
          ← meanZeroProj_smul, ← meanZeroProj_sub, ← meanZeroProj_add]
        exact congrArg meanZeroProj (funext fun r => by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
      have h1 : vecNorm (s_0 ^ (q.val + 1) • meanZeroProj (fun r =>
            (symSecant W.σ W.h (simMultiZTrace W.σ z_2 θ_0 x j.castSucc r) - s_0) * v j.castSucc r)) ≤
          (4 * W.L_σ) ^ (q.val + 1) * ε_max * Real.sqrt (3 / 2 : ℝ) * σ_hid ^ (q.val + 1) * σ_out := by
        rw [vecNorm_smul, abs_of_nonneg (pow_nonneg hs0_bd.1 _)]
        have hpert := (multihop_secant_pert_norm_le W z_2 μ hρ0 hρ1 (hrms_nn _) hω j.castSucc _
          (simMultiBareInit_forward_rms_le W z_2 μ hR_mu hσ_1 hσ_hid hω x hx j.castSucc)).trans
          (mul_le_mul_of_nonneg_right (hε_max j.castSucc) (vecNorm_nonneg _))
        have hvj : vecNorm (v j.castSucc) ≤ Real.sqrt (3 / 2 : ℝ) * σ_hid ^ (q.val + 1) * σ_out := by
          have hk : k + 1 - j.castSucc.val = q.val + 1 := by
            dsimp only [j]; rw [Fin.val_castSucc, Fin.val_rev]; omega
          have hu := hvn_up j.castSucc; rwa [hk] at hu
        have hs0_10 : s_0 ≤ 4 * W.L_σ := by linarith [W.hL_pos, hs0_bd.2]
        exact (mul_le_mul (pow_le_pow_left₀ hs0_bd.1 hs0_10 (q.val + 1))
          (hpert.trans (mul_le_mul_of_nonneg_left hvj hε_nn)) (vecNorm_nonneg _)
          (by have := W.hL_pos; positivity)).trans_eq (by ring)
      have h2 : vecNorm (meanZeroProj (fun r => symSecant W.σ W.h (simMultiZTrace W.σ z_2 θ_0 x j.castSucc r) *
            meanZeroProj ((θ_0.W_hid j)ᵀ *ᵥ e_nxt) r)) ≤ 4 * W.L_σ * σ_hid * vecNorm e_nxt := by
        have hsq : vecNormSq (fun r => symSecant W.σ W.h (simMultiZTrace W.σ z_2 θ_0 x j.castSucc r) *
            meanZeroProj ((θ_0.W_hid j)ᵀ *ᵥ e_nxt) r) ≤ W.L_σ ^ 2 * vecNormSq (meanZeroProj ((θ_0.W_hid j)ᵀ *ᵥ e_nxt)) := by
          unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
          have hb := (W.symSecant_regularity (simMultiZTrace W.σ z_2 θ_0 x j.castSucc r) 0).1
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1 hb.2 2) (sq_nonneg _)
        have hrt := (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq W.hL_pos.le])
        calc vecNorm _ ≤ W.L_σ * vecNorm (meanZeroProj ((θ_0.W_hid j)ᵀ *ᵥ e_nxt)) := (vecNorm_meanZeroProj_le _).trans hrt
          _ ≤ W.L_σ * (4 * σ_hid * vecNorm e_nxt) :=
              mul_le_mul_of_nonneg_left ((vecNorm_meanZeroProj_le _).trans ((hω.1 j).2 e_nxt)) W.hL_pos.le
          _ = 4 * W.L_σ * σ_hid * vecNorm e_nxt := by ring
      rw [Fin.val_succ, show q.val + 1 + 1 = q.val + 2 by omega, hsplit]
      refine ((vecNorm_add_le _ _).trans (add_le_add h1
        (h2.trans (mul_le_mul_of_nonneg_left ih (by have := W.hL_pos; positivity))))).trans_eq ?_
      rw [Fin.val_castSucc]; push_cast; rw [pow_succ (4 * W.L_σ), pow_succ σ_hid]; ring
  have hall : ∀ ℓ : Fin (k + 2),
      vecNorm (simMultiDeltaTrace W z_2 θ_0 x ℓ - s_0 ^ (k + 2 - ℓ.val) • v ℓ) ≤
        ((k + 1 - ℓ.val : ℕ) + 1 : ℝ) * (4 * W.L_σ) ^ (k + 1 - ℓ.val) * ε_max *
          Real.sqrt (3 / 2 : ℝ) * σ_hid ^ (k + 1 - ℓ.val) * σ_out := fun ℓ => by
    have h := hrev ℓ.rev
    rw [Fin.rev_rev, Fin.val_rev, show k + 2 - (ℓ.val + 1) = k + 1 - ℓ.val by omega,
      show k + 1 - ℓ.val + 1 = k + 2 - ℓ.val by omega] at h
    exact h
  refine ⟨hall, fun hdom => ?_⟩
  have h0 := hall 0; simp only [Fin.val_zero, Nat.sub_zero] at h0
  have hv0_lo : Real.sqrt (1 / 2 : ℝ) * σ_hid ^ (k + 1) * σ_out ≤ vecNorm (v 0) := by
    have hl := (hω.2.2.2.1 0).1; simp only [Fin.val_zero, Nat.sub_zero] at hl
    rw [show (1 / 2 : ℝ) * σ_hid ^ (2 * (k + 1)) * σ_out ^ 2 =
      (Real.sqrt (1 / 2 : ℝ) * σ_hid ^ (k + 1) * σ_out) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm 2]] at hl
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hl)
  have hsr3 : Real.sqrt (3 / 2 : ℝ) ≤ 2 * Real.sqrt (1 / 2 : ℝ) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have herr_le : vecNorm (simMultiDeltaTrace W z_2 θ_0 x 0 - s_0 ^ (k + 2) • v 0) ≤
      (1 / 2 : ℝ) * s_0 ^ (k + 2) * vecNorm (v 0) := by
    have hscale : Real.sqrt (3 / 2 : ℝ) * σ_hid ^ (k + 1) * σ_out ≤ 2 * vecNorm (v 0) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsr3 (pow_nonneg hσ_hid.le (k + 1))) hσ_out.le
      linarith
    have hcast : (((k + 1 : ℕ) + 1 : ℝ)) = (k : ℝ) + 2 := by push_cast; ring
    have hstep_sc : ((k + 1 : ℕ) + 1 : ℝ) * (4 * W.L_σ) ^ (k + 1) * ε_max *
        Real.sqrt (3 / 2 : ℝ) * σ_hid ^ (k + 1) * σ_out ≤
        ((k + 1 : ℕ) + 1 : ℝ) * (4 * W.L_σ) ^ (k + 1) * ε_max * (2 * vecNorm (v 0)) := by
      rw [mul_assoc (((k + 1 : ℕ) + 1 : ℝ) * (4 * W.L_σ) ^ (k + 1) * ε_max),
        mul_assoc (((k + 1 : ℕ) + 1 : ℝ) * (4 * W.L_σ) ^ (k + 1) * ε_max)]
      exact mul_le_mul_of_nonneg_left hscale (by have := W.hL_pos; positivity)
    exact (h0.trans hstep_sc).trans (by rw [hcast]; nlinarith [vecNorm_nonneg (v 0)])
  have hcs := (abs_le.mp (abs_dot_le_vecNorm_mul (v 0) (simMultiDeltaTrace W z_2 θ_0 x 0 - s_0 ^ (k + 2) • v 0))).1
  have hdot_sub : v 0 ⬝ᵥ (simMultiDeltaTrace W z_2 θ_0 x 0 - s_0 ^ (k + 2) • v 0) =
      v 0 ⬝ᵥ simMultiDeltaTrace W z_2 θ_0 x 0 - s_0 ^ (k + 2) * vecNormSq (v 0) := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul,
      show v 0 ⬝ᵥ v 0 = vecNormSq (v 0) by unfold dotProduct vecNormSq; simp [sq]]
  have hprod : vecNorm (v 0) * vecNorm (simMultiDeltaTrace W z_2 θ_0 x 0 - s_0 ^ (k + 2) • v 0) ≤
      (1 / 2 : ℝ) * s_0 ^ (k + 2) * vecNormSq (v 0) :=
    (mul_le_mul_of_nonneg_left herr_le (vecNorm_nonneg (v 0))).trans_eq
      (by rw [← mul_assoc, mul_comm (vecNorm (v 0)), mul_assoc, ← sq, sq_vecNorm])
  linarith

/-- Full `$t = 0$` multi-hop wavelet spatial ignition event on `BareRandomEnsemble k m d 1`. -/
def MultihopWaveletIgnitionProp (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) {k m d : ℕ} (μ : Fin d → ℝ)
    (R_mu σ_1 σ_hid σ_out ρ_out Z_0 : ℝ) (C_mat : Fin (k + 2) → Matrix (Fin m) (Fin 1) ℝ)
    (ω : BareRandomEnsemble k m d 1) : Prop :=
  let z_2 := m2ActiveCenter W hz_star
  let θ_0 := simMultiBareInit σ_1 σ_hid σ_out ω
  let v := fun ℓ => multihopPullbackVec σ_hid σ_out ω 0 ℓ
  let s_0 := symSecant W.σ W.h z_2
  multihopGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω ∧
  (∀ ℓ : Fin (k + 2),
    (1 / 2 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2 ≤
      (gram (multihopDualFrame σ_hid σ_out ω ℓ)).det) ∧
  (1 / (3 * σ_hid ^ 2)) ^ (k + 1) * (gram (multihopDualFrame σ_hid σ_out ω 0)).det ≤
    (gram (multihopDualFrame σ_hid σ_out ω (Fin.last (k + 1)))).det ∧
  (∀ H_perp_0 : Matrix (Fin m) (Fin 1) ℝ,
    pairing (multihopDualFrame σ_hid σ_out ω 0) H_perp_0 = 0 →
    pairing (multihopDualFrame σ_hid σ_out ω (Fin.last (k + 1)))
      (multihopCarrierChain σ_hid ω * H_perp_0) = 0) ∧
  (∀ ℓ : Fin (k + 2), WaveletActiveCoreTailProp W hz_star
    (simMultiZTrace W.σ z_2 θ_0 μ ℓ) (simMultiZTrace W.σ z_2 θ_0 (-μ) ℓ)
    (multihopDualFrame σ_hid σ_out ω ℓ) (C_mat ℓ)
    (initLayerRMS W σ_1 σ_hid R_mu ℓ.val) ρ_out Z_0) ∧
  ((1 / 2 : ℝ) * s_0 ^ (k + 2) * vecNormSq (v 0) ≤ v 0 ⬝ᵥ simMultiDeltaTrace W z_2 θ_0 μ 0 ∧
    (1 / 2 : ℝ) * s_0 ^ (k + 2) * vecNormSq (v 0) ≤ v 0 ⬝ᵥ simMultiDeltaTrace W z_2 θ_0 (-μ) 0)

/-- Deterministic lift from `multihopGoodEvent` to `MultihopWaveletIgnitionProp`. -/
theorem multihopGoodEvent_imp_ignition (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) {k m d : ℕ} (hm : 0 < m) (μ : Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out Z_0 ε_max : ℝ}
    (hR_mu : 0 ≤ R_mu) (hσ_1 : 0 ≤ σ_1) (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1) (hZ0 : 0 < Z_0) (hZ_tail : W.Z_tail ≤ Z_0)
    (C_mat : Fin (k + 2) → Matrix (Fin m) (Fin 1) ℝ) (hC : ∀ ℓ j b, |C_mat ℓ j b| ≤ 1)
    (hρ_rms : ∀ ℓ : Fin (k + 2),
      2 * (initLayerRMS W σ_1 σ_hid R_mu ℓ.val / (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ))) ^ 2 ≤ ρ_out)
    (hε_max : ∀ ℓ : Fin (k + 2),
      (W.L_σ / W.h) * (initLayerRMS W σ_1 σ_hid R_mu ℓ.val / Real.sqrt ρ_out) +
        W.L_σ * Real.sqrt (66 * subsetEntropy ρ_out) ≤ ε_max)
    (hdom : 4 * ((k : ℝ) + 2) * (4 * W.L_σ) ^ (k + 1) * ε_max ≤
      (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)) ^ (k + 2))
    {ω : BareRandomEnsemble k m d 1}
    (hω : multihopGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω) :
    MultihopWaveletIgnitionProp W hz_star μ R_mu σ_1 σ_hid σ_out ρ_out Z_0 C_mat ω := by
  set z_2 := m2ActiveCenter W hz_star
  obtain ⟨_, hw_pos, _, _, _, hs0_ge, _⟩ := Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble.m2ActiveCenter_spec W hz_star
  have hdom_sec : 4 * ((k : ℝ) + 2) * (4 * W.L_σ) ^ (k + 1) * ε_max ≤ (symSecant W.σ W.h z_2) ^ (k + 2) :=
    hdom.trans (pow_le_pow_left₀ hw_pos.le hs0_ge (k + 2))
  let Fc := multihopSpatialIgnitionCocycle hm μ hσ_hid hσ_out hω
  have hdet_grow := Fc.det_coh_growth
  rw [show (∏ _ℓ ∈ Finset.range (k + 1), (1 / (3 * σ_hid ^ 2))) ^ 1 =
      (1 / (3 * σ_hid ^ 2)) ^ (k + 1) by simp] at hdet_grow
  have hdet_ℓ : ∀ ℓ : Fin (k + 2),
      (1 / 2 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2 ≤
        (gram (multihopDualFrame σ_hid σ_out ω ℓ)).det := fun ℓ => by
    rw [Matrix.det_fin_one]
    have hg := multihopSpatial_gram_entry hm μ hσ_hid hσ_out hω ℓ.isLt
    simp only [multihopSpatialState, ℓ.isLt, ↓reduceDIte] at hg
    rw [hg]; exact (hω.2.2.2.1 ℓ).1
  exact ⟨hω, hdet_ℓ, by simpa [multihopSpatialState, Fin.last] using hdet_grow,
    fun H_perp_0 hp => multihop_carrier_annihilation σ_hid σ_out ω H_perp_0 hp,
    fun ℓ => OrderKJetMotherWavelet.wavelet_active_core_and_tail_layer W hz_star _ _ _ (C_mat ℓ)
      (by have := W.hL_pos; unfold initLayerRMS; positivity) hZ0 hZ_tail (hC ℓ)
      (simMultiBareInit_forward_rms_le W z_2 μ hR_mu hσ_1 hσ_hid hω μ (Or.inl rfl) ℓ)
      (simMultiBareInit_forward_rms_le W z_2 μ hR_mu hσ_1 hσ_hid hω (-μ) (Or.inr rfl) ℓ)
      (hρ_rms ℓ),
    (simMultiBareInit_delta_alignment W z_2 μ hR_mu hσ_1 hσ_hid hσ_out hρ0 hρ1 hε_max hω μ (Or.inl rfl)).2 hdom_sec,
    (simMultiBareInit_delta_alignment W z_2 μ hR_mu hσ_1 hσ_hid hσ_out hρ0 hρ1 hε_max hω (-μ) (Or.inr rfl)).2 hdom_sec⟩

/-- **High-Probability Arbitrary-Depth `$t = 0$` Wavelet Spatial Ignition Theorem**:
at linear-in-`(k + 1)`, `ε_goal`-free width `m ≥ multihopCriticalWidth k ρ_out δ`, bare random
initialization `simMultiBareInit` satisfies `MultihopWaveletIgnitionProp` with probability `≥ 1 - δ`. -/
theorem multihop_wavelet_spatial_ignition_prob (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) {k m d : ℕ} (hd : 0 < d) (μ : Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out δ Z_0 ε_max : ℝ}
    (hR_mu : 0 ≤ R_mu) (hσ_1 : 0 ≤ σ_1) (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hZ0 : 0 < Z_0) (hZ_tail : W.Z_tail ≤ Z_0) (hμ : vecNormSq μ ≤ R_mu ^ 2)
    (hm_crit : multihopCriticalWidth k ρ_out δ ≤ m)
    (C_mat : Fin (k + 2) → Matrix (Fin m) (Fin 1) ℝ) (hC : ∀ ℓ j b, |C_mat ℓ j b| ≤ 1)
    (hρ_rms : ∀ ℓ : Fin (k + 2),
      2 * (initLayerRMS W σ_1 σ_hid R_mu ℓ.val / (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ))) ^ 2 ≤ ρ_out)
    (hε_max : ∀ ℓ : Fin (k + 2),
      (W.L_σ / W.h) * (initLayerRMS W σ_1 σ_hid R_mu ℓ.val / Real.sqrt ρ_out) +
        W.L_σ * Real.sqrt (66 * subsetEntropy ρ_out) ≤ ε_max)
    (hdom : 4 * ((k : ℝ) + 2) * (4 * W.L_σ) ^ (k + 1) * ε_max ≤
      (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)) ^ (k + 2)) :
    1 - δ ≤ unifProb (fun ω : BareRandomEnsemble k m d 1 =>
      MultihopWaveletIgnitionProp W hz_star μ R_mu σ_1 σ_hid σ_out ρ_out Z_0 C_mat ω) := by
  have hm : 0 < m := lt_of_lt_of_le (Nat.succ_pos _) hm_crit
  exact (multihopGoodEvent_prob hd μ hR_mu hσ_1 hσ_hid hσ_out hρ0 hρ1 hδ0 hδ1 hμ hm_crit).trans
    (unifProb_mono fun _ hω => multihopGoodEvent_imp_ignition W hz_star hm μ hR_mu hσ_1 hσ_hid hσ_out
      hρ0 hρ1 hZ0 hZ_tail C_mat hC hρ_rms hε_max hdom hω)

end
end Paper.Library.CoherentFitting.SpacetimeClosure.MultihopWaveletIgnition
