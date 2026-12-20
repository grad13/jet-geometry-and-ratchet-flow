module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
public import Paper.Library.CoherentFitting.SpacetimeClosure.TemporalRatchetChain
public import Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle

/-! # `SpacetimeDualCoupling` — Space × Time Dual Coupling (`Pure-(M2)`)
Algebraic dual coupling from `H_coh` to `simMultiCESGDStep` weight shear and `RatchetFlowCocycle.comp`. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.SpacetimeDualCoupling
open Matrix Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (gram pairing quadForm)
open Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle (RatchetState RatchetFlowCocycle)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration (meanZeroProj)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.TemporalRatchetBridge
  (simTemporalRatchetState simTemporalRatchetState_det simTemporalRatchetCocycle)
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
open Paper.Library.CoherentFitting.SpacetimeClosure.TemporalRatchetChain
noncomputable section
set_option autoImplicit false

private lemma dot_self_eq_vecNormSq {m : ℕ} (v : Fin m → ℝ) : v ⬝ᵥ v = vecNormSq v := by
  unfold dotProduct vecNormSq; exact Finset.sum_congr rfl fun i _ => (sq (v i)).symm

private lemma ratState_gram00_pos {m : ℕ} (S : RatchetState m 1) : 0 < gram S.H_coh 0 0 := by
  simpa [dotProduct, Matrix.mulVec] using
    S.coh_posDef.dotProduct_mulVec_pos (x := fun _ => (1 : ℝ)) fun h => one_ne_zero (congrFun h 0)

private def rank1SpatialStepCocycle {m₁ m : ℕ} (S_in : RatchetState m₁ 1) (v_next y : Fin m → ℝ)
    (B β : ℝ) (hv : 0 < vecNormSq v_next) (hy : v_next ⬝ᵥ y ≠ 0) (hB0 : 0 ≤ B)
    (hperp : vecNormSq (rank1PerpResid v_next y) ≤ B) (W_0 : Matrix (Fin m) (Fin m₁) ℝ)
    (hpull : S_in.V = W_0ᵀ * Matrix.of fun i _ => v_next i) (hβ : 0 ≤ β)
    (hB_le : B ≤ β * S_in.norm_perp) : RatchetFlowCocycle S_in
      (simTemporalRatchetState v_next y B hv hy hB0 hperp)
      (((v_next ⬝ᵥ y) ^ 2 / vecNormSq v_next) / gram S_in.H_coh 0 0) β :=
  let G := gram S_in.H_coh 0 0; let ρ := ((v_next ⬝ᵥ y) ^ 2 / vecNormSq v_next) / G
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => Real.sqrt ρ
  have hG := ratState_gram00_pos S_in; have hρ : 0 < ρ := div_pos (div_pos (sq_pos_of_ne_zero hy) hv) hG
  have hA : A * gram S_in.H_coh * Aᵀ = Matrix.of fun _ _ => ρ * G := by
    ext a b; fin_cases a; fin_cases b
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one]
    rw [mul_right_comm _ _ (Real.sqrt ρ), ← sq, Real.sq_sqrt hρ.le]
  RatchetFlowCocycle.reparam (by ring) rfl (RatchetFlowCocycle.ofGramStepTo S_in _ W_0 A 0 (ρ - 1) 0 β
    hpull (by rw [hA, add_zero]; ext a b; fin_cases a; fin_cases b
              have hdet := simTemporalRatchetState_det v_next y B hv hy hB0 hperp
              rw [Matrix.det_fin_one] at hdet; change gram _ 0 0 = _; rw [hdet]
              simp only [Matrix.of_apply]; dsimp [ρ, G]; rw [div_mul_cancel₀ _ hG.ne'])
    (fun u => by rw [hA]; simp [quadForm, dotProduct, Matrix.mulVec]; exact le_of_eq (by ring))
    (fun u => by simp [quadForm]) (by linarith) hβ hB_le)

/-! ## Section 1 — Exact 1-Step Spatial-Mean → Temporal-Shear Decomposition -/
section TraceOps
variable (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ} (θ : SimMultiParam k m d) (μ : Fin d → ℝ)
/-- Odd spatial contrast `(1/2) (h̃_ℓ(μ) - h̃_ℓ(-μ))`. -/
def simMultiHContrast (ℓ : Fin (k + 2)) : Fin m → ℝ :=
  (1 / 2 : ℝ) • (simMultiHTrace W.σ z_2 θ μ ℓ - simMultiHTrace W.σ z_2 θ (-μ) ℓ)
/-- Even spatial common mode `(1/2) (h̃_ℓ(μ) + h̃_ℓ(-μ))`. -/
def simMultiHCommon (ℓ : Fin (k + 2)) : Fin m → ℝ :=
  (1 / 2 : ℝ) • (simMultiHTrace W.σ z_2 θ μ ℓ + simMultiHTrace W.σ z_2 θ (-μ) ℓ)
/-- Coherent dual-gradient sum `q_+ δ_+ + q_- δ_-` at `ℓ.succ`. -/
abbrev simMultiDSum (ℓ : Fin (k + 1)) : Fin m → ℝ :=
  simMultiQPos W z_2 μ θ • simMultiDeltaTrace W z_2 θ μ ℓ.succ +
    simMultiQNeg W z_2 μ θ • simMultiDeltaTrace W z_2 θ (-μ) ℓ.succ
/-- Dual-gradient difference `q_+ δ_+ - q_- δ_-` at `ℓ.succ`. -/
abbrev simMultiDDiff (ℓ : Fin (k + 1)) : Fin m → ℝ :=
  simMultiQPos W z_2 μ θ • simMultiDeltaTrace W z_2 θ μ ℓ.succ -
    simMultiQNeg W z_2 μ θ • simMultiDeltaTrace W z_2 θ (-μ) ℓ.succ
end TraceOps
section MultiCoupling
variable (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ} (μ : Fin d → ℝ)
  (η₁ : ℝ) (η_hid : Fin (k + 1) → ℝ) (η_out η_b : ℝ) (θ : SimMultiParam k m d) (ℓ : Fin (k + 1))

/-- **Exact 1-Step Spatial-Mean → Temporal-Shear Decomposition** across all `k` and `ℓ`. -/
theorem simMultiCESGDStep_Whid_contrast_common_split (v : Fin m → ℝ) :
    ((simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b θ).W_hid ℓ - θ.W_hid ℓ) *ᵥ v =
      (η_hid ℓ / 2) • ((simMultiHContrast W z_2 θ μ ℓ.castSucc ⬝ᵥ v) • simMultiDSum W z_2 θ μ ℓ +
         (simMultiHCommon W z_2 θ μ ℓ.castSucc ⬝ᵥ v) • simMultiDDiff W z_2 θ μ ℓ) := by
  ext i; rw [Matrix.sub_mulVec, Pi.sub_apply]
  dsimp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; rw [← Finset.sum_sub_distrib]
  simp_rw [show ∀ j : Fin m, (simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b θ).W_hid ℓ i j * v j -
      θ.W_hid ℓ i j * v j = (η_hid ℓ / 2) * (simMultiDSum W z_2 θ μ ℓ i *
      (simMultiHContrast W z_2 θ μ ℓ.castSucc j * v j) + simMultiDDiff W z_2 θ μ ℓ i *
      (simMultiHCommon W z_2 θ μ ℓ.castSucc j * v j)) from fun j => by
    dsimp [simMultiCESGDStep, simMultiDSum, simMultiDDiff, simMultiHContrast, simMultiHCommon]; ring,
    ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [simMultiDSum, simMultiDDiff, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Noise Annihilation Corollary**: orthogonal annihilation and `Δh = h_coh + h_perp` isolation. -/
theorem simMultiCESGDStep_orth_noise_annihilated :
    let step := simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b θ
    let Δh := simMultiHContrast W z_2 θ μ ℓ.castSucc; let h_bar := simMultiHCommon W z_2 θ μ ℓ.castSucc
    (∀ v_perp : Fin m → ℝ, Δh ⬝ᵥ v_perp = 0 →
      (Δh ⬝ᵥ v_perp) • simMultiDSum W z_2 θ μ ℓ = 0 ∧ (step.W_hid ℓ - θ.W_hid ℓ) *ᵥ v_perp =
        (η_hid ℓ / 2) • ((h_bar ⬝ᵥ v_perp) • simMultiDDiff W z_2 θ μ ℓ)) ∧
    (∀ v_perp : Fin m → ℝ, Δh ⬝ᵥ v_perp = 0 → h_bar ⬝ᵥ v_perp = 0 →
      (step.W_hid ℓ - θ.W_hid ℓ) *ᵥ v_perp = 0) ∧
    (∀ h_coh h_perp : Fin m → ℝ, Δh = h_coh + h_perp → h_coh ⬝ᵥ h_perp = 0 →
      (h_coh ⬝ᵥ h_perp) • simMultiDSum W z_2 θ μ ℓ = 0 ∧ Δh ⬝ᵥ h_coh = vecNormSq h_coh ∧
      (step.W_hid ℓ - θ.W_hid ℓ) *ᵥ h_coh = (η_hid ℓ / 2) • (vecNormSq h_coh •
        simMultiDSum W z_2 θ μ ℓ + (h_bar ⬝ᵥ h_coh) • simMultiDDiff W z_2 θ μ ℓ)) := by
  intro step Δh h_bar
  have hsplit := simMultiCESGDStep_Whid_contrast_common_split W z_2 μ η₁ η_hid η_out η_b θ ℓ
  refine ⟨fun v hΔ => ?_, fun v hΔ hb => ?_, fun h_coh h_perp hdec horth => ?_⟩
  · have hw := hsplit v; rw [hΔ, zero_smul, zero_add] at hw; exact ⟨by rw [hΔ, zero_smul], hw⟩
  · have hw := hsplit v; rw [hΔ, hb, zero_smul, zero_smul, add_zero, smul_zero] at hw; exact hw
  · have hdot : Δh ⬝ᵥ h_coh = vecNormSq h_coh := by
      rw [hdec, add_dotProduct, dotProduct_comm h_perp h_coh, horth, add_zero, dot_self_eq_vecNormSq]
    have hw := hsplit h_coh; rw [hdot] at hw; exact ⟨by rw [horth, zero_smul], hdot, hw⟩

/-! ## Section 2 — Exact 1-Step Spatial Dual-Pairing & Spatial-Gain Elevation -/
/-- **Exact 1-Step Spatial Dual-Pairing Identity** at hidden layer `ℓ : Fin (k + 1)`. -/
theorem simMultiCESGDStep_spatial_pairing_identity (v_next : Fin m → ℝ) :
    let Δh := simMultiHContrast W z_2 θ μ ℓ.castSucc
    v_next ⬝ᵥ ((simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b θ).W_hid ℓ *ᵥ Δh) -
      v_next ⬝ᵥ (θ.W_hid ℓ *ᵥ Δh) = (η_hid ℓ / 2) * ((v_next ⬝ᵥ simMultiDSum W z_2 θ μ ℓ) *
        vecNormSq Δh + (v_next ⬝ᵥ simMultiDDiff W z_2 θ μ ℓ) *
        (simMultiHCommon W z_2 θ μ ℓ.castSucc ⬝ᵥ Δh)) := by
  intro Δh
  rw [show v_next ⬝ᵥ ((simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b θ).W_hid ℓ *ᵥ Δh) -
        v_next ⬝ᵥ (θ.W_hid ℓ *ᵥ Δh) = v_next ⬝ᵥ (((simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b
          θ).W_hid ℓ - θ.W_hid ℓ) *ᵥ Δh) by rw [Matrix.sub_mulVec, dotProduct_sub],
      simMultiCESGDStep_Whid_contrast_common_split W z_2 μ η₁ η_hid η_out η_b θ ℓ Δh,
      dot_self_eq_vecNormSq, dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul]
  dsimp only [smul_eq_mul]; ring

/-- **1-Step Spatial Dual-Pairing Strict Elevation**: strictly increases `⟨v_next, W_hid ℓ Δh⟩`. -/
theorem simMultiCESGDStep_spatial_pairing_strict_elevation (v_next : Fin m → ℝ) (hη : 0 < η_hid ℓ)
    (hΔh : 0 < vecNormSq (simMultiHContrast W z_2 θ μ ℓ.castSucc))
    (h_sum_pos : 0 < v_next ⬝ᵥ simMultiDSum W z_2 θ μ ℓ)
    (h_dom : |(v_next ⬝ᵥ simMultiDDiff W z_2 θ μ ℓ) * (simMultiHCommon W z_2 θ μ ℓ.castSucc ⬝ᵥ
      simMultiHContrast W z_2 θ μ ℓ.castSucc)| ≤ (1 / 2 : ℝ) * ((v_next ⬝ᵥ simMultiDSum W z_2 θ μ ℓ) *
      vecNormSq (simMultiHContrast W z_2 θ μ ℓ.castSucc))) :
    let Δh := simMultiHContrast W z_2 θ μ ℓ.castSucc
    v_next ⬝ᵥ (θ.W_hid ℓ *ᵥ Δh) + (η_hid ℓ / 4) * ((v_next ⬝ᵥ simMultiDSum W z_2 θ μ ℓ) *
      vecNormSq Δh) ≤
      v_next ⬝ᵥ ((simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b θ).W_hid ℓ *ᵥ Δh) := by
  intro Δh; have _ := hΔh; have _ := h_sum_pos
  have hid := simMultiCESGDStep_spatial_pairing_identity W z_2 μ η₁ η_hid η_out η_b θ ℓ v_next
  nlinarith [(abs_le.mp h_dom).1]

/-- **1-Step Spatial-Gain Boost (`ρ_sp_old < ρ_sp_new`)**: lifts pairing elevation into strictly
elevated rank-1 `RatchetFlowCocycle` gains via `ofGramStepTo`, `simTemporalRatchetCocycle`, `comp`. -/
theorem simMultiCESGDStep_spatial_gain_boost {m₁ : ℕ} (v_next : Fin m → ℝ)
    (hv_pos : 0 < vecNormSq v_next) (S_in : RatchetState m₁ 1) (W_0 : Matrix (Fin m) (Fin m₁) ℝ)
    (hpull : S_in.V = W_0ᵀ * Matrix.of fun i _ => v_next i) (B_old B_new β_sp : ℝ)
    (hB_old0 : 0 ≤ B_old) (hB_new0 : 0 ≤ B_new) (hB_step : B_new ≤ B_old) (hβ_sp : 0 ≤ β_sp)
    (h_old_pos : 0 < v_next ⬝ᵥ (θ.W_hid ℓ *ᵥ simMultiHContrast W z_2 θ μ ℓ.castSucc))
    (hperp_old : vecNormSq (rank1PerpResid v_next
      (θ.W_hid ℓ *ᵥ simMultiHContrast W z_2 θ μ ℓ.castSucc)) ≤ B_old)
    (hperp_new : vecNormSq (rank1PerpResid v_next ((simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b θ).W_hid
      ℓ *ᵥ simMultiHContrast W z_2 θ μ ℓ.castSucc)) ≤ B_new) (hB_le : B_old ≤ β_sp * S_in.norm_perp)
    (hη : 0 < η_hid ℓ) (hΔh : 0 < vecNormSq (simMultiHContrast W z_2 θ μ ℓ.castSucc))
    (h_sum_pos : 0 < v_next ⬝ᵥ simMultiDSum W z_2 θ μ ℓ)
    (h_dom : |(v_next ⬝ᵥ simMultiDDiff W z_2 θ μ ℓ) * (simMultiHCommon W z_2 θ μ ℓ.castSucc ⬝ᵥ
        simMultiHContrast W z_2 θ μ ℓ.castSucc)| ≤ (1 / 2 : ℝ) *
      ((v_next ⬝ᵥ simMultiDSum W z_2 θ μ ℓ) * vecNormSq (simMultiHContrast W z_2 θ μ ℓ.castSucc))) :
    let Δh := simMultiHContrast W z_2 θ μ ℓ.castSucc; let y_old := θ.W_hid ℓ *ᵥ Δh
    let y_new := (simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b θ).W_hid ℓ *ᵥ Δh
    let ρ_sp_old := ((v_next ⬝ᵥ y_old) ^ 2 / vecNormSq v_next) / gram S_in.H_coh 0 0
    let ρ_step := (v_next ⬝ᵥ y_old + (η_hid ℓ / 4) * ((v_next ⬝ᵥ simMultiDSum W z_2 θ μ ℓ) *
      vecNormSq Δh)) ^ 2 / (v_next ⬝ᵥ y_old) ^ 2
    let S_old := simTemporalRatchetState v_next y_old B_old hv_pos h_old_pos.ne' hB_old0 hperp_old
    ∃ (h_new_ne : v_next ⬝ᵥ y_new ≠ 0),
      let S_new := simTemporalRatchetState v_next y_new B_new hv_pos h_new_ne hB_new0 hperp_new
      ∃ (F_old : RatchetFlowCocycle S_in S_old ρ_sp_old β_sp) (F_step : RatchetFlowCocycle S_old S_new ρ_step 1),
        F_old.W_0 = W_0 ∧ (F_old.comp F_step).W_0 = W_0 ∧ 0 < ρ_sp_old ∧ 1 < ρ_step ∧
        ρ_sp_old < ρ_sp_old * ρ_step ∧
        (ρ_sp_old * ρ_step) * (gram S_in.H_coh).det ≤ (gram S_new.H_coh).det := by
  intro Δh y_old y_new ρ_sp_old ρ_step S_old
  have hδ : 0 < (η_hid ℓ / 4) * ((v_next ⬝ᵥ simMultiDSum W z_2 θ μ ℓ) * vecNormSq Δh) :=
    mul_pos (div_pos hη (by norm_num)) (mul_pos h_sum_pos hΔh)
  have helev := simMultiCESGDStep_spatial_pairing_strict_elevation W z_2 μ η₁ η_hid η_out η_b θ ℓ
    v_next hη hΔh h_sum_pos h_dom
  have h_new_pos : 0 < v_next ⬝ᵥ y_new := lt_of_lt_of_le (add_pos h_old_pos hδ) helev
  have hρ_old := div_pos (div_pos (sq_pos_of_ne_zero h_old_pos.ne') hv_pos) (ratState_gram00_pos S_in)
  have hρ_step : 1 < ρ_step := (one_lt_div (sq_pos_of_ne_zero h_old_pos.ne')).mpr
    (pow_lt_pow_left₀ (n := 2) (by linarith) h_old_pos.le two_ne_zero)
  let F_old := rank1SpatialStepCocycle S_in v_next y_old B_old β_sp hv_pos h_old_pos.ne'
    hB_old0 hperp_old W_0 hpull hβ_sp hB_le
  let F_step := simTemporalRatchetCocycle v_next y_old y_new B_old B_new ρ_step hv_pos h_old_pos.ne'
    h_new_pos.ne' hB_old0 hB_new0 hperp_old hperp_new (by linarith) (by
      dsimp [ρ_step]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 h_old_pos.ne')]
      exact pow_le_pow_left₀ (add_pos h_old_pos hδ).le helev 2) hB_step
  refine ⟨h_new_pos.ne', F_old, F_step, rfl,
    (by dsimp [RatchetFlowCocycle.comp, F_step, simTemporalRatchetCocycle]; rw [Matrix.one_mul]; rfl),
    hρ_old, hρ_step, lt_mul_of_one_lt_right hρ_old hρ_step,
    by simpa [pow_one] using (F_old.comp F_step).det_coh_growth⟩
end MultiCoupling

/-! ## Section 3 — 2D Space × Time Plaquette Composition (`RatchetFlowCocycle.comp`) -/
section Plaquette
variable {m₀ m_L r : ℕ} {S_0_0 : RatchetState m₀ r} {S_L_0 S_L_τ : RatchetState m_L r}
  {ρ_sp β_sp ρ_tm β_tm : ℝ} (F_sp : RatchetFlowCocycle S_0_0 S_L_0 ρ_sp β_sp)
  (F_tm : RatchetFlowCocycle S_L_0 S_L_τ ρ_tm β_tm)
/-- **2D Space × Time Plaquette Composition**: `F_sp.comp F_tm` from `(0, 0) → (L, 0) → (L, τ)`. -/
def spacetimePlaquetteCocycle : RatchetFlowCocycle S_0_0 S_L_τ (ρ_sp * ρ_tm) (β_sp * β_tm) := F_sp.comp F_tm
/-- **2D Spacetime Plaquette Closure**: preserves `F_sp.W_0`, multiplies `(ρ_sp * ρ_tm)^r`,
contracts dispersion-to-volume ratios, and annihilates `S_0_0.H_perp`. -/
theorem spacetime_plaquette_closure (hW_tm : F_tm.W_0 = 1) :
    let F_2d := spacetimePlaquetteCocycle F_sp F_tm
    F_2d.W_0 = F_sp.W_0 ∧ (ρ_sp * ρ_tm) ^ r * (gram S_0_0.H_coh).det ≤ (gram S_L_τ.H_coh).det ∧
    S_L_τ.norm_perp / (gram S_L_τ.H_coh).det ≤
      ((β_sp * β_tm) / (ρ_sp * ρ_tm) ^ r) * (S_0_0.norm_perp / (gram S_0_0.H_coh).det) ∧
    frobSq S_L_τ.H_perp / (gram S_L_τ.H_coh).det ≤
      ((β_sp * β_tm) / (ρ_sp * ρ_tm) ^ r) * (S_0_0.norm_perp / (gram S_0_0.H_coh).det) ∧
    pairing S_L_τ.V (F_sp.W_0 * S_0_0.H_perp) = 0 := by
  intro F_2d; have hcl := F_sp.comp_closure F_tm; have hann := hcl.2.2.2; rw [hW_tm, Matrix.one_mul] at hann
  exact ⟨by dsimp [F_2d, spacetimePlaquetteCocycle, RatchetFlowCocycle.comp]; rw [hW_tm, Matrix.one_mul],
    hcl.1, hcl.2.1, hcl.2.2.1, hann⟩
end Plaquette

/-! ## Section 4 — Non-Vacuous Concrete Witness (`spacetime_dual_coupling_witness`) -/
lemma ratchetState_ext {m r : ℕ} {S₁ S₂ : RatchetState m r} (h1 : S₁.H_coh = S₂.H_coh)
    (h2 : S₁.H_perp = S₂.H_perp) (h3 : S₁.V = S₂.V) (h4 : S₁.norm_perp = S₂.norm_perp) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [RatchetState.mk.injEq]; exact ⟨h1, h2, h3, h4⟩
def witnessSpatial2X (L ℓ : ℕ) : Fin 2 → ℝ :=
  fun i => if i = 0 then (1 / 2 : ℝ) ^ (L - ℓ) else (2 : ℝ) ^ (L - ℓ)
lemma witnessSpatial2_dot (L ℓ : ℕ) :
    witnessTemporalU ⬝ᵥ witnessSpatial2X L ℓ = (1 / 2 : ℝ) ^ (L - ℓ) := by
  unfold dotProduct witnessTemporalU witnessSpatial2X; simp [Fin.sum_univ_two]
lemma witnessSpatial2_perp (L ℓ : ℕ) :
    vecNormSq (rank1PerpResid witnessTemporalU (witnessSpatial2X L ℓ)) = (4 : ℝ) ^ (L - ℓ) := by
  dsimp only [rank1PerpResid]; rw [witnessSpatial2_dot, witnessTemporalU_normSq, div_one]; unfold vecNormSq
  simp [Fin.sum_univ_two, witnessSpatial2X, witnessTemporalU, ← pow_mul, mul_comm (L - ℓ) 2]; rw [pow_mul]; norm_num
/-- Concrete width-`2` spatial `RatchetState` converging to `witnessTemporalState 0` at `ℓ = L`. -/
def witnessSpatial2State (L ℓ : ℕ) : RatchetState 2 1 :=
  simTemporalRatchetState witnessTemporalU (witnessSpatial2X L ℓ) ((4 : ℝ) ^ (L - ℓ))
    (witnessTemporalU_normSq ▸ zero_lt_one) (by rw [witnessSpatial2_dot]; positivity)
    (by positivity) (le_of_eq (witnessSpatial2_perp L ℓ))
/-- Concrete `L`-step spatial `RatchetFlowCocycle` bridging `witnessSpatial2State L 0` to `0`. -/
def witnessSpatial2Cocycle (L : ℕ) : RatchetFlowCocycle (witnessSpatial2State L 0)
    (witnessTemporalState 0) (∏ _ℓ ∈ Finset.range L, (4 : ℝ)) (∏ _ℓ ∈ Finset.range L, (1 / 4 : ℝ)) :=
  have hS : witnessSpatial2State L L = witnessTemporalState 0 := by
    have hx : witnessSpatial2X L L = witnessTemporalX 0 := by
      ext i; fin_cases i <;> simp [witnessSpatial2X, witnessTemporalX]
    refine ratchetState_ext ?_ ?_ rfl ?_ <;>
      simp [witnessSpatial2State, witnessTemporalState, simTemporalRatchetState, hx]
  have hsub : ∀ ℓ < L, L - ℓ = (L - (ℓ + 1)) + 1 := fun _ h => by omega
  hS ▸ temporalChainCocycle (witnessSpatial2State L) (fun _ => 4) (fun _ => 1 / 4) L (fun _ _ => rfl)
    (fun ℓ hℓ => (simTemporalRatchetCocycle witnessTemporalU (witnessSpatial2X L ℓ)
      (witnessSpatial2X L (ℓ + 1)) ((4 : ℝ) ^ (L - ℓ)) ((4 : ℝ) ^ (L - (ℓ + 1))) 4
      (witnessTemporalU_normSq ▸ zero_lt_one) (by rw [witnessSpatial2_dot]; positivity)
      (by rw [witnessSpatial2_dot]; positivity) (by positivity) (by positivity)
      (le_of_eq (witnessSpatial2_perp L ℓ)) (le_of_eq (witnessSpatial2_perp L (ℓ + 1))) (by norm_num)
      (by rw [witnessSpatial2_dot, witnessSpatial2_dot, hsub ℓ hℓ, pow_succ]; exact le_of_eq (by ring))
      (by rw [hsub ℓ hℓ, pow_succ]; exact le_mul_of_one_le_right (by positivity) (by norm_num))).coh_relLower)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) fun ℓ hℓ => by
      dsimp [witnessSpatial2State, simTemporalRatchetState]; rw [hsub ℓ hℓ, pow_succ]; exact le_of_eq (by ring)

/-- **Concrete Non-Vacuous Witness**: `L = 3, τ = 3` plaquette & `SimMultiParam` elevation ∀ `W`. -/
theorem spacetime_dual_coupling_witness :
    ((witnessSpatial2State 3 0).H_perp ≠ 0 ∧
      let F_2d := spacetimePlaquetteCocycle (witnessSpatial2Cocycle 3) (witnessTemporalCocycle 3)
      F_2d.W_0 = (witnessSpatial2Cocycle 3).W_0 ∧
      (64 : ℝ) * 64 * (gram (witnessSpatial2State 3 0).H_coh).det ≤ (gram (witnessTemporalState 3).H_coh).det ∧
      (witnessTemporalState 3).norm_perp / (gram (witnessTemporalState 3).H_coh).det ≤
        ((1 / 64 : ℝ) * (1 / 64) / (64 * 64)) *
          ((witnessSpatial2State 3 0).norm_perp / (gram (witnessSpatial2State 3 0).H_coh).det) ∧
      pairing (witnessTemporalState 3).V ((witnessSpatial2Cocycle 3).W_0 * (witnessSpatial2State 3 0).H_perp) = 0) ∧
    (∀ W : OrderKJetMotherWavelet,
      ∃ (z_2 : ℝ) (μ : Fin 1 → ℝ) (η_hid : Fin 1 → ℝ) (θ : SimMultiParam 0 2 1)
        (v_next : Fin 2 → ℝ), 0 < η_hid 0 ∧ 0 < vecNormSq (simMultiHContrast W z_2 θ μ 0) ∧
        0 < v_next ⬝ᵥ simMultiDSum W z_2 θ μ 0 ∧
        v_next ⬝ᵥ (θ.W_hid 0 *ᵥ simMultiHContrast W z_2 θ μ 0) + (η_hid 0 / 4) *
          ((v_next ⬝ᵥ simMultiDSum W z_2 θ μ 0) * vecNormSq (simMultiHContrast W z_2 θ μ 0)) ≤
          v_next ⬝ᵥ ((simMultiCESGDStep W z_2 μ 1 η_hid 1 1 θ).W_hid 0 *ᵥ simMultiHContrast W z_2 θ μ 0))
    := by
  refine ⟨?_, fun W => ?_⟩
  · have hH0 : (witnessSpatial2State 3 0).H_perp ≠ 0 := fun h0 => by
      have he := congrFun (congrFun h0 ⟨1, by omega⟩) 0
      simp [witnessSpatial2State, simTemporalRatchetState, witnessSpatial2X, witnessTemporalU] at he
    have hcl := spacetime_plaquette_closure (witnessSpatial2Cocycle 3) (witnessTemporalCocycle 3)
      (temporalChainCocycle_W0 _ _ _ _ _ _ _ _ _)
    have hdet := hcl.2.1; have hdisp := hcl.2.2.1
    rw [show (∏ _ ∈ Finset.range 3, (4 : ℝ)) = 64 by norm_num, pow_one] at hdet hdisp
    rw [show (∏ _ ∈ Finset.range 3, (1 / 4 : ℝ)) = 1 / 64 by norm_num] at hdisp
    exact ⟨hH0, hcl.1, hdet, hdisp, hcl.2.2.2.2⟩
  · have hz_star := Classical.choose_spec W.hS_active_nonempty; let z_2 := m2ActiveCenter W hz_star
    obtain ⟨hΔ_pos, hw_pos, _, _, hgap, hsec, _⟩ := m2ActiveCenter_spec W hz_star
    let μ : Fin 1 → ℝ := fun _ => 1; let v_next : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
    let θ : SimMultiParam 0 2 1 :=
      { W₁ := Matrix.of fun i _ => if i = 0 then W.h else -W.h, W_hid := 0, w_out := v_next, b_out := 0 }
    let δ_σ := (W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) / 2; have hδ_pos : 0 < δ_σ := lt_of_lt_of_le hΔ_pos hgap
    have hh0 : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ i : Fin 2, simMultiHTrace W.σ z_2 θ (fun _ => s) 0 i =
        if i = 0 then s * δ_σ else -(s * δ_σ) := fun s hs i => by
      unfold simMultiHTrace; simp_rw [simMultiZTrace_zero]
      rcases hs with rfl | rfl <;> fin_cases i <;>
        simp [θ, Matrix.mulVec, dotProduct, meanZeroProj, Fin.sum_univ_two, δ_σ] <;> ring
    have hp0 : ∀ i, simMultiHTrace W.σ z_2 θ μ 0 i = if i = 0 then 1 * δ_σ else -(1 * δ_σ) :=
      hh0 1 (Or.inl rfl)
    have hm0 : ∀ i, simMultiHTrace W.σ z_2 θ (-μ) 0 i = if i = 0 then -1 * δ_σ else -(-1 * δ_σ) :=
      hh0 (-1) (Or.inr rfl)
    have hΔh_sq : 0 < vecNormSq (simMultiHContrast W z_2 θ μ 0) := by
      unfold vecNormSq; rw [Fin.sum_univ_two]
      simp only [simMultiHContrast, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hp0, hm0]; norm_num; positivity
    have hδ_pos_dot : ∀ x : Fin 1 → ℝ,
        0 < v_next ⬝ᵥ simMultiDeltaTrace W z_2 θ x (0 : Fin 1).succ := fun x => by
      have hz1 : ∀ i : Fin 2, simMultiZTrace W.σ z_2 θ x (Fin.last 1) i = z_2 := fun i => by
        change simMultiZTrace W.σ z_2 θ x (0 : Fin 1).succ i = z_2; rw [simMultiZTrace_succ]; simp [θ, meanZeroProj]
      rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, simMultiDeltaTrace_last]; simp_rw [hz1]
      rw [show v_next ⬝ᵥ meanZeroProj (fun i : Fin 2 => symSecant W.σ W.h z_2 * meanZeroProj θ.w_out i) =
        2 * symSecant W.σ W.h z_2 by simp [dotProduct, θ, v_next, meanZeroProj, Fin.sum_univ_two]; ring]
      linarith [hw_pos, hsec]
    have hsum_pos : 0 < v_next ⬝ᵥ simMultiDSum W z_2 θ μ 0 := by
      have hq := simMultiQ_bounds W z_2 μ θ; rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
      dsimp only [smul_eq_mul]; exact add_pos (mul_pos hq.1.1 (hδ_pos_dot μ)) (mul_pos hq.2.1 (hδ_pos_dot (-μ)))
    have hb0 : simMultiHCommon W z_2 θ μ 0 ⬝ᵥ simMultiHContrast W z_2 θ μ 0 = 0 := by
      unfold dotProduct; rw [Fin.sum_univ_two]; simp [simMultiHCommon, hp0, hm0]
    exact ⟨z_2, μ, fun _ => 1, θ, v_next, zero_lt_one, hΔh_sq, hsum_pos, by
      simpa [Fin.castSucc_zero] using simMultiCESGDStep_spatial_pairing_strict_elevation W z_2 μ 1
        (fun _ => 1) 1 1 θ 0 v_next zero_lt_one (by simpa [Fin.castSucc_zero] using hΔh_sq)
        (by simpa using hsum_pos) (by simp only [Fin.castSucc_zero, hb0, mul_zero, abs_zero]; positivity)⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.SpacetimeDualCoupling
