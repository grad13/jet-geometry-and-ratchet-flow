module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
public import Paper.Library.CoherentFitting.SpacetimeClosure.TemporalRatchetChain
public import Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
public import Paper.Library.Common.SchurLDLTAlgebra

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.WaveletRatchetClosure` — Pure-`(M2)` Wavelet Ratchet Closure
Arbitrary-depth (`L = k + 2 ≥ 2`) pure-`(M2)` spatial & temporal `RatchetFlowCocycle` closure.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.WaveletRatchetClosure

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (binaryLogisticLoss)
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNorm_nonneg sq_vecNorm vecNorm_add_le)
open Paper.Library.CoherentFitting.PillarNecessity.WaveletAbsorbedRatchetClosure
  (waveletDual tailOutliers waveletOutlierPairing wavelet_tail_outlier_pairing_discharge)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration (meanZeroProj)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (quadForm RelLower gram pairing)
open Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle (RatchetState RatchetFlowCocycle)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.TemporalRatchetBridge (simTemporalRatchetState_det)
open Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
open Paper.Library.CoherentFitting.SpacetimeClosure.TemporalRatchetChain
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Pure-`(M2)` Active-Core + Tail-Silencing Layer Lemma (`∀ ℓ < L`) -/

/-- Layerwise `(M2)` active-core `symSecant` survival and wavelet tail-outlier silencing envelope. -/
def WaveletActiveCoreTailProp (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {m r_task : ℕ} (z_plus z_minus : Fin m → ℝ) (V_mat C_mat : Matrix (Fin m) (Fin r_task) ℝ)
    (B_z ρ_out Z_0 : ℝ) : Prop :=
  let z_2 := m2ActiveCenter W hz_star
  let w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
  let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
  let E_l2 := (B_z + |z_2|) ^ 2 * (m : ℝ)
  (1 - ρ_out) * (m : ℝ) ≤ ((Finset.univ.filter fun i : Fin m => |z_plus i - z_2| ≤ r_act ∧
    |z_minus i - z_2| ≤ r_act ∧ w_min ≤ symSecant W.σ W.h (z_plus i) ∧ w_min ≤ symSecant W.σ W.h (z_minus i)).card : ℝ) ∧
  (1 - ρ_out) * (m : ℝ) ≤ ((Finset.univ.filter fun i : Fin m =>
    w_min ≤ symSecant W.σ W.h (z_plus i) ∧ w_min ≤ symSecant W.σ W.h (z_minus i)).card : ℝ) ∧
  (∀ z : Fin m → ℝ, (z = z_plus ∨ z = z_minus) →
    let S_out := tailOutliers z Z_0; let F_tilde := pairing (waveletDual W V_mat z) C_mat
    let F_out := waveletOutlierPairing W V_mat C_mat z S_out
    ∑ j : Fin m, (z j) ^ 2 ≤ E_l2 ∧ (S_out.card : ℝ) ≤ E_l2 / Z_0 ^ 2 ∧
    frobSq F_out ≤ (r_task : ℝ) * (S_out.card : ℝ) * (W.φ_tail Z_0) ^ 2 * frobSq V_mat ∧
    frobSq F_out ≤ (r_task : ℝ) * (E_l2 / Z_0 ^ 2) * (W.φ_tail Z_0) ^ 2 * frobSq V_mat ∧
    (∀ {θ_out μ_F : ℝ}, 0 ≤ θ_out → θ_out ≤ 1 →
      (r_task : ℝ) * (S_out.card : ℝ) * (W.φ_tail Z_0) ^ 2 * frobSq V_mat ≤ θ_out ^ 2 * μ_F ^ 2 →
      (∀ u : Fin r_task → ℝ, μ_F ^ 2 * ∑ i, (u i) ^ 2 ≤ ∑ i, (F_tilde.mulVec u i) ^ 2) →
      (∀ u : Fin r_task → ℝ, ∑ i, (F_out.mulVec u i) ^ 2 ≤ θ_out ^ 2 * ∑ i, (F_tilde.mulVec u i) ^ 2) ∧
      (1 - θ_out) ^ r_task * |F_tilde.det| ≤ |(F_tilde - F_out).det|))

private lemma sum_sq_le_of_rms_center {m : ℕ} (z : Fin m → ℝ) (z_2 B_z : ℝ) (hBz : 0 ≤ B_z)
    (hz : vecNormSq (fun i : Fin m => z i - z_2) ≤ (m : ℝ) * B_z ^ 2) :
    ∑ j : Fin m, (z j) ^ 2 ≤ (B_z + |z_2|) ^ 2 * (m : ℝ) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc : vecNorm (fun _ : Fin m => z_2) = |z_2| * Real.sqrt m := by
    simp [vecNorm, vecNormSq, Real.sqrt_mul hm, Real.sqrt_sq_eq_abs, mul_comm]
  have hz_vn : vecNorm z ≤ (B_z + |z_2|) * Real.sqrt m := by
    have hdiff : vecNorm (fun i : Fin m => z i - z_2) ≤ B_z * Real.sqrt m :=
      (Real.sqrt_le_sqrt hz).trans_eq (by rw [Real.sqrt_mul hm, Real.sqrt_sq hBz, mul_comm])
    rw [show z = (fun i => z i - z_2) + (fun _ : Fin m => z_2) from funext fun i => (sub_add_cancel (z i) z_2).symm]
    linarith [vecNorm_add_le (fun i => z i - z_2) (fun _ : Fin m => z_2), hc]
  change vecNormSq z ≤ (B_z + |z_2|) ^ 2 * m
  rw [← sq_vecNorm]
  exact (pow_le_pow_left₀ (vecNorm_nonneg _) hz_vn 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hm])

/-- **Pure-`(M2)` Active-Core + Wavelet Tail-Silencing Layer Lemma**. -/
theorem OrderKJetMotherWavelet.wavelet_active_core_and_tail_layer
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active) {m r_task : ℕ}
    (z_plus z_minus : Fin m → ℝ) (V_mat C_mat : Matrix (Fin m) (Fin r_task) ℝ) {B_z ρ_out Z_0 : ℝ}
    (hBz : 0 ≤ B_z) (hZ0 : 0 < Z_0) (hZ_tail : W.Z_tail ≤ Z_0) (hC : ∀ j b, |C_mat j b| ≤ 1)
    (h_plus : vecNormSq (fun i => z_plus i - m2ActiveCenter W hz_star) ≤ (m : ℝ) * B_z ^ 2)
    (h_minus : vecNormSq (fun i => z_minus i - m2ActiveCenter W hz_star) ≤ (m : ℝ) * B_z ^ 2)
    (hρ : 2 * (B_z / (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ))) ^ 2 ≤ ρ_out) :
    WaveletActiveCoreTailProp W hz_star z_plus z_minus V_mat C_mat B_z ρ_out Z_0 := by
  obtain ⟨_, _, hr_act_pos, _, _, _, hball⟩ := m2ActiveCenter_spec W hz_star
  set z_2 := m2ActiveCenter W hz_star
  refine ⟨?_, temporal_active_bulk_secant_of_rms W hz_star z_plus z_minus hBz h_plus h_minus hρ, fun z hz => ?_⟩
  · refine (temporal_active_bulk_of_rms z_plus z_minus z_2 hBz hr_act_pos h_plus h_minus hρ).trans
      (Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_))
    rcases (Finset.mem_filter.mp hi).2 with ⟨hp, hm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp, hm, hball _ hp, hball _ hm⟩
  · have hz_sq := sum_sq_le_of_rms_center z z_2 B_z hBz (by rcases hz with rfl | rfl <;> assumption)
    have htail := wavelet_tail_outlier_pairing_discharge W V_mat C_mat z hZ0 hZ_tail hC hz_sq
    exact ⟨hz_sq, htail.1, htail.2.1, by simpa only [mul_div_assoc] using htail.2.2.1, htail.2.2.2⟩

/-! ## Section 2 — Arbitrary-Depth `L : ℕ` Wavelet-Silenced Spatial `RatchetFlowCocycle` Closure -/

/-- **Arbitrary-Depth Wavelet-Silenced Spatial `RatchetFlowCocycle` Closure** (`L : ℕ`, `m : ℕ → ℕ`). -/
theorem OrderKJetMotherWavelet.wavelet_spatial_chain_closure
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active) {r_task : ℕ} (hr : 1 ≤ r_task)
    {m : ℕ → ℕ} (L : ℕ) (S : ∀ ℓ, RatchetState (m ℓ) r_task)
    (W_0 Δ_res : ∀ ℓ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (U_coh : ∀ ℓ, Matrix (Fin (m (ℓ + 1))) (Fin r_task) ℝ) (Q : ∀ ℓ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ)
    (b_t : ∀ ℓ, Fin (m (ℓ + 1)) → ℝ) (A E : ℕ → Matrix (Fin r_task) (Fin r_task) ℝ) (α_sp ε_sp β_sp : ℕ → ℝ)
    (hpull : ∀ ℓ, ℓ < L → (S ℓ).V = (W_0 ℓ)ᵀ * (S (ℓ + 1)).V)
    (hgram : ∀ ℓ, ℓ < L → gram (S (ℓ + 1)).H_coh = A ℓ * gram (S ℓ).H_coh * (A ℓ)ᵀ + E ℓ)
    (hcong : ∀ ℓ, ℓ < L → RelLower (gram (S ℓ).H_coh) (A ℓ * gram (S ℓ).H_coh * (A ℓ)ᵀ) (1 + α_sp ℓ))
    (hleak : ∀ ℓ, ℓ < L → RelQuadLeak (gram (S ℓ).H_coh) (E ℓ) (ε_sp ℓ))
    (hρ : ∀ ℓ, ℓ < L → 0 < 1 + α_sp ℓ - ε_sp ℓ) (hβ : ∀ ℓ, ℓ < L → 0 ≤ β_sp ℓ)
    (hperp : ∀ ℓ, ℓ < L → (S (ℓ + 1)).norm_perp ≤ β_sp ℓ * (S ℓ).norm_perp)
    {σ_hid B_res : ℕ → ℝ} (hBres : ∀ ℓ, ℓ < L → 0 ≤ B_res ℓ)
    (hop : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (W_0 ℓ *ᵥ u) ≤ 4 * σ_hid ℓ * vecNorm u)
    (hres : ∀ ℓ, ℓ < L → frobSq (Δ_res ℓ) ≤ (B_res ℓ) ^ 2)
    (z_plus z_minus : ∀ ℓ, Fin (m ℓ) → ℝ) (V_mat C_mat : ∀ ℓ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ)
    {B_z ρ_out : ℕ → ℝ} {Z_0 : ℝ} (hBz : ∀ ℓ, ℓ < L → 0 ≤ B_z ℓ) (hZ0 : 0 < Z_0) (hZ_tail : W.Z_tail ≤ Z_0)
    (hC : ∀ (ℓ : Fin L) j b, |C_mat ℓ j b| ≤ 1)
    (hz_plus : ∀ ℓ, ℓ < L → vecNormSq (fun i => z_plus ℓ i - m2ActiveCenter W hz_star) ≤ (m ℓ : ℝ) * (B_z ℓ) ^ 2)
    (hz_minus : ∀ ℓ, ℓ < L → vecNormSq (fun i => z_minus ℓ i - m2ActiveCenter W hz_star) ≤ (m ℓ : ℝ) * (B_z ℓ) ^ 2)
    (hρ_out : ∀ ℓ, ℓ < L → 2 * (B_z ℓ / (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ))) ^ 2 ≤ ρ_out ℓ) :
    let ρ_sp := fun ℓ => 1 + α_sp ℓ - ε_sp ℓ
    let Fc := spatialChainCocycle S W_0 A E α_sp ε_sp β_sp L hpull hgram hcong hleak hρ hβ hperp
    let c_trans := fun ℓ => W.L_σ * (4 * σ_hid ℓ + B_res ℓ); let eval := spatialChainEval W W_0 Δ_res U_coh Q b_t
    ((∏ ℓ ∈ Finset.range L, ρ_sp ℓ) ^ r_task * (gram (S 0).H_coh).det ≤ (gram (S L).H_coh).det ∧
      (S L).norm_perp / (gram (S L).H_coh).det ≤
        (∏ ℓ ∈ Finset.range L, β_sp ℓ / ρ_sp ℓ ^ r_task) * ((S 0).norm_perp / (gram (S 0).H_coh).det) ∧
      frobSq (S L).H_perp / (gram (S L).H_coh).det ≤
        (∏ ℓ ∈ Finset.range L, β_sp ℓ / ρ_sp ℓ ^ r_task) * ((S 0).norm_perp / (gram (S 0).H_coh).det)) ∧
    (pairing (S L).V (Fc.W_0 * (S 0).H_perp) = 0 ∧ (∀ ℓ, ℓ < L → pairing (S (ℓ + 1)).V (W_0 ℓ * (S ℓ).H_perp) = 0) ∧
      (∀ {k_sh : ℕ} (U_0L : Matrix (Fin (m L)) (Fin k_sh) ℝ) (Q_0 : Matrix (Fin (m 0)) (Fin k_sh) ℝ),
        (∀ j, Q_0ᵀ *ᵥ (fun i => (S 0).H_perp i j) = 0) → pairing (S L).V ((Fc.W_0 + U_0L * Q_0ᵀ) * (S 0).H) =
          pairing (S L).V ((Fc.W_0 + U_0L * Q_0ᵀ) * (S 0).H_coh)) ∧
      (∀ ℓ, ℓ < L → ∀ {k_sh : ℕ} (U_loc : Matrix (Fin (m (ℓ + 1))) (Fin k_sh) ℝ)
        (Q_loc : Matrix (Fin (m ℓ)) (Fin k_sh) ℝ) (Δ_loc : Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ),
        (∀ j, Q_locᵀ *ᵥ (fun i => (S ℓ).H_perp i j) = 0) →
        pairing (S (ℓ + 1)).V ((W_0 ℓ + U_loc * Q_locᵀ) * (S ℓ).H) =
          pairing (S (ℓ + 1)).V ((W_0 ℓ + U_loc * Q_locᵀ) * (S ℓ).H_coh) ∧
        pairing (S (ℓ + 1)).V ((W_0 ℓ + U_loc * Q_locᵀ + Δ_loc) * (S ℓ).H) =
          pairing (S (ℓ + 1)).V ((W_0 ℓ + U_loc * Q_locᵀ) * (S ℓ).H_coh) + pairing (S (ℓ + 1)).V (Δ_loc * (S ℓ).H))) ∧
    ((∀ {N : ℕ} (h_samp : Fin N → Fin (m 0) → ℝ) (w_edge : Fin N → Fin N → ℝ), (∀ s s', 0 ≤ w_edge s s') →
        let h_layer := fun ℓ s => eval (h_samp s) ℓ
        (∀ ℓ, ℓ < L → ∀ s s', w_edge s s' ≠ 0 → (Q ℓ)ᵀ *ᵥ (h_layer ℓ s - h_layer ℓ s') = 0) →
        let E_dir := fun ℓ => ∑ s, ∑ s', w_edge s s' * vecNormSq (h_layer ℓ s - h_layer ℓ s')
        (∀ ℓ, ℓ < L → (∀ s s', w_edge s s' ≠ 0 → (U_coh ℓ * (Q ℓ)ᵀ) *ᵥ (h_layer ℓ s - h_layer ℓ s') = 0) ∧
          E_dir (ℓ + 1) ≤ c_trans ℓ ^ 2 * E_dir ℓ) ∧ E_dir L ≤ (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * E_dir 0 ∧
        E_dir L / (gram (S L).H_coh).det ≤
          (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2 / ρ_sp ℓ ^ r_task) * (E_dir 0 / (gram (S 0).H_coh).det)) ∧
      (∀ {N : ℕ} (π : Fin N ≃ Fin N) (h_samp : Fin N → Fin (m 0) → ℝ) (y_cols : Fin r_task → Fin N → ℝ),
        (∀ a s, y_cols a (π s) = -y_cols a s) → (∀ a s, |y_cols a s| ≤ 1) →
        let h_L := fun s => eval (h_samp s) L
        let C_L : Matrix (Fin (m L)) (Fin r_task) ℝ := Matrix.of fun i a => (∑ s, y_cols a s • h_L s) i
        (∀ a, vecNorm (∑ s, y_cols a s • h_L s) ≤ (1 / 2 : ℝ) * ∑ s, vecNorm (h_L s - h_L (π s))) ∧
        ((∀ s, h_samp (π s) = h_samp s) → C_L = 0 ∧ ¬ (gram C_L).PosDef))) ∧
    (∀ ℓ, ℓ < L → WaveletActiveCoreTailProp W hz_star (z_plus ℓ) (z_minus ℓ) (V_mat ℓ) (C_mat ℓ) (B_z ℓ) (ρ_out ℓ) Z_0) := by
  intro ρ_sp Fc c_trans eval
  have hsp := spatial_multilayer_ratchet_chain_closure S W_0 A E α_sp ε_sp β_sp L hpull hgram hcong hleak hρ hβ hperp
  have hsnr := OrderKJetMotherWavelet.spatial_multilayer_laplacian_snr_chain W L W_0 Δ_res U_coh Q b_t
    hBres hop hres S ρ_sp β_sp (fun ℓ hℓ => RatchetFlowCocycle.ofGramStepTo (S ℓ) (S (ℓ + 1)) (W_0 ℓ) (A ℓ) (E ℓ)
      (α_sp ℓ) (ε_sp ℓ) (β_sp ℓ) (hpull ℓ hℓ) (hgram ℓ hℓ) (hcong ℓ hℓ) (hleak ℓ hℓ)
      (hρ ℓ hℓ) (hβ ℓ hℓ) (hperp ℓ hℓ)) (fun _ _ => rfl)
  refine ⟨⟨hsp.1, hsp.2.1, hsp.2.2.1⟩, ⟨hsp.2.2.2.1, hsnr.1.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩,
    ⟨hsnr.2.1, fun {N} π h_samp y_cols hy_opp hy_bdd => ?_⟩, fun ℓ hℓ =>
      OrderKJetMotherWavelet.wavelet_active_core_and_tail_layer W hz_star (z_plus ℓ) (z_minus ℓ)
        (V_mat ℓ) (C_mat ℓ) (hBz ℓ hℓ) hZ0 hZ_tail (hC ⟨ℓ, hℓ⟩) (hz_plus ℓ hℓ) (hz_minus ℓ hℓ) (hρ_out ℓ hℓ)⟩
  have hopp := hsnr.2.2 π h_samp y_cols hy_opp hy_bdd
  exact ⟨hopp.1, fun hsame => ⟨(hopp.2 hsame).1, (hopp.2 hsame).2 hr⟩⟩

/-! ## Section 3 — Arbitrary-Horizon `τ : ℕ` & Arbitrary-Depth `L = k + 2 ≥ 2` Temporal Closure -/

private lemma chainCocycle_W0_id {m r : ℕ} (S : ℕ → RatchetState m r) (ρ β : ℕ → ℝ) :
    ∀ τ : ℕ, (F : ∀ t, t < τ → RatchetFlowCocycle (S t) (S (t + 1)) (ρ t) (β t)) →
      (∀ t (ht : t < τ), (F t ht).W_0 = 1) → (RatchetFlowCocycle.chainCocycle S ρ β τ F).W_0 = 1
  | 0, _, _ => rfl
  | τ + 1, F, hW0 => by
      dsimp [RatchetFlowCocycle.chainCocycle, RatchetFlowCocycle.reparam, RatchetFlowCocycle.comp]
      rw [hW0 τ (Nat.lt_succ_self τ), chainCocycle_W0_id S ρ β τ
        (fun t ht => F t (Nat.lt_succ_of_lt ht)) (fun t ht => hW0 t (Nat.lt_succ_of_lt ht)), Matrix.one_mul]

/-- **Arbitrary-Horizon & Arbitrary-Depth `L = k + 2 ≥ 2` Wavelet Temporal Closure**. -/
theorem OrderKJetMotherWavelet.wavelet_temporal_multilayer_closure
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    (m_rat k m d r_tm : ℕ) (traj : ℕ → SimMultiParam k m d) (μ : Fin d → ℝ) (u_dir : Fin m → ℝ)
    (S : ℕ → RatchetState m_rat r_tm) (A E : ℕ → Matrix (Fin r_tm) (Fin r_tm) ℝ) (α_tm ε_tm β_tm : ℕ → ℝ) (τ : ℕ)
    (hV : ∀ t, t < τ → (S t).V = (S (t + 1)).V)
    (hgram : ∀ t, t < τ → gram (S (t + 1)).H_coh = A t * gram (S t).H_coh * (A t)ᵀ + E t)
    (hcong : ∀ t, t < τ → RelLower (gram (S t).H_coh) (A t * gram (S t).H_coh * (A t)ᵀ) (1 + α_tm t))
    (hleak : ∀ t, t < τ → RelQuadLeak (gram (S t).H_coh) (E t) (ε_tm t))
    (hρ : ∀ t, t < τ → 0 < 1 + α_tm t - ε_tm t) (hβ : ∀ t, t < τ → 0 ≤ β_tm t)
    (hperp : ∀ t, t < τ → (S (t + 1)).norm_perp ≤ β_tm t * (S t).norm_perp)
    {R_mu c_proj : ℝ} (hR_mu : 0 < R_mu) (hμ : vecNormSq μ ≤ R_mu ^ 2) (hu : 0 < vecNormSq u_dir) (hc : 0 ≤ c_proj)
    (hproj : c_proj * vecNorm u_dir * Real.sqrt (m : ℝ) ≤ |u_dir ⬝ᵥ meanZeroProj (((traj τ).W₁ - (traj 0).W₁) *ᵥ μ)|)
    (V_mat C_mat : Fin (k + 2) → Matrix (Fin m) (Fin r_tm) ℝ) (B_z ρ_out : Fin (k + 2) → ℝ) {Z_0 : ℝ}
    (hBz : ∀ ℓ, 0 ≤ B_z ℓ) (hZ0 : 0 < Z_0) (hZ_tail : W.Z_tail ≤ Z_0) (hC : ∀ ℓ j b, |C_mat ℓ j b| ≤ 1)
    (h_plus : ∀ ℓ, vecNormSq (fun i =>
      simMultiZTrace W.σ (m2ActiveCenter W hz_star) (traj τ) μ ℓ i - m2ActiveCenter W hz_star) ≤ (m : ℝ) * (B_z ℓ) ^ 2)
    (h_minus : ∀ ℓ, vecNormSq (fun i =>
      simMultiZTrace W.σ (m2ActiveCenter W hz_star) (traj τ) (-μ) ℓ i - m2ActiveCenter W hz_star) ≤ (m : ℝ) * (B_z ℓ) ^ 2)
    (hρ_out : ∀ ℓ, 2 * (B_z ℓ / (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ))) ^ 2 ≤ ρ_out ℓ)
    {M_goal ε_goal : ℝ} (hε : 0 < ε_goal) (hM : Real.log (1 / ε_goal) ≤ M_goal)
    (hdiff : M_goal + |(simMultiLogit W.σ (m2ActiveCenter W hz_star) (traj τ) μ +
        simMultiLogit W.σ (m2ActiveCenter W hz_star) (traj τ) (-μ)) / 2| ≤
      (simMultiLogit W.σ (m2ActiveCenter W hz_star) (traj τ) μ -
        simMultiLogit W.σ (m2ActiveCenter W hz_star) (traj τ) (-μ)) / 2) :
    let z_2 := m2ActiveCenter W hz_star; let ρ_tm := fun t => 1 + α_tm t - ε_tm t
    let Fc_gram := temporalChainCocycle_ofGram S A E α_tm ε_tm β_tm τ hV hgram hcong hleak hρ hβ hperp
    let z_plus := fun ℓ => simMultiZTrace W.σ z_2 (traj τ) μ ℓ
    let z_minus := fun ℓ => simMultiZTrace W.σ z_2 (traj τ) (-μ) ℓ
    (∀ C_0 : ℝ, ∀ t : ℕ, ∀ x : Fin d → ℝ,
      (∀ ℓ : Fin (k + 2), simMultiHTrace (fun z => W.σ z + C_0) z_2 (traj t) x ℓ = simMultiHTrace W.σ z_2 (traj t) x ℓ) ∧
      (∀ ℓ : Fin (k + 1), simMultiZTrace (fun z => W.σ z + C_0) z_2 (traj t) x ℓ.succ =
        simMultiZTrace W.σ z_2 (traj t) x ℓ.succ) ∧
      simMultiLogit (fun z => W.σ z + C_0) z_2 (traj t) x = simMultiLogit W.σ z_2 (traj t) x) ∧
    ((∏ t ∈ Finset.range τ, ρ_tm t) ^ r_tm * (gram (S 0).H_coh).det ≤ (gram (S τ).H_coh).det ∧
      (S τ).norm_perp / (gram (S τ).H_coh).det ≤
        (∏ t ∈ Finset.range τ, β_tm t / ρ_tm t ^ r_tm) * ((S 0).norm_perp / (gram (S 0).H_coh).det) ∧
      frobSq (S τ).H_perp / (gram (S τ).H_coh).det ≤
        (∏ t ∈ Finset.range τ, β_tm t / ρ_tm t ^ r_tm) * ((S 0).norm_perp / (gram (S 0).H_coh).det) ∧
      Fc_gram.W_0 = 1 ∧ pairing (S τ).V (S 0).H_perp = 0) ∧
    (c_proj ^ 2 / R_mu ^ 2) * (m : ℝ) ≤ frobSq ((traj τ).W₁ - (traj 0).W₁) ∧
    (∀ ℓ : Fin (k + 2), WaveletActiveCoreTailProp W hz_star (z_plus ℓ) (z_minus ℓ)
      (V_mat ℓ) (C_mat ℓ) (B_z ℓ) (ρ_out ℓ) Z_0) ∧
    binaryLogisticLoss (simMultiLogit W.σ z_2 (traj τ) μ) (simMultiLogit W.σ z_2 (traj τ) (-μ)) ≤ ε_goal := by
  intro z_2 ρ_tm Fc_gram z_plus z_minus
  obtain ⟨_, _, hr_act_pos, _, _, _, _⟩ := m2ActiveCenter_spec W hz_star
  have hcoh : ∀ t, t < τ → RelLower (gram (S t).H_coh) (gram (S (t + 1)).H_coh) (ρ_tm t) :=
    fun t ht => (Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle.gram_ratchet_step (S t).H_coh (S (t + 1)).H_coh
      (A t) (E t) (α_tm t) (ε_tm t) (S t).coh_posDef (hgram t ht) (hcong t ht) (hleak t ht) (hρ t ht)).1
  have hchain := temporal_ratchet_chain_closure S ρ_tm β_tm τ hV hcoh hρ hβ hperp
  have hW0_gram : Fc_gram.W_0 = 1 := chainCocycle_W0_id S _ β_tm τ _ fun _ _ => rfl
  have harr := temporal_multilayer_arrival_bridge (traj 0).W₁ (traj τ).W₁ μ u_dir hR_mu hμ hu hc hproj
    z_plus z_minus z_2 B_z (fun _ => W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) ρ_out hBz (fun _ => hr_act_pos)
    h_plus h_minus hρ_out hε hM hdiff
  refine ⟨fun C_0 t x => simMultiLogit_shift_invariant W.σ C_0 z_2 (traj t) x,
    ⟨hchain.1, hchain.2.1, hchain.2.2.1, hW0_gram, hchain.2.2.2.2⟩, harr.1,
    fun ℓ => OrderKJetMotherWavelet.wavelet_active_core_and_tail_layer W hz_star (z_plus ℓ) (z_minus ℓ)
      (V_mat ℓ) (C_mat ℓ) (hBz ℓ) hZ0 hZ_tail (hC ℓ) (h_plus ℓ) (h_minus ℓ) (hρ_out ℓ), harr.2.2⟩

/-! ## Section 4 — Non-Vacuous Universal `(M2)` Spatial & Temporal Witness -/

/-- Two-coordinate odd witness vector `[a, -a, 0, ..., 0] : Fin m → ℝ`. -/
def twoCoordVec (m : ℕ) (a : ℝ) : Fin m → ℝ :=
  fun i => if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then -a else 0

private lemma twoCoordVec_zero {m : ℕ} (hm : 2 ≤ m) (a : ℝ) : twoCoordVec m a ⟨0, by omega⟩ = a := rfl
private lemma twoCoordVec_one {m : ℕ} (hm : 2 ≤ m) (a : ℝ) : twoCoordVec m a ⟨1, by omega⟩ = -a := by simp [twoCoordVec]

private lemma twoCoordVec_dot {m : ℕ} (hm : 2 ≤ m) (a : ℝ) (v : Fin m → ℝ) :
    twoCoordVec m a ⬝ᵥ v = a * (v ⟨0, by omega⟩ - v ⟨1, by omega⟩) := by
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)))
    (fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hi
      simp [twoCoordVec, hi.1, hi.2]),
    Finset.sum_pair (fun h => by simp [Fin.ext_iff] at h), twoCoordVec_zero hm, twoCoordVec_one hm]
  ring

private lemma twoCoordVec_normSq {m : ℕ} (hm : 2 ≤ m) (a : ℝ) : vecNormSq (twoCoordVec m a) = 2 * a ^ 2 := by
  simp only [vecNormSq]; simp_rw [sq]
  rw [show (∑ x, twoCoordVec m a x * twoCoordVec m a x) = twoCoordVec m a ⬝ᵥ twoCoordVec m a from rfl,
    twoCoordVec_dot hm, twoCoordVec_zero hm, twoCoordVec_one hm]
  ring

private lemma twoCoordVec_meanZero {m : ℕ} (hm : 2 ≤ m) (a : ℝ) : meanZeroProj (twoCoordVec m a) = twoCoordVec m a := by
  have hsum : ∑ i : Fin m, twoCoordVec m a i = 0 := by
    simpa [dotProduct] using (twoCoordVec_dot hm a (fun _ => 1)).trans (by ring)
  ext i; simp [meanZeroProj, hsum]

private lemma witnessSpatialW0_op (ℓ : ℕ) (u : Fin (ℓ + 2) → ℝ) :
    vecNorm (witnessChainW0 ℓ *ᵥ u) ≤ 4 * (1 : ℝ) * vecNorm u := by
  have hfrob : frobSq (witnessChainW0 ℓ) ≤ (4 : ℝ) ^ 2 := by
    unfold frobSq; simp only [witnessChainW0, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi => Finset.sum_eq_zero fun j _ => by
      simp [show (i : ℕ) ≠ 0 from fun h => hi (Fin.ext h)]) (by simp),
      Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by
        simp [show (j : ℕ) ≠ 0 from fun h => hj (Fin.ext h)]) (by simp)]
    norm_num
  exact (mat_mulVec_norm_le_frob _ u).trans ((mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt hfrob).trans_eq (Real.sqrt_sq (by norm_num))) (vecNorm_nonneg u)).trans_eq (by ring))

/-- Non-zero temporal leakage matrix `[[-5 * 4^t]]` (`A = [[3]]`, `α = 8`, `ε = 5`, gain `4`). -/
def witnessTempE (t : ℕ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => (-5 : ℝ) * (4 : ℝ) ^ t

private lemma witnessTemporal_gram_steps (t : ℕ) :
    gram (witnessTemporalState (t + 1)).H_coh =
      witnessChainA * gram (witnessTemporalState t).H_coh * witnessChainAᵀ + witnessTempE t ∧
    RelLower (gram (witnessTemporalState t).H_coh)
      (witnessChainA * gram (witnessTemporalState t).H_coh * witnessChainAᵀ) (1 + 8) ∧
    RelQuadLeak (gram (witnessTemporalState t).H_coh) (witnessTempE t) 5 := by
  have hgram : ∀ n, gram (witnessTemporalState n).H_coh = Matrix.of fun _ _ => (4 : ℝ) ^ n := fun n => by
    have hdet : (gram (witnessTemporalState n).H_coh).det = (4 : ℝ) ^ n := by
      dsimp [witnessTemporalState]
      rw [simTemporalRatchetState_det, witnessTemporalU_dot, witnessTemporalU_normSq, div_one,
        ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    ext a b; rw [Fin.eq_zero a, Fin.eq_zero b, ← Matrix.det_fin_one (gram (witnessTemporalState n).H_coh), hdet]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hgram (t + 1), hgram t]; ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
    simp only [witnessChainA, witnessTempE, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_one]; rw [pow_succ]; ring
  · intro u; rw [hgram t]; unfold quadForm witnessChainA
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one]
    exact le_of_eq (by ring)
  · intro u; rw [hgram t]; unfold quadForm witnessTempE
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_one, abs_mul]
    rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ t),
      show |u 0| * (5 * (4 : ℝ) ^ t * |u 0|) = 5 * (4 : ℝ) ^ t * |u 0| ^ 2 by ring, sq_abs]
    exact le_of_eq (by ring)

/-- Universal `(M2)` arbitrary-depth `SimMultiParam k m 1` witness trajectory. -/
def witnessTempTraj (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    (k m t : ℕ) : SimMultiParam k m 1 :=
  let z_2 := m2ActiveCenter W hz_star; let g_0 := W.σ (z_2 + W.h) - W.σ (z_2 - W.h)
  { W₁ := Matrix.of fun i _ => if t = 0 then 0 else twoCoordVec m W.h i
    W_hid := fun _ => Matrix.of fun i j => twoCoordVec m (W.h / g_0) i * twoCoordVec m 1 j
    w_out := twoCoordVec m (1 / g_0), b_out := 0 }

private lemma witnessTempTraj_trace (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    (k m : ℕ) (hm : 2 ≤ m) {t : ℕ} (ht : 1 ≤ t) :
    ((witnessTempTraj W hz_star k m t).W₁ - (witnessTempTraj W hz_star k m 0).W₁) *ᵥ (fun _ => 1) =
      twoCoordVec m W.h ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 →
      (∀ ℓ : Fin (k + 2), simMultiZTrace W.σ (m2ActiveCenter W hz_star) (witnessTempTraj W hz_star k m t)
        (fun _ => s) ℓ = fun i => twoCoordVec m (s * W.h) i + m2ActiveCenter W hz_star) ∧
      simMultiLogit W.σ (m2ActiveCenter W hz_star) (witnessTempTraj W hz_star k m t) (fun _ => s) = s) := by
  have ht0 : t ≠ 0 := by omega
  have hmul : ∀ c r i, twoCoordVec m c i * r = twoCoordVec m (c * r) i := fun c r i => by
    dsimp [twoCoordVec]; split_ifs <;> ring
  have hW1 : ∀ s : ℝ, (witnessTempTraj W hz_star k m t).W₁ *ᵥ (fun _ => s) = twoCoordVec m (s * W.h) := fun s => by
    ext i; dsimp only [witnessTempTraj, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_one]
    simp [ht0, hmul, mul_comm W.h s]
  refine ⟨by rw [Matrix.sub_mulVec, hW1 1, one_mul, show (witnessTempTraj W hz_star k m 0).W₁ *ᵥ (fun _ => 1) = 0
      from by ext i; dsimp only [witnessTempTraj, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_one]; simp, sub_zero],
    fun s hs => ?_⟩
  set z_2 := m2ActiveCenter W hz_star; obtain ⟨_, _, _, _, hgap, _, _⟩ := m2ActiveCenter_spec W hz_star
  set g_0 := W.σ (z_2 + W.h) - W.σ (z_2 - W.h)
  have hg0 : 0 < g_0 := by have := W.hκ_pos; dsimp [g_0]; linarith [show (0 : ℝ) < W.κ_wave / (2 : ℝ) ^ (W.k_star - 1) by positivity]
  let tgt : Fin m → ℝ := fun i => twoCoordVec m (s * W.h) i + z_2
  have hdiff : ∀ c : ℝ, twoCoordVec m c ⬝ᵥ meanZeroProj (fun j => W.σ (tgt j)) = c * (s * g_0) := fun c => by
    rw [twoCoordVec_dot hm]; dsimp only [meanZeroProj, tgt, g_0]
    rw [twoCoordVec_zero hm, twoCoordVec_one hm, sub_sub_sub_cancel_right]
    rcases hs with rfl | rfl
    · simp only [one_mul, add_comm W.h z_2, add_comm (-W.h) z_2, ← sub_eq_add_neg]
    · simp only [neg_one_mul, neg_neg, add_comm (-W.h) z_2, add_comm W.h z_2, ← sub_eq_add_neg]; ring
  have hz_all : ∀ ℓ : Fin (k + 2), simMultiZTrace W.σ z_2 (witnessTempTraj W hz_star k m t) (fun _ => s) ℓ = tgt := by
    intro ℓ; induction ℓ using Fin.induction with
    | zero => rw [simMultiZTrace_zero, hW1 s, twoCoordVec_meanZero hm]
    | succ ℓ ih =>
      rw [simMultiZTrace_succ, ih, show (witnessTempTraj W hz_star k m t).W_hid ℓ *ᵥ
        meanZeroProj (fun j => W.σ (tgt j)) = twoCoordVec m (s * W.h) from funext fun i => by
          dsimp only [witnessTempTraj]
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
          change twoCoordVec m (W.h / g_0) i * (twoCoordVec m 1 ⬝ᵥ meanZeroProj (fun j => W.σ (tgt j))) = _
          rw [hdiff 1, one_mul, hmul, show (W.h / g_0) * (s * g_0) = s * W.h by field_simp [hg0.ne']],
        twoCoordVec_meanZero hm]
  refine ⟨hz_all, ?_⟩
  unfold simMultiLogit simMultiHTrace; rw [hz_all (Fin.last (k + 1))]
  change twoCoordVec m (1 / g_0) ⬝ᵥ meanZeroProj (fun j => W.σ (tgt j)) + 0 = s
  rw [add_zero, hdiff (1 / g_0)]; field_simp [hg0.ne']

/-- **Non-Vacuous Universal `(M2)` Spatial & Temporal Witness**: universally quantified over ANY
`W : OrderKJetMotherWavelet` and `hz_star : z_star ∈ W.S_active`, certifying both closures. -/
theorem wavelet_ratchet_closure_witness (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) :
    let z_2 := m2ActiveCenter W hz_star; let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    let m_tm := 2 * (Nat.ceil (4 * (W.h / r_act) ^ 2) + 1)
    (witnessChainState 0).H_perp ≠ 0 ∧ witnessChainE 0 ≠ 0 ∧
    (∀ L : ℕ, 0 < (gram (witnessChainState 0).H_coh).det ∧ 0 < (gram (witnessChainState L).H_coh).det ∧
      (2 : ℝ) ^ L * (gram (witnessChainState 0).H_coh).det ≤ (gram (witnessChainState L).H_coh).det ∧
      pairing (witnessChainState L).V ((witnessChainCocycle L).W_0 * (witnessChainState 0).H_perp) = 0 ∧
      (∀ ℓ, ℓ < L → (1 / 2 : ℝ) * ((ℓ + 2 : ℕ) : ℝ) ≤ ((Finset.univ.filter fun _ : Fin (ℓ + 2) =>
        W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h) ≤ symSecant W.σ W.h z_2).card : ℝ))) ∧
    ((witnessTemporalState 0).H_perp ≠ 0 ∧ witnessTempE 0 ≠ 0 ∧
      ∀ k τ : ℕ, 1 ≤ τ →
        0 < (gram (witnessTemporalState 0).H_coh).det ∧ 0 < (gram (witnessTemporalState τ).H_coh).det ∧
        (4 : ℝ) ^ τ * (gram (witnessTemporalState 0).H_coh).det ≤ (gram (witnessTemporalState τ).H_coh).det ∧
        (2 * W.h / (Real.sqrt 2 * Real.sqrt (m_tm : ℝ))) ^ 2 * (m_tm : ℝ) ≤
          frobSq ((witnessTempTraj W hz_star k m_tm τ).W₁ - (witnessTempTraj W hz_star k m_tm 0).W₁) ∧
        binaryLogisticLoss (simMultiLogit W.σ z_2 (witnessTempTraj W hz_star k m_tm τ) (fun _ => 1))
          (simMultiLogit W.σ z_2 (witnessTempTraj W hz_star k m_tm τ) (fun _ => -1)) ≤ 1 / 2) := by
  intro z_2 r_act m_tm
  obtain ⟨_, _, hr_act, _, _, _, _⟩ := m2ActiveCenter_spec W hz_star
  have hm_tm : 2 ≤ m_tm := by dsimp [m_tm]; omega
  have hZ0 : (0 : ℝ) < W.Z_tail + 1 := by linarith [W.hZ_tail_nonneg]
  have hZ_tail : W.Z_tail ≤ W.Z_tail + 1 := le_add_of_nonneg_right zero_le_one
  refine ⟨spatial_multilayer_concrete_witness.1, spatial_multilayer_concrete_witness.2.1, fun L => ?_,
    temporal_chain_concrete_witness.1, fun h0 => by simpa [witnessTempE] using congrFun (congrFun h0 0) 0, fun k τ hτ => ?_⟩
  · have hsp := OrderKJetMotherWavelet.wavelet_spatial_chain_closure W hz_star (r_task := 1) le_rfl
      (m := fun ℓ => ℓ + 2) L witnessChainState witnessChainW0 (fun _ => 0) witnessU witnessQ (fun _ => 0)
      (fun _ => witnessChainA) witnessChainE (fun _ => 8) (fun _ => 7) (fun _ => 1 / 4)
      (fun ℓ _ => (witnessChain_steps ℓ).1) (fun ℓ _ => (witnessChain_steps ℓ).2.1)
      (fun ℓ _ => (witnessChain_steps ℓ).2.2.1) (fun ℓ _ => (witnessChain_steps ℓ).2.2.2.1)
      (fun ℓ _ => (witnessChain_steps ℓ).2.2.2.2.1) (fun ℓ _ => (witnessChain_steps ℓ).2.2.2.2.2.1)
      (fun ℓ _ => (witnessChain_steps ℓ).2.2.2.2.2.2) (σ_hid := fun _ => 1) (B_res := fun _ => 0)
      (fun _ _ => le_rfl) (fun ℓ _ u => witnessSpatialW0_op ℓ u) (fun _ _ => by simp [frobSq])
      (fun _ _ => z_2) (fun _ _ => z_2) (fun ℓ => (witnessChainState ℓ).V)
      (fun _ => Matrix.of fun _ _ => (1 : ℝ)) (B_z := fun _ => 0) (ρ_out := fun _ => 1 / 2)
      (Z_0 := W.Z_tail + 1) (fun _ _ => le_rfl) hZ0 hZ_tail (fun _ _ _ => by simp)
      (fun _ _ => by dsimp only [z_2]; simp [vecNormSq]) (fun _ _ => by dsimp only [z_2]; simp [vecNormSq])
      (fun _ _ => by norm_num)
    have hd := hsp.1.1
    rw [show (∏ _ℓ ∈ Finset.range L, ((1 : ℝ) + 8 - 7)) ^ 1 = (2 : ℝ) ^ L by simp [show (1 : ℝ) + 8 - 7 = 2 by norm_num]] at hd
    exact ⟨(Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (witnessChainState 0).coh_posDef), (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (witnessChainState L).coh_posDef), hd, hsp.2.1.1,
      fun ℓ hℓ => by have hℓc := (hsp.2.2.2 ℓ hℓ).2.1; dsimp only at hℓc; simp only [and_self] at hℓc
                     rwa [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hℓc⟩
  · let μ : Fin 1 → ℝ := fun _ => 1; let u_dir := twoCoordVec m_tm 1; let B_z_val := r_act / 2
    have hm_pos : (0 : ℝ) < (m_tm : ℝ) := by positivity
    have hm_lb : 2 * W.h ^ 2 ≤ (m_tm : ℝ) * B_z_val ^ 2 := by
      have hceil := Nat.le_ceil (4 * (W.h / r_act) ^ 2)
      have hm_cast : (m_tm : ℝ) = 2 * ((Nat.ceil (4 * (W.h / r_act) ^ 2) : ℝ) + 1) := by
        simp only [m_tm, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      rw [← div_le_iff₀ (by dsimp [B_z_val]; positivity),
        show 2 * W.h ^ 2 / B_z_val ^ 2 = 8 * (W.h / r_act) ^ 2 by dsimp [B_z_val]; ring]
      linarith
    have hnorm2 : vecNormSq u_dir = 2 := by rw [twoCoordVec_normSq hm_tm]; norm_num
    obtain ⟨hmv_sub, htr⟩ := witnessTempTraj_trace W hz_star k m_tm hm_tm hτ
    have hs_pos := htr 1 (Or.inl rfl); have hs_neg := htr (-1) (Or.inr rfl)
    rw [show (fun _ : Fin 1 => (-1 : ℝ)) = -μ from rfl] at hs_neg
    have hrms : ∀ s : ℝ, s = 1 ∨ s = -1 →
        vecNormSq (fun i : Fin m_tm => (twoCoordVec m_tm (s * W.h) i + z_2) - z_2) ≤ (m_tm : ℝ) * B_z_val ^ 2 := by
      intro s hs; simp_rw [add_sub_cancel_right]; rw [twoCoordVec_normSq hm_tm]; rcases hs with rfl | rfl <;> nlinarith
    let c_proj := 2 * W.h / (Real.sqrt 2 * Real.sqrt (m_tm : ℝ))
    have hproj : c_proj * vecNorm u_dir * Real.sqrt (m_tm : ℝ) ≤
        |u_dir ⬝ᵥ meanZeroProj (((witnessTempTraj W hz_star k m_tm τ).W₁ -
          (witnessTempTraj W hz_star k m_tm 0).W₁) *ᵥ μ)| := by
      rw [hmv_sub, twoCoordVec_dot hm_tm]; dsimp only [meanZeroProj]
      rw [twoCoordVec_zero hm_tm, twoCoordVec_one hm_tm, sub_sub_sub_cancel_right,
        show vecNorm u_dir = Real.sqrt 2 by rw [vecNorm, hnorm2], show (1 : ℝ) * (W.h - -W.h) = 2 * W.h by ring,
        abs_of_pos (by linarith [W.hh_pos])]
      exact le_of_eq (by dsimp [c_proj]; field_simp [hm_pos.ne'])
    have htm := OrderKJetMotherWavelet.wavelet_temporal_multilayer_closure W hz_star 2 k m_tm 1 1
      (witnessTempTraj W hz_star k m_tm) μ u_dir witnessTemporalState
      (fun _ => witnessChainA) witnessTempE (fun _ => 8) (fun _ => 5) (fun _ => 1 / 4) τ
      (fun _ _ => rfl) (fun t _ => (witnessTemporal_gram_steps t).1) (fun t _ => (witnessTemporal_gram_steps t).2.1)
      (fun t _ => (witnessTemporal_gram_steps t).2.2) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
      (fun t _ => witnessTemporal_step_perp t) zero_lt_one (by simp [vecNormSq, μ]) (by rw [hnorm2]; norm_num)
      (div_nonneg (mul_nonneg zero_le_two W.hh_pos.le) (by positivity)) hproj
      (fun _ => Matrix.of fun _ _ => (1 : ℝ)) (fun _ => Matrix.of fun _ _ => (1 : ℝ))
      (fun _ => B_z_val) (fun _ => 1 / 2) (Z_0 := W.Z_tail + 1) (fun _ => div_nonneg hr_act.le zero_le_two)
      hZ0 hZ_tail (fun _ _ _ => by simp) (fun ℓ => by rw [hs_pos.1 ℓ]; exact hrms 1 (Or.inl rfl))
      (fun ℓ => by rw [hs_neg.1 ℓ]; exact hrms (-1) (Or.inr rfl))
      (fun _ => by rw [show W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ) = r_act from rfl]; dsimp [B_z_val]; rw [div_div, mul_comm 2 r_act, ← div_div, div_self hr_act.ne']; norm_num)
      (M_goal := 1) (ε_goal := 1 / 2) (by norm_num)
      (by rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num]; exact (Real.log_le_sub_one_of_pos zero_lt_two).trans_eq (by norm_num))
      (by rw [hs_pos.2, hs_neg.2]; norm_num)
    have hd := htm.2.1.1; have hf := htm.2.2.1
    rw [show (∏ _t ∈ Finset.range τ, ((1 : ℝ) + 8 - 5)) ^ 1 = (4 : ℝ) ^ τ by simp [show (1 : ℝ) + 8 - 5 = 4 by norm_num]] at hd
    rw [one_pow, div_one] at hf
    exact ⟨(Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (witnessTemporalState 0).coh_posDef), (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (witnessTemporalState τ).coh_posDef), hd, hf, htm.2.2.2.2⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.WaveletRatchetClosure
