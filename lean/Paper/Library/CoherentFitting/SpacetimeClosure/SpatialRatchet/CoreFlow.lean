module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.SpatialPullbackTransfer
public import Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.ContextDirichletEquilibrium
public import Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization


/-!
# `SpatialRatchet.CoreFlow`

Concrete instantiation of `RatchetFlowCocycle` for spatial `(M2)` layers and
finite-width layer distribution propagation (`spatialLayerRatchetCocycle`,
`spatial_layer_ratchet_flow_propagation`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetFlow

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg sq_vecNorm vecNorm_nonneg vecNorm_smul vecNorm_add_le)
open Paper.Library.RatchetFlow.Semigroupoid.UniversalTwoJetSecant
  (siblingSymSecant chordSecant_bounds siblingSymSecant_eq_chordSecant sibling_diff_eq_symSecant)
open Paper.Library.CoherentFitting.PillarNecessity.WaveletAbsorbedRatchetClosure
  (waveletDual tailOutliers waveletOutlierPairing)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (m2ActiveCenter)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (quadForm RelLower gram pairing)
open Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle
  (RatchetState RatchetFlowCocycle carrier_plus_shear_pairing_invariance)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.FrequencyLaplacianSelfRegulation
  (ctxMean ctxSecondMoment ctxVariance dirichletEnergy ctx_pythagorean_variance_identity
    two_sided_laplacian_cancellation_bracket)
open Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
  (HasClassMargin marginErrInd spikeMemorizer m2_localized_kernel_spike_memorization_non_transfer)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Concrete Instantiation of `RatchetFlowCocycle` for Spatial `(M2)` Layers -/

/-- Concrete spatial `(M2)` layer instantiation of `RatchetFlowCocycle`, returning `(S_out, F)`
via `RatchetFlowCocycle.ofGramStep` from an input state `S_in : RatchetState m₁ r_task` and
secant-transferred Gram pushforward `gram H_out_coh = A * gram S_in.H_coh * Aᵀ + E`. -/
def spatialLayerRatchetCocycle {m₁ m₂ r_task : ℕ}
    (S_in : RatchetState m₁ r_task) (W_0 : Matrix (Fin m₂) (Fin m₁) ℝ)
    (H_out_coh H_out_perp V_out : Matrix (Fin m₂) (Fin r_task) ℝ) (norm_perp_out : ℝ)
    (A E : Matrix (Fin r_task) (Fin r_task) ℝ) {α_sp ε_sp β_sp : ℝ}
    (hpull : S_in.V = W_0ᵀ * V_out) (hdual_out : pairing V_out H_out_perp = 0)
    (hfrob_out : frobSq H_out_perp ≤ norm_perp_out)
    (hperp_le : norm_perp_out ≤ β_sp * S_in.norm_perp) (hβ : 0 ≤ β_sp)
    (hgram : gram H_out_coh = A * gram S_in.H_coh * Aᵀ + E)
    (hcong : RelLower (gram S_in.H_coh) (A * gram S_in.H_coh * Aᵀ) (1 + α_sp))
    (hleak : ∀ u : Fin r_task → ℝ, |quadForm E u| ≤ ε_sp * quadForm (gram S_in.H_coh) u)
    (hρ : 0 < 1 + α_sp - ε_sp) :
    Σ S_out : RatchetState m₂ r_task, RatchetFlowCocycle S_in S_out (1 + α_sp - ε_sp) β_sp :=
  have hnonneg_out : 0 ≤ norm_perp_out :=
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hfrob_out
  ⟨RatchetState.ofGramStep S_in H_out_coh H_out_perp V_out norm_perp_out
      A E α_sp ε_sp hgram hcong hleak hρ hdual_out hfrob_out hnonneg_out,
   RatchetFlowCocycle.ofGramStep S_in H_out_coh H_out_perp V_out norm_perp_out
      W_0 A E α_sp ε_sp β_sp hpull hgram hcong hleak hρ hβ hdual_out hfrob_out
      hnonneg_out hperp_le⟩

/-- **Spatial `(M2)` Ratchet Flow Cocycle Invariance & Contraction**:
certifies via `carrier_plus_shear_pairing_invariance` that `W_0 + U_coh * Qᵀ` annihilates
`S_in.H_perp` on `pairing V_out`, isolates `Δ_res` in `W_t * S_in.H`, elevates `(gram H_out_coh).det`,
and contracts `frobSq S_out.H_perp / (gram S_out.H_coh).det` by `β_sp / (1 + α_sp - ε_sp) ^ r_task`. -/
theorem spatialLayerRatchetCocycle_spec {m₁ m₂ r_task k : ℕ}
    (S_in : RatchetState m₁ r_task) (W_0 : Matrix (Fin m₂) (Fin m₁) ℝ)
    (U_coh : Matrix (Fin m₂) (Fin k) ℝ) (Q : Matrix (Fin m₁) (Fin k) ℝ)
    (Δ_res : Matrix (Fin m₂) (Fin m₁) ℝ)
    (H_out_coh H_out_perp V_out : Matrix (Fin m₂) (Fin r_task) ℝ) (norm_perp_out : ℝ)
    (A E : Matrix (Fin r_task) (Fin r_task) ℝ) {α_sp ε_sp β_sp : ℝ}
    (hpull : S_in.V = W_0ᵀ * V_out)
    (hQ_perp : ∀ j : Fin r_task, Qᵀ *ᵥ (fun i => S_in.H_perp i j) = 0)
    (hdual_out : pairing V_out H_out_perp = 0) (hfrob_out : frobSq H_out_perp ≤ norm_perp_out)
    (hperp_le : norm_perp_out ≤ β_sp * S_in.norm_perp) (hβ : 0 ≤ β_sp)
    (hgram : gram H_out_coh = A * gram S_in.H_coh * Aᵀ + E)
    (hcong : RelLower (gram S_in.H_coh) (A * gram S_in.H_coh * Aᵀ) (1 + α_sp))
    (hleak : ∀ u : Fin r_task → ℝ, |quadForm E u| ≤ ε_sp * quadForm (gram S_in.H_coh) u)
    (hρ : 0 < 1 + α_sp - ε_sp) :
    let res := spatialLayerRatchetCocycle S_in W_0 H_out_coh H_out_perp V_out
      norm_perp_out A E hpull hdual_out hfrob_out hperp_le hβ hgram hcong hleak hρ
    let S_out := res.1
    let F := res.2
    let W_t := W_0 + U_coh * Qᵀ + Δ_res
    S_out.H_coh = H_out_coh ∧ S_out.H_perp = H_out_perp ∧ S_out.V = V_out ∧
    S_out.norm_perp = norm_perp_out ∧ F.W_0 = W_0 ∧
    pairing V_out ((W_0 + U_coh * Qᵀ) * S_in.H) =
      pairing V_out ((W_0 + U_coh * Qᵀ) * S_in.H_coh) ∧
    pairing V_out (W_t * S_in.H) =
      pairing V_out ((W_0 + U_coh * Qᵀ) * S_in.H_coh) + pairing V_out (Δ_res * S_in.H) ∧
    (1 + α_sp - ε_sp) ^ r_task * (gram S_in.H_coh).det ≤ (gram S_out.H_coh).det ∧
    S_out.norm_perp / (gram S_out.H_coh).det ≤
      (β_sp / (1 + α_sp - ε_sp) ^ r_task) * (S_in.norm_perp / (gram S_in.H_coh).det) ∧
    frobSq S_out.H_perp / (gram S_out.H_coh).det ≤
      (β_sp / (1 + α_sp - ε_sp) ^ r_task) * (S_in.norm_perp / (gram S_in.H_coh).det) := by
  intro res S_out F W_t
  have hpair : pairing V_out ((W_0 + U_coh * Qᵀ) * S_in.H) =
      pairing V_out ((W_0 + U_coh * Qᵀ) * S_in.H_coh) := by
    unfold RatchetState.H
    exact carrier_plus_shear_pairing_invariance
      S_in.V V_out W_0 U_coh Q S_in.H_coh S_in.H_perp hpull S_in.dual_annihilates hQ_perp
  have hWt : pairing V_out (W_t * S_in.H) =
      pairing V_out ((W_0 + U_coh * Qᵀ) * S_in.H_coh) + pairing V_out (Δ_res * S_in.H) := by
    have hsplit : W_t * S_in.H = (W_0 + U_coh * Qᵀ) * S_in.H + Δ_res * S_in.H := by
      dsimp [W_t]
      rw [Matrix.add_mul]
    rw [hsplit, show pairing V_out ((W_0 + U_coh * Qᵀ) * S_in.H + Δ_res * S_in.H) =
      pairing V_out ((W_0 + U_coh * Qᵀ) * S_in.H) + pairing V_out (Δ_res * S_in.H) by
        simp [pairing, Matrix.mul_add], hpair]
  exact ⟨rfl, rfl, rfl, rfl, rfl, hpair, hWt,
    F.det_coh_growth, F.dispersion_contraction, F.frobSq_perp_ratio_contraction⟩

/-! ## Section 2 — Full Concrete `(M2)` Layer Distribution Propagation -/

/-- **Spatial `(M2)` Layer Distribution Propagation Theorem** (pure `(M2)`, finite-width):
under `W_t = W_0 + U_coh * Qᵀ + Δ_res` (`‖W_0‖_op ≤ 4 σ_hid`, `Qᵀ Q = 1`, `‖Δ_res‖_F ≤ B_res`),
bias `b_t` within `B_dc √m` of `z_2 1 - W_t *ᵥ const (W.σ z_2)`, and valley pairs `(h_pos a, h_neg a)`:
- **(a) Correlation-Immune Adjoint & Coherent Noise Annihilation** via `coherentPullbackProj`.
- **(b) Active-Bulk Unsaturation & Wavelet Tail Outlier Silencing** across `{z_pos, z_neg, z_bar}`.
- **(c) Forward Contrast Mean Transfer** via `siblingSymSecant`, deficit-bounded `w_eff`, and
  scale-`W.h` (`Δ_star / 2`) & `(W.h + r_act)` (`Δ_star`) monotonicity floors. -/
theorem OrderKJetMotherWavelet.spatial_layer_ratchet_flow_propagation
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {m r_task : ℕ} (hm : 0 < m)
    (W_0 Δ_res : Matrix (Fin m) (Fin m) ℝ) (U_coh Q : Matrix (Fin m) (Fin r_task) ℝ)
    (b_t : Fin m → ℝ) (v_next h_pos h_neg : Fin r_task → Fin m → ℝ)
    (V_mat C_mat : Matrix (Fin m) (Fin r_task) ℝ)
    {σ_hid B_res B_dc B_h B_val ρ_out Z_0 : ℝ} (hBres : 0 ≤ B_res) (hBh : 0 ≤ B_h)
    (hop : ∀ u : Fin m → ℝ, vecNorm (W_0 *ᵥ u) ≤ 4 * σ_hid * vecNorm u)
    (hQ : Qᵀ * Q = 1) (hres : frobSq Δ_res ≤ B_res ^ 2)
    (hZ0 : 0 < Z_0) (hZ_tail : W.Z_tail ≤ Z_0)
    (hC_mat : ∀ j : Fin m, ∀ b : Fin r_task, |C_mat j b| ≤ 1) :
    let z_2 : ℝ := m2ActiveCenter W hz_star
    let Δ_star : ℝ := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    let W_t : Matrix (Fin m) (Fin m) ℝ := W_0 + U_coh * Qᵀ + Δ_res
    let constσ : Fin m → ℝ := fun _ => W.σ z_2
    let B_eff : ℝ :=
      (4 * σ_hid + B_res) * B_h + Real.sqrt (frobSq U_coh) * B_val / Real.sqrt (m : ℝ) + B_dc
    let E_l2 : ℝ := (B_eff + |z_2|) ^ 2 * (m : ℝ)
    vecNorm (b_t - ((fun _ : Fin m => z_2) - W_t *ᵥ constσ)) ≤ B_dc * Real.sqrt (m : ℝ) →
    (∀ a : Fin r_task, vecNormSq (h_pos a - constσ) ≤ (m : ℝ) * B_h ^ 2 ∧
      vecNorm (Qᵀ *ᵥ (h_pos a - constσ)) ≤ B_val ∧
      vecNormSq (h_neg a - constσ) ≤ (m : ℝ) * B_h ^ 2 ∧
      vecNorm (Qᵀ *ᵥ (h_neg a - constσ)) ≤ B_val) →
    (B_eff / r_act) ^ 2 ≤ ρ_out →
    (∀ a : Fin r_task,
      let Δh : Fin m → ℝ := fun i => (h_pos a i - h_neg a i) / 2
      let H_coh : Fin m → ℝ := coherentPullbackProj Q (W_0ᵀ *ᵥ v_next a) Δh
      let H_perp : Fin m → ℝ := Δh - H_coh
      H_coh + H_perp = Δh ∧ Qᵀ *ᵥ H_perp = 0 ∧ H_coh ⬝ᵥ H_perp = 0 ∧
      vecNormSq H_coh + vecNormSq H_perp = vecNormSq Δh ∧
      v_next a ⬝ᵥ (W_0 *ᵥ H_perp) = 0 ∧ (U_coh * Qᵀ) *ᵥ H_perp = 0 ∧
      v_next a ⬝ᵥ (W_t *ᵥ Δh) =
        v_next a ⬝ᵥ ((W_0 + U_coh * Qᵀ) *ᵥ H_coh) + v_next a ⬝ᵥ (Δ_res *ᵥ Δh) ∧
      |v_next a ⬝ᵥ (Δ_res *ᵥ Δh)| ≤ vecNorm (v_next a) * B_res * vecNorm Δh) ∧
    (∀ a : Fin r_task,
      let z_pos : Fin m → ℝ := fun i => (W_t *ᵥ h_pos a) i + b_t i
      let z_neg : Fin m → ℝ := fun i => (W_t *ᵥ h_neg a) i + b_t i
      let z_bar : Fin m → ℝ := fun i => (z_pos i + z_neg i) / 2
      ∀ z : Fin m → ℝ, (z = z_pos ∨ z = z_neg ∨ z = z_bar) →
        let U_act := Finset.univ.filter (fun i : Fin m => |z i - z_2| ≤ r_act)
        let S_out := tailOutliers z Z_0
        let F_tilde := pairing (waveletDual W V_mat z) C_mat
        let F_out := waveletOutlierPairing W V_mat C_mat z S_out
        (1 - ρ_out) * (m : ℝ) ≤ (U_act.card : ℝ) ∧
        (∀ i ∈ U_act, w_min ≤ symSecant W.σ W.h (z i)) ∧
        w_min * (1 - ρ_out) ≤ (1 / (m : ℝ)) * ∑ i : Fin m, symSecant W.σ W.h (z i) ∧
        ∑ j : Fin m, (z j) ^ 2 ≤ E_l2 ∧ (S_out.card : ℝ) ≤ E_l2 / Z_0 ^ 2 ∧
        frobSq F_out ≤ (r_task : ℝ) * (S_out.card : ℝ) * (W.φ_tail Z_0) ^ 2 * frobSq V_mat ∧
        frobSq F_out ≤ ((r_task : ℝ) * E_l2 / Z_0 ^ 2) * (W.φ_tail Z_0) ^ 2 * frobSq V_mat ∧
        (∀ {θ_out μ_F : ℝ}, 0 ≤ θ_out → θ_out ≤ 1 →
          (r_task : ℝ) * (S_out.card : ℝ) * (W.φ_tail Z_0) ^ 2 * frobSq V_mat ≤
            θ_out ^ 2 * μ_F ^ 2 →
          (∀ u : Fin r_task → ℝ,
            μ_F ^ 2 * ∑ i : Fin r_task, (u i) ^ 2 ≤ ∑ i : Fin r_task, (F_tilde.mulVec u i) ^ 2) →
          (∀ u : Fin r_task → ℝ,
            ∑ i : Fin r_task, (F_out.mulVec u i) ^ 2 ≤
              θ_out ^ 2 * ∑ i : Fin r_task, (F_tilde.mulVec u i) ^ 2) ∧
          (1 - θ_out) ^ r_task * |F_tilde.det| ≤ |(F_tilde - F_out).det|)) ∧
    (∀ a : Fin r_task,
      let Δh : Fin m → ℝ := fun i => (h_pos a i - h_neg a i) / 2
      let H_coh : Fin m → ℝ := coherentPullbackProj Q (W_0ᵀ *ᵥ v_next a) Δh
      let z_pos : Fin m → ℝ := fun i => (W_t *ᵥ h_pos a) i + b_t i
      let z_neg : Fin m → ℝ := fun i => (W_t *ᵥ h_neg a) i + b_t i
      let z_bar : Fin m → ℝ := fun i => (z_pos i + z_neg i) / 2
      let Δz : Fin m → ℝ := fun i => (z_pos i - z_neg i) / 2
      let σ_diff : Fin m → ℝ := fun i => (W.σ (z_pos i) - W.σ (z_neg i)) / 2
      let S_neg := Finset.univ.filter (fun i : Fin m => v_next a i * Δz i < 0)
      let U_bar := Finset.univ.filter (fun i : Fin m => |z_bar i - z_2| ≤ r_act)
      let M_half := U_bar.filter (fun i : Fin m => W.h ≤ |Δz i| ∧ 0 ≤ v_next a i * Δz i)
      let M_full := U_bar.filter (fun i : Fin m => W.h + r_act ≤ |Δz i| ∧ 0 ≤ v_next a i * Δz i)
      (∀ i : Fin m, 0 ≤ siblingSymSecant W (z_bar i) (Δz i) ∧
        siblingSymSecant W (z_bar i) (Δz i) ≤ W.L_σ ∧
        σ_diff i = siblingSymSecant W (z_bar i) (Δz i) * Δz i) ∧
      (∀ w_eff : ℝ, 0 ≤ w_eff → w_eff ≤ W.L_σ →
        let S_low := Finset.univ.filter (fun i : Fin m => siblingSymSecant W (z_bar i) (Δz i) < w_eff)
        w_eff * (v_next a ⬝ᵥ ((W_0 + U_coh * Qᵀ) *ᵥ H_coh))
          - w_eff * (vecNorm (v_next a) * B_res * vecNorm Δh)
          - w_eff * ∑ i ∈ S_low, |v_next a i * Δz i|
          - (W.L_σ - w_eff) * ∑ i ∈ S_neg, |v_next a i * Δz i|
          ≤ v_next a ⬝ᵥ σ_diff) ∧
      (Δ_star / 2) * ∑ i ∈ M_half, |v_next a i| -
        W.L_σ * ∑ i ∈ S_neg, |v_next a i * Δz i| ≤ v_next a ⬝ᵥ σ_diff ∧
      Δ_star * ∑ i ∈ M_full, |v_next a i| -
        W.L_σ * ∑ i ∈ S_neg, |v_next a i * Δz i| ≤ v_next a ⬝ᵥ σ_diff) := by
  intro z_2 Δ_star w_min r_act W_t constσ B_eff E_l2 hbt hh hρ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpartA : ∀ a : Fin r_task,
      let Δh : Fin m → ℝ := fun i => (h_pos a i - h_neg a i) / 2
      let H_coh : Fin m → ℝ := coherentPullbackProj Q (W_0ᵀ *ᵥ v_next a) Δh
      let H_perp : Fin m → ℝ := Δh - H_coh
      H_coh + H_perp = Δh ∧ Qᵀ *ᵥ H_perp = 0 ∧ H_coh ⬝ᵥ H_perp = 0 ∧
      vecNormSq H_coh + vecNormSq H_perp = vecNormSq Δh ∧
      v_next a ⬝ᵥ (W_0 *ᵥ H_perp) = 0 ∧ (U_coh * Qᵀ) *ᵥ H_perp = 0 ∧
      v_next a ⬝ᵥ (W_t *ᵥ Δh) =
        v_next a ⬝ᵥ ((W_0 + U_coh * Qᵀ) *ᵥ H_coh) + v_next a ⬝ᵥ (Δ_res *ᵥ Δh) ∧
      |v_next a ⬝ᵥ (Δ_res *ᵥ Δh)| ≤ vecNorm (v_next a) * B_res * vecNorm Δh := by
    intro a Δh H_coh H_perp
    obtain ⟨hsum, hQperp, huB, hcoh_perp, hpyth, _, _⟩ :=
      coherentPullbackProj_spec Q (W_0ᵀ *ᵥ v_next a) Δh hQ
    have hadj : v_next a ⬝ᵥ (W_0 *ᵥ H_perp) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      exact huB
    have hshear : (U_coh * Qᵀ) *ᵥ H_perp = 0 := by
      rw [← Matrix.mulVec_mulVec, hQperp, Matrix.mulVec_zero]
    have hWt_dot : v_next a ⬝ᵥ (W_t *ᵥ Δh) =
        v_next a ⬝ᵥ ((W_0 + U_coh * Qᵀ) *ᵥ H_coh) + v_next a ⬝ᵥ (Δ_res *ᵥ Δh) := by
      have hsplit : W_t *ᵥ Δh = (W_0 + U_coh * Qᵀ) *ᵥ H_coh +
          (W_0 *ᵥ H_perp + (U_coh * Qᵀ) *ᵥ H_perp) + Δ_res *ᵥ Δh := by
        dsimp [W_t]
        rw [Matrix.add_mulVec, ← hsum, Matrix.mulVec_add, Matrix.add_mulVec W_0 (U_coh * Qᵀ) H_perp]
      rw [hsplit, hshear, add_zero, dotProduct_add, dotProduct_add, hadj, add_zero]
    have hres_op : vecNorm (Δ_res *ᵥ Δh) ≤ B_res * vecNorm Δh :=
      (mat_mulVec_norm_le_frob Δ_res Δh).trans
        (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hres).trans_eq (Real.sqrt_sq hBres))
          (vecNorm_nonneg Δh))
    have hres_dot : |v_next a ⬝ᵥ (Δ_res *ᵥ Δh)| ≤ vecNorm (v_next a) * B_res * vecNorm Δh :=
      (abs_dot_le_vecNorm_mul (v_next a) (Δ_res *ᵥ Δh)).trans
        ((mul_le_mul_of_nonneg_left hres_op (vecNorm_nonneg (v_next a))).trans_eq
          (mul_assoc _ _ _).symm)
    exact ⟨hsum, hQperp, hcoh_perp, hpyth, hadj, hshear, hWt_dot, hres_dot⟩
  refine ⟨hpartA, ?_, ?_⟩
  · intro a z_pos z_neg z_bar z hz
    let h_bar : Fin m → ℝ := fun i => (h_pos a i + h_neg a i) / 2
    have hbar_sub : h_bar - constσ =
        (1 / 2 : ℝ) • (h_pos a - constσ) + (1 / 2 : ℝ) • (h_neg a - constσ) := by
      ext j; dsimp [h_bar, constσ]; ring
    have hz_bar_eq : z_bar = fun i => (W_t *ᵥ h_bar) i + b_t i := by
      ext i
      have hmv : (W_t *ᵥ h_bar) i = ((W_t *ᵥ h_pos a) i + (W_t *ᵥ h_neg a) i) / 2 := by
        have hrew : h_bar = (1 / 2 : ℝ) • h_pos a + (1 / 2 : ℝ) • h_neg a := by
          ext j; dsimp [h_bar]; ring
        rw [hrew, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      dsimp [z_bar, z_pos, z_neg]; rw [hmv]; ring
    have hh_pos_vn : vecNorm (h_pos a - constσ) ≤ Real.sqrt (m : ℝ) * B_h := by
      have hrt := Real.sqrt_le_sqrt (hh a).1
      rwa [Real.sqrt_mul hm_pos.le, Real.sqrt_sq hBh] at hrt
    have hh_neg_vn : vecNorm (h_neg a - constσ) ≤ Real.sqrt (m : ℝ) * B_h := by
      have hrt := Real.sqrt_le_sqrt (hh a).2.2.1
      rwa [Real.sqrt_mul hm_pos.le, Real.sqrt_sq hBh] at hrt
    have hh_bar : vecNormSq (h_bar - constσ) ≤ (m : ℝ) * B_h ^ 2 := by
      have hbar_vn : vecNorm (h_bar - constσ) ≤ Real.sqrt (m : ℝ) * B_h := by
        rw [hbar_sub]
        refine (vecNorm_add_le _ _).trans ?_
        rw [vecNorm_smul, vecNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith
      rw [← sq_vecNorm]
      exact (pow_le_pow_left₀ (vecNorm_nonneg _) hbar_vn 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hm_pos.le])
    have hQ_bar : vecNorm (Qᵀ *ᵥ (h_bar - constσ)) ≤ B_val := by
      rw [hbar_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      refine (vecNorm_add_le _ _).trans ?_
      rw [vecNorm_smul, vecNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [(hh a).2.1, (hh a).2.2.2]
    rcases hz with rfl | rfl | rfl
    · exact preact_active_and_tail_of_vec W hz_star hm W_0 Δ_res U_coh Q b_t (h_pos a)
        V_mat C_mat hBres hBh hop hres hZ0 hZ_tail hC_mat hbt (hh a).1 (hh a).2.1 hρ
    · exact preact_active_and_tail_of_vec W hz_star hm W_0 Δ_res U_coh Q b_t (h_neg a)
        V_mat C_mat hBres hBh hop hres hZ0 hZ_tail hC_mat hbt (hh a).2.2.1 (hh a).2.2.2 hρ
    · rw [hz_bar_eq]
      exact preact_active_and_tail_of_vec W hz_star hm W_0 Δ_res U_coh Q b_t h_bar
        V_mat C_mat hBres hBh hop hres hZ0 hZ_tail hC_mat hbt hh_bar hQ_bar hρ
  · intro a Δh H_coh z_pos z_neg z_bar Δz σ_diff S_neg U_bar M_half M_full
    obtain ⟨_, _, _, _, _, _, hWt_dot, hres_dot⟩ := hpartA a
    have hΔz_vec : Δz = W_t *ᵥ Δh := by
      ext i
      have hrew : Δh = (1 / 2 : ℝ) • (h_pos a - h_neg a) := by
        ext j; change Δh j = (1 / 2 : ℝ) * (h_pos a j - h_neg a j); dsimp [Δh]; ring
      rw [hrew, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub, Pi.sub_apply]
      dsimp [Δz, z_pos, z_neg]; ring
    have hsib : ∀ i : Fin m, 0 ≤ siblingSymSecant W (z_bar i) (Δz i) ∧
        siblingSymSecant W (z_bar i) (Δz i) ≤ W.L_σ ∧
        σ_diff i = siblingSymSecant W (z_bar i) (Δz i) * Δz i := fun i => by
      have hbd : 0 ≤ siblingSymSecant W (z_bar i) (Δz i) ∧
          siblingSymSecant W (z_bar i) (Δz i) ≤ W.L_σ := by
        rw [siblingSymSecant_eq_chordSecant]; exact chordSecant_bounds W _ _
      have hzp : z_pos i = z_bar i + Δz i := by dsimp [z_bar, Δz]; ring
      have hzn : z_neg i = z_bar i - Δz i := by dsimp [z_bar, Δz]; ring
      refine ⟨hbd.1, hbd.2, ?_⟩
      dsimp [σ_diff]; rw [hzp, hzn, sibling_diff_eq_symSecant]; ring
    have h_weff : ∀ w_eff : ℝ, 0 ≤ w_eff → w_eff ≤ W.L_σ →
        let S_low := Finset.univ.filter (fun i : Fin m => siblingSymSecant W (z_bar i) (Δz i) < w_eff)
        w_eff * (v_next a ⬝ᵥ ((W_0 + U_coh * Qᵀ) *ᵥ H_coh))
          - w_eff * (vecNorm (v_next a) * B_res * vecNorm Δh)
          - w_eff * ∑ i ∈ S_low, |v_next a i * Δz i|
          - (W.L_σ - w_eff) * ∑ i ∈ S_neg, |v_next a i * Δz i|
          ≤ v_next a ⬝ᵥ σ_diff := by
      intro w_eff hw0 _hwL S_low
      have hraw := sibling_w_eff_transfer (v_next a) Δz σ_diff
        (fun i => siblingSymSecant W (z_bar i) (Δz i)) (w_eff := w_eff) hsib
      dsimp only at hraw
      have hlin : v_next a ⬝ᵥ ((W_0 + U_coh * Qᵀ) *ᵥ H_coh) -
          vecNorm (v_next a) * B_res * vecNorm Δh ≤ v_next a ⬝ᵥ Δz := by
        rw [hΔz_vec, hWt_dot]; linarith [(abs_le.mp hres_dot).1]
      linarith [mul_le_mul_of_nonneg_left hlin hw0]
    have h_half : (Δ_star / 2) * ∑ i ∈ M_half, |v_next a i| -
        W.L_σ * ∑ i ∈ S_neg, |v_next a i * Δz i| ≤ v_next a ⬝ᵥ σ_diff :=
      sibling_macro_subset_transfer (v_next a) Δz σ_diff
        (fun i => siblingSymSecant W (z_bar i) (Δz i)) hsib M_half fun i hi => by
          have hm1 := Finset.mem_filter.mp hi
          have hzp : z_pos i = z_bar i + Δz i := by dsimp [z_bar, Δz]; ring
          have hzn : z_neg i = z_bar i - Δz i := by dsimp [z_bar, Δz]; ring
          refine ⟨hm1.2.2, ?_⟩; dsimp [σ_diff]; rw [hzp, hzn]
          exact (m2_active_ball_contrasts W hz_star (Finset.mem_filter.mp hm1.1).2).1 hm1.2.1
    have h_full : Δ_star * ∑ i ∈ M_full, |v_next a i| -
        W.L_σ * ∑ i ∈ S_neg, |v_next a i * Δz i| ≤ v_next a ⬝ᵥ σ_diff :=
      sibling_macro_subset_transfer (v_next a) Δz σ_diff
        (fun i => siblingSymSecant W (z_bar i) (Δz i)) hsib M_full fun i hi => by
          have hm1 := Finset.mem_filter.mp hi
          have hzp : z_pos i = z_bar i + Δz i := by dsimp [z_bar, Δz]; ring
          have hzn : z_neg i = z_bar i - Δz i := by dsimp [z_bar, Δz]; ring
          refine ⟨hm1.2.2, ?_⟩; dsimp [σ_diff]; rw [hzp, hzn]
          exact (m2_active_ball_contrasts W hz_star (Finset.mem_filter.mp hm1.1).2).2 hm1.2.1
    exact ⟨hsib, h_weff, h_half, h_full⟩


end
end Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetFlow
