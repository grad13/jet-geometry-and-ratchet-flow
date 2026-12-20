module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.BregmanLipschitzCell
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.SpatialFilteringAnisotropic
public import Paper.Chapters.Ch15_SpacetimeRatchetClosure.ResidualChannelPreservation

/-!
# `Paper.Chapters.Ch15_SpacetimeRatchetClosure.ResidualDepthBypass`

Arbitrary-depth (`L ≥ 2`) leaky-skip residual depth bypass with minimal hypotheses
(pure-`(M2)`, limit-purged, `0 sorry`, `0` duplicated proofs), composing
`Wall2/BregmanLipschitzCell`, `Wall2/SpatialFilteringAnisotropic`, and
`Ch15_SpacetimeRatchetClosure/ResidualChannelPreservation`:
1. **Section 1**: Depth-`L` leaky-skip (`α_skip ∈ (0, 1)`, `β_res > 0`) pullback coercivity &
   `L`-uniform envelopes (`leaky_skip_pullback_coercivity_and_uniform_envelopes`,
   `prod_uniform_envelope_of_step_le`, `leaky_skip_stage_uniform_lipschitz_envelope`).
2. **Section 2**: `skipSpatialChainEval` and multi-layer `K_ζ`-cone geometric distortion contraction
   `(c_trans / lam_coh)^{2(L-1)}` with ZERO `U_coh` norm cap.
3. **Section 3**: Wall-2 intra-cell enclosure composition for arbitrary depth `L ≥ 2`
   (`leaky_skip_bregman_uniform_wall2_enclosure`, `skipSpatialChain_cone_wall2_snr_enclosure`).
-/

@[expose] public section
namespace Paper.Chapters.Ch15_SpacetimeRatchetClosure.ResidualDepthBypass

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.JetGeometry.TransportBounds (cLinSeg)
open Paper.Chapters.Ch15_SpacetimeRatchetClosure.ResidualChannelPreservation (residual_channel_preservation_vs_plain_decay)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain (spatialLayerAct)
open Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
  (skipStageHiddenEval skipStageNetworkEval skipStageNetwork_lipschitz_of_op
   skip_stage_bregman_effective_lipschitz_intra_cell_enclosure skipSpatialLayerAct
   skipSpatialLayerAct_anisotropic_contraction stopped_predictor_scale_invariant_snr_risk_ceiling)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Depth-`L` Leaky-Skip Pullback Coercivity & `L`-Uniform Envelopes -/

private lemma cLinSeg_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : ℝ) (J_norm : ℕ → V →L[ℝ] V) (a len : ℕ) :
    cLinSeg (fun m => α • J_norm m) a len = α ^ len • cLinSeg J_norm a len := by
  induction len with
  | zero => simp [cLinSeg]
  | succ len ih =>
    simp only [cLinSeg, ih, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, pow_succ]

/-- **Depth-`L` Leaky-Skip (`α_skip ∈ (0, 1)`, `β_res > 0`) Pullback Coercivity & `L`-Uniform Envelopes**:
Composes `residual_channel_preservation_vs_plain_decay` on `J m = α_skip • id + β_res • A m`
(`J_norm m = id + (β_res / α_skip) • A m`). -/
theorem leaky_skip_pullback_coercivity_and_uniform_envelopes
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : ℕ → V →L[ℝ] V →L[ℝ] V) (J A : ℕ → V →L[ℝ] V)
    {α_skip β_res : ℝ} (hα0 : 0 < α_skip) (hα1 : α_skip < 1) (hβ : 0 < β_res)
    (hJ : ∀ m, J m = α_skip • ContinuousLinearMap.id ℝ V + β_res • A m) :
    let A_norm : ℕ → V →L[ℝ] V := fun m => (β_res / α_skip) • A m
    let J_norm : ℕ → V →L[ℝ] V := fun m => ContinuousLinearMap.id ℝ V + A_norm m
    (∀ a len, cLinSeg J a len = α_skip ^ len • cLinSeg J_norm a len) ∧
    (∀ a len ε δ, (β_res / α_skip) * (∑ m ∈ Finset.Ico a (a + len), ‖A m‖) ≤ ε →
      Real.exp ε - 1 ≤ δ → ‖cLinSeg J_norm a len - ContinuousLinearMap.id ℝ V‖ ≤ δ ∧
      (∀ w : V, ((1 - δ) * ‖w‖ ≤ ‖cLinSeg J_norm a len w‖ ∧ ‖cLinSeg J_norm a len w‖ ≤ (1 + δ) * ‖w‖) ∧
        ((1 - δ) * α_skip ^ len * ‖w‖ ≤ ‖cLinSeg J a len w‖ ∧
          ‖cLinSeg J a len w‖ ≤ (1 + δ) * α_skip ^ len * ‖w‖ ∧ ‖cLinSeg J a len w‖ ≤ (1 + δ) * ‖w‖))) ∧
    (∀ L M_A ε δ, (∀ m, m < L → ‖A m‖ ≤ M_A) → β_res * (L : ℝ) * M_A ≤ α_skip * ε → Real.exp ε - 1 ≤ δ →
      (∀ a len, a + len ≤ L → ∀ w : V,
        (1 - δ) * ‖w‖ ≤ ‖cLinSeg J_norm a len w‖ ∧ ‖cLinSeg J_norm a len w‖ ≤ (1 + δ) * ‖w‖ ∧
        ‖cLinSeg J a len w‖ ≤ (1 + δ) * ‖w‖) ∧
      (∀ l, l < L → ∀ u v : V,
        ‖cLinSeg J_norm (l + 1) (L - 1 - l) (Q l (cLinSeg J_norm 0 l u) (cLinSeg J_norm 0 l v)) - Q l u v‖ ≤
          ((1 + δ) ^ 3 - 1) * ‖Q l‖ * ‖u‖ * ‖v‖)) := by
  intro A_norm J_norm
  have hJ_eq : J = fun m => α_skip • J_norm m := funext fun m => by
    dsimp [J_norm, A_norm]; rw [hJ m, smul_add, smul_smul, mul_div_cancel₀ _ hα0.ne']
  have hfac : ∀ a len, cLinSeg J a len = α_skip ^ len • cLinSeg J_norm a len := fun a len => by
    rw [hJ_eq]; exact cLinSeg_smul α_skip J_norm a len
  have hres := (residual_channel_preservation_vs_plain_decay Q).2 J_norm A_norm (fun _ => rfl)
  have hsum_eq : ∀ S : Finset ℕ, ∑ m ∈ S, ‖A_norm m‖ = (β_res / α_skip) * ∑ m ∈ S, ‖A m‖ := fun S => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [A_norm]; rw [norm_smul, Real.norm_of_nonneg (div_pos hβ hα0).le]
  have hseg_unif : ∀ a len ε δ, (β_res / α_skip) * (∑ m ∈ Finset.Ico a (a + len), ‖A m‖) ≤ ε →
      Real.exp ε - 1 ≤ δ → ‖cLinSeg J_norm a len - ContinuousLinearMap.id ℝ V‖ ≤ δ ∧
      (∀ w : V, ((1 - δ) * ‖w‖ ≤ ‖cLinSeg J_norm a len w‖ ∧ ‖cLinSeg J_norm a len w‖ ≤ (1 + δ) * ‖w‖) ∧
        ((1 - δ) * α_skip ^ len * ‖w‖ ≤ ‖cLinSeg J a len w‖ ∧
          ‖cLinSeg J a len w‖ ≤ (1 + δ) * α_skip ^ len * ‖w‖ ∧ ‖cLinSeg J a len w‖ ≤ (1 + δ) * ‖w‖)) :=
    fun a len ε δ hsum hδ => by
      have hsum' : ∑ m ∈ Finset.Ico a (a + len), ‖A_norm m‖ ≤ ε := by rwa [hsum_eq]
      have hsub := (hres.1 a len ε hsum').2.trans hδ
      have hδ_nn : 0 ≤ δ := (norm_nonneg _).trans hsub
      refine ⟨hsub, fun w => ?_⟩
      have htw := hres.2.1 a len ε δ hsum' hδ w
      have hnorm : ‖cLinSeg J a len w‖ = α_skip ^ len * ‖cLinSeg J_norm a len w‖ := by
        rw [hfac a len, FunLike.coe_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (pow_nonneg hα0.le len)]
      have hup : ‖cLinSeg J a len w‖ ≤ (1 + δ) * α_skip ^ len * ‖w‖ := by
        rw [hnorm]; exact (mul_le_mul_of_nonneg_left htw.2 (pow_nonneg hα0.le len)).trans_eq (by ring)
      have h1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hα0.le hα1.le : α_skip ^ len ≤ 1) (by linarith : 0 ≤ 1 + δ)
      rw [mul_one] at h1
      refine ⟨htw, ?_, hup, hup.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg w))⟩
      rw [hnorm]; exact (mul_le_mul_of_nonneg_left htw.1 (pow_nonneg hα0.le len)).trans_eq' (by ring)
  refine ⟨hfac, hseg_unif, fun L M_A ε δ hMA hscale hδ => ?_⟩
  have htot_raw : (β_res / α_skip) * ∑ m ∈ Finset.range L, ‖A m‖ ≤ ε := by
    have h1 : ∑ m ∈ Finset.range L, ‖A m‖ ≤ (L : ℝ) * M_A :=
      (Finset.sum_le_sum fun m hm => hMA m (Finset.mem_range.mp hm)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    refine (mul_le_mul_of_nonneg_left h1 (div_pos hβ hα0).le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hα0]; linarith
  have htot : ∑ m ∈ Finset.range L, ‖A_norm m‖ ≤ ε := by rwa [hsum_eq]
  refine ⟨fun a len halen w => ?_, fun l hl u v => hres.2.2.1 L l ε δ hl htot hδ u v⟩
  have hsub : Finset.Ico a (a + len) ⊆ Finset.range L := fun m hm =>
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 halen)
  have hseg : (β_res / α_skip) * ∑ m ∈ Finset.Ico a (a + len), ‖A m‖ ≤ ε :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _)
      (div_pos hβ hα0).le).trans htot_raw
  have h := (hseg_unif a len ε δ hseg hδ).2 w
  exact ⟨h.1.1, h.1.2, h.2.2.2⟩

/-- Elementary `L`-uniform product envelope: `∏ ℓ < L, ρ ℓ ≤ (1 + c / L) ^ L`
whenever `0 ≤ ρ ℓ ≤ 1 + c / L`. -/
lemma prod_uniform_envelope_of_step_le (L : ℕ) (_hL : 1 ≤ L) (ρ : ℕ → ℝ) {c : ℝ}
    (hρ_nn : ∀ ℓ, ℓ < L → 0 ≤ ρ ℓ) (hρ_le : ∀ ℓ, ℓ < L → ρ ℓ ≤ 1 + c / (L : ℝ)) :
    ∏ ℓ ∈ Finset.range L, ρ ℓ ≤ (1 + c / (L : ℝ)) ^ L := by
  calc ∏ ℓ ∈ Finset.range L, ρ ℓ
      ≤ ∏ _ℓ ∈ Finset.range L, (1 + c / (L : ℝ)) :=
        Finset.prod_le_prod₀ (fun ℓ hℓ => hρ_nn ℓ (Finset.mem_range.mp hℓ)) fun ℓ hℓ =>
          hρ_le ℓ (Finset.mem_range.mp hℓ)
    _ = (1 + c / (L : ℝ)) ^ L := by simp [Finset.prod_const]

/-- **`L`-Uniform Effective Lipschitz Envelope for Leaky-Skip `skipStageNetworkEval`**. -/
theorem leaky_skip_stage_uniform_lipschitz_envelope (W : OrderKJetMotherWavelet) {m : ℕ → ℕ} {C : ℕ} (L τ : ℕ) (hL : 1 ≤ L)
    {α_skip β_res c_res G_out0 B_Δ_out : ℝ} (hα0 : 0 < α_skip) (hβ : 0 < β_res) (hGout0 : 0 ≤ G_out0) (hBΔout : 0 ≤ B_Δ_out)
    (S_skip : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ) (A_lay : ∀ ℓ : ℕ, ℕ → Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) (W_out : ℕ → Matrix (Fin C) (Fin (m L)) ℝ) (b_out : Fin C → ℝ)
    {S_op G_0 B_Δ : ℕ → ℝ} (hSop : ∀ ℓ, ℓ < L → 0 ≤ S_op ℓ) (hG0 : ∀ ℓ, ℓ < L → 0 ≤ G_0 ℓ) (hBΔ : ∀ ℓ, ℓ < L → 0 ≤ B_Δ ℓ)
    (hS_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (S_skip ℓ *ᵥ u) ≤ S_op ℓ * vecNorm u)
    (hW0_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_lay ℓ 0 *ᵥ u) ≤ (β_res * G_0 ℓ) * vecNorm u)
    (hΔ_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm ((A_lay ℓ τ - A_lay ℓ 0) *ᵥ u) ≤ B_Δ ℓ * vecNorm u)
    (hWout0_op : ∀ u : Fin (m L) → ℝ, vecNorm (W_out 0 *ᵥ u) ≤ G_out0 * vecNorm u)
    (hΔout_op : ∀ u : Fin (m L) → ℝ, vecNorm ((W_out τ - W_out 0) *ᵥ u) ≤ B_Δ_out * vecNorm u)
    (hunif : ∀ ℓ, ℓ < L → α_skip * S_op ℓ + W.L_σ * (β_res * G_0 ℓ + B_Δ ℓ) ≤ 1 + c_res / (L : ℝ)) (x₁ x₂ : Fin (m 0) → ℝ) :
    let L_eff : ℝ := (G_out0 + B_Δ_out) * ∏ ℓ ∈ Finset.range L, (|α_skip| * S_op ℓ + W.L_σ * (β_res * G_0 ℓ + B_Δ ℓ))
    let L_unif : ℝ := (G_out0 + B_Δ_out) * (1 + c_res / (L : ℝ)) ^ L
    L_eff ≤ L_unif ∧ vecNorm (skipStageNetworkEval W L (fun _ => α_skip) S_skip (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out x₁ -
        skipStageNetworkEval W L (fun _ => α_skip) S_skip (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out x₂) ≤ L_unif * vecNorm (x₁ - x₂) := by
  intro L_eff L_unif
  have hlip := skipStageNetwork_lipschitz_of_op W L τ (fun _ => α_skip) S_skip A_lay b_lay W_out b_out (S_op := S_op)
    (G_0 := fun ℓ => β_res * G_0 ℓ) (B_Δ := B_Δ) hSop (fun ℓ hℓ => mul_nonneg hβ.le (hG0 ℓ hℓ)) hBΔ hGout0 hBΔout hS_op hW0_op hΔ_op hWout0_op hΔout_op x₁ x₂
  have hprod_le :
      ∏ ℓ ∈ Finset.range L, (|α_skip| * S_op ℓ + W.L_σ * (β_res * G_0 ℓ + B_Δ ℓ)) ≤
        (1 + c_res / (L : ℝ)) ^ L :=
    prod_uniform_envelope_of_step_le L hL _ (fun ℓ hℓ => add_nonneg (mul_nonneg (abs_nonneg _) (hSop ℓ hℓ))
      (mul_nonneg W.hL_pos.le (add_nonneg (mul_nonneg hβ.le (hG0 ℓ hℓ)) (hBΔ ℓ hℓ)))) (fun ℓ hℓ => by rw [abs_of_pos hα0]; exact hunif ℓ hℓ)
  have hLeff_le : L_eff ≤ L_unif := mul_le_mul_of_nonneg_left hprod_le (add_nonneg hGout0 hBΔout)
  exact ⟨hLeff_le, hlip.trans (mul_le_mul_of_nonneg_right hLeff_le (vecNorm_nonneg _))⟩

/-! ## Section 2 — `skipSpatialChainEval` & `K_ζ`-Cone Geometric Distortion Contraction -/

/-- Depth-`ℓ` leaky-skip spatial `(M2)` feature map iterating `skipSpatialLayerAct`. -/
def skipSpatialChainEval (W : OrderKJetMotherWavelet) {m : ℕ → ℕ} {r_task : ℕ} (α_skip : ℕ → ℝ)
    (S_skip W_0 Δ_res : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ) (U_coh : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin r_task) ℝ)
    (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ) (b_t : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) (h₀ : Fin (m 0) → ℝ) : ∀ ℓ : ℕ, Fin (m ℓ) → ℝ
  | 0 => h₀
  | ℓ + 1 => skipSpatialLayerAct W (α_skip ℓ) (S_skip ℓ) (W_0 ℓ) (Δ_res ℓ) (U_coh ℓ) (Q ℓ) (b_t ℓ)
      (skipSpatialChainEval W α_skip S_skip W_0 Δ_res U_coh Q b_t h₀ ℓ)

/-- Exact identity bridging `skipSpatialChainEval` to `skipStageHiddenEval`. -/
lemma skipSpatialChainEval_eq_skipStageHiddenEval (W : OrderKJetMotherWavelet) {m : ℕ → ℕ} {r_task : ℕ} (α_skip : ℕ → ℝ)
    (S_skip W_0 Δ_res : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ) (U_coh : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin r_task) ℝ)
    (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ) (b_t : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) (h₀ : Fin (m 0) → ℝ) (ℓ : ℕ) :
    skipSpatialChainEval W α_skip S_skip W_0 Δ_res U_coh Q b_t h₀ ℓ =
      skipStageHiddenEval W α_skip S_skip (fun k => W_0 k + U_coh k * (Q k)ᵀ + Δ_res k) b_t h₀ ℓ := by
  induction ℓ with | zero => rfl | succ ℓ ih => ext i; simp [skipSpatialChainEval, skipStageHiddenEval, skipSpatialLayerAct, spatialLayerAct, ih]

/-- Orthogonal transverse projection `P_⊥(u) = u - Q *ᵥ (Qᵀ *ᵥ u)`. -/
def orthPerp {m r_task : ℕ} (Q : Matrix (Fin m) (Fin r_task) ℝ) (u : Fin m → ℝ) : Fin m → ℝ := u - Q *ᵥ (Qᵀ *ᵥ u)

/-- **`K_ζ`-Distortion Cone**: transverse-to-coherent ratio `‖P_⊥(u)‖₂ ≤ ζ ‖Qᵀ u‖₂`. -/
def InDistortionCone {m r_task : ℕ} (Q : Matrix (Fin m) (Fin r_task) ℝ) (ζ : ℝ) (u : Fin m → ℝ) : Prop :=
  vecNorm (orthPerp Q u) ≤ ζ * vecNorm (Qᵀ *ᵥ u)

/-- Exact vector Pythagoras `‖u‖₂² = ‖Qᵀ u‖₂² + ‖P_⊥(u)‖₂²` and projection contraction for `Qᵀ * Q = 1`. -/
lemma orthPerp_pythagoras {m r_task : ℕ} (Q : Matrix (Fin m) (Fin r_task) ℝ) (hQ : Qᵀ * Q = 1) (u : Fin m → ℝ) :
    Qᵀ *ᵥ orthPerp Q u = 0 ∧ vecNormSq u = vecNormSq (Qᵀ *ᵥ u) + vecNormSq (orthPerp Q u) ∧
    vecNorm (orthPerp Q u) ≤ vecNorm u := by
  have hker : Qᵀ *ᵥ orthPerp Q u = 0 := by
    unfold orthPerp; rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, sub_self]
  have hpar_sq : (Q *ᵥ (Qᵀ *ᵥ u)) ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ u)) = (Qᵀ *ᵥ u) ⬝ᵥ (Qᵀ *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have horth : (Q *ᵥ (Qᵀ *ᵥ u)) ⬝ᵥ orthPerp Q u = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hker, zero_dotProduct]
  have hdot : u ⬝ᵥ u = (Qᵀ *ᵥ u) ⬝ᵥ (Qᵀ *ᵥ u) + orthPerp Q u ⬝ᵥ orthPerp Q u := by
    have hsplit : u = Q *ᵥ (Qᵀ *ᵥ u) + orthPerp Q u := by unfold orthPerp; abel
    nth_rw 1 2 [hsplit]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hpar_sq, horth, dotProduct_comm (orthPerp Q u), horth]; ring
  have hpyth : vecNormSq u = vecNormSq (Qᵀ *ᵥ u) + vecNormSq (orthPerp Q u) := by
    simpa [vecNormSq, dotProduct, sq] using hdot
  exact ⟨hker, hpyth, Real.sqrt_le_sqrt (by linarith [vecNormSq_nonneg (Qᵀ *ᵥ u)])⟩

/-- **1-Stage `K_ζ`-Cone Contraction Across `skipSpatialLayerAct` (ZERO `U_coh` Norm Cap!)**. -/
theorem skipSpatialLayerAct_cone_contraction_step
    (W : OrderKJetMotherWavelet) {m₁ m₂ r_task : ℕ}
    (α_skip : ℝ) (S_skip W_0 Δ_res : Matrix (Fin m₂) (Fin m₁) ℝ) (U_coh : Matrix (Fin m₂) (Fin r_task) ℝ)
    (Q₁ : Matrix (Fin m₁) (Fin r_task) ℝ) (Q₂ : Matrix (Fin m₂) (Fin r_task) ℝ) (b_t : Fin m₂ → ℝ)
    {S_op σ_hid B_res lam_coh : ℝ} (hSop : 0 ≤ S_op) (hσ : 0 ≤ σ_hid) (hBres : 0 ≤ B_res) (hlam : 0 < lam_coh)
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1)
    (hS : ∀ u : Fin m₁ → ℝ, vecNorm (S_skip *ᵥ u) ≤ S_op * vecNorm u)
    (hop : ∀ u : Fin m₁ → ℝ, vecNorm (W_0 *ᵥ u) ≤ 4 * σ_hid * vecNorm u)
    (hres : frobSq Δ_res ≤ B_res ^ 2) (h₁ h₂ : Fin m₁ → ℝ)
    (hcoh_inv : let f := skipSpatialLayerAct W α_skip S_skip W_0 Δ_res U_coh Q₁ b_t
      orthPerp Q₂ (f (h₂ + Q₁ *ᵥ (Q₁ᵀ *ᵥ (h₁ - h₂))) - f h₂) = 0)
    (hcoh_gain : let f := skipSpatialLayerAct W α_skip S_skip W_0 Δ_res U_coh Q₁ b_t
      lam_coh * vecNorm (Q₁ᵀ *ᵥ (h₁ - h₂)) ≤ vecNorm (Q₂ᵀ *ᵥ (f h₁ - f h₂))) :
    let f := skipSpatialLayerAct W α_skip S_skip W_0 Δ_res U_coh Q₁ b_t
    let c_trans : ℝ := |α_skip| * S_op + W.L_σ * (4 * σ_hid + B_res)
    vecNorm (orthPerp Q₂ (f h₁ - f h₂)) ≤ c_trans * vecNorm (orthPerp Q₁ (h₁ - h₂)) ∧
    (∀ ζ : ℝ, 0 ≤ ζ → InDistortionCone Q₁ ζ (h₁ - h₂) →
      InDistortionCone Q₂ ((c_trans / lam_coh) * ζ) (f h₁ - f h₂)) := by
  intro f c_trans
  let h_mid : Fin m₁ → ℝ := h₂ + Q₁ *ᵥ (Q₁ᵀ *ᵥ (h₁ - h₂))
  have hdiff_mid : h₁ - h_mid = orthPerp Q₁ (h₁ - h₂) := by
    ext i; simp only [h_mid, orthPerp, Pi.sub_apply, Pi.add_apply]; ring
  have hker_mid : Q₁ᵀ *ᵥ (h₁ - h_mid) = 0 := by rw [hdiff_mid]; exact (orthPerp_pythagoras Q₁ hQ₁ (h₁ - h₂)).1
  have hperp_eq : orthPerp Q₂ (f h₁ - f h₂) = orthPerp Q₂ (f h₁ - f h_mid) := by
    have hadd : orthPerp Q₂ (f h₁ - f h₂) = orthPerp Q₂ (f h₁ - f h_mid) + orthPerp Q₂ (f h_mid - f h₂) := by
      unfold orthPerp; rw [show f h₁ - f h₂ = (f h₁ - f h_mid) + (f h_mid - f h₂) by abel,
        Matrix.mulVec_add, Matrix.mulVec_add]; abel
    rw [hadd, hcoh_inv, add_zero]
  have haniso := skipSpatialLayerAct_anisotropic_contraction W α_skip S_skip W_0 Δ_res U_coh Q₁ b_t
    (S_op := S_op) (σ_hid := σ_hid) (B_res := B_res) (B_coh := Real.sqrt (frobSq U_coh))
    hσ hBres (Real.sqrt_nonneg _) hS hop hres (fun v => mat_mulVec_norm_le_frob U_coh v) h₁ h_mid
  have hzero_vn : vecNorm (Q₁ᵀ *ᵥ (h₁ - h_mid)) = 0 := by rw [hker_mid]; simp [vecNorm, vecNormSq]
  dsimp only at haniso
  rw [hzero_vn, mul_zero, add_zero, hdiff_mid] at haniso
  have htrans : vecNorm (orthPerp Q₂ (f h₁ - f h₂)) ≤ c_trans * vecNorm (orthPerp Q₁ (h₁ - h₂)) := by
    rw [hperp_eq]; exact ((orthPerp_pythagoras Q₂ hQ₂ (f h₁ - f h_mid)).2.2).trans haniso
  have hct_nn : 0 ≤ c_trans := add_nonneg (mul_nonneg (abs_nonneg _) hSop) (mul_nonneg W.hL_pos.le (by linarith))
  refine ⟨htrans, fun ζ hζ hcone => ?_⟩
  unfold InDistortionCone at hcone ⊢
  calc vecNorm (orthPerp Q₂ (f h₁ - f h₂))
      ≤ c_trans * vecNorm (orthPerp Q₁ (h₁ - h₂)) := htrans
    _ ≤ c_trans * (ζ * vecNorm (Q₁ᵀ *ᵥ (h₁ - h₂))) := mul_le_mul_of_nonneg_left hcone hct_nn
    _ = (c_trans / lam_coh) * ζ * (lam_coh * vecNorm (Q₁ᵀ *ᵥ (h₁ - h₂))) := by field_simp [hlam.ne']
    _ ≤ (c_trans / lam_coh) * ζ * vecNorm (Q₂ᵀ *ᵥ (f h₁ - f h₂)) :=
        mul_le_mul_of_nonneg_left hcoh_gain (mul_nonneg (div_nonneg hct_nn hlam.le) hζ)

/-- **Multi-Layer `K_ζ`-Cone Geometric Distortion Contraction `(c_trans / lam_coh)^{2(L-1)}`** (`L ≥ 2`). -/
theorem skipSpatialChainEval_cone_distortion_contraction (W : OrderKJetMotherWavelet) {m : ℕ → ℕ} {r_task : ℕ} (L : ℕ) (hL : 2 ≤ L)
    (α_skip : ℕ → ℝ) (S_skip W_0 Δ_res : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ) (U_coh : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin r_task) ℝ)
    (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ) (b_t : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) {S_op σ_hid B_res : ℕ → ℝ} {c_trans lam_coh : ℝ}
    (hSop : ∀ ℓ, 1 ≤ ℓ → ℓ < L → 0 ≤ S_op ℓ) (hσ : ∀ ℓ, 1 ≤ ℓ → ℓ < L → 0 ≤ σ_hid ℓ) (hBres : ∀ ℓ, 1 ≤ ℓ → ℓ < L → 0 ≤ B_res ℓ)
    (hct_le : ∀ ℓ, 1 ≤ ℓ → ℓ < L → |α_skip ℓ| * S_op ℓ + W.L_σ * (4 * σ_hid ℓ + B_res ℓ) ≤ c_trans)
    (hlam : 0 < lam_coh) (hQ : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → (Q ℓ)ᵀ * Q ℓ = 1)
    (hS : ∀ ℓ, 1 ≤ ℓ → ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (S_skip ℓ *ᵥ u) ≤ S_op ℓ * vecNorm u)
    (hop : ∀ ℓ, 1 ≤ ℓ → ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (W_0 ℓ *ᵥ u) ≤ 4 * σ_hid ℓ * vecNorm u)
    (hres : ∀ ℓ, 1 ≤ ℓ → ℓ < L → frobSq (Δ_res ℓ) ≤ (B_res ℓ) ^ 2) (h₁ h₂ : Fin (m 0) → ℝ)
    (hcoh_inv : ∀ ℓ, 1 ≤ ℓ → ℓ < L → let eval := skipSpatialChainEval W α_skip S_skip W_0 Δ_res U_coh Q b_t
      let f := skipSpatialLayerAct W (α_skip ℓ) (S_skip ℓ) (W_0 ℓ) (Δ_res ℓ) (U_coh ℓ) (Q ℓ) (b_t ℓ)
      orthPerp (Q (ℓ + 1)) (f (eval h₂ ℓ + Q ℓ *ᵥ ((Q ℓ)ᵀ *ᵥ (eval h₁ ℓ - eval h₂ ℓ))) - f (eval h₂ ℓ)) = 0)
    (hcoh_gain : ∀ ℓ, 1 ≤ ℓ → ℓ < L → let eval := skipSpatialChainEval W α_skip S_skip W_0 Δ_res U_coh Q b_t
      lam_coh * vecNorm ((Q ℓ)ᵀ *ᵥ (eval h₁ ℓ - eval h₂ ℓ)) ≤ vecNorm ((Q (ℓ + 1))ᵀ *ᵥ (eval h₁ (ℓ + 1) - eval h₂ (ℓ + 1)))) :
    let eval := skipSpatialChainEval W α_skip S_skip W_0 Δ_res U_coh Q b_t; let Δh₁ := eval h₁ 1 - eval h₂ 1; let ΔhL := eval h₁ L - eval h₂ L
    vecNorm (orthPerp (Q L) ΔhL) ≤ c_trans ^ (L - 1) * vecNorm (orthPerp (Q 1) Δh₁) ∧
    lam_coh ^ (L - 1) * vecNorm ((Q 1)ᵀ *ᵥ Δh₁) ≤ vecNorm ((Q L)ᵀ *ᵥ ΔhL) ∧
    (∀ ζ : ℝ, 0 ≤ ζ → InDistortionCone (Q 1) ζ Δh₁ → InDistortionCone (Q L) ((c_trans / lam_coh) ^ (L - 1) * ζ) ΔhL ∧
      vecNormSq (orthPerp (Q L) ΔhL) ≤ (c_trans / lam_coh) ^ (2 * (L - 1)) * ζ ^ 2 * vecNormSq ((Q L)ᵀ *ᵥ ΔhL) ∧
      vecNormSq ΔhL ≤ (1 + (c_trans / lam_coh) ^ (2 * (L - 1)) * ζ ^ 2) * vecNormSq ((Q L)ᵀ *ᵥ ΔhL)) ∧
    (0 < vecNormSq ((Q 1)ᵀ *ᵥ Δh₁) → vecNormSq (orthPerp (Q L) ΔhL) / vecNormSq ((Q L)ᵀ *ᵥ ΔhL) ≤
      (c_trans / lam_coh) ^ (2 * (L - 1)) * (vecNormSq (orthPerp (Q 1) Δh₁) / vecNormSq ((Q 1)ᵀ *ᵥ Δh₁))) := by
  intro eval Δh₁ ΔhL
  have hct_nn : 0 ≤ c_trans := (add_nonneg (mul_nonneg (abs_nonneg _) (hSop 1 le_rfl (by omega)))
    (mul_nonneg W.hL_pos.le (by linarith [hσ 1 le_rfl (by omega), hBres 1 le_rfl (by omega)]))).trans
    (hct_le 1 le_rfl (by omega))
  have hind : ∀ k : ℕ, 1 + k ≤ L →
      vecNorm (orthPerp (Q (1 + k)) (eval h₁ (1 + k) - eval h₂ (1 + k))) ≤ c_trans ^ k * vecNorm (orthPerp (Q 1) Δh₁) ∧
      lam_coh ^ k * vecNorm ((Q 1)ᵀ *ᵥ Δh₁) ≤ vecNorm ((Q (1 + k))ᵀ *ᵥ (eval h₁ (1 + k) - eval h₂ (1 + k))) := by
    intro k; induction k with
    | zero => intro _; simp [Δh₁]
    | succ k ih =>
      intro hkL
      have h1k_ge : 1 ≤ 1 + k := by omega
      have h1k_lt : 1 + k < L := by omega
      have hprev := ih (by omega)
      have hstep := skipSpatialLayerAct_cone_contraction_step W (α_skip (1 + k)) (S_skip (1 + k))
        (W_0 (1 + k)) (Δ_res (1 + k)) (U_coh (1 + k)) (Q (1 + k)) (Q (1 + k + 1)) (b_t (1 + k))
        (hSop _ h1k_ge h1k_lt) (hσ _ h1k_ge h1k_lt) (hBres _ h1k_ge h1k_lt) hlam
        (hQ _ h1k_ge (by omega)) (hQ _ (by omega) hkL) (hS _ h1k_ge h1k_lt) (hop _ h1k_ge h1k_lt)
        (hres _ h1k_ge h1k_lt) (eval h₁ (1 + k)) (eval h₂ (1 + k)) (hcoh_inv _ h1k_ge h1k_lt) (hcoh_gain _ h1k_ge h1k_lt)
      have hidx : 1 + (k + 1) = (1 + k) + 1 := by omega
      refine ⟨?_, ?_⟩
      · rw [hidx]
        calc vecNorm (orthPerp (Q ((1 + k) + 1)) (eval h₁ ((1 + k) + 1) - eval h₂ ((1 + k) + 1)))
            ≤ c_trans * vecNorm (orthPerp (Q (1 + k)) (eval h₁ (1 + k) - eval h₂ (1 + k))) :=
              hstep.1.trans (mul_le_mul_of_nonneg_right (hct_le _ h1k_ge h1k_lt) (vecNorm_nonneg _))
          _ ≤ c_trans * (c_trans ^ k * vecNorm (orthPerp (Q 1) Δh₁)) := mul_le_mul_of_nonneg_left hprev.1 hct_nn
          _ = c_trans ^ (k + 1) * vecNorm (orthPerp (Q 1) Δh₁) := by rw [pow_succ]; ring
      · rw [hidx]
        calc lam_coh ^ (k + 1) * vecNorm ((Q 1)ᵀ *ᵥ Δh₁)
            = lam_coh * (lam_coh ^ k * vecNorm ((Q 1)ᵀ *ᵥ Δh₁)) := by rw [pow_succ]; ring
          _ ≤ lam_coh * vecNorm ((Q (1 + k))ᵀ *ᵥ (eval h₁ (1 + k) - eval h₂ (1 + k))) := mul_le_mul_of_nonneg_left hprev.2 hlam.le
          _ ≤ vecNorm ((Q ((1 + k) + 1))ᵀ *ᵥ (eval h₁ ((1 + k) + 1) - eval h₂ ((1 + k) + 1))) := hcoh_gain _ h1k_ge h1k_lt
  have h1L : 1 + (L - 1) = L := by omega
  obtain ⟨hT, hP⟩ := h1L ▸ hind (L - 1) (by omega)
  have hlam_p : 0 < lam_coh ^ (L - 1) := pow_pos hlam (L - 1)
  refine ⟨hT, hP, fun ζ hζ hcone => ?_, fun hpar1_pos => ?_⟩
  · have hconeL : InDistortionCone (Q L) ((c_trans / lam_coh) ^ (L - 1) * ζ) ΔhL := by
      unfold InDistortionCone at hcone ⊢
      calc vecNorm (orthPerp (Q L) ΔhL)
          ≤ c_trans ^ (L - 1) * vecNorm (orthPerp (Q 1) Δh₁) := hT
        _ ≤ c_trans ^ (L - 1) * (ζ * vecNorm ((Q 1)ᵀ *ᵥ Δh₁)) := mul_le_mul_of_nonneg_left hcone (pow_nonneg hct_nn _)
        _ = (c_trans / lam_coh) ^ (L - 1) * ζ * (lam_coh ^ (L - 1) * vecNorm ((Q 1)ᵀ *ᵥ Δh₁)) := by rw [div_pow]; field_simp [hlam_p.ne']
        _ ≤ (c_trans / lam_coh) ^ (L - 1) * ζ * vecNorm ((Q L)ᵀ *ᵥ ΔhL) :=
            mul_le_mul_of_nonneg_left hP (mul_nonneg (pow_nonneg (div_nonneg hct_nn hlam.le) _) hζ)
    have hsqL : vecNormSq (orthPerp (Q L) ΔhL) ≤ (c_trans / lam_coh) ^ (2 * (L - 1)) * ζ ^ 2 * vecNormSq ((Q L)ᵀ *ᵥ ΔhL) := by
      have hs := pow_le_pow_left₀ (vecNorm_nonneg _) hconeL 2
      rwa [sq_vecNorm, mul_pow, mul_pow, sq_vecNorm, ← pow_mul, mul_comm (L - 1) 2] at hs
    exact ⟨hconeL, hsqL, by linarith [(orthPerp_pythagoras (Q L) (hQ L (by omega) le_rfl) ΔhL).2.1]⟩
  · have hT_sq : vecNormSq (orthPerp (Q L) ΔhL) ≤ c_trans ^ (2 * (L - 1)) * vecNormSq (orthPerp (Q 1) Δh₁) := by
      have hs := pow_le_pow_left₀ (vecNorm_nonneg _) hT 2
      rwa [sq_vecNorm, mul_pow, sq_vecNorm, ← pow_mul, mul_comm (L - 1) 2] at hs
    have hP_sq : lam_coh ^ (2 * (L - 1)) * vecNormSq ((Q 1)ᵀ *ᵥ Δh₁) ≤ vecNormSq ((Q L)ᵀ *ᵥ ΔhL) := by
      have hs := pow_le_pow_left₀ (mul_nonneg hlam_p.le (vecNorm_nonneg _)) hP 2
      rwa [mul_pow, sq_vecNorm, sq_vecNorm, ← pow_mul, mul_comm (L - 1) 2] at hs
    have hden_pos : 0 < lam_coh ^ (2 * (L - 1)) * vecNormSq ((Q 1)ᵀ *ᵥ Δh₁) := mul_pos (pow_pos hlam _) hpar1_pos
    calc vecNormSq (orthPerp (Q L) ΔhL) / vecNormSq ((Q L)ᵀ *ᵥ ΔhL)
        ≤ (c_trans ^ (2 * (L - 1)) * vecNormSq (orthPerp (Q 1) Δh₁)) / vecNormSq ((Q L)ᵀ *ᵥ ΔhL) :=
          div_le_div_of_nonneg_right hT_sq (lt_of_lt_of_le hden_pos hP_sq).le
      _ ≤ (c_trans ^ (2 * (L - 1)) * vecNormSq (orthPerp (Q 1) Δh₁)) / (lam_coh ^ (2 * (L - 1)) * vecNormSq ((Q 1)ᵀ *ᵥ Δh₁)) :=
          div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hct_nn _) (vecNormSq_nonneg _)) hden_pos hP_sq
      _ = (c_trans / lam_coh) ^ (2 * (L - 1)) * (vecNormSq (orthPerp (Q 1) Δh₁) / vecNormSq ((Q 1)ᵀ *ᵥ Δh₁)) := by
          rw [div_pow]; field_simp [(pow_pos hlam _).ne', hpar1_pos.ne']

/-! ## Section 3 — Wall-2 Intra-Cell Enclosure Composition for Arbitrary Depth `L ≥ 2` -/

/-- **`L`-Uniform Leaky-Skip Bregman Wall-2 Intra-Cell Enclosure (`L ≥ 2`)**. -/
theorem leaky_skip_bregman_uniform_wall2_enclosure
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell] {m : ℕ → ℕ} {C : ℕ} (L τ : ℕ) (hL : 2 ≤ L)
    (W : OrderKJetMotherWavelet) (cellOf : X → A_cell) (π_X : X → ℝ) (feat : X → Fin (m 0) → ℝ)
    (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1) (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a)
    {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N') (ω : Fin N → X)
    {α_skip β_res c_res η B_loss G_out0 δ_cell : ℝ} {S_op G_0 : ℕ → ℝ} (hα0 : 0 < α_skip) (hβ : 0 < β_res) (hη : 0 ≤ η)
    (hSop : ∀ ℓ, ℓ < L → 0 ≤ S_op ℓ) (hG0 : ∀ ℓ, ℓ < L → 0 ≤ G_0 ℓ) (hGout0 : 0 ≤ G_out0)
    (S_skip : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ) (A_lay g_lay : ∀ ℓ : ℕ, ℕ → Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) (W_out g_out : ℕ → Matrix (Fin C) (Fin (m L)) ℝ) (b_out : Fin C → ℝ)
    (hstep_lay : ∀ ℓ, ℓ < L → ∀ t, t < τ → A_lay ℓ (t + 1) = A_lay ℓ t - η • g_lay ℓ t)
    (hstep_out : ∀ t, t < τ → W_out (t + 1) = W_out t - η • g_out t)
    (hbregman : ∑ t ∈ Finset.range τ, η * (frobSq (g_out t) + ∑ ℓ ∈ Finset.range L, frobSq (g_lay ℓ t)) ≤ B_loss)
    (hS_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (S_skip ℓ *ᵥ u) ≤ S_op ℓ * vecNorm u)
    (hW0_op : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_lay ℓ 0 *ᵥ u) ≤ (β_res * G_0 ℓ) * vecNorm u)
    (hWout0_op : ∀ u : Fin (m L) → ℝ, vecNorm (W_out 0 *ᵥ u) ≤ G_out0 * vecNorm u)
    (hunif : ∀ ℓ, ℓ < L → α_skip * S_op ℓ + W.L_σ * (β_res * G_0 ℓ + Real.sqrt (η * (τ : ℝ) * B_loss)) ≤ 1 + c_res / (L : ℝ))
    (x_rep : A_cell → X) (hrep : ∀ x : X, vecNorm (feat x - feat (x_rep (cellOf x))) ≤ δ_cell)
    (K : A_cell → A_cell → ℝ) (y_val : Fin C) {κ_pop K_max lam_pop γ_tr γ_test Δ_cell : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hΔ : 0 < Δ_cell) (hγ : γ_test + Δ_cell < γ_tr)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellDist cellOf π_X a * K a b)
    (hPoinc_pop : let f : X → Fin C → ℝ := fun x => skipStageNetworkEval W L (fun _ => α_skip) S_skip (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out (feat x)
      let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a); let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
      lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤ kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar)
    (hMargin : let f : X → Fin C → ℝ := fun x => skipStageNetworkEval W L (fun _ => α_skip) S_skip (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out (feat x)
      let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a); let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, empMeasure (cellOf ∘ ω) a * f_bar a c
      HasClassMargin f_mean_μ y_val γ_tr) :
    let B_disp : ℝ := Real.sqrt (η * (τ : ℝ) * B_loss)
    let L_unif : ℝ := (G_out0 + B_disp) * (1 + c_res / (L : ℝ)) ^ L
    let f : X → Fin C → ℝ := fun x => skipStageNetworkEval W L (fun _ => α_skip) S_skip (fun ℓ => A_lay ℓ τ) b_lay (W_out τ) b_out (feat x)
    let f_bar : A_cell → Fin C → ℝ := fun a => f (x_rep a); let E_intra := ∑ x : X, π_X x * vecSq (fun c => f x c - f_bar (cellOf x) c)
    let R_unif := (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
        ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K (empMeasure (cellOf ∘ ω)) f_bar) + (2 / Δ_cell ^ 2) * (L_unif ^ 2 * δ_cell ^ 2)
    (∀ x x' : X, vecNorm (f x - f x') ≤ L_unif * vecNorm (feat x - feat x')) ∧ E_intra ≤ L_unif ^ 2 * δ_cell ^ 2 ∧
    ∑ x : X, π_X x * marginErrInd (f x) y_val γ_test ≤ R_unif ∧
    ∑ ω' : Fin N' → X, prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (f x') y_val γ_test) ≤ R_unif := by
  intro B_disp L_unif f f_bar E_intra R_unif
  have hbase := skip_stage_bregman_effective_lipschitz_intra_cell_enclosure L τ W cellOf π_X feat
    hπX_nn hπX_sum hπ_cell_pos hN hN' ω (fun _ => α_skip) S_skip A_lay g_lay b_lay W_out g_out b_out
    (S_op := S_op) (G_0 := fun ℓ => β_res * G_0 ℓ) hη hSop (fun ℓ hℓ => mul_nonneg hβ.le (hG0 ℓ hℓ)) hGout0
    hstep_lay hstep_out hbregman hS_op hW0_op hWout0_op x_rep hrep K y_val
    hK_nn hKmax_nn hK_max hκ hlam hΔ hγ hgood hcov_pop hPoinc_pop hMargin
  set L_eff : ℝ := (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L, (|α_skip| * S_op ℓ + W.L_σ * (β_res * G_0 ℓ + B_disp))
  have hLeff_nn : 0 ≤ L_eff := mul_nonneg (add_nonneg hGout0 (Real.sqrt_nonneg _)) (Finset.prod_nonneg fun ℓ hℓ =>
    add_nonneg (mul_nonneg (abs_nonneg _) (hSop ℓ (Finset.mem_range.mp hℓ)))
      (mul_nonneg W.hL_pos.le (add_nonneg (mul_nonneg hβ.le (hG0 ℓ (Finset.mem_range.mp hℓ))) (Real.sqrt_nonneg _))))
  have hprod_le :
      ∏ ℓ ∈ Finset.range L, (|α_skip| * S_op ℓ + W.L_σ * (β_res * G_0 ℓ + B_disp)) ≤
        (1 + c_res / (L : ℝ)) ^ L :=
    prod_uniform_envelope_of_step_le L (by omega) _
      (fun ℓ hℓ => add_nonneg (mul_nonneg (abs_nonneg _) (hSop ℓ hℓ))
        (mul_nonneg W.hL_pos.le (add_nonneg (mul_nonneg hβ.le (hG0 ℓ hℓ)) (Real.sqrt_nonneg _))))
      (fun ℓ hℓ => by rw [abs_of_pos hα0]; exact hunif ℓ hℓ)
  have hLeff_le : L_eff ≤ L_unif := mul_le_mul_of_nonneg_left hprod_le (add_nonneg hGout0 (Real.sqrt_nonneg _))
  have hsq_le : L_eff ^ 2 * δ_cell ^ 2 ≤ L_unif ^ 2 * δ_cell ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hLeff_nn hLeff_le 2) (sq_nonneg _)
  have hR_le : (8 / (κ_pop * (γ_tr - Δ_cell - γ_test) ^ 2)) *
        ((4 + 6 * K_max / lam_pop) * kernelSelfDirichlet K (empMeasure (cellOf ∘ ω)) f_bar) +
      (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell ^ 2) ≤ R_unif :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ 2 / Δ_cell ^ 2))
  exact ⟨fun x x' => (hbase.1 x x').trans (mul_le_mul_of_nonneg_right hLeff_le (vecNorm_nonneg _)),
    hbase.2.1.trans hsq_le, hbase.2.2.1.trans hR_le, hbase.2.2.2.trans hR_le⟩

/-- **Wall-2 Scale-Invariant SNR Enclosure via `K_ζ`-Cone Geometric Distortion Contraction (`L ≥ 2`)**. -/
theorem skipSpatialChain_cone_wall2_snr_enclosure
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell] {r_task C L : ℕ} {m : ℕ → ℕ} (hL : 2 ≤ L)
    (W : OrderKJetMotherWavelet) (cellOf : X → A_cell) (π_X : X → ℝ) (feat : X → Fin (m 0) → ℝ)
    (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1) (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a)
    {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N') (A : (Fin N → X) → (X → Fin C → ℝ)) (ω : Fin N → X) (α_skip : ℕ → ℝ)
    (S_skip W_0 Δ_res : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ) (U_coh : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin r_task) ℝ)
    (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ) (b_t : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) (W_out : Matrix (Fin C) (Fin (m L)) ℝ)
    (b_out : Fin C → ℝ) (hA_lin : ∀ x : X, ∀ c : Fin C, A ω x c = (W_out *ᵥ skipSpatialChainEval W α_skip S_skip W_0 Δ_res U_coh Q b_t (feat x) L) c + b_out c)
    (x_rep : A_cell → X) {S_op σ_hid B_res : ℕ → ℝ} {c_trans lam_coh ζ : ℝ}
    (hSop : ∀ ℓ, 1 ≤ ℓ → ℓ < L → 0 ≤ S_op ℓ) (hσ : ∀ ℓ, 1 ≤ ℓ → ℓ < L → 0 ≤ σ_hid ℓ) (hBres : ∀ ℓ, 1 ≤ ℓ → ℓ < L → 0 ≤ B_res ℓ)
    (hct_le : ∀ ℓ, 1 ≤ ℓ → ℓ < L → |α_skip ℓ| * S_op ℓ + W.L_σ * (4 * σ_hid ℓ + B_res ℓ) ≤ c_trans)
    (hlam : 0 < lam_coh) (hζ : 0 ≤ ζ) (hQ : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → (Q ℓ)ᵀ * Q ℓ = 1)
    (hS : ∀ ℓ, 1 ≤ ℓ → ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (S_skip ℓ *ᵥ u) ≤ S_op ℓ * vecNorm u)
    (hop : ∀ ℓ, 1 ≤ ℓ → ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (W_0 ℓ *ᵥ u) ≤ 4 * σ_hid ℓ * vecNorm u)
    (hres : ∀ ℓ, 1 ≤ ℓ → ℓ < L → frobSq (Δ_res ℓ) ≤ (B_res ℓ) ^ 2)
    (hcone1 : ∀ x : X, let eval := skipSpatialChainEval W α_skip S_skip W_0 Δ_res U_coh Q b_t
      InDistortionCone (Q 1) ζ (eval (feat x) 1 - eval (feat (x_rep (cellOf x))) 1))
    (hcoh_inv : ∀ x : X, ∀ ℓ, 1 ≤ ℓ → ℓ < L →
      let eval := skipSpatialChainEval W α_skip S_skip W_0 Δ_res U_coh Q b_t
      let f := skipSpatialLayerAct W (α_skip ℓ) (S_skip ℓ) (W_0 ℓ) (Δ_res ℓ) (U_coh ℓ) (Q ℓ) (b_t ℓ)
      orthPerp (Q (ℓ + 1)) (f (eval (feat (x_rep (cellOf x))) ℓ +
        Q ℓ *ᵥ ((Q ℓ)ᵀ *ᵥ (eval (feat x) ℓ - eval (feat (x_rep (cellOf x))) ℓ))) - f (eval (feat (x_rep (cellOf x))) ℓ)) = 0)
    (hcoh_gain : ∀ x : X, ∀ ℓ, 1 ≤ ℓ → ℓ < L →
      let eval := skipSpatialChainEval W α_skip S_skip W_0 Δ_res U_coh Q b_t
      lam_coh * vecNorm ((Q ℓ)ᵀ *ᵥ (eval (feat x) ℓ - eval (feat (x_rep (cellOf x))) ℓ)) ≤
        vecNorm ((Q (ℓ + 1))ᵀ *ᵥ (eval (feat x) (ℓ + 1) - eval (feat (x_rep (cellOf x))) (ℓ + 1))))
    (K : A_cell → A_cell → ℝ) (y_val : Fin C) {κ_pop K_max lam_pop G_coh ρ_align θ_split γ_tr γ_test : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam_pop : 0 < lam_pop) (hfrob_pos : 0 < frobSq W_out) (hGcoh : 0 < G_coh)
    (hρ : 0 < ρ_align) (hθ0 : 0 < θ_split) (hθ1 : θ_split < 1) (hγ : γ_test < γ_tr)
    (halign : ρ_align * frobSq W_out * G_coh ≤ (γ_tr - γ_test) ^ 2)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellDist cellOf π_X a * K a b)
    (hPoinc_pop : let h_bar : A_cell → Fin (m L) → ℝ := fun a => skipSpatialChainEval W α_skip S_skip W_0 Δ_res U_coh Q b_t (feat (x_rep a)) L
      let f_bar : A_cell → Fin C → ℝ := fun a c => (W_out *ᵥ h_bar a) c + b_out c
      let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
      lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤ kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar)
    (hMargin : let h_bar : A_cell → Fin (m L) → ℝ := fun a => skipSpatialChainEval W α_skip S_skip W_0 Δ_res U_coh Q b_t (feat (x_rep a)) L
      let f_bar : A_cell → Fin C → ℝ := fun a c => (W_out *ᵥ h_bar a) c + b_out c
      let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, empMeasure (cellOf ∘ ω) a * f_bar a c
      HasClassMargin f_mean_μ y_val γ_tr) :
    let eval := skipSpatialChainEval W α_skip S_skip W_0 Δ_res U_coh Q b_t
    let h_L : X → Fin (m L) → ℝ := fun x => eval (feat x) L; let h_bar : A_cell → Fin (m L) → ℝ := fun a => h_L (x_rep a)
    let μ_cell := empMeasure (cellOf ∘ ω); let E_intra_h := ∑ x : X, π_X x * vecNormSq (h_L x - h_bar (cellOf x))
    let E_par_L := ∑ x : X, π_X x * vecNormSq ((Q L)ᵀ *ᵥ (h_L x - h_bar (cellOf x)))
    let E_cone := (1 + (c_trans / lam_coh) ^ (2 * (L - 1)) * ζ ^ 2) * E_par_L
    let R_cone := (8 / (κ_pop * (1 - θ_split) ^ 2 * ρ_align)) *
        ((4 + 6 * K_max / lam_pop) * (kernelSelfDirichlet K μ_cell h_bar / G_coh)) + (2 / (θ_split ^ 2 * ρ_align)) * (E_cone / G_coh)
    E_intra_h ≤ E_cone ∧ ∑ x : X, π_X x * marginErrInd (A ω x) y_val γ_test ≤ R_cone ∧
    ∑ ω' : Fin N' → X, prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (A ω x') y_val γ_test) ≤ R_cone := by
  intro eval h_L h_bar μ_cell E_intra_h E_par_L E_cone R_cone
  have hE_le : E_intra_h ≤ E_cone := by
    have hpt : ∀ x : X, vecNormSq (h_L x - h_bar (cellOf x)) ≤
        (1 + (c_trans / lam_coh) ^ (2 * (L - 1)) * ζ ^ 2) * vecNormSq ((Q L)ᵀ *ᵥ (h_L x - h_bar (cellOf x))) := fun x =>
      ((skipSpatialChainEval_cone_distortion_contraction W L hL α_skip S_skip W_0 Δ_res U_coh Q b_t
        hSop hσ hBres hct_le hlam hQ hS hop hres (feat x) (feat (x_rep (cellOf x)))
        (hcoh_inv x) (hcoh_gain x)).2.2.1 ζ hζ (hcone1 x)).2.2
    calc E_intra_h ≤ ∑ x : X, π_X x * ((1 + (c_trans / lam_coh) ^ (2 * (L - 1)) * ζ ^ 2) *
            vecNormSq ((Q L)ᵀ *ᵥ (h_L x - h_bar (cellOf x)))) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hπX_nn x)
      _ = E_cone := by dsimp [E_cone, E_par_L]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨_, _, hpop, htest⟩ := stopped_predictor_scale_invariant_snr_risk_ceiling
    cellOf π_X hπX_nn hπX_sum hπ_cell_pos hN hN' A ω W_out b_out h_L h_bar hA_lin K y_val
    hK_nn hKmax_nn hK_max hκ hlam_pop hfrob_pos hGcoh hρ hθ0 hθ1 hγ halign hgood hcov_pop hPoinc_pop hMargin
  have hR_le := add_le_add (le_refl ((8 / (κ_pop * (1 - θ_split) ^ 2 * ρ_align)) *
      ((4 + 6 * K_max / lam_pop) * (kernelSelfDirichlet K μ_cell h_bar / G_coh))))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hE_le hGcoh.le) (by positivity : 0 ≤ 2 / (θ_split ^ 2 * ρ_align)))
  exact ⟨hE_le, hpop.trans hR_le, htest.trans hR_le⟩

/-! ## Section 4 — Constant-Scale Residual (`α_skip = β_skip = 1`) Distortion Contraction -/

/-- Constant-scale residual distortion contraction (`α_skip = β_skip = 1`, zero `1/L` rescaling). -/
theorem constant_scale_residual_relative_distortion_contraction
    (L : ℕ) (E_coh E_trans lam_coh c_trans : ℕ → ℝ) {lam_min c_max : ℝ}
    (hEc0 : 0 < E_coh 0) (hEt0 : 0 ≤ E_trans 0) (hlam_pos : 0 < lam_min) (hc_nn : 0 ≤ c_max) (hdom : c_max < lam_min)
    (hlam_lo : ∀ ℓ, ℓ < L → lam_min ≤ lam_coh ℓ) (hc_nn_step : ∀ ℓ, ℓ < L → 0 ≤ c_trans ℓ)
    (hc_hi : ∀ ℓ, ℓ < L → c_trans ℓ ≤ c_max) (hcoh_step : ∀ ℓ, ℓ < L → lam_coh ℓ ^ 2 * E_coh ℓ ≤ E_coh (ℓ + 1))
    (htrans_step : ∀ ℓ, ℓ < L → E_trans (ℓ + 1) ≤ c_trans ℓ ^ 2 * E_trans ℓ) :
    0 < E_coh L ∧ lam_min ^ (2 * L) * E_coh 0 ≤ E_coh L ∧
    E_trans L ≤ c_max ^ (2 * L) * E_trans 0 ∧ c_max / lam_min < 1 ∧
    E_trans L / E_coh L ≤ (c_max / lam_min) ^ (2 * L) * (E_trans 0 / E_coh 0) := by
  have hind : ∀ k ≤ L, lam_min ^ (2 * k) * E_coh 0 ≤ E_coh k ∧
      E_trans k ≤ c_max ^ (2 * k) * E_trans 0 := fun k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkL
      have hk : k < L := by omega
      obtain ⟨hEc_k, hEt_k⟩ := ih (by omega)
      have hEk_nn : 0 ≤ E_coh k := (mul_pos (pow_pos hlam_pos _) hEc0).le.trans hEc_k
      refine ⟨?_, ?_⟩
      · calc lam_min ^ (2 * (k + 1)) * E_coh 0
            = lam_min ^ 2 * (lam_min ^ (2 * k) * E_coh 0) := by rw [mul_add, mul_one, pow_add]; ring
          _ ≤ lam_min ^ 2 * E_coh k := mul_le_mul_of_nonneg_left hEc_k (sq_nonneg _)
          _ ≤ lam_coh k ^ 2 * E_coh k :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam_pos.le (hlam_lo k hk) 2) hEk_nn
          _ ≤ E_coh (k + 1) := hcoh_step k hk
      · by_cases hEk : 0 ≤ E_trans k
        · calc E_trans (k + 1) ≤ c_trans k ^ 2 * E_trans k := htrans_step k hk
            _ ≤ c_max ^ 2 * E_trans k :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hc_nn_step k hk) (hc_hi k hk) 2) hEk
            _ ≤ c_max ^ 2 * (c_max ^ (2 * k) * E_trans 0) := mul_le_mul_of_nonneg_left hEt_k (sq_nonneg _)
            _ = c_max ^ (2 * (k + 1)) * E_trans 0 := by rw [mul_add, mul_one, pow_add]; ring
        · exact (htrans_step k hk).trans ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
            (le_of_not_ge hEk)).trans (mul_nonneg (pow_nonneg hc_nn _) hEt0))
  obtain ⟨hEc_lo, hEt_hi⟩ := hind L le_rfl
  have hden : 0 < lam_min ^ (2 * L) * E_coh 0 := mul_pos (pow_pos hlam_pos _) hEc0
  have hEcL : 0 < E_coh L := lt_of_lt_of_le hden hEc_lo
  refine ⟨hEcL, hEc_lo, hEt_hi, (div_lt_one hlam_pos).mpr hdom, ?_⟩
  calc E_trans L / E_coh L ≤ (c_max ^ (2 * L) * E_trans 0) / E_coh L := div_le_div_of_nonneg_right hEt_hi hEcL.le
    _ ≤ (c_max ^ (2 * L) * E_trans 0) / (lam_min ^ (2 * L) * E_coh 0) :=
        div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hc_nn _) hEt0) hden hEc_lo
    _ = (c_max / lam_min) ^ (2 * L) * (E_trans 0 / E_coh 0) := by rw [div_pow, div_mul_div_comm]

/-- Unattenuated skip-connection (`h (ℓ + 1) = h ℓ + F ℓ (h ℓ)`) distortion contraction. -/
theorem unattenuated_resnet_step_distortion_contraction
    {m r_task : ℕ} (L : ℕ) (Q : Matrix (Fin m) (Fin r_task) ℝ) (hQ : Qᵀ * Q = 1)
    (h : ℕ → Fin m → ℝ) (F : ℕ → (Fin m → ℝ) → (Fin m → ℝ)) {lam_min c_max : ℝ}
    (hlam_pos : 0 < lam_min) (hc_nn : 0 ≤ c_max) (hdom : c_max < lam_min)
    (hstep : ∀ ℓ, ℓ < L → h (ℓ + 1) = h ℓ + F ℓ (h ℓ)) (hcoh0 : 0 < vecNormSq (Qᵀ *ᵥ h 0))
    (hcoh_gain : ∀ ℓ, ℓ < L → lam_min * vecNorm (Qᵀ *ᵥ h ℓ) ≤ vecNorm (Qᵀ *ᵥ (h ℓ + F ℓ (h ℓ))))
    (htrans_le : ∀ ℓ, ℓ < L → vecNorm (orthPerp Q (h ℓ + F ℓ (h ℓ))) ≤ c_max * vecNorm (orthPerp Q (h ℓ))) :
    0 < vecNormSq (Qᵀ *ᵥ h L) ∧
    vecNormSq (h L) = vecNormSq (Qᵀ *ᵥ h L) + vecNormSq (orthPerp Q (h L)) ∧
    c_max / lam_min < 1 ∧ vecNormSq (orthPerp Q (h L)) / vecNormSq (Qᵀ *ᵥ h L) ≤
      (c_max / lam_min) ^ (2 * L) * (vecNormSq (orthPerp Q (h 0)) / vecNormSq (Qᵀ *ᵥ h 0)) := by
  have hbase := constant_scale_residual_relative_distortion_contraction L
    (fun ℓ => vecNormSq (Qᵀ *ᵥ h ℓ)) (fun ℓ => vecNormSq (orthPerp Q (h ℓ)))
    (fun _ => lam_min) (fun _ => c_max) hcoh0 (vecNormSq_nonneg _) hlam_pos hc_nn hdom
    (fun _ _ => le_rfl) (fun _ _ => hc_nn) (fun _ _ => le_rfl)
    (fun ℓ hℓ => by
      have hs := pow_le_pow_left₀ (mul_nonneg hlam_pos.le (vecNorm_nonneg _)) (hcoh_gain ℓ hℓ) 2
      rwa [← hstep ℓ hℓ, mul_pow, sq_vecNorm, sq_vecNorm] at hs)
    (fun ℓ hℓ => by
      have hs := pow_le_pow_left₀ (vecNorm_nonneg _) (htrans_le ℓ hℓ) 2
      rwa [← hstep ℓ hℓ, mul_pow, sq_vecNorm, sq_vecNorm] at hs)
  exact ⟨hbase.1, (orthPerp_pythagoras Q hQ (h L)).2.1, hbase.2.2.2.1, hbase.2.2.2.2⟩

end
end Paper.Chapters.Ch15_SpacetimeRatchetClosure.ResidualDepthBypass
