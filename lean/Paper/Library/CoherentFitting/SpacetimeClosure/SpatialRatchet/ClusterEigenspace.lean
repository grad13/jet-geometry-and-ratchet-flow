module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchet.CoreFlow
public import Paper.Library.Common.SchurLDLTAlgebra

/-!
# `SpatialRatchet.ClusterEigenspace`

Data-Laplacian spatial ratchet dichotomy, continuous smoothness & `0/1` spike
degeneration law, and multi-valley cluster eigenspace corollary
(`multivalley_cluster_eigenspace_lower_bound`).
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

/-- **Necessary & Sufficient Data-Laplacian Spatial Ratchet Dichotomy**:
1. **Sufficiency**: Transverse differences `Qᵀ *ᵥ (h₁ - h₂) = 0` annihilate `(U_coh * Qᵀ)` and
   contract Data-Laplacian Dirichlet energy by `(W.L_σ * (4 * σ_hid + B_res)) ^ 2` (and over
   `det(gram S.H_coh)` across any `RatchetFlowCocycle` with coherent gain `ρ_sp > 0`).
2. **Necessity / Converse**: Any bijection `π : Fin N ≃ Fin N` with `y (π s) = -y s` and
   `|y s| ≤ 1` bounds empirical contrast by `(1 / 2)` times the neighbor difference sum; on equal
   cluster features (`h_samp (π s) = h_samp s`), contrast collapses to `0`, and `gram 0` is not
   `PosDef` when `1 ≤ r_task`. -/
theorem OrderKJetMotherWavelet.spatial_data_laplacian_snr_dichotomy
    (W : OrderKJetMotherWavelet) {m r_task : ℕ}
    (W_0 Δ_res : Matrix (Fin m) (Fin m) ℝ) (U_coh Q : Matrix (Fin m) (Fin r_task) ℝ)
    (b_t : Fin m → ℝ) {σ_hid B_res : ℝ} (hBres : 0 ≤ B_res)
    (hop : ∀ u : Fin m → ℝ, vecNorm (W_0 *ᵥ u) ≤ 4 * σ_hid * vecNorm u)
    (hres : frobSq Δ_res ≤ B_res ^ 2) :
    let W_t : Matrix (Fin m) (Fin m) ℝ := W_0 + U_coh * Qᵀ + Δ_res
    let f : (Fin m → ℝ) → (Fin m → ℝ) := fun h i => W.σ ((W_t *ᵥ h) i + b_t i)
    let c_trans : ℝ := W.L_σ * (4 * σ_hid + B_res)
    (∀ h₁ h₂ : Fin m → ℝ, Qᵀ *ᵥ (h₁ - h₂) = 0 →
      (U_coh * Qᵀ) *ᵥ (h₁ - h₂) = 0 ∧
      vecNormSq (f h₁ - f h₂) ≤ c_trans ^ 2 * vecNormSq (h₁ - h₂)) ∧
    (∀ {N : ℕ} (h_samp : Fin N → Fin m → ℝ) (w_edge : Fin N → Fin N → ℝ),
      (∀ s s' : Fin N, 0 ≤ w_edge s s') →
      (∀ s s' : Fin N, w_edge s s' ≠ 0 → Qᵀ *ᵥ (h_samp s - h_samp s') = 0) →
      let E_in := ∑ s : Fin N, ∑ s' : Fin N, w_edge s s' * vecNormSq (h_samp s - h_samp s')
      let E_out := ∑ s : Fin N, ∑ s' : Fin N, w_edge s s' * vecNormSq (f (h_samp s) - f (h_samp s'))
      E_out ≤ c_trans ^ 2 * E_in ∧
      (∀ {det₁ det₂ ρ_sp : ℝ}, 0 < det₁ → 0 < ρ_sp → ρ_sp ^ r_task * det₁ ≤ det₂ →
        E_out / det₂ ≤ (c_trans ^ 2 / ρ_sp ^ r_task) * (E_in / det₁)) ∧
      (∀ {m₁ m₂ : ℕ} {S₁ : RatchetState m₁ r_task} {S₂ : RatchetState m₂ r_task} {ρ_sp β_sp : ℝ},
        RatchetFlowCocycle S₁ S₂ ρ_sp β_sp →
        E_out / (gram S₂.H_coh).det ≤
          (c_trans ^ 2 / ρ_sp ^ r_task) * (E_in / (gram S₁.H_coh).det))) ∧
    (∀ {N : ℕ} (π : Fin N ≃ Fin N) (h_samp : Fin N → Fin m → ℝ) (y : Fin N → ℝ),
      (∀ s : Fin N, y (π s) = -y s) → (∀ s : Fin N, |y s| ≤ 1) →
      vecNorm (∑ s : Fin N, y s • f (h_samp s)) ≤
        (1 / 2 : ℝ) * ∑ s : Fin N, vecNorm (f (h_samp s) - f (h_samp (π s))) ∧
      ((∀ s : Fin N, h_samp (π s) = h_samp s) → ∑ s : Fin N, y s • f (h_samp s) = 0) ∧
      (1 ≤ r_task → ¬ (gram (0 : Matrix (Fin m) (Fin r_task) ℝ)).PosDef)) := by
  intro W_t f c_trans
  have hpair : ∀ h₁ h₂ : Fin m → ℝ, Qᵀ *ᵥ (h₁ - h₂) = 0 →
      (U_coh * Qᵀ) *ᵥ (h₁ - h₂) = 0 ∧
      vecNormSq (f h₁ - f h₂) ≤ c_trans ^ 2 * vecNormSq (h₁ - h₂) := fun h₁ h₂ hker =>
    data_laplacian_pair_contraction W W_0 Δ_res U_coh Q b_t hBres hop hres h₁ h₂ hker
  refine ⟨hpair, ?_, fun {N} π h_samp y hy_opp hy_bdd => ?_⟩
  · intro N h_samp w_edge hw_nn hw_ker E_in E_out
    have hE_out : E_out ≤ c_trans ^ 2 * E_in := by
      dsimp [E_out, E_in]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => ?_
      by_cases hw0 : w_edge s s' = 0
      · simp [hw0]
      · have hle := (hpair (h_samp s) (h_samp s') (hw_ker s s' hw0)).2
        exact (mul_le_mul_of_nonneg_left hle (hw_nn s s')).trans_eq (by ring)
    have hE_in_nn : 0 ≤ E_in := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun s' _ =>
      mul_nonneg (hw_nn s s') (vecNormSq_nonneg _)
    have h_ratio : ∀ {det₁ det₂ ρ_sp : ℝ}, 0 < det₁ → 0 < ρ_sp → ρ_sp ^ r_task * det₁ ≤ det₂ →
        E_out / det₂ ≤ (c_trans ^ 2 / ρ_sp ^ r_task) * (E_in / det₁) :=
      fun {det₁ det₂ ρ_sp} hdet₁ hρ hdet_le => by
        have hρd₁ : 0 < ρ_sp ^ r_task * det₁ := mul_pos (pow_pos hρ r_task) hdet₁
        have hdet₂ : 0 < det₂ := lt_of_lt_of_le hρd₁ hdet_le
        rw [div_le_iff₀ hdet₂]
        have hge1 : 1 ≤ det₂ / (ρ_sp ^ r_task * det₁) := (le_div_iff₀ hρd₁).mpr (by linarith)
        have hle : E_out ≤ (c_trans ^ 2 * E_in) * (det₂ / (ρ_sp ^ r_task * det₁)) :=
          hE_out.trans (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hE_in_nn) hge1)
        have heq : (c_trans ^ 2 * E_in) * (det₂ / (ρ_sp ^ r_task * det₁)) =
            (c_trans ^ 2 / ρ_sp ^ r_task) * (E_in / det₁) * det₂ := by
          field_simp [hρ.ne', hdet₁.ne', hρd₁.ne']
        exact hle.trans_eq heq
    exact ⟨hE_out, h_ratio,
      fun {_m₁ _m₂} {S₁ _S₂} {_ρ_sp _β_sp} F => h_ratio (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero S₁.coh_posDef) F.rho_pos F.det_coh_growth⟩
  · have hbij := opposite_label_bijection_collapse π (fun s => f (h_samp s)) y hy_opp hy_bdd
    have hnot_pd : 1 ≤ r_task → ¬ (gram (0 : Matrix (Fin m) (Fin r_task) ℝ)).PosDef := fun hr hpd => by
      let e0 : Fin r_task → ℝ := fun _ => 1
      have he0 : e0 ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hr⟩)
      have hpos := hpd.dotProduct_mulVec_pos he0
      have hz : gram (0 : Matrix (Fin m) (Fin r_task) ℝ) *ᵥ e0 = 0 := by simp [gram]
      rw [hz, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨hbij.1, fun hsame => hbij.2 fun s => congrArg f (hsame s), hnot_pd⟩

private lemma m2_localized_spike_training_fit (W : OrderKJetMotherWavelet) {N : ℕ}
    {z_star γ_tr : ℝ} (hz_star : z_star ∈ W.S_active) (hγ : 0 ≤ γ_tr)
    (R_sep : ℝ) (hR : W.Z_tail ≤ R_sep) (hφ_le : (N : ℝ) * W.φ_tail R_sep ≤ W.κ_wave / 2) :
    ∀ {X C : Type*} [Fintype C] [DecidableEq C] (x_tr : Fin N → X) (y_tr : Fin N → C)
      (dist : Fin N → X → ℝ),
      (∀ s : Fin N, dist s (x_tr s) = z_star) →
      (∀ s s' : Fin N, s ≠ s' → R_sep ≤ |dist s (x_tr s')|) →
      ∃ α : Fin N → C → ℝ, (∀ s c, |α s c| ≤ 2 * γ_tr / W.κ_wave) ∧
        ∀ s : Fin N,
          HasClassMargin (spikeMemorizer (jetK W.σ W.h W.k_star) 0 α dist (x_tr s))
            (y_tr s) γ_tr := by
  intro X C _ _ x_tr y_tr dist hdiag hoff
  let sgn : ℝ := if 0 ≤ jetK W.σ W.h W.k_star z_star then 1 else -1
  let A_max : ℝ := 2 * γ_tr / W.κ_wave
  let α : Fin N → C → ℝ := fun s c => if c = y_tr s then A_max * sgn else 0
  have hA_nn : 0 ≤ A_max := div_nonneg (by linarith) W.hκ_pos.le
  have hα_bd : ∀ s c, |α s c| ≤ A_max := fun s c => by
    dsimp [α, sgn]; split_ifs <;> simp [abs_of_nonneg hA_nn, hA_nn]
  refine ⟨α, hα_bd, fun s c hc => ?_⟩
  have hself : (α s (y_tr s) - α s c) * jetK W.σ W.h W.k_star (dist s (x_tr s)) =
      A_max * |jetK W.σ W.h W.k_star z_star| := by
    dsimp [α, sgn]; simp only [↓reduceIte, hc, sub_zero, hdiag s]
    split_ifs with h0 <;> [rw [abs_of_nonneg h0]; rw [abs_of_neg (lt_of_not_ge h0)]] <;> ring
  have hself_ge : 2 * γ_tr ≤ (α s (y_tr s) - α s c) * jetK W.σ W.h W.k_star (dist s (x_tr s)) := by
    rw [hself]
    calc 2 * γ_tr = A_max * W.κ_wave := by dsimp [A_max]; field_simp [W.hκ_pos.ne']
      _ ≤ A_max * |jetK W.σ W.h W.k_star z_star| :=
          mul_le_mul_of_nonneg_left (W.hactive_floor z_star hz_star) hA_nn
  have hoff_bd : |∑ i ∈ Finset.univ.erase s,
      (α i (y_tr s) - α i c) * jetK W.σ W.h W.k_star (dist i (x_tr s))| ≤ γ_tr := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg hA_nn (W.hφ_nonneg R_sep)).trans ?_))
    · have h1 : |α i (y_tr s) - α i c| ≤ A_max := by
        by_cases h1' : y_tr s = y_tr i
        · have hci : c ≠ y_tr i := fun h => hc (h.trans h1'.symm)
          have h0 : α i c = 0 := by dsimp [α]; simp [hci]
          rw [h0, sub_zero]; exact hα_bd i (y_tr s)
        · have h0 : α i (y_tr s) = 0 := by dsimp [α]; simp [h1']
          rw [h0, zero_sub, abs_neg]; exact hα_bd i c
      have h2 : |jetK W.σ W.h W.k_star (dist i (x_tr s))| ≤ W.φ_tail R_sep :=
        (W.htail_localized _ (hR.trans (hoff i s (Finset.mem_erase.mp hi).1))).trans
          (W.hφ_anti hR (hoff i s (Finset.mem_erase.mp hi).1))
      rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hA_nn
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (N : ℝ) * (A_max * W.φ_tail R_sep) = A_max * ((N : ℝ) * W.φ_tail R_sep) := by ring
        _ ≤ A_max * (W.κ_wave / 2) := mul_le_mul_of_nonneg_left hφ_le hA_nn
        _ = γ_tr := by dsimp [A_max]; field_simp [W.hκ_pos.ne']
  have hdiff : spikeMemorizer (jetK W.σ W.h W.k_star) 0 α dist (x_tr s) (y_tr s) -
      spikeMemorizer (jetK W.σ W.h W.k_star) 0 α dist (x_tr s) c =
      (α s (y_tr s) - α s c) * jetK W.σ W.h W.k_star (dist s (x_tr s)) +
        ∑ i ∈ Finset.univ.erase s,
          (α i (y_tr s) - α i c) * jetK W.σ W.h W.k_star (dist i (x_tr s)) := by
    simp only [spikeMemorizer, Pi.zero_apply, zero_add, ← Finset.sum_sub_distrib, ← sub_mul]
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)).symm
  rw [hdiff]; linarith [(abs_le.mp hoff_bd).1]

/-- **Continuous Data-Laplacian Smoothness & `0/1` Localized Wavelet-Spike Degeneration Law**:
Given pre-computable normalized Data-Laplacian Dirichlet roughness `D_Lap := E_Dir / (lamMax * E_2)`,
1. `D_Lap ∈ [0, 1]` brackets the coherent Ratchet signal fraction two-sidedly via
   `1 - (lamMax / lam1) * D_Lap ≤ E_coh / E_2 ≤ 1 - D_Lap`, monotonically scaling coherent SNR.
2. At the shuffle extreme `D_Lap = 1`, macroscopic valley coherence vanishes (`E_coh = 0`), while
   `(M2)` localized wavelet spikes (`jetK W.σ W.h W.k_star`) can still memorize separated training
   singletons at the price of unseen test margin collapse `≤ 2 * N * A_max * W.φ_tail R_sep`. -/
theorem OrderKJetMotherWavelet.spatial_laplacian_smoothness_continuous_law
    (W : OrderKJetMotherWavelet) {N m : ℕ}
    (π : Fin N → ℝ) (w_edge : Fin N → Fin N → ℝ) (g : Fin N → Fin m → ℝ) {lam1 lamMax : ℝ}
    (hπ_nn : ∀ s : Fin N, 0 ≤ π s) (hπ_sum : ∑ s : Fin N, π s = 1)
    (hE2 : 0 < ctxSecondMoment π g) (hlam1 : 0 < lam1) (hlam_le : lam1 ≤ lamMax)
    (hRayleigh : lam1 * ctxVariance π g ≤ dirichletEnergy w_edge g ∧
      dirichletEnergy w_edge g ≤ lamMax * ctxVariance π g) :
    let E_coh := ∑ j : Fin m, (ctxMean π g j) ^ 2
    let E_2 := ctxSecondMoment π g
    let D_Lap := dirichletEnergy w_edge g / (lamMax * E_2)
    (0 ≤ D_Lap ∧ D_Lap ≤ 1) ∧
    (1 - (lamMax / lam1) * D_Lap ≤ E_coh / E_2 ∧ E_coh / E_2 ≤ 1 - D_Lap) ∧
    (∀ D₁ D₂ : ℝ, D₁ ≤ D₂ → 1 - (lamMax / lam1) * D₂ ≤ 1 - (lamMax / lam1) * D₁) ∧
    (D_Lap < lam1 / lamMax → 0 < 1 - (lamMax / lam1) * D_Lap ∧
      (1 - (lamMax / lam1) * D_Lap) * E_2 ≤ E_coh ∧ 0 < E_coh ∧
      (∀ {E_noise : ℝ}, 0 < E_noise →
        (1 - (lamMax / lam1) * D_Lap) * (E_2 / E_noise) ≤ E_coh / E_noise) ∧
      (0 < ctxVariance π g →
        (1 - (lamMax / lam1) * D_Lap) / ((lamMax / lam1) * D_Lap) ≤ E_coh / ctxVariance π g)) ∧
    (D_Lap = 1 → E_coh = 0 ∧ ctxMean π g = 0) ∧
    (∀ {X C : Type*} [Fintype C] [DecidableEq C] (b : C → ℝ) (α : Fin N → C → ℝ)
      (dist : Fin N → X → ℝ) (x_test_a x_test_b : X) (y_a y_b : C), y_a ≠ y_b →
      ∀ {A_max R_sep : ℝ}, 0 ≤ A_max → W.Z_tail ≤ R_sep → (∀ s c, |α s c| ≤ A_max) →
      (∀ s : Fin N, R_sep ≤ |dist s x_test_a| ∧ R_sep ≤ |dist s x_test_b|) →
      let f := spikeMemorizer (jetK W.σ W.h W.k_star) b α dist
      min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤
        2 * (N : ℝ) * A_max * W.φ_tail R_sep ∧
      (W.φ_tail R_sep ≤ 0 →
        min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤ 0 ∧
        (marginErrInd (f x_test_a) y_a 0 = 1 ∨ marginErrInd (f x_test_b) y_b 0 = 1))) ∧
    (∀ {z_star γ_tr : ℝ}, z_star ∈ W.S_active → 0 ≤ γ_tr →
      ∀ (R_sep : ℝ), W.Z_tail ≤ R_sep → (N : ℝ) * W.φ_tail R_sep ≤ W.κ_wave / 2 →
      ∀ {X C : Type*} [Fintype C] [DecidableEq C] (x_tr : Fin N → X) (y_tr : Fin N → C)
        (dist : Fin N → X → ℝ),
        (∀ s : Fin N, dist s (x_tr s) = z_star) →
        (∀ s s' : Fin N, s ≠ s' → R_sep ≤ |dist s (x_tr s')|) →
        ∃ α : Fin N → C → ℝ, (∀ s c, |α s c| ≤ 2 * γ_tr / W.κ_wave) ∧
          ∀ s : Fin N, HasClassMargin
            (spikeMemorizer (jetK W.σ W.h W.k_star) 0 α dist (x_tr s)) (y_tr s) γ_tr) := by
  intro E_coh E_2 D_Lap
  have hlamMax : 0 < lamMax := lt_of_lt_of_le hlam1 hlam_le
  have hDen_pos : 0 < lamMax * E_2 := mul_pos hlamMax hE2
  have hPyth : E_coh + ctxVariance π g = E_2 := (ctx_pythagorean_variance_identity π hπ_sum g).symm
  have hEcoh_nn : 0 ≤ E_coh := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hVar_nn : 0 ≤ ctxVariance π g := Finset.sum_nonneg fun s _ =>
    mul_nonneg (hπ_nn s) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hD_nn : 0 ≤ D_Lap := div_nonneg ((mul_nonneg hlam1.le hVar_nn).trans hRayleigh.1) hDen_pos.le
  have hD_le1 : D_Lap ≤ 1 :=
    (div_le_one hDen_pos).mpr (hRayleigh.2.trans (mul_le_mul_of_nonneg_left (by linarith) hlamMax.le))
  have hBr := two_sided_laplacian_cancellation_bracket π w_edge g lam1 lamMax hπ_sum hE2 hlam1 hlam_le hRayleigh
  have hScale : (lamMax / lam1) * D_Lap = dirichletEnergy w_edge g / (lam1 * E_2) := by
    dsimp [D_Lap]; field_simp [hlam1.ne', hlamMax.ne', hE2.ne']
  have hBr_lo : 1 - (lamMax / lam1) * D_Lap ≤ E_coh / E_2 := by
    dsimp [E_coh, E_2] at *; rw [hScale]; exact hBr.1
  refine ⟨⟨hD_nn, hD_le1⟩, ⟨hBr_lo, hBr.2⟩,
    fun D₁ D₂ hD => by linarith [mul_le_mul_of_nonneg_left hD (div_nonneg hlamMax.le hlam1.le)],
    fun hDlt => ?_, fun hD1 => ?_, ?_, ?_⟩
  · have hmul1 : (lamMax / lam1) * (lam1 / lamMax) = 1 := by
      field_simp [hlam1.ne', hlamMax.ne']
    have hm : (lamMax / lam1) * D_Lap < (lamMax / lam1) * (lam1 / lamMax) :=
      mul_lt_mul_of_pos_left hDlt (div_pos hlamMax hlam1)
    rw [hmul1] at hm
    have hα_pos : 0 < 1 - (lamMax / lam1) * D_Lap := sub_pos.mpr hm
    have hEcoh_lb : (1 - (lamMax / lam1) * D_Lap) * E_2 ≤ E_coh := (le_div_iff₀ hE2).mp hBr_lo
    refine ⟨hα_pos, hEcoh_lb, lt_of_lt_of_le (mul_pos hα_pos hE2) hEcoh_lb,
      fun {En} hEn => ?_, fun hVp => ?_⟩
    · exact (show (1 - (lamMax / lam1) * D_Lap) * (E_2 / En) =
          ((1 - (lamMax / lam1) * D_Lap) * E_2) / En by ring).le.trans
        (div_le_div_of_nonneg_right hEcoh_lb hEn.le)
    · have hD_pos : 0 < D_Lap := div_pos (lt_of_lt_of_le (mul_pos hlam1 hVp) hRayleigh.1) hDen_pos
      have hden_pos : 0 < (lamMax / lam1) * D_Lap * E_2 :=
        mul_pos (mul_pos (div_pos hlamMax hlam1) hD_pos) hE2
      have hVar_le : ctxVariance π g ≤ (lamMax / lam1) * D_Lap * E_2 := by
        have h1 : ctxVariance π g ≤ dirichletEnergy w_edge g / lam1 :=
          (le_div_iff₀ hlam1).mpr (by linarith [hRayleigh.1])
        have h2 : dirichletEnergy w_edge g / lam1 = (lamMax / lam1) * D_Lap * E_2 := by
          dsimp [D_Lap, E_2]; field_simp [hlam1.ne', hlamMax.ne', hE2.ne']
        linarith
      exact (mul_div_mul_right _ _ hE2.ne').symm.le.trans
        ((div_le_div_of_nonneg_right hEcoh_lb hden_pos.le).trans
          (div_le_div_of_nonneg_left hEcoh_nn hVp hVar_le))
  · have hdiv : E_coh / E_2 ≤ 0 := by
      have h := hBr.2; change E_coh / E_2 ≤ 1 - D_Lap at h; linarith
    have hEcoh0 : E_coh = 0 :=
      le_antisymm ((div_le_iff₀ hE2).mp hdiv |>.trans_eq (zero_mul _)) hEcoh_nn
    refine ⟨hEcoh0, funext fun j => sq_eq_zero_iff.mp (le_antisymm ?_ (sq_nonneg _))⟩
    exact (Finset.single_le_sum (fun k _ => sq_nonneg (ctxMean π g k)) (Finset.mem_univ j)).trans
      hEcoh0.le
  · intro X C _ _ b α dist xta xtb ya yb hne _A_max _R_sep hA hR hα hsep _f
    simpa [Fintype.card_fin] using
      m2_localized_kernel_spike_memorization_non_transfer W b α dist xta xtb ya yb hne hA hR hα
        (fun s => (hsep s).1) (fun s => (hsep s).2)
  · intro _z_star _γ_tr hz hγ R_sep hR hφ_le
    exact m2_localized_spike_training_fit W hz hγ R_sep hR hφ_le

/-- **Multi-Valley Cluster Eigenspace Corollary (`λ_C` Lower Bound, Theorem 17.1(c) / Appendix A.7)**:
For any finite orthonormal eigenbasis `U : Matrix (Fin N) (Fin N) ℝ` (`Uᵀ * U = 1`) of the
normalized Data-Laplacian `L_sym = U * diagonal lam * Uᵀ` with `0 ≤ lam k ≤ lam_max`, any
low-frequency cluster mode set `S_cluster : Finset (Fin N)` (e.g. modes `1..C-1` on centered
`C`-class labels `Y_tilde`), and spectral gap `lam_C > 0` bounding all complement modes
(`∀ k ∉ S_cluster, lam_C ≤ lam k`), the Frobenius energy fraction captured by the cluster
eigenspace projector `P_cluster = U * diagonal (1_{S_cluster}) * Uᵀ` obeys the finite-dimensional
spectral Markov inequality:
`frobSq (P_cluster * Y_tilde) / frobSq Y_tilde ≥ 1 - (lam_max / lam_C) * D_Lap(Y_tilde)`,
where `D_Lap(Y_tilde) := (Y_tildeᵀ * L_sym * Y_tilde).trace / (lam_max * frobSq Y_tilde) ∈ [0, 1]`. -/
theorem multivalley_cluster_eigenspace_lower_bound {N C : ℕ}
    (U : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) (S_cluster : Finset (Fin N))
    (Y_tilde : Matrix (Fin N) (Fin C) ℝ) {lam_C lam_max : ℝ}
    (hU_ortho : Uᵀ * U = 1) (hlam_C : 0 < lam_C) (hlam_le : lam_C ≤ lam_max)
    (hlam_nn : ∀ k : Fin N, 0 ≤ lam k) (hlam_ub : ∀ k : Fin N, lam k ≤ lam_max)
    (hgap : ∀ k : Fin N, k ∉ S_cluster → lam_C ≤ lam k)
    (hY_pos : 0 < frobSq Y_tilde) :
    let L_sym : Matrix (Fin N) (Fin N) ℝ := U * Matrix.diagonal lam * Uᵀ
    let P_cluster : Matrix (Fin N) (Fin N) ℝ :=
      U * Matrix.diagonal (fun k : Fin N => if k ∈ S_cluster then (1 : ℝ) else 0) * Uᵀ
    let E_cluster : ℝ := frobSq (P_cluster * Y_tilde)
    let E_Dir : ℝ := Matrix.trace (Y_tildeᵀ * L_sym * Y_tilde)
    let D_Lap : ℝ := E_Dir / (lam_max * frobSq Y_tilde)
    (0 ≤ D_Lap ∧ D_Lap ≤ 1) ∧
    1 - (lam_max / lam_C) * D_Lap ≤ E_cluster / frobSq Y_tilde := by
  intro L_sym P_cluster E_cluster E_Dir D_Lap
  have hlamMax_pos : 0 < lam_max := lt_of_lt_of_le hlam_C hlam_le
  set Z : Matrix (Fin N) (Fin C) ℝ := Uᵀ * Y_tilde
  have hU_mul_self : U * Uᵀ = 1 := mul_eq_one_comm.mp hU_ortho
  have hfrob_orth : ∀ A : Matrix (Fin N) (Fin C) ℝ, frobSq (U * A) = frobSq A := fun A => by
    have htr : ∀ M : Matrix (Fin N) (Fin C) ℝ, frobSq M = Matrix.trace (Mᵀ * M) := fun M => by
      simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      exact Finset.sum_comm
    rw [htr, htr, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U A, hU_ortho, Matrix.one_mul]
  have hfrob_Z : frobSq Z = frobSq Y_tilde := by
    have hUZ : U * Z = Y_tilde := by simp only [Z, ← Matrix.mul_assoc, hU_mul_self, Matrix.one_mul]
    rw [← hUZ, hfrob_orth]
  have hE_cluster_eq : E_cluster = ∑ k ∈ S_cluster, ∑ c : Fin C, (Z k c) ^ 2 := by
    have hPY : P_cluster * Y_tilde =
        U * (Matrix.diagonal (fun k : Fin N => if k ∈ S_cluster then (1 : ℝ) else 0) * Z) := by
      simp only [P_cluster, Z, Matrix.mul_assoc]
    dsimp [E_cluster]; rw [hPY, hfrob_orth]
    simp only [frobSq, Matrix.diagonal_mul]
    have hpt : ∀ k : Fin N, ∑ c : Fin C, ((if k ∈ S_cluster then (1 : ℝ) else 0) * Z k c) ^ 2 =
        if k ∈ S_cluster then ∑ c : Fin C, (Z k c) ^ 2 else 0 := fun k => by
      by_cases hk : k ∈ S_cluster <;> simp [hk]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
  have hE_Dir_eq : E_Dir = ∑ k : Fin N, lam k * ∑ c : Fin C, (Z k c) ^ 2 := by
    dsimp [E_Dir, L_sym]
    have hprod : Y_tildeᵀ * (U * Matrix.diagonal lam * Uᵀ) * Y_tilde =
        Zᵀ * (Matrix.diagonal lam * Z) := by
      simp only [Z, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hprod]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  let eMode : Fin N → ℝ := fun k => ∑ c : Fin C, (Z k c) ^ 2
  have heMode_nn : ∀ k : Fin N, 0 ≤ eMode k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_tot : ∑ k : Fin N, eMode k = frobSq Y_tilde := by
    rw [← hfrob_Z]; rfl
  have hE_Dir_nn : 0 ≤ E_Dir := by
    rw [hE_Dir_eq]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hlam_nn k) (heMode_nn k)
  have hE_Dir_ub : E_Dir ≤ lam_max * frobSq Y_tilde := by
    rw [hE_Dir_eq, ← hsum_tot, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hlam_ub k) (heMode_nn k)
  have hD_nn : 0 ≤ D_Lap := div_nonneg hE_Dir_nn (mul_pos hlamMax_pos hY_pos).le
  have hD_le1 : D_Lap ≤ 1 := (div_le_one (mul_pos hlamMax_pos hY_pos)).mpr hE_Dir_ub
  have hcomp_split : (∑ k ∈ S_cluster, eMode k) + (∑ k ∈ S_clusterᶜ, eMode k) = frobSq Y_tilde := by
    rw [Finset.sum_add_sum_compl, hsum_tot]
  have hE_Dir_lb : lam_C * (frobSq Y_tilde - E_cluster) ≤ E_Dir := by
    have hcomp_eq : frobSq Y_tilde - E_cluster = ∑ k ∈ S_clusterᶜ, eMode k := by
      rw [hE_cluster_eq]; linarith
    rw [hcomp_eq, hE_Dir_eq, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_right (hgap k (Finset.mem_compl.mp hk)) (heMode_nn k)).trans ?_
    exact Finset.sum_le_univ_sum_of_nonneg fun k => mul_nonneg (hlam_nn k) (heMode_nn k)
  refine ⟨⟨hD_nn, hD_le1⟩, ?_⟩
  have hsub_le : (frobSq Y_tilde - E_cluster) / frobSq Y_tilde ≤ (lam_max / lam_C) * D_Lap := by
    have hscale : (lam_max / lam_C) * D_Lap = E_Dir / (lam_C * frobSq Y_tilde) := by
      dsimp [D_Lap]; field_simp [hlam_C.ne', hlamMax_pos.ne', hY_pos.ne']
    rw [hscale, div_le_div_iff₀ hY_pos (mul_pos hlam_C hY_pos)]
    nlinarith
  have h1 : (frobSq Y_tilde - E_cluster) / frobSq Y_tilde = 1 - E_cluster / frobSq Y_tilde := by
    rw [sub_div, div_self hY_pos.ne']
  linarith

end
end Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetFlow
