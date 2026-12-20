module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanDischarge.ActiveShellStability

/-!
# `BregmanDischarge.SimMultiLipschitz`

`P_⊥`-centered multi-layer `SimMultiParam` Frobenius distance and layerwise Lipschitz
sensitivity (`simMultiHidDist`, `simMulti_hidden_lipschitz_on_ball`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner
  (gram pairing quadForm RelLower gram_isHermitian posDef_of_quad_pos relLower_posDef relLower_det_transfer)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
  (frobInner frobInner_self frobInner_comm frobInner_sub_right frobSq_nonneg
   frobInner_sq_le_mul_frobSq frobInner_mul_left active_laplacian_pythagorean_energy_floor
   active_shell_coercivity_gradient_floor underparam_full_ntk_det_zero)
open Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
  (lse_quad_upper_0p10 logistic_dpo_is_bregman_margin_loss_and_self_attenuates)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (empirical_ce_quad_descent_upper_0p10 baseResidual_normSq_le_two_div logitProb_pos logitProb_sum_one)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_zero vecNorm_smul vecNorm_add_le
   vecNorm_sub_le dotProduct_le_vecNorm_mul)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
  (meanZeroProj meanZeroProj_sub vecNorm_meanZeroProj_le)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze (logisticResidual_bounds)

noncomputable section
set_option autoImplicit false

/-- Hidden parameter Frobenius distance for `SimMultiParam` (`W₁, W_hid`). -/
def simMultiHidDist {k m d : ℕ} (θ₁ θ₂ : SimMultiParam k m d) : ℝ :=
  Real.sqrt (frobSq (θ₁.W₁ - θ₂.W₁) + ∑ ℓ : Fin (k + 1), frobSq (θ₁.W_hid ℓ - θ₂.W_hid ℓ))

lemma simMultiHidDist_nn {k m d : ℕ} (θ₁ θ₂ : SimMultiParam k m d) : 0 ≤ simMultiHidDist θ₁ θ₂ :=
  Real.sqrt_nonneg _

lemma simMultiHidDist_self {k m d : ℕ} (θ : SimMultiParam k m d) : simMultiHidDist θ θ = 0 := by
  simp [simMultiHidDist, frobSq]

lemma simMultiHidDist_tri {k m d : ℕ} (θ₁ θ₂ θ₃ : SimMultiParam k m d) :
    simMultiHidDist θ₁ θ₃ ≤ simMultiHidDist θ₁ θ₂ + simMultiHidDist θ₂ θ₃ := by
  have hf1 : Real.sqrt (frobSq (θ₁.W₁ - θ₃.W₁)) ≤
      Real.sqrt (frobSq (θ₁.W₁ - θ₂.W₁)) + Real.sqrt (frobSq (θ₂.W₁ - θ₃.W₁)) := by
    simpa [sub_add_sub_cancel] using frob_add_le (θ₁.W₁ - θ₂.W₁) (θ₂.W₁ - θ₃.W₁)
  have hf2 : ∀ ℓ : Fin (k + 1), Real.sqrt (frobSq (θ₁.W_hid ℓ - θ₃.W_hid ℓ)) ≤
      Real.sqrt (frobSq (θ₁.W_hid ℓ - θ₂.W_hid ℓ)) + Real.sqrt (frobSq (θ₂.W_hid ℓ - θ₃.W_hid ℓ)) := fun ℓ => by
    simpa [sub_add_sub_cancel] using frob_add_le (θ₁.W_hid ℓ - θ₂.W_hid ℓ) (θ₂.W_hid ℓ - θ₃.W_hid ℓ)
  let a : Fin (k + 2) → ℝ := Fin.cases (Real.sqrt (frobSq (θ₁.W₁ - θ₂.W₁)))
    (fun ℓ => Real.sqrt (frobSq (θ₁.W_hid ℓ - θ₂.W_hid ℓ)))
  let b : Fin (k + 2) → ℝ := Fin.cases (Real.sqrt (frobSq (θ₂.W₁ - θ₃.W₁)))
    (fun ℓ => Real.sqrt (frobSq (θ₂.W_hid ℓ - θ₃.W_hid ℓ)))
  have ha : vecNorm a = simMultiHidDist θ₁ θ₂ := by
    unfold vecNorm vecNormSq simMultiHidDist; congr 1
    rw [Fin.sum_univ_succ]; simp [a, Real.sq_sqrt (frobSq_nonneg _)]
  have hb : vecNorm b = simMultiHidDist θ₂ θ₃ := by
    unfold vecNorm vecNormSq simMultiHidDist; congr 1
    rw [Fin.sum_univ_succ]; simp [b, Real.sq_sqrt (frobSq_nonneg _)]
  have hle0 : frobSq (θ₁.W₁ - θ₃.W₁) ≤ (a + b) 0 ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hf1 2
    rwa [Real.sq_sqrt (frobSq_nonneg _)] at hsq
  have hleS : ∀ ℓ : Fin (k + 1), frobSq (θ₁.W_hid ℓ - θ₃.W_hid ℓ) ≤ (a + b) ℓ.succ ^ 2 := fun ℓ => by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hf2 ℓ) 2
    rwa [Real.sq_sqrt (frobSq_nonneg _)] at hsq
  have hR : vecNormSq (a + b) = (a + b) 0 ^ 2 + ∑ ℓ : Fin (k + 1), (a + b) ℓ.succ ^ 2 :=
    Fin.sum_univ_succ _
  have hle : frobSq (θ₁.W₁ - θ₃.W₁) + ∑ ℓ : Fin (k + 1), frobSq (θ₁.W_hid ℓ - θ₃.W_hid ℓ) ≤
      vecNormSq (a + b) := by
    rw [hR]
    exact add_le_add hle0 (Finset.sum_le_sum fun ℓ _ => hleS ℓ)
  simpa [simMultiHidDist, ha, hb] using (Real.sqrt_le_sqrt hle).trans (vecNorm_add_le a b)

/-- Layerwise Lipschitz sensitivity of `simMultiHTrace` at `±μ` on the `simMultiHidDist` ball. -/
theorem simMulti_hidden_lipschitz_on_ball (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (μ : Fin d → ℝ) (θ_0 : SimMultiParam k m d) {R_mu G_hid0 B_10 B_hid : ℝ}
    (hR_mu : 0 ≤ R_mu) (hμ : vecNorm μ ≤ R_mu) (hGhid0 : 0 ≤ G_hid0) (hB10 : 0 ≤ B_10) (hBhid : 0 ≤ B_hid)
    (hW1_0 : vecNorm (θ_0.W₁ *ᵥ μ) ≤ B_10)
    (hop0 : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm (θ_0.W_hid ℓ *ᵥ v) ≤ G_hid0 * vecNorm v)
    (θ₁ θ₂ : SimMultiParam k m d)
    (hθ₁ : simMultiHidDist θ₁ θ_0 ≤ B_hid) (hθ₂ : simMultiHidDist θ₂ θ_0 ≤ B_hid) :
    let G_eff := G_hid0 + B_hid
    let B_0 := B_10 + B_hid * R_mu
    let z_bnd : ℕ → ℝ := Nat.rec B_0 (fun _ prev => G_eff * W.L_σ * prev)
    let L_trace : ℕ → ℝ := Nat.rec R_mu (fun ℓ prev => W.L_σ * G_eff * prev + W.L_σ * z_bnd ℓ)
    ∀ ℓ : Fin (k + 2),
      vecNorm (fun i => simMultiZTrace W.σ z_2 θ₂ μ ℓ i - z_2) ≤ z_bnd ℓ.val ∧
      vecNorm (fun i => simMultiZTrace W.σ z_2 θ₂ (-μ) ℓ i - z_2) ≤ z_bnd ℓ.val ∧
      vecNorm (simMultiHTrace W.σ z_2 θ₁ μ ℓ - simMultiHTrace W.σ z_2 θ₂ μ ℓ) ≤
        W.L_σ * L_trace ℓ.val * simMultiHidDist θ₁ θ₂ ∧
      vecNorm (simMultiHTrace W.σ z_2 θ₁ (-μ) ℓ - simMultiHTrace W.σ z_2 θ₂ (-μ) ℓ) ≤
        W.L_σ * L_trace ℓ.val * simMultiHidDist θ₁ θ₂ := by
  intro G_eff B_0 z_bnd L_trace ℓ
  have _ := hR_mu; have _ := hB10
  let δ := simMultiHidDist θ₁ θ₂
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
  have hcomp : ∀ (φ₁ φ₂ : SimMultiParam k m d) {R : ℝ}, simMultiHidDist φ₁ φ₂ ≤ R →
      Real.sqrt (frobSq (φ₁.W₁ - φ₂.W₁)) ≤ R ∧
      ∀ r : Fin (k + 1), Real.sqrt (frobSq (φ₁.W_hid r - φ₂.W_hid r)) ≤ R := fun φ₁ φ₂ R hR => by
    have hs_nn : 0 ≤ ∑ r : Fin (k + 1), frobSq (φ₁.W_hid r - φ₂.W_hid r) :=
      Finset.sum_nonneg fun r _ => frobSq_nonneg _
    refine ⟨(Real.sqrt_le_sqrt (by linarith [hs_nn])).trans hR, fun r => ?_⟩
    have h1 := Finset.single_le_sum (f := fun j : Fin (k + 1) => frobSq (φ₁.W_hid j - φ₂.W_hid j))
      (fun j _ => frobSq_nonneg _) (Finset.mem_univ r)
    exact (Real.sqrt_le_sqrt (by linarith [frobSq_nonneg (φ₁.W₁ - φ₂.W₁)])).trans hR
  obtain ⟨_, hWh_10⟩ := hcomp θ₁ θ_0 hθ₁
  obtain ⟨hW1_20, hWh_20⟩ := hcomp θ₂ θ_0 hθ₂
  obtain ⟨hW1_12, hWh_12⟩ := hcomp θ₁ θ₂ (le_rfl : δ ≤ δ)
  have hop_bd : ∀ φ : SimMultiParam k m d, (∀ r, Real.sqrt (frobSq (φ.W_hid r - θ_0.W_hid r)) ≤ B_hid) →
      ∀ r : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm (φ.W_hid r *ᵥ v) ≤ G_eff * vecNorm v := fun φ hφ r v => by
    have hsp : φ.W_hid r *ᵥ v = θ_0.W_hid r *ᵥ v + (φ.W_hid r - θ_0.W_hid r) *ᵥ v := by
      rw [Matrix.sub_mulVec]; simp
    rw [hsp]
    exact (vecNorm_add_le _ _).trans ((add_le_add (hop0 r v)
      ((mat_mulVec_norm_le_frob _ v).trans (mul_le_mul_of_nonneg_right (hφ r) (vecNorm_nonneg v)))).trans_eq (by ring))
  have hsingle : ∀ (x : Fin d → ℝ), (x = μ ∨ x = -μ) → ∀ r : Fin (k + 2),
      vecNorm (fun i => simMultiZTrace W.σ z_2 θ₂ x r i - z_2) ≤ z_bnd r.val ∧
      vecNorm (simMultiZTrace W.σ z_2 θ₁ x r - simMultiZTrace W.σ z_2 θ₂ x r) ≤ L_trace r.val * δ := by
    intro x hx; have hx_n : vecNorm x ≤ R_mu := by
      rcases hx with rfl | rfl
      · exact hμ
      · simpa [vecNorm, vecNormSq] using hμ
    refine Fin.induction ?_ fun j ih => ?_
    · rw [Fin.val_zero]
      have hz0 : vecNorm (fun i => simMultiZTrace W.σ z_2 θ₂ x 0 i - z_2) ≤ B_0 := by
        have heq : (fun i => simMultiZTrace W.σ z_2 θ₂ x 0 i - z_2) = meanZeroProj (θ₂.W₁ *ᵥ x) := by
          ext i; rw [simMultiZTrace_zero]; simp
        rw [heq]; refine (vecNorm_meanZeroProj_le _).trans ?_
        have hsp : θ₂.W₁ *ᵥ x = θ_0.W₁ *ᵥ x + (θ₂.W₁ - θ_0.W₁) *ᵥ x := by rw [Matrix.sub_mulVec]; simp
        have hW0 : vecNorm (θ_0.W₁ *ᵥ x) ≤ B_10 := by
          rcases hx with rfl | rfl
          · exact hW1_0
          · simpa [Matrix.mulVec_neg, vecNorm, vecNormSq] using hW1_0
        rw [hsp]
        exact (vecNorm_add_le _ _).trans (add_le_add hW0
          ((mat_mulVec_norm_le_frob _ _).trans (mul_le_mul hW1_20 hx_n (vecNorm_nonneg _) hBhid)))
      have hdz0 : vecNorm (simMultiZTrace W.σ z_2 θ₁ x 0 - simMultiZTrace W.σ z_2 θ₂ x 0) ≤ R_mu * δ := by
        have heq : simMultiZTrace W.σ z_2 θ₁ x 0 - simMultiZTrace W.σ z_2 θ₂ x 0 =
            meanZeroProj ((θ₁.W₁ - θ₂.W₁) *ᵥ x) := by
          have hs : simMultiZTrace W.σ z_2 θ₁ x 0 - simMultiZTrace W.σ z_2 θ₂ x 0 =
              meanZeroProj (θ₁.W₁ *ᵥ x) - meanZeroProj (θ₂.W₁ *ᵥ x) := by
            ext i; simp [simMultiZTrace_zero]
          rw [hs, ← meanZeroProj_sub, ← Matrix.sub_mulVec]
        rw [heq]
        exact (vecNorm_meanZeroProj_le _).trans ((mat_mulVec_norm_le_frob _ _).trans
          ((mul_le_mul hW1_12 hx_n (vecNorm_nonneg _) hδ_nn).trans_eq (mul_comm _ _)))
      exact ⟨hz0, hdz0⟩
    · rw [Fin.val_succ]; rw [Fin.val_castSucc] at ih
      have hz_succ : vecNorm (fun i => simMultiZTrace W.σ z_2 θ₂ x j.succ i - z_2) ≤ z_bnd (j.val + 1) := by
        have heq : (fun i => simMultiZTrace W.σ z_2 θ₂ x j.succ i - z_2) =
            meanZeroProj (θ₂.W_hid j *ᵥ simMultiHTrace W.σ z_2 θ₂ x j.castSucc) := by
          ext i; rw [simMultiZTrace_succ, add_sub_cancel_right]; rfl
        rw [heq]
        refine (vecNorm_meanZeroProj_le _).trans ((hop_bd θ₂ hWh_20 j _).trans ?_)
        have hGeff_nn : 0 ≤ G_eff := add_nonneg hGhid0 hBhid
        refine (mul_le_mul_of_nonneg_left (simMultiHTrace_norm_le W z_2 θ₂ x j.castSucc) hGeff_nn).trans ?_
        exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left ih.1 (mul_nonneg hGeff_nn W.hL_pos.le)).trans_eq
          (by dsimp [z_bnd]))
      have hdz_succ : vecNorm (simMultiZTrace W.σ z_2 θ₁ x j.succ - simMultiZTrace W.σ z_2 θ₂ x j.succ) ≤
          L_trace (j.val + 1) * δ := by
        let h1 := simMultiHTrace W.σ z_2 θ₁ x j.castSucc
        let h2 := simMultiHTrace W.σ z_2 θ₂ x j.castSucc
        have heq : simMultiZTrace W.σ z_2 θ₁ x j.succ - simMultiZTrace W.σ z_2 θ₂ x j.succ =
            meanZeroProj (θ₁.W_hid j *ᵥ (h1 - h2) + (θ₁.W_hid j - θ₂.W_hid j) *ᵥ h2) := by
          have hs : simMultiZTrace W.σ z_2 θ₁ x j.succ - simMultiZTrace W.σ z_2 θ₂ x j.succ =
              meanZeroProj (θ₁.W_hid j *ᵥ h1) - meanZeroProj (θ₂.W_hid j *ᵥ h2) := by
            ext i; simp [simMultiZTrace_succ, h1, h2, simMultiHTrace]
          rw [hs, ← meanZeroProj_sub, Matrix.mulVec_sub, Matrix.sub_mulVec]
          congr 1; ext r; simp
        rw [heq]; refine (vecNorm_meanZeroProj_le _).trans ((vecNorm_add_le _ _).trans ?_)
        have ht1 : vecNorm (θ₁.W_hid j *ᵥ (h1 - h2)) ≤ G_eff * (W.L_σ * (L_trace j.val * δ)) :=
          (hop_bd θ₁ hWh_10 j (h1 - h2)).trans (mul_le_mul_of_nonneg_left
            ((simMultiHTrace_sub_norm_le W z_2 θ₁ θ₂ x j.castSucc).trans
              (mul_le_mul_of_nonneg_left ih.2 W.hL_pos.le)) (by linarith))
        have ht2 : vecNorm ((θ₁.W_hid j - θ₂.W_hid j) *ᵥ h2) ≤ δ * (W.L_σ * z_bnd j.val) :=
          (mat_mulVec_norm_le_frob _ _).trans (mul_le_mul (hWh_12 j)
            ((simMultiHTrace_norm_le W z_2 θ₂ x j.castSucc).trans (mul_le_mul_of_nonneg_left ih.1 W.hL_pos.le))
            (vecNorm_nonneg _) hδ_nn)
        exact (add_le_add ht1 ht2).trans_eq (by dsimp [L_trace]; ring)
      exact ⟨hz_succ, hdz_succ⟩
  have hp := hsingle μ (Or.inl rfl) ℓ; have hm := hsingle (-μ) (Or.inr rfl) ℓ
  exact ⟨hp.1, hm.1,
    (simMultiHTrace_sub_norm_le W z_2 θ₁ θ₂ μ ℓ).trans ((mul_le_mul_of_nonneg_left hp.2 W.hL_pos.le).trans_eq (by ring)),
    (simMultiHTrace_sub_norm_le W z_2 θ₁ θ₂ (-μ) ℓ).trans ((mul_le_mul_of_nonneg_left hm.2 W.hL_pos.le).trans_eq (by ring))⟩


end
end Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
