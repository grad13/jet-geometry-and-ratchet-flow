module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
public import Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.FrequencyLaplacianSelfRegulation
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.MiniBatchLaplacianVariance
public import Paper.Library.CoherentFitting.SpacetimeClosure.MildEtaZeroTubeDischarge
public import Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure

/-!
# Chapter 14 (Part 2): Base-Space Simplicity, Laplacian Variance & Perturbation Closure

Monograph theorems covering base-space simplicity bias, automatic 2-jet parity escape,
mini-batch Laplacian variance ceilings, mild-step bi-Lipschitz injectivity, and
polynomial goal perturbation closure.
-/

@[expose] public section

namespace Paper.Chapters.AppA_SupportingLemmas.BaseSimplicityMinibatch
open Paper.Library.Common.LinearAlgebra
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

noncomputable section
set_option autoImplicit false

section JetBaseSimplicity
open scoped BigOperators RealInnerProductSpace
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N C : ℕ}

/-- Simplicity-Bias finite-horizon dichotomy: `∃ t ≤ T, ℓ(f_t) ≤ ε_goal` purely via base-space
telescoping whenever `T * (η μ₁ C / (2 N²(C-1))) (1 - exp(-ε_goal))² > ℓ(f_0) - ε_goal`. -/
theorem simplicity_bias_finite_horizon_dichotomy (hN : 1 ≤ N) (hC : 2 ≤ C) (Φ : E → LogitSpace N C)
    (J : E → (E →ₗ[ℝ] LogitSpace N C)) (Jstar : E → (LogitSpace N C →ₗ[ℝ] E))
    (y : Fin N → Fin C) (θ : ℕ → E) (T : ℕ) {η μ₁ Λ₁ K₂ ε_goal : ℝ}
    (hη : 0 < η) (hμ1 : 0 < μ₁) (hΛ1 : 0 ≤ Λ₁) (hK2 : 0 ≤ K₂) (hε : 0 < ε_goal)
    (hstep_lin : η * Λ₁ ≤ (N : ℝ) / 8) (hstep_curv : η * K₂ * Real.sqrt (2 / (N : ℝ)) ≤ 1 / 2)
    (htraj : ∀ t < T, ε_goal < empiricalCELoss (Φ (θ t)) y →
      let R_t := baseResidual (logitProb (Φ (θ t))) y; let v_t := -(Jstar (θ t) R_t)
      θ (t + 1) = θ t + η • v_t ∧ IsJetAdjoint J Jstar (θ t) ∧
      (∀ u : E, baseNormSq (J (θ t) u) ≤ Λ₁ * ‖u‖ ^ 2) ∧
      baseNorm (discreteTwoJetDefect Φ J (θ t) η v_t) ≤ (1 / 2) * K₂ * η ^ 2 * ‖v_t‖ ^ 2 ∧
      μ₁ * baseNormSq R_t ≤ baseInner R_t (jetMetric1 J Jstar (θ t) R_t))
    (hT : empiricalCELoss (Φ (θ 0)) y - ε_goal <
      (T : ℝ) * (((η * μ₁ * (C : ℝ)) / (2 * (N : ℝ) ^ 2 * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2)) :
    ∃ t ≤ T, empiricalCELoss (Φ (θ t)) y ≤ ε_goal := by
  by_contra hnot; push Not at hnot
  set δ_step := ((η * μ₁ * (C : ℝ)) / (2 * (N : ℝ) ^ 2 * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2
  have hdrop : ∀ t ∈ Finset.range T, empiricalCELoss (Φ (θ (t + 1))) y - empiricalCELoss (Φ (θ t)) y ≤ -δ_step := fun t ht => by
    have ht_lt : t < T := Finset.mem_range.mp ht; have hloss_t := hnot t ht_lt.le
    obtain ⟨hθ_succ, hadj_t, hop_t, hdef_t, hcoerc_t⟩ := htraj t ht_lt hloss_t
    have hdesc := base_space_one_step_descent hN hC Φ J Jstar y (θ t) hη hΛ1 hK2 hadj_t hop_t hstep_lin hstep_curv hdef_t
    dsimp only at hdesc; rw [← hθ_succ] at hdesc
    have hfloor := (base_residual_frobenius_floor_of_loss_gt hN hC (logitProb (Φ (θ t))) y
      (logitProb_pos (by omega) (Φ (θ t))) (logitProb_sum_one (by omega) (Φ (θ t))) hε hloss_t.le).2.2.1
    have hm := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hfloor hμ1.le).trans hcoerc_t) (show 0 ≤ η / 2 by positivity)
    have hδ_eq : δ_step =
        (η / 2) * (μ₁ * (((C : ℝ) / ((N : ℝ) ^ 2 * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2)) := by
      dsimp [δ_step]
      have h1 : μ₁ * ((C : ℝ) / ((N : ℝ) ^ 2 * ((C : ℝ) - 1))) =
          (μ₁ * (C : ℝ)) / ((N : ℝ) ^ 2 * ((C : ℝ) - 1)) := by
        have h := div_mul_div_comm μ₁ (1 : ℝ) (C : ℝ) ((N : ℝ) ^ 2 * ((C : ℝ) - 1))
        rwa [div_one, one_mul] at h
      calc ((η * μ₁ * (C : ℝ)) / (2 * (N : ℝ) ^ 2 * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2
          = ((η * (μ₁ * (C : ℝ))) / (2 * ((N : ℝ) ^ 2 * ((C : ℝ) - 1)))) * (1 - Real.exp (-ε_goal)) ^ 2 := by
              rw [mul_assoc η μ₁, mul_assoc 2 ((N : ℝ) ^ 2)]
        _ = ((η / 2) * ((μ₁ * (C : ℝ)) / ((N : ℝ) ^ 2 * ((C : ℝ) - 1)))) * (1 - Real.exp (-ε_goal)) ^ 2 := by
              rw [div_mul_div_comm]
        _ = (η / 2) * (μ₁ * (((C : ℝ) / ((N : ℝ) ^ 2 * ((C : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2)) := by
              rw [← h1, mul_assoc, mul_assoc]
    refine hdesc.trans ?_
    rw [neg_mul]
    exact neg_le_neg (hδ_eq.le.trans hm)
  have hsum := Finset.sum_le_sum hdrop
  rw [Finset.sum_range_sub (fun t => empiricalCELoss (Φ (θ t)) y) T,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_neg] at hsum
  linarith [hnot T le_rfl]

end JetBaseSimplicity

section OrderKWaveletEscape
open scoped BigOperators
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet

/-- **Theorem 3B (`OrderKJetMotherWavelet` Automatic 2-Jet Floor & Arbitrary-Depth Parity Escape)**:
Every active point `z_star ∈ W.S_active` of an arbitrary-order (`k_* ≥ 2`) mother wavelet
automatically induces a strictly positive shifted 2-jet `≥ κ_wave / 2^(k_* - 2)` and escapes the
affine parity barrier across all hidden depths `L ≥ 1`. -/
theorem _root_.Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.OrderKJetMotherWavelet.automatic_twoJet_and_arbitrary_depth_escape
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz : z_star ∈ W.S_active) :
    (∃ r ≤ W.k_star - 2,
      W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) ≤
        |jet2 W.σ W.h (z_star + ((r : ℝ) + 1) * W.h)|) ∧
    (∀ (L : ℕ), 1 ≤ L → ∀ {ε_goal : ℝ}, 0 < ε_goal →
      ∃ (d_hid : ℕ) (layers : AffineHiddenStack 2 d_hid) (w_out : Fin d_hid → ℝ) (b_out : ℝ),
        layers.stackDepth = L ∧
          parityLogisticRisk (evalM2MLP W.σ layers w_out b_out) < ε_goal) := by
  have hk_eq : W.k_star - 2 + 2 = W.k_star := Nat.sub_add_cancel W.hk_ge_two
  obtain ⟨r, hr_mem, hr_bound⟩ := jetK_le_pow_two_mul_exists_jet2 W.σ W.h (W.k_star - 2) z_star
  rw [hk_eq] at hr_bound
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (W.k_star - 2) := by positivity
  have hfloor :
      W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) ≤ |jet2 W.σ W.h (z_star + ((r : ℝ) + 1) * W.h)| := by
    rw [div_le_iff₀ hpow_pos, mul_comm]; exact (W.hactive_floor z_star hz).trans hr_bound
  have hne : jet2 W.σ W.h (z_star + ((r : ℝ) + 1) * W.h) ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (div_pos W.hκ_pos hpow_pos) hfloor)
  exact ⟨⟨r, Nat.le_of_lt_succ (Finset.mem_range.mp hr_mem), hfloor⟩,
    fun L hL _ hε => parity_escape_of_active_center W hz L hL hε⟩

end OrderKWaveletEscape

section FrequencyLaplacian
open scoped BigOperators
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.FrequencyLaplacianSelfRegulation

/-- **Theorem E2A(3) (`minibatch_frequency_cancelled_variance_ceiling`)**:
Occurrence frequency `p` cancels identically out of the stationary mini-batch variance ceiling. -/
theorem minibatch_frequency_cancelled_variance_ceiling
    (eSq : ℕ → ℝ) (η p μ B σSq : ℝ)
    (hη : 0 < η) (hp : 0 < p) (hμ : 0 < μ) (hB : 0 < B) (hσ : 0 ≤ σSq) (hstep : η * p * μ ≤ 1)
    (hrec : ∀ t : ℕ, eSq (t + 1) ≤ (1 - η * p * μ) ^ 2 * eSq t + (η ^ 2 * p / B) * σSq) (T : ℕ) :
    eSq T ≤ (1 - η * p * μ) ^ (2 * T) * eSq 0 + (η * σSq) / (B * μ * (2 - η * p * μ)) := by
  have ha_pos : 0 < η * p * μ := mul_pos (mul_pos hη hp) hμ
  have hexact := minibatch_frequency_cancelled_exact_envelope eSq η p μ B σSq hμ hB hstep hrec T
  have h2a_pos : 0 < 2 - η * p * μ := by linarith
  have hC_nonneg : 0 ≤ (η * σSq) / (B * μ * (2 - η * p * μ)) :=
    div_nonneg (mul_nonneg (le_of_lt hη) hσ) (le_of_lt (mul_pos (mul_pos hB hμ) h2a_pos))
  have hpow_nonneg : 0 ≤ (1 - η * p * μ) ^ (2 * T) := pow_nonneg (by linarith) (2 * T)
  have hsub_le : 1 - (1 - η * p * μ) ^ (2 * T) ≤ 1 := by linarith [ha_pos, hpow_nonneg]
  linarith [mul_le_mul_of_nonneg_left hsub_le hC_nonneg]

end FrequencyLaplacian

section MiniBatchVariance
open scoped BigOperators
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.MiniBatchLaplacianVariance

/-- **Theorem M2(2) (limit-purged Data-Laplacian Coherent Mean Preservation & Poincaré Variance Bound)**:
Without-replacement mini-batches preserve the coherent valley/population mean identically while
damping within-valley private variance by `((N - B) / (B (N - 1))) * (dirichletEnergy / lam1)`. -/
theorem minibatch_within_valley_variance_poincare_bound {N B P : ℕ}
    (hN : 2 ≤ N) (hB_pos : 1 ≤ B) (hB_lt : B < N)
    (g gIntra : Fin N → Fin P → ℝ)
    (hmean : ∀ p : Fin P, ∑ i : Fin N, gIntra i p = 0)
    {dirichletEnergy lam1 : ℝ} (hlam1 : 0 < lam1)
    (hpoincare : lam1 * ((1 / (N : ℝ)) * ∑ i : Fin N, ∑ p : Fin P, (gIntra i p) ^ 2) ≤
      dirichletEnergy) :
    let F_B := (Finset.univ : Finset (Fin N)).powersetCard B
    (∀ p : Fin P,
      (1 / (F_B.card : ℝ)) * ∑ s ∈ F_B, ((1 / (B : ℝ)) * ∑ i ∈ s, g i p) =
        (1 / (N : ℝ)) * ∑ i : Fin N, g i p) ∧
    (1 / (F_B.card : ℝ)) *
      ∑ s ∈ F_B, ∑ p : Fin P, ((1 / (B : ℝ)) * ∑ i ∈ s, gIntra i p) ^ 2 ≤
        (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) * (dirichletEnergy / lam1) := by
  intro F_B
  refine ⟨fun p => powersetCard_linear_avg (by omega) hB_pos hB_lt.le (fun i => g i p), ?_⟩
  have hexact : (1 / (F_B.card : ℝ)) *
      ∑ s ∈ F_B, ∑ p : Fin P, ((1 / (B : ℝ)) * ∑ i ∈ s, gIntra i p) ^ 2 =
      (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) *
        ((1 / (N : ℝ)) * ∑ i : Fin N, ∑ p : Fin P, (gIntra i p) ^ 2) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    calc ∑ p : Fin P, (1 / (F_B.card : ℝ)) *
          ∑ s ∈ F_B, ((1 / (B : ℝ)) * ∑ i ∈ s, gIntra i p) ^ 2
        = ∑ p : Fin P, (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) *
            ((1 / (N : ℝ)) * ∑ i : Fin N, (gIntra i p) ^ 2) :=
            Finset.sum_congr rfl fun p _ =>
              powersetCard_centered_sq_avg hN hB_pos hB_lt (fun i => gIntra i p) (hmean p)
      _ = (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) *
            ((1 / (N : ℝ)) * ∑ i : Fin N, ∑ p : Fin P, (gIntra i p) ^ 2) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  have hcB_nn : 0 ≤ ((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1)) := by
    have hBN : (B : ℝ) < (N : ℝ) := by exact_mod_cast hB_lt
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have hvar_le : (1 / (N : ℝ)) * ∑ i : Fin N, ∑ p : Fin P, (gIntra i p) ^ 2 ≤
      dirichletEnergy / lam1 := (le_div_iff₀ hlam1).mpr (by linarith)
  rw [hexact]
  exact mul_le_mul_of_nonneg_left hvar_le hcB_nn

end MiniBatchVariance

section MildEtaZeroTube
open Matrix
open scoped BigOperators
open Paper.Library.CoherentFitting.SpacetimeClosure.MildEtaZeroTubeDischarge

/-- **Theorem M1(1) (limit-purged Mild-`η` Secant Bi-Lipschitz Lower Bound & Strict Injectivity)**:
If `g` is `L_lip`-secant-Lipschitz on `U` in squared Euclidean norm and `0 ≤ η`, `0 ≤ L_lip`,
`η * L_lip < 1`, then `step η g` satisfies `(1 - η L_lip)^2 ‖θ - θ'‖² ≤ ‖step η g θ - step η g θ'‖²`
and is strictly injective on `U`. -/
theorem mild_eta_secant_bi_lipschitz_injective {P : ℕ}
    (U : Set (Fin P → ℝ)) (g : (Fin P → ℝ) → (Fin P → ℝ)) {η L_lip : ℝ}
    (hη : 0 ≤ η) (hL : 0 ≤ L_lip) (hηL : η * L_lip < 1)
    (hlip : ∀ θ ∈ U, ∀ θ' ∈ U,
      ∑ p : Fin P, (g θ p - g θ' p) ^ 2 ≤ L_lip ^ 2 * ∑ p : Fin P, (θ p - θ' p) ^ 2) :
    (∀ θ ∈ U, ∀ θ' ∈ U,
      (1 - η * L_lip) ^ 2 * ∑ p : Fin P, (θ p - θ' p) ^ 2 ≤
        ∑ p : Fin P, (step η g θ p - step η g θ' p) ^ 2) ∧
    Set.InjOn (step η g) U := by
  have hexp : ∀ θ ∈ U, ∀ θ' ∈ U,
      (1 - η * L_lip) ^ 2 * ∑ p : Fin P, (θ p - θ' p) ^ 2 ≤
        ∑ p : Fin P, (step η g θ p - step η g θ' p) ^ 2 := by
    intro θ hθ θ' hθ'
    have hscaled : ∑ p : Fin P, (η * (g θ p - g θ' p)) ^ 2 ≤
        (η * L_lip) ^ 2 * ∑ p : Fin P, (θ p - θ' p) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (hlip θ hθ θ' hθ') (sq_nonneg η)
      refine (Eq.le ?_).trans (hmul.trans_eq (by ring))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine (rev_triangle_sq_sum (fun p => θ p - θ' p) (fun p => η * (g θ p - g θ' p))
      (mul_nonneg hη hL) hηL.le hscaled).trans_eq (Finset.sum_congr rfl fun p _ => ?_)
    dsimp [step]
    ring
  refine ⟨hexp, fun θ hθ θ' hθ' hEq => ?_⟩
  have hzero : ∑ p : Fin P, (step η g θ p - step η g θ' p) ^ 2 = 0 := by
    rw [hEq]
    simp
  have hpos : 0 < (1 - η * L_lip) ^ 2 := sq_pos_of_pos (by linarith)
  have hmul0 : (1 - η * L_lip) ^ 2 * ∑ p : Fin P, (θ p - θ' p) ^ 2 ≤ 0 :=
    (hexp θ hθ θ' hθ').trans_eq hzero
  have hdist0 : ∑ p : Fin P, (θ p - θ' p) ^ 2 ≤ 0 := by
    by_contra hgt
    linarith [mul_pos hpos (lt_of_not_ge hgt)]
  ext p
  have hp0 := (Finset.single_le_sum (fun q _ => sq_nonneg (θ q - θ' q))
    (Finset.mem_univ p)).trans hdist0
  linarith [sq_eq_zero_iff.mp (le_antisymm hp0 (sq_nonneg (θ p - θ' p)))]

end MildEtaZeroTube

section HorizonFreePerturbation
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure

/-- **Corollary 2C (limit-purged Combined `(T, η)`-Free Polynomial Perturbation Closure at Goal `ε_goal`)**. -/
theorem ce_polynomial_goal_perturbation_closure {n p : ℕ}
    (J : ℕ → Matrix (Fin n) (Fin p) ℝ) (H_res : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Δ ξ : ℕ → (Fin p → ℝ)) (lam_max r_ce : ℕ → ℝ)
    {η μ_act C_H C_src L_0 ε_goal e_0 : ℝ} (τ_hit : ℕ)
    (hη : 0 < η) (hμ : 0 < μ_act) (hημ : η * μ_act ≤ 1)
    (hCH : 0 ≤ C_H) (hCsrc : 0 ≤ C_src) (he0 : 0 ≤ e_0)
    (hε : 0 < ε_goal) (hεL : ε_goal ≤ L_0) (hΔ0 : Δ 0 = 0)
    (hlam : ∀ t < τ_hit, 0 ≤ lam_max t) (hr_nn : ∀ t < τ_hit, 0 ≤ r_ce t)
    (hr_harm : ∀ t < τ_hit, r_ce t ≤ L_0 / (1 + η * μ_act * (t : ℝ)))
    (hhit : 1 + η * μ_act * (τ_hit : ℝ) ≤ L_0 / ε_goal)
    (hJ : ∀ t < τ_hit, ∀ w : Fin n → ℝ, vecNormSq ((J t)ᵀ *ᵥ w) ≤ lam_max t * vecNormSq w)
    (hstep_gn : ∀ t < τ_hit, η * lam_max t ≤ 2)
    (hH : ∀ t < τ_hit, ∀ v : Fin p → ℝ, vecNorm (H_res t *ᵥ v) ≤ C_H * r_ce t * vecNorm v)
    (hξ : ∀ t < τ_hit, vecNorm (ξ t) ≤ η * C_src * r_ce t * e_0)
    (hrec : ∀ t < τ_hit,
      Δ (t + 1) = (Δ t - η • (((J t)ᵀ * J t) *ᵥ Δ t)) + η • (H_res t *ᵥ Δ t) + ξ t) :
    vecNorm (Δ τ_hit) ≤
      ((L_0 / ε_goal) ^ (2 * C_H * L_0 / μ_act)) *
        ((2 * C_src * L_0 / μ_act) * Real.log (L_0 / ε_goal) * e_0) := by
  have hprod := coupled_gn_residual_step_and_product J H_res Δ ξ lam_max r_ce τ_hit
    hη.le hCH hCsrc he0 hΔ0 hlam hr_nn hJ hstep_gn hH hξ hrec
  have hbud := ce_harmonic_residual_telescoping_log_bound r_ce τ_hit
    hη hμ hημ hε hεL hr_nn hr_harm hhit
  have hamp := ce_polynomial_goal_amplification_bound r_ce τ_hit
    hη hμ hημ hCH hε hεL hr_nn hr_harm hhit
  have hS_nn : 0 ≤ ∑ t ∈ Finset.range τ_hit, η * r_ce t :=
    Finset.sum_nonneg fun t ht => mul_nonneg hη.le (hr_nn t (Finset.mem_range.mp ht))
  have hrpow_nn : 0 ≤ (L_0 / ε_goal) ^ (2 * C_H * L_0 / μ_act) :=
    (Real.exp_pos _).le.trans hamp
  have hlin : C_src * (∑ t ∈ Finset.range τ_hit, η * r_ce t) * e_0 ≤
      (2 * C_src * L_0 / μ_act) * Real.log (L_0 / ε_goal) * e_0 := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbud hCsrc) he0
    linarith [show C_src * ((2 * L_0 / μ_act) * Real.log (L_0 / ε_goal)) * e_0 =
      (2 * C_src * L_0 / μ_act) * Real.log (L_0 / ε_goal) * e_0 by ring]
  exact hprod.trans
    (mul_le_mul hamp hlin (mul_nonneg (mul_nonneg hCsrc hS_nn) he0) hrpow_nn)

end HorizonFreePerturbation

end
end Paper.Chapters.AppA_SupportingLemmas.BaseSimplicityMinibatch
