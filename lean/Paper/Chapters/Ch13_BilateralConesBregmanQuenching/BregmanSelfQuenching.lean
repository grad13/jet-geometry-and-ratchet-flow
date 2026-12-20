module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
public import Paper.Library.RatchetFlow.ConesAndBregman.MarginQuenchingClass

/-!
# `Paper.Chapters.Ch13_BilateralConesBregmanQuenching.BregmanSelfQuenching`

Chapter 13 (`\label{thm:ch10-bregman-margin-loss}`):
Bregman–Margin Self-Regulating Loss Class, Logistic/DPO/InfoNCE witnesses, and MSE non-attenuation converse.
-/

namespace Paper.Chapters.Ch13_BilateralConesBregmanQuenching.BregmanSelfQuenching

open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
open Paper.Library.RatchetFlow.ConesAndBregman.MarginQuenchingClass
export Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
  (logistic_dpo_is_bregman_margin_loss_and_self_attenuates
   infoNCE_contrastive_is_bregman_margin_loss
   mse_fails_monotone_margin_attenuation_witness)
export Paper.Library.RatchetFlow.ConesAndBregman.MarginQuenchingClass
  (BregmanMarginSelfRegulatingLoss
   bregmanMarginSelfRegulating_grad_quenching
   bregmanMarginSelfRegulating_implies_margin_quenching
   binaryLogisticSelfRegulatingLoss
   binaryLogistic_is_bregmanMarginSelfRegulating
   infoNCEMargin
   infoNCESelfRegulatingLoss
   infoNCE_is_bregmanMarginSelfRegulating
   mseBregmanMarginLoss
   mse_not_bregmanMarginSelfRegulating)

@[expose] public section
noncomputable section
set_option autoImplicit false

section BregmanStopping

/-- **Theorem 1 (`universal_bregman_simplicity_stopping_dichotomy`)**: Coordinate-free simplicity stopping dichotomy. -/
theorem universal_bregman_simplicity_stopping_dichotomy {P I : Type*} [Fintype P] [Fintype I]
    (B : BregmanMarginLoss I) (Φ : (P → ℝ) → (I → ℝ)) (J : (P → ℝ) → (P → ℝ) → (I → ℝ))
    (Jstar : (P → ℝ) → (I → ℝ) → (P → ℝ)) (θ : ℕ → P → ℝ) (T : ℕ) {η Λ_1 c_act ε_goal : ℝ}
    (hη : 0 < η) (_hΛ : 0 < Λ_1) (hc : 0 < c_act) (_hε : 0 < ε_goal) (hstep : η * (B.L_smooth * Λ_1) ≤ 1)
    (hadj : ∀ (ϑ v : P → ℝ) (w : I → ℝ), dotProduct (J ϑ v) w = dotProduct v (Jstar ϑ w))
    (htraj : ∀ t < T, ε_goal < B.loss (Φ (θ t)) →
      let g_t := Jstar (θ t) (B.grad (Φ (θ t))); let r_t := Φ (θ (t + 1)) - Φ (θ t) + η • J (θ t) g_t
      θ (t + 1) = θ t - η • g_t ∧ dotProduct (J (θ t) g_t) (J (θ t) g_t) ≤ Λ_1 * dotProduct g_t g_t ∧
      |dotProduct (B.grad (Φ (θ t))) r_t| ≤ (η / 16) * dotProduct g_t g_t ∧
      B.L_smooth * dotProduct r_t r_t ≤ (η / 24) * dotProduct g_t g_t ∧ c_act ≤ dotProduct g_t g_t) :
    let Δ_drop := (η / 8) * c_act
    0 < Δ_drop ∧ ((∃ t ≤ T, B.loss (Φ (θ t)) ≤ ε_goal) ∨
      B.loss (Φ (θ T)) ≤ B.loss (Φ (θ 0)) - (T : ℝ) * Δ_drop) ∧
    (B.loss (Φ (θ 0)) - ε_goal ≤ (T : ℝ) * Δ_drop → ∃ t ≤ T, B.loss (Φ (θ t)) ≤ ε_goal) ∧
    (∀ (t_star : ℕ), (∀ t ≥ t_star, θ (t + 1) = θ t) → ∀ t ≥ t_star, θ t = θ t_star) ∧
    (∀ (v : P → ℝ) (t : ℕ), t < T → ε_goal < B.loss (Φ (θ t)) → J (θ t) v = 0 →
      dotProduct v (θ (t + 1)) = dotProduct v (θ t)) :=
  bregman_simplicity_stopping_core B Φ J Jstar θ T hη hc hstep hadj htraj

end BregmanStopping

end
end
end Paper.Chapters.Ch13_BilateralConesBregmanQuenching.BregmanSelfQuenching
