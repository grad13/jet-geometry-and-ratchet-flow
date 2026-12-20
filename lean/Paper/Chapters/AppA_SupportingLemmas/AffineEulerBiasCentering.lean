module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.HyperbolicCoupled.AffineBiasedReLUEuler
import Mathlib.Tactic

/-!
# `Paper.Chapters.AppA_SupportingLemmas.AffineEulerBiasCentering`

Chapter 13 monograph theorems for universal adjacent-layer affine Euler work conservation,
`1`-homogeneous mini-batch SGD lock-step, and bias DC-centering vs. the Cho–Saul collinearity
wall (`0 sorry`, `0 admit`, limit-purged):
1. `universal_adjacent_affine_layers_euler_defect_identity`: universal adjacent-layer Euler
   work identity with exact `eulerDefectVec`.
2. `homogeneous_adjacent_affine_layers_exact_euler_conservation`,
   `adjacent_biased_relu_layers_exact_euler_conservation`,
   `adjacent_biased_leakyRelu_layers_exact_euler_conservation`, and
   `homogeneous_adjacent_minibatch_sgd_lockstep_bound`.
3. `readout_zerosum_and_bias_centering_break_chosaul_dc_wall` and
   `bias_free_chosaul_common_mode_collinearity`.
-/

@[expose] public section
namespace Paper.Chapters.AppA_SupportingLemmas.AffineEulerBiasCentering
open Paper.Library.Common.LinearAlgebra

open Matrix
open scoped BigOperators Matrix
open Paper.Library.RatchetFlow.HyperbolicCoupled.AffineBiasedReLUEuler

noncomputable section
set_option autoImplicit false

/-! ## 1. Universal Adjacent-Layer Affine Euler Identity & `1`-Homogeneous Specializations -/

/-- **Master Theorem 1A (`universal_adjacent_affine_layers_euler_defect_identity`)**:
For ANY Layer-1 `(σ, s)`, ANY Layer-2 slope `s₂`, ANY biases `b₁, b₂`, and ANY mini-batch,
`⟨W₂, g_{W₂}⟩_F = ⟨W₁, g_{W₁}⟩_F + ⟨b₁, g_{b₁}⟩ + w_batch ∑_a ⟨eulerDefectVec σ s z₁(a), p_mid(a)⟩`. -/
theorem universal_adjacent_affine_layers_euler_defect_identity (σ s s₂ : ℝ → ℝ)
    {B m_out m_mid m_in : ℕ} (w_batch : ℝ)
    (W₁ : Matrix (Fin m_mid) (Fin m_in) ℝ) (b₁ : Fin m_mid → ℝ)
    (W₂ : Matrix (Fin m_out) (Fin m_mid) ℝ) (b₂ : Fin m_out → ℝ)
    (h_in : Fin B → Fin m_in → ℝ) (p_out : Fin B → Fin m_out → ℝ) :
    let h_mid : Fin B → Fin m_mid → ℝ := fun a => actVec σ (preact W₁ b₁ (h_in a))
    let p_mid : Fin B → Fin m_mid → ℝ := genPullbackP s₂ W₂ b₂ h_mid p_out
    frobInner W₂ (genGradW s₂ w_batch W₂ b₂ h_mid p_out) =
      frobInner W₁ (genGradW s w_batch W₁ b₁ h_in p_mid) + dotProduct b₁ (genGradB s w_batch W₁ b₁ h_in p_mid) +
        w_batch * ∑ a : Fin B, dotProduct (eulerDefectVec σ s (preact W₁ b₁ (h_in a))) (p_mid a) := by
  intro h_mid p_mid
  rw [universal_affine_interface_work_with_defect σ s w_batch W₁ b₁ h_in p_mid,
      universal_frobInner_genGradW_eq_pullback_work s₂ w_batch W₂ b₂ h_mid p_out]

/-- **Master Theorem 2A (`homogeneous_adjacent_affine_layers_exact_euler_conservation`)**:
For ANY positively `1`-homogeneous Layer-1 pair `IsPointwiseEuler σ s` and ANY Layer-2 slope `s₂`,
`⟨W₁, g_{W₁}⟩_F + ⟨b₁, g_{b₁}⟩ = ⟨W₂, g_{W₂}⟩_F` holds identically for ALL biases `b₁, b₂`. -/
theorem homogeneous_adjacent_affine_layers_exact_euler_conservation
    {σ s : ℝ → ℝ} (hE : IsPointwiseEuler σ s) (s₂ : ℝ → ℝ) {B m_out m_mid m_in : ℕ} (w_batch : ℝ)
    (W₁ : Matrix (Fin m_mid) (Fin m_in) ℝ) (b₁ : Fin m_mid → ℝ)
    (W₂ : Matrix (Fin m_out) (Fin m_mid) ℝ) (b₂ : Fin m_out → ℝ)
    (h_in : Fin B → Fin m_in → ℝ) (p_out : Fin B → Fin m_out → ℝ) :
    let h_mid : Fin B → Fin m_mid → ℝ := fun a => actVec σ (preact W₁ b₁ (h_in a))
    let p_mid : Fin B → Fin m_mid → ℝ := genPullbackP s₂ W₂ b₂ h_mid p_out
    frobInner W₁ (genGradW s w_batch W₁ b₁ h_in p_mid) + dotProduct b₁ (genGradB s w_batch W₁ b₁ h_in p_mid) =
      frobInner W₂ (genGradW s₂ w_batch W₂ b₂ h_mid p_out) := by
  intro h_mid p_mid
  have hu := universal_adjacent_affine_layers_euler_defect_identity σ s s₂ w_batch W₁ b₁ W₂ b₂ h_in p_out
  dsimp only at hu
  have h0 : ∑ a : Fin B, dotProduct (eulerDefectVec σ s (preact W₁ b₁ (h_in a))) (p_mid a) = 0 :=
    Finset.sum_eq_zero fun _ _ => by simp [eulerDefectVec_eq_zero_of_isPointwiseEuler hE]
  rw [h0, mul_zero, add_zero] at hu; exact hu.symm

/-- **Theorem (`adjacent_biased_relu_layers_exact_euler_conservation`)**: `ReLU` Euler conservation. -/
theorem adjacent_biased_relu_layers_exact_euler_conservation {B m_out m_mid m_in : ℕ} (w_batch : ℝ)
    (W₁ : Matrix (Fin m_mid) (Fin m_in) ℝ) (b₁ : Fin m_mid → ℝ)
    (W₂ : Matrix (Fin m_out) (Fin m_mid) ℝ) (b₂ : Fin m_out → ℝ)
    (h_in : Fin B → Fin m_in → ℝ) (p_out : Fin B → Fin m_out → ℝ) :
    let h_mid : Fin B → Fin m_mid → ℝ := fun s => reluVec (preact W₁ b₁ (h_in s))
    let p_mid : Fin B → Fin m_mid → ℝ := pullbackP W₂ b₂ h_mid p_out
    frobInner W₁ (gradW w_batch W₁ b₁ h_in p_mid) + dotProduct b₁ (gradB w_batch W₁ b₁ h_in p_mid) =
      frobInner W₂ (gradW w_batch W₂ b₂ h_mid p_out) :=
  homogeneous_adjacent_affine_layers_exact_euler_conservation
    relu_isPointwiseEuler reluSlope w_batch W₁ b₁ W₂ b₂ h_in p_out

/-- `LeakyReLU` / `PReLU` adjacent affine Euler conservation for arbitrary slopes `α₁, α₂ : ℝ`. -/
theorem adjacent_biased_leakyRelu_layers_exact_euler_conservation (α₁ α₂ : ℝ)
    {B m_out m_mid m_in : ℕ} (w_batch : ℝ)
    (W₁ : Matrix (Fin m_mid) (Fin m_in) ℝ) (b₁ : Fin m_mid → ℝ)
    (W₂ : Matrix (Fin m_out) (Fin m_mid) ℝ) (b₂ : Fin m_out → ℝ)
    (h_in : Fin B → Fin m_in → ℝ) (p_out : Fin B → Fin m_out → ℝ) :
    let h_mid : Fin B → Fin m_mid → ℝ := fun s => actVec (leakyRelu α₁) (preact W₁ b₁ (h_in s))
    let p_mid : Fin B → Fin m_mid → ℝ := genPullbackP (leakyReluSlope α₂) W₂ b₂ h_mid p_out
    frobInner W₁ (genGradW (leakyReluSlope α₁) w_batch W₁ b₁ h_in p_mid) +
        dotProduct b₁ (genGradB (leakyReluSlope α₁) w_batch W₁ b₁ h_in p_mid) =
      frobInner W₂ (genGradW (leakyReluSlope α₂) w_batch W₂ b₂ h_mid p_out) :=
  homogeneous_adjacent_affine_layers_exact_euler_conservation
    (leakyRelu_isPointwiseEuler α₁) (leakyReluSlope α₂) w_batch W₁ b₁ W₂ b₂ h_in p_out

/-- End-to-end `T`-step mini-batch SGD lock-step bound for ANY `1`-homogeneous `(σ, s)`. -/
theorem homogeneous_adjacent_minibatch_sgd_lockstep_bound
    {σ s : ℝ → ℝ} (hE : IsPointwiseEuler σ s) (s₂ : ℝ → ℝ)
    {B m_out m_mid m_in : ℕ} (T : ℕ) (η B₁ B₂ : ℝ) (w_batch : ℕ → ℝ)
    (W₁ : ℕ → Matrix (Fin m_mid) (Fin m_in) ℝ) (b₁ : ℕ → Fin m_mid → ℝ)
    (W₂ : ℕ → Matrix (Fin m_out) (Fin m_mid) ℝ) (b₂ : ℕ → Fin m_out → ℝ)
    (h_in : ℕ → Fin B → Fin m_in → ℝ) (p_out : ℕ → Fin B → Fin m_out → ℝ)
    (hW₁ : ∀ t < T, let h_mid := fun a => actVec σ (preact (W₁ t) (b₁ t) (h_in t a))
      W₁ (t + 1) = W₁ t - η • genGradW s (w_batch t) (W₁ t) (b₁ t) (h_in t) (genPullbackP s₂ (W₂ t) (b₂ t) h_mid (p_out t)))
    (hb₁ : ∀ t < T, let h_mid := fun a => actVec σ (preact (W₁ t) (b₁ t) (h_in t a))
      b₁ (t + 1) = b₁ t - η • genGradB s (w_batch t) (W₁ t) (b₁ t) (h_in t) (genPullbackP s₂ (W₂ t) (b₂ t) h_mid (p_out t)))
    (hW₂ : ∀ t < T, let h_mid := fun a => actVec σ (preact (W₁ t) (b₁ t) (h_in t a))
      W₂ (t + 1) = W₂ t - η • genGradW s₂ (w_batch t) (W₂ t) (b₂ t) h_mid (p_out t))
    (hη : 0 ≤ η)
    (hB₁ : (∑ t ∈ Finset.range T, let h_mid := fun a => actVec σ (preact (W₁ t) (b₁ t) (h_in t a))
      let p_mid := genPullbackP s₂ (W₂ t) (b₂ t) h_mid (p_out t)
      η * (frobSq (genGradW s (w_batch t) (W₁ t) (b₁ t) (h_in t) p_mid) +
        vecSq (genGradB s (w_batch t) (W₁ t) (b₁ t) (h_in t) p_mid))) ≤ B₁)
    (hB₂ : (∑ t ∈ Finset.range T, let h_mid := fun a => actVec σ (preact (W₁ t) (b₁ t) (h_in t a))
      η * frobSq (genGradW s₂ (w_batch t) (W₂ t) (b₂ t) h_mid (p_out t))) ≤ B₂) :
    |(frobSq (W₁ T) + vecSq (b₁ T) - frobSq (W₂ T)) -
      (frobSq (W₁ 0) + vecSq (b₁ 0) - frobSq (W₂ 0))| ≤ η * max B₁ B₂ :=
  (affine_biased_relu_lockstep_trajectory_bound T η B₁ B₂
    W₁ (fun t => genGradW s (w_batch t) (W₁ t) (b₁ t) (h_in t)
      (genPullbackP s₂ (W₂ t) (b₂ t) (fun a => actVec σ (preact (W₁ t) (b₁ t) (h_in t a))) (p_out t)))
    b₁ (fun t => genGradB s (w_batch t) (W₁ t) (b₁ t) (h_in t)
      (genPullbackP s₂ (W₂ t) (b₂ t) (fun a => actVec σ (preact (W₁ t) (b₁ t) (h_in t a))) (p_out t)))
    W₂ (fun t => genGradW s₂ (w_batch t) (W₂ t) (b₂ t)
      (fun a => actVec σ (preact (W₁ t) (b₁ t) (h_in t a))) (p_out t))
    hW₁ hb₁ hW₂
    (fun t _ => homogeneous_adjacent_affine_layers_exact_euler_conservation
      hE s₂ (w_batch t) (W₁ t) (b₁ t) (W₂ t) (b₂ t) (h_in t) (p_out t))
    hη hB₁ hB₂).2.2.2

/-! ## 2. Zero-Sum Readout & Bias DC-Centering vs. Cho–Saul Collinearity Wall -/

/-- **Master Theorem 4 (`readout_zerosum_and_bias_centering_break_chosaul_dc_wall`)**:
Zero-sum readout DC annihilation + `ReLU` bias-centered orthogonality and contrast preservation. -/
theorem readout_zerosum_and_bias_centering_break_chosaul_dc_wall {B m m_out m_in : ℕ}
    (r : Fin B → ℝ) (hr : ∑ s : Fin B, r s = 0) (μ_dc : Fin m → ℝ) (c : Fin B → Fin m → ℝ)
    (W : Matrix (Fin m_out) (Fin m_in) ℝ) (bar_h d : Fin m_in → ℝ) :
    (∑ s : Fin B, r s • (μ_dc + c s) = ∑ s : Fin B, r s • c s) ∧
      (preact W (b_center W bar_h) (bar_h + d) = W *ᵥ d ∧
        preact W (b_center W bar_h) (bar_h - d) = -(W *ᵥ d) ∧
        dotProduct (reluVec (preact W (b_center W bar_h) (bar_h + d)))
          (reluVec (preact W (b_center W bar_h) (bar_h - d))) = 0 ∧
        reluVec (preact W (b_center W bar_h) (bar_h + d)) -
          reluVec (preact W (b_center W bar_h) (bar_h - d)) = W *ᵥ d) := by
  rcases bias_centering_preact_cancellation W bar_h d with ⟨hp, hm⟩
  refine ⟨readout_zerosum_dc_annihilation r hr μ_dc c, hp, hm,
    complementary_support_bias_centering_orthogonality relu_mul_relu_neg W bar_h d, ?_⟩
  rw [hp, hm]; ext i; simp [reluVec, actVec, relu_sub_relu_neg]

/-- **Honest Converse (`bias_free_chosaul_common_mode_collinearity`)**: bias-free positive-orthant wall. -/
theorem bias_free_chosaul_common_mode_collinearity {m_out m_in : ℕ}
    (W : Matrix (Fin m_out) (Fin m_in) ℝ) (bar_h d : Fin m_in → ℝ)
    (hdom : ∀ i : Fin m_out, |(W *ᵥ d) i| ≤ (W *ᵥ bar_h) i) :
    dotProduct (reluVec (preact W 0 (bar_h + d))) (reluVec (preact W 0 (bar_h - d))) =
      vecSq (W *ᵥ bar_h) - vecSq (W *ᵥ d) := by
  have hp : reluVec (preact W 0 (bar_h + d)) = W *ᵥ bar_h + W *ᵥ d := by
    ext i; simp [reluVec, actVec, relu, preact, Matrix.mulVec_add]; linarith [(abs_le.mp (hdom i)).1]
  have hm : reluVec (preact W 0 (bar_h - d)) = W *ᵥ bar_h - W *ᵥ d := by
    ext i; simp [reluVec, actVec, relu, preact, sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg]
    exact (abs_le.mp (hdom i)).2
  rw [hp, hm]; unfold dotProduct vecSq; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; simp only [Pi.add_apply, Pi.sub_apply]; ring

end
end Paper.Chapters.AppA_SupportingLemmas.AffineEulerBiasCentering
