module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanDischarge.AbstractDischarge

/-!
# `BregmanDischarge.BinaryLogisticDischarge`

Phase II (`T_1 → τ_*`) binary two-valley logistic `[Full Trajectory Discharge]`
(`bregman_binary_logistic_discharge`).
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

/-! ## Section 4 — Binary Two-Valley Logistic & General `(N, C)` Empirical CE Discharge -/

private lemma aug_binary_coercivity {m : ℕ} (h_p h_n : Fin m → ℝ) :
    let H_0 : Matrix (Fin 2) (Fin (m + 1)) ℝ := Matrix.of fun i => Fin.snoc (if i = 0 then h_p else h_n) (1 : ℝ)
    let μ_act : ℝ := min (vecNormSq (h_p - h_n) / (2 * (2 + vecNormSq (h_p + h_n)))) (3 / 2 : ℝ)
    ∀ v : Fin 2 → ℝ, μ_act * (v ⬝ᵥ v) ≤ (((1 : Matrix (Fin 2) (Fin 2) ℝ) * H_0)ᵀ *ᵥ v) ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℝ) * H_0)ᵀ *ᵥ v) := by
  intro H_0 μ_act v
  let a : Fin m → ℝ := h_p - h_n
  let b : Fin m → ℝ := h_p + h_n
  let x : ℝ := (v 0 - v 1) / 2
  let y : ℝ := (v 0 + v 1) / 2
  have hvv : v ⬝ᵥ v = 2 * (x ^ 2 + y ^ 2) := by
    simp only [Fin.sum_univ_two, dotProduct, x, y]; ring
  have hquad : (((1 : Matrix (Fin 2) (Fin 2) ℝ) * H_0)ᵀ *ᵥ v) ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℝ) * H_0)ᵀ *ᵥ v) =
      vecNormSq (fun j : Fin m => x * a j + y * b j) + 4 * y ^ 2 := by
    rw [Matrix.one_mul]
    have hsplit : ((H_0)ᵀ *ᵥ v) = Fin.snoc (fun j : Fin m => x * a j + y * b j) (2 * y) := by
      ext r; induction r using Fin.lastCases with
      | last =>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, H_0, Fin.snoc, y]; ring
      | cast j =>
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
          H_0, Matrix.of_apply, Fin.snoc_castSucc, a, b, x, y]
        simp; ring
    rw [hsplit]
    unfold dotProduct vecNormSq
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [show (2 * y) * (2 * y) = 4 * y ^ 2 by ring]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  set t : ℝ := 1 + vecNormSq b
  have ht_pos : 0 < t := by dsimp [t]; linarith [vecNormSq_nonneg b]
  have hpt : ∀ j : Fin m, (x * a j) ^ 2 / (1 + t) ≤ (x * a j + y * b j) ^ 2 + (y * b j) ^ 2 / t := fun j => by
    rw [div_le_iff₀ (by linarith : 0 < 1 + t)]
    have hid : (t * (x * a j + y * b j) + y * b j) ^ 2 ≥ 0 := sq_nonneg _
    have hmul : t * (x * a j) ^ 2 ≤ t * (1 + t) * (x * a j + y * b j) ^ 2 + (1 + t) * (y * b j) ^ 2 := by
      nlinarith [show x * a j = (x * a j + y * b j) - y * b j by ring]
    exact le_of_mul_le_mul_left (hmul.trans_eq (by field_simp [ht_pos.ne'])) ht_pos
  have hsum : x ^ 2 * vecNormSq a / (1 + t) ≤ vecNormSq (fun j => x * a j + y * b j) + y ^ 2 * vecNormSq b / t := by
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div] at hs
    have hL : ∑ j : Fin m, (x * a j) ^ 2 = x ^ 2 * vecNormSq a := by
      unfold vecNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hR : ∑ j : Fin m, (y * b j) ^ 2 = y ^ 2 * vecNormSq b := by
      unfold vecNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rwa [hL, hR] at hs
  have hbt : y ^ 2 * vecNormSq b / t ≤ y ^ 2 := by
    rw [div_le_iff₀ ht_pos]; dsimp [t]; nlinarith [sq_nonneg y, vecNormSq_nonneg b]
  have hlow : (vecNormSq a / (2 + vecNormSq b)) * x ^ 2 + 3 * y ^ 2 ≤
      vecNormSq (fun j => x * a j + y * b j) + 4 * y ^ 2 := by
    have h1 : 1 + t = 2 + vecNormSq b := by dsimp [t]; ring
    rw [h1, show x ^ 2 * vecNormSq a / (2 + vecNormSq b) = (vecNormSq a / (2 + vecNormSq b)) * x ^ 2 by ring] at hsum
    linarith
  have hmin1 : 2 * μ_act ≤ vecNormSq a / (2 + vecNormSq b) := by
    dsimp [a, b]
    have hm : μ_act ≤ vecNormSq (h_p - h_n) / (2 * (2 + vecNormSq (h_p + h_n))) :=
      min_le_left _ _
    have h0 : 2 * (vecNormSq (h_p - h_n) / (2 * (2 + vecNormSq (h_p + h_n)))) =
        vecNormSq (h_p - h_n) / (2 + vecNormSq (h_p + h_n)) := by
      field_simp [(by linarith [vecNormSq_nonneg (h_p + h_n)] : (2 + vecNormSq (h_p + h_n)) ≠ 0)]
    linarith only [hm, h0]
  have hmin2 : 2 * μ_act ≤ 3 := by
    dsimp [μ_act]; linarith [min_le_right (vecNormSq (h_p - h_n) / (2 * (2 + vecNormSq (h_p + h_n)))) (3 / 2 : ℝ)]
  rw [hvv, hquad]
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- **Phase II (`T_1 → τ_*`) Binary Two-Valley Logistic `[Full Trajectory Discharge]`**:
the binary-logistic Phase II discharge engine to be coupled after Phase I (`0 → T_1`) feature
ignition (`WaveletSpacetimeClosure.two_phase_nonlazy_full_trajectory_discharge`).
Specializes `bregman_full_trajectory_discharge` to `binaryLogisticLoss` with bias-augmented
features `[h_±(θ), 1]` (`η_b = η_out`, `U = 1_2`), requiring ONLY Phase-II entry contrast
`0 < vecNormSq (h_pos θ_hid_0 - h_neg θ_hid_0)` and static ball bounds (zero `∀ t` premises!). -/
theorem bregman_binary_logistic_discharge {m : ℕ} {Θ_hid : Type*}
    (h_pos h_neg : Θ_hid → Fin m → ℝ)
    (d_hid : Θ_hid → Θ_hid → ℝ)
    (hd_nn : ∀ θ₁ θ₂ : Θ_hid, 0 ≤ d_hid θ₁ θ₂)
    (hd_self : ∀ θ : Θ_hid, d_hid θ θ = 0)
    (hd_tri : ∀ θ₁ θ₂ θ₃ : Θ_hid, d_hid θ₁ θ₃ ≤ d_hid θ₁ θ₂ + d_hid θ₂ θ₃)
    (step_hid : Θ_hid → (Fin m → ℝ) → ℝ → Θ_hid)
    (θ_hid_0 : Θ_hid) (w_out_0 : Fin m → ℝ) (b_out_0 : ℝ)
    {η_out η_hid Λ_0 B_H L_H B_hid G_hid_cap ε_goal : ℝ}
    (hBH0 : 0 ≤ B_H) (hε_goal : 0 < ε_goal)
    (hGhid_nn : 0 ≤ G_hid_cap) (hLH_nn : 0 ≤ L_H) (hBhid_nn : 0 ≤ B_hid)
    (hContrast0 : 0 < vecNormSq (h_pos θ_hid_0 - h_neg θ_hid_0))
    (hNorm0 : vecNormSq (h_pos θ_hid_0) ≤ Λ_0 ^ 2 ∧ vecNormSq (h_neg θ_hid_0) ≤ Λ_0 ^ 2)
    (hBH_act : B_H ≤ (1 / 4 : ℝ) * Real.sqrt
      (min (vecNormSq (h_pos θ_hid_0 - h_neg θ_hid_0) / (2 * (2 + vecNormSq (h_pos θ_hid_0 + h_neg θ_hid_0)))) (3 / 2 : ℝ)))
    (hBH_hid : L_H * B_hid ≤ B_H)
    (hLip_h : ∀ θ₁ θ₂ : Θ_hid, d_hid θ₁ θ_hid_0 ≤ B_hid → d_hid θ₂ θ_hid_0 ≤ B_hid →
      Real.sqrt (vecNormSq (h_pos θ₁ - h_pos θ₂) + vecNormSq (h_neg θ₁ - h_neg θ₂)) ≤ L_H * d_hid θ₁ θ₂)
    (hStep_hid : ∀ θ : Θ_hid, ∀ w : Fin m → ℝ, ∀ b : ℝ,
      d_hid θ θ_hid_0 ≤ B_hid →
      Real.sqrt (vecNormSq w + b ^ 2) ≤ Real.sqrt (vecNormSq w_out_0 + b_out_0 ^ 2) +
        Real.sqrt ((4 * binaryLogisticLoss (w_out_0 ⬝ᵥ h_pos θ_hid_0 + b_out_0)
            (w_out_0 ⬝ᵥ h_neg θ_hid_0 + b_out_0) /
          ((9 / 16 : ℝ) * min (vecNormSq (h_pos θ_hid_0 - h_neg θ_hid_0) / (2 * (2 + vecNormSq (h_pos θ_hid_0 + h_neg θ_hid_0)))) (3 / 2 : ℝ) *
            ((1 / 8 : ℝ) * (min (1 / 2 : ℝ) (ε_goal / 2)) ^ 2)) + 1) *
          (4 * binaryLogisticLoss (w_out_0 ⬝ᵥ h_pos θ_hid_0 + b_out_0)
            (w_out_0 ⬝ᵥ h_neg θ_hid_0 + b_out_0))) →
      d_hid (step_hid θ w b) θ ≤ η_hid * G_hid_cap)
    (hη_out_pos : 0 < η_out) (hη_out_1 : η_out ≤ 1)
    (hη_out_curv : η_out * (1 / 2 : ℝ) * (Real.sqrt (2 * Λ_0 ^ 2 + 2) + B_H) ^ 2 ≤ 1 / 2)
    (hη_out_W : η_out * (Real.sqrt (2 * Λ_0 ^ 2 + 2) + B_H) * Real.sqrt (1 / 2 : ℝ) ≤ 1)
    (hη_hid_nn : 0 ≤ η_hid)
    (hη_hid_drift :
      (4 * binaryLogisticLoss (w_out_0 ⬝ᵥ h_pos θ_hid_0 + b_out_0)
          (w_out_0 ⬝ᵥ h_neg θ_hid_0 + b_out_0) /
        ((9 / 16 : ℝ) * min (vecNormSq (h_pos θ_hid_0 - h_neg θ_hid_0) / (2 * (2 + vecNormSq (h_pos θ_hid_0 + h_neg θ_hid_0)))) (3 / 2 : ℝ) *
          ((1 / 8 : ℝ) * (min (1 / 2 : ℝ) (ε_goal / 2)) ^ 2)) + 1) *
        (η_hid * G_hid_cap) ≤ η_out * B_hid)
    (hη_hid_lin :
      Real.sqrt (1 / 2 : ℝ) * (L_H * (Real.sqrt (vecNormSq w_out_0 + b_out_0 ^ 2) +
        Real.sqrt ((4 * binaryLogisticLoss (w_out_0 ⬝ᵥ h_pos θ_hid_0 + b_out_0)
            (w_out_0 ⬝ᵥ h_neg θ_hid_0 + b_out_0) /
          ((9 / 16 : ℝ) * min (vecNormSq (h_pos θ_hid_0 - h_neg θ_hid_0) / (2 * (2 + vecNormSq (h_pos θ_hid_0 + h_neg θ_hid_0)))) (3 / 2 : ℝ) *
            ((1 / 8 : ℝ) * (min (1 / 2 : ℝ) (ε_goal / 2)) ^ 2)) + 1) *
          (4 * binaryLogisticLoss (w_out_0 ⬝ᵥ h_pos θ_hid_0 + b_out_0)
            (w_out_0 ⬝ᵥ h_neg θ_hid_0 + b_out_0))) + 1) * G_hid_cap) * η_hid ≤
        (η_out / 8) * ((9 / 16 : ℝ) * min (vecNormSq (h_pos θ_hid_0 - h_neg θ_hid_0) / (2 * (2 + vecNormSq (h_pos θ_hid_0 + h_neg θ_hid_0)))) (3 / 2 : ℝ) *
          ((1 / 8 : ℝ) * (min (1 / 2 : ℝ) (ε_goal / 2)) ^ 2)))
    (hη_hid_quad :
      (1 / 2 : ℝ) * (L_H * (Real.sqrt (vecNormSq w_out_0 + b_out_0 ^ 2) +
        Real.sqrt ((4 * binaryLogisticLoss (w_out_0 ⬝ᵥ h_pos θ_hid_0 + b_out_0)
            (w_out_0 ⬝ᵥ h_neg θ_hid_0 + b_out_0) /
          ((9 / 16 : ℝ) * min (vecNormSq (h_pos θ_hid_0 - h_neg θ_hid_0) / (2 * (2 + vecNormSq (h_pos θ_hid_0 + h_neg θ_hid_0)))) (3 / 2 : ℝ) *
            ((1 / 8 : ℝ) * (min (1 / 2 : ℝ) (ε_goal / 2)) ^ 2)) + 1) *
          (4 * binaryLogisticLoss (w_out_0 ⬝ᵥ h_pos θ_hid_0 + b_out_0)
            (w_out_0 ⬝ᵥ h_neg θ_hid_0 + b_out_0))) + 1) * G_hid_cap) ^ 2 * η_hid ^ 2 ≤
        (η_out / 8) * ((9 / 16 : ℝ) * min (vecNormSq (h_pos θ_hid_0 - h_neg θ_hid_0) / (2 * (2 + vecNormSq (h_pos θ_hid_0 + h_neg θ_hid_0)))) (3 / 2 : ℝ) *
          ((1 / 8 : ℝ) * (min (1 / 2 : ℝ) (ε_goal / 2)) ^ 2))) :
    let μ_act := min (vecNormSq (h_pos θ_hid_0 - h_neg θ_hid_0) / (2 * (2 + vecNormSq (h_pos θ_hid_0 + h_neg θ_hid_0)))) (3 / 2 : ℝ)
    let c_U := (1 / 8 : ℝ) * (min (1 / 2 : ℝ) (ε_goal / 2)) ^ 2
    let c_act := (9 / 16 : ℝ) * μ_act * c_U
    let L_0 := binaryLogisticLoss (w_out_0 ⬝ᵥ h_pos θ_hid_0 + b_out_0) (w_out_0 ⬝ᵥ h_neg θ_hid_0 + b_out_0)
    let B_out := Real.sqrt ((4 * L_0 / c_act + 1) * (4 * L_0))
    let T_max := Nat.ceil (4 * L_0 / (η_out * c_act)) + 1
    let step : Θ_hid × (Fin m → ℝ) × ℝ → Θ_hid × (Fin m → ℝ) × ℝ := fun p =>
      let fp := p.2.1 ⬝ᵥ h_pos p.1 + p.2.2
      let fn := p.2.1 ⬝ᵥ h_neg p.1 + p.2.2
      let qp := logisticResidual fp
      let qn := logisticResidual (-fn)
      (step_hid p.1 p.2.1 p.2.2,
       (fun j => p.2.1 j + (η_out / 2) * (qp * h_pos p.1 j - qn * h_neg p.1 j)),
       p.2.2 + (η_out / 2) * (qp - qn))
    let traj : ℕ → Θ_hid × (Fin m → ℝ) × ℝ := fun t => Nat.rec (θ_hid_0, w_out_0, b_out_0) (fun _ p => step p) t
    let f_p := fun t => (traj t).2.1 ⬝ᵥ h_pos (traj t).1 + (traj t).2.2
    let f_n := fun t => (traj t).2.1 ⬝ᵥ h_neg (traj t).1 + (traj t).2.2
    let grad_norm_sq := fun t =>
      let qp := logisticResidual (f_p t)
      let qn := logisticResidual (-f_n t)
      (1 / 4 : ℝ) * (vecNormSq (fun j => qp * h_pos (traj t).1 j - qn * h_neg (traj t).1 j) + (qp - qn) ^ 2)
    0 < c_act ∧
    ∃ τ_star : ℕ, τ_star ≤ T_max ∧
      binaryLogisticLoss (f_p τ_star) (f_n τ_star) ≤ ε_goal ∧
      (∀ t : ℕ, t < τ_star → ε_goal < binaryLogisticLoss (f_p t) (f_n t)) ∧
      (∑ s ∈ Finset.range τ_star, η_out * grad_norm_sq s ≤ 4 * L_0) ∧
      d_hid (traj τ_star).1 θ_hid_0 ≤ B_hid ∧
      Real.sqrt (vecNormSq ((traj τ_star).2.1 - w_out_0) + ((traj τ_star).2.2 - b_out_0) ^ 2) ≤ B_out ∧
      (∀ t : ℕ, t ≤ τ_star →
        d_hid (traj t).1 θ_hid_0 ≤ B_hid ∧
        Real.sqrt (vecNormSq ((traj t).2.1 - w_out_0) + ((traj t).2.2 - b_out_0) ^ 2) ≤ B_out) ∧
      (∀ {δ_hid_step : ℝ} (φ_hid : Θ_hid → ℝ), 0 < δ_hid_step →
        (∀ θ : Θ_hid, ∀ w : Fin m → ℝ, ∀ b : ℝ,
          d_hid θ θ_hid_0 ≤ B_hid →
          Real.sqrt (vecNormSq (w - w_out_0) + (b - b_out_0) ^ 2) ≤ B_out →
          η_hid * δ_hid_step ≤ φ_hid (step_hid θ w b) - φ_hid θ) →
        0 < η_hid → 1 ≤ τ_star →
        (τ_star : ℝ) * (η_hid * δ_hid_step) ≤ φ_hid (traj τ_star).1 - φ_hid θ_hid_0 ∧
        η_hid * δ_hid_step ≤ φ_hid (traj τ_star).1 - φ_hid θ_hid_0 ∧
        (traj τ_star).1 ≠ θ_hid_0) := by
  intro μ_act c_U c_act L_0 B_out T_max step traj f_p f_n grad_norm_sq
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1
  let H_aug : Θ_hid → Matrix (Fin 2) (Fin (m + 1)) ℝ := fun θ =>
    Matrix.of fun i => Fin.snoc (if i = 0 then h_pos θ else h_neg θ) (1 : ℝ)
  let packW : (Fin m → ℝ) → ℝ → Matrix (Fin (m + 1)) (Fin 1) ℝ := fun w b =>
    Matrix.of fun j (_ : Fin 1) => Fin.snoc (α := fun _ => ℝ) w b j
  let unpackW : Matrix (Fin (m + 1)) (Fin 1) ℝ → Fin m → ℝ := fun W j => W (Fin.castSucc j) 0
  let unpackB : Matrix (Fin (m + 1)) (Fin 1) ℝ → ℝ := fun W => W (Fin.last m) 0
  have hpack_frob : ∀ w b, frobSq (packW w b) = vecNormSq w + b ^ 2 := fun w b => by
    unfold frobSq vecNormSq packW
    simp only [Fin.sum_univ_one, Matrix.of_apply]
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc]
  have hpack_sub : ∀ w₁ w₂ : Fin m → ℝ, ∀ b₁ b₂ : ℝ,
      packW w₁ b₁ - packW w₂ b₂ = packW (w₁ - w₂) (b₁ - b₂) := fun w₁ w₂ b₁ b₂ => by
    ext j c; induction j using Fin.lastCases <;> simp [packW, Fin.snoc]
  have hprod_logit : ∀ θ w b,
      (H_aug θ * packW w b) 0 0 = w ⬝ᵥ h_pos θ + b ∧
      (H_aug θ * packW w b) 1 0 = w ⬝ᵥ h_neg θ + b := fun θ w b => by
    constructor <;>
    · simp only [H_aug, packW, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_castSucc, Fin.snoc_last,
        Fin.snoc_castSucc, dotProduct, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [one_mul]; congr 1; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  let lossM : Matrix (Fin 2) (Fin 1) ℝ → ℝ := fun F => binaryLogisticLoss (F 0 0) (F 1 0)
  let R_gradM : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun F =>
    ![![-(1 / 2 : ℝ) * logisticResidual (F 0 0)], ![(1 / 2 : ℝ) * logisticResidual (-F 1 0)]]
  have hLoss_nn : ∀ F : Matrix (Fin 2) (Fin 1) ℝ, 0 ≤ lossM F := fun F => by
    unfold lossM binaryLogisticLoss
    exact mul_nonneg (by positivity) (add_nonneg
      (Real.log_nonneg (by linarith [Real.exp_pos (-F 0 0)]))
      (Real.log_nonneg (by linarith [Real.exp_pos (F 1 0)])))
  have hBreg_loss : ∀ F Δ : Matrix (Fin 2) (Fin 1) ℝ,
      lossM (F + Δ) ≤ lossM F + frobInner (R_gradM F) Δ + ((1 / 2 : ℝ) / 2) * frobSq Δ := fun F Δ => by
    have hdpom := (logistic_dpo_is_bregman_margin_loss_and_self_attenuates zero_lt_one).2.2.1
    have hp := (hdpom (F 0 0) (Δ 0 0)).2
    have hn := (hdpom (-F 1 0) (-Δ 1 0)).2
    have hdp : dpoLoss 1 (F 0 0) = Real.log (1 + Real.exp (-F 0 0)) := by unfold dpoLoss; ring_nf
    have hdp' : dpoLoss 1 (F 0 0 + Δ 0 0) = Real.log (1 + Real.exp (-(F 0 0 + Δ 0 0))) := by
      unfold dpoLoss; ring_nf
    have hdn : dpoLoss 1 (-F 1 0) = Real.log (1 + Real.exp (F 1 0)) := by unfold dpoLoss; ring_nf
    have hdn' : dpoLoss 1 (-F 1 0 + -Δ 1 0) = Real.log (1 + Real.exp (F 1 0 + Δ 1 0)) := by
      unfold dpoLoss; ring_nf
    have hgp : dpoGrad 1 (F 0 0) = -logisticResidual (F 0 0) := by unfold dpoGrad logisticResidual; ring_nf
    have hgn : dpoGrad 1 (-F 1 0) = -logisticResidual (-F 1 0) := by unfold dpoGrad logisticResidual; ring_nf
    have hin : frobInner (R_gradM F) Δ =
        -(1 / 2 : ℝ) * logisticResidual (F 0 0) * Δ 0 0 + (1 / 2 : ℝ) * logisticResidual (-F 1 0) * Δ 1 0 := by
      simp [frobInner, R_gradM, Fin.sum_univ_two]
    have hfsq : frobSq Δ = (Δ 0 0) ^ 2 + (Δ 1 0) ^ 2 := by
      simp [frobSq, Fin.sum_univ_two]
    unfold lossM binaryLogisticLoss
    rw [Matrix.add_apply, Matrix.add_apply, hin, hfsq]
    rw [hdp, hdp', hgp] at hp
    rw [hdn, hdn', hgn] at hn
    linarith only [hp, hn]
  have hμ_pos : 0 < μ_act := by
    refine lt_min (div_pos hContrast0 ?_) (by norm_num)
    linarith [vecNormSq_nonneg (h_pos θ_hid_0 + h_neg θ_hid_0)]
  have hcU_pos : 0 < c_U := by
    have hm : 0 < min (1 / 2 : ℝ) (ε_goal / 2) := lt_min (by norm_num) (by linarith)
    positivity
  have hFrobH0 : frobSq (H_aug θ_hid_0) ≤ 2 * Λ_0 ^ 2 + 2 := by
    unfold frobSq H_aug
    rw [Fin.sum_univ_two]
    have h0 : ∑ j : Fin (m + 1), (Fin.snoc (h_pos θ_hid_0) (1 : ℝ) j) ^ 2 = vecNormSq (h_pos θ_hid_0) + 1 := by
      rw [Fin.sum_univ_castSucc]; simp [vecNormSq, Fin.snoc]
    have h1 : ∑ j : Fin (m + 1), (Fin.snoc (h_neg θ_hid_0) (1 : ℝ) j) ^ 2 = vecNormSq (h_neg θ_hid_0) + 1 := by
      rw [Fin.sum_univ_castSucc]; simp [vecNormSq, Fin.snoc]
    simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero, h0, h1]
    linarith [hNorm0.1, hNorm0.2]
  have hOp0 : ∀ G : Matrix (Fin (m + 1)) (Fin 1) ℝ,
      frobSq (H_aug θ_hid_0 * G) ≤ (Real.sqrt (2 * Λ_0 ^ 2 + 2)) ^ 2 * frobSq G := fun G => by
    rw [Real.sq_sqrt (by positivity)]
    exact (frobSq_mul_le _ G).trans (mul_le_mul_of_nonneg_right hFrobH0 (frobSq_nonneg G))
  have hLip_H : ∀ θ₁ θ₂ : Θ_hid, d_hid θ₁ θ_hid_0 ≤ B_hid → d_hid θ₂ θ_hid_0 ≤ B_hid →
      Real.sqrt (frobSq (H_aug θ₁ - H_aug θ₂)) ≤ L_H * d_hid θ₁ θ₂ := fun θ₁ θ₂ h1 h2 => by
    have heq : frobSq (H_aug θ₁ - H_aug θ₂) = vecNormSq (h_pos θ₁ - h_pos θ₂) + vecNormSq (h_neg θ₁ - h_neg θ₂) := by
      unfold frobSq H_aug vecNormSq
      rw [Fin.sum_univ_two]
      have h0 : ∑ j : Fin (m + 1), (Fin.snoc (h_pos θ₁) (1 : ℝ) j - Fin.snoc (h_pos θ₂) (1 : ℝ) j) ^ 2 =
          ∑ j : Fin m, (h_pos θ₁ j - h_pos θ₂ j) ^ 2 := by
        rw [Fin.sum_univ_castSucc]; simp [Fin.snoc]
      have h1' : ∑ j : Fin (m + 1), (Fin.snoc (h_neg θ₁) (1 : ℝ) j - Fin.snoc (h_neg θ₂) (1 : ℝ) j) ^ 2 =
          ∑ j : Fin m, (h_neg θ₁ j - h_neg θ₂ j) ^ 2 := by
        rw [Fin.sum_univ_castSucc]; simp [Fin.snoc]
      simp [h0, h1']
    rw [heq]; exact hLip_h θ₁ θ₂ h1 h2
  have hL0_eq : lossM (H_aug θ_hid_0 * packW w_out_0 b_out_0) = L_0 := by
    unfold lossM L_0; rw [(hprod_logit θ_hid_0 w_out_0 b_out_0).1, (hprod_logit θ_hid_0 w_out_0 b_out_0).2]
  have hRes_ball : ∀ θ : Θ_hid, ∀ W : Matrix (Fin (m + 1)) (Fin 1) ℝ,
      d_hid θ θ_hid_0 ≤ B_hid →
      Real.sqrt (frobSq W) ≤ Real.sqrt (frobSq (packW w_out_0 b_out_0)) +
        Real.sqrt ((4 * lossM (H_aug θ_hid_0 * packW w_out_0 b_out_0) /
          ((1 - 0) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
          (4 * lossM (H_aug θ_hid_0 * packW w_out_0 b_out_0))) →
      ε_goal < lossM (H_aug θ * W) →
      c_U ≤ frobSq (Uᵀ * R_gradM (H_aug θ * W)) ∧
        frobSq (R_gradM (H_aug θ * W) - U * (Uᵀ * R_gradM (H_aug θ * W))) ≤ 0 ∧
        frobSq (R_gradM (H_aug θ * W)) ≤ (Real.sqrt (1 / 2 : ℝ)) ^ 2 := by
    intro θ W _ _ hlt
    set fp := (H_aug θ * W) 0 0; set fn := (H_aug θ * W) 1 0
    have hq_lb : ∀ u : ℝ, min (1 / 2 : ℝ) ((1 / 2 : ℝ) * Real.log (1 + Real.exp (-u))) ≤ logisticResidual u := by
      intro u; unfold logisticResidual
      rcases le_or_gt u 0 with hu | hu
      · exact (min_le_left _ _).trans ((le_div_iff₀ (by linarith [Real.exp_pos u])).mpr
          (by linarith [Real.exp_le_one_iff.mpr hu]))
      · refine (min_le_right _ _).trans ?_
        have hexp_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hlog : Real.log (1 + Real.exp (-u)) ≤ Real.exp (-u) :=
          (Real.log_le_sub_one_of_pos (by linarith [Real.exp_pos (-u)])).trans (by linarith)
        have hrew : 1 / (1 + Real.exp u) = Real.exp (-u) / (1 + Real.exp (-u)) := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos u).ne']; ring
        rw [hrew]
        calc (1 / 2 : ℝ) * Real.log (1 + Real.exp (-u)) ≤ Real.exp (-u) / 2 := by linarith
          _ ≤ Real.exp (-u) / (1 + Real.exp (-u)) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith [Real.exp_pos (-u)]) (by linarith)
    have hsum_gt : min (1 / 2 : ℝ) (ε_goal / 2) ≤ logisticResidual fp + logisticResidual (-fn) := by
      have hp_pos := (logisticResidual_bounds fp).1; have hm_pos := (logisticResidual_bounds (-fn)).1
      change ε_goal < binaryLogisticLoss fp fn at hlt
      unfold binaryLogisticLoss at hlt
      rcases le_or_gt ε_goal (Real.log (1 + Real.exp (-fp))) with h1 | h1
      · have hq1 := (min_le_min_left (1 / 2 : ℝ) (by linarith only [h1] : ε_goal / 2 ≤ (1 / 2 : ℝ) * Real.log (1 + Real.exp (-fp)))).trans (hq_lb fp)
        linarith only [hq1, hm_pos]
      · have hs := hq_lb (-fn); rw [neg_neg] at hs
        have hq2 := (min_le_min_left (1 / 2 : ℝ) (by linarith only [hlt, h1] : ε_goal / 2 ≤ (1 / 2 : ℝ) * Real.log (1 + Real.exp fn))).trans hs
        linarith only [hq2, hp_pos]
    have hfsq_R : frobSq (R_gradM (H_aug θ * W)) =
        (1 / 4 : ℝ) * (logisticResidual fp ^ 2 + logisticResidual (-fn) ^ 2) := by
      simp [frobSq, R_gradM, Fin.sum_univ_two, fp, fn]; ring
    have hc_le : c_U ≤ frobSq (Uᵀ * R_gradM (H_aug θ * W)) := by
      have hUeq : Uᵀ * R_gradM (H_aug θ * W) = R_gradM (H_aug θ * W) := by simp [U]
      rw [hUeq, hfsq_R]
      have hm_nn : 0 ≤ min (1 / 2 : ℝ) (ε_goal / 2) := le_min (by norm_num) (by linarith)
      have hsq : min (1 / 2 : ℝ) (ε_goal / 2) ^ 2 ≤ (logisticResidual fp + logisticResidual (-fn)) ^ 2 :=
        pow_le_pow_left₀ hm_nn hsum_gt 2
      have h2sq : (logisticResidual fp + logisticResidual (-fn)) ^ 2 ≤
          2 * (logisticResidual fp ^ 2 + logisticResidual (-fn) ^ 2) := by
        nlinarith only [sq_nonneg (logisticResidual fp - logisticResidual (-fn))]
      calc c_U = (1 / 8 : ℝ) * min (1 / 2) (ε_goal / 2) ^ 2 := rfl
        _ ≤ (1 / 8 : ℝ) * (logisticResidual fp + logisticResidual (-fn)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ ≤ (1 / 4 : ℝ) * (logisticResidual fp ^ 2 + logisticResidual (-fn) ^ 2) := by linarith only [h2sq]
    refine ⟨hc_le, ?_, ?_⟩
    · have hU0 : R_gradM (H_aug θ * W) - U * (Uᵀ * R_gradM (H_aug θ * W)) = 0 := by
        dsimp [U]; rw [Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul, sub_self]
      rw [hU0]; simp [frobSq]
    · rw [hfsq_R, Real.sq_sqrt (by norm_num)]
      have h1 := (logisticResidual_bounds fp).2; have h2 := (logisticResidual_bounds (-fn)).2
      have h1p := (logisticResidual_bounds fp).1; have h2p := (logisticResidual_bounds (-fn)).1
      nlinarith only [h1, h2, h1p, h2p]
  have hStep_hid' : ∀ θ : Θ_hid, ∀ W : Matrix (Fin (m + 1)) (Fin 1) ℝ,
      d_hid θ θ_hid_0 ≤ B_hid →
      Real.sqrt (frobSq W) ≤ Real.sqrt (frobSq (packW w_out_0 b_out_0)) +
        Real.sqrt ((4 * lossM (H_aug θ_hid_0 * packW w_out_0 b_out_0) /
          ((1 - 0) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
          (4 * lossM (H_aug θ_hid_0 * packW w_out_0 b_out_0))) →
      d_hid (step_hid θ (unpackW W) (unpackB W)) θ ≤ η_hid * G_hid_cap := fun θ W h1 h2 => by
    have hW_eq : packW (unpackW W) (unpackB W) = W := by
      ext j c; fin_cases c; induction j using Fin.lastCases <;> simp [packW, unpackW, unpackB, Fin.snoc]
    rw [← hW_eq, hpack_frob, hL0_eq, hpack_frob] at h2
    simp only [sub_zero, one_pow, one_mul] at h2
    exact hStep_hid θ (unpackW W) (unpackB W) h1 h2
  have hU_orth : Uᵀ * U = 1 := by simp [U]
  have hLeak_aug : ∀ Z : Matrix (Fin 2) (Fin 1) ℝ,
      frobSq ((H_aug θ_hid_0 - U * (Uᵀ * H_aug θ_hid_0))ᵀ * Z) ≤ 0 ^ 2 * frobSq Z := fun Z => by
    have h0 : H_aug θ_hid_0 - U * (Uᵀ * H_aug θ_hid_0) = 0 := by
      dsimp [U]; rw [Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul, sub_self]
    rw [h0, Matrix.transpose_zero, Matrix.zero_mul]; simp [frobSq]
  have hLeakCap_aug : (0 + B_H) ^ 2 * (0 : ℝ) ≤ 0 ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U) := by
    rw [mul_zero]; exact le_of_eq (by ring)
  have hFull := bregman_full_trajectory_discharge U H_aug d_hid hd_nn hd_self hd_tri
    lossM R_gradM (by norm_num : (0 : ℝ) ≤ 1 / 2) hLoss_nn hBreg_loss
    (fun θ W => step_hid θ (unpackW W) (unpackB W)) θ_hid_0 (packW w_out_0 b_out_0)
    hU_orth hμ_pos le_rfl (Real.sqrt_nonneg _) hBH0 hBH_act hcU_pos le_rfl
    le_rfl zero_lt_one hε_goal (Real.sqrt_nonneg _) hGhid_nn
    (aug_binary_coercivity (h_pos θ_hid_0) (h_neg θ_hid_0))
    hLeak_aug hOp0 hLeakCap_aug
    hLH_nn hBhid_nn hBH_hid hLip_H
    hStep_hid' hRes_ball
    hη_out_pos hη_out_1
    hη_out_curv hη_out_W hη_hid_nn
    (by rw [hL0_eq, show (1 - (0 : ℝ)) ^ 2 = 1 by norm_num, one_mul]; exact hη_hid_drift)
    (by rw [hL0_eq, hpack_frob, show (1 - (0 : ℝ)) ^ 2 = 1 by norm_num, one_mul]; exact hη_hid_lin)
    (by rw [hL0_eq, hpack_frob, show (1 - (0 : ℝ)) ^ 2 = 1 by norm_num, one_mul]; exact hη_hid_quad)
  dsimp only at hFull
  obtain ⟨hc_act, τ_star, hτ_le, hτ_spec, hτ_min, hEn, hHid_τ, hOut_τ, hAll, _, hNonLazy⟩ := hFull
  let stepA : Θ_hid × Matrix (Fin (m + 1)) (Fin 1) ℝ → Θ_hid × Matrix (Fin (m + 1)) (Fin 1) ℝ := fun p =>
    (step_hid p.1 (unpackW p.2) (unpackB p.2), p.2 - η_out • ((H_aug p.1)ᵀ * R_gradM (H_aug p.1 * p.2)))
  let trajA : ℕ → Θ_hid × Matrix (Fin (m + 1)) (Fin 1) ℝ :=
    fun t => Nat.rec (θ_hid_0, packW w_out_0 b_out_0) (fun _ p => stepA p) t
  have htraj_eq : ∀ t : ℕ, trajA t = ((traj t).1, packW (traj t).2.1 (traj t).2.2) := fun t => by
    induction t with
    | zero => rfl
    | succ t ih =>
      change stepA (trajA t) = ((step (traj t)).1, packW (step (traj t)).2.1 (step (traj t)).2.2)
      rw [ih]
      have hunp : unpackW (packW (traj t).2.1 (traj t).2.2) = (traj t).2.1 := by
        ext j; simp [unpackW, packW, Fin.snoc]
      have hunb : unpackB (packW (traj t).2.1 (unpackB (packW (traj t).2.1 (traj t).2.2))) = (traj t).2.2 := by
        simp [unpackB, packW]
      have hunb0 : unpackB (packW (traj t).2.1 (traj t).2.2) = (traj t).2.2 := by simp [unpackB, packW]
      have hpr := hprod_logit (traj t).1 (traj t).2.1 (traj t).2.2
      apply Prod.ext
      · simp [stepA, step, hunp, hunb0]
      · dsimp only [stepA, step]
        ext j c; obtain rfl : c = 0 := Fin.ext (by omega)
        have hV0 : (R_gradM (H_aug (traj t).1 * packW (traj t).2.1 (traj t).2.2)) 0 0 =
            -(1 / 2 : ℝ) * logisticResidual (f_p t) := by
          dsimp [R_gradM]; rw [hpr.1]
        have hV1 : (R_gradM (H_aug (traj t).1 * packW (traj t).2.1 (traj t).2.2)) 1 0 =
            (1 / 2 : ℝ) * logisticResidual (-f_n t) := by
          dsimp [R_gradM]; rw [hpr.2]
        induction j using Fin.lastCases with
        | last =>
          rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hV0, hV1]
          dsimp only [H_aug, packW]
          simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.snoc_last]
          ring
        | cast j =>
          rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hV0, hV1]
          dsimp only [H_aug, packW]
          simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.snoc_castSucc, ↓reduceIte, one_ne_zero]
          ring
  have hloss_eq : ∀ t : ℕ, lossM (H_aug (trajA t).1 * (trajA t).2) = binaryLogisticLoss (f_p t) (f_n t) := fun t => by
    rw [htraj_eq t]; unfold lossM
    rw [(hprod_logit (traj t).1 (traj t).2.1 (traj t).2.2).1,
      (hprod_logit (traj t).1 (traj t).2.1 (traj t).2.2).2]
  have hg_eq : ∀ t : ℕ, frobSq ((H_aug (trajA t).1)ᵀ * R_gradM (H_aug (trajA t).1 * (trajA t).2)) = grad_norm_sq t := fun t => by
    rw [htraj_eq t]
    have hpr := hprod_logit (traj t).1 (traj t).2.1 (traj t).2.2
    have hfp : (H_aug (traj t).1 * packW (traj t).2.1 (traj t).2.2) 0 0 = f_p t := hpr.1
    have hfn : (H_aug (traj t).1 * packW (traj t).2.1 (traj t).2.2) 1 0 = f_n t := hpr.2
    unfold frobSq grad_norm_sq; simp only [Fin.sum_univ_one]
    rw [Fin.sum_univ_castSucc]
    have hV0 : (R_gradM (H_aug (traj t).1 * packW (traj t).2.1 (traj t).2.2)) 0 0 =
        -(1 / 2 : ℝ) * logisticResidual (f_p t) := by
      dsimp [R_gradM]; rw [hfp]
    have hV1 : (R_gradM (H_aug (traj t).1 * packW (traj t).2.1 (traj t).2.2)) 1 0 =
        (1 / 2 : ℝ) * logisticResidual (-f_n t) := by
      dsimp [R_gradM]; rw [hfn]
    have hlast : (((H_aug (traj t).1)ᵀ * R_gradM (H_aug (traj t).1 * packW (traj t).2.1 (traj t).2.2)) (Fin.last m) 0) ^ 2 =
        (1 / 4 : ℝ) * (logisticResidual (f_p t) - logisticResidual (-f_n t)) ^ 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, hV0, hV1]
      dsimp only [H_aug]
      simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.snoc_last]
      ring
    have hcast : ∑ j : Fin m, (((H_aug (traj t).1)ᵀ * R_gradM (H_aug (traj t).1 * packW (traj t).2.1 (traj t).2.2)) j.castSucc 0) ^ 2 =
        (1 / 4 : ℝ) * vecNormSq (fun j => logisticResidual (f_p t) * h_pos (traj t).1 j -
          logisticResidual (-f_n t) * h_neg (traj t).1 j) := by
      unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two, hV0, hV1]
      dsimp only [H_aug]
      simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.snoc_castSucc, ↓reduceIte, one_ne_zero]
      ring
    rw [hlast, hcast]; ring
  have hdisp_eq : ∀ t : ℕ, Real.sqrt (frobSq ((trajA t).2 - packW w_out_0 b_out_0)) =
      Real.sqrt (vecNormSq ((traj t).2.1 - w_out_0) + ((traj t).2.2 - b_out_0) ^ 2) := fun t => by
    rw [htraj_eq t, hpack_sub, hpack_frob]
  have hc_eq : (1 - (0 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U = c_act := by
    dsimp [c_act, μ_act]; ring
  have hB_eq : Real.sqrt ((4 * lossM (H_aug θ_hid_0 * packW w_out_0 b_out_0) /
      ((1 - (0 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
      (4 * lossM (H_aug θ_hid_0 * packW w_out_0 b_out_0))) = B_out := by
    dsimp [B_out]; rw [hc_eq, hL0_eq]
  have hc_act' : 0 < c_act := by rw [← hc_eq]; exact hc_act
  have hτ_le' : τ_star ≤ T_max := by
    dsimp [T_max]; rw [← hc_eq, ← hL0_eq]; exact hτ_le
  refine ⟨hc_act', τ_star, hτ_le', ?_, ?_, ?_, ?_, ?_, fun t ht => ?_, fun {δ_hid_step} φ_hid hδ_s hStep_d hη_pos hτ1 => ?_⟩
  · rw [← hloss_eq τ_star]; exact hτ_spec
  · intro t ht; rw [← hloss_eq t]; exact hτ_min t ht
  · refine (Finset.sum_congr rfl fun s _ => by rw [← hg_eq s]).le.trans ?_
    rw [← hL0_eq]; exact hEn
  · have h1 := congrArg Prod.fst (htraj_eq τ_star); rw [← h1]; exact hHid_τ
  · rw [← hdisp_eq τ_star, ← hB_eq]; exact hOut_τ
  · have ht := hAll t ht
    have h1 := congrArg Prod.fst (htraj_eq t)
    refine ⟨by rw [← h1]; exact ht.1, ?_⟩
    rw [← hdisp_eq t, ← hB_eq]; exact ht.2.1
  · have hstep' : ∀ θ : Θ_hid, ∀ W : Matrix (Fin (m + 1)) (Fin 1) ℝ,
        d_hid θ θ_hid_0 ≤ B_hid →
        Real.sqrt (frobSq (W - packW w_out_0 b_out_0)) ≤
          Real.sqrt ((4 * lossM (H_aug θ_hid_0 * packW w_out_0 b_out_0) /
            ((1 - (0 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U) + 1) *
            (4 * lossM (H_aug θ_hid_0 * packW w_out_0 b_out_0))) →
        η_hid * δ_hid_step ≤ φ_hid (step_hid θ (unpackW W) (unpackB W)) - φ_hid θ := by
      intro θ W h1 h2
      have hW_eq : packW (unpackW W) (unpackB W) = W := by
        ext j c; fin_cases c; induction j using Fin.lastCases <;> simp [packW, unpackW, unpackB, Fin.snoc]
      rw [← hW_eq, hpack_sub, hpack_frob, hB_eq] at h2
      exact hStep_d θ (unpackW W) (unpackB W) h1 h2
    have hnl := hNonLazy φ_hid hδ_s hstep' hη_pos hτ1
    have h1 := congrArg Prod.fst (htraj_eq τ_star)
    rwa [h1] at hnl


end
end Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
