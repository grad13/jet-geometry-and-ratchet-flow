module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity

/-!
# `Paper.Chapters.AppA_SupportingLemmas.BlockBorelSchurCoercivity`

Appendix A Supporting Lemma (`\label{thm:ch10-schur-active-coercivity}`):
Block-Borel Schur Annihilation and Underparameterized Active-Shell Coercivity.
-/

namespace Paper.Chapters.AppA_SupportingLemmas.BlockBorelSchurCoercivity

open Paper.Library.Common.LinearAlgebra
open Matrix
open scoped BigOperators Matrix
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity

@[expose] public section
noncomputable section
set_option autoImplicit false

section ActiveLaplacianSchur
section ActiveLaplacianSchur
open Matrix
open scoped BigOperators Matrix
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity

/-- **Multi-Stage Simultaneous Background Ratchet Growth Under Violent Shears (limit-purged)**:
Stage 2 grows monotonically from `t = 0` at rate `(1 + κ₂)^(2 r₂ T)` under arbitrary time-varying shears `S(t)`. -/
theorem multi_stage_simultaneous_ratchet_growth {m r₁ r₂ : ℕ}
    (T : ℕ) (C₁ : ℕ → Matrix (Fin m) (Fin r₁) ℝ) (C₂ : ℕ → Matrix (Fin m) (Fin r₂) ℝ)
    (A₁ : ℕ → Matrix (Fin r₁) (Fin r₁) ℝ) (A₂ : ℕ → Matrix (Fin r₂) (Fin r₂) ℝ)
    (S : ℕ → Matrix (Fin r₁) (Fin r₂) ℝ) {κ₂ : ℝ} (hG₁₀ : (gram (C₁ 0)).PosDef) (hκ₂ : 0 ≤ κ₂)
    (hStep₁ : ∀ t < T, C₁ (t + 1) = C₁ t * A₁ t) (hStep₂ : ∀ t < T, C₂ (t + 1) = C₁ t * S t + C₂ t * A₂ t)
    (hA₁ : ∀ t < T, (A₁ t).det ≠ 0) (hGrow₂ : ∀ t < T, (1 + κ₂) ^ r₂ ≤ |(A₂ t).det|) :
    (gram (C₁ T)).PosDef ∧
      (1 + κ₂) ^ (2 * r₂ * T) * (schurFine (C₁ 0) (C₂ 0)).det ≤ (schurFine (C₁ T) (C₂ T)).det := by
  induction T with
  | zero => simpa using hG₁₀
  | succ t ih =>
    obtain ⟨hGt, hDet_t⟩ := ih (fun s hs => hStep₁ s (Nat.lt_succ_of_lt hs))
      (fun s hs => hStep₂ s (Nat.lt_succ_of_lt hs)) (fun s hs => hA₁ s (Nat.lt_succ_of_lt hs))
      (fun s hs => hGrow₂ s (Nat.lt_succ_of_lt hs))
    have hlt : t < t + 1 := Nat.lt_succ_self t
    obtain ⟨hG_next, _, _, hSchurDet, _⟩ :=
      multi_stage_borel_schur_invariance (C₁ t) (C₂ t) (A₁ t) (A₂ t) (S t) hGt (hA₁ t hlt)
    rw [← hStep₁ t hlt] at hG_next hSchurDet; rw [← hStep₂ t hlt] at hSchurDet
    have hA₂_sq : (1 + κ₂) ^ (2 * r₂) ≤ (A₂ t).det ^ 2 := by simpa [sq_abs, ← pow_mul, mul_comm r₂ 2] using pow_le_pow_left₀ (pow_nonneg (by linarith) r₂) (hGrow₂ t hlt) 2
    have hSchur_nn : 0 ≤ (schurFine (C₁ t) (C₂ t)).det :=
      posSemidef_det_nonneg (orthoFine_orthog_and_gram (C₁ t) (C₂ t) hGt).2.2.1
    refine ⟨hG_next, ?_⟩
    calc (1 + κ₂) ^ (2 * r₂ * (t + 1)) * (schurFine (C₁ 0) (C₂ 0)).det
        = (1 + κ₂) ^ (2 * r₂) * ((1 + κ₂) ^ (2 * r₂ * t) * (schurFine (C₁ 0) (C₂ 0)).det) := by
            rw [mul_add, mul_one, pow_add]; ring
      _ ≤ (1 + κ₂) ^ (2 * r₂) * (schurFine (C₁ t) (C₂ t)).det := mul_le_mul_of_nonneg_left hDet_t (pow_nonneg (by linarith) _)
      _ ≤ (A₂ t).det ^ 2 * (schurFine (C₁ t) (C₂ t)).det := mul_le_mul_of_nonneg_right hA₂_sq hSchur_nn
      _ = (schurFine (C₁ (t + 1)) (C₂ (t + 1))).det := hSchurDet.symm

/-- **Master Theorem B — `N`-Free Active-Subspace Underparameterized Descent (limit-purged)**:
Coercivity `μ_act > 0` on the `r_task`-dimensional active subspace (`r_task ≤ m`) guarantees an
`N`-independent 1-step Bregman loss drop `(η / 2) c_act > 0`, **while `m < N` forces `det(H * Hᵀ) = 0`**! -/
theorem active_laplacian_shell_underparam_descent {N m r_task C : ℕ}
    (U : Matrix (Fin N) (Fin r_task) ℝ) (H : Matrix (Fin N) (Fin m) ℝ) (R : Matrix (Fin N) (Fin C) ℝ)
    {loss_curr loss_next η L_breg Λ_op μ_act ε_res ε_tail δ_leak θ_leak : ℝ}
    (hU : Uᵀ * U = 1) (hμ : 0 < μ_act) (hGap : ε_tail < ε_res) (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1)
    (hCoerc : ∀ v : Fin r_task → ℝ, μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * H)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H)ᵀ *ᵥ v))
    (hLeak : ∀ Z : Matrix (Fin N) (Fin C) ℝ, frobSq ((H - U * (Uᵀ * H))ᵀ * Z) ≤ δ_leak ^ 2 * frobSq Z)
    (hLeakCap : δ_leak ^ 2 * ε_tail ≤ θ_leak ^ 2 * (μ_act * (ε_res - ε_tail)))
    (hOp : ∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (H * G) ≤ Λ_op ^ 2 * frobSq G)
    (hL_nn : 0 ≤ L_breg) (hη_pos : 0 < η) (hη_mild : η * (L_breg * Λ_op ^ 2) ≤ 1)
    (hRes : ε_res ≤ frobSq R) (hTail : frobSq (R - U * (Uᵀ * R)) ≤ ε_tail)
    (hBreg : loss_next ≤ loss_curr - η * frobInner R (H * (Hᵀ * R)) +
      (L_breg / 2) * η ^ 2 * frobSq (H * (Hᵀ * R))) :
    let c_act := (1 - θ_leak) ^ 2 * μ_act * (ε_res - ε_tail)
    0 < c_act ∧ c_act ≤ frobSq (Hᵀ * R) ∧ loss_next ≤ loss_curr - (η / 2) * c_act ∧
      (m < N → (H * Hᵀ).det = 0 ∧ ∃ w : Fin N → ℝ, w ≠ 0 ∧ (H * Hᵀ) *ᵥ w = 0) := by
  intro c_act
  have hc_pos : 0 < c_act := mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hθ1)) hμ) (sub_pos.mpr hGap)
  have hGradFloor : c_act ≤ frobSq (Hᵀ * R) :=
    (active_shell_coercivity_gradient_floor U H R hU hμ.le hCoerc hRes hTail).2.2.2 hθ0 hθ1.le hLeak hLeakCap
  have hAlign : frobInner R (H * (Hᵀ * R)) = frobSq (Hᵀ * R) := by rw [frobInner_comm, frobInner_mul_left, frobInner_self]
  have hcoeff : (L_breg / 2) * η ^ 2 * Λ_op ^ 2 ≤ η / 2 := by linarith [mul_le_mul_of_nonneg_left hη_mild (by linarith : 0 ≤ η / 2)]
  have hQuadTerm : (L_breg / 2) * η ^ 2 * frobSq (H * (Hᵀ * R)) ≤ (η / 2) * frobSq (Hᵀ * R) :=
    (mul_le_mul_of_nonneg_left (hOp (Hᵀ * R)) (by positivity)).trans
      ((mul_assoc ((L_breg / 2) * η ^ 2) (Λ_op ^ 2) _).symm.le.trans
        (mul_le_mul_of_nonneg_right hcoeff (frobSq_nonneg _)))
  have hDrop : loss_next ≤ loss_curr - (η / 2) * c_act := by
    rw [hAlign] at hBreg; linarith [mul_le_mul_of_nonneg_left hGradFloor (by linarith : 0 ≤ η / 2)]
  exact ⟨hc_pos, hGradFloor, hDrop, fun hunder =>
    ⟨(underparam_full_ntk_det_zero hunder H).1, (underparam_full_ntk_det_zero hunder H).2.1⟩⟩

end ActiveLaplacianSchur
end ActiveLaplacianSchur

end
end
end Paper.Chapters.AppA_SupportingLemmas.BlockBorelSchurCoercivity
