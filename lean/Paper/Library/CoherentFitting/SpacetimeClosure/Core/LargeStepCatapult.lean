module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.SquareOperatorNorm
public import Paper.Library.CoherentFitting.PillarNecessity.AntiMonopolyValleyIFF

/-!
# BareRandomInit.Core: Upper Square Stack & Large-Step Catapult Movement
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le dotProduct_le_vecNorm_mul)
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.CoherentFitting.PillarNecessity.AntiMonopolyValleyIFF (ce_self_quenching_braking_and_euler_cap)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
open Paper.Library.CoherentFitting.RandomEnsemble.SquareOperatorNorm

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Macro-`η` Catapult Instability, CE Self-Attenuation & Layer-1 Movement Floor -/

/-- One 1D squared-loss GD step on `(1/2) (w * x - y)²` with step size `η`. -/
def mseScalarStep (x y η w : ℝ) : ℝ := w - η * ((w * x - y) * x)

/-- Concrete `Nat`-recursive 1D squared-loss GD trajectory from `w_0`. -/
def mseScalarTraj (x y η w_0 : ℝ) : ℕ → ℝ
  | 0 => w_0
  | t + 1 => mseScalarStep x y η (mseScalarTraj x y η w_0 t)

/-- Exact closed-form MSE catapult blowup when `η x² > 2`. -/
lemma mseScalarTraj_catapult_blowup {x y η w_0 : ℝ} (hx : x ≠ 0) (hcat : 2 < η * x ^ 2)
    (he0 : 0 < |w_0 * x - y|) (t : ℕ) (ht : 1 ≤ t) :
    |w_0 * x - y| < |mseScalarTraj x y η w_0 t * x - y| := by
  have hclosed : ∀ n : ℕ, mseScalarTraj x y η w_0 n * x - y =
      (1 - η * x ^ 2) ^ n * (w_0 * x - y) := fun n => by
    induction n with
    | zero => simp [mseScalarTraj]
    | succ n ih => simp only [mseScalarTraj, mseScalarStep]; linear_combination (1 - η * x ^ 2) * ih
  rw [hclosed t, abs_mul, abs_pow, abs_of_neg (by linarith : 1 - η * x ^ 2 < 0)]
  have h1 : (1 : ℝ) < -(1 - η * x ^ 2) := by linarith
  have hpow : (1 : ℝ) < (-(1 - η * x ^ 2)) ^ t := one_lt_pow₀ h1 (by omega)
  have _ := hx
  nlinarith

/-- Single-sample multiclass Cross-Entropy loss `-log(softmaxProb z y) = lse z - z y`. -/
def sampleCELoss {C : ℕ} (z : Fin C → ℝ) (y : Fin C) : ℝ := lse z - z y

/-- Upper `(k + 1)`-layer square `AffineHiddenStack m m` above Layer 1 (`W_hid : Fin (k + 1) → m × m`). -/
def upperSquareStack {m : ℕ} (z_2 : ℝ) :
    {k : ℕ} → (Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ) → AffineHiddenStack m m
  | 0, W_hid => .single (W_hid 0) (fun _ => z_2)
  | _ + 1, W_hid =>
      .cons (W_hid 0) (fun _ => z_2) (upperSquareStack z_2 (fun l => W_hid l.succ))

/-- Full `(k + 2)`-hidden-layer (`L ≥ 2`, `k + 1 ≥ 1` square `m × m` matrices) `AffineHiddenStack d m`. -/
def fullBareStack {d m k : ℕ} (z_2 : ℝ) (W₁ : Matrix (Fin m) (Fin d) ℝ)
    (W_hid : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ) : AffineHiddenStack d m :=
  .cons W₁ (fun _ => z_2) (upperSquareStack z_2 W_hid)

lemma fullBareStack_depth {d m k : ℕ} (z_2 : ℝ) (W₁ : Matrix (Fin m) (Fin d) ℝ)
    (W_hid : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ) :
    (fullBareStack z_2 W₁ W_hid).stackDepth = k + 2 := by
  have hup : ∀ {j : ℕ} (Wh : Fin (j + 1) → Matrix (Fin m) (Fin m) ℝ),
      (upperSquareStack z_2 Wh).stackDepth = j + 1 := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih => intro Wh; simp [upperSquareStack, AffineHiddenStack.stackDepth, ih]
  simp [fullBareStack, AffineHiddenStack.stackDepth, hup]

lemma mat_mulVec_norm_le_frob {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (x : Fin p → ℝ) :
    vecNorm (A *ᵥ x) ≤ Real.sqrt (frobSq A) * vecNorm x := by
  have hsq : vecNormSq (A *ᵥ x) ≤ frobSq A * vecNormSq x := by
    unfold vecNormSq frobSq; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa [Matrix.mulVec, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x
  have hnn : 0 ≤ frobSq A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul hnn, ← sq_vecNorm x, Real.sqrt_sq (vecNorm_nonneg x)] at hrt

private lemma evalM2Hidden_upperSquare_lip (W : OrderKJetMotherWavelet) {m : ℕ} (z_2 : ℝ)
    {B_op : ℝ} (hB : 0 ≤ B_op) :
    ∀ {k : ℕ} (W_hid : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ),
      (∀ l : Fin (k + 1), ∀ u : Fin m → ℝ, vecNorm (W_hid l *ᵥ u) ≤ B_op * vecNorm u) →
      ∀ h₁ h₂ : Fin m → ℝ,
        vecNorm (evalM2Hidden W.σ (upperSquareStack z_2 W_hid) h₁ -
          evalM2Hidden W.σ (upperSquareStack z_2 W_hid) h₂) ≤
          (W.L_σ * B_op) ^ (k + 1) * vecNorm (h₁ - h₂)
  | 0, W_hid, hop, h₁, h₂ => by
      have hstep : vecNormSq (evalM2Hidden W.σ (upperSquareStack z_2 W_hid) h₁ -
            evalM2Hidden W.σ (upperSquareStack z_2 W_hid) h₂) ≤
          W.L_σ ^ 2 * vecNormSq ((W_hid 0) *ᵥ (h₁ - h₂)) := by
        simp only [upperSquareStack, evalM2Hidden, vecNormSq, Pi.sub_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hlip := W.hσ_lip (((W_hid 0).mulVec h₁) i + z_2) (((W_hid 0).mulVec h₂) i + z_2)
        have harg : (((W_hid 0).mulVec h₁) i + z_2) - (((W_hid 0).mulVec h₂) i + z_2) =
            ((W_hid 0) *ᵥ (h₁ - h₂)) i := by simp [Matrix.mulVec_sub]
        rw [harg] at hlip
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
        rwa [sq_abs, mul_pow, sq_abs] at hsq
      have h1 : vecNorm (evalM2Hidden W.σ (upperSquareStack z_2 W_hid) h₁ -
            evalM2Hidden W.σ (upperSquareStack z_2 W_hid) h₂) ≤
          W.L_σ * vecNorm ((W_hid 0) *ᵥ (h₁ - h₂)) := by
        have hrt := Real.sqrt_le_sqrt hstep
        rwa [Real.sqrt_mul (sq_nonneg W.L_σ), Real.sqrt_sq W.hL_pos.le] at hrt
      rw [pow_one]
      exact h1.trans ((mul_le_mul_of_nonneg_left (hop 0 (h₁ - h₂)) W.hL_pos.le).trans_eq (by ring))
  | k + 1, W_hid, hop, h₁, h₂ => by
      let g₁ : Fin m → ℝ := fun j => W.σ (((W_hid 0).mulVec h₁) j + z_2)
      let g₂ : Fin m → ℝ := fun j => W.σ (((W_hid 0).mulVec h₂) j + z_2)
      have hg_lip : vecNorm (g₁ - g₂) ≤ (W.L_σ * B_op) * vecNorm (h₁ - h₂) := by
        simpa [pow_one, upperSquareStack, evalM2Hidden, g₁, g₂] using
          evalM2Hidden_upperSquare_lip W z_2 hB (k := 0) (fun _ => W_hid 0)
            (fun _ => hop 0) h₁ h₂
      have hih := evalM2Hidden_upperSquare_lip W z_2 hB (k := k) (fun l => W_hid l.succ)
        (fun l => hop l.succ) g₁ g₂
      change vecNorm (evalM2Hidden W.σ (upperSquareStack z_2 (fun l => W_hid l.succ)) g₁ -
        evalM2Hidden W.σ (upperSquareStack z_2 (fun l => W_hid l.succ)) g₂) ≤ _
      refine hih.trans ?_
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_left hg_lip (pow_nonneg (mul_nonneg W.hL_pos.le hB) (k + 1))).trans_eq
        (by ring)

/-- **Macro-`η` Catapult vs. Cross-Entropy Self-Attenuation & `(η, T)`-Free Layer-1 Movement Floor**:
1. **(Lazy Surrogate Catapult Divergence)**: Whenever `x ≠ 0` and `2 < η * x²`, the linearized
   squared-surrogate error `e_t = mseScalarTraj x y η w_0 t * x - y` diverges exponentially
   `|e_t| = |1 - η x²|^t |e_0| > |e_0|` for all `t ≥ 1` (`e_0 ≠ 0`).
2. **(Cross-Entropy Exponential Self-Attenuation & Large-`η` Descent)**: Even at large `η`, once
   multiclass margin `γ ≤ z y - z c` (`∀ c ≠ y`) opens, `lseBregman z u ≤ (C - 1) e^{-γ} (η R_step)²`,
   so negative-gradient alignment `-∑_c (p_c - 1_{c = y}) u_c ≥ η G_grad` guarantees strict Cross-Entropy
   descent `sampleCELoss (z + u) y ≤ sampleCELoss z y - (η / 2) G_grad` whenever
   `(C - 1) e^{-γ} η R_step² ≤ G_grad / 2`.
3. **`(η, T)`-Free Macroscopic Non-Lazy Two-Jet Layer-1 Frobenius Movement Floor Across Depth `L = k + 2`**:
   For any bare `(k + 2)`-hidden-layer `(M2)` network (`fullBareStack z_2 W₁ W_hid`, `k + 1 ≥ 1`
   square `m × m` hidden layers) whose trained upper weights satisfy `‖W_hid l u‖₂ ≤ B_op ‖u‖₂` and
   `‖w_out‖₂ ≤ B_out`, any logit movement `Δ_logit ≤ |f(W₁_τ, x) - f(W₁_0, x)|` on `‖x‖₂ ≤ R_x`
   deterministically forces `frobSq (W₁_τ - W₁_0) ≥ (Δ_logit / (B_out * W.L_σ * (W.L_σ * B_op)^(k+1) * R_x))² > 0`
   independently of `η`, `T`, and `N`. -/
theorem OrderKJetMotherWavelet.large_step_catapult_ce_attenuation_and_macro_movement
    (W : OrderKJetMotherWavelet) :
    (∀ {x y η w_0 : ℝ}, x ≠ 0 → 2 < η * x ^ 2 →
      let e_traj : ℕ → ℝ := fun t => mseScalarTraj x y η w_0 t * x - y
      e_traj 0 ≠ 0 → ∀ t : ℕ, 1 ≤ t → |e_traj 0| < |e_traj t|) ∧
    (∀ {C : ℕ} (z u : Fin C → ℝ) (y : Fin C) {γ η R_step G_grad : ℝ},
      0 < η → 0 ≤ R_step → η * R_step ≤ 1 →
      (∀ c : Fin C, c ≠ y → γ ≤ z y - z c) →
      (∀ c : Fin C, |u c - u y| ≤ η * R_step) →
      η * G_grad ≤ - ∑ c : Fin C, (softmaxProb z c - if c = y then 1 else 0) * u c →
      ((C : ℝ) - 1) * Real.exp (-γ) * (η * R_step ^ 2) ≤ G_grad / 2 →
      lseBregman z u ≤ ((C : ℝ) - 1) * Real.exp (-γ) * (η * R_step) ^ 2 ∧
        sampleCELoss (fun c => z c + u c) y ≤ sampleCELoss z y - (η / 2) * G_grad) ∧
    (∀ {d m k : ℕ} (z_2 : ℝ) (W₁_0 W₁_τ : Matrix (Fin m) (Fin d) ℝ)
      (W_hid : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ) (w_out : Fin m → ℝ) (b_out : ℝ)
      (x : Fin d → ℝ) {B_op B_out R_x Δ_logit : ℝ},
      0 < B_op → 0 < B_out → 0 < R_x → 0 < Δ_logit →
      (∀ l : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm (W_hid l *ᵥ v) ≤ B_op * vecNorm v) →
      vecNorm w_out ≤ B_out → vecNorm x ≤ R_x →
      Δ_logit ≤ |evalM2MLP W.σ (fullBareStack z_2 W₁_τ W_hid) w_out b_out x -
                  evalM2MLP W.σ (fullBareStack z_2 W₁_0 W_hid) w_out b_out x| →
      let C_lip : ℝ := B_out * W.L_σ * (W.L_σ * B_op) ^ (k + 1) * R_x
      0 < (Δ_logit / C_lip) ^ 2 ∧ (Δ_logit / C_lip) ^ 2 ≤ frobSq (W₁_τ - W₁_0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y η w_0 hx hcat e_traj he0 t ht
    exact mseScalarTraj_catapult_blowup hx hcat (abs_pos.mpr he0) t ht
  · intro C z u y γ η R_step G_grad hη hR hηR hmar hu hgrad hquench
    have h1mp := (ce_self_quenching_braking_and_euler_cap.1 z y hmar).1
    have hbreg_raw := lseBregman_micro_attenuated_sq z u y (mul_nonneg hη.le hR) hηR hu
    have hbreg : lseBregman z u ≤ ((C : ℝ) - 1) * Real.exp (-γ) * (η * R_step) ^ 2 :=
      hbreg_raw.trans (mul_le_mul_of_nonneg_right h1mp (sq_nonneg _))
    refine ⟨hbreg, ?_⟩
    have hid : sampleCELoss (fun c => z c + u c) y - sampleCELoss z y =
        lseBregman z u + ∑ c : Fin C, (softmaxProb z c - if c = y then 1 else 0) * u c := by
      unfold sampleCELoss lseBregman
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hbreg_half : lseBregman z u ≤ (η / 2) * G_grad := by
      have hm := mul_le_mul_of_nonneg_left hquench hη.le
      calc lseBregman z u ≤ ((C : ℝ) - 1) * Real.exp (-γ) * (η * R_step) ^ 2 := hbreg
        _ = η * (((C : ℝ) - 1) * Real.exp (-γ) * (η * R_step ^ 2)) := by ring
        _ ≤ η * (G_grad / 2) := hm
        _ = (η / 2) * G_grad := by ring
    linarith
  · intro d m k z_2 W₁_0 W₁_τ W_hid w_out b_out x B_op B_out R_x Δ_logit
      hBop hBout hRx hΔ hop hw_out hx hdiff C_lip
    have hClip_pos : 0 < C_lip := by dsimp [C_lip]; have := W.hL_pos; positivity
    let h₁_τ : Fin m → ℝ := fun j => W.σ ((W₁_τ.mulVec x) j + z_2)
    let h₁_0 : Fin m → ℝ := fun j => W.σ ((W₁_0.mulVec x) j + z_2)
    have hh1_diff : vecNorm (h₁_τ - h₁_0) ≤
        W.L_σ * Real.sqrt (frobSq (W₁_τ - W₁_0)) * R_x := by
      have hsq : vecNormSq (h₁_τ - h₁_0) ≤ W.L_σ ^ 2 * vecNormSq ((W₁_τ - W₁_0) *ᵥ x) := by
        simp only [vecNormSq, Pi.sub_apply, h₁_τ, h₁_0]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hlip := W.hσ_lip ((W₁_τ.mulVec x) j + z_2) ((W₁_0.mulVec x) j + z_2)
        have harg : ((W₁_τ.mulVec x) j + z_2) - ((W₁_0.mulVec x) j + z_2) =
            ((W₁_τ - W₁_0) *ᵥ x) j := by simp [Matrix.sub_mulVec]
        rw [harg] at hlip
        have hp := pow_le_pow_left₀ (abs_nonneg _) hlip 2
        rwa [sq_abs, mul_pow, sq_abs] at hp
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul (sq_nonneg W.L_σ), Real.sqrt_sq W.hL_pos.le] at hrt
      exact (hrt : vecNorm (h₁_τ - h₁_0) ≤ W.L_σ * vecNorm ((W₁_τ - W₁_0) *ᵥ x)).trans
        ((mul_le_mul_of_nonneg_left
          ((mat_mulVec_norm_le_frob (W₁_τ - W₁_0) x).trans
            (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))) W.hL_pos.le).trans_eq (by ring))
    let hL_τ := evalM2Hidden W.σ (upperSquareStack z_2 W_hid) h₁_τ
    let hL_0 := evalM2Hidden W.σ (upperSquareStack z_2 W_hid) h₁_0
    have hhL_diff : vecNorm (hL_τ - hL_0) ≤
        (W.L_σ * B_op) ^ (k + 1) * (W.L_σ * Real.sqrt (frobSq (W₁_τ - W₁_0)) * R_x) :=
      (evalM2Hidden_upperSquare_lip W z_2 hBop.le W_hid hop h₁_τ h₁_0).trans
        (mul_le_mul_of_nonneg_left hh1_diff
          (pow_nonneg (mul_nonneg W.hL_pos.le hBop.le) (k + 1)))
    have hlogit_eq : evalM2MLP W.σ (fullBareStack z_2 W₁_τ W_hid) w_out b_out x -
        evalM2MLP W.σ (fullBareStack z_2 W₁_0 W_hid) w_out b_out x =
        w_out ⬝ᵥ (hL_τ - hL_0) := by
      simp only [evalM2MLP, fullBareStack, evalM2Hidden, dotProduct, Pi.sub_apply]
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by dsimp [hL_τ, hL_0, h₁_τ, h₁_0]; ring
    have habs_dot : |w_out ⬝ᵥ (hL_τ - hL_0)| ≤ vecNorm w_out * vecNorm (hL_τ - hL_0) := by
      rw [abs_le]; refine ⟨?_, dotProduct_le_vecNorm_mul w_out (hL_τ - hL_0)⟩
      have hn := dotProduct_le_vecNorm_mul (-w_out) (hL_τ - hL_0)
      have hvn : vecNorm (-w_out) = vecNorm w_out := by
        unfold vecNorm vecNormSq; simp
      rw [neg_dotProduct, hvn] at hn; linarith
    have hΔ_le : Δ_logit ≤ C_lip * Real.sqrt (frobSq (W₁_τ - W₁_0)) := by
      refine hdiff.trans ?_
      rw [hlogit_eq]
      refine habs_dot.trans ?_
      refine (mul_le_mul hw_out hhL_diff (vecNorm_nonneg _) hBout.le).trans_eq ?_
      dsimp [C_lip]; ring
    have hdiv : Δ_logit / C_lip ≤ Real.sqrt (frobSq (W₁_τ - W₁_0)) :=
      (div_le_iff₀ hClip_pos).mpr (by linarith)
    have hfrob_nn : 0 ≤ frobSq (W₁_τ - W₁_0) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨sq_pos_of_pos (div_pos hΔ hClip_pos), ?_⟩
    exact (pow_le_pow_left₀ (div_pos hΔ hClip_pos).le hdiv 2).trans_eq (Real.sq_sqrt hfrob_nn)

end
end Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear
