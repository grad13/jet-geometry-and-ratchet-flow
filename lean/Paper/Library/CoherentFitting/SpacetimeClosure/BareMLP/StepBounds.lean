module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.BareMLP.ModelDef

/-!
# `BareMLP.StepBounds`

Data-blind Rademacher initialization (`bareMLPBareInit`), layerwise forward RMS
envelope (`bareMLPZTrace_rms_le_of_op`), backward discrete-jet norm envelope
(`bareMLPDeltaTrace_norm_le_of_op`), and 1-step Frobenius/bias drift bounds
(`bareMLPCESGDStep_frob_step_bounds`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_zero vecNorm_smul
    vecNorm_add_le vecNorm_sub_le vecNorm_sum_le dotProduct_le_vecNorm_mul)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
  (radRow radMatrix radRow_normSq radMatrix_frobSq)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (BareRandomEnsemble)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)

noncomputable section
set_option autoImplicit false
/-! ## Section 3 — Data-Blind Rademacher Initialization & Forward/Backward/Step Envelopes -/

/-- Natural data-blind i.i.d. Rademacher initialization `(W₁, b₁ = z_2 1, W_hid, b_hid = z_2 1, W_out, b_out = 0)`
from `BareRandomEnsemble k m d C` (when `z_2 = 0`, all biases are literally `0`). -/
def bareMLPBareInit {k m d C : ℕ} (σ_1 σ_hid σ_out z_2 : ℝ)
    (ω : BareRandomEnsemble k m d C) : BareMLPParam k m d C where
  W₁ := radMatrix m d σ_1 ω.1
  b₁ := fun _ => z_2
  W_hid := fun ℓ => radMatrix m m σ_hid (ω.2.1 ℓ)
  b_hid := fun _ _ => z_2
  W_out := radMatrix C m σ_out ω.2.2
  b_out := 0

lemma bareMLPBareInit_norms {k m d C : ℕ} (hm : 0 < m) (hd : 0 < d)
    (σ_1 σ_hid σ_out z_2 : ℝ) (ω : BareRandomEnsemble k m d C) :
    let θ₀ := bareMLPBareInit σ_1 σ_hid σ_out z_2 ω
    frobSq θ₀.W₁ = (m : ℝ) * σ_1 ^ 2 ∧
    θ₀.b₁ = (fun _ => z_2) ∧
    (∀ ℓ : Fin (k + 1), frobSq (θ₀.W_hid ℓ) = (m : ℝ) * σ_hid ^ 2) ∧
    (∀ ℓ : Fin (k + 1), θ₀.b_hid ℓ = (fun _ => z_2)) ∧
    frobSq θ₀.W_out = (C : ℝ) * σ_out ^ 2 ∧
    (∀ c : Fin C, vecNormSq (θ₀.W_out c) = σ_out ^ 2) ∧
    θ₀.b_out = 0 :=
  ⟨radMatrix_frobSq hd σ_1 ω.1, rfl, fun ℓ => radMatrix_frobSq hm σ_hid (ω.2.1 ℓ),
    fun _ => rfl, radMatrix_frobSq hm σ_out ω.2.2,
    fun c => radRow_normSq hm σ_out (ω.2.2 c), rfl⟩

lemma bareMLP_bias_centering_cases (W : OrderKJetMotherWavelet) {k m d C : ℕ}
    (θ : BareMLPParam k m d C) (z_2 : ℝ) :
    (θ.b₁ = (fun _ => z_2) → vecNorm (fun j => θ.b₁ j - z_2) ≤ 0 * Real.sqrt (m : ℝ)) ∧
    (∀ ℓ : Fin (k + 1), ∀ σ_hid : ℝ,
      θ.b_hid ℓ = (fun _ => z_2) →
      (∀ v : Fin m → ℝ, vecNorm (θ.W_hid ℓ *ᵥ v) ≤ 4 * σ_hid * vecNorm v) →
      vecNorm (fun i => θ.b_hid ℓ i - (z_2 - (θ.W_hid ℓ *ᵥ (fun _ => W.σ z_2)) i)) ≤
        (4 * σ_hid * |W.σ z_2|) * Real.sqrt (m : ℝ)) ∧
    (∀ ℓ : Fin (k + 1),
      θ.b_hid ℓ = (fun i => z_2 - (θ.W_hid ℓ *ᵥ (fun _ => W.σ z_2)) i) →
      vecNorm (fun i => θ.b_hid ℓ i - (z_2 - (θ.W_hid ℓ *ᵥ (fun _ => W.σ z_2)) i)) ≤
        0 * Real.sqrt (m : ℝ)) := by
  refine ⟨fun hb1 => ?_, fun ℓ σ_hid hbh hop => ?_, fun ℓ hbh => ?_⟩
  · simp [hb1, vecNorm, vecNormSq]
  · have hconst : vecNorm (fun _ : Fin m => W.σ z_2) = |W.σ z_2| * Real.sqrt (m : ℝ) := by
      unfold vecNorm vecNormSq
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq_eq_abs, mul_comm]
    have heq : (fun i => θ.b_hid ℓ i - (z_2 - (θ.W_hid ℓ *ᵥ (fun _ => W.σ z_2)) i)) =
        θ.W_hid ℓ *ᵥ (fun _ => W.σ z_2) := by
      ext i; rw [hbh]; ring
    rw [heq]
    exact (hop _).trans (by rw [hconst]; exact le_of_eq (by ring))
  · simp [hbh, vecNorm, vecNormSq]

private lemma vecNorm_sigma_diff_le (W : OrderKJetMotherWavelet) {m : ℕ} (u v : Fin m → ℝ) :
    vecNorm (fun i => W.σ (u i) - W.σ (v i)) ≤ W.L_σ * vecNorm (u - v) := by
  have hsq : vecNormSq (fun i => W.σ (u i) - W.σ (v i)) ≤ W.L_σ ^ 2 * vecNormSq (u - v) := by
    unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    have hl := W.hσ_lip (u i) (v i)
    rw [← sq_abs (W.σ (u i) - W.σ (v i)), Pi.sub_apply, ← sq_abs (u i - v i), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hl 2
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq W.hL_pos.le] at hrt

/-- Layerwise Lipschitz difference envelope on `bareMLPHTrace`. -/
lemma bareMLPHTrace_sub_norm_le (W : OrderKJetMotherWavelet) {k m d C : ℕ}
    (θ₁ θ₂ : BareMLPParam k m d C) (x₁ x₂ : Fin d → ℝ) (ℓ : Fin (k + 2)) :
    vecNorm (bareMLPHTrace W.σ θ₁ x₁ ℓ - bareMLPHTrace W.σ θ₂ x₂ ℓ) ≤
      W.L_σ * vecNorm (bareMLPZTrace W.σ θ₁ x₁ ℓ - bareMLPZTrace W.σ θ₂ x₂ ℓ) :=
  vecNorm_sigma_diff_le W _ _

/-- Post-activation deviation from `W.σ z_2` bounded by `W.L_σ` times pre-activation deviation. -/
lemma bareMLPHTrace_sub_const_norm_le (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d C : ℕ}
    (θ : BareMLPParam k m d C) (x : Fin d → ℝ) (ℓ : Fin (k + 2)) :
    vecNorm (fun i => bareMLPHTrace W.σ θ x ℓ i - W.σ z_2) ≤
      W.L_σ * vecNorm (fun i => bareMLPZTrace W.σ θ x ℓ i - z_2) :=
  vecNorm_sigma_diff_le W (bareMLPZTrace W.σ θ x ℓ) (fun _ => z_2)

/-- Recursive layerwise RMS pre-activation envelope `(L_σ G_hid)^ℓ B_0 + ∑ B_dc` for bare MLP. -/
def bareMLPZTraceRmsBound (L_σ G_hid B_dc B_0 : ℝ) : ℕ → ℝ
  | 0 => B_0
  | n + 1 => L_σ * G_hid * bareMLPZTraceRmsBound L_σ G_hid B_dc B_0 n + B_dc

lemma bareMLPZTraceRmsBound_nonneg {L_σ G_hid B_dc B_0 : ℝ}
    (hL : 0 ≤ L_σ) (hG : 0 ≤ G_hid) (hBdc : 0 ≤ B_dc) (hB0 : 0 ≤ B_0) :
    ∀ n : ℕ, 0 ≤ bareMLPZTraceRmsBound L_σ G_hid B_dc B_0 n
  | 0 => hB0
  | n + 1 => add_nonneg (mul_nonneg (mul_nonneg hL hG) (bareMLPZTraceRmsBound_nonneg hL hG hBdc hB0 n)) hBdc

/-- Layerwise pre-activation RMS envelope for `bareMLPZTrace` under operator-norm and bias-centering
control (`0` `P_⊥`, `0` all-neuron `ℓ_∞` caps). -/
lemma bareMLPZTrace_rms_le_of_op (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d C : ℕ}
    (θ : BareMLPParam k m d C) (x : Fin d → ℝ) {G_1 G_hid B_dc0 B_dc R_x : ℝ}
    (hG1 : 0 ≤ G_1) (hGhid : 0 ≤ G_hid)
    (hW1 : ∀ v : Fin d → ℝ, vecNorm (θ.W₁ *ᵥ v) ≤ G_1 * vecNorm v)
    (hx : vecNorm x ≤ R_x)
    (hb1 : vecNorm (fun j => θ.b₁ j - z_2) ≤ B_dc0 * Real.sqrt (m : ℝ))
    (hop : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm (θ.W_hid ℓ *ᵥ v) ≤ G_hid * vecNorm v)
    (hbhid : ∀ ℓ : Fin (k + 1),
      vecNorm (fun i => θ.b_hid ℓ i - (z_2 - (θ.W_hid ℓ *ᵥ (fun _ => W.σ z_2)) i)) ≤
        B_dc * Real.sqrt (m : ℝ))
    (ℓ : Fin (k + 2)) :
    let B_0 := G_1 * R_x / Real.sqrt (m : ℝ) + B_dc0
    vecNormSq (fun i => bareMLPZTrace W.σ θ x ℓ i - z_2) ≤
      (m : ℝ) * (bareMLPZTraceRmsBound W.L_σ G_hid B_dc B_0 ℓ.val) ^ 2 := by
  intro B_0
  by_cases hm0 : m = 0
  · subst hm0; simp [vecNormSq]
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hvn : ∀ r : Fin (k + 2),
        vecNorm (fun i => bareMLPZTrace W.σ θ x r i - z_2) ≤
          Real.sqrt (m : ℝ) * bareMLPZTraceRmsBound W.L_σ G_hid B_dc B_0 r.val := fun r => by
      induction r using Fin.induction with
      | zero =>
        rw [Fin.val_zero]; dsimp [bareMLPZTraceRmsBound]
        have hsplit : (fun i => bareMLPZTrace W.σ θ x 0 i - z_2) =
            θ.W₁ *ᵥ x + (fun i => θ.b₁ i - z_2) := by
          ext i; rw [bareMLPZTrace_zero]; simp only [Pi.add_apply]; ring
        have hW1x : vecNorm (θ.W₁ *ᵥ x) ≤ G_1 * R_x :=
          (hW1 x).trans (mul_le_mul_of_nonneg_left hx hG1)
        have hmul_eq : G_1 * R_x + B_dc0 * Real.sqrt (m : ℝ) = Real.sqrt (m : ℝ) * B_0 := by
          dsimp [B_0]; field_simp [hsqrt_pos.ne']
        rw [hsplit]
        exact ((vecNorm_add_le _ _).trans (add_le_add hW1x hb1)).trans_eq hmul_eq
      | succ j ih =>
        rw [Fin.val_castSucc] at ih
        rw [Fin.val_succ]; dsimp [bareMLPZTraceRmsBound]
        let δh : Fin m → ℝ := fun i => bareMLPHTrace W.σ θ x j.castSucc i - W.σ z_2
        let dc : Fin m → ℝ := fun i => θ.b_hid j i - (z_2 - (θ.W_hid j *ᵥ (fun _ => W.σ z_2)) i)
        have hsplit : (fun i => bareMLPZTrace W.σ θ x j.succ i - z_2) = θ.W_hid j *ᵥ δh + dc := by
          ext i; rw [bareMLPZTrace_succ]
          have hsub : θ.W_hid j *ᵥ δh =
              θ.W_hid j *ᵥ bareMLPHTrace W.σ θ x j.castSucc - θ.W_hid j *ᵥ (fun _ => W.σ z_2) :=
            Matrix.mulVec_sub _ _ _
          simp only [Pi.add_apply, hsub, Pi.sub_apply, dc]; ring
        have hW : vecNorm (θ.W_hid j *ᵥ δh) ≤
            G_hid * (W.L_σ * (Real.sqrt (m : ℝ) * bareMLPZTraceRmsBound W.L_σ G_hid B_dc B_0 j.val)) :=
          (hop j δh).trans (mul_le_mul_of_nonneg_left
            ((bareMLPHTrace_sub_const_norm_le W z_2 θ x j.castSucc).trans
              (mul_le_mul_of_nonneg_left ih W.hL_pos.le)) hGhid)
        rw [hsplit]
        exact ((vecNorm_add_le _ _).trans (add_le_add hW (hbhid j))).trans_eq (by ring)
    rw [← sq_vecNorm]
    exact (pow_le_pow_left₀ (vecNorm_nonneg _) (hvn ℓ) 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hm_pos.le])

private lemma vecNorm_symSecant_mul_le (W : OrderKJetMotherWavelet) {m : ℕ} (z v : Fin m → ℝ) :
    vecNorm (fun i => symSecant W.σ W.h (z i) * v i) ≤ W.L_σ * vecNorm v := by
  have hsq : vecNormSq (fun i => symSecant W.σ W.h (z i) * v i) ≤ W.L_σ ^ 2 * vecNormSq v := by
    unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    have hb := (W.symSecant_regularity (z i) 0).1
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1 hb.2 2) (sq_nonneg _)
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq W.hL_pos.le] at hrt

/-- Backward discrete-jet delta norm envelope across all `ℓ : Fin (k + 2)` under transpose
operator-norm control (`0` `P_⊥`). -/
lemma bareMLPDeltaTrace_norm_le_of_op (W : OrderKJetMotherWavelet) {k m d C : ℕ}
    (θ : BareMLPParam k m d C) (x : Fin d → ℝ) (y_c : Fin C) {G_hid G_out : ℝ}
    (hGhid : 0 ≤ G_hid) (hGout : 0 ≤ G_out)
    (hopT : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm ((θ.W_hid ℓ)ᵀ *ᵥ v) ≤ G_hid * vecNorm v)
    (hWoutT : ∀ u : Fin C → ℝ, vecNorm ((θ.W_out)ᵀ *ᵥ u) ≤ G_out * vecNorm u)
    (ℓ : Fin (k + 2)) :
    vecNorm (bareMLPDeltaTrace W θ x y_c ℓ) ≤
      (W.L_σ * G_hid) ^ (k + 1 - ℓ.val) * (W.L_σ * G_out * vecNorm (bareMLPLogitGrad W.σ θ x y_c)) ∧
    vecNorm (bareMLPDeltaTrace W θ x y_c ℓ) ≤
      (W.L_σ * G_hid) ^ (k + 1 - ℓ.val) *
        (W.L_σ * G_out * Real.sqrt 2 * (1 - infoNCEProb 1 (bareMLPLogit W.σ θ x) y_c)) := by
  have hrev : ∀ r : Fin (k + 2), vecNorm (bareMLPDeltaTrace W θ x y_c r.rev) ≤
      (W.L_σ * G_hid) ^ r.val * (W.L_σ * G_out * vecNorm (bareMLPLogitGrad W.σ θ x y_c)) := by
    refine Fin.induction ?_ fun r ih => ?_
    · rw [Fin.rev_zero, Fin.val_zero, pow_zero, one_mul, bareMLPDeltaTrace_last]
      exact (vecNorm_symSecant_mul_le W _ _).trans
        ((mul_le_mul_of_nonneg_left (hWoutT _) W.hL_pos.le).trans_eq (by ring))
    · rw [Fin.rev_succ, Fin.val_succ, pow_succ]
      rw [Fin.rev_castSucc, Fin.val_castSucc] at ih
      rw [bareMLPDeltaTrace_castSucc]
      calc vecNorm (fun j => symSecant W.σ W.h (bareMLPZTrace W.σ θ x r.rev.castSucc j) *
              ((θ.W_hid r.rev)ᵀ *ᵥ bareMLPDeltaTrace W θ x y_c r.rev.succ) j)
        _ ≤ W.L_σ * vecNorm ((θ.W_hid r.rev)ᵀ *ᵥ bareMLPDeltaTrace W θ x y_c r.rev.succ) :=
            vecNorm_symSecant_mul_le W _ _
        _ ≤ W.L_σ * (G_hid * vecNorm (bareMLPDeltaTrace W θ x y_c r.rev.succ)) :=
            mul_le_mul_of_nonneg_left (hopT r.rev _) W.hL_pos.le
        _ ≤ W.L_σ * (G_hid * ((W.L_σ * G_hid) ^ r.val *
              (W.L_σ * G_out * vecNorm (bareMLPLogitGrad W.σ θ x y_c)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih hGhid) W.hL_pos.le
        _ = (W.L_σ * G_hid) ^ r.val * (W.L_σ * G_hid) *
              (W.L_σ * G_out * vecNorm (bareMLPLogitGrad W.σ θ x y_c)) := by ring
  have h1 : vecNorm (bareMLPDeltaTrace W θ x y_c ℓ) ≤
      (W.L_σ * G_hid) ^ (k + 1 - ℓ.val) * (W.L_σ * G_out * vecNorm (bareMLPLogitGrad W.σ θ x y_c)) := by
    simpa [Fin.val_rev, show k + 1 - (k + 1 - ℓ.val) = ℓ.val by omega] using hrev ℓ.rev
  have hg := (bareMLPLogitGrad_norm_bounds W.σ θ x y_c).2.1
  have h2 : vecNorm (bareMLPDeltaTrace W θ x y_c ℓ) ≤
      (W.L_σ * G_hid) ^ (k + 1 - ℓ.val) *
        (W.L_σ * G_out * Real.sqrt 2 * (1 - infoNCEProb 1 (bareMLPLogit W.σ θ x) y_c)) := by
    calc vecNorm (bareMLPDeltaTrace W θ x y_c ℓ)
      _ ≤ (W.L_σ * G_hid) ^ (k + 1 - ℓ.val) * (W.L_σ * G_out * vecNorm (bareMLPLogitGrad W.σ θ x y_c)) := h1
      _ ≤ (W.L_σ * G_hid) ^ (k + 1 - ℓ.val) *
            (W.L_σ * G_out * (Real.sqrt 2 * (1 - infoNCEProb 1 (bareMLPLogit W.σ θ x) y_c))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hg (mul_nonneg W.hL_pos.le hGout))
            (pow_nonneg (mul_nonneg W.hL_pos.le hGhid) _)
      _ = (W.L_σ * G_hid) ^ (k + 1 - ℓ.val) *
            (W.L_σ * G_out * Real.sqrt 2 * (1 - infoNCEProb 1 (bareMLPLogit W.σ θ x) y_c)) := by ring
  exact ⟨h1, h2⟩

private lemma frob_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (frobSq (c • A)) = |c| * Real.sqrt (frobSq A) := by
  have hsq : frobSq (c • A) = c ^ 2 * frobSq A := by
    unfold frobSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [Matrix.smul_apply, mul_pow]
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma frob_outer {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    Real.sqrt (frobSq (Matrix.of fun i j => u i * v j)) = vecNorm u * vecNorm v := by
  have hsq : frobSq (Matrix.of fun i j => u i * v j) = vecNormSq u * vecNormSq v := by
    unfold frobSq vecNormSq; simp only [Matrix.of_apply, mul_pow]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [hsq, Real.sqrt_mul (vecNormSq_nonneg u)]; rfl

private lemma frob_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (frobSq (A + B)) ≤ Real.sqrt (frobSq A) + Real.sqrt (frobSq B) := by
  let a : Fin m → ℝ := fun i => vecNorm (A i); let b : Fin m → ℝ := fun i => vecNorm (B i)
  have hfa : vecNormSq a = frobSq A := by
    unfold vecNormSq frobSq a; exact Finset.sum_congr rfl fun i _ => sq_vecNorm (A i)
  have hfb : vecNormSq b = frobSq B := by
    unfold vecNormSq frobSq b; exact Finset.sum_congr rfl fun i _ => sq_vecNorm (B i)
  have hfab : frobSq (A + B) ≤ vecNormSq (a + b) := by
    unfold frobSq vecNormSq; refine Finset.sum_le_sum fun i _ => ?_
    calc ∑ j : Fin n, ((A + B) i j) ^ 2 = vecNorm (A i + B i) ^ 2 := (sq_vecNorm (A i + B i)).symm
      _ ≤ (a i + b i) ^ 2 := pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_add_le (A i) (B i)) 2
  simpa [vecNorm, hfa, hfb] using (Real.sqrt_le_sqrt hfab).trans (vecNorm_add_le a b)

private lemma frob_sum_le {m n : ℕ} {ι : Type*} (S : Finset ι) (F : ι → Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (frobSq (∑ s ∈ S, F s)) ≤ ∑ s ∈ S, Real.sqrt (frobSq (F s)) := by
  classical
  refine Finset.induction_on S (by simp [frobSq]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (frob_add_le (F a) (∑ b ∈ s, F b)).trans (add_le_add_right ih _)

/-- **1-Step Frobenius & Bias-Norm Drift Bounds** across all `6` parameter blocks of `bareMLPCESGDStep`. -/
theorem bareMLPCESGDStep_frob_step_bounds (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C)
    (η₁ η_b1 : ℝ) (η_hid η_bhid : Fin (k + 1) → ℝ) (η_out η_bout : ℝ)
    (θ : BareMLPParam k m d C)
    (hη₁ : 0 ≤ η₁) (hηb1 : 0 ≤ η_b1)
    (hη_hid : ∀ ℓ : Fin (k + 1), 0 ≤ η_hid ℓ) (hη_bhid : ∀ ℓ : Fin (k + 1), 0 ≤ η_bhid ℓ)
    (hη_out : 0 ≤ η_out) (hη_bout : 0 ≤ η_bout) :
    let θ' := bareMLPCESGDStep W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ
    let g := fun s => bareMLPLogitGrad W.σ θ (X s) (y s)
    let h := fun s => bareMLPHTrace W.σ θ (X s)
    let δ := fun s => bareMLPDeltaTrace W θ (X s) (y s)
    Real.sqrt (frobSq (θ'.W₁ - θ.W₁)) ≤ η₁ * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (δ s 0) * vecNorm (X s)) ∧
    vecNorm (θ'.b₁ - θ.b₁) ≤ η_b1 * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (δ s 0)) ∧
    (∀ ℓ : Fin (k + 1), Real.sqrt (frobSq (θ'.W_hid ℓ - θ.W_hid ℓ)) ≤
      η_hid ℓ * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (δ s ℓ.succ) * vecNorm (h s ℓ.castSucc))) ∧
    (∀ ℓ : Fin (k + 1), vecNorm (θ'.b_hid ℓ - θ.b_hid ℓ) ≤
      η_bhid ℓ * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (δ s ℓ.succ))) ∧
    Real.sqrt (frobSq (θ'.W_out - θ.W_out)) ≤
      η_out * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (g s) * vecNorm (h s (Fin.last (k + 1)))) ∧
    vecNorm (θ'.b_out - θ.b_out) ≤ η_bout * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (g s)) := by
  intro θ' g h δ
  have hbias_bd : ∀ (η : ℝ) (hη : 0 ≤ η) {p : ℕ} (v : Fin N → Fin p → ℝ),
      vecNorm ((-η) • ((1 / (N : ℝ)) • ∑ s : Fin N, v s)) ≤
        η * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (v s)) := fun η hη p v => by
    rw [vecNorm_smul, vecNorm_smul, abs_neg, abs_of_nonneg hη, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (vecNorm_sum_le Finset.univ v) (by positivity)) hη
  have hmat_bd : ∀ (η : ℝ) (hη : 0 ≤ η) {p q : ℕ} (u : Fin N → Fin p → ℝ) (v : Fin N → Fin q → ℝ),
      Real.sqrt (frobSq ((-η) • ((1 / (N : ℝ)) •
          ∑ s : Fin N, Matrix.of (fun i j => u s i * v s j)))) ≤
        η * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (u s) * vecNorm (v s)) := fun η hη p q u v => by
    rw [frob_smul, frob_smul, abs_neg, abs_of_nonneg hη, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hη
    exact (frob_sum_le Finset.univ _).trans (Finset.sum_le_sum fun s _ => by rw [frob_outer])
  have hdiff := bareMLPCESGDStep_diff_eq W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ
  have houter_eq : ∀ {p q : ℕ} (u : Fin N → Fin p → ℝ) (v : Fin N → Fin q → ℝ),
      (Matrix.of fun i s => u s i) * (Matrix.of fun j s => v s j)ᵀ =
        ∑ s : Fin N, Matrix.of (fun i j => u s i * v s j) := fun u v => by
    ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply]
  refine ⟨?_, ?_, fun ℓ => ?_, fun ℓ => ?_, ?_, ?_⟩
  · rw [hdiff.1, houter_eq]; exact hmat_bd η₁ hη₁ (fun s => δ s 0) X
  · rw [hdiff.2.1]; exact hbias_bd η_b1 hηb1 (fun s => δ s 0)
  · rw [hdiff.2.2.1 ℓ, houter_eq]; exact hmat_bd (η_hid ℓ) (hη_hid ℓ) (fun s => δ s ℓ.succ) (fun s => h s ℓ.castSucc)
  · rw [hdiff.2.2.2.1 ℓ]; exact hbias_bd (η_bhid ℓ) (hη_bhid ℓ) (fun s => δ s ℓ.succ)
  · rw [hdiff.2.2.2.2.1, houter_eq]; exact hmat_bd η_out hη_out g (fun s => h s (Fin.last (k + 1)))
  · rw [hdiff.2.2.2.2.2]; exact hbias_bd η_bout hη_bout g

end
end Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
