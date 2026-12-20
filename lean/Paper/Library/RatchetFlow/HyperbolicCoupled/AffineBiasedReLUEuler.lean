module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Basic.Real.Basic
public import Paper.Library.Common.LinearAlgebra
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-! # Universal Affine Interlayer Euler Primitives, `1`-Homogeneous Work & Bias DC-Centering (limit-purged)
Reusable definitions and single-layer / trajectory lemmas (limit-purged, pure-Mathlib `v4.35.0`):
1. Affine layer primitives, `eulerDefect`, `IsPointwiseEuler`, `relu`, `leakyRelu`, and `b_center`.
2. Single-layer pullback/output work identities (`universal_frobInner_genGradW_eq_pullback_work`,
   `universal_affine_interface_work_with_defect`, `homogeneous_affine_interface_work_identity`),
   1-step & `T`-step lock-step bounds, and bias DC-centering lemmas.
(Assembled into adjacent-layer Euler conservation & Cho–Saul DC-wall theorems in
`Paper.Chapters.Ch13_CoherentFittingDynamics.LockStepAndEuler.AffineEulerBiasCentering`.) -/

@[expose] public section
namespace Paper.Library.RatchetFlow.HyperbolicCoupled.AffineBiasedReLUEuler

open Matrix
open scoped BigOperators
open Paper.Library.Common.LinearAlgebra Matrix
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Euclidean Primitives, Universal Affine Layer & Concrete Activations -/

def vecSq {m : ℕ} (v : Fin m → ℝ) : ℝ := ∑ i : Fin m, (v i) ^ 2
abbrev normSq {m : ℕ} (v : Fin m → ℝ) : ℝ := vecSq v

def actVec (σ : ℝ → ℝ) {m : ℕ} (z : Fin m → ℝ) : Fin m → ℝ := fun j => σ (z j)
def eulerDefect (σ s : ℝ → ℝ) (z : ℝ) : ℝ := σ z - s z * z
def eulerDefectVec (σ s : ℝ → ℝ) {m : ℕ} (z : Fin m → ℝ) : Fin m → ℝ := fun j => eulerDefect σ s (z j)
def IsPointwiseEuler (σ s : ℝ → ℝ) : Prop := ∀ z : ℝ, σ z = s z * z

def preact {m_out m_in : ℕ} (W : Matrix (Fin m_out) (Fin m_in) ℝ) (b : Fin m_out → ℝ)
    (h : Fin m_in → ℝ) : Fin m_out → ℝ := fun i => (W *ᵥ h) i + b i

def genDelta (s : ℝ → ℝ) {B m_out m_in : ℕ} (W : Matrix (Fin m_out) (Fin m_in) ℝ) (b : Fin m_out → ℝ)
    (h_prev : Fin B → Fin m_in → ℝ) (p_curr : Fin B → Fin m_out → ℝ) (a : Fin B) (i : Fin m_out) : ℝ :=
  s (preact W b (h_prev a) i) * p_curr a i

def genPullbackP (s : ℝ → ℝ) {B m_out m_in : ℕ} (W : Matrix (Fin m_out) (Fin m_in) ℝ) (b : Fin m_out → ℝ)
    (h_prev : Fin B → Fin m_in → ℝ) (p_curr : Fin B → Fin m_out → ℝ) (a : Fin B) : Fin m_in → ℝ :=
  Wᵀ *ᵥ genDelta s W b h_prev p_curr a

def genGradW (s : ℝ → ℝ) {B m_out m_in : ℕ} (w_batch : ℝ) (W : Matrix (Fin m_out) (Fin m_in) ℝ)
    (b : Fin m_out → ℝ) (h_prev : Fin B → Fin m_in → ℝ) (p_curr : Fin B → Fin m_out → ℝ) :
    Matrix (Fin m_out) (Fin m_in) ℝ :=
  Matrix.of fun i j => w_batch * ∑ a : Fin B, genDelta s W b h_prev p_curr a i * h_prev a j

def genGradB (s : ℝ → ℝ) {B m_out m_in : ℕ} (w_batch : ℝ) (W : Matrix (Fin m_out) (Fin m_in) ℝ)
    (b : Fin m_out → ℝ) (h_prev : Fin B → Fin m_in → ℝ) (p_curr : Fin B → Fin m_out → ℝ) : Fin m_out → ℝ :=
  fun i => w_batch * ∑ a : Fin B, genDelta s W b h_prev p_curr a i

def relu (z : ℝ) : ℝ := max 0 z
def reluSlope (z : ℝ) : ℝ := if 0 < z then 1 else 0
abbrev reluVec {m : ℕ} (z : Fin m → ℝ) : Fin m → ℝ := actVec relu z

abbrev delta {B m_out m_in : ℕ} (W : Matrix (Fin m_out) (Fin m_in) ℝ) (b : Fin m_out → ℝ)
    (h_prev : Fin B → Fin m_in → ℝ) (p_curr : Fin B → Fin m_out → ℝ) (s : Fin B) (i : Fin m_out) : ℝ :=
  genDelta reluSlope W b h_prev p_curr s i

abbrev pullbackP {B m_out m_in : ℕ} (W : Matrix (Fin m_out) (Fin m_in) ℝ) (b : Fin m_out → ℝ)
    (h_prev : Fin B → Fin m_in → ℝ) (p_curr : Fin B → Fin m_out → ℝ) (s : Fin B) : Fin m_in → ℝ :=
  genPullbackP reluSlope W b h_prev p_curr s

abbrev gradW {B m_out m_in : ℕ} (w_batch : ℝ) (W : Matrix (Fin m_out) (Fin m_in) ℝ) (b : Fin m_out → ℝ)
    (h_prev : Fin B → Fin m_in → ℝ) (p_curr : Fin B → Fin m_out → ℝ) : Matrix (Fin m_out) (Fin m_in) ℝ :=
  genGradW reluSlope w_batch W b h_prev p_curr

abbrev gradB {B m_out m_in : ℕ} (w_batch : ℝ) (W : Matrix (Fin m_out) (Fin m_in) ℝ) (b : Fin m_out → ℝ)
    (h_prev : Fin B → Fin m_in → ℝ) (p_curr : Fin B → Fin m_out → ℝ) : Fin m_out → ℝ :=
  genGradB reluSlope w_batch W b h_prev p_curr

def leakyRelu (α z : ℝ) : ℝ := max (α * z) z
def leakyReluSlope (α z : ℝ) : ℝ := if z ≤ α * z then α else 1
def b_center {m_out m_in : ℕ} (W : Matrix (Fin m_out) (Fin m_in) ℝ) (bar_h : Fin m_in → ℝ) : Fin m_out → ℝ :=
  -(W *ᵥ bar_h)

lemma frobSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecSq_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frobSq_sub_smul {m n : ℕ} (A G : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    frobSq (A - η • G) = frobSq A - 2 * η * frobInner A G + η ^ 2 * frobSq G := by
  unfold frobSq frobInner
  have hrow : ∀ i : Fin m, ∑ j : Fin n, (A i j - η * G i j) ^ 2 =
      (∑ j : Fin n, (A i j) ^ 2) - 2 * η * (∑ j : Fin n, A i j * G i j) + η ^ 2 * (∑ j : Fin n, (G i j) ^ 2) := by
    intro i
    have hpt : ∀ j : Fin n, (A i j - η * G i j) ^ 2 =
        (A i j) ^ 2 + (-(2 * η) * (A i j * G i j) + η ^ 2 * (G i j) ^ 2) := fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hrow]
  have htop : ∀ i : Fin m,
      (∑ j : Fin n, (A i j) ^ 2) - 2 * η * (∑ j : Fin n, A i j * G i j) + η ^ 2 * (∑ j : Fin n, (G i j) ^ 2) =
      (∑ j : Fin n, (A i j) ^ 2) + (-(2 * η) * (∑ j : Fin n, A i j * G i j) + η ^ 2 * (∑ j : Fin n, (G i j) ^ 2)) :=
    fun _ => by ring
  simp_rw [htop, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma vecSq_sub_smul {m : ℕ} (v g : Fin m → ℝ) (η : ℝ) :
    vecSq (v - η • g) = vecSq v - 2 * η * dotProduct v g + η ^ 2 * vecSq g := by
  unfold vecSq dotProduct
  have hpt : ∀ i : Fin m, (v i - η * g i) ^ 2 =
      (v i) ^ 2 + (-(2 * η) * (v i * g i) + η ^ 2 * (g i) ^ 2) := fun _ => by ring
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hpt]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-! ## Section 2 — Universal Affine Euler Defect Identity & `1`-Homogeneous Zero-Defect Family -/

/-- Universal pullback work identity: `⟨W, genGradW s⟩_F` equals the pulled-back input work. -/
theorem universal_frobInner_genGradW_eq_pullback_work (s : ℝ → ℝ) {B m_out m_in : ℕ}
    (w_batch : ℝ) (W : Matrix (Fin m_out) (Fin m_in) ℝ) (b : Fin m_out → ℝ)
    (h_prev : Fin B → Fin m_in → ℝ) (p_curr : Fin B → Fin m_out → ℝ) :
    frobInner W (genGradW s w_batch W b h_prev p_curr) =
      w_batch * ∑ a : Fin B, dotProduct (h_prev a) (genPullbackP s W b h_prev p_curr a) := by
  have hentry : ∀ i j, genGradW s w_batch W b h_prev p_curr i j =
      w_batch * ∑ a : Fin B, genDelta s W b h_prev p_curr a i * h_prev a j := fun _ _ => rfl
  unfold frobInner; simp_rw [hentry]
  have h1 : ∀ (i : Fin m_out) (j : Fin m_in),
      W i j * (w_batch * ∑ a : Fin B, genDelta s W b h_prev p_curr a i * h_prev a j) =
        ∑ a : Fin B, w_batch * (h_prev a j * (W i j * genDelta s W b h_prev p_curr a i)) := fun i j => by
    rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h1]
  calc ∑ i : Fin m_out, ∑ j : Fin m_in, ∑ a : Fin B,
        w_batch * (h_prev a j * (W i j * genDelta s W b h_prev p_curr a i))
      = ∑ j : Fin m_in, ∑ i : Fin m_out, ∑ a : Fin B,
          w_batch * (h_prev a j * (W i j * genDelta s W b h_prev p_curr a i)) := Finset.sum_comm
    _ = ∑ j : Fin m_in, ∑ a : Fin B, ∑ i : Fin m_out,
          w_batch * (h_prev a j * (W i j * genDelta s W b h_prev p_curr a i)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Fin B, ∑ j : Fin m_in, ∑ i : Fin m_out,
          w_batch * (h_prev a j * (W i j * genDelta s W b h_prev p_curr a i)) := Finset.sum_comm
    _ = w_batch * ∑ a : Fin B, dotProduct (h_prev a) (genPullbackP s W b h_prev p_curr a) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        unfold genPullbackP Matrix.mulVec dotProduct
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [Matrix.transpose_apply]; ring

/-- Universal affine output work identity with exact homogeneity defect `eulerDefectVec σ s`. -/
theorem universal_affine_interface_work_with_defect (σ s : ℝ → ℝ) {B m_out m_in : ℕ}
    (w_batch : ℝ) (W : Matrix (Fin m_out) (Fin m_in) ℝ) (b : Fin m_out → ℝ)
    (h_prev : Fin B → Fin m_in → ℝ) (p_curr : Fin B → Fin m_out → ℝ) :
    frobInner W (genGradW s w_batch W b h_prev p_curr) + dotProduct b (genGradB s w_batch W b h_prev p_curr) +
        w_batch * ∑ a : Fin B, dotProduct (eulerDefectVec σ s (preact W b (h_prev a))) (p_curr a) =
      w_batch * ∑ a : Fin B, dotProduct (actVec σ (preact W b (h_prev a))) (p_curr a) := by
  have hW : frobInner W (genGradW s w_batch W b h_prev p_curr) =
      w_batch * ∑ a : Fin B, ∑ i : Fin m_out, genDelta s W b h_prev p_curr a i * (W *ᵥ h_prev a) i := by
    have hentry : ∀ i j, genGradW s w_batch W b h_prev p_curr i j =
        w_batch * ∑ a : Fin B, genDelta s W b h_prev p_curr a i * h_prev a j := fun _ _ => rfl
    unfold frobInner; simp_rw [hentry]
    have h1 : ∀ (i : Fin m_out) (j : Fin m_in),
        W i j * (w_batch * ∑ a : Fin B, genDelta s W b h_prev p_curr a i * h_prev a j) =
          ∑ a : Fin B, w_batch * (genDelta s W b h_prev p_curr a i * (W i j * h_prev a j)) := fun i j => by
      rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h1]
    calc ∑ i : Fin m_out, ∑ j : Fin m_in, ∑ a : Fin B,
          w_batch * (genDelta s W b h_prev p_curr a i * (W i j * h_prev a j))
        = ∑ i : Fin m_out, ∑ a : Fin B, ∑ j : Fin m_in,
            w_batch * (genDelta s W b h_prev p_curr a i * (W i j * h_prev a j)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin B, ∑ i : Fin m_out, ∑ j : Fin m_in,
            w_batch * (genDelta s W b h_prev p_curr a i * (W i j * h_prev a j)) := Finset.sum_comm
      _ = w_batch * ∑ a : Fin B, ∑ i : Fin m_out, genDelta s W b h_prev p_curr a i * (W *ᵥ h_prev a) i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          unfold Matrix.mulVec dotProduct; rw [← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
  have hb : dotProduct b (genGradB s w_batch W b h_prev p_curr) =
      w_batch * ∑ a : Fin B, ∑ i : Fin m_out, genDelta s W b h_prev p_curr a i * b i := by
    unfold dotProduct genGradB
    have h1 : ∀ i : Fin m_out, b i * (w_batch * ∑ a : Fin B, genDelta s W b h_prev p_curr a i) =
        ∑ a : Fin B, w_batch * (genDelta s W b h_prev p_curr a i * b i) := fun i => by
      rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
  rw [hW, hb, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun _ _ => ?_
  unfold dotProduct eulerDefectVec eulerDefect actVec genDelta preact
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma eulerDefectVec_eq_zero_of_isPointwiseEuler {σ s : ℝ → ℝ} (hE : IsPointwiseEuler σ s)
    {m : ℕ} (z : Fin m → ℝ) : eulerDefectVec σ s z = 0 := by
  ext j; simp [eulerDefectVec, eulerDefect, hE (z j)]

/-- Zero-defect single-layer interface work identity for ANY positively `1`-homogeneous `(σ, s)`. -/
theorem homogeneous_affine_interface_work_identity {σ s : ℝ → ℝ} (hE : IsPointwiseEuler σ s)
    {B m_out m_in : ℕ} (w_batch : ℝ) (W : Matrix (Fin m_out) (Fin m_in) ℝ) (b : Fin m_out → ℝ)
    (h_prev : Fin B → Fin m_in → ℝ) (p_curr : Fin B → Fin m_out → ℝ) :
    frobInner W (genGradW s w_batch W b h_prev p_curr) =
        w_batch * ∑ a : Fin B, dotProduct (h_prev a) (genPullbackP s W b h_prev p_curr a) ∧
      frobInner W (genGradW s w_batch W b h_prev p_curr) + dotProduct b (genGradB s w_batch W b h_prev p_curr) =
        w_batch * ∑ a : Fin B, dotProduct (actVec σ (preact W b (h_prev a))) (p_curr a) := by
  refine ⟨universal_frobInner_genGradW_eq_pullback_work s w_batch W b h_prev p_curr, ?_⟩
  have h := universal_affine_interface_work_with_defect σ s w_batch W b h_prev p_curr
  have h0 : ∑ a : Fin B, dotProduct (eulerDefectVec σ s (preact W b (h_prev a))) (p_curr a) = 0 :=
    Finset.sum_eq_zero fun _ _ => by simp [eulerDefectVec_eq_zero_of_isPointwiseEuler hE]
  linarith [mul_zero w_batch, h0 ▸ h]

/-- **Pointwise `ReLU` Euler Identity**: `relu z = reluSlope z * z` for all `z : ℝ`. -/
theorem relu_pointwise_euler (z : ℝ) : relu z = reluSlope z * z := by
  unfold relu reluSlope; split_ifs with h
  · simpa using max_eq_right h.le
  · simp [max_eq_left (not_lt.mp h)]

theorem relu_isPointwiseEuler : IsPointwiseEuler relu reluSlope := relu_pointwise_euler

/-- **Pointwise `LeakyReLU` / `PReLU` Euler Identity**: `max(α z, z) = leakyReluSlope α z * z` for all `α, z`. -/
theorem leakyRelu_pointwise_euler (α z : ℝ) : leakyRelu α z = leakyReluSlope α z * z := by
  unfold leakyRelu leakyReluSlope; split_ifs with h
  · exact max_eq_left h
  · simpa using max_eq_right (le_of_not_ge h)

theorem leakyRelu_isPointwiseEuler (α : ℝ) : IsPointwiseEuler (leakyRelu α) (leakyReluSlope α) :=
  leakyRelu_pointwise_euler α

/-- **Theorem 1 (`affine_biased_relu_interface_work_identity`)**: `ReLU` interface work identity. -/
theorem affine_biased_relu_interface_work_identity {B m_out m_in : ℕ}
    (w_batch : ℝ) (W : Matrix (Fin m_out) (Fin m_in) ℝ) (b : Fin m_out → ℝ)
    (h_prev : Fin B → Fin m_in → ℝ) (p_curr : Fin B → Fin m_out → ℝ) :
    frobInner W (gradW w_batch W b h_prev p_curr) =
        w_batch * ∑ s : Fin B, dotProduct (h_prev s) (pullbackP W b h_prev p_curr s) ∧
      frobInner W (gradW w_batch W b h_prev p_curr) + dotProduct b (gradB w_batch W b h_prev p_curr) =
        w_batch * ∑ s : Fin B, dotProduct (reluVec (preact W b (h_prev s))) (p_curr s) :=
  homogeneous_affine_interface_work_identity relu_isPointwiseEuler w_batch W b h_prev p_curr

/-! ## Section 3 — `O(η)` Cancellation & `T`-Step Lock-Step Trajectory Bound -/

theorem affine_biased_relu_one_step_euler_cancellation {m_out m_mid m_in : ℕ} (η : ℝ)
    (W₁ gW₁ : Matrix (Fin m_mid) (Fin m_in) ℝ) (b₁ gb₁ : Fin m_mid → ℝ)
    (W₂ gW₂ : Matrix (Fin m_out) (Fin m_mid) ℝ)
    (heuler : frobInner W₁ gW₁ + dotProduct b₁ gb₁ = frobInner W₂ gW₂) :
    (frobSq (W₁ - η • gW₁) + vecSq (b₁ - η • gb₁) - frobSq (W₂ - η • gW₂)) -
        (frobSq W₁ + vecSq b₁ - frobSq W₂) = η ^ 2 * (frobSq gW₁ + vecSq gb₁ - frobSq gW₂) := by
  rw [frobSq_sub_smul, vecSq_sub_smul, frobSq_sub_smul]; linear_combination -2 * η * heuler

/-- **Master Theorem 3 (`affine_biased_relu_lockstep_trajectory_bound`)**:
Exact 1-step `O(η)` cancellation and `T`-step sharp asymmetric bounds `-η B₂ ≤ Δ_T ≤ η B₁` plus
`|Δ_T| ≤ η max(B₁, B₂)` on `‖W₁‖_F² + ‖b₁‖₂² - ‖W₂‖_F²` for any zero-defect Euler trajectory. -/
theorem affine_biased_relu_lockstep_trajectory_bound {m_out m_mid m_in : ℕ}
    (T : ℕ) (η B₁ B₂ : ℝ)
    (W₁ gW₁ : ℕ → Matrix (Fin m_mid) (Fin m_in) ℝ) (b₁ gb₁ : ℕ → Fin m_mid → ℝ)
    (W₂ gW₂ : ℕ → Matrix (Fin m_out) (Fin m_mid) ℝ)
    (hW₁ : ∀ t < T, W₁ (t + 1) = W₁ t - η • gW₁ t)
    (hb₁ : ∀ t < T, b₁ (t + 1) = b₁ t - η • gb₁ t)
    (hW₂ : ∀ t < T, W₂ (t + 1) = W₂ t - η • gW₂ t)
    (heuler : ∀ t < T, frobInner (W₁ t) (gW₁ t) + dotProduct (b₁ t) (gb₁ t) = frobInner (W₂ t) (gW₂ t))
    (hη : 0 ≤ η)
    (hB₁ : ∑ t ∈ Finset.range T, η * (frobSq (gW₁ t) + vecSq (gb₁ t)) ≤ B₁)
    (hB₂ : ∑ t ∈ Finset.range T, η * frobSq (gW₂ t) ≤ B₂) :
    (∀ t < T, (frobSq (W₁ (t + 1)) + vecSq (b₁ (t + 1)) - frobSq (W₂ (t + 1))) -
        (frobSq (W₁ t) + vecSq (b₁ t) - frobSq (W₂ t)) =
      η ^ 2 * (frobSq (gW₁ t) + vecSq (gb₁ t) - frobSq (gW₂ t))) ∧
    -η * B₂ ≤ (frobSq (W₁ T) + vecSq (b₁ T) - frobSq (W₂ T)) -
      (frobSq (W₁ 0) + vecSq (b₁ 0) - frobSq (W₂ 0)) ∧
    (frobSq (W₁ T) + vecSq (b₁ T) - frobSq (W₂ T)) -
      (frobSq (W₁ 0) + vecSq (b₁ 0) - frobSq (W₂ 0)) ≤ η * B₁ ∧
    |(frobSq (W₁ T) + vecSq (b₁ T) - frobSq (W₂ T)) -
      (frobSq (W₁ 0) + vecSq (b₁ 0) - frobSq (W₂ 0))| ≤ η * max B₁ B₂ := by
  have hstep : ∀ t < T, (frobSq (W₁ (t + 1)) + vecSq (b₁ (t + 1)) - frobSq (W₂ (t + 1))) -
      (frobSq (W₁ t) + vecSq (b₁ t) - frobSq (W₂ t)) =
      η ^ 2 * (frobSq (gW₁ t) + vecSq (gb₁ t) - frobSq (gW₂ t)) := fun t ht => by
    rw [hW₁ t ht, hb₁ t ht, hW₂ t ht]
    exact affine_biased_relu_one_step_euler_cancellation η _ _ _ _ _ _ (heuler t ht)
  let Φ : ℕ → ℝ := fun t => frobSq (W₁ t) + vecSq (b₁ t) - frobSq (W₂ t)
  have htele : Φ T - Φ 0 = η * (∑ t ∈ Finset.range T, η * (frobSq (gW₁ t) + vecSq (gb₁ t))) -
      η * (∑ t ∈ Finset.range T, η * frobSq (gW₂ t)) := by
    rw [← Finset.sum_range_sub Φ T]
    calc ∑ t ∈ Finset.range T, (Φ (t + 1) - Φ t)
        = ∑ t ∈ Finset.range T,
            (η * (η * (frobSq (gW₁ t) + vecSq (gb₁ t))) - η * (η * frobSq (gW₂ t))) :=
          Finset.sum_congr rfl fun t ht => by
            have hs := hstep t (Finset.mem_range.mp ht); dsimp only [Φ]; linarith
      _ = _ := by
          rw [Finset.sum_sub_distrib]
          exact congrArg₂ Sub.sub (Finset.mul_sum ..).symm (Finset.mul_sum ..).symm
  have hS₁ : 0 ≤ ∑ t ∈ Finset.range T, η * (frobSq (gW₁ t) + vecSq (gb₁ t)) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg hη (add_nonneg (frobSq_nonneg _) (vecSq_nonneg _))
  have hS₂ : 0 ≤ ∑ t ∈ Finset.range T, η * frobSq (gW₂ t) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg hη (frobSq_nonneg _)
  have hlow : -η * B₂ ≤ Φ T - Φ 0 :=
    by linarith [htele, mul_le_mul_of_nonneg_left hB₂ hη, mul_nonneg hη hS₁]
  have hhigh : Φ T - Φ 0 ≤ η * B₁ :=
    by linarith [htele, mul_le_mul_of_nonneg_left hB₁ hη, mul_nonneg hη hS₂]
  refine ⟨hstep, hlow, hhigh, abs_le.mpr ⟨?_, hhigh.trans (mul_le_mul_of_nonneg_left (le_max_left B₁ B₂) hη)⟩⟩
  linarith [mul_le_mul_of_nonneg_left (le_max_right B₁ B₂) hη]

/-! ## Section 4 — Zero-Sum Readout & General-Activation Bias DC-Centering -/

theorem ce_simplex_residual_zerosum {K : ℕ} (p y : Fin K → ℝ)
    (hp : ∑ k : Fin K, p k = 1) (hy : ∑ k : Fin K, y k = 1) : ∑ k : Fin K, (p k - y k) = 0 := by
  rw [Finset.sum_sub_distrib, hp, hy, sub_self]

/-- **Theorem 4(a) (`readout_zerosum_dc_annihilation`)**: zero-sum residuals annihilate `μ_dc`. -/
theorem readout_zerosum_dc_annihilation {B m : ℕ} (r : Fin B → ℝ) (hr : ∑ s : Fin B, r s = 0)
    (μ_dc : Fin m → ℝ) (c : Fin B → Fin m → ℝ) :
    ∑ s : Fin B, r s • (μ_dc + c s) = ∑ s : Fin B, r s • c s := by
  ext j; simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hr, zero_mul, zero_add]

/-- **Universal Affine Pre-Activation DC-Centering**: `b_center` maps `bar_h ± d` to `±(W *ᵥ d)`. -/
theorem bias_centering_preact_cancellation {m_out m_in : ℕ}
    (W : Matrix (Fin m_out) (Fin m_in) ℝ) (bar_h d : Fin m_in → ℝ) :
    preact W (b_center W bar_h) (bar_h + d) = W *ᵥ d ∧
      preact W (b_center W bar_h) (bar_h - d) = -(W *ᵥ d) :=
  ⟨by ext i; simp [preact, b_center, Matrix.mulVec_add],
   by ext i; simp [preact, b_center, sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg]⟩

/-- **Complementary-Support Bias Centering (`cos α = 0`)**: for ANY `σ` with `∀ u, σ u * σ (-u) = 0`. -/
theorem complementary_support_bias_centering_orthogonality {σ : ℝ → ℝ}
    (hcomp : ∀ u : ℝ, σ u * σ (-u) = 0) {m_out m_in : ℕ}
    (W : Matrix (Fin m_out) (Fin m_in) ℝ) (bar_h d : Fin m_in → ℝ) :
    dotProduct (actVec σ (preact W (b_center W bar_h) (bar_h + d)))
      (actVec σ (preact W (b_center W bar_h) (bar_h - d))) = 0 := by
  rcases bias_centering_preact_cancellation W bar_h d with ⟨hp, hm⟩
  rw [hp, hm]; unfold dotProduct actVec; simp only [Pi.neg_apply, hcomp, Finset.sum_const_zero]

/-- **Odd-Activation Bias Centering (`cos α = -1`)**: for ANY `σ` with `∀ u, σ (-u) = -σ u` (e.g. `tanh`). -/
theorem odd_activation_bias_centering_antipodality {σ : ℝ → ℝ}
    (hodd : ∀ u : ℝ, σ (-u) = -σ u) {m_out m_in : ℕ}
    (W : Matrix (Fin m_out) (Fin m_in) ℝ) (bar_h d : Fin m_in → ℝ) :
    actVec σ (preact W (b_center W bar_h) (bar_h - d)) =
        -actVec σ (preact W (b_center W bar_h) (bar_h + d)) ∧
      dotProduct (actVec σ (preact W (b_center W bar_h) (bar_h + d)))
          (actVec σ (preact W (b_center W bar_h) (bar_h - d))) = -normSq (actVec σ (W *ᵥ d)) := by
  rcases bias_centering_preact_cancellation W bar_h d with ⟨hp, hm⟩
  refine ⟨by rw [hp, hm]; ext i; simp [actVec, hodd], ?_⟩
  rw [hp, hm]; unfold dotProduct normSq vecSq actVec
  simp only [Pi.neg_apply, hodd, mul_neg, Finset.sum_neg_distrib, sq]

theorem relu_mul_relu_neg (z : ℝ) : relu z * relu (-z) = 0 := by
  unfold relu; rcases le_total 0 z with hz | hz
  · rw [max_eq_left (neg_nonpos.mpr hz), mul_zero]
  · rw [max_eq_left hz, zero_mul]

theorem relu_sub_relu_neg (z : ℝ) : relu z - relu (-z) = z := by
  unfold relu; rcases le_total 0 z with hz | hz
  · rw [max_eq_right hz, max_eq_left (neg_nonpos.mpr hz), sub_zero]
  · rw [max_eq_left hz, max_eq_right (neg_nonneg.mpr hz), zero_sub, neg_neg]

end
end Paper.Library.RatchetFlow.HyperbolicCoupled.AffineBiasedReLUEuler
