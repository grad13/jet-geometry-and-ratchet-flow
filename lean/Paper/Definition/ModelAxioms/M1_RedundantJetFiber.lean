module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Paper.Definition.ModelAxioms.M1_RedundantJetFiber — Shared Harmonic-Analysis, Kronecker-Band, and CC-Tension Primitives
-/

namespace Paper.Definition.ModelAxioms.M1_RedundantJetFiber

open Matrix
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

def relu (x : ℝ) : ℝ := max x 0

def reluSlope (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

def tanhSlope (x : ℝ) : ℝ := 1 - (Real.tanh x) ^ 2

def tanhD2 (x : ℝ) : ℝ := -2 * Real.tanh x * tanhSlope x

def ceProb (γ : ℝ) : ℝ := 1 / (1 + Real.exp (-γ))

def ceFisherWeight (γ : ℝ) : ℝ := ceProb γ * (1 - ceProb γ)

lemma ceFisherWeight_le_exp_neg (γ : ℝ) : ceFisherWeight γ ≤ Real.exp (-γ) := by
  unfold ceFisherWeight ceProb
  have hexp : 0 < Real.exp (-γ) := Real.exp_pos (-γ)
  have hden : 0 < 1 + Real.exp (-γ) := by linarith
  have h1 : 1 / (1 + Real.exp (-γ)) * (1 - 1 / (1 + Real.exp (-γ))) =
      Real.exp (-γ) / (1 + Real.exp (-γ)) ^ 2 := by
    field_simp
    ring
  rw [h1, div_le_iff₀ (sq_pos_of_pos hden)]
  have hsq : (1 : ℝ) ≤ (1 + Real.exp (-γ)) ^ 2 := by nlinarith
  nlinarith

def sgdStep {V : Type*} [AddCommGroup V] [Module ℝ V] (g : V → V) (η : ℝ) (θ : V) : V :=
  θ - η • g θ

def sgdComm {V : Type*} [AddCommGroup V] [Module ℝ V] (g₁ g₂ : V → V) (η : ℝ) (θ : V) : V :=
  sgdStep g₂ η (sgdStep g₁ η θ) - sgdStep g₁ η (sgdStep g₂ η θ)

def IsCCAlloc {k : ℕ} (a : Fin k → ℝ) : Prop := ∑ j : Fin k, a j = 1

def ccTension {k : ℕ} (a : Fin k → ℝ) : ℝ := ∑ j : Fin k, (a j) ^ 2

def kroneckerAlloc (k : ℕ) : Fin k → ℝ := fun _ => 1 / (k : ℝ)

lemma ccTension_excess_identity {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℝ} (ha : IsCCAlloc a) :
    ccTension a - 1 / (k : ℝ) = ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  unfold ccTension IsCCAlloc at *
  have hexp : ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 =
      (∑ j : Fin k, (a j) ^ 2) - (2 / (k : ℝ)) * (∑ j : Fin k, a j) +
        ∑ _j : Fin k, (1 / (k : ℝ)) ^ 2 := by
    have hpt : ∀ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 =
        (a j) ^ 2 - (2 / (k : ℝ)) * a j + (1 / (k : ℝ)) ^ 2 := fun j => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

def frobNormSq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin q, A i j ^ 2

def expect {n : ℕ} (p : Fin n → ℝ) (f : Fin n → ℝ) : ℝ := ∑ i : Fin n, p i * f i

def finitePoolProb (n m : ℕ) (_ω : Fin m → Fin n) : ℝ := 1 / ((n : ℝ) ^ m)

/-- Orthogonal projection absorption for nested subspaces `U ≤ V`:
`U.starProjection (V.starProjection v) = U.starProjection v`. -/
lemma starProjection_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U V : Submodule ℝ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hUV : U ≤ V) (v : E) :
    (U.starProjection (V.starProjection v : E) : E) = (U.starProjection v : E) := by
  set w : E := (U.starProjection (V.starProjection v : E) : E) - (U.starProjection v : E)
  have hw_mem : w ∈ U :=
    U.sub_mem (U.starProjection_apply_mem _) (U.starProjection_apply_mem _)
  have h1 : inner ℝ ((V.starProjection v : E) -
      (U.starProjection (V.starProjection v : E) : E)) w = 0 :=
    U.starProjection_inner_eq_zero (V.starProjection v : E) w hw_mem
  have h2 : inner ℝ (v - (V.starProjection v : E)) w = 0 :=
    V.starProjection_inner_eq_zero v w (hUV hw_mem)
  have h3 : inner ℝ (v - (U.starProjection v : E)) w = 0 :=
    U.starProjection_inner_eq_zero v w hw_mem
  have hw_eq : w = (v - (U.starProjection v : E)) - (v - (V.starProjection v : E)) -
      ((V.starProjection v : E) - (U.starProjection (V.starProjection v : E) : E)) := by
    dsimp [w]; abel
  have hself : inner ℝ ((v - (U.starProjection v : E)) - (v - (V.starProjection v : E)) -
      ((V.starProjection v : E) - (U.starProjection (V.starProjection v : E) : E))) w = 0 := by
    rw [inner_sub_left, inner_sub_left, h3, h2, h1, sub_zero, sub_zero]
  rw [← hw_eq] at hself
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

def bandProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (k : Fin (K + 1)) (v : E) : E :=
  Fin.cases ((U 0).starProjection v : E)
    (fun j => ((U j.succ).starProjection v : E) - ((U j.castSucc).starProjection v : E)) k

lemma bandProj_sum_eq_last {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection] (v : E) :
    ∑ k : Fin (K + 1), bandProj U k v = ((U (Fin.last K)).starProjection v : E) := by
  induction K with
  | zero => simp [bandProj]
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ i : Fin (K + 1), bandProj U i.castSucc v =
        ∑ i : Fin (K + 1), bandProj (fun j => U j.castSucc) i v :=
      Finset.sum_congr rfl fun i _ => by cases i using Fin.cases <;> rfl
    rw [hcast, ih (fun j => U j.castSucc)]
    change ((U (Fin.last K).castSucc).starProjection v : E) +
      (((U (Fin.last K).succ).starProjection v : E) -
        ((U (Fin.last K).castSucc).starProjection v : E)) = _
    abel

lemma bandProj_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (k : Fin (K + 1)) (v : E) :
    bandProj U k v ∈ U k := by
  cases k using Fin.cases with
  | zero => exact (U 0).starProjection_apply_mem v
  | succ j =>
    have hle : j.castSucc ≤ j.succ := by change j.val ≤ j.val + 1; omega
    exact (U j.succ).sub_mem ((U j.succ).starProjection_apply_mem v)
      (hmono hle ((U j.castSucc).starProjection_apply_mem v))

lemma bandProj_succ_orth_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (j : Fin K) (u w : E) (hu : u ∈ U j.castSucc) :
    inner ℝ u (bandProj U j.succ w) = 0 := by
  change inner ℝ u (((U j.succ).starProjection w : E) - ((U j.castSucc).starProjection w : E)) = 0
  have hle : j.castSucc ≤ j.succ := by change j.val ≤ j.val + 1; omega
  have h1 : inner ℝ u (w - ((U j.succ).starProjection w : E)) = 0 := by
    rw [real_inner_comm]; exact (U j.succ).starProjection_inner_eq_zero w u (hmono hle hu)
  have h2 : inner ℝ u (w - ((U j.castSucc).starProjection w : E)) = 0 := by
    rw [real_inner_comm]; exact (U j.castSucc).starProjection_inner_eq_zero w u hu
  have hdiff : ((U j.succ).starProjection w : E) - ((U j.castSucc).starProjection w : E) =
      (w - ((U j.castSucc).starProjection w : E)) - (w - ((U j.succ).starProjection w : E)) := by
    abel
  rw [hdiff, inner_sub_right, h2, h1, sub_zero]

lemma bandProj_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) {s s' : Fin (K + 1)} (hne : s ≠ s') (u w : E) :
    inner ℝ (bandProj U s u) (bandProj U s' w) = 0 := by
  rcases lt_trichotomy s s' with hlt | rfl | hgt
  · cases s' using Fin.cases with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ j =>
      have hs_le : s ≤ j.castSucc := Nat.le_of_lt_succ hlt
      have hmem : bandProj U s u ∈ U j.castSucc := hmono hs_le (bandProj_mem U hmono s u)
      exact bandProj_succ_orth_of_mem U hmono j (bandProj U s u) w hmem
  · exact absurd rfl hne
  · rw [real_inner_comm]
    cases s using Fin.cases with
    | zero => exact absurd hgt (Nat.not_lt_zero _)
    | succ j =>
      have hs'_le : s' ≤ j.castSucc := Nat.le_of_lt_succ hgt
      have hmem : bandProj U s' w ∈ U j.castSucc := hmono hs'_le (bandProj_mem U hmono s' w)
      exact bandProj_succ_orth_of_mem U hmono j (bandProj U s' w) u hmem

lemma bandProj_parseval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (v : E) :
    ‖((U (Fin.last K)).starProjection v : E)‖ ^ 2 =
      ∑ s : Fin (K + 1), ‖bandProj U s v‖ ^ 2 := by
  rw [← bandProj_sum_eq_last U v, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [inner_sum, Finset.sum_eq_single s]
  · exact real_inner_self_eq_norm_sq (bandProj U s v)
  · intro s' _ hne
    exact bandProj_orthogonal U hmono hne.symm v v
  · intro hs
    exact absurd (Finset.mem_univ s) hs


/-- First-order discrete forward difference `δ_u g(x) = g(x + u) - g(x)`. -/
def delta1 {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (u x : U) : V :=
  g (x + u) - g x

/-- Second-order discrete mixed difference `δ²_{u,v} g(x) = g(x+u+v) - g(x+u) - g(x+v) + g(x)`. -/
def delta2 {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (u v x : U) : V :=
  g (x + u + v) - g (x + u) - g (x + v) + g x

/-- Virtual affine parallelogram vertex `ỹ₁₁ = g(x) + δ_u g(x) + δ_v g(x)`. -/
def y11_tilde {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (u v x : U) : V :=
  g x + delta1 g u x + delta1 g v x


/-- 2-branch antisymmetric `ReLU` kink difference (continuous Haar-ramp / approximate Heaviside step):
`(relu (z + δ) - relu (z - δ)) / (2 * δ)`. -/
def reluRampWavelet (δ z : ℝ) : ℝ :=
  (relu (z + δ) - relu (z - δ)) / (2 * δ)

/-- 3-branch second-difference compactly supported `ReLU` hat / tent mother wavelet:
`relu (z + δ) - 2 * relu z + relu (z - δ)`. -/
def reluHatWavelet (δ z : ℝ) : ℝ :=
  relu (z + δ) - 2 * relu z + relu (z - δ)

lemma reluHatWavelet_eq_max {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    reluHatWavelet δ z = max (δ - |z|) 0 := by
  unfold reluHatWavelet relu
  rcases le_total z (-δ) with h1 | h1
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rcases le_total z 0 with h2 | h2
    · rw [abs_of_nonpos h2, max_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rcases le_total z δ with h3 | h3
      · rw [abs_of_nonneg h2, max_eq_left (by linarith),
          max_eq_left h2, max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
        ring

lemma reluHatWavelet_eq_zero_of_le_abs {δ : ℝ} (hδ : 0 < δ) {z : ℝ} (hz : δ ≤ |z|) :
    reluHatWavelet δ z = 0 := by
  rw [reluHatWavelet_eq_max hδ z, max_eq_right (by linarith)]

end
end
end Paper.Definition.ModelAxioms.M1_RedundantJetFiber
