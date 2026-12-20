module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.PillarNecessity.OverlappingTwoLayerArrival

/-!
# `Paper.Library.CoherentFitting.PillarNecessity.XORSimultaneousStep`

Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0` concrete activation tokens) two-regime
simultaneous Layer-1 + Layer-2 `(M2)` `{±1}²` XOR CE-SGD step (`xorSimultaneousStep`),
trajectory (`xorSimultaneousTraj`), and one-step diagonal invariance lemmas.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.PillarNecessity.XORSimultaneousStep
open Paper.Library.Common.LinearAlgebra
open Paper.Definition.VanillaModels.TwoLayerM2Model
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze
open Paper.Library.CoherentFitting.PillarNecessity.OverlappingTwoLayerArrival

noncomputable section
set_option autoImplicit false

/-! ## Section 3 — Simultaneous 2-Layer `(M2)` 4-Point `{±1}²` XOR Two-Jet Escape -/

/-- Active 2-jet shell radius `r_act = κ_wave / (2^{k_*} L_σ)` of `W`. -/
def xorActRadius (W : OrderKJetMotherWavelet) : ℝ :=
  W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)

/-- Sign `±1` of `jet2 W.σ W.h z_init`. -/
def xorJetSign (W : OrderKJetMotherWavelet) (z_init : ℝ) : ℝ :=
  if 0 ≤ jet2 W.σ W.h z_init then 1 else -1

/-- Symmetric hidden-zero initialization `(W₁ = 0, w₂ = const (s_2 * δ_0), b₂ = 0)` on `{±1}²`. -/
def xorSymInit (W : OrderKJetMotherWavelet) (z_init δ_0 : ℝ) : TwoLayerFullParam 2 2 where
  W₁ := 0
  w₂ := fun _ => xorJetSign W z_init * δ_0
  b₂ := 0

/-- 4-point `{±1}²` mean-centering readout bias `- (1/4) ∑_k ∑_j w₂_j W.σ((W₁ x_k)_j + z_init)`. -/
def xorMeanBias (W : OrderKJetMotherWavelet) (z_init : ℝ)
    (W₁ : Matrix (Fin 2) (Fin 2) ℝ) (w₂ : Fin 2 → ℝ) : ℝ :=
  -(1 / 4) * ∑ k : Fin 4, ∑ j : Fin 2, w₂ j * W.σ ((W₁ *ᵥ parityInput k) j + z_init)

/-- Autonomous two-regime simultaneous Layer-1 + Layer-2 `(M2)` CE-SGD step on `{±1}²` XOR:
below the active shell threshold `(W.h - r_act / 2)²` runs symmetric 2-slot corner-dropout CE-SGD
at uniform rate `(η, η)`, and inside the active shell runs full-batch 4-point `{±1}²` XOR
simultaneous CE-SGD at rates `(c_lr * η, η)`. -/
def xorSimultaneousStep (W : OrderKJetMotherWavelet) (z_init c_lr η : ℝ)
    (θ : TwoLayerFullParam 2 2) : TwoLayerFullParam 2 2 :=
  if frobSq θ.W₁ < (W.h - xorActRadius W / 2) ^ 2 then
    let zA := (θ.W₁ *ᵥ parityInput 0) 0 + z_init
    let zB := (θ.W₁ *ᵥ parityInput 3) 1 + z_init
    let qA := logisticResidual (θ.w₂ 0 * (W.σ zA - W.σ z_init))
    let qB := logisticResidual (θ.w₂ 1 * (W.σ zB - W.σ z_init))
    let W₁' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j l =>
      if j = 0 then θ.W₁ 0 l + η * qA * θ.w₂ 0 * symSecant W.σ W.h zA * parityInput 0 l
      else θ.W₁ 1 l + η * qB * θ.w₂ 1 * symSecant W.σ W.h zB * parityInput 3 l
    let w₂' : Fin 2 → ℝ := fun j =>
      if j = 0 then θ.w₂ 0 + η * qA * (W.σ zA - W.σ z_init)
      else θ.w₂ 1 + η * qB * (W.σ zB - W.σ z_init)
    { W₁ := W₁', w₂ := w₂', b₂ := xorMeanBias W z_init W₁' w₂' }
  else
    let q : Fin 4 → ℝ := fun k =>
      logisticResidual (paritySign k * twoLayerLogit W (fun _ => z_init) θ (parityInput k))
    let W₁' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j l =>
      θ.W₁ j l + ((c_lr * η) / 4) * θ.w₂ j *
        ∑ k : Fin 4, paritySign k * q k *
          symSecant W.σ W.h ((θ.W₁ *ᵥ parityInput k) j + z_init) * parityInput k l
    let w₂' : Fin 2 → ℝ := fun j =>
      θ.w₂ j + (η / 4) * ∑ k : Fin 4, paritySign k * q k *
        W.σ ((θ.W₁ *ᵥ parityInput k) j + z_init)
    { W₁ := W₁', w₂ := w₂', b₂ := xorMeanBias W z_init W₁' w₂' }

/-- Concrete `Nat`-recursive simultaneous 2-layer `(M2)` XOR CE-SGD trajectory from `θ_0`. -/
def xorSimultaneousTraj (W : OrderKJetMotherWavelet) (z_init c_lr η : ℝ)
    (θ_0 : TwoLayerFullParam 2 2) : ℕ → TwoLayerFullParam 2 2
  | 0 => θ_0
  | t + 1 => xorSimultaneousStep W z_init c_lr η (xorSimultaneousTraj W z_init c_lr η θ_0 t)

def xorDiagState (W : OrderKJetMotherWavelet) (z_init u v b₂ : ℝ) : TwoLayerFullParam 2 2 where
  W₁ := Matrix.of fun j _ => if j = 0 then xorJetSign W z_init * u else -(xorJetSign W z_init * u)
  w₂ := fun _ => xorJetSign W z_init * v
  b₂ := b₂

private lemma xorJetSign_props (W : OrderKJetMotherWavelet) (z_init : ℝ) :
    (xorJetSign W z_init) ^ 2 = 1 ∧
      xorJetSign W z_init * jet2 W.σ W.h z_init = |jet2 W.σ W.h z_init| := by
  unfold xorJetSign
  by_cases h : 0 ≤ jet2 W.σ W.h z_init
  · simp [h, abs_of_nonneg h]
  · have hn : jet2 W.σ W.h z_init < 0 := lt_of_not_ge h
    simp [h, abs_of_neg hn]

lemma signed_secant_floor_on_h (W : OrderKJetMotherWavelet) {z_2 v : ℝ}
    (hv0 : 0 ≤ v) (hvh : v ≤ W.h) :
    |jet2 W.σ W.h z_2| ≤ 2 * W.h * symSecant W.σ W.h (z_2 + xorJetSign W z_2 * v) := by
  have hid : ∀ z : ℝ, 2 * W.h * symSecant W.σ W.h z = W.σ (z + W.h) - W.σ (z - W.h) := fun z => by
    unfold symSecant; field_simp [W.hh_pos.ne']
  rw [hid]
  have ha : 0 ≤ W.σ (z_2 + W.h) - W.σ z_2 := sub_nonneg.mpr (W.hσ_mono _ _ (by linarith [W.hh_pos]))
  have hb : 0 ≤ W.σ z_2 - W.σ (z_2 - W.h) := sub_nonneg.mpr (W.hσ_mono _ _ (by linarith [W.hh_pos]))
  unfold xorJetSign
  by_cases h : 0 ≤ jet2 W.σ W.h z_2
  · simp only [h, ↓reduceIte, one_mul, abs_of_nonneg h]
    have h1 := W.hσ_mono (z_2 + W.h) (z_2 + v + W.h) (by linarith)
    have h2 := W.hσ_mono (z_2 + v - W.h) z_2 (by linarith)
    unfold jet2; linarith
  · have hn : jet2 W.σ W.h z_2 < 0 := lt_of_not_ge h
    simp only [h, ↓reduceIte, neg_one_mul, abs_of_neg hn]
    have h1 := W.hσ_mono z_2 (z_2 + -v + W.h) (by linarith)
    have h2 := W.hσ_mono (z_2 + -v - W.h) (z_2 - W.h) (by linarith)
    unfold jet2; linarith

lemma signed_jet2_ball_floor (W : OrderKJetMotherWavelet) (z_2 v : ℝ) :
    |jet2 W.σ W.h z_2| - 2 * W.L_σ * |v - W.h| ≤ xorJetSign W z_2 * jet2 W.σ v z_2 := by
  have hl1 : |W.σ (z_2 + v) - W.σ (z_2 + W.h)| ≤ W.L_σ * |v - W.h| := by
    simpa [add_sub_add_left_eq_sub] using W.hσ_lip (z_2 + v) (z_2 + W.h)
  have hl2 : |W.σ (z_2 - v) - W.σ (z_2 - W.h)| ≤ W.L_σ * |v - W.h| := by
    have h := W.hσ_lip (z_2 - v) (z_2 - W.h)
    rwa [show (z_2 - v) - (z_2 - W.h) = -(v - W.h) by ring, abs_neg] at h
  have hdiff : |jet2 W.σ v z_2 - jet2 W.σ W.h z_2| ≤ 2 * W.L_σ * |v - W.h| := by
    rw [show jet2 W.σ v z_2 - jet2 W.σ W.h z_2 =
      (W.σ (z_2 + v) - W.σ (z_2 + W.h)) + (W.σ (z_2 - v) - W.σ (z_2 - W.h)) by unfold jet2; ring]
    exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨_, hs_abs⟩ := xorJetSign_props W z_2
  have habs_s : |xorJetSign W z_2| = 1 := by
    unfold xorJetSign; split_ifs <;> norm_num
  have hsd : |xorJetSign W z_2 * jet2 W.σ v z_2 - xorJetSign W z_2 * jet2 W.σ W.h z_2| ≤
      2 * W.L_σ * |v - W.h| := by
    rw [← mul_sub, abs_mul, habs_s, one_mul]; exact hdiff
  rw [hs_abs] at hsd
  linarith [(abs_le.mp hsd).1]

lemma xorDiagState_frob_and_step (W : OrderKJetMotherWavelet) (z_2 c_lr η u v b₂ : ℝ) :
    let s := xorJetSign W z_2
    let θ := xorDiagState W z_2 u v b₂
    frobSq θ.W₁ = (2 * u) ^ 2 ∧
      (b₂ = xorMeanBias W z_2 θ.W₁ θ.w₂ →
        ∀ k : Fin 4, paritySign k * twoLayerLogit W (fun _ => z_2) θ (parityInput k) =
          (v / 2) * (s * jet2 W.σ (2 * u) z_2)) ∧
      (frobSq θ.W₁ < (W.h - xorActRadius W / 2) ^ 2 →
        let qA := logisticResidual (s * v * (W.σ (z_2 + 2 * s * u) - W.σ z_2))
        let u' := u + η * qA * v * symSecant W.σ W.h (z_2 + 2 * s * u)
        let v' := v + η * qA * s * (W.σ (z_2 + 2 * s * u) - W.σ z_2)
        ∃ b₂', xorSimultaneousStep W z_2 c_lr η θ = xorDiagState W z_2 u' v' b₂' ∧
          b₂' = xorMeanBias W z_2 (xorDiagState W z_2 u' v' b₂').W₁ (xorDiagState W z_2 u' v' b₂').w₂) ∧
      (¬ frobSq θ.W₁ < (W.h - xorActRadius W / 2) ^ 2 →
        b₂ = xorMeanBias W z_2 θ.W₁ θ.w₂ →
        let qM := logisticResidual ((v / 2) * (s * jet2 W.σ (2 * u) z_2))
        let u' := u + ((c_lr * η) / 4) * qM * v *
          (symSecant W.σ W.h (z_2 + 2 * s * u) - symSecant W.σ W.h (z_2 - 2 * s * u))
        let v' := v + (η / 4) * qM * (s * jet2 W.σ (2 * u) z_2)
        ∃ b₂', xorSimultaneousStep W z_2 c_lr η θ = xorDiagState W z_2 u' v' b₂' ∧
          b₂' = xorMeanBias W z_2 (xorDiagState W z_2 u' v' b₂').W₁ (xorDiagState W z_2 u' v' b₂').w₂) := by
  intro s θ
  have hs2 : s ^ 2 = 1 := (xorJetSign_props W z_2).1
  have hss : s * s = 1 := by linear_combination hs2
  have hs2' : xorJetSign W z_2 ^ 2 = 1 := hs2
  have hfrob : frobSq θ.W₁ = (2 * u) ^ 2 := by
    simp [frobSq, θ, xorDiagState]
    linear_combination 4 * u ^ 2 * hs2'
  have hmv0 : (θ.W₁ *ᵥ parityInput 0) 0 + z_2 = z_2 + 2 * s * u ∧
      (θ.W₁ *ᵥ parityInput 0) 1 + z_2 = z_2 - 2 * s * u := by
    simp [θ, xorDiagState, parityInput, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; constructor <;> ring
  have hmv1 : (θ.W₁ *ᵥ parityInput 1) 0 + z_2 = z_2 ∧ (θ.W₁ *ᵥ parityInput 1) 1 + z_2 = z_2 := by
    simp [θ, xorDiagState, parityInput, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmv2 : (θ.W₁ *ᵥ parityInput 2) 0 + z_2 = z_2 ∧ (θ.W₁ *ᵥ parityInput 2) 1 + z_2 = z_2 := by
    simp [θ, xorDiagState, parityInput, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmv3 : (θ.W₁ *ᵥ parityInput 3) 0 + z_2 = z_2 - 2 * s * u ∧
      (θ.W₁ *ᵥ parityInput 3) 1 + z_2 = z_2 + 2 * s * u := by
    simp [θ, xorDiagState, parityInput, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; constructor <;> ring
  have hjet_s : W.σ (z_2 + 2 * s * u) - 2 * W.σ z_2 + W.σ (z_2 - 2 * s * u) = jet2 W.σ (2 * u) z_2 := by
    dsimp [s]; unfold xorJetSign jet2; split_ifs <;> ring_nf
  have hmarg : b₂ = xorMeanBias W z_2 θ.W₁ θ.w₂ →
      ∀ k : Fin 4, paritySign k * twoLayerLogit W (fun _ => z_2) θ (parityInput k) =
        (v / 2) * (s * jet2 W.σ (2 * u) z_2) := by
    intro hb k
    have hb_val : b₂ = -(s * v / 2) * (W.σ (z_2 + 2 * s * u) + 2 * W.σ z_2 + W.σ (z_2 - 2 * s * u)) := by
      rw [hb]; unfold xorMeanBias
      simp [Fin.sum_univ_four, Fin.sum_univ_two, hmv0, hmv1, hmv2, hmv3]
      simp [θ, xorDiagState]; ring
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> decide
    rcases hk with rfl | rfl | rfl | rfl <;>
      (unfold twoLayerLogit
       simp only [Fin.sum_univ_two]
       first | rw [hmv0.1, hmv0.2] | rw [hmv1.1, hmv1.2] | rw [hmv2.1, hmv2.2] | rw [hmv3.1, hmv3.2]
       simp only [θ, xorDiagState, hb_val, paritySign, parityInput]
       rw [show xorJetSign W z_2 = s from rfl, ← hjet_s]
       norm_num; ring)
  refine ⟨hfrob, hmarg, fun hlt => ?_, fun hge hb => ?_⟩
  · intro qA u' v'
    let b₂' := xorMeanBias W z_2 (xorDiagState W z_2 u' v' 0).W₁ (xorDiagState W z_2 u' v' 0).w₂
    refine ⟨b₂', ?_, rfl⟩
    unfold xorSimultaneousStep; simp only [hlt, ↓reduceIte]
    have hzA : (θ.W₁ *ᵥ parityInput 0) 0 + z_2 = z_2 + 2 * s * u := hmv0.1
    have hzB : (θ.W₁ *ᵥ parityInput 3) 1 + z_2 = z_2 + 2 * s * u := hmv3.2
    have hw0 : θ.w₂ 0 = s * v := rfl
    have hw1 : θ.w₂ 1 = s * v := rfl
    have hW_eq : (Matrix.of fun j l : Fin 2 =>
        if j = 0 then θ.W₁ 0 l + η * logisticResidual (θ.w₂ 0 * (W.σ ((θ.W₁ *ᵥ parityInput 0) 0 + z_2) - W.σ z_2)) *
          θ.w₂ 0 * symSecant W.σ W.h ((θ.W₁ *ᵥ parityInput 0) 0 + z_2) * parityInput 0 l
        else θ.W₁ 1 l + η * logisticResidual (θ.w₂ 1 * (W.σ ((θ.W₁ *ᵥ parityInput 3) 1 + z_2) - W.σ z_2)) *
          θ.w₂ 1 * symSecant W.σ W.h ((θ.W₁ *ᵥ parityInput 3) 1 + z_2) * parityInput 3 l) =
        (xorDiagState W z_2 u' v' b₂').W₁ := by
      ext j l; rw [hzA, hzB, hw0, hw1]
      fin_cases j <;> fin_cases l <;> simp [θ, xorDiagState, parityInput, u', qA, s] <;> ring
    have hw_eq : (fun j : Fin 2 =>
        if j = 0 then θ.w₂ 0 + η * logisticResidual (θ.w₂ 0 * (W.σ ((θ.W₁ *ᵥ parityInput 0) 0 + z_2) - W.σ z_2)) *
          (W.σ ((θ.W₁ *ᵥ parityInput 0) 0 + z_2) - W.σ z_2)
        else θ.w₂ 1 + η * logisticResidual (θ.w₂ 1 * (W.σ ((θ.W₁ *ᵥ parityInput 3) 1 + z_2) - W.σ z_2)) *
          (W.σ ((θ.W₁ *ᵥ parityInput 3) 1 + z_2) - W.σ z_2)) =
        (xorDiagState W z_2 u' v' b₂').w₂ := by
      ext j; rw [hzA, hzB, hw0, hw1]
      fin_cases j <;>
        (simp [xorDiagState, v', qA, s]; ring_nf; rw [hs2']; ring)
    exact congr (congr (congrArg TwoLayerFullParam.mk hW_eq) hw_eq) (by dsimp [b₂']; rw [hW_eq, hw_eq]; rfl)
  · intro qM u' v'
    let b₂' := xorMeanBias W z_2 (xorDiagState W z_2 u' v' 0).W₁ (xorDiagState W z_2 u' v' 0).w₂
    refine ⟨b₂', ?_, rfl⟩
    unfold xorSimultaneousStep; simp only [hge, ↓reduceIte]
    have hqk : ∀ k : Fin 4, logisticResidual (paritySign k * twoLayerLogit W (fun _ => z_2) θ (parityInput k)) = qM :=
      fun k => by rw [hmarg hb k]
    have hW_eq : (Matrix.of fun j l : Fin 2 =>
        θ.W₁ j l + ((c_lr * η) / 4) * θ.w₂ j *
          ∑ k : Fin 4, paritySign k * logisticResidual (paritySign k * twoLayerLogit W (fun _ => z_2) θ (parityInput k)) *
            symSecant W.σ W.h ((θ.W₁ *ᵥ parityInput k) j + z_2) * parityInput k l) =
        (xorDiagState W z_2 u' v' b₂').W₁ := by
      ext j l; simp only [Matrix.of_apply]; simp_rw [hqk]
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
      have hl : l = 0 ∨ l = 1 := by fin_cases l <;> decide
      rcases hj with rfl | rfl <;> rcases hl with rfl | rfl <;>
        (simp only [Fin.sum_univ_four]
         first | rw [hmv0.1, hmv1.1, hmv2.1, hmv3.1] | rw [hmv0.2, hmv1.2, hmv2.2, hmv3.2]
         simp only [θ, xorDiagState, paritySign, parityInput, u']
         rw [show xorJetSign W z_2 = s from rfl]
         norm_num; ring)
    have hw_eq : (fun j : Fin 2 =>
        θ.w₂ j + (η / 4) * ∑ k : Fin 4, paritySign k *
          logisticResidual (paritySign k * twoLayerLogit W (fun _ => z_2) θ (parityInput k)) *
          W.σ ((θ.W₁ *ᵥ parityInput k) j + z_2)) =
        (xorDiagState W z_2 u' v' b₂').w₂ := by
      ext j; simp_rw [hqk]
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
      rcases hj with rfl | rfl <;>
        (simp only [Fin.sum_univ_four]
         first | rw [hmv0.1, hmv1.1, hmv2.1, hmv3.1] | rw [hmv0.2, hmv1.2, hmv2.2, hmv3.2]
         simp only [θ, xorDiagState, paritySign, parityInput, v']
         rw [show xorJetSign W z_2 = s from rfl, ← hjet_s]
         norm_num; ring_nf; rw [hs2]; ring)
    exact congr (congr (congrArg TwoLayerFullParam.mk hW_eq) hw_eq) (by dsimp [b₂']; rw [hW_eq, hw_eq]; rfl)

end
end Paper.Library.CoherentFitting.PillarNecessity.XORSimultaneousStep
