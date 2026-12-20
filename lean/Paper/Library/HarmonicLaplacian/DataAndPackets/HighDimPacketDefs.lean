module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Paper.Library.HarmonicLaplacian.DataAndPackets.HighDimPacketDefs

High-dimensional wavelet packet primitives: `depth2ReluPyramid`, Boolean parity obstruction lemmas, `layer1HatSum`, and finite-step window-entry lemmas.
-/

namespace Paper.Library.HarmonicLaplacian.DataAndPackets.HighDimPacketDefs

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open scoped BigOperators InnerProductSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Depth-2 `ReLU` composition of `m` Layer-1 compactly supported hat wavelets with threshold
`(m - 1) * δ + τ`: `relu ((∑ j, reluHatWavelet δ (u j)) - ((m - 1) * δ + τ))`. -/
def depth2ReluPyramid {m : ℕ} (δ τ : ℝ) (u : Fin m → ℝ) : ℝ :=
  relu ((∑ j : Fin m, reluHatWavelet δ (u j)) - (((m : ℝ) - 1) * δ + τ))

/-- Euclidean inner product, squared Euclidean norm, `Bool ↦ ±1` sign, and `d`-D parity. -/
def euclidDot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ k : Fin d, u k * v k
def euclidNormSq {d : ℕ} (u : Fin d → ℝ) : ℝ := ∑ k : Fin d, (u k) ^ 2
def sgnBool (b : Bool) : ℝ := if b then 1 else -1
def boolParity {d : ℕ} (x : Fin d → Bool) : ℝ := ∏ a : Fin d, sgnBool (x a)

lemma normSq_orthonormal_sum {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {d : ℕ} {w : Fin d → X}
    (horth : ∀ a b : Fin d, inner ℝ (w a) (w b) = if a = b then 1 else 0) (s : Fin d → ℝ) :
    ‖∑ a : Fin d, s a • w a‖ ^ 2 = ∑ a : Fin d, (s a) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum, Finset.sum_eq_single a]
  · rw [inner_smul_left, inner_smul_right, horth a a]; simp; ring
  · intro b _ hba; rw [inner_smul_left, inner_smul_right]; simp [horth a b, hba.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

lemma boolParity_sq {d : ℕ} (x : Fin d → Bool) : (boolParity x) ^ 2 = 1 := by
  rw [sq]; unfold boolParity; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun a _ => by cases x a <;> norm_num [sgnBool]

def flipAt {d : ℕ} (b : Fin d) : Equiv.Perm (Fin d → Bool) where
  toFun x i := if i = b then !(x i) else x i
  invFun x i := if i = b then !(x i) else x i
  left_inv x := by ext i; by_cases hi : i = b <;> simp [hi]
  right_inv x := by ext i; by_cases hi : i = b <;> simp [hi]

lemma boolParity_flipAt {d : ℕ} (b : Fin d) (x : Fin d → Bool) :
    boolParity (flipAt b x) = -boolParity x := by
  unfold boolParity
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
  have hhead : sgnBool (flipAt b x b) = -sgnBool (x b) := by
    change sgnBool (if b = b then !(x b) else x b) = -sgnBool (x b)
    simp only [↓reduceIte]; cases x b <;> norm_num [sgnBool]
  have htail : ∏ i ∈ Finset.univ.erase b, sgnBool (flipAt b x i) =
      ∏ i ∈ Finset.univ.erase b, sgnBool (x i) :=
    Finset.prod_congr rfl fun i hi => by
      change sgnBool (if i = b then !(x i) else x i) = sgnBool (x i)
      simp [(Finset.mem_erase.mp hi).1]
  rw [hhead, htail]; ring

lemma sum_boolParity_mul_coord {d : ℕ} (hd : 2 ≤ d) (a : Fin d) (g : Bool → ℝ) :
    ∑ x : Fin d → Bool, boolParity x * g (x a) = 0 := by
  have hex : ∃ b : Fin d, b ≠ a := by
    by_cases ha : a = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (ha ▸ h); simp at this⟩
    · exact ⟨⟨0, by omega⟩, fun h => ha h.symm⟩
  obtain ⟨b, hba⟩ := hex
  have hcomp := Equiv.sum_comp (flipAt b) (fun x => boolParity x * g (x a))
  have hneg : ∑ x : Fin d → Bool, boolParity (flipAt b x) * g ((flipAt b x) a) =
      -(∑ x : Fin d → Bool, boolParity x * g (x a)) := by
    simp_rw [(show ∀ x : Fin d → Bool,
        boolParity (flipAt b x) * g ((flipAt b x) a) = -(boolParity x * g (x a)) from fun x => by
      have hxa : (flipAt b x) a = x a := by change (if a = b then !(x a) else x a) = x a; simp [hba.symm]
      rw [boolParity_flipAt, hxa, neg_mul]), Finset.sum_neg_distrib]
  linarith

lemma sum_boolParity_mul_additive {d : ℕ} (hd : 2 ≤ d) (C0 : ℝ) (f : Fin d → Bool → ℝ) :
    ∑ x : Fin d → Bool, boolParity x * (C0 + ∑ a : Fin d, f a (x a)) = 0 := by
  have h0 := sum_boolParity_mul_coord hd ⟨0, by omega⟩ (fun _ => C0)
  simp_rw [(show ∀ x : Fin d → Bool, boolParity x * (C0 + ∑ a : Fin d, f a (x a)) =
      boolParity x * C0 + ∑ a : Fin d, boolParity x * f a (x a) from fun x => by rw [mul_add, Finset.mul_sum]),
    Finset.sum_add_distrib, h0, zero_add]
  rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun a _ => sum_boolParity_mul_coord hd a (f a)

/-- Layer-1 aggregate of `m` compactly supported hat wavelets `∑ j, reluHatWavelet δ (u j)`. -/
def layer1HatSum {m : ℕ} (δ : ℝ) (u : Fin m → ℝ) : ℝ := ∑ j : Fin m, reluHatWavelet δ (u j)

lemma exists_first_crossing {P : ℕ → Prop} {T : ℕ}
    (h0 : ¬ P 0) (hex : ∃ t ≤ T, P t) : ∃ t < T, ¬ P t ∧ P (t + 1) := by
  induction T with
  | zero => obtain ⟨t, ht0, hpt⟩ := hex; exact absurd ((Nat.le_zero.mp ht0) ▸ hpt) h0
  | succ T ih =>
    obtain ⟨t, ht, hpt⟩ := hex
    by_cases hexT : ∃ s ≤ T, P s
    · obtain ⟨s, hs, hns, hps⟩ := ih hexT; exact ⟨s, Nat.lt_succ_of_lt hs, hns, hps⟩
    · exact ⟨T, Nat.lt_succ_self T, fun h => hexT ⟨T, le_rfl, h⟩,
        (by by_contra hne; exact hexT ⟨t, Nat.lt_succ_iff.mp (lt_of_le_of_ne ht hne), hpt⟩ : t = T + 1) ▸ hpt⟩

lemma finite_step_window_entry (b : ℕ → ℝ) {m : ℕ} {δ r η Δ v2 : ℝ}
    (hb0 : b 0 < ((m : ℝ) - 1) * δ) (hη : 0 < η) (hΔ : 0 < Δ) (hv2 : η * v2 < δ - (m : ℝ) * r)
    (hstep : ∀ t, b t < ((m : ℝ) - 1) * δ → b t + η * Δ ≤ b (t + 1) ∧ b (t + 1) ≤ b t + η * v2) :
    ∃ t ≤ Nat.ceil ((((m : ℝ) - 1) * δ - b 0) / (η * Δ)) + 1,
      ((m : ℝ) - 1) * δ ≤ b t ∧ b t < (m : ℝ) * δ - (m : ℝ) * r := by
  set lo : ℝ := ((m : ℝ) - 1) * δ
  set T : ℕ := Nat.ceil ((lo - b 0) / (η * Δ)) + 1
  have hreach : ∃ t ≤ T, lo ≤ b t := by
    by_contra hno; push Not at hno
    have hlin : ∀ t ≤ T, b 0 + (t : ℝ) * (η * Δ) ≤ b t := fun t ht => by
      induction t with
      | zero => simp
      | succ t ih =>
        have htT := Nat.le_of_succ_le ht
        rw [show b 0 + ((t + 1 : ℕ) : ℝ) * (η * Δ) = (b 0 + (t : ℝ) * (η * Δ)) + η * Δ by push_cast; ring]
        linarith [(hstep t (hno t htT)).1, ih htT]
    have hceil : (lo - b 0) / (η * Δ) < (T : ℝ) := by
      have hle := Nat.le_ceil ((lo - b 0) / (η * Δ))
      have hTcast : (T : ℝ) = (Nat.ceil ((lo - b 0) / (η * Δ)) : ℝ) + 1 := by simp [T]
      linarith
    have hgap : lo - b 0 < (T : ℝ) * (η * Δ) := (div_lt_iff₀ (mul_pos hη hΔ)).mp hceil
    linarith [hlin T le_rfl, hno T le_rfl]
  obtain ⟨t, htT, hbt_lt, hbt1_ge⟩ := exists_first_crossing (P := fun s => lo ≤ b s) (not_le.mpr hb0) hreach
  exact ⟨t + 1, htT, hbt1_ge, by
    have := (hstep t (not_le.mp hbt_lt)).2
    have hhi : lo + (δ - (m : ℝ) * r) = (m : ℝ) * δ - (m : ℝ) * r := by dsimp [lo]; ring
    linarith⟩

end
end
end Paper.Library.HarmonicLaplacian.DataAndPackets.HighDimPacketDefs
