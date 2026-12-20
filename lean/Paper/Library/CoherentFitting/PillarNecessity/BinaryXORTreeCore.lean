module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.HarmonicLaplacian.DataAndPackets.HighDimPacketDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# `Paper.Library.CoherentFitting.PillarNecessity.BinaryXORTreeCore`

Pure library primitives for the complete depth-`L` binary 2-bit XOR tree (`d = 2 ^ L`):
1. `sgnXorBit` (`{false, true} ↦ {+1, -1}`) and recursive `xorBinaryTree` via `Bool.xor`.
2. Linear local table sum `∑ ℓ < L, 2 ^ (L - 1 - ℓ) * 4 = 4 * (2 ^ L - 1)`, leaf-by-leaf
   sequential chain count `2 + 4 * (d - 1) = 4 * d - 2`, and strict exponential gaps below `2 ^ d`
   for `L ≥ 2`.
3. Multiplicative parity factorization `sgnXorBit (xorBinaryTree L x) = ∏ a, sgnXorBit (x a)`.
4. Era-1 coarse-shell self-quenching scalar bound (`B_back * q_C ≤ q_F / 4`).
-/

namespace Paper.Library.CoherentFitting.PillarNecessity.BinaryXORTreeCore

open Paper.Library.HarmonicLaplacian.DataAndPackets.HighDimPacketDefs (sgnBool)
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Standard `{false, true} ↦ {+1, -1}` parity bit sign (`sgnXorBit b = -sgnBool b`). -/
def sgnXorBit (b : Bool) : ℝ := if b then -1 else 1

lemma sgnXorBit_eq_neg_sgnBool (b : Bool) : sgnXorBit b = -sgnBool b := by
  cases b <;> norm_num [sgnXorBit, sgnBool]

lemma sgnXorBit_xor (a b : Bool) : sgnXorBit (Bool.xor a b) = sgnXorBit a * sgnXorBit b := by
  cases a <;> cases b <;> norm_num [sgnXorBit, Bool.xor]

/-- Depth-`L` (`d = 2 ^ L`) complete binary 2-bit XOR tree: leaves pass bits through and
each internal node applies 2-bit XOR (`Bool.xor`) to its left and right half-subtrees. -/
def xorBinaryTree : (L : ℕ) → (Fin (2 ^ L) → Bool) → Bool
  | 0, x => x ⟨0, by simp⟩
  | L + 1, x =>
    Bool.xor
      (xorBinaryTree L (fun i => x ⟨i.val, by rw [pow_succ]; omega⟩))
      (xorBinaryTree L (fun i => x ⟨2 ^ L + i.val, by rw [pow_succ]; omega⟩))

/-- Sum of local 2-bit node descriptor table sizes across levels `ℓ = 0, …, L - 1`:
`∑ ℓ < L, 2 ^ (L - 1 - ℓ) * 4 = 4 * (2 ^ L - 1)`. -/
theorem xorBinaryTree_linear_table_sum (L : ℕ) :
    ∑ ℓ ∈ Finset.range L, 2 ^ (L - 1 - ℓ) * 4 = 4 * (2 ^ L - 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ k ∈ Finset.range L, 2 ^ (L + 1 - 1 - (k + 1)) * 4 =
        ∑ k ∈ Finset.range L, 2 ^ (L - 1 - k) * 4 :=
      Finset.sum_congr rfl fun k _ => by
        rw [show L + 1 - 1 - (k + 1) = L - 1 - k by omega]
    rw [hshift, ih, show L + 1 - 1 - 0 = L by omega, pow_succ]
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by omega)
    omega

private lemma four_mul_two_pow_sub_two_lt {L : ℕ} (hL : 2 ≤ L) :
    4 * 2 ^ L - 2 < 2 ^ (2 ^ L) := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases hL1 : L = 1
    · subst hL1; decide
    · have hL2 : 2 ≤ L := by omega
      have hih := ih hL2
      have h4 : 4 ≤ 2 ^ L :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL2
      have hpow_ge : 16 ≤ 2 ^ (2 ^ L) :=
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (2 ^ L) := Nat.pow_le_pow_right (by omega) h4
      have hsq : 2 ^ (2 ^ (L + 1)) = 2 ^ (2 ^ L) * 2 ^ (2 ^ L) := by
        rw [← pow_add, show 2 ^ L + 2 ^ L = 2 ^ (L + 1) by rw [pow_succ]; omega]
      have hstep : 4 * 2 ^ (L + 1) - 2 ≤ 3 * (4 * 2 ^ L - 2) := by
        have : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; omega
        omega
      rw [hsq]; nlinarith

/-- Strict exponential gap between the linear local table sum and the flat truth-table
product `2 ^ (2 ^ L)` for all `L ≥ 2`. -/
theorem xorBinaryTree_table_sum_lt_flat {L : ℕ} (hL : 2 ≤ L) :
    4 * (2 ^ L - 1) < 2 ^ (2 ^ L) := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by omega)
  have := four_mul_two_pow_sub_two_lt hL; omega

/-- Leaf-by-leaf sequential chain count `M_hier^chain = 2 + 4 * (d - 1) = 4 * d - 2` for
`d = 2 ^ L` (`L ≥ 1`), strictly below the flat product `2 ^ d` whenever `L ≥ 2`. -/
theorem xorBinaryTree_chain_table_sum {L : ℕ} (hL : 1 ≤ L) :
    let d := 2 ^ L
    2 + ∑ _ℓ ∈ Finset.range (d - 1), 4 = 4 * d - 2 ∧
    2 + 4 * (d - 1) = 4 * d - 2 ∧
    (2 ≤ L → 4 * d - 2 < 2 ^ d) := by
  intro d
  have hd_ge2 : 2 ≤ d :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  exact ⟨by simp [Finset.sum_const, mul_comm]; omega, by omega,
    fun hL2 => four_mul_two_pow_sub_two_lt hL2⟩

/-- Multiplicative parity factorization of `xorBinaryTree` under `sgnXorBit`. -/
lemma sgnXorBit_xorBinaryTree (L : ℕ) (x : Fin (2 ^ L) → Bool) :
    sgnXorBit (xorBinaryTree L x) = ∏ a : Fin (2 ^ L), sgnXorBit (x a) := by
  induction L with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin (2 ^ 0))) = {⟨0, by simp⟩} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      exact Nat.lt_one_iff.mp i.isLt
    rw [huniv, Finset.prod_singleton]; rfl
  | succ L ih =>
    simp only [xorBinaryTree, sgnXorBit_xor, ih]
    have hcard : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [pow_succ]; omega
    let e : Fin (2 ^ L) ⊕ Fin (2 ^ L) ≃ Fin (2 ^ (L + 1)) :=
      finSumFinEquiv.trans (finCongr hcard.symm)
    rw [← Equiv.prod_comp e (fun a => sgnXorBit (x a)), Fintype.prod_sum_type]
    congr 1

/-- **Era-1 Coarse-Shell Self-Quenching**: once the coarse margin satisfies
`log (4 * (C - 1) * max 1 B_back / q_F) ≤ γ_C`, coarse leakage `(C - 1) * exp (-γ_C)` and
backflow `B_back * q_C` are both bounded by `q_F / 4`, leaving net fine residual
`q_F - B_back * q_C ≥ (3 / 4) * q_F > 0`. -/
lemma era1_coarse_shell_self_quenching {C : ℕ} {q_F q_C B_back γ_C : ℝ}
    (hC : 1 ≤ C) (hqF : 0 < q_F) (hB : 0 ≤ B_back)
    (hqC : q_C ≤ ((C : ℝ) - 1) * Real.exp (-γ_C))
    (hγ_C : Real.log (4 * ((C : ℝ) - 1) * max 1 B_back / q_F) ≤ γ_C) :
    ((C : ℝ) - 1) * Real.exp (-γ_C) ≤ q_F / 4 ∧
    B_back * q_C ≤ q_F / 4 ∧
    (3 / 4 : ℝ) * q_F ≤ q_F - B_back * q_C ∧
    0 < (3 / 4 : ℝ) * q_F := by
  have hprod : ((C : ℝ) - 1) * max 1 B_back * Real.exp (-γ_C) ≤ q_F / 4 := by
    by_cases hC1 : C = 1
    · subst hC1; norm_num; linarith
    · have hCm1 : (0 : ℝ) < (C : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (by omega : 2 ≤ C)
        linarith
      have hM_pos : (0 : ℝ) < max 1 B_back := lt_of_lt_of_le one_pos (le_max_left 1 B_back)
      have hA_pos : 0 < 4 * ((C : ℝ) - 1) * max 1 B_back / q_F := by positivity
      have hA_le : 4 * ((C : ℝ) - 1) * max 1 B_back / q_F ≤ Real.exp γ_C := by
        simpa only [Real.exp_log hA_pos] using Real.exp_le_exp.mpr hγ_C
      have hmul1 : (4 * ((C : ℝ) - 1) * max 1 B_back / q_F) * Real.exp (-γ_C) ≤ 1 := by
        calc (4 * ((C : ℝ) - 1) * max 1 B_back / q_F) * Real.exp (-γ_C)
            ≤ Real.exp γ_C * Real.exp (-γ_C) := mul_le_mul_of_nonneg_right hA_le (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hmul2 := mul_le_mul_of_nonneg_right hmul1 (show (0 : ℝ) ≤ q_F / 4 by linarith)
      have hsimp : (4 * ((C : ℝ) - 1) * max 1 B_back / q_F) * Real.exp (-γ_C) * (q_F / 4) =
          ((C : ℝ) - 1) * max 1 B_back * Real.exp (-γ_C) := by field_simp [hqF.ne']
      linarith
  have hCm1_nn : (0 : ℝ) ≤ (C : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    linarith
  have hterm : ((C : ℝ) - 1) * Real.exp (-γ_C) ≤ q_F / 4 := by
    have : ((C : ℝ) - 1) * Real.exp (-γ_C) ≤ ((C : ℝ) - 1) * max 1 B_back * Real.exp (-γ_C) := by
      have h1 : ((C : ℝ) - 1) * 1 ≤ ((C : ℝ) - 1) * max 1 B_back :=
        mul_le_mul_of_nonneg_left (le_max_left 1 B_back) hCm1_nn
      nlinarith [Real.exp_pos (-γ_C)]
    linarith
  have hback : B_back * q_C ≤ q_F / 4 := by
    calc B_back * q_C
        ≤ B_back * (((C : ℝ) - 1) * Real.exp (-γ_C)) := mul_le_mul_of_nonneg_left hqC hB
      _ ≤ max 1 B_back * (((C : ℝ) - 1) * Real.exp (-γ_C)) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 B_back) (mul_nonneg hCm1_nn (Real.exp_pos _).le)
      _ = ((C : ℝ) - 1) * max 1 B_back * Real.exp (-γ_C) := by ring
      _ ≤ q_F / 4 := hprod
  exact ⟨hterm, hback, by linarith, by linarith⟩

end
end
end Paper.Library.CoherentFitting.PillarNecessity.BinaryXORTreeCore
