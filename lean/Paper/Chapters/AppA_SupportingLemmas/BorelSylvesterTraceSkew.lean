module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.RatchetFlow.ConesAndBregman.BorelSylvesterFoliation
public import Paper.Library.RatchetFlow.ConesAndBregman.BorelTreePushforward
public import Paper.Library.RatchetFlow.ConesAndBregman.TraceStrainSkewSplit
public import Paper.Library.RatchetFlow.ConesAndBregman.RiccatiSuperlinearArrival
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

/-!
# `Paper.Chapters.AppA_SupportingLemmas.BorelSylvesterTraceSkew`

Appendix A Supporting Lemma (`\label{prop:ch10-adm-raychaudhuri}`):
Block-Borel Sylvester Split, Cluster Pushforward, Trace–Strain–Skew Splits,
Finite-Step Riccati Damping, and Superlinear Octave Doubling.
-/

namespace Paper.Chapters.AppA_SupportingLemmas.BorelSylvesterTraceSkew

open Matrix
open scoped BigOperators Matrix
export Paper.Library.RatchetFlow.ConesAndBregman.BorelSylvesterFoliation
  (borelSylvester_universal_tree_pushforward)
export Paper.Library.RatchetFlow.ConesAndBregman.TraceStrainSkewSplit
  (discrete_riccati_multiplicative_arrival discrete_superlinear_unlocking_time)

@[expose] public section
noncomputable section
set_option autoImplicit false

section ADM
section ADM
open Paper.Library.Common.LinearAlgebra
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.RatchetFlow.ConesAndBregman.BorelSylvesterFoliation

/-- **Thm 1**: Exact Borel-Triangular ADM Evolution, Discrete Lie Derivative, & All-Order Shift Gauge Invariance. -/
theorem borelSylvester_triad_exact_evolution {r m : ℕ}
    (H H' : Matrix (Fin m) (Fin r) ℝ)
    (N : Fin r → ℝ) (hN_sum : ∀ i j : Fin r, N i + N j ≠ 0)
    (B : Matrix (Fin r) (Fin r) ℝ) (hB_low : ∀ i j : Fin r, i ≤ j → B i j = 0) :
    let G := Hᵀ * H
    let G' := H'ᵀ * H'
    let D_N := Matrix.diagonal N
    let L := 1 + B
    let A := D_N * L
    let R := H' - H * Aᵀ
    let E := (H * Aᵀ)ᵀ * R + Rᵀ * (H * Aᵀ) + Rᵀ * R
    let K := discreteExtrinsicCurv N B G G'
    discreteLieDeriv B G = B * G + G * Bᵀ + B * G * Bᵀ ∧
    G' - G = discreteLieDeriv B G + (D_N * K + K * D_N) ∧
    Kᵀ = K ∧
    G' = A * G * Aᵀ + E ∧
    ∀ (k : ℕ) (hk : k ≤ r),
      let sub := fun (M : Matrix (Fin r) (Fin r) ℝ) =>
        M.submatrix (Fin.castLE hk) (Fin.castLE hk)
      (sub (L * G * Lᵀ)).det = (sub G).det ∧
      (sub (A * G * Aᵀ)).det = (∏ j : Fin k, N (Fin.castLE hk j) ^ 2) * (sub G).det := by
  intro G G' D_N L A R E K
  have hLie : discreteLieDeriv B G = B * G + G * Bᵀ + B * G * Bᵀ := by
    simp only [discreteLieDeriv, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  have hG_sym : Gᵀ = G := by dsimp [G]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hG'_sym : G'ᵀ = G' := by dsimp [G']; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hLie_sym : (discreteLieDeriv B G)ᵀ = discreteLieDeriv B G := by
    dsimp [discreteLieDeriv]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hG_sym, ← Matrix.mul_assoc]
  refine ⟨hLie, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, D_N, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hKij : N i * K i j + K i j * N j = G' i j - (G i j + discreteLieDeriv B G i j) := by
      rw [show N i * K i j + K i j * N j = K i j * (N i + N j) by ring]
      exact div_mul_cancel₀ _ (hN_sum i j)
    rw [hKij]; ring
  · ext i j
    simp only [Matrix.transpose_apply, K, discreteExtrinsicCurv, Matrix.of_apply, Matrix.add_apply]
    rw [show G' j i = G' i j from by simpa using congrArg (· i j) hG'_sym,
      show G j i = G i j from by simpa using congrArg (· i j) hG_sym,
      show discreteLieDeriv B G j i = discreteLieDeriv B G i j from by
        simpa using congrArg (· i j) hLie_sym,
      add_comm (N j) (N i)]
  · have hH' : H' = H * Aᵀ + R := by dsimp [R]; abel
    calc G' = (H * Aᵀ + R)ᵀ * (H * Aᵀ + R) := by rw [← hH']
      _ = (H * Aᵀ)ᵀ * (H * Aᵀ) + (H * Aᵀ)ᵀ * R + Rᵀ * (H * Aᵀ) + Rᵀ * R := by
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
      _ = A * G * Aᵀ + E := by
        dsimp [G, E]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        abel
  · intro k hk sub
    have hL_low : ∀ i j : Fin r, i < j → L i j = 0 := fun i j hij => by
      simp [L, Matrix.one_apply_ne hij.ne, hB_low i j hij.le]
    have hA_low : ∀ i j : Fin r, i < j → A i j = 0 := fun i j hij => by
      dsimp [A, D_N]; rw [Matrix.diagonal_mul, hL_low i j hij, mul_zero]
    constructor
    · rw [show sub (L * G * Lᵀ) = (L * G * Lᵀ).submatrix (Fin.castLE hk) (Fin.castLE hk) from rfl,
        submatrix_lowerTri_congr_det hk L G hL_low]
      have hLdiag : ∀ j : Fin k, L (Fin.castLE hk j) (Fin.castLE hk j) = 1 := fun j => by
        simp [L, hB_low _ _ le_rfl]
      simp [hLdiag, sub]
    · rw [show sub (A * G * Aᵀ) = (A * G * Aᵀ).submatrix (Fin.castLE hk) (Fin.castLE hk) from rfl,
        submatrix_lowerTri_congr_det hk A G hA_low]
      have hAdiag : ∀ j : Fin k, A (Fin.castLE hk j) (Fin.castLE hk j) = N (Fin.castLE hk j) :=
        fun j => by simp [A, D_N, L, Matrix.diagonal_mul, hB_low _ _ le_rfl]
      simp [hAdiag, sub]


end ADM

section Raychaudhuri
open Paper.Library.RatchetFlow.ConesAndBregman.TraceStrainSkewSplit

/-- **Thm L1**: Exact Discrete Optical Pythagorean & Squared-Trace Sign-Split (arbitrary `r > 0`). -/
theorem velocity_pythagoras_and_sq_trace {r : ℕ} (hr : 0 < r)
    (Θ : Matrix (Fin r) (Fin r) ℝ) :
    frobSq Θ = Θ.trace ^ 2 / (r : ℝ) + frobSq (symShear Θ) + frobSq (skewPart Θ) ∧
    -(Θ * Θ).trace = -(Θ.trace ^ 2 / (r : ℝ)) - frobSq (symShear Θ) + frobSq (skewPart Θ) := by
  have hsh := frobSq_symShear hr Θ
  have hsk := frobSq_skewPart Θ
  constructor <;> linarith


/-- **Thm L5a**: Euler Discrete Riccati Focusing Arrival Time (guarded `hstep`, zero `c * u 0` cap). -/
theorem discrete_riccati_focusing_arrival (u : ℕ → ℝ) (c ε : ℝ)
    (hc : 0 < c) (hε0 : 0 < ε) (hεu : ε < u 0)
    (hstep : ∀ t, ε < u t → u (t + 1) - u t ≤ -(c * u t ^ 2)) :
    ∃ t : ℕ, t ≤ Nat.ceil ((1 / ε - 1 / u 0) / c) ∧ u t ≤ ε := by
  let N : ℕ := Nat.ceil ((1 / ε - 1 / u 0) / c)
  by_contra hnone
  have hgt : ∀ t : ℕ, t ≤ N → ε < u t := fun t ht => lt_of_not_ge fun hle => hnone ⟨t, ht, hle⟩
  have hN_pos : 0 < N :=
    Nat.ceil_pos.mpr (div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hε0 hεu)) hc)
  have hinc : ∀ t : ℕ, t < N → c < 1 / u (t + 1) - 1 / u t := fun t ht => by
    have hut : 0 < u t := lt_trans hε0 (hgt t ht.le)
    have hut1 : 0 < u (t + 1) := lt_trans hε0 (hgt (t + 1) ht)
    have hmul : u (t + 1) ≤ u t * (1 - c * u t) := by linarith [hstep t (hgt t ht.le)]
    have h1cu_pos : 0 < 1 - c * u t := by
      by_contra hle
      have : u t * (1 - c * u t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hut.le (le_of_not_gt hle)
      linarith
    have hinv_le : 1 / (u t * (1 - c * u t)) ≤ 1 / u (t + 1) :=
      one_div_le_one_div_of_le hut1 hmul
    have hid : 1 / (u t * (1 - c * u t)) - 1 / u t = c / (1 - c * u t) := by
      rw [div_sub_div _ _ (mul_ne_zero hut.ne' h1cu_pos.ne') hut.ne',
        div_eq_div_iff (mul_pos (mul_pos hut h1cu_pos) hut).ne' h1cu_pos.ne']
      ring
    have hccu : 0 < c * c * u t := mul_pos (mul_pos hc hc) hut
    have hgap : c < c / (1 - c * u t) := (lt_div_iff₀ h1cu_pos).mpr (by linarith)
    linarith
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN_pos.ne')
    (fun t ht => hinc t (Finset.mem_range.mp ht))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub (fun t => 1 / u t) N] at hsum
  have hN_c : 1 / ε - 1 / u 0 ≤ (N : ℝ) * c := (div_le_iff₀ hc).mp (Nat.le_ceil _)
  have huN_pos : 0 < u N := lt_trans hε0 (hgt N le_rfl)
  have huN_lt : u N < ε := (one_div_lt_one_div hε0 huN_pos).mp (by linarith)
  linarith [hgt N le_rfl]


end Raychaudhuri
end ADM

end
end
end Paper.Chapters.AppA_SupportingLemmas.BorelSylvesterTraceSkew
