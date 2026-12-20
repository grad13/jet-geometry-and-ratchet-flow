module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.ConesAndBregman.FourTensorOrthogonality
public import Paper.Library.RatchetFlow.ConesAndBregman.FourTensorDimensionThresholds
public import Paper.Library.RatchetFlow.ConesAndBregman.CoherentPrivateBlockSplit
public import Mathlib.Tactic

/-!
# `Paper.Chapters.AppA_SupportingLemmas.OrthogonalFourTensorBlockSplit`

Appendix A Supporting Lemma (`\label{prop:ch10-jet-relativity-instruments}`):
`O(n)`-Orthogonal Scalar / Semi-Trace / Trace-Free / Skew Four-Tensor Decomposition,
`n = 2, 3, 4` Dimension Thresholds, Skew Holonomy `4/3`-Wedge Defect, and Five-Way Block Split.
-/

namespace Paper.Chapters.AppA_SupportingLemmas.OrthogonalFourTensorBlockSplit

open Matrix
open scoped BigOperators Matrix
export Paper.Library.RatchetFlow.ConesAndBregman.FourTensorOrthogonality
  (algCurv_pure_scalar_of_n_eq_2 traceFreePart_eq_zero_of_n_eq_3
   traceFreePart_nonzero_witness_n4 holonomy_skewAlternation_eq_four_thirds_wedge)

@[expose] public section
noncomputable section
set_option autoImplicit false

section RicciWeyl
open Paper.Library.RatchetFlow.ConesAndBregman.FourTensorOrthogonality

/-- **Thm 3**: Exact Orthogonal Ricci–Weyl Decomposition & Frobenius Pythagoras (`n ≥ 3`). -/
theorem fourTensor_orthogonal_pythagoras {n : ℕ} (hn : 3 ≤ n) (R : AlgCurvTensor n) :
    (R.val = fun i j k l =>
      (scalarPart R).val i j k l + (semiTracePart R).val i j k l + (traceFreePart R).val i j k l) ∧
    (∀ j l, (singleTrace (traceFreePart R).toSym2Bivector).val j l = 0) ∧
    bivFrobInner (scalarPart R).toSym2Bivector (semiTracePart R).toSym2Bivector = 0 ∧
    bivFrobInner (scalarPart R).toSym2Bivector (traceFreePart R).toSym2Bivector = 0 ∧
    bivFrobInner (semiTracePart R).toSym2Bivector (traceFreePart R).toSym2Bivector = 0 ∧
    bivFrobNormSq R.toSym2Bivector =
      2 * (scalarCurv R.toSym2Bivector) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) +
      4 * matFrobNormSq (tracelessMat (singleTrace R.toSym2Bivector)) / ((n : ℝ) - 2) +
      bivFrobNormSq (traceFreePart R).toSym2Bivector := by
  have hn_pos : 0 < n := by omega
  have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  let s := scalarCurv R.toSym2Bivector
  let Ric₀ := tracelessMat (singleTrace R.toSym2Bivector)
  have hdecomp : R.val = fun i j k l =>
      (scalarPart R).val i j k l + (semiTracePart R).val i j k l + (traceFreePart R).val i j k l := by
    funext i j k l; dsimp [traceFreePart, subCurv]; ring
  have hRicW : ∀ j l, (singleTrace (traceFreePart R).toSym2Bivector).val j l = 0 := by
    intro j l; dsimp [traceFreePart, scalarPart, semiTracePart]
    rw [singleTrace_sub, singleTrace_sub, singleTrace_smul, singleTrace_smul,
      singleTrace_kulkarni_id_right (SymMat.id n),
      singleTrace_kulkarni_id_right Ric₀, matTrace_id, matTrace_tracelessMat hn_pos]
    dsimp [Ric₀, tracelessMat, subSymMat, smulSymMat, scalarCurv]; field_simp; ring
  have hRicI : ∀ j l, (singleTrace (kulkarniNomizu (SymMat.id n) (SymMat.id n)).toSym2Bivector).val j l =
      2 * ((n : ℝ) - 1) * (SymMat.id n).val j l := fun j l => by
    rw [singleTrace_kulkarni_id_right, matTrace_id]; ring
  have hUZ : bivFrobInner (scalarPart R).toSym2Bivector (semiTracePart R).toSym2Bivector = 0 := by
    rw [bivFrobInner_comm]; dsimp [semiTracePart, scalarPart]; rw [bivFrobInner_smul_kulkarni_id_left]
    have htr : matFrobInner (singleTrace (smulCurv (s / (2 * (n : ℝ) * ((n : ℝ) - 1)))
        (kulkarniNomizu (SymMat.id n) (SymMat.id n))).toSym2Bivector) Ric₀ = 0 := by
      dsimp [matFrobInner]; simp_rw [singleTrace_smul, hRicI, mul_assoc, ← Finset.mul_sum]
      rw [show (∑ i, ∑ j, (SymMat.id n).val i j * Ric₀.val i j) = matFrobInner (SymMat.id n) Ric₀ from rfl,
        matFrobInner_id_left, matTrace_tracelessMat hn_pos]; ring
    rw [htr, mul_zero]
  have hUW : bivFrobInner (scalarPart R).toSym2Bivector (traceFreePart R).toSym2Bivector = 0 := by
    dsimp [scalarPart]; rw [bivFrobInner_smul_kulkarni_id_left]; simp [matFrobInner, hRicW]
  have hZW : bivFrobInner (semiTracePart R).toSym2Bivector (traceFreePart R).toSym2Bivector = 0 := by
    dsimp [semiTracePart]; rw [bivFrobInner_smul_kulkarni_id_left]; simp [matFrobInner, hRicW]
  have hnormU : bivFrobNormSq (scalarPart R).toSym2Bivector = 2 * s ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    dsimp [bivFrobNormSq, scalarPart]; rw [bivFrobInner_smul_kulkarni_id_left]
    have hric : matFrobInner (singleTrace (smulCurv (s / (2 * (n : ℝ) * ((n : ℝ) - 1)))
        (kulkarniNomizu (SymMat.id n) (SymMat.id n))).toSym2Bivector) (SymMat.id n) = s := by
      rw [matFrobInner_id_right]; dsimp [matTrace]; simp_rw [singleTrace_smul, hRicI, ← Finset.mul_sum]
      change _ * (2 * ((n : ℝ) - 1) * matTrace (SymMat.id n)) = _; rw [matTrace_id]; field_simp
    rw [hric]; field_simp; ring
  have hnormZ : bivFrobNormSq (semiTracePart R).toSym2Bivector = 4 * matFrobNormSq Ric₀ / ((n : ℝ) - 2) := by
    dsimp [bivFrobNormSq, semiTracePart]; rw [bivFrobInner_smul_kulkarni_id_left]
    have hric : matFrobInner (singleTrace (smulCurv (1 / ((n : ℝ) - 2))
        (kulkarniNomizu Ric₀ (SymMat.id n))).toSym2Bivector) Ric₀ = matFrobNormSq Ric₀ := by
      dsimp [matFrobInner, matFrobNormSq]
      simp_rw [singleTrace_smul, singleTrace_kulkarni_id_right Ric₀]; rw [matTrace_tracelessMat hn_pos]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp; ring
    rw [hric]; field_simp
  have hsplit : R = addCurv (addCurv (scalarPart R) (semiTracePart R)) (traceFreePart R) := by
    ext i j k l; dsimp [addCurv, traceFreePart, subCurv]; ring
  refine ⟨hdecomp, hRicW, hUZ, hUW, hZW, ?_⟩
  conv_lhs => rw [hsplit]
  rw [bivFrobNormSq_add, bivFrobInner_add_left, hUW, hZW, zero_add, bivFrobNormSq_add, hUZ, hnormU, hnormZ]; ring


end RicciWeyl

section FiveWaySplit
open Paper.Library.RatchetFlow.ConesAndBregman.CoherentPrivateBlockSplit

/-- **Thm 8 (`Section 3` upgraded)**: Genuine 5-Way Orthogonal Decomposition Inside `SymMat (r + p)` (`r, p ≥ 1`). -/
theorem blockSymMat_five_way_orthogonal_pythagoras {r p : ℕ} (hr : 0 < r) (hp : 0 < p)
    (Mcc : SymMat r) (Mpp : SymMat p) (Mcp : Fin p → Fin r → ℝ) :
    let M := blockSymMat Mcc Mpp Mcp
    let totTr := matTrace Mcc + matTrace Mpp
    (∀ i j, M.val i j = (blockScalar Mcc Mpp).val i j + (blockGap Mcc Mpp).val i j +
      (blockHier Mcc (p := p)).val i j + (blockMix Mcp).val i j + (blockPriv0 (r := r) Mpp).val i j) ∧
    matFrobNormSq M = totTr ^ 2 / ((r : ℝ) + p) +
      ((p : ℝ) * matTrace Mcc - (r : ℝ) * matTrace Mpp) ^ 2 / ((r : ℝ) * p * ((r : ℝ) + p)) +
      matFrobNormSq (tracelessMat Mcc) + 2 * (∑ a : Fin p, ∑ b : Fin r, Mcp a b ^ 2) +
      matFrobNormSq (tracelessMat Mpp) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hrp0 : (r : ℝ) + (p : ℝ) ≠ 0 := by positivity
  constructor
  · intro i j
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    all_goals
      dsimp [blockSymMat, blockScalar, blockGap, blockHier, blockMix, blockPriv0, blockMat,
        smulSymMat, tracelessMat, subSymMat, zeroSymMat]
      simp only [Fin.addCases_left, Fin.addCases_right]
    · field_simp; ring
    · simp
    · simp
    · field_simp; ring
  · rw [show matFrobNormSq (blockSymMat Mcc Mpp Mcp) =
        matFrobInner (blockSymMat Mcc Mpp Mcp) (blockSymMat Mcc Mpp Mcp) from rfl, matFrobInner_blockSymMat]
    have hMcp : (∑ a : Fin p, ∑ b : Fin r, Mcp a b * Mcp a b) = ∑ a : Fin p, ∑ b : Fin r, Mcp a b ^ 2 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (sq _).symm
    change matFrobNormSq Mcc + 2 * (∑ a : Fin p, ∑ b : Fin r, Mcp a b * Mcp a b) + matFrobNormSq Mpp = _
    rw [hMcp, matFrobNormSq_decomp hr Mcc, matFrobNormSq_decomp hp Mpp]; field_simp; ring


end FiveWaySplit

end
end
end Paper.Chapters.AppA_SupportingLemmas.OrthogonalFourTensorBlockSplit
