module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicLaplacian.Plancherel.DataShellResolution
public import Paper.Library.HarmonicLaplacian.Plancherel.DualBandCells
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch06_DualPlancherel.LittlewoodPaleyFrame

Chapter 6 proofs of the Two-Sided Littlewood–Paley Frame Equivalence (`two_sided_littlewood_paley_frame`), tight Kron-shell isometry, and sharpness witness.
-/

namespace Paper.Chapters.Ch06_DualPlancherel.LittlewoodPaleyFrame
open Paper.Definition.TrainingAxioms.T1_DataLaplacian

open Matrix Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicLaplacian.Plancherel.DataShellResolution
open Paper.Library.HarmonicLaplacian.Plancherel.DualBandCells
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 1.3 (Two-Sided Littlewood–Paley Tight-Frame Equivalence on Kron Shells)**.
If the Laplacian `L_U` satisfies the two-sided spectral bracket `[lam_lo, lam_hi]`
(`0 < lam_lo ≤ lam_hi`) on data shell `range(Q_lift Q_mat r)`, then on every joint dual cell
`(s, r)` the cell energy `dualCellEnergy` is two-sided equivalent to the cell Dirichlet energy
`dirichletEnergy`, and equals `lam_lo⁻¹ * dirichletEnergy` identically on tight single-eigenvalue
Kron shells (`lam_lo = lam_hi`). -/
theorem two_sided_littlewood_paley_frame {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (L_U : Matrix (Fin N) (Fin N) ℝ)
    (s : Fin (K + 1)) (r : Fin (R + 1))
    {lam_lo lam_hi : ℝ} (hlo : 0 < lam_lo) (hle : lam_lo ≤ lam_hi)
    (hbracket : ∀ h : Fin N → E,
      lam_lo * l2NormSq p (Q_lift Q_mat r h) ≤ dirichletEnergy p L_U (Q_lift Q_mat r h) ∧
      dirichletEnergy p L_U (Q_lift Q_mat r h) ≤ lam_hi * l2NormSq p (Q_lift Q_mat r h))
    (g : Fin N → E) :
    (lam_hi⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat s r g) ≤
        dualCellEnergy p U Q_mat s r g ∧
      dualCellEnergy p U Q_mat s r g ≤
        lam_lo⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat s r g)) ∧
    (lam_lo = lam_hi →
      dualCellEnergy p U Q_mat s r g =
        lam_lo⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat s r g)) := by
  have hhi : 0 < lam_hi := lt_of_lt_of_le hlo hle
  have hbr := hbracket (fun j => bandProj U s (g j))
  rw [← dualBandCell_eq_qLift_bandProj] at hbr
  change lam_lo * dualCellEnergy p U Q_mat s r g ≤
      dirichletEnergy p L_U (dualBandCell U Q_mat s r g) ∧
    dirichletEnergy p L_U (dualBandCell U Q_mat s r g) ≤
      lam_hi * dualCellEnergy p U Q_mat s r g at hbr
  have hlower : lam_hi⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat s r g) ≤
      dualCellEnergy p U Q_mat s r g := by
    have hmul := mul_le_mul_of_nonneg_left hbr.2 (inv_nonneg.mpr hhi.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hhi.ne', one_mul] at hmul
  have hupper : dualCellEnergy p U Q_mat s r g ≤
      lam_lo⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat s r g) := by
    have hmul := mul_le_mul_of_nonneg_left hbr.1 (inv_nonneg.mpr hlo.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hlo.ne', one_mul] at hmul
  refine ⟨⟨hlower, hupper⟩, fun heq => ?_⟩
  subst heq
  exact le_antisymm hupper hlower

/-- Tight Kron-shell isometric corollary (`lam_lo = lam_hi`). -/
lemma tight_kron_shell_isometry {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (L_U : Matrix (Fin N) (Fin N) ℝ)
    (s : Fin (K + 1)) (r : Fin (R + 1))
    {lam : ℝ} (hlam : 0 < lam)
    (hbracket : ∀ h : Fin N → E,
      lam * l2NormSq p (Q_lift Q_mat r h) ≤ dirichletEnergy p L_U (Q_lift Q_mat r h) ∧
      dirichletEnergy p L_U (Q_lift Q_mat r h) ≤ lam * l2NormSq p (Q_lift Q_mat r h))
    (g : Fin N → E) :
    dualCellEnergy p U Q_mat s r g =
      lam⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat s r g) :=
  (two_sided_littlewood_paley_frame p U Q_mat L_U s r hlam le_rfl hbracket g).2 rfl

/-- **Sharpness Witness for Theorem 1.3 (`littlewood_paley_frame_sharpness_witness`)**.
For any `0 < lam_lo ≤ lam_hi`, constructs a concrete 2-mode probability space (`Fin 2`,
uniform weights `p_i = 1/2`), data shell `Q_mat`, diagonal Laplacian `L_U = diag(lam_lo, lam_hi)`
satisfying the exact two-sided spectral bracket `[lam_lo, lam_hi]`, and two nonzero eigenmodes
`g_lo, g_hi : Fin 2 → ℝ` attaining BOTH the upper bound `lam_lo⁻¹ * Dir` and the lower bound
`lam_hi⁻¹ * Dir` with exact equality. -/
theorem littlewood_paley_frame_sharpness_witness {lam_lo lam_hi : ℝ}
    (hlo : 0 < lam_lo) (hle : lam_lo ≤ lam_hi) :
    ∃ (p : Fin 2 → ℝ) (U : Fin 1 → Submodule ℝ ℝ)
      (_ : ∀ k : Fin 1, (U k).HasOrthogonalProjection)
      (Q_mat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (L_U : Matrix (Fin 2) (Fin 2) ℝ)
      (g_lo g_hi : Fin 2 → ℝ),
      (∀ i : Fin 2, 0 ≤ p i) ∧
      (∑ i : Fin 2, p i = 1) ∧
      (∑ r : Fin 1, Q_mat r = 1) ∧
      (∀ h : Fin 2 → ℝ,
        lam_lo * l2NormSq p (Q_lift Q_mat 0 h) ≤ dirichletEnergy p L_U (Q_lift Q_mat 0 h) ∧
        dirichletEnergy p L_U (Q_lift Q_mat 0 h) ≤ lam_hi * l2NormSq p (Q_lift Q_mat 0 h)) ∧
      0 < dualCellEnergy p U Q_mat 0 0 g_hi ∧
      0 < dualCellEnergy p U Q_mat 0 0 g_lo ∧
      dualCellEnergy p U Q_mat 0 0 g_hi =
        lam_hi⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat 0 0 g_hi) ∧
      dualCellEnergy p U Q_mat 0 0 g_lo =
        lam_lo⁻¹ * dirichletEnergy p L_U (dualBandCell U Q_mat 0 0 g_lo) := by
  let p : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)
  let U : Fin 1 → Submodule ℝ ℝ := fun _ => ⊤
  let hproj : ∀ k : Fin 1, (U k).HasOrthogonalProjection := fun _ => inferInstance
  let Q_mat : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
  let L_U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![lam_lo, lam_hi]
  let g_lo : Fin 2 → ℝ := ![1, 0]
  let g_hi : Fin 2 → ℝ := ![0, 1]
  refine ⟨p, U, hproj, Q_mat, L_U, g_lo, g_hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; norm_num [p]
  · simp [p]
  · simp [Q_mat]
  · intro h
    have hql : ∀ i : Fin 2, Q_lift Q_mat 0 h i = h i := by
      intro i
      simp [Q_lift, Q_mat, Matrix.one_apply]
    have hnorm : l2NormSq p (Q_lift Q_mat 0 h) = (1 / 2 : ℝ) * (h 0 ^ 2 + h 1 ^ 2) := by
      simp [l2NormSq, p, hql, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      ring
    have hdir : dirichletEnergy p L_U (Q_lift Q_mat 0 h) =
        (1 / 2 : ℝ) * (lam_lo * h 0 ^ 2 + lam_hi * h 1 ^ 2) := by
      simp [dirichletEnergy, p, L_U, hql, Fin.sum_univ_two, Matrix.diagonal_apply]
      ring
    rw [hnorm, hdir]
    have h0sq : 0 ≤ h 0 ^ 2 := sq_nonneg (h 0)
    have h1sq : 0 ≤ h 1 ^ 2 := sq_nonneg (h 1)
    constructor <;> nlinarith
  · have hcell : ∀ i : Fin 2, dualBandCell U Q_mat 0 0 g_hi i = g_hi i := by
      intro i
      have hql : Q_lift Q_mat 0 g_hi i = g_hi i := by
        simp [Q_lift, Q_mat, Matrix.one_apply]
      unfold dualBandCell bandProj
      simp only [Fin.cases_zero, hql]
      exact starProjection_eq_self_of_mem (U 0) trivial
    simp [dualCellEnergy, l2NormSq, p, hcell, g_hi, Fin.sum_univ_two]
  · have hcell : ∀ i : Fin 2, dualBandCell U Q_mat 0 0 g_lo i = g_lo i := by
      intro i
      have hql : Q_lift Q_mat 0 g_lo i = g_lo i := by
        simp [Q_lift, Q_mat, Matrix.one_apply]
      unfold dualBandCell bandProj
      simp only [Fin.cases_zero, hql]
      exact starProjection_eq_self_of_mem (U 0) trivial
    simp [dualCellEnergy, l2NormSq, p, hcell, g_lo, Fin.sum_univ_two]
  · have hhi : 0 < lam_hi := lt_of_lt_of_le hlo hle
    have hcell : ∀ i : Fin 2, dualBandCell U Q_mat 0 0 g_hi i = g_hi i := by
      intro i
      have hql : Q_lift Q_mat 0 g_hi i = g_hi i := by
        simp [Q_lift, Q_mat, Matrix.one_apply]
      unfold dualBandCell bandProj
      simp only [Fin.cases_zero, hql]
      exact starProjection_eq_self_of_mem (U 0) trivial
    have henergy : dualCellEnergy p U Q_mat 0 0 g_hi = 1 / 2 := by
      simp [dualCellEnergy, l2NormSq, p, hcell, g_hi, Fin.sum_univ_two]
    have hdir : dirichletEnergy p L_U (dualBandCell U Q_mat 0 0 g_hi) = (1 / 2 : ℝ) * lam_hi := by
      simp [dirichletEnergy, p, L_U, hcell, g_hi, Fin.sum_univ_two, Matrix.diagonal_apply]
    rw [henergy, hdir]
    field_simp [hhi.ne']
  · have hcell : ∀ i : Fin 2, dualBandCell U Q_mat 0 0 g_lo i = g_lo i := by
      intro i
      have hql : Q_lift Q_mat 0 g_lo i = g_lo i := by
        simp [Q_lift, Q_mat, Matrix.one_apply]
      unfold dualBandCell bandProj
      simp only [Fin.cases_zero, hql]
      exact starProjection_eq_self_of_mem (U 0) trivial
    have henergy : dualCellEnergy p U Q_mat 0 0 g_lo = 1 / 2 := by
      simp [dualCellEnergy, l2NormSq, p, hcell, g_lo, Fin.sum_univ_two]
    have hdir : dirichletEnergy p L_U (dualBandCell U Q_mat 0 0 g_lo) = (1 / 2 : ℝ) * lam_lo := by
      simp [dirichletEnergy, p, L_U, hcell, g_lo, Fin.sum_univ_two, Matrix.diagonal_apply]
    rw [henergy, hdir]
    field_simp [hlo.ne']

end
end
end Paper.Chapters.Ch06_DualPlancherel.LittlewoodPaleyFrame
