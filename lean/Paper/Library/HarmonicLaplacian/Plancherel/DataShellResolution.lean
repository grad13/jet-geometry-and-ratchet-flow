module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Definition.TrainingAxioms.T1_DataLaplacian
import Mathlib.Tactic

/-!
# Paper.Library.HarmonicLaplacian.Plancherel.DataShellResolution

Weighted finite-space `L²(p; E)` inner product, orthogonal data-frequency shell resolutions `IsDataShellResolution`, and componentwise scalar projector lift `Q_lift`.
-/

namespace Paper.Library.HarmonicLaplacian.Plancherel.DataShellResolution

open Matrix Paper.Definition.ModelAxioms.M1_RedundantJetFiber Paper.Definition.TrainingAxioms.T1_DataLaplacian
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

lemma l2Inner_self_eq_l2NormSq {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ) (g : Fin N → E) :
    l2Inner p g g = l2NormSq p g := by
  unfold l2Inner l2NormSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_self_eq_norm_sq]

lemma l2NormSq_nonneg {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (g : Fin N → E) :
    0 ≤ l2NormSq p g := by
  unfold l2NormSq
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg ‖g i‖)

lemma l2Inner_comm {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ) (f g : Fin N → E) :
    l2Inner p f g = l2Inner p g f := by
  unfold l2Inner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]

lemma l2Inner_sum_left {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (s : Finset ι) (p : Fin N → ℝ) (f : ι → Fin N → E) (g : Fin N → E) :
    l2Inner p (fun i => ∑ a ∈ s, f a i) g = ∑ a ∈ s, l2Inner p (f a) g := by
  unfold l2Inner
  simp_rw [sum_inner, Finset.mul_sum]
  exact Finset.sum_comm

lemma l2Inner_sum_right {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (s : Finset ι) (p : Fin N → ℝ) (f : Fin N → E) (g : ι → Fin N → E) :
    l2Inner p f (fun i => ∑ b ∈ s, g b i) = ∑ b ∈ s, l2Inner p f (g b) := by
  unfold l2Inner
  simp_rw [inner_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- Parseval identity along any orthogonal data-shell resolution `IsDataShellResolution`. -/
lemma isDataShellResolution_parseval {N R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : Fin N → ℝ} {Q : Fin (R + 1) → (Fin N → E) → (Fin N → E)}
    (hQ : IsDataShellResolution p Q) (g : Fin N → E) :
    l2NormSq p g = ∑ r : Fin (R + 1), l2NormSq p (Q r g) := by
  rw [← l2Inner_self_eq_l2NormSq]
  have hg : g = fun i => ∑ r : Fin (R + 1), Q r g i := funext (fun i => (hQ.complete g i).symm)
  conv_lhs => rw [hg]
  rw [l2Inner_sum_left]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [l2Inner_sum_right, Finset.sum_eq_single r]
  · exact l2Inner_self_eq_l2NormSq p (Q r g)
  · intro r' _ hne
    exact hQ.orthogonal r r' hne.symm g g
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- Scalar `p`-orthogonal data-shell projector matrices `Q_mat` satisfying `∑ r, Q_mat r = 1`
and `(Q_mat r)ᵀ * diag(p) * (Q_mat r') = 0` (`r ≠ r'`) automatically induce an
`IsDataShellResolution` on `Fin N → E` via `Q_lift`. -/
lemma qLift_isDataShellResolution {N R : ℕ} (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ) (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hQ_sum : ∑ r : Fin (R + 1), Q_mat r = 1)
    (hQ_orth : ∀ r r' : Fin (R + 1), r ≠ r' → (Q_mat r)ᵀ * Matrix.diagonal p * Q_mat r' = 0) :
    IsDataShellResolution (E := E) p (Q_lift Q_mat) where
  complete := by
    intro g i
    unfold Q_lift
    rw [Finset.sum_comm]
    have hsum_entry : ∀ j : Fin N, ∑ r : Fin (R + 1), Q_mat r i j =
        (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
      intro j
      rw [← hQ_sum, Matrix.sum_apply]
    have hpull : ∀ j : Fin N, (∑ r : Fin (R + 1), Q_mat r i j • g j) =
        (∑ r : Fin (R + 1), Q_mat r i j) • g j := by
      intro j
      rw [Finset.sum_smul]
    simp_rw [hpull, hsum_entry, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  orthogonal := by
    intro r r' hne f g
    unfold l2Inner Q_lift
    have hmat := hQ_orth r r' hne
    have hentry : ∀ j k : Fin N, ∑ i : Fin N, p i * (Q_mat r i j * Q_mat r' i k) = 0 := by
      intro j k
      have h0 : (((Q_mat r)ᵀ * Matrix.diagonal p * Q_mat r') j k) = 0 := by
        rw [hmat, Matrix.zero_apply]
      rw [Matrix.mul_apply] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [Matrix.transpose_apply]
        ring
      · intro m _ hmi
        simp [hmi]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hexpand : ∀ i : Fin N,
        p i * inner ℝ (∑ j : Fin N, Q_mat r i j • f j) (∑ k : Fin N, Q_mat r' i k • g k) =
          ∑ j : Fin N, ∑ k : Fin N,
            (p i * (Q_mat r i j * Q_mat r' i k)) * inner ℝ (f j) (g k) := by
      intro i
      rw [sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul, hentry j k, zero_mul]
  map_linear := by
    intro r T g i
    unfold Q_lift
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]

end
end
end Paper.Library.HarmonicLaplacian.Plancherel.DataShellResolution
