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
# Paper.Library.HarmonicLaplacian.DataAndPackets.TreeDAGFiltration

Tree-like data DAG Dirichlet energy, band-projection filtration helpers, and 4-leaf concrete witness definitions.
-/

namespace Paper.Library.HarmonicLaplacian.DataAndPackets.TreeDAGFiltration

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

lemma starProjection_eq_self_of_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (M : Submodule ℝ H) [M.HasOrthogonalProjection]
    {v : H} (hv : v ∈ M) : (M.starProjection v : H) = v :=
  Submodule.starProjection_eq_self_iff.mpr hv

lemma starProjection_eq_of_mem_of_inner_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (U : Submodule ℝ H) {v w : H}
    (hw : w ∈ U) (hinner : ∀ u ∈ U, inner ℝ (v - w) u = 0) :
    (U.starProjection v : H) = w := by
  have h1 : inner ℝ (v - (U.starProjection v : H)) (w - (U.starProjection v : H)) = 0 :=
    U.starProjection_inner_eq_zero v _ (U.sub_mem hw (U.starProjection_apply_mem v))
  have h2 : inner ℝ (v - w) (w - (U.starProjection v : H)) = 0 :=
    hinner _ (U.sub_mem hw (U.starProjection_apply_mem v))
  have hself : inner ℝ (w - (U.starProjection v : H)) (w - (U.starProjection v : H)) = 0 := by
    have heq : w - (U.starProjection v : H) = (v - (U.starProjection v : H)) - (v - w) := by abel
    calc inner ℝ (w - (U.starProjection v : H)) (w - (U.starProjection v : H))
        = inner ℝ ((v - (U.starProjection v : H)) - (v - w)) (w - (U.starProjection v : H)) := by
            rw [heq]
      _ = 0 := by rw [inner_sub_left, h1, h2, sub_zero]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hself)).symm

lemma bandProj_eq_zero_of_mem_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {R : ℕ}
    (V : Fin (R + 1) → Submodule ℝ H) (hV_mono : Monotone V)
    {r0 r : Fin (R + 1)} (hlt : r0 < r) {y : H} (hy : y ∈ V r0) :
    bandProj V r y = 0 := by
  cases r using Fin.cases with
  | zero => exact absurd hlt (Nat.not_lt_zero _)
  | succ j =>
    have hlt_val : r0.val < (j.succ).val := hlt
    have hsucc_val : (j.succ).val = j.val + 1 := rfl
    have hy_cast : y ∈ V j.castSucc := hV_mono (by change r0.val ≤ j.val; omega) hy
    have hy_succ : y ∈ V j.succ := hV_mono (by change j.val ≤ j.val + 1; omega) hy_cast
    change ((V j.succ).starProjection y : H) - ((V j.castSucc).starProjection y : H) = 0
    rw [starProjection_eq_self_of_mem (V j.succ) hy_succ,
      starProjection_eq_self_of_mem (V j.castSucc) hy_cast, sub_self]

lemma bandProj_eq_zero_of_bandProj_eq_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {R : ℕ}
    (V : Fin (R + 1) → Submodule ℝ H) (hV_mono : Monotone V) (hV_top : V (Fin.last R) = ⊤)
    {r : Fin (R + 1)} {u : H} (hu : bandProj V r u = u) :
    ∀ r' : Fin (R + 1), r' ≠ r → bandProj V r' u = 0 := by
  have hpars := bandProj_parseval V hV_mono u
  rw [starProjection_eq_self_of_mem (V (Fin.last R)) (hV_top ▸ Submodule.mem_top),
    ← Finset.add_sum_erase Finset.univ (fun s => ‖bandProj V s u‖ ^ 2) (Finset.mem_univ r),
    hu] at hpars
  have herase : ∑ s ∈ Finset.univ.erase r, ‖bandProj V s u‖ ^ 2 = 0 := by linarith
  intro r' hne
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp herase r'
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r'⟩)))

lemma sum_bandProj_le_eq_starProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {R : ℕ}
    (V : Fin (R + 1) → Submodule ℝ H) (r0 : Fin (R + 1)) (y : H) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin (R + 1) => r ≤ r0), bandProj V r y =
      ((V r0).starProjection y : H) := by
  induction r0 using Fin.induction with
  | zero =>
    have hfilt : Finset.univ.filter (fun r : Fin (R + 1) => r ≤ 0) = {0} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hr => Fin.ext (Nat.eq_zero_of_le_zero hr), fun hr => hr ▸ le_rfl⟩
    rw [hfilt, Finset.sum_singleton]; rfl
  | succ j ih =>
    have hfilt : Finset.univ.filter (fun r : Fin (R + 1) => r ≤ j.succ) =
        insert j.succ (Finset.univ.filter (fun r : Fin (R + 1) => r ≤ j.castSucc)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun hr => (eq_or_lt_of_le hr).elim Or.inl fun h => Or.inr (Nat.le_of_lt_succ h),
        fun h => h.elim (fun hr => hr ▸ le_rfl) fun hr =>
          le_trans hr (by change j.val ≤ j.val + 1; omega)⟩
    have hnot : j.succ ∉ Finset.univ.filter (fun r : Fin (R + 1) => r ≤ j.castSucc) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      change j.val < j.val + 1; omega
    rw [hfilt, Finset.sum_insert hnot, ih]
    change (((V j.succ).starProjection y : H) - ((V j.castSucc).starProjection y : H)) +
      ((V j.castSucc).starProjection y : H) = ((V j.succ).starProjection y : H)
    abel

lemma sum_bandProj_le_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {R : ℕ}
    (V : Fin (R + 1) → Submodule ℝ H) (hV_mono : Monotone V)
    (r0 : Fin (R + 1)) (y : H) :
    ‖((V r0).starProjection y : H)‖ ^ 2 =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (R + 1) => r ≤ r0), ‖bandProj V r y‖ ^ 2 := by
  rw [← sum_bandProj_le_eq_starProjection V r0 y, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [inner_sum, Finset.sum_eq_single r]
  · exact real_inner_self_eq_norm_sq (bandProj V r y)
  · intro r' _ hne; exact bandProj_orthogonal V hV_mono hne.symm y y
  · intro hnot; exact absurd hr hnot

lemma norm_sq_sub_starProjection_eq_tail_of_mem_last {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {R : ℕ}
    (V : Fin (R + 1) → Submodule ℝ H) (hV_mono : Monotone V)
    (r0 : Fin (R + 1)) {y : H} (hy_last : y ∈ V (Fin.last R)) :
    ‖y - ((V r0).starProjection y : H)‖ ^ 2 =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (R + 1) => r0 < r), ‖bandProj V r y‖ ^ 2 := by
  set p0 : H := ((V r0).starProjection y : H)
  have horth : inner ℝ (y - p0) p0 = 0 :=
    (V r0).starProjection_inner_eq_zero y p0 ((V r0).starProjection_apply_mem y)
  have horth' : inner ℝ p0 (y - p0) = 0 := by rw [real_inner_comm]; exact horth
  have hpyth : ‖y‖ ^ 2 = ‖p0‖ ^ 2 + ‖y - p0‖ ^ 2 := by
    conv_lhs => rw [show y = p0 + (y - p0) by dsimp [p0]; abel]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      horth, horth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hpars := bandProj_parseval V hV_mono y
  rw [starProjection_eq_self_of_mem (V (Fin.last R)) hy_last] at hpars
  have hfilt_eq : Finset.univ.filter (fun r : Fin (R + 1) => ¬ r ≤ r0) =
      Finset.univ.filter (fun r : Fin (R + 1) => r0 < r) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : Fin (R + 1) => r ≤ r0) (fun r => ‖bandProj V r y‖ ^ 2)).symm
  rw [hfilt_eq] at hsplit
  rw [hpars, hsplit, ← sum_bandProj_le_norm_sq V hV_mono r0 y] at hpyth
  linarith

/-! ## Section 1: Tree-like DAG Spectral-Gap Preservation & Collapse Converse (Theorem 10.4) -/

/-- Embed `Fin 4 → ℝ` into `EuclideanSpace ℝ (Fin 4)`. -/
def toEuclid4 (v : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 v

/-- Depth-0 constant subspace `V₀ ⊂ ℝ⁴`. -/
def constSubspace4 : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) where
  carrier := {v | v 0 = v 1 ∧ v 0 = v 2 ∧ v 0 = v 3}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' ha hb := ⟨by simp only [PiLp.add_apply, ha.1, hb.1],
    by simp only [PiLp.add_apply, ha.2.1, hb.2.1], by simp only [PiLp.add_apply, ha.2.2, hb.2.2]⟩
  smul_mem' _ _ ha := ⟨by simp only [PiLp.smul_apply, smul_eq_mul, ha.1],
    by simp only [PiLp.smul_apply, smul_eq_mul, ha.2.1],
    by simp only [PiLp.smul_apply, smul_eq_mul, ha.2.2]⟩

/-- Depth-1 left/right pair-bundle subspace `V₁ ⊂ ℝ⁴` (`v₀ = v₁` and `v₂ = v₃`). -/
def pairSubspace4 : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) where
  carrier := {v | v 0 = v 1 ∧ v 2 = v 3}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb :=
    ⟨by simp only [PiLp.add_apply, ha.1, hb.1], by simp only [PiLp.add_apply, ha.2, hb.2]⟩
  smul_mem' _ _ ha :=
    ⟨by simp only [PiLp.smul_apply, smul_eq_mul, ha.1],
     by simp only [PiLp.smul_apply, smul_eq_mul, ha.2]⟩

/-- Explicit 2-level binary-tree filtration on 4 leaves: `V₀`, `V₁`, and `V₂ = ⊤`. -/
def fourLeafFiltration (r : Fin 3) : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  if r.val = 0 then constSubspace4 else if r.val = 1 then pairSubspace4 else ⊤

/-- Explicit strictly increasing tree eigenvalues `λ₀ = 0, λ₁ = 1, λ₂ = 2`. -/
def fourLeafLam (r : Fin 3) : ℝ := (r.val : ℝ)

/-- Coherent depth-1 label `(1, 1, -1, -1) ∈ V₁`. -/
def coherentLabel4 : EuclideanSpace ℝ (Fin 4) := toEuclid4 ![1, 1, -1, -1]

/-- Cross-branch / XOR label `(1, -1, -1, 1) ∉ V₁`. -/
def crossBranchXOR4 : EuclideanSpace ℝ (Fin 4) := toEuclid4 ![1, -1, -1, 1]

lemma constSubspace4_starProjection (v : EuclideanSpace ℝ (Fin 4)) :
    (constSubspace4.starProjection v : EuclideanSpace ℝ (Fin 4)) =
      toEuclid4 (fun _ => (v 0 + v 1 + v 2 + v 3) / 4) := by
  refine starProjection_eq_of_mem_of_inner_zero constSubspace4 ⟨rfl, rfl, rfl⟩ fun u hu => ?_
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, toEuclid4]
  rw [← hu.1, ← hu.2.1, ← hu.2.2]; ring

lemma pairSubspace4_starProjection (v : EuclideanSpace ℝ (Fin 4)) :
    (pairSubspace4.starProjection v : EuclideanSpace ℝ (Fin 4)) =
      toEuclid4 ![(v 0 + v 1) / 2, (v 0 + v 1) / 2, (v 2 + v 3) / 2, (v 2 + v 3) / 2] := by
  refine starProjection_eq_of_mem_of_inner_zero pairSubspace4 ⟨rfl, rfl⟩ fun u hu => ?_
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, toEuclid4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [← hu.1, ← hu.2]; ring

lemma norm_sq_euclid4 (v : EuclideanSpace ℝ (Fin 4)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial]; ring

end
end
end Paper.Library.HarmonicLaplacian.DataAndPackets.TreeDAGFiltration
