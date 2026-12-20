module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Tactic
public import Mathlib.Data.Matrix.Basic

/-!
# Paper.Library.RatchetFlow.ConesAndBregman.FourTensorOrthogonality — Curvature Space, Kulkarni–Nomizu & Ricci–Weyl Primitives

Standalone Mathlib-only Lean 4 (`v4.35.0`) formalization at **full finite generality**
(`0` `sorry`, `0` `admit`, `0` limits / `HasDerivAt` / `sSup`, standard 3 axioms only;
low-dimensional thresholds and full orthogonal Ricci–Weyl Pythagoras are in
`FourTensorDimensionThresholds` and `Chapters.AppA_SupportingLemmas.OrthogonalFourTensorBlockSplit`):
1. `sym2Bivector_orthogonal_skewAlternation`: `Sym²(Λ² ℝⁿ) = 𝒞(ℝⁿ) ⊕⊥ Λ⁴(ℝⁿ)`.
2. `singleTrace_kulkarniNomizu_and_adjoint`: `Ric(A ⧓ B)` and `⟨T, A ⧓ I⟩ = 4 ⟨Ric(T), A⟩`.
3. `singleTrace_traceFreePart_eq_zero`: Ricci-flatness of the Weyl component `traceFreePart R` for `n ≥ 3`.
-/

namespace Paper.Library.RatchetFlow.ConesAndBregman.FourTensorOrthogonality

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

@[ext] structure SymMat (n : ℕ) where
  val : Fin n → Fin n → ℝ
  symm : ∀ i j, val i j = val j i

@[ext] structure Sym2Bivector (n : ℕ) where
  val : Fin n → Fin n → Fin n → Fin n → ℝ
  skew1 : ∀ i j k l, val i j k l = -val j i k l
  skew2 : ∀ i j k l, val i j k l = -val i j l k
  pair_symm : ∀ i j k l, val i j k l = val k l i j

@[ext] structure AlgCurvTensor (n : ℕ) extends Sym2Bivector n where
  bianchi : ∀ i j k l, val i j k l + val i k l j + val i l j k = 0

def SymMat.id (n : ℕ) : SymMat n :=
  ⟨fun i j => if i = j then 1 else 0, fun i j => by by_cases h : i = j <;> simp [h, eq_comm]⟩

def smulSymMat {n : ℕ} (c : ℝ) (A : SymMat n) : SymMat n :=
  ⟨fun i j => c * A.val i j, fun i j => by rw [A.symm]⟩

def subSymMat {n : ℕ} (A B : SymMat n) : SymMat n :=
  ⟨fun i j => A.val i j - B.val i j, fun i j => by rw [A.symm, B.symm]⟩

def smulCurv {n : ℕ} (c : ℝ) (R : AlgCurvTensor n) : AlgCurvTensor n where
  val i j k l := c * R.val i j k l
  skew1 i j k l := by rw [R.skew1 i j k l]; ring
  skew2 i j k l := by rw [R.skew2 i j k l]; ring
  pair_symm i j k l := by rw [R.pair_symm i j k l]
  bianchi i j k l := by linear_combination c * R.bianchi i j k l

def addCurv {n : ℕ} (R S : AlgCurvTensor n) : AlgCurvTensor n where
  val i j k l := R.val i j k l + S.val i j k l
  skew1 i j k l := by rw [R.skew1 i j k l, S.skew1 i j k l]; ring
  skew2 i j k l := by rw [R.skew2 i j k l, S.skew2 i j k l]; ring
  pair_symm i j k l := by rw [R.pair_symm i j k l, S.pair_symm i j k l]
  bianchi i j k l := by linarith [R.bianchi i j k l, S.bianchi i j k l]

def subCurv {n : ℕ} (R S : AlgCurvTensor n) : AlgCurvTensor n where
  val i j k l := R.val i j k l - S.val i j k l
  skew1 i j k l := by rw [R.skew1 i j k l, S.skew1 i j k l]; ring
  skew2 i j k l := by rw [R.skew2 i j k l, S.skew2 i j k l]; ring
  pair_symm i j k l := by rw [R.pair_symm i j k l, S.pair_symm i j k l]
  bianchi i j k l := by linarith [R.bianchi i j k l, S.bianchi i j k l]

def matFrobInner {n : ℕ} (A B : SymMat n) : ℝ := ∑ i : Fin n, ∑ j : Fin n, A.val i j * B.val i j
def matFrobNormSq {n : ℕ} (A : SymMat n) : ℝ := matFrobInner A A
def matTrace {n : ℕ} (A : SymMat n) : ℝ := ∑ i : Fin n, A.val i i

def bivFrobInner {n : ℕ} (T S : Sym2Bivector n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T.val i j k l * S.val i j k l

def bivFrobNormSq {n : ℕ} (T : Sym2Bivector n) : ℝ := bivFrobInner T T

def skewAlternation {n : ℕ} (T : Sym2Bivector n) : Sym2Bivector n where
  val i j k l := (T.val i j k l + T.val i k l j + T.val i l j k) / 3
  skew1 i j k l := by
    linarith [T.skew1 i j k l, T.pair_symm j k l i, T.skew1 l i j k, T.pair_symm j l i k, T.skew2 i k j l]
  skew2 i j k l := by linarith [T.skew2 i j k l, T.skew2 i l k j, T.skew2 i k j l]
  pair_symm i j k l := by
    linarith [T.pair_symm k l i j, T.skew1 k i j l, T.skew2 i k j l, T.pair_symm k j l i,
      T.skew1 l i k j, T.skew2 i l k j]

def projCurv {n : ℕ} (T : Sym2Bivector n) : AlgCurvTensor n where
  val i j k l := T.val i j k l - (skewAlternation T).val i j k l
  skew1 i j k l := by rw [T.skew1 i j k l, (skewAlternation T).skew1 i j k l]; ring
  skew2 i j k l := by rw [T.skew2 i j k l, (skewAlternation T).skew2 i j k l]; ring
  pair_symm i j k l := by rw [T.pair_symm i j k l, (skewAlternation T).pair_symm i j k l]
  bianchi i j k l := by dsimp [skewAlternation]; ring

def kulkarniNomizu {n : ℕ} (A B : SymMat n) : AlgCurvTensor n where
  val i j k l :=
    A.val i k * B.val j l + A.val j l * B.val i k - A.val i l * B.val j k - A.val j k * B.val i l
  skew1 i j k l := by ring
  skew2 i j k l := by ring
  pair_symm i j k l := by
    rw [A.symm k i, B.symm l j, A.symm l j, B.symm k i, A.symm k j, B.symm l i, A.symm l i, B.symm k j]
    ring
  bianchi i j k l := by rw [B.symm l j, B.symm j k, B.symm k l, A.symm l j, A.symm j k, A.symm k l]; ring

def singleTrace {n : ℕ} (R : Sym2Bivector n) : SymMat n where
  val j l := ∑ i : Fin n, R.val i j i l
  symm j l := Finset.sum_congr rfl fun i _ => R.pair_symm i j i l

def scalarCurv {n : ℕ} (R : Sym2Bivector n) : ℝ := matTrace (singleTrace R)
def tracelessMat {n : ℕ} (A : SymMat n) : SymMat n :=
  subSymMat A (smulSymMat (matTrace A / (n : ℝ)) (SymMat.id n))

def scalarPart {n : ℕ} (R : AlgCurvTensor n) : AlgCurvTensor n :=
  smulCurv (scalarCurv R.toSym2Bivector / (2 * (n : ℝ) * ((n : ℝ) - 1)))
    (kulkarniNomizu (SymMat.id n) (SymMat.id n))

def semiTracePart {n : ℕ} (R : AlgCurvTensor n) : AlgCurvTensor n :=
  smulCurv (1 / ((n : ℝ) - 2)) (kulkarniNomizu (tracelessMat (singleTrace R.toSym2Bivector)) (SymMat.id n))

def traceFreePart {n : ℕ} (R : AlgCurvTensor n) : AlgCurvTensor n :=
  subCurv (subCurv R (scalarPart R)) (semiTracePart R)

lemma bivFrobInner_comm {n : ℕ} (T S : Sym2Bivector n) : bivFrobInner T S = bivFrobInner S T := by
  dsimp [bivFrobInner]; simp_rw [mul_comm (T.val _ _ _ _)]

lemma bivFrobInner_add_left {n : ℕ} (R₁ R₂ S : AlgCurvTensor n) :
    bivFrobInner (addCurv R₁ R₂).toSym2Bivector S.toSym2Bivector =
      bivFrobInner R₁.toSym2Bivector S.toSym2Bivector + bivFrobInner R₂.toSym2Bivector S.toSym2Bivector := by
  dsimp [bivFrobInner, addCurv]; simp_rw [add_mul, Finset.sum_add_distrib]

lemma bivFrobInner_add_right {n : ℕ} (R S₁ S₂ : AlgCurvTensor n) :
    bivFrobInner R.toSym2Bivector (addCurv S₁ S₂).toSym2Bivector =
      bivFrobInner R.toSym2Bivector S₁.toSym2Bivector + bivFrobInner R.toSym2Bivector S₂.toSym2Bivector := by
  rw [bivFrobInner_comm, bivFrobInner_add_left, bivFrobInner_comm, bivFrobInner_comm S₂.toSym2Bivector]

lemma bivFrobInner_sub_right {n : ℕ} (R S₁ S₂ : AlgCurvTensor n) :
    bivFrobInner R.toSym2Bivector (subCurv S₁ S₂).toSym2Bivector =
      bivFrobInner R.toSym2Bivector S₁.toSym2Bivector - bivFrobInner R.toSym2Bivector S₂.toSym2Bivector := by
  dsimp [bivFrobInner, subCurv]; simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma bivFrobNormSq_add {n : ℕ} (R S : AlgCurvTensor n) :
    bivFrobNormSq (addCurv R S).toSym2Bivector = bivFrobNormSq R.toSym2Bivector +
      2 * bivFrobInner R.toSym2Bivector S.toSym2Bivector + bivFrobNormSq S.toSym2Bivector := by
  dsimp [bivFrobNormSq]
  rw [bivFrobInner_add_left, bivFrobInner_add_right, bivFrobInner_add_right, bivFrobInner_comm S.toSym2Bivector]
  ring

lemma matTrace_id (n : ℕ) : matTrace (SymMat.id n) = (n : ℝ) := by simp [matTrace, SymMat.id]

lemma matTrace_tracelessMat {n : ℕ} (hn : 0 < n) (A : SymMat n) : matTrace (tracelessMat A) = 0 := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  dsimp [matTrace, tracelessMat, subSymMat, smulSymMat]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  change matTrace A - (matTrace A / (n : ℝ)) * matTrace (SymMat.id n) = 0
  rw [matTrace_id]; field_simp; ring

lemma matFrobInner_id_left {n : ℕ} (A : SymMat n) : matFrobInner (SymMat.id n) A = matTrace A := by
  dsimp [matFrobInner, SymMat.id, matTrace]; simp [ite_mul]

lemma matFrobInner_id_right {n : ℕ} (A : SymMat n) : matFrobInner A (SymMat.id n) = matTrace A := by
  dsimp [matFrobInner, SymMat.id, matTrace]; simp [mul_ite]

lemma singleTrace_add {n : ℕ} (R S : AlgCurvTensor n) (j l : Fin n) : (singleTrace (addCurv R S).toSym2Bivector).val j l =
    (singleTrace R.toSym2Bivector).val j l + (singleTrace S.toSym2Bivector).val j l := by
  dsimp [singleTrace, addCurv]; rw [Finset.sum_add_distrib]

lemma singleTrace_sub {n : ℕ} (R S : AlgCurvTensor n) (j l : Fin n) : (singleTrace (subCurv R S).toSym2Bivector).val j l =
    (singleTrace R.toSym2Bivector).val j l - (singleTrace S.toSym2Bivector).val j l := by
  dsimp [singleTrace, subCurv]; rw [Finset.sum_sub_distrib]

lemma singleTrace_smul {n : ℕ} (c : ℝ) (R : AlgCurvTensor n) (j l : Fin n) : (singleTrace (smulCurv c R).toSym2Bivector).val j l =
    c * (singleTrace R.toSym2Bivector).val j l := by
  dsimp [singleTrace, smulCurv]; rw [← Finset.mul_sum]

/-- Orthogonal curvature–Bianchi decomposition `Sym²(Λ² ℝⁿ) = 𝒞(ℝⁿ) ⊕⊥ Λ⁴(ℝⁿ)`. -/
theorem sym2Bivector_orthogonal_skewAlternation {n : ℕ} (T : Sym2Bivector n) :
    (∀ i j k l, (skewAlternation T).val i j k l = -(skewAlternation T).val j i k l ∧
                (skewAlternation T).val i j k l = -(skewAlternation T).val i k j l ∧
                (skewAlternation T).val i j k l = -(skewAlternation T).val i j l k) ∧
    bivFrobInner (projCurv T).toSym2Bivector (skewAlternation T) = 0 ∧
    bivFrobNormSq T = bivFrobNormSq (projCurv T).toSym2Bivector + bivFrobNormSq (skewAlternation T) := by
  let b := skewAlternation T
  have hskew : ∀ i j k l, b.val i j k l = -b.val j i k l ∧
      b.val i j k l = -b.val i k j l ∧ b.val i j k l = -b.val i j l k := fun i j k l =>
    ⟨b.skew1 i j k l, by dsimp [b, skewAlternation]; linarith [T.skew2 i k j l, T.skew2 i j l k, T.skew2 i l k j],
      b.skew2 i j k l⟩
  have hcyc : ∀ i j k l : Fin n, b.val i k l j = b.val i j k l := fun _ _ _ _ => by dsimp [b, skewAlternation]; ring
  have hinner_self : bivFrobInner b b = bivFrobInner T b := by
    have h2 : ∀ i : Fin n, ∑ j, ∑ k, ∑ l, T.val i k l j * b.val i j k l =
        ∑ j, ∑ k, ∑ l, T.val i j k l * b.val i j k l := by
      intro i; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by rw [hcyc i k l j, hcyc i j k l]
    have h3 : ∀ i : Fin n, ∑ j, ∑ k, ∑ l, T.val i l j k * b.val i j k l =
        ∑ j, ∑ k, ∑ l, T.val i j k l * b.val i j k l := by
      intro i
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by rw [hcyc i j k l]
    dsimp [bivFrobInner]; refine Finset.sum_congr rfl fun i _ => ?_
    have hexp : ∑ j, ∑ k, ∑ l, b.val i j k l * b.val i j k l = (1 / 3 : ℝ) *
        ((∑ j, ∑ k, ∑ l, T.val i j k l * b.val i j k l) + (∑ j, ∑ k, ∑ l, T.val i k l j * b.val i j k l) +
         (∑ j, ∑ k, ∑ l, T.val i l j k * b.val i j k l)) := by
      simp_rw [b, skewAlternation, div_eq_mul_inv, mul_comm _ (3 : ℝ)⁻¹, mul_assoc, ← Finset.mul_sum,
        add_mul, Finset.sum_add_distrib]; ring
    rw [hexp, h2 i, h3 i]; ring
  have horth : bivFrobInner (projCurv T).toSym2Bivector b = 0 := by
    rw [show bivFrobInner (projCurv T).toSym2Bivector b = bivFrobInner T b - bivFrobInner b b from by
      dsimp [bivFrobInner, projCurv]; simp_rw [sub_mul, Finset.sum_sub_distrib]; rfl, hinner_self, sub_self]
  have hpyth : bivFrobNormSq T = bivFrobNormSq (projCurv T).toSym2Bivector + bivFrobNormSq b := by
    have hring : ∀ i j k l, T.val i j k l * T.val i j k l = (projCurv T).val i j k l * (projCurv T).val i j k l +
        2 * ((projCurv T).val i j k l * b.val i j k l) + b.val i j k l * b.val i j k l :=
      fun _ _ _ _ => by dsimp [projCurv, b]; ring
    dsimp [bivFrobNormSq, bivFrobInner]; simp_rw [hring, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ i, ∑ j, ∑ k, ∑ l, (projCurv T).val i j k l * b.val i j k l) = 0 from horth, mul_zero, add_zero]
  exact ⟨hskew, horth, hpyth⟩

lemma bivFrobInner_kulkarni {n : ℕ} (T : Sym2Bivector n) (A B : SymMat n) :
    bivFrobInner T (kulkarniNomizu A B).toSym2Bivector =
      4 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, T.val i j k l * A.val i k * B.val j l := by
  have ht2 : (∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * (A.val j l * B.val i k)) =
      ∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * A.val i k * B.val j l := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [T.skew1 j i l k, T.skew2 i j l k, neg_neg]; ring
  have ht3 : (∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * (A.val i l * B.val j k)) =
      -(∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * A.val i k * B.val j l) := by
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [T.skew2 i j l k]; ring
  have ht4 : (∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * (A.val j k * B.val i l)) =
      -(∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * A.val i k * B.val j l) := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [T.skew1 j i k l]; ring
  dsimp [bivFrobInner, kulkarniNomizu]; simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [ht2, ht3, ht4]; simp_rw [mul_assoc]; ring

/-- Exact Ricci contraction of `A ⧓ B` and Frobenius adjoint identity. -/
theorem singleTrace_kulkarniNomizu_and_adjoint {n : ℕ} (A B : SymMat n) (T : Sym2Bivector n) :
    (∀ j l, (singleTrace (kulkarniNomizu A B).toSym2Bivector).val j l =
      matTrace A * B.val j l + matTrace B * A.val j l -
      ∑ i : Fin n, (A.val j i * B.val i l + B.val j i * A.val i l)) ∧
    bivFrobInner T (kulkarniNomizu A (SymMat.id n)).toSym2Bivector = 4 * matFrobInner (singleTrace T) A := by
  constructor
  · intro j l; dsimp [singleTrace, kulkarniNomizu, matTrace]
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [bivFrobInner_kulkarni]
    have hid : (∑ i, ∑ j, ∑ k, ∑ l, T.val i j k l * A.val i k * (SymMat.id n).val j l) =
        matFrobInner (singleTrace T) A := by
      dsimp [SymMat.id, matFrobInner, singleTrace]
      simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by
        rw [T.skew1 j i k i, T.skew2 i j k i, neg_neg]
    rw [hid]

lemma bivFrobInner_smul_kulkarni_id_left {n : ℕ} (c : ℝ) (A : SymMat n) (R : AlgCurvTensor n) :
    bivFrobInner (smulCurv c (kulkarniNomizu A (SymMat.id n))).toSym2Bivector R.toSym2Bivector =
      4 * c * matFrobInner (singleTrace R.toSym2Bivector) A := by
  dsimp [bivFrobInner, smulCurv]; simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [show (∑ i, ∑ j, ∑ k, ∑ l, (kulkarniNomizu A (SymMat.id n)).val i j k l * R.val i j k l) =
      bivFrobInner R.toSym2Bivector (kulkarniNomizu A (SymMat.id n)).toSym2Bivector from
    bivFrobInner_comm _ _, (singleTrace_kulkarniNomizu_and_adjoint A (SymMat.id n) R.toSym2Bivector).2]; ring

lemma singleTrace_kulkarni_id_right {n : ℕ} (A : SymMat n) (j l : Fin n) :
    (singleTrace (kulkarniNomizu A (SymMat.id n)).toSym2Bivector).val j l =
      ((n : ℝ) - 2) * A.val j l + matTrace A * (SymMat.id n).val j l := by
  rw [(singleTrace_kulkarniNomizu_and_adjoint A (SymMat.id n) (kulkarniNomizu A (SymMat.id n)).toSym2Bivector).1 j l,
    matTrace_id]
  have hid : (∑ i : Fin n, (A.val j i * (SymMat.id n).val i l + (SymMat.id n).val j i * A.val i l)) =
      2 * A.val j l := by
    dsimp [SymMat.id]; simp_rw [mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_add_distrib]; simp; ring
  rw [hid]; ring

/-- The Weyl component `traceFreePart R` is always Ricci-flat for `n ≥ 3`. -/
lemma singleTrace_traceFreePart_eq_zero {n : ℕ} (hn : 3 ≤ n) (R : AlgCurvTensor n) :
    ∀ j l, (singleTrace (traceFreePart R).toSym2Bivector).val j l = 0 := by
  have hn_pos : 0 < n := by omega
  have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  intro j l; dsimp [traceFreePart, scalarPart, semiTracePart]
  rw [singleTrace_sub, singleTrace_sub, singleTrace_smul, singleTrace_smul, singleTrace_kulkarni_id_right (SymMat.id n),
    singleTrace_kulkarni_id_right (tracelessMat (singleTrace R.toSym2Bivector)), matTrace_id,
    matTrace_tracelessMat hn_pos]
  dsimp [tracelessMat, subSymMat, smulSymMat, scalarCurv]; field_simp; ring

end
end
end Paper.Library.RatchetFlow.ConesAndBregman.FourTensorOrthogonality
