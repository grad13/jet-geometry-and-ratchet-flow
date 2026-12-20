module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.ConesAndBregman.FourTensorOrthogonality
public import Mathlib.Tactic

/-!
# Paper.Library.RatchetFlow.ConesAndBregman.CoherentPrivateBlockSplit
Coherent–Private Metric Split & Quadratic Weyl Birth

5-way pairwise orthogonality (`blockSymMat_five_way_pairwise_orth`), 1-step Schur-projection
coupling (`schur_complement_one_step_coupling`), coherent–private Weyl tensor
(`coherentPrivateTraceFree_singleTrace_eq_zero`, `coherentPrivateTraceFree_normSq`), and exact quadratic Weyl
birth (`traceFree_quadratic_priv_birth_p2`).
-/

namespace Paper.Library.RatchetFlow.ConesAndBregman.CoherentPrivateBlockSplit

open Matrix
open scoped BigOperators Matrix
open Paper.Library.RatchetFlow.ConesAndBregman.FourTensorOrthogonality
export Paper.Library.RatchetFlow.ConesAndBregman.FourTensorOrthogonality
  (SymMat Sym2Bivector AlgCurvTensor smulSymMat subSymMat smulCurv addCurv subCurv
   matFrobInner matFrobNormSq matTrace bivFrobInner bivFrobNormSq kulkarniNomizu
   singleTrace scalarCurv tracelessMat scalarPart semiTracePart traceFreePart)

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Diagonal & Curvature-Norm Helpers -/

def zeroSymMat (n : ℕ) : SymMat n := ⟨fun _ _ => 0, fun _ _ => rfl⟩

def diagSymMat {n : ℕ} (d : Fin n → ℝ) : SymMat n :=
  ⟨fun i j => if i = j then d i else 0, fun i j => by by_cases h : i = j <;> simp [h, eq_comm]⟩

lemma matFrobInner_smul_left {n : ℕ} (c : ℝ) (A B : SymMat n) :
    matFrobInner (smulSymMat c A) B = c * matFrobInner A B := by
  dsimp [matFrobInner, smulSymMat]; simp_rw [mul_assoc, ← Finset.mul_sum]

lemma matFrobInner_smul_right {n : ℕ} (c : ℝ) (A B : SymMat n) :
    matFrobInner A (smulSymMat c B) = c * matFrobInner A B := by
  dsimp [matFrobInner, smulSymMat]; simp_rw [mul_left_comm, ← Finset.mul_sum]

lemma matFrobInner_zero_left {n : ℕ} (A : SymMat n) : matFrobInner (zeroSymMat n) A = 0 := by
  simp [matFrobInner, zeroSymMat]

lemma matFrobInner_zero_right {n : ℕ} (A : SymMat n) : matFrobInner A (zeroSymMat n) = 0 := by
  simp [matFrobInner, zeroSymMat]

lemma matFrobNormSq_decomp {n : ℕ} (hn : 0 < n) (A : SymMat n) :
    matFrobNormSq A = (matTrace A) ^ 2 / (n : ℝ) + matFrobNormSq (tracelessMat A) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hring : ∀ i j : Fin n, A.val i j * A.val i j =
      (tracelessMat A).val i j * (tracelessMat A).val i j +
      2 * (matTrace A / (n : ℝ)) * ((tracelessMat A).val i j * (SymMat.id n).val i j) +
      (matTrace A / (n : ℝ)) ^ 2 * ((SymMat.id n).val i j * (SymMat.id n).val i j) := fun i j => by
    dsimp [tracelessMat, subSymMat, smulSymMat]; ring
  dsimp [matFrobNormSq, matFrobInner]; simp_rw [hring, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show (∑ i : Fin n, ∑ j : Fin n, (tracelessMat A).val i j * (SymMat.id n).val i j) = 0 from by
      rw [← matFrobInner, matFrobInner_id_right, matTrace_tracelessMat hn A],
    show (∑ i : Fin n, ∑ j : Fin n, (SymMat.id n).val i j * (SymMat.id n).val i j) = (n : ℝ) from by
      rw [← matFrobInner, matFrobInner_id_right, matTrace_id]]
  field_simp; ring

lemma diagSymMat_mul_sum {n : ℕ} (u v : Fin n → ℝ) (j l : Fin n) :
    (∑ k : Fin n, (diagSymMat u).val j k * (diagSymMat v).val k l) = if j = l then u j * v j else 0 := by
  dsimp [diagSymMat]; by_cases h : j = l
  · subst h; simp
  · simp [h]

lemma diagSymMat_idem_mul_sum {n : ℕ} {v : Fin n → ℝ} (hv : ∀ x, v x * v x = v x) (j l : Fin n) :
    (∑ k : Fin n, ((diagSymMat v).val j k * (diagSymMat v).val k l +
      (diagSymMat v).val j k * (diagSymMat v).val k l)) = 2 * (diagSymMat v).val j l := by
  simp_rw [Finset.sum_add_distrib, diagSymMat_mul_sum]
  by_cases h : j = l
  · subst h; simp [diagSymMat]; rw [hv j]; ring
  · simp [diagSymMat, h]

lemma diagSymMat_orth_mul_sum {n : ℕ} {u v : Fin n → ℝ} (huv : ∀ x, u x * v x = 0) (j l : Fin n) :
    (∑ k : Fin n, ((diagSymMat u).val j k * (diagSymMat v).val k l +
      (diagSymMat v).val j k * (diagSymMat u).val k l)) = 0 := by
  simp_rw [Finset.sum_add_distrib, diagSymMat_mul_sum]
  by_cases h : j = l
  · subst h; simp; rw [huv j, mul_comm (v j) (u j), huv j, add_zero]
  · simp [h]

lemma singleTrace_kulkarniNomizu {n : ℕ} (A B : SymMat n) (j l : Fin n) :
    (singleTrace (kulkarniNomizu A B).toSym2Bivector).val j l =
      matTrace A * B.val j l + matTrace B * A.val j l -
      ∑ i : Fin n, (A.val j i * B.val i l + B.val j i * A.val i l) :=
  (singleTrace_kulkarniNomizu_and_adjoint A B (kulkarniNomizu A B).toSym2Bivector).1 j l

lemma bivFrobInner_smul_left {n : ℕ} (c : ℝ) (R S : AlgCurvTensor n) :
    bivFrobInner (smulCurv c R).toSym2Bivector S.toSym2Bivector =
      c * bivFrobInner R.toSym2Bivector S.toSym2Bivector := by
  dsimp [bivFrobInner, smulCurv]; simp_rw [mul_assoc, ← Finset.mul_sum]

lemma bivFrobInner_smul_right {n : ℕ} (c : ℝ) (R S : AlgCurvTensor n) :
    bivFrobInner R.toSym2Bivector (smulCurv c S).toSym2Bivector =
      c * bivFrobInner R.toSym2Bivector S.toSym2Bivector := by
  rw [bivFrobInner_comm, bivFrobInner_smul_left, bivFrobInner_comm]

lemma bivFrobInner_sub_left {n : ℕ} (R₁ R₂ S : AlgCurvTensor n) :
    bivFrobInner (subCurv R₁ R₂).toSym2Bivector S.toSym2Bivector =
      bivFrobInner R₁.toSym2Bivector S.toSym2Bivector - bivFrobInner R₂.toSym2Bivector S.toSym2Bivector := by
  dsimp [bivFrobInner, subCurv]; simp_rw [sub_mul, Finset.sum_sub_distrib]

lemma bivFrobNormSq_sub {n : ℕ} (R S : AlgCurvTensor n) :
    bivFrobNormSq (subCurv R S).toSym2Bivector =
      bivFrobNormSq R.toSym2Bivector - 2 * bivFrobInner R.toSym2Bivector S.toSym2Bivector +
      bivFrobNormSq S.toSym2Bivector := by
  dsimp [bivFrobNormSq]
  rw [bivFrobInner_sub_left, bivFrobInner_sub_right, bivFrobInner_sub_right,
    bivFrobInner_comm S.toSym2Bivector R.toSym2Bivector]; ring

lemma bivFrobInner_diag_pair {n : ℕ} (a b c d : Fin n → ℝ) :
    bivFrobInner (kulkarniNomizu (diagSymMat c) (diagSymMat d)).toSym2Bivector
      (kulkarniNomizu (diagSymMat a) (diagSymMat b)).toSym2Bivector =
      4 * ((∑ i : Fin n, c i * a i) * (∑ j : Fin n, d j * b j) +
           (∑ i : Fin n, d i * a i) * (∑ j : Fin n, c j * b j) -
           2 * ∑ i : Fin n, c i * d i * a i * b i) := by
  rw [bivFrobInner_kulkarni]
  have hcol : (∑ i, ∑ j, ∑ k, ∑ l, (kulkarniNomizu (diagSymMat c) (diagSymMat d)).val i j k l *
      (diagSymMat a).val i k * (diagSymMat b).val j l) =
      ∑ i, ∑ j, (kulkarniNomizu (diagSymMat c) (diagSymMat d)).val i j i j * a i * b j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; simp [diagSymMat]
  have hval : ∀ i j : Fin n, (kulkarniNomizu (diagSymMat c) (diagSymMat d)).val i j i j * a i * b j =
      (c i * a i) * (d j * b j) + (d i * a i) * (c j * b j) -
      (if i = j then 2 * (c i * d i * a i * b i) else 0) := by
    intro i j; dsimp [kulkarniNomizu, diagSymMat]
    by_cases h : i = j <;> simp [h] <;> ring
  rw [hcol]
  simp_rw [hval, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum]

lemma traceFreePart_normSq_pythagoras {n : ℕ} (hn : 3 ≤ n) (R : AlgCurvTensor n) :
    bivFrobNormSq (traceFreePart R).toSym2Bivector =
      bivFrobNormSq R.toSym2Bivector -
      2 * (scalarCurv R.toSym2Bivector) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) -
      4 * matFrobNormSq (tracelessMat (singleTrace R.toSym2Bivector)) / ((n : ℝ) - 2) := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hn
  have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  let s := scalarCurv R.toSym2Bivector
  let Ric₀ := tracelessMat (singleTrace R.toSym2Bivector)
  have hRicU : ∀ j l, (singleTrace (scalarPart R).toSym2Bivector).val j l =
      (s / (n : ℝ)) * (SymMat.id n).val j l := fun j l => by
    dsimp [scalarPart]; rw [singleTrace_smul, singleTrace_kulkarni_id_right, matTrace_id]
    field_simp; ring
  have hRicZ : ∀ j l, (singleTrace (semiTracePart R).toSym2Bivector).val j l = Ric₀.val j l := fun j l => by
    dsimp [semiTracePart]; rw [singleTrace_smul, singleTrace_kulkarni_id_right, matTrace_tracelessMat hn_pos]
    change _ * (_ * Ric₀.val j l + 0 * _) = _; field_simp; ring
  have hTU : bivFrobInner R.toSym2Bivector (scalarPart R).toSym2Bivector = 2 * s ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    dsimp [scalarPart]; rw [bivFrobInner_comm, bivFrobInner_smul_kulkarni_id_left, matFrobInner_id_right]
    dsimp [s, scalarCurv]; field_simp; ring
  have hTZ : bivFrobInner R.toSym2Bivector (semiTracePart R).toSym2Bivector =
      4 * matFrobNormSq Ric₀ / ((n : ℝ) - 2) := by
    dsimp [semiTracePart]; rw [bivFrobInner_comm, bivFrobInner_smul_kulkarni_id_left]
    have hinner : matFrobInner (singleTrace R.toSym2Bivector) Ric₀ = matFrobNormSq Ric₀ := by
      have hsub : ∀ i j, (singleTrace R.toSym2Bivector).val i j =
          Ric₀.val i j + (s / (n : ℝ)) * (SymMat.id n).val i j :=
        fun _ _ => by dsimp [Ric₀, tracelessMat, subSymMat, smulSymMat, s, scalarCurv]; ring
      dsimp [matFrobInner, matFrobNormSq]; simp_rw [hsub, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [show (∑ i, ∑ j, (SymMat.id n).val i j * Ric₀.val i j) = matFrobInner (SymMat.id n) Ric₀ from rfl,
        matFrobInner_id_left, matTrace_tracelessMat hn_pos, mul_zero, add_zero]
    rw [hinner]; field_simp
  have hUU : bivFrobNormSq (scalarPart R).toSym2Bivector = 2 * s ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
    dsimp [bivFrobNormSq]; nth_rw 1 [scalarPart]
    rw [bivFrobInner_smul_kulkarni_id_left, matFrobInner_id_right]
    dsimp [matTrace]; simp_rw [hRicU, ← Finset.mul_sum]
    rw [← matTrace, matTrace_id]
    dsimp [s]; field_simp; ring
  have hZZ : bivFrobNormSq (semiTracePart R).toSym2Bivector = 4 * matFrobNormSq Ric₀ / ((n : ℝ) - 2) := by
    dsimp [bivFrobNormSq]; nth_rw 1 [semiTracePart]
    rw [bivFrobInner_smul_kulkarni_id_left]; dsimp [matFrobInner]
    simp_rw [hRicZ]; change _ * matFrobNormSq Ric₀ = _; field_simp
  have hUZ : bivFrobInner (scalarPart R).toSym2Bivector (semiTracePart R).toSym2Bivector = 0 := by
    nth_rw 1 [scalarPart]; rw [bivFrobInner_smul_kulkarni_id_left, matFrobInner_id_right]
    dsimp [matTrace]; simp_rw [hRicZ]; rw [← matTrace, matTrace_tracelessMat hn_pos]; ring
  dsimp [traceFreePart]
  rw [bivFrobNormSq_sub, bivFrobNormSq_sub, bivFrobInner_sub_left, hTU, hTZ, hUU, hZZ, hUZ]; ring

/-! ## Section 3 — Theorem 8 (`Section 3`): 5-Way Coherent–Private Metric Increment Split -/

def blockMat {r p : ℕ} (A : Fin r → Fin r → ℝ) (B : Fin p → Fin p → ℝ)
    (C : Fin p → Fin r → ℝ) (D : Fin r → Fin p → ℝ) : Fin (r + p) → Fin (r + p) → ℝ :=
  Fin.addCases (fun i => Fin.addCases (fun j => A i j) (fun j => D i j))
    (fun i => Fin.addCases (fun j => C i j) (fun j => B i j))

def blockSymMat {r p : ℕ} (Mcc : SymMat r) (Mpp : SymMat p) (Mcp : Fin p → Fin r → ℝ) : SymMat (r + p) where
  val := blockMat Mcc.val Mpp.val Mcp (fun i j => Mcp j i)
  symm i j := by
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;> simp [blockMat, Mcc.symm, Mpp.symm]

def blockScalar {r p : ℕ} (Mcc : SymMat r) (Mpp : SymMat p) : SymMat (r + p) :=
  let c := (matTrace Mcc + matTrace Mpp) / ((r : ℝ) + p)
  blockSymMat (smulSymMat c (SymMat.id r)) (smulSymMat c (SymMat.id p)) 0

def blockGap {r p : ℕ} (Mcc : SymMat r) (Mpp : SymMat p) : SymMat (r + p) :=
  let g := ((p : ℝ) * matTrace Mcc - (r : ℝ) * matTrace Mpp) / ((r : ℝ) + p)
  blockSymMat (smulSymMat (g / (r : ℝ)) (SymMat.id r)) (smulSymMat (-g / (p : ℝ)) (SymMat.id p)) 0

def blockHier {r p : ℕ} (Mcc : SymMat r) : SymMat (r + p) := blockSymMat (tracelessMat Mcc) (zeroSymMat p) 0
def blockMix {r p : ℕ} (Mcp : Fin p → Fin r → ℝ) : SymMat (r + p) := blockSymMat (zeroSymMat r) (zeroSymMat p) Mcp
def blockPriv0 {r p : ℕ} (Mpp : SymMat p) : SymMat (r + p) := blockSymMat (zeroSymMat r) (tracelessMat Mpp) 0

lemma matFrobInner_blockSymMat {r p : ℕ} (A₁ A₂ : SymMat r) (B₁ B₂ : SymMat p) (C₁ C₂ : Fin p → Fin r → ℝ) :
    matFrobInner (blockSymMat A₁ B₁ C₁) (blockSymMat A₂ B₂ C₂) =
      matFrobInner A₁ A₂ + 2 * (∑ a : Fin p, ∑ b : Fin r, C₁ a b * C₂ a b) + matFrobInner B₁ B₂ := by
  dsimp [matFrobInner, blockSymMat, blockMat]
  simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Finset.sum_add_distrib]
  rw [show (∑ i : Fin r, ∑ j : Fin p, C₁ j i * C₂ j i) = ∑ a : Fin p, ∑ b : Fin r, C₁ a b * C₂ a b from
    Finset.sum_comm]; ring

/-- All 10 pairwise Frobenius inner products among the 5 block components vanish identically. -/
theorem blockSymMat_five_way_pairwise_orth {r p : ℕ} (hr : 0 < r) (hp : 0 < p)
    (Mcc : SymMat r) (Mpp : SymMat p) (Mcp : Fin p → Fin r → ℝ) :
    let S := blockScalar Mcc Mpp
    let G := blockGap Mcc Mpp
    let H := blockHier Mcc (p := p)
    let X := blockMix Mcp
    let P := blockPriv0 (r := r) Mpp
    matFrobInner S G = 0 ∧ matFrobInner S H = 0 ∧ matFrobInner S X = 0 ∧ matFrobInner S P = 0 ∧
    matFrobInner G H = 0 ∧ matFrobInner G X = 0 ∧ matFrobInner G P = 0 ∧ matFrobInner H X = 0 ∧
    matFrobInner H P = 0 ∧ matFrobInner X P = 0 := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hid_self : ∀ k : ℕ, matFrobInner (SymMat.id k) (SymMat.id k) = (k : ℝ) := fun k => by
    rw [matFrobInner_id_right, matTrace_id]
  have htr_id_sym : ∀ (k : ℕ) (hk : 0 < k) (A : SymMat k),
      matFrobInner (SymMat.id k) (tracelessMat A) = 0 := fun _ hk A => by
    rw [matFrobInner_id_left, matTrace_tracelessMat hk A]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp [blockScalar, blockGap, blockHier, blockMix, blockPriv0]; rw [matFrobInner_blockSymMat]
    simp only [Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero]
    try simp only [matFrobInner_zero_left, matFrobInner_zero_right, matFrobInner_smul_left,
      matFrobInner_smul_right, hid_self, htr_id_sym r hr, htr_id_sym p hp, mul_zero, add_zero]
    try (field_simp; ring)

/-! ## Section 4 — Theorem 9 (`Section 3`): Root-Free 1-Step Schur-Projection Coupling Identity -/

/-- **Thm 9 (`Section 3` added — GR-4 Thm 2.4(1))**: Root-Free 1-Step Schur-Projection Coupling Identity.
Requires metric-increment symmetry `hMcc_sym : Mccᵀ = Mcc` for `(Gcc + Mcc)ᵀ = Gcc + Mcc`. -/
theorem schur_complement_one_step_coupling {r p : ℕ}
    (Gcc Gcc_inv Mcc Gcc_next_inv : Matrix (Fin r) (Fin r) ℝ)
    (Gpp Mpp : Matrix (Fin p) (Fin p) ℝ) (Gcp Mcp : Matrix (Fin p) (Fin r) ℝ)
    (hGcc_sym : Gccᵀ = Gcc) (hMcc_sym : Mccᵀ = Mcc) (hGcc_inv_sym : Gcc_invᵀ = Gcc_inv)
    (hGcc_mul : Gcc_inv * Gcc = 1) (hNext_mul_r : (Gcc + Mcc) * Gcc_next_inv = 1)
    (hNext_mul_l : Gcc_next_inv * (Gcc + Mcc) = 1) :
    let X := Gcp * Gcc_inv
    let S := Gpp - Gcp * Gcc_inv * Gcpᵀ
    let S_next := (Gpp + Mpp) - (Gcp + Mcp) * Gcc_next_inv * (Gcp + Mcp)ᵀ
    let Mhat_cp := Mcp - X * Mcc
    let Mhat_pp := Mpp - Mcp * Xᵀ - X * Mcpᵀ + X * Mcc * Xᵀ
    S_next - S = Mhat_pp - Mhat_cp * Gcc_next_inv * Mhat_cpᵀ := by
  intro X S S_next Mhat_cp Mhat_pp
  let A := Gcc + Mcc
  let B := Gcp + Mcp
  have hXT : Xᵀ = Gcc_inv * Gcpᵀ := by dsimp [X]; rw [Matrix.transpose_mul, hGcc_inv_sym]
  have hXG : X * Gcc = Gcp := by dsimp [X]; rw [Matrix.mul_assoc, hGcc_mul, Matrix.mul_one]
  have hMcp_eq : Mhat_cp = B - X * A := by dsimp [Mhat_cp, A, B]; rw [Matrix.mul_add, hXG]; abel
  have hAT : Aᵀ = A := by dsimp [A]; rw [Matrix.transpose_add, hGcc_sym, hMcc_sym]
  have hquad : Mhat_cp * Gcc_next_inv * Mhat_cpᵀ = B * Gcc_next_inv * Bᵀ - B * Xᵀ - X * Bᵀ + X * A * Xᵀ := by
    rw [hMcp_eq, Matrix.transpose_sub, Matrix.transpose_mul, hAT]; simp only [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : (X * A) * Gcc_next_inv * Bᵀ = X * Bᵀ := by
      rw [Matrix.mul_assoc X A Gcc_next_inv, hNext_mul_r, Matrix.mul_one]
    have h2 : B * Gcc_next_inv * (A * Xᵀ) = B * Xᵀ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Gcc_next_inv A Xᵀ, hNext_mul_l, Matrix.one_mul]
    have h3 : (X * A) * Gcc_next_inv * (A * Xᵀ) = X * A * Xᵀ := by
      rw [Matrix.mul_assoc X A Gcc_next_inv, hNext_mul_r, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [h1, h2, h3]; abel
  have hMhat_pp_eq : Mhat_pp = Mpp - B * Xᵀ - X * Bᵀ + Gcp * Gcc_inv * Gcpᵀ + X * A * Xᵀ := by
    have hMcp_sub : Mcp = B - X * Gcc := by dsimp [B]; rw [hXG]; abel
    have hMcpT_sub : Mcpᵀ = Bᵀ - Gcpᵀ := by rw [hMcp_sub, Matrix.transpose_sub, show (X * Gcc)ᵀ = Gcpᵀ by rw [hXG]]
    dsimp [Mhat_pp]; rw [hMcpT_sub, hMcp_sub, show Mcc = A - Gcc by dsimp [A]; abel]
    simp only [Matrix.sub_mul, Matrix.mul_sub, hXG]
    rw [show X * Gcpᵀ = Gcp * Gcc_inv * Gcpᵀ by dsimp [X]]; abel
  dsimp [S_next, S]
  change (Gpp + Mpp) - B * Gcc_next_inv * Bᵀ - (Gpp - Gcp * Gcc_inv * Gcpᵀ) = _
  rw [hMhat_pp_eq, hquad]; abel

/-! ## Section 5 — GR-4 Cor 2.2(2) `W_cp(r, p)` & Thm 2.5(3) `finite-step closure` -/

def coherentProjVec (r p : ℕ) : Fin (r + p) → ℝ := Fin.addCases (fun _ => 1) (fun _ => 0)
def privateProjVec (r p : ℕ) : Fin (r + p) → ℝ := Fin.addCases (fun _ => 0) (fun _ => 1)
def coherentProj (r p : ℕ) : SymMat (r + p) := diagSymMat (coherentProjVec r p)
def privateProj (r p : ℕ) : SymMat (r + p) := diagSymMat (privateProjVec r p)

/-- Canonical `(r, p)` coherent-vs-private Weyl family `W_cp(r, p)` (GR-4 Cor 2.2(2)). -/
def coherentPrivateTraceFree (r p : ℕ) : AlgCurvTensor (r + p) :=
  let P := coherentProj r p
  let Q := privateProj r p
  subCurv (addCurv (smulCurv ((p : ℝ) * ((p : ℝ) - 1)) (kulkarniNomizu P P))
                   (smulCurv ((r : ℝ) * ((r : ℝ) - 1)) (kulkarniNomizu Q Q)))
          (smulCurv (2 * ((r : ℝ) - 1) * ((p : ℝ) - 1)) (kulkarniNomizu P Q))

theorem coherentPrivateTraceFree_singleTrace_eq_zero (r p : ℕ) (j l : Fin (r + p)) :
    (singleTrace (coherentPrivateTraceFree r p).toSym2Bivector).val j l = 0 := by
  let P := coherentProj r p
  let Q := privateProj r p
  have htrP : matTrace P = (r : ℝ) := by
    dsimp [matTrace, P, coherentProj, diagSymMat, coherentProjVec]; simp [Fin.sum_univ_add]
  have htrQ : matTrace Q = (p : ℝ) := by
    dsimp [matTrace, Q, privateProj, diagSymMat, privateProjVec]; simp [Fin.sum_univ_add]
  have hpc_sq : ∀ x, coherentProjVec r p x * coherentProjVec r p x = coherentProjVec r p x := fun x =>
    Fin.addCases (fun _ => by simp [coherentProjVec]) (fun _ => by simp [coherentProjVec]) x
  have hqp_sq : ∀ x, privateProjVec r p x * privateProjVec r p x = privateProjVec r p x := fun x =>
    Fin.addCases (fun _ => by simp [privateProjVec]) (fun _ => by simp [privateProjVec]) x
  have hpcqp : ∀ x, coherentProjVec r p x * privateProjVec r p x = 0 := fun x =>
    Fin.addCases (fun _ => by simp [coherentProjVec, privateProjVec])
      (fun _ => by simp [coherentProjVec, privateProjVec]) x
  have hPP := diagSymMat_idem_mul_sum hpc_sq j l
  have hQQ := diagSymMat_idem_mul_sum hqp_sq j l
  have hPQ := diagSymMat_orth_mul_sum hpcqp j l
  dsimp [singleTrace, coherentPrivateTraceFree, subCurv, addCurv, smulCurv]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  change ((p : ℝ) * ((p : ℝ) - 1)) * (singleTrace (kulkarniNomizu P P).toSym2Bivector).val j l +
    ((r : ℝ) * ((r : ℝ) - 1)) * (singleTrace (kulkarniNomizu Q Q).toSym2Bivector).val j l -
    (2 * ((r : ℝ) - 1) * ((p : ℝ) - 1)) * (singleTrace (kulkarniNomizu P Q).toSym2Bivector).val j l = 0
  rw [singleTrace_kulkarniNomizu, singleTrace_kulkarniNomizu, singleTrace_kulkarniNomizu, htrP, htrQ]
  dsimp [P, Q, coherentProj, privateProj]; rw [hPP, hQQ, hPQ]; ring

theorem coherentPrivateTraceFree_normSq (r p : ℕ) :
    bivFrobNormSq (coherentPrivateTraceFree r p).toSym2Bivector =
      8 * (r : ℝ) * ((r : ℝ) - 1) * (p : ℝ) * ((p : ℝ) - 1) *
        ((r : ℝ) + (p : ℝ) - 1) * ((r : ℝ) + (p : ℝ) - 2) := by
  dsimp [bivFrobNormSq, coherentPrivateTraceFree, coherentProj, privateProj]
  simp only [bivFrobInner_sub_left, bivFrobInner_sub_right, bivFrobInner_add_left,
    bivFrobInner_add_right, bivFrobInner_smul_left, bivFrobInner_smul_right,
    bivFrobInner_diag_pair]
  simp [coherentProjVec, privateProjVec, Fin.sum_univ_add]; ring

/-- **`finite-step closure` (GR-4 Thm 2.5(3))**: Exact Quadratic Weyl Birth at `p = 2, r ≥ 2`. -/
theorem traceFree_quadratic_priv_birth_p2 {r : ℕ} (hr : 2 ≤ r) (ε : ℝ) :
    let d : Fin (r + 2) → ℝ := Fin.addCases (fun _ => 0) (fun k => if k = 0 then ε else -ε)
    let M : SymMat (r + 2) := diagSymMat d
    let T : AlgCurvTensor (r + 2) := smulCurv (1 / 2 : ℝ) (kulkarniNomizu M M)
    bivFrobNormSq (traceFreePart T).toSym2Bivector = 4 * ((r : ℝ) - 1) / ((r : ℝ) + 1) * ε ^ 4 := by
  intro d M T
  have hd2 : (∑ i : Fin (r + 2), d i * d i) = 2 * ε ^ 2 := by
    dsimp [d]; rw [Fin.sum_univ_add, Fin.sum_univ_two]; simp; ring
  have hd4 : (∑ i : Fin (r + 2), d i * d i * d i * d i) = 2 * ε ^ 4 := by
    dsimp [d]; rw [Fin.sum_univ_add, Fin.sum_univ_two]; simp; ring
  have htrM : matTrace M = 0 := by dsimp [matTrace, M, diagSymMat, d]; rw [Fin.sum_univ_add, Fin.sum_univ_two]; simp
  have hricT : ∀ j l : Fin (r + 2), (singleTrace T.toSym2Bivector).val j l = if j = l then -(d j ^ 2) else 0 := by
    intro j l; dsimp [singleTrace, T, smulCurv]; rw [← Finset.mul_sum]
    change (1 / 2 : ℝ) * (singleTrace (kulkarniNomizu M M).toSym2Bivector).val j l = _
    rw [singleTrace_kulkarniNomizu, htrM]
    dsimp [M]; simp_rw [Finset.sum_add_distrib, diagSymMat_mul_sum]
    by_cases hjl : j = l
    · simp [hjl, sq]; ring
    · simp [hjl]
  have hscalT : scalarCurv T.toSym2Bivector = -(2 * ε ^ 2) := by
    dsimp [scalarCurv, matTrace]; simp [hricT, sq, hd2]
  have hRic_norm : matFrobNormSq (singleTrace T.toSym2Bivector) = 2 * ε ^ 4 := by
    dsimp [matFrobNormSq, matFrobInner]; simp_rw [hricT, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simpa [pow_succ, mul_assoc] using hd4
  have hRic0_norm : matFrobNormSq (tracelessMat (singleTrace T.toSym2Bivector)) =
      2 * (r : ℝ) / ((r : ℝ) + 2) * ε ^ 4 := by
    have hdec := matFrobNormSq_decomp (by omega : 0 < r + 2) (singleTrace T.toSym2Bivector)
    rw [hRic_norm, show matTrace (singleTrace T.toSym2Bivector) = -(2 * ε ^ 2) from hscalT] at hdec
    have hr0 : (r : ℝ) + 2 ≠ 0 := by positivity
    push_cast at hdec; field_simp at hdec ⊢; linarith
  have hT_norm : bivFrobNormSq T.toSym2Bivector = 4 * ε ^ 4 := by
    dsimp [bivFrobNormSq, T]; rw [bivFrobInner_smul_left, bivFrobInner_smul_right]
    dsimp [M]; rw [bivFrobInner_diag_pair, hd2, hd4]; ring
  rw [traceFreePart_normSq_pythagoras (by omega : 3 ≤ r + 2) T, hT_norm, hscalT, hRic0_norm]
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
  have hrm : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [show ((r + 2 : ℕ) : ℝ) = (r : ℝ) + 2 from by push_cast; ring,
    show (r : ℝ) + 2 - 1 = (r : ℝ) + 1 from by ring, show (r : ℝ) + 2 - 2 = (r : ℝ) from by ring]
  field_simp; ring

end
end
end Paper.Library.RatchetFlow.ConesAndBregman.CoherentPrivateBlockSplit
