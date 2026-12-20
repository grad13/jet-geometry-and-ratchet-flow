module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Paper.Chapters.Ch18_LimitPurgedCalculus.OrderedFieldBorelSchur

Purely algebraic, zero-`Real`, zero-limit ordered-field formalization over any
`[Field F] [LinearOrder F] [IsStrictOrderedRing F]` (instantiated at non-complete `ℚ`):
1. **Split-Borel unipotent shear invariance & rational `LDLᵀ` SOS**:
   `schurPivot`, `quadForm_two_eq_rational_sos`, `quadForm_two_pos_of_schur`,
   `det_two_eq_mul_schurPivot`, `split_borel_unipotent_shear_invariance`.
2. **Ordered-field polynomial & `2 × 2` matrix AM–GM** (zero square roots, zero eigenvalues):
   `ordered_field_poly_amgm_fin`, `ordered_field_matrix_amgm_two`.
3. **Causal cone compression semigroup vs. reversible Cayley–Lorentz group & `r ≥ 2` boundary**:
   `cayleyLorentz`, `cayleyLorentz_det_and_minkowski`, `causal_cone_compression_semigroup`,
   `anisotropic_noncommutative_conjugation_amplification`.
4. **Non-complete `ℚ` witness**: `rat_ordered_field_borel_schur_witness`.
-/

namespace Paper.Chapters.Ch18_LimitPurgedCalculus.OrderedFieldBorelSchur

open Matrix
open scoped BigOperators Matrix

@[expose] public section
set_option autoImplicit false

/-! ## Section 1 — Split-Borel Unipotent Annihilation & Rational `LDLᵀ` SOS -/

/-- Exact rational Schur pivot `G₁₁ - G₁₀² / G₀₀` of a `2 × 2` matrix over any ordered field `F`. -/
def schurPivot {F : Type*} [Field F] (G : Matrix (Fin 2) (Fin 2) F) : F :=
  G 1 1 - G 1 0 ^ 2 / G 0 0

/-- Exact rational `LDLᵀ` sum-of-squares completion for a symmetric `2 × 2` matrix over `F`. -/
theorem quadForm_two_eq_rational_sos {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : Matrix (Fin 2) (Fin 2) F) (hSym : G 0 1 = G 1 0) (h00 : G 0 0 ≠ 0) (u : Fin 2 → F) :
    u ⬝ᵥ (G *ᵥ u) = G 0 0 * (u 0 + (G 0 1 / G 0 0) * u 1) ^ 2 + schurPivot G * u 1 ^ 2 := by
  unfold schurPivot
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hSym]
  field_simp [h00]
  ring

/-- Strict positivity of a symmetric `2 × 2` quadratic form from rational Schur pivots alone. -/
theorem quadForm_two_pos_of_schur {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : Matrix (Fin 2) (Fin 2) F) (hSym : G 0 1 = G 1 0)
    (h00 : 0 < G 0 0) (hS : 0 < schurPivot G) {u : Fin 2 → F} (hu : u ≠ 0) :
    0 < u ⬝ᵥ (G *ᵥ u) := by
  rw [quadForm_two_eq_rational_sos G hSym h00.ne' u]
  by_cases h1 : u 1 = 0
  · have h0 : u 0 ≠ 0 := by
      intro h0'
      apply hu
      ext i
      fin_cases i
      · exact h0'
      · exact h1
    simp only [h1, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_pos h00 (sq_pos_of_ne_zero h0)
  · have hnn0 : 0 ≤ G 0 0 * (u 0 + (G 0 1 / G 0 0) * u 1) ^ 2 :=
      mul_nonneg h00.le (sq_nonneg _)
    have hpos1 : 0 < schurPivot G * u 1 ^ 2 :=
      mul_pos hS (sq_pos_of_ne_zero h1)
    linarith

/-- Determinant factorization `det G = G₀₀ · schurPivot G` for symmetric `2 × 2` matrices over `F`. -/
theorem det_two_eq_mul_schurPivot {F : Type*} [Field F]
    (G : Matrix (Fin 2) (Fin 2) F) (hSym : G 0 1 = G 1 0) (h00 : G 0 0 ≠ 0) :
    G.det = G 0 0 * schurPivot G := by
  rw [Matrix.det_fin_two, hSym]
  unfold schurPivot
  field_simp [h00]

/-- **Split-Borel Unipotent Shear Invariance**: under congruence by any lower-triangular
`L = !![d₀, 0; β, d₁]` with `d₀ ≠ 0`, the unipotent shear parameter `β : F` cancels identically
from the leading entry, the rational Schur pivot, and the determinant. -/
theorem split_borel_unipotent_shear_invariance
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (G : Matrix (Fin 2) (Fin 2) F) (hSym : G 0 1 = G 1 0) (h00 : G 0 0 ≠ 0)
    (d₀ β d₁ : F) (hd₀ : d₀ ≠ 0) :
    let L : Matrix (Fin 2) (Fin 2) F := !![d₀, (0 : F); β, d₁]
    (L * G * Lᵀ) 0 0 = d₀ ^ 2 * G 0 0 ∧
      schurPivot (L * G * Lᵀ) = d₁ ^ 2 * schurPivot G ∧
      (L * G * Lᵀ).det = (d₀ * d₁) ^ 2 * G.det := by
  intro L
  have h00' : (L * G * Lᵀ) 0 0 = d₀ ^ 2 * G 0 0 := by
    simp [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  have h10' : (L * G * Lᵀ) 1 0 = d₀ * (β * G 0 0 + d₁ * G 1 0) := by
    simp [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  have h11' : (L * G * Lᵀ) 1 1 = β ^ 2 * G 0 0 + 2 * β * d₁ * G 1 0 + d₁ ^ 2 * G 1 1 := by
    simp [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      hSym]
    ring
  have hS' : schurPivot (L * G * Lᵀ) = d₁ ^ 2 * schurPivot G := by
    unfold schurPivot
    rw [h11', h10', h00']
    field_simp [h00, hd₀]
    ring
  have hdetL : L.det = d₀ * d₁ := by
    simp [L, Matrix.det_fin_two]
  have hdet' : (L * G * Lᵀ).det = (d₀ * d₁) ^ 2 * G.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetL]
    ring
  exact ⟨h00', hS', hdet'⟩

/-! ## Section 2 — Ordered-Field Polynomial & `2 × 2` Matrix AM–GM -/

private lemma bernoulli_pow {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {h : F} (hh : -1 ≤ h) :
    ∀ n : ℕ, 1 + (n : F) * h ≤ (1 + h) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_pow hh n
    have hquad : 0 ≤ (n : F) * h ^ 2 := mul_nonneg (Nat.cast_nonneg (α := F) n) (sq_nonneg h)
    calc 1 + ((n + 1 : ℕ) : F) * h
        = 1 + (n : F) * h + h := by push_cast; ring
      _ ≤ (1 + (n : F) * h) * (1 + h) := by linarith
      _ ≤ (1 + h) ^ n * (1 + h) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + h) ^ (n + 1) := by rw [pow_succ]

/-- **Ordered-Field Polynomial AM–GM** for any finite tuple over `[Field F] [LinearOrder F]
[IsStrictOrderedRing F]` (zero square roots, zero logarithms, zero completeness). -/
theorem ordered_field_poly_amgm_fin {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ∀ {r : ℕ} (x : Fin r → F), (∀ i, 0 ≤ x i) →
      (r : F) ^ r * ∏ i : Fin r, x i ≤ (∑ i : Fin r, x i) ^ r
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | n + 2, x, hx => by
    let r := n + 1
    let a := x 0
    let y : Fin r → F := fun i => x i.succ
    let S := ∑ i : Fin r, y i
    let P := ∏ i : Fin r, y i
    have hr_pos : (0 : F) < (r : F) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hr1_pos : (0 : F) < ((r + 1 : ℕ) : F) := Nat.cast_pos.mpr (Nat.succ_pos r)
    have hy_nn : ∀ i, 0 ≤ y i := fun i => hx i.succ
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hy_nn i
    have hsum : ∑ i : Fin (n + 2), x i = a + S := Fin.sum_univ_succ x
    have hprod : ∏ i : Fin (n + 2), x i = a * P := Fin.prod_univ_succ x
    rw [hsum, hprod]
    change ((r + 1 : ℕ) : F) ^ (r + 1) * (a * P) ≤ (a + S) ^ (r + 1)
    rcases hS_nn.eq_or_lt with hS0 | hS_pos
    · have hy0 : y ⟨0, Nat.zero_lt_succ n⟩ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy_nn i).mp hS0.symm _ (Finset.mem_univ _)
      have hP0 : P = 0 := Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.zero_lt_succ n⟩) hy0
      rw [hP0, mul_zero, mul_zero]
      exact pow_nonneg (by linarith [hx 0]) _
    · let m := S / (r : F)
      have hm_pos : 0 < m := div_pos hS_pos hr_pos
      let h := (a / m - 1) / ((r + 1 : ℕ) : F)
      have ha_nn : 0 ≤ a := hx 0
      have hh_ge : -1 ≤ h := by
        have hnum : -((r + 1 : ℕ) : F) ≤ a / m - 1 := by
          have : (0 : F) ≤ a / m := div_nonneg ha_nn hm_pos.le
          push_cast
          linarith
        exact (le_div_iff₀ hr1_pos).mpr (by linarith)
      have hbern : a / m ≤ (1 + h) ^ (r + 1) := by
        have hb := bernoulli_pow hh_ge (r + 1)
        have hlin : 1 + ((r + 1 : ℕ) : F) * h = a / m := by
          dsimp [h]
          rw [mul_div_cancel₀ _ hr1_pos.ne']
          ring
        rwa [hlin] at hb
      have h1h : 1 + h = (a + S) / (((r + 1 : ℕ) : F) * m) := by
        have hmS : (r : F) * m = S := by dsimp [m]; rw [mul_div_cancel₀ _ hr_pos.ne']
        dsimp [h]
        field_simp [hr1_pos.ne', hm_pos.ne']
        push_cast
        linarith
      have hstep : a * m ^ r ≤ ((a + S) / ((r + 1 : ℕ) : F)) ^ (r + 1) := by
        rw [h1h] at hbern
        calc a * m ^ r = a / m * m ^ (r + 1) := by
              rw [pow_succ' m r, ← mul_assoc, div_mul_cancel₀ _ hm_pos.ne']
          _ ≤ ((a + S) / (((r + 1 : ℕ) : F) * m)) ^ (r + 1) * m ^ (r + 1) :=
              mul_le_mul_of_nonneg_right hbern (pow_nonneg hm_pos.le _)
          _ = ((a + S) / ((r + 1 : ℕ) : F)) ^ (r + 1) := by
              rw [div_pow, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_pos hm_pos _).ne', ← div_pow]
      have hP_le : P ≤ m ^ r := by
        dsimp [m]
        rw [div_pow, le_div_iff₀ (pow_pos hr_pos r), mul_comm]
        exact ordered_field_poly_amgm_fin y hy_nn
      have hfin : a * P ≤ ((a + S) / ((r + 1 : ℕ) : F)) ^ (r + 1) :=
        (mul_le_mul_of_nonneg_left hP_le ha_nn).trans hstep
      have hmul := mul_le_mul_of_nonneg_left hfin (pow_nonneg hr1_pos.le (r + 1))
      rw [div_pow, mul_div_cancel₀ _ (pow_pos hr1_pos (r + 1)).ne'] at hmul
      exact hmul

/-- **Ordered-Field `2 × 2` Matrix AM–GM** proved solely via rational `LDLᵀ` factorization
and `ordered_field_poly_amgm_fin` at `r = 2` (zero square roots, zero eigenvalues, zero `Real`). -/
theorem ordered_field_matrix_amgm_two
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (A B : Matrix (Fin 2) (Fin 2) F)
    (hASym : A 0 1 = A 1 0) (hBSym : B 0 1 = B 1 0)
    (hA00 : 0 < A 0 0) (hAS : 0 < schurPivot A)
    (hB00 : 0 < B 0 0) (hBS : 0 < schurPivot B) :
    4 * A.det * B.det ≤ (Matrix.trace (A * B)) ^ 2 := by
  let L : Matrix (Fin 2) (Fin 2) F := !![(1 : F), 0; A 1 0 / A 0 0, 1]
  let D : Matrix (Fin 2) (Fin 2) F := !![A 0 0, 0; 0, schurPivot A]
  let C : Matrix (Fin 2) (Fin 2) F := Lᵀ * B * L
  have hA_fac : A = L * D * Lᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, D, schurPivot, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hASym]
    · field_simp [hA00.ne']
    · field_simp [hA00.ne']
    · field_simp [hA00.ne']; ring
  have htr : Matrix.trace (A * B) = A 0 0 * C 0 0 + schurPivot A * C 1 1 := by
    calc Matrix.trace (A * B)
        = Matrix.trace (L * D * Lᵀ * B) := by rw [hA_fac]
      _ = Matrix.trace (L * (D * Lᵀ * B)) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace ((D * Lᵀ * B) * L) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (D * C) := by simp [C, Matrix.mul_assoc]
      _ = A 0 0 * C 0 0 + schurPivot A * C 1 1 := by
            simp [D, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hCSym : C 0 1 = C 1 0 := by
    simp [C, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hBSym]
    ring
  have hC00_pos : 0 < C 0 0 := by
    let v0 : Fin 2 → F := ![1, A 1 0 / A 0 0]
    have hv0 : v0 ≠ 0 := fun h => by
      have := congr_fun h 0
      simp [v0] at this
    have heq : C 0 0 = v0 ⬝ᵥ (B *ᵥ v0) := by
      simp [C, L, v0, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two]
      ring
    rw [heq]
    exact quadForm_two_pos_of_schur B hBSym hB00 hBS hv0
  have hC11_pos : 0 < C 1 1 := by
    let v1 : Fin 2 → F := ![0, 1]
    have hv1 : v1 ≠ 0 := fun h => by
      have := congr_fun h 1
      simp [v1] at this
    have heq : C 1 1 = v1 ⬝ᵥ (B *ᵥ v1) := by
      simp [C, L, v1, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two]
    rw [heq]
    exact quadForm_two_pos_of_schur B hBSym hB00 hBS hv1
  have hdetL : L.det = 1 := by simp [L, Matrix.det_fin_two]
  have hdetC : C.det = B.det := by
    dsimp [C]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetL]
    ring
  have hdetC_le : C.det ≤ C 0 0 * C 1 1 := by
    rw [Matrix.det_fin_two, hCSym]
    linarith [sq_nonneg (C 1 0)]
  have hdetA : A.det = A 0 0 * schurPivot A :=
    det_two_eq_mul_schurPivot A hASym hA00.ne'
  have hdetA_pos : 0 < A.det := by rw [hdetA]; exact mul_pos hA00 hAS
  let s : Fin 2 → F := ![A 0 0 * C 0 0, schurPivot A * C 1 1]
  have hs_nn : ∀ i : Fin 2, 0 ≤ s i := by
    intro i
    fin_cases i
    · exact (mul_pos hA00 hC00_pos).le
    · exact (mul_pos hAS hC11_pos).le
  have hamgm2 : 4 * (s 0 * s 1) ≤ (s 0 + s 1) ^ 2 := by
    have h := ordered_field_poly_amgm_fin s hs_nn
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, Nat.cast_ofNat] at h
    linarith
  rw [htr, ← hdetC]
  calc 4 * A.det * C.det
      ≤ 4 * A.det * (C 0 0 * C 1 1) := mul_le_mul_of_nonneg_left hdetC_le (by linarith)
    _ = 4 * (s 0 * s 1) := by rw [hdetA]; dsimp [s]; ring
    _ ≤ (s 0 + s 1) ^ 2 := hamgm2

/-! ## Section 3 — Causal Cone Compression Semigroup vs. Reversible Group & `r ≥ 2` Boundary -/

/-- Rational Cayley–Lorentz boost matrix over any field `F` (zero `cosh`, zero `sinh`, zero `Real`). -/
def cayleyLorentz {F : Type*} [Field F] (u : F) : Matrix (Fin 2) (Fin 2) F :=
  (1 / (1 - u ^ 2)) • !![1 + u ^ 2, 2 * u; 2 * u, 1 + u ^ 2]

/-- Every non-singular rational Cayley–Lorentz boost has unit determinant and preserves the
Minkowski quadratic form `w² - a²` identically over `F`. -/
theorem cayleyLorentz_det_and_minkowski {F : Type*} [Field F]
    (u a w : F) (hu : 1 - u ^ 2 ≠ 0) :
    let v' := cayleyLorentz u *ᵥ ![a, w]
    (cayleyLorentz u).det = 1 ∧ v' 1 ^ 2 - v' 0 ^ 2 = w ^ 2 - a ^ 2 := by
  intro v'
  refine ⟨?_, ?_⟩
  · simp [cayleyLorentz, Matrix.det_fin_two]
    field_simp [hu]
    ring
  · dsimp [v']
    simp [cayleyLorentz, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hu]
    ring

/-- **Causal Cone Compression Semigroup vs. Reversible Lorentz Group**:
for any `0 < s < 1` in `F`, `S = !![1, s; s, 1]` has `det S = 1 - s² ∈ (0, 1)` and strictly
contracts the Minkowski form `w'² - a'² = (1 - s²)(w² - a²)`, whereas every rational
Cayley–Lorentz boost (`1 - u² ≠ 0`) and every unit-determinant Lorentz matrix
(`c² - sh² = 1`) preserves `w² - a²` identically. -/
theorem causal_cone_compression_semigroup
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a w s : F) (hs0 : 0 < s) (hs1 : s < 1) :
    let S : Matrix (Fin 2) (Fin 2) F := !![(1 : F), s; s, 1]
    let a' := a + s * w
    let w' := w + s * a
    S.det = 1 - s ^ 2 ∧ 0 < S.det ∧ S.det < 1 ∧
      w' ^ 2 - a' ^ 2 = (1 - s ^ 2) * (w ^ 2 - a ^ 2) ∧
      (∀ u : F, 1 - u ^ 2 ≠ 0 →
        let v' := cayleyLorentz u *ᵥ ![a, w]
        (cayleyLorentz u).det = 1 ∧ v' 1 ^ 2 - v' 0 ^ 2 = w ^ 2 - a ^ 2) ∧
      (∀ c sh : F, c ^ 2 - sh ^ 2 = 1 →
        let M : Matrix (Fin 2) (Fin 2) F := !![c, sh; sh, c]
        M.det = 1 ∧ (c * w + sh * a) ^ 2 - (c * a + sh * w) ^ 2 = w ^ 2 - a ^ 2) := by
  intro S a' w'
  have hdet : S.det = 1 - s ^ 2 := by
    simp [S, Matrix.det_fin_two]
    ring
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs0
  have hs2_lt : s ^ 2 < 1 := by
    have : s * s < 1 * 1 := mul_lt_mul'' hs1 hs1 hs0.le hs0.le
    simpa [sq] using this
  have hmink : w' ^ 2 - a' ^ 2 = (1 - s ^ 2) * (w ^ 2 - a ^ 2) := by
    dsimp [a', w']
    ring
  refine ⟨hdet, by linarith, by linarith, hmink, ?_, ?_⟩
  · intro u hu
    exact cayleyLorentz_det_and_minkowski u a w hu
  · intro c sh hLorentz M
    refine ⟨?_, ?_⟩
    · simp [M, Matrix.det_fin_two]
      simpa [sq] using hLorentz
    · calc (c * w + sh * a) ^ 2 - (c * a + sh * w) ^ 2
          = (c ^ 2 - sh ^ 2) * (w ^ 2 - a ^ 2) := by ring
        _ = 1 * (w ^ 2 - a ^ 2) := by rw [hLorentz]
        _ = w ^ 2 - a ^ 2 := one_mul _

/-- **Rank `r ≥ 2` Anisotropic Non-Commutative Conjugation Amplification**:
for `2 < L` in `F`, conjugating the symmetric orthogonal projection `K = (1/2) 11ᵀ` (`Kᵀ = K`,
`K² = K`) by `R = diag(L, 1)` amplifies `e₂` to squared norm `(L / 2)² + 1 / 4 > 1`, whereas at
rank `r = 1` scalar conjugation always commutes identically (`r_s * k_s * r_s⁻¹ = k_s`). -/
theorem anisotropic_noncommutative_conjugation_amplification
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (L : F) (hL : 2 < L) :
    let R : Matrix (Fin 2) (Fin 2) F := !![L, (0 : F); 0, 1]
    let R_inv : Matrix (Fin 2) (Fin 2) F := !![L⁻¹, (0 : F); 0, 1]
    let K : Matrix (Fin 2) (Fin 2) F := !![(1 / 2 : F), 1 / 2; 1 / 2, 1 / 2]
    let e₂ : Fin 2 → F := ![0, 1]
    R * R_inv = 1 ∧ R_inv * R = 1 ∧
      Kᵀ = K ∧ K * K = K ∧
      R * K * R_inv = !![(1 / 2 : F), L / 2; 1 / (2 * L), 1 / 2] ∧
      (R * K * R_inv) *ᵥ e₂ = ![L / 2, 1 / 2] ∧
      ((R * K * R_inv) *ᵥ e₂) ⬝ᵥ ((R * K * R_inv) *ᵥ e₂) = (L / 2) ^ 2 + 1 / 4 ∧
      1 < (L / 2) ^ 2 + 1 / 4 ∧
      (∀ r_s k_s : F, r_s ≠ 0 → r_s * k_s * r_s⁻¹ = k_s) := by
  intro R R_inv K e₂
  have h2_pos : (0 : F) < 2 := by norm_num
  have hL_pos : 0 < L := lt_trans h2_pos hL
  have hL0 : L ≠ 0 := hL_pos.ne'
  have h20 : (2 : F) ≠ 0 := h2_pos.ne'
  have hRRi : R * R_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, R_inv, Matrix.mul_apply, Fin.sum_univ_two, hL0]
  have hRiR : R_inv * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, R_inv, Matrix.mul_apply, Fin.sum_univ_two, hL0]
  have hKsym : Kᵀ = K := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, Matrix.transpose_apply]
  have hKidem : K * K = K := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hconj : R * K * R_inv = !![(1 / 2 : F), L / 2; 1 / (2 * L), 1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, K, R_inv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hL0, h20]
  have hvec : (R * K * R_inv) *ᵥ e₂ = ![L / 2, 1 / 2] := by
    rw [hconj]
    ext i
    fin_cases i <;> simp [e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnorm : ((R * K * R_inv) *ᵥ e₂) ⬝ᵥ ((R * K * R_inv) *ᵥ e₂) = (L / 2) ^ 2 + 1 / 4 := by
    rw [hvec]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have hhalf_gt : 1 < L / 2 := (one_lt_div h2_pos).mpr hL
  have hsq_gt : 1 < (L / 2) ^ 2 := by
    have : 1 * 1 < (L / 2) * (L / 2) :=
      mul_lt_mul'' hhalf_gt hhalf_gt (by norm_num) (by norm_num)
    simpa [sq] using this
  have hamp : 1 < (L / 2) ^ 2 + 1 / 4 := by linarith
  have hcomm : ∀ r_s k_s : F, r_s ≠ 0 → r_s * k_s * r_s⁻¹ = k_s := by
    intro r_s k_s hr
    field_simp [hr]
  exact ⟨hRRi, hRiR, hKsym, hKidem, hconj, hvec, hnorm, hamp, hcomm⟩

/-! ## Section 4 — Concrete Witness over Non-Complete Ordered Field `ℚ` -/

/-- Instantiation confirming all results hold over the non-Cauchy-complete ordered field `ℚ`. -/
theorem rat_ordered_field_borel_schur_witness :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![2, 1; 1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℚ := !![3, -1; -1, 1]
    4 * A.det * B.det ≤ (Matrix.trace (A * B)) ^ 2 ∧
      ((27 : ℚ) * ∏ i : Fin 3, (![1, 4, 9] : Fin 3 → ℚ) i ≤
        (∑ i : Fin 3, (![1, 4, 9] : Fin 3 → ℚ) i) ^ 3) ∧
      ((cayleyLorentz (1 / 3 : ℚ)).det = 1 ∧
        ((cayleyLorentz (1 / 3 : ℚ) *ᵥ ![(1 : ℚ), 3]) 1) ^ 2 -
          ((cayleyLorentz (1 / 3 : ℚ) *ᵥ ![(1 : ℚ), 3]) 0) ^ 2 = (3 : ℚ) ^ 2 - 1 ^ 2) ∧
      (1 : ℚ) < ((4 : ℚ) / 2) ^ 2 + 1 / 4 := by
  intro A B
  have hA : 4 * A.det * B.det ≤ (Matrix.trace (A * B)) ^ 2 :=
    ordered_field_matrix_amgm_two A B
      (by simp [A]) (by simp [B])
      (by norm_num [A]) (by norm_num [A, schurPivot])
      (by norm_num [B]) (by norm_num [B, schurPivot])
  have hP : (27 : ℚ) * ∏ i : Fin 3, (![1, 4, 9] : Fin 3 → ℚ) i ≤
      (∑ i : Fin 3, (![1, 4, 9] : Fin 3 → ℚ) i) ^ 3 := by
    have h := ordered_field_poly_amgm_fin (![1, 4, 9] : Fin 3 → ℚ)
      (fun i => by fin_cases i <;> norm_num)
    norm_num at h
    exact h
  have hC := cayleyLorentz_det_and_minkowski (1 / 3 : ℚ) 1 3 (by norm_num)
  have hN := (anisotropic_noncommutative_conjugation_amplification (4 : ℚ) (by norm_num)).2.2.2.2.2.2.2.1
  exact ⟨hA, hP, hC, hN⟩

end
end Paper.Chapters.Ch18_LimitPurgedCalculus.OrderedFieldBorelSchur
