module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

/-!
# Paper.Chapters.Ch18_LimitPurgedCalculus.CarryCochainAlgebra

Pure algebraic carry cochain group over arbitrary commutative rings and ordered fields,
with no `Real` or analytic dependencies:
1. `CarryJet R d`, `carryOne`, `carryMul`, `carryInv`, and exact group laws over any
   `[CommRing R]`, together with both forms of `discrete_leibniz_coboundary`
   (scalar and `Matrix.vecMulVec` outer-product versions).
2. `K`-step Alexander–Whitney path cup product `carryPath` over `[CommRing R]`:
   `(carryPath g K).1 = ∑ i ∈ Finset.range K, g i` and
   `(carryPath g K).2 = ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range j, vecMulVec (g i) (g j)`.
3. Symmetric/skew cup decomposition (`symCup`, `skewCup`), Frobenius inner product
   `frobInner`, transpose symmetries, orthogonality `frobInner (symCup a b) (skewCup a b) = 0`,
   the exact commutator `carry_commutator_eq_two_skewCup`, and the Alexander–Whitney
   symmetric/skew path split over any `[Field F] [LinearOrder F] [IsStrictOrderedRing F]`.
4. Abelianization forgetful homomorphism `abelianize` annihilating the entire central kernel
   `{0} × Matrix (Fin d) (Fin d) R`, plus the concrete `ℚ` witness `noncomm_witness_over_Q`
   at `d = 2`.
-/

namespace Paper.Chapters.Ch18_LimitPurgedCalculus.CarryCochainAlgebra

open scoped BigOperators Matrix

@[expose] public section
set_option autoImplicit false

/-! ## Section 1 — Polymorphic Carry Cochain Group over `[CommRing R]` -/

/-- Truncated degree-2 carry jet `(g, C) ∈ R^d × M_{d×d}(R)` over a commutative ring `R`. -/
abbrev CarryJet (R : Type*) (d : ℕ) := (Fin d → R) × Matrix (Fin d) (Fin d) R

/-- Identity element `(0, 0)` of the carry cochain group. -/
def carryOne {R : Type*} [CommRing R] {d : ℕ} : CarryJet R d := (0, 0)

/-- Noncommutative carry multiplication:
`(a, A) * (b, B) = (a + b, A + B + a ⊗ b)`. -/
def carryMul {R : Type*} [CommRing R] {d : ℕ} (x y : CarryJet R d) : CarryJet R d :=
  (x.1 + y.1, x.2 + y.2 + Matrix.vecMulVec x.1 y.1)

/-- Exact two-sided inverse in the carry cochain group:
`(a, A)⁻¹ = (-a, -A + a ⊗ a)`. -/
def carryInv {R : Type*} [CommRing R] {d : ℕ} (x : CarryJet R d) : CarryJet R d :=
  (-x.1, -x.2 + Matrix.vecMulVec x.1 x.1)

/-- Associativity of `carryMul` over any `[CommRing R]`. -/
theorem carryMul_assoc {R : Type*} [CommRing R] {d : ℕ} (x y z : CarryJet R d) :
    carryMul (carryMul x y) z = carryMul x (carryMul y z) := by
  apply Prod.ext
  · funext i
    simp [carryMul, add_assoc]
  · ext i j
    simp [carryMul, Matrix.vecMulVec_apply]
    ring

/-- Right identity law for `carryMul` over any `[CommRing R]`. -/
theorem carryMul_one {R : Type*} [CommRing R] {d : ℕ} (x : CarryJet R d) :
    carryMul x carryOne = x := by
  apply Prod.ext
  · funext i
    simp [carryMul, carryOne]
  · ext i j
    simp [carryMul, carryOne]

/-- Left identity law for `carryMul` over any `[CommRing R]`. -/
theorem one_carryMul {R : Type*} [CommRing R] {d : ℕ} (x : CarryJet R d) :
    carryMul carryOne x = x := by
  apply Prod.ext
  · funext i
    simp [carryMul, carryOne]
  · ext i j
    simp [carryMul, carryOne]

/-- Right inverse law for `carryMul` over any `[CommRing R]`. -/
theorem carryMul_inv {R : Type*} [CommRing R] {d : ℕ} (x : CarryJet R d) :
    carryMul x (carryInv x) = carryOne := by
  apply Prod.ext
  · funext i
    simp [carryMul, carryInv, carryOne]
  · ext i j
    simp [carryMul, carryInv, carryOne]

/-- Left inverse law for `carryMul` over any `[CommRing R]`. -/
theorem inv_carryMul {R : Type*} [CommRing R] {d : ℕ} (x : CarryJet R d) :
    carryMul (carryInv x) x = carryOne := by
  apply Prod.ext
  · funext i
    simp [carryMul, carryInv, carryOne]
  · ext i j
    simp [carryMul, carryInv, carryOne]

/-- The kernel `{0} × M_{d×d}(R)` is central in the carry cochain group. -/
theorem carryMul_central_ker {R : Type*} [CommRing R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (x : CarryJet R d) :
    carryMul (0, M) x = carryMul x (0, M) := by
  apply Prod.ext
  · funext i
    simp [carryMul]
  · ext i j
    simp [carryMul, add_comm]

/-- Discrete Leibniz coboundary identity in both shifted and symmetric-plus-defect forms
over any `[CommRing R]`. -/
theorem discrete_leibniz_coboundary {R : Type*} [CommRing R] (f₀ f₁ g₀ g₁ : R) :
    f₁ * g₁ - f₀ * g₀ = (f₁ - f₀) * g₀ + f₁ * (g₁ - g₀) ∧
    f₁ * g₁ - f₀ * g₀ = (f₁ - f₀) * g₀ + f₀ * (g₁ - g₀) + (f₁ - f₀) * (g₁ - g₀) := by
  constructor <;> ring

/-- Vector outer-product (`Matrix.vecMulVec`) discrete Leibniz coboundary identity in both
shifted and defect-expanded forms over any `[CommRing R]`. -/
theorem discrete_leibniz_coboundary_vecMulVec {R : Type*} [CommRing R] {d : ℕ}
    (f₀ f₁ g₀ g₁ : Fin d → R) :
    Matrix.vecMulVec f₁ g₁ - Matrix.vecMulVec f₀ g₀ =
      Matrix.vecMulVec (f₁ - f₀) g₀ + Matrix.vecMulVec f₁ (g₁ - g₀) ∧
    Matrix.vecMulVec f₁ g₁ - Matrix.vecMulVec f₀ g₀ =
      Matrix.vecMulVec (f₁ - f₀) g₀ + Matrix.vecMulVec f₀ (g₁ - g₀) +
        Matrix.vecMulVec (f₁ - f₀) (g₁ - g₀) := by
  constructor
  · ext i j
    simp [Matrix.vecMulVec_apply]
    ring
  · ext i j
    simp [Matrix.vecMulVec_apply]
    ring

/-! ## Section 2 — `K`-Step Alexander–Whitney Path Cup Product over `[CommRing R]` -/

/-- Recursive `K`-step carry product along a sequence of increments `g : ℕ → Fin d → R`. -/
def carryPath {R : Type*} [CommRing R] {d : ℕ} (g : ℕ → Fin d → R) : ℕ → CarryJet R d
  | 0 => carryOne
  | K + 1 => carryMul (carryPath g K) (g K, 0)

@[simp]
theorem carryPath_zero {R : Type*} [CommRing R] {d : ℕ} (g : ℕ → Fin d → R) :
    carryPath g 0 = carryOne := rfl

@[simp]
theorem carryPath_succ {R : Type*} [CommRing R] {d : ℕ} (g : ℕ → Fin d → R) (K : ℕ) :
    carryPath g (K + 1) = carryMul (carryPath g K) (g K, 0) := rfl

/-- First component of `carryPath g K` equals the cumulative increment `∑_{i < K} g i`. -/
theorem carryPath_fst {R : Type*} [CommRing R] {d : ℕ} (g : ℕ → Fin d → R) (K : ℕ) :
    (carryPath g K).1 = ∑ i ∈ Finset.range K, g i := by
  induction K with
  | zero =>
      simp [carryPath, carryOne]
  | succ K ih =>
      simp [carryPath, carryMul, ih, Finset.sum_range_succ]

/-- Second component of `carryPath g K` equals the Alexander–Whitney 2-simplex path cup product
`∑_{j < K} ∑_{i < j} g i ⊗ g j`. -/
theorem carryPath_snd {R : Type*} [CommRing R] {d : ℕ} (g : ℕ → Fin d → R) (K : ℕ) :
    (carryPath g K).2 =
      ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range j, Matrix.vecMulVec (g i) (g j) := by
  induction K with
  | zero =>
      simp [carryPath, carryOne]
  | succ K ih =>
      ext p q
      simp only [carryPath_succ, carryMul, ih, carryPath_fst, add_zero, Matrix.add_apply,
        Matrix.vecMulVec_apply, Finset.sum_apply, Finset.sum_range_succ, Matrix.sum_apply,
        Finset.sum_mul]

/-- Combined Alexander–Whitney path cup product formula for `carryPath g K`. -/
theorem carryPath_eq_aw_cup {R : Type*} [CommRing R] {d : ℕ} (g : ℕ → Fin d → R) (K : ℕ) :
    carryPath g K =
      (∑ i ∈ Finset.range K, g i,
       ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range j, Matrix.vecMulVec (g i) (g j)) :=
  Prod.ext (carryPath_fst g K) (carryPath_snd g K)

/-! ## Section 3 — Symmetric/Skew Cup Decomposition & Commutator Holonomy -/

/-- Symmetric part of the outer product `a ⊗ b` over an ordered field `F`. -/
def symCup {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ}
    (a b : Fin d → F) : Matrix (Fin d) (Fin d) F :=
  (1 / 2 : F) • (Matrix.vecMulVec a b + Matrix.vecMulVec b a)

/-- Skew-symmetric part of the outer product `a ⊗ b` over an ordered field `F`. -/
def skewCup {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ}
    (a b : Fin d → F) : Matrix (Fin d) (Fin d) F :=
  (1 / 2 : F) • (Matrix.vecMulVec a b - Matrix.vecMulVec b a)

/-- Frobenius inner product on `d × d` matrices over any `[CommRing R]`. -/
def frobInner {R : Type*} [CommRing R] {d : ℕ} (A B : Matrix (Fin d) (Fin d) R) : R :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * B i j

/-- Decomposition of `Matrix.vecMulVec a b` into its symmetric and skew-symmetric cup parts. -/
theorem vecMulVec_eq_symCup_add_skewCup
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ}
    (a b : Fin d → F) :
    Matrix.vecMulVec a b = symCup a b + skewCup a b := by
  ext i j
  simp [symCup, skewCup, Matrix.vecMulVec_apply]
  ring

/-- `symCup a b` is symmetric under matrix transpose. -/
theorem symCup_transpose
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ}
    (a b : Fin d → F) :
    (symCup a b)ᵀ = symCup a b := by
  ext i j
  simp [symCup, Matrix.transpose_apply, Matrix.vecMulVec_apply]
  ring

/-- `skewCup a b` is skew-symmetric under matrix transpose. -/
theorem skewCup_transpose
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ}
    (a b : Fin d → F) :
    (skewCup a b)ᵀ = -skewCup a b := by
  ext i j
  simp [skewCup, Matrix.transpose_apply, Matrix.vecMulVec_apply]
  ring

/-- Any symmetric matrix and any skew-symmetric matrix are Frobenius-orthogonal over `F`. -/
theorem frobInner_eq_zero_of_sym_skew
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) F} (hA : Aᵀ = A) (hB : Bᵀ = -B) :
    frobInner A B = 0 := by
  have hswap : frobInner A B = -frobInner A B := by
    calc
      frobInner A B
          = ∑ i : Fin d, ∑ j : Fin d, A i j * B i j := rfl
      _ = ∑ j : Fin d, ∑ i : Fin d, A i j * B i j := Finset.sum_comm
      _ = ∑ j : Fin d, ∑ i : Fin d, A j i * (-B j i) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have hAij : A i j = A j i := by
              have h := congrFun (congrFun hA j) i
              simpa [Matrix.transpose_apply] using h
            have hBij : B i j = -B j i := by
              have h := congrFun (congrFun hB j) i
              simpa [Matrix.transpose_apply] using h
            rw [hAij, hBij]
      _ = -∑ j : Fin d, ∑ i : Fin d, A j i * B j i := by
            simp [mul_neg, Finset.sum_neg_distrib]
      _ = -frobInner A B := rfl
  have h2 : (2 : F) * frobInner A B = 0 := by
    calc
      (2 : F) * frobInner A B = frobInner A B + frobInner A B := by ring
      _ = -frobInner A B + frobInner A B := by rw [← hswap]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Frobenius orthogonality of `symCup a b` and `skewCup a b`. -/
theorem frobInner_symCup_skewCup_eq_zero
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ}
    (a b : Fin d → F) :
    frobInner (symCup a b) (skewCup a b) = 0 :=
  frobInner_eq_zero_of_sym_skew (symCup_transpose a b) (skewCup_transpose a b)

/-- First components of `carryMul x y` and `carryMul y x` coincide. -/
theorem carryMul_fst_comm {R : Type*} [CommRing R] {d : ℕ} (x y : CarryJet R d) :
    (carryMul x y).1 = (carryMul y x).1 := by
  funext i
  simp [carryMul, add_comm]

/-- Second components of `carryMul x y` and `carryMul y x` differ by `2 • skewCup x.1 y.1`. -/
theorem carryMul_snd_sub_swap
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ}
    (x y : CarryJet F d) :
    (carryMul x y).2 - (carryMul y x).2 = (2 : F) • skewCup x.1 y.1 := by
  ext i j
  simp [carryMul, skewCup, Matrix.vecMulVec_apply]
  ring

/-- Group commutator in `CarryJet F d` equals `(0, 2 • skewCup x.1 y.1)`. -/
theorem carry_commutator_eq_two_skewCup
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ}
    (x y : CarryJet F d) :
    carryMul (carryMul x y) (carryInv (carryMul y x)) = (0, (2 : F) • skewCup x.1 y.1) := by
  apply Prod.ext
  · funext i
    simp [carryMul, carryInv]
    ring
  · ext i j
    simp [carryMul, carryInv, skewCup, Matrix.vecMulVec_apply]
    ring

/-- Symmetric/skew decomposition of the `K`-step Alexander–Whitney path cup product,
together with Frobenius orthogonality of the accumulated symmetric and skew parts. -/
theorem carryPath_snd_sym_skew_split
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ}
    (g : ℕ → Fin d → F) (K : ℕ) :
    let S := ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range j, symCup (g i) (g j)
    let A := ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range j, skewCup (g i) (g j)
    (carryPath g K).2 = S + A ∧ Sᵀ = S ∧ Aᵀ = -A ∧ frobInner S A = 0 := by
  intro S A
  have hS : Sᵀ = S := by
    ext p q
    simp [S, Matrix.transpose_apply, Matrix.sum_apply, symCup, Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hA : Aᵀ = -A := by
    ext p q
    simp [A, Matrix.transpose_apply, Matrix.sum_apply, skewCup, Matrix.vecMulVec_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨?_, hS, hA, frobInner_eq_zero_of_sym_skew hS hA⟩
  rw [carryPath_snd]
  ext p q
  simp [S, A, Matrix.add_apply, Matrix.sum_apply, vecMulVec_eq_symCup_add_skewCup,
    Finset.sum_add_distrib]

/-- The symmetric part of the Alexander–Whitney path cup product equals half of the
total outer product minus the sum of single-step diagonal outer products. -/
theorem carryPath_sym_eq_half_total_sub_diag
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ}
    (g : ℕ → Fin d → F) (K : ℕ) :
    (∑ j ∈ Finset.range K, ∑ i ∈ Finset.range j, symCup (g i) (g j)) =
      (1 / 2 : F) •
        (Matrix.vecMulVec (carryPath g K).1 (carryPath g K).1 -
         ∑ i ∈ Finset.range K, Matrix.vecMulVec (g i) (g i)) := by
  induction K with
  | zero =>
      ext p q
      simp [carryPath, carryOne]
  | succ K ih =>
      ext p q
      have hih := congrFun (congrFun ih p) q
      have hcross :
          ∑ i ∈ Finset.range K, symCup (g i) (g K) p q =
            (1 / 2 : F) *
              ((∑ i ∈ Finset.range K, g i p) * g K q +
               g K p * (∑ i ∈ Finset.range K, g i q)) := by
        simp only [symCup, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
          smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [Finset.sum_range_succ, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, carryPath_fst,
        Matrix.vecMulVec_apply, Pi.add_apply, Finset.sum_apply] at hih ⊢
      rw [hih, hcross]
      ring

/-! ## Section 4 — Abelianization Forgetful Homomorphism & `ℚ` Witness at `d = 2` -/

/-- Abelianization forgetful projection `(g, C) ↦ g`, discarding the carry component. -/
def abelianize {R : Type*} [CommRing R] {d : ℕ} (x : CarryJet R d) : Fin d → R := x.1

/-- `abelianize` is a group homomorphism from `(CarryJet R d, carryMul)` to `(Fin d → R, +)`. -/
theorem abelianize_carryMul {R : Type*} [CommRing R] {d : ℕ} (x y : CarryJet R d) :
    abelianize (carryMul x y) = abelianize x + abelianize y := rfl

/-- `abelianize` maps `carryOne` to `0`. -/
theorem abelianize_carryOne {R : Type*} [CommRing R] {d : ℕ} :
    abelianize (carryOne (R := R) (d := d)) = 0 := rfl

/-- `abelianize` commutes with inversion. -/
theorem abelianize_carryInv {R : Type*} [CommRing R] {d : ℕ} (x : CarryJet R d) :
    abelianize (carryInv x) = -abelianize x := rfl

/-- The kernel of `abelianize` is precisely `{0} × Matrix (Fin d) (Fin d) R`. -/
theorem abelianize_ker_iff {R : Type*} [CommRing R] {d : ℕ} (x : CarryJet R d) :
    abelianize x = 0 ↔ x = (0, x.2) := by
  constructor
  · intro h
    exact Prod.ext h rfl
  · intro h
    exact congrArg Prod.fst h

/-- `abelianize` annihilates every carry commutator. -/
theorem abelianize_carry_commutator_eq_zero
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ}
    (x y : CarryJet F d) :
    abelianize (carryMul (carryMul x y) (carryInv (carryMul y x))) = 0 := by
  rw [carry_commutator_eq_two_skewCup]
  rfl

/-- `abelianize` collapses the Alexander–Whitney path cup product to the additive sum. -/
theorem abelianize_carryPath {R : Type*} [CommRing R] {d : ℕ}
    (g : ℕ → Fin d → R) (K : ℕ) :
    abelianize (carryPath g K) = ∑ i ∈ Finset.range K, g i :=
  carryPath_fst g K

/-- Concrete noncommutativity witness over `ℚ` at `d = 2` showing that `carryMul` is strictly
noncommutative and has a nonzero skew commutator that `abelianize` collapses to equality. -/
theorem noncomm_witness_over_Q :
    let e₀ : Fin 2 → ℚ := ![1, 0]
    let e₁ : Fin 2 → ℚ := ![0, 1]
    let x : CarryJet ℚ 2 := (e₀, 0)
    let y : CarryJet ℚ 2 := (e₁, 0)
    carryMul x y ≠ carryMul y x ∧
    skewCup x.1 y.1 ≠ 0 ∧
    carryMul (carryMul x y) (carryInv (carryMul y x)) ≠ carryOne ∧
    abelianize (carryMul x y) = abelianize (carryMul y x) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun (congrArg Prod.snd h) 0) 1
    simp [carryMul] at h01
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [skewCup] at h01
  · intro h
    rw [carry_commutator_eq_two_skewCup] at h
    have h01 := congrFun (congrFun (congrArg Prod.snd h) 0) 1
    simp [carryOne, skewCup] at h01
  · funext i
    fin_cases i <;> simp [abelianize, carryMul]

end

end Paper.Chapters.Ch18_LimitPurgedCalculus.CarryCochainAlgebra
