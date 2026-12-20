module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
import Mathlib.Tactic

/-!
# Paper.Library.JetGeometry.Jet2Monoid — 2-Jet Composition Monoid, Half-Adder Group & Part A/B Forms

Reusable algebraic primitives for Chapter 2:
- `Jet2`, `idJet2`, `compJet2`, `chainJet2`, `linSeg` and their associativity / collapse lemmas;
- `HalfAdder`, `mulHA`, `oneHA`, `invHA`, `commHA`, `symPart`, `skewPart`, `frobInner` and
  Frobenius orthogonality lemmas;
- `partA`, `partB`, `totalHessian`, and `partB_eq_zero_of_linear_model`.
-/

namespace Paper.Library.JetGeometry.Jet2Monoid

open Matrix Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: 2-Jet Composition Monoid & Linear Transport Segments -/

/-- A 2-jet `(J, Q)` from `V` to `W` consisting of a linear first jet `J` and a bilinear
second jet `Q`. -/
structure Jet2 (V W : Type*) [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W] where
  J : V →ₗ[ℝ] W
  Q : V →ₗ[ℝ] V →ₗ[ℝ] W

lemma jet2_ext {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W]
    {a b : Jet2 V W} (hJ : a.J = b.J) (hQ : a.Q = b.Q) : a = b := by
  cases a
  cases b
  cases hJ
  cases hQ
  rfl

/-- Identity 2-jet `(LinearMap.id, 0)` on `V`. -/
def idJet2 (V : Type*) [AddCommGroup V] [Module ℝ V] : Jet2 V V where
  J := LinearMap.id
  Q := 0

/-- Chain-rule 2-jet composition:
`(J₂, Q₂) ∘₂ (J₁, Q₁) = (J₂ ∘ J₁, (u, v) ↦ Q₂(J₁ u, J₁ v) + J₂(Q₁(u, v)))`. -/
def compJet2 {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (a : Jet2 V W) (b : Jet2 U V) : Jet2 U W where
  J := a.J.comp b.J
  Q :=
    { toFun := fun u =>
        { toFun := fun v => a.Q (b.J u) (b.J v) + a.J (b.Q u v)
          map_add' := fun v₁ v₂ => by
            simp only [map_add]
            abel
          map_smul' := fun c v => by
            simp only [map_smul, RingHom.id_apply, smul_add] }
      map_add' := fun u₁ u₂ => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
        abel
      map_smul' := fun c u => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          RingHom.id_apply, smul_add] }

@[simp] lemma compJet2_J {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (a : Jet2 V W) (b : Jet2 U V) :
    (compJet2 a b).J = a.J.comp b.J := rfl

@[simp] lemma compJet2_Q {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (a : Jet2 V W) (b : Jet2 U V) (u v : U) :
    (compJet2 a b).Q u v = a.Q (b.J u) (b.J v) + a.J (b.Q u v) := rfl

lemma compJet2_assoc {U V W Z : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℝ U] [Module ℝ V] [Module ℝ W] [Module ℝ Z]
    (c : Jet2 W Z) (b : Jet2 V W) (a : Jet2 U V) :
    compJet2 c (compJet2 b a) = compJet2 (compJet2 c b) a := by
  apply jet2_ext
  · ext u; rfl
  · ext u v
    simp only [compJet2_Q, compJet2_J, LinearMap.comp_apply, map_add]
    abel

lemma compJet2_id_left {U V : Type*}
    [AddCommGroup U] [AddCommGroup V] [Module ℝ U] [Module ℝ V]
    (a : Jet2 U V) : compJet2 (idJet2 V) a = a := by
  apply jet2_ext
  · ext u; rfl
  · ext u v; simp [idJet2]

lemma compJet2_id_right {U V : Type*}
    [AddCommGroup U] [AddCommGroup V] [Module ℝ U] [Module ℝ V]
    (a : Jet2 U V) : compJet2 a (idJet2 U) = a := by
  apply jet2_ext
  · ext u; rfl
  · ext u v; simp [idJet2]

/-- Composite 2-jet of the first `L` layers `layers 0, …, layers (L - 1)`. -/
def chainJet2 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (layers : ℕ → Jet2 V V) : ℕ → Jet2 V V
  | 0 => idJet2 V
  | L + 1 => compJet2 (layers L) (chainJet2 layers L)

/-- Linear Jacobian segment `P_{a+k-1, a} = J_{a+k-1} ∘ ⋯ ∘ J_a` (`id` when `k = 0`). -/
def linSeg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (layers : ℕ → Jet2 V V) (a : ℕ) : ℕ → (V →ₗ[ℝ] V)
  | 0 => LinearMap.id
  | k + 1 => (layers (a + k)).J.comp (linSeg layers a k)

lemma chainJet2_J {V : Type*} [AddCommGroup V] [Module ℝ V]
    (layers : ℕ → Jet2 V V) (L : ℕ) :
    (chainJet2 layers L).J = linSeg layers 0 L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [chainJet2, compJet2_J, linSeg, zero_add, ih]

lemma chainJet2_Q {V : Type*} [AddCommGroup V] [Module ℝ V]
    (layers : ℕ → Jet2 V V) (L : ℕ) (u v : V) :
    (chainJet2 layers L).Q u v =
      ∑ l ∈ Finset.range L,
        linSeg layers (l + 1) (L - (l + 1))
          ((layers l).Q (linSeg layers 0 l u) (linSeg layers 0 l v)) := by
  induction L with
  | zero => simp [chainJet2, idJet2]
  | succ L ih =>
    rw [Finset.sum_range_succ]
    simp only [chainJet2, compJet2_Q, ih, chainJet2_J]
    rw [map_sum]
    have htail : linSeg layers (L + 1) (L + 1 - (L + 1))
        ((layers L).Q (linSeg layers 0 L u) (linSeg layers 0 L v)) =
        (layers L).Q (linSeg layers 0 L u) (linSeg layers 0 L v) := by
      simp [linSeg]
    rw [htail, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl_lt : l < L := Finset.mem_range.mp hl
    have hsub : L + 1 - (l + 1) = (L - (l + 1)) + 1 := by omega
    have hadd : l + 1 + (L - (l + 1)) = L := by omega
    rw [hsub]
    simp only [linSeg, LinearMap.comp_apply, hadd]

lemma linSeg_eq_zero_of_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (layers : ℕ → Jet2 V V) {a l₀ l : ℕ} (hle : l₀ ≤ l) {u : V}
    (hker : u ∈ LinearMap.ker (linSeg layers a l₀)) :
    linSeg layers a l u = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simpa using LinearMap.mem_ker.mp hker
  | succ d ih =>
    rw [← add_assoc]
    simp only [linSeg, LinearMap.comp_apply, ih (Nat.le_add_right l₀ d), map_zero]

/-! ## Section 2: Half-Adder Step-2 Tensor Algebra & Frobenius Splitting -/

/-- Truncated step-2 tensor algebra element `(a, A) ∈ ℝⁿ × Mat_{n×n}(ℝ)`. -/
abbrev HalfAdder (n : ℕ) : Type := (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ

/-- Half-Adder group multiplication `(a, A) ⋆ (b, B) = (a + b, A + B + a bᵀ)`. -/
def mulHA {n : ℕ} (x y : HalfAdder n) : HalfAdder n :=
  (x.1 + y.1, x.2 + y.2 + Matrix.vecMulVec x.1 y.1)

/-- Identity element `(0, 0)` in `HalfAdder n`. -/
def oneHA (n : ℕ) : HalfAdder n := (0, 0)

/-- Explicit group inverse `(-a, -A + a aᵀ)` in `HalfAdder n`. -/
def invHA {n : ℕ} (x : HalfAdder n) : HalfAdder n :=
  (-x.1, -x.2 + Matrix.vecMulVec x.1 x.1)

/-- Group commutator `[x, y]_⋆ = x ⋆ y ⋆ x⁻¹ ⋆ y⁻¹` in `HalfAdder n`. -/
def commHA {n : ℕ} (x y : HalfAdder n) : HalfAdder n :=
  mulHA (mulHA x y) (mulHA (invHA x) (invHA y))

/-- Symmetric part `Sym(M) = ½ (M + Mᵀ)`. -/
def symPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

/-- Skew-symmetric part `Skew(M) = ½ (M - Mᵀ)`. -/
def skewPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (M - Mᵀ)

/-- Matrix Frobenius inner product `⟨A, B⟩_F = ∑ i j, A i j * B i j`. -/
def frobInner {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin q, A i j * B i j

lemma symPart_add_skewPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    symPart M + skewPart M = M := by
  ext i j
  simp only [symPart, skewPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

lemma frobNormSq_add {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
  unfold frobNormSq frobInner
  have hpt : ∀ i : Fin p, ∀ j : Fin q,
      (A + B) i j ^ 2 = A i j ^ 2 + 2 * (A i j * B i j) + B i j ^ 2 := fun i j => by
    simp only [Matrix.add_apply]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma frobInner_symPart_skewPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (symPart M) (skewPart M) = 0 := by
  unfold frobInner symPart skewPart
  have hpt : ∀ i j : Fin n,
      ((1 / 2 : ℝ) • (M + Mᵀ)) i j * ((1 / 2 : ℝ) • (M - Mᵀ)) i j =
        (1 / 4 : ℝ) * (M i j ^ 2 - M j i ^ 2) := fun i j => by
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  simp_rw [hpt]
  have hpull : (∑ i : Fin n, ∑ j : Fin n, (1 / 4 : ℝ) * (M i j ^ 2 - M j i ^ 2)) =
      (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, (M i j ^ 2 - M j i ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hpull]
  simp_rw [Finset.sum_sub_distrib]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, M j i ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2 := Finset.sum_comm
  rw [hswap, sub_self, mul_zero]

/-! ## Section 3: Part A / Part B Second-Order Hessian Factorization Forms -/

/-- Part A covariant pullback metric `H_A(u, v) = D²ℓ(DΦ u, DΦ v)`. -/
def partA {P F : Type*} [AddCommGroup P] [AddCommGroup F] [Module ℝ P] [Module ℝ F]
    (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (DPhi : P →ₗ[ℝ] F) (u v : P) : ℝ :=
  D2l (DPhi u) (DPhi v)

/-- Part B singular carry `H_B(u, v) = Dℓ(D²Φ(u, v))`. -/
def partB {P F : Type*} [AddCommGroup P] [AddCommGroup F] [Module ℝ P] [Module ℝ F]
    (Dl : F →ₗ[ℝ] ℝ) (D2Phi : P →ₗ[ℝ] P →ₗ[ℝ] F) (u v : P) : ℝ :=
  Dl (D2Phi u v)

/-- Full second-order loss Hessian `H_L(u, v) = H_A(u, v) + H_B(u, v)`. -/
def totalHessian {P F : Type*} [AddCommGroup P] [AddCommGroup F] [Module ℝ P] [Module ℝ F]
    (Dl : F →ₗ[ℝ] ℝ) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (Φ : Jet2 P F) (u v : P) : ℝ :=
  partA D2l Φ.J u v + partB Dl Φ.Q u v

/-- For a linear model (`Φ.Q = 0`), Part B vanishes identically everywhere. -/
lemma partB_eq_zero_of_linear_model {P F : Type*}
    [AddCommGroup P] [AddCommGroup F] [Module ℝ P] [Module ℝ F]
    (Dl : F →ₗ[ℝ] ℝ) (Φ : Jet2 P F) (hlin : Φ.Q = 0) (u v : P) :
    partB Dl Φ.Q u v = 0 := by
  unfold partB
  rw [hlin]
  simp

end
end
end Paper.Library.JetGeometry.Jet2Monoid
