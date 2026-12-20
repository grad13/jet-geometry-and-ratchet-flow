module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.JetGeometry.Jet2Monoid
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch02_SecondJetAlgebra.HalfAdderStageRatchet — Half-Adder Group & Porteous Stage Ratchet

Proves Theorems 2.3–2.4 of Chapter 2:
- `half_adder_group_and_carry_orthogonality`: non-abelian step-2 Half-Adder group laws,
  discrete holonomy commutator, antisymmetric dipole rectification, and `Sym ⊥ Skew` orthogonality;
- `j2`, `mulHA_j2_bch`, and `half_adder_j2_cancellation_vs_fiber_sum`: canonical second-order lift
  sequential cancellation vs. coherent parallel fiber-sum reinforcement;
- `partA_partB_porteous_and_ratchet`: Part A covariance, Part B remainder, Porteous
  gauge invariance at `Dl ∘ DPhi = 0`, and the irreversible stage ratchet (ascent & metric lock).
-/

namespace Paper.Chapters.Ch02_SecondJetAlgebra.HalfAdderStageRatchet

open Matrix Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.JetGeometry.Jet2Monoid
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Half-Adder Group Law & Carry Orthogonality (Theorem 2.3) -/

/-- **Theorem 2.3 (Half-Adder Group Law, Discrete Holonomy Commutator & Carry Orthogonality)**:
1. `(HalfAdder n, mulHA)` is a non-abelian group with identity `(0, 0)` and explicit inverse
   `(-a, -A + vecMulVec a a)`.
2. The group commutator `[x, y]_⋆` kills the first-order slot and equals purely the
   antisymmetric discrete holonomy `(0, vecMulVec x.1 y.1 - vecMulVec y.1 x.1) = (0, 2 • skewPart (vecMulVec x.1 y.1))`.
3. Antisymmetric dipole pairs `(a, 0)` and `(-a, 0)` cancel in the first-order sum while
   rectifying constructively into the second-order Carry slot.
4. `Sym(M)` and `Skew(M)` are strictly Frobenius-orthogonal with exact Pythagorean norm split
   `‖M‖_F² = ‖Sym(M)‖_F² + ‖Skew(M)‖_F²`. -/
theorem half_adder_group_and_carry_orthogonality (n : ℕ) :
    (∀ x y z : HalfAdder n, mulHA (mulHA x y) z = mulHA x (mulHA y z)) ∧
    (∀ x : HalfAdder n, mulHA (oneHA n) x = x ∧ mulHA x (oneHA n) = x) ∧
    (∀ x : HalfAdder n, mulHA (invHA x) x = oneHA n ∧ mulHA x (invHA x) = oneHA n) ∧
    (∀ x y : HalfAdder n,
      commHA x y = (0, Matrix.vecMulVec x.1 y.1 - Matrix.vecMulVec y.1 x.1) ∧
      commHA x y = (0, (2 : ℝ) • skewPart (Matrix.vecMulVec x.1 y.1))) ∧
    (∀ a : Fin n → ℝ,
      mulHA (a, 0) (-a, 0) = (0, -Matrix.vecMulVec a a) ∧
      a + (-a) = 0 ∧
      Matrix.vecMulVec a a + Matrix.vecMulVec (-a) (-a) = (2 : ℝ) • Matrix.vecMulVec a a) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℝ,
      symPart M + skewPart M = M ∧
      frobInner (symPart M) (skewPart M) = 0 ∧
      frobNormSq M = frobNormSq (symPart M) + frobNormSq (skewPart M)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    exact Prod.ext (funext fun i => by simp [mulHA]; ring)
      (by ext i j; simp [mulHA, Matrix.vecMulVec_apply]; ring)
  · intro x
    constructor
    · exact Prod.ext (funext fun i => by simp [mulHA, oneHA])
        (by ext i j; simp [mulHA, oneHA])
    · exact Prod.ext (funext fun i => by simp [mulHA, oneHA])
        (by ext i j; simp [mulHA, oneHA])
  · intro x
    constructor
    · exact Prod.ext (funext fun i => by simp [mulHA, invHA, oneHA])
        (by ext i j; simp [mulHA, invHA, oneHA])
    · exact Prod.ext (funext fun i => by simp [mulHA, invHA, oneHA])
        (by ext i j; simp [mulHA, invHA, oneHA])
  · intro x y
    have h1 : commHA x y = (0, Matrix.vecMulVec x.1 y.1 - Matrix.vecMulVec y.1 x.1) :=
      Prod.ext (funext fun i => by simp [commHA, mulHA, invHA]; ring)
        (by ext i j; simp [commHA, mulHA, invHA, Matrix.vecMulVec_apply]; ring)
    refine ⟨h1, ?_⟩
    rw [h1]
    refine Prod.ext rfl ?_
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, skewPart, Matrix.vecMulVec_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  · intro a
    refine ⟨?_, add_neg_cancel a, ?_⟩
    · exact Prod.ext (funext fun i => by simp [mulHA])
        (by ext i j; simp [mulHA, Matrix.vecMulVec_apply])
    · ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.neg_apply,
        smul_eq_mul]
      ring
  · intro M
    refine ⟨symPart_add_skewPart M, frobInner_symPart_skewPart M, ?_⟩
    calc frobNormSq M
        = frobNormSq (symPart M + skewPart M) := by rw [symPart_add_skewPart M]
      _ = frobNormSq (symPart M) + 2 * frobInner (symPart M) (skewPart M) +
            frobNormSq (skewPart M) := frobNormSq_add (symPart M) (skewPart M)
      _ = frobNormSq (symPart M) + frobNormSq (skewPart M) := by
            rw [frobInner_symPart_skewPart M, mul_zero, add_zero]

/-- Canonical second-order lift `j₂(a) = (a, ½ a aᵀ)` into `HalfAdder n`. -/
def j2 {n : ℕ} (a : Fin n → ℝ) : HalfAdder n :=
  (a, (1 / 2 : ℝ) • Matrix.vecMulVec a a)

/-- Two-stage step-2 Baker–Campbell–Hausdorff law for the canonical lift `j₂`:
composing `j₂(a) ⋆ j₂(b)` equals `j₂(a + b)` shifted purely by skew-symmetric holonomy. -/
lemma mulHA_j2_bch {n : ℕ} (a b : Fin n → ℝ) :
    mulHA (j2 a) (j2 b) = j2 (a + b) + (0, skewPart (Matrix.vecMulVec a b)) := by
  refine Prod.ext (add_zero (a + b)).symm ?_
  ext i j
  change ((1 / 2 : ℝ) • Matrix.vecMulVec a a) i j +
      ((1 / 2 : ℝ) • Matrix.vecMulVec b b) i j + Matrix.vecMulVec a b i j =
    ((1 / 2 : ℝ) • Matrix.vecMulVec (a + b) (a + b)) i j +
      skewPart (Matrix.vecMulVec a b) i j
  simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- **Theorem 2.3(3) (Canonical `j₂` Sequential Cancellation vs. Parallel Fiber-Sum Reinforcement)**:
For any step `δ : Fin n → ℝ`:
1. `invHA (j2 δ) = j2 (-δ)`, so opposing sequential stages cancel completely:
   `mulHA (j2 δ) (j2 (-δ)) = oneHA n` and `mulHA (j2 (-δ)) (j2 δ) = oneHA n`.
2. Opposing bare steps yield `mulHA (δ, 0) (-δ, 0) = (0, -vecMulVec δ δ)`.
3. Parallel twin-unit summation reinforces constructively in `{0} × Sym`:
   `j2 δ + j2 (-δ) = (0, vecMulVec δ δ)`, `symPart (vecMulVec δ δ) = vecMulVec δ δ`,
   `skewPart (vecMulVec δ δ) = 0`, and
   `vecMulVec δ δ + vecMulVec (-δ) (-δ) = 2 • symPart (vecMulVec δ δ)`.
4. For `δ ≠ 0`, parallel Carry norm is strictly positive while sequential Carry norm is `0`.
5. Across any balanced parallel fiber family (`∑ i, s i = 0`, `∀ i, s i ^ 2 = 1`),
   `∑ i : Fin m, j2 (s i • δ) = (0, (m / 2) • symPart (vecMulVec δ δ))`. -/
theorem half_adder_j2_cancellation_vs_fiber_sum (n : ℕ) (δ : Fin n → ℝ) :
    invHA (j2 δ) = j2 (-δ) ∧
    (mulHA (j2 δ) (j2 (-δ)) = oneHA n ∧ mulHA (j2 (-δ)) (j2 δ) = oneHA n) ∧
    mulHA (δ, 0) (-δ, 0) = (0, -Matrix.vecMulVec δ δ) ∧
    j2 δ + j2 (-δ) = (0, Matrix.vecMulVec δ δ) ∧
    (symPart (Matrix.vecMulVec δ δ) = Matrix.vecMulVec δ δ ∧
      skewPart (Matrix.vecMulVec δ δ) = 0) ∧
    Matrix.vecMulVec δ δ + Matrix.vecMulVec (-δ) (-δ) =
      (2 : ℝ) • symPart (Matrix.vecMulVec δ δ) ∧
    (δ ≠ 0 → 0 < frobNormSq (j2 δ + j2 (-δ)).2 ∧
      frobNormSq (mulHA (j2 δ) (j2 (-δ))).2 = 0) ∧
    (∀ (m : ℕ) (s : Fin m → ℝ),
      ∑ i : Fin m, s i = 0 → (∀ i : Fin m, s i ^ 2 = 1) →
      ∑ i : Fin m, j2 (s i • δ) =
        (0, ((m : ℝ) / 2) • symPart (Matrix.vecMulVec δ δ))) := by
  have hinv : invHA (j2 δ) = j2 (-δ) := by
    refine Prod.ext rfl ?_
    ext i j
    simp only [invHA, j2, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hgroup := (half_adder_group_and_carry_orthogonality n).2.2.1 (j2 δ)
  have hmul_pos : mulHA (j2 δ) (j2 (-δ)) = oneHA n := by
    rw [← hinv]
    exact hgroup.2
  have hmul_neg : mulHA (j2 (-δ)) (j2 δ) = oneHA n := by
    rw [← hinv]
    exact hgroup.1
  have hbare : mulHA (δ, 0) (-δ, 0) = (0, -Matrix.vecMulVec δ δ) :=
    ((half_adder_group_and_carry_orthogonality n).2.2.2.2.1 δ).1
  have hsum : j2 δ + j2 (-δ) = (0, Matrix.vecMulVec δ δ) := by
    refine Prod.ext (funext fun i => by simp [j2]) ?_
    ext i j
    change ((1 / 2 : ℝ) • Matrix.vecMulVec δ δ) i j +
        ((1 / 2 : ℝ) • Matrix.vecMulVec (-δ) (-δ)) i j = Matrix.vecMulVec δ δ i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hsym : symPart (Matrix.vecMulVec δ δ) = Matrix.vecMulVec δ δ := by
    ext i j
    simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  have hskew : skewPart (Matrix.vecMulVec δ δ) = 0 := by
    ext i j
    simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  have hdipole : Matrix.vecMulVec δ δ + Matrix.vecMulVec (-δ) (-δ) =
      (2 : ℝ) • symPart (Matrix.vecMulVec δ δ) := by
    rw [hsym]
    exact ((half_adder_group_and_carry_orthogonality n).2.2.2.2.1 δ).2.2
  refine ⟨hinv, ⟨hmul_pos, hmul_neg⟩, hbare, hsum, ⟨hsym, hskew⟩, hdipole, ?_, ?_⟩
  · intro hδ
    rw [hsum, hmul_pos]
    refine ⟨?_, by simp [frobNormSq, oneHA]⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hδ
    have hi₀_pos : 0 < Matrix.vecMulVec δ δ i₀ i₀ ^ 2 := by
      rw [Matrix.vecMulVec_apply]
      exact sq_pos_of_ne_zero (mul_ne_zero hi₀ hi₀)
    unfold frobNormSq
    have hinner : Matrix.vecMulVec δ δ i₀ i₀ ^ 2 ≤
        ∑ j : Fin n, Matrix.vecMulVec δ δ i₀ j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i₀)
    have houter : ∑ j : Fin n, Matrix.vecMulVec δ δ i₀ j ^ 2 ≤
        ∑ i : Fin n, ∑ j : Fin n, Matrix.vecMulVec δ δ i j ^ 2 :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
        (Finset.mem_univ i₀)
    exact lt_of_lt_of_le hi₀_pos (hinner.trans houter)
  · intro m s hbal hunit
    have hsum_prod : ∀ t : Finset (Fin m),
        ∑ i ∈ t, j2 (s i • δ) =
          (∑ i ∈ t, s i • δ,
            ∑ i ∈ t, (1 / 2 : ℝ) • Matrix.vecMulVec (s i • δ) (s i • δ)) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        simp
        rfl
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih]
        rfl
    rw [hsum_prod Finset.univ]
    refine Prod.ext ?_ ?_
    · rw [← Finset.sum_smul, hbal, zero_smul]
    · rw [hsym]
      ext p q
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ i : Fin m,
          (1 / 2 : ℝ) * (s i * δ p * (s i * δ q)) = (1 / 2 : ℝ) * (δ p * δ q) := by
        intro i
        calc (1 / 2 : ℝ) * (s i * δ p * (s i * δ q))
            = s i ^ 2 * ((1 / 2 : ℝ) * (δ p * δ q)) := by ring
          _ = 1 * ((1 / 2 : ℝ) * (δ p * δ q)) := by rw [hunit i]
          _ = (1 / 2 : ℝ) * (δ p * δ q) := one_mul _
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-! ## Section 2: Part A / Part B Factorization, Porteous Gauge & Ratchet (Theorem 2.4) -/

/-- **Theorem 2.4 (Part A Covariance, Part B Remainder, Porteous Gauge Invariance & Ratchet)**:
Under any nonlinear reparameterization `ψ : Jet2 P_tilde P` of `Φ : Jet2 P F`:
1. **Part A covariance & kernel vanishing**: `partA` transforms tensorially without `ψ.Q`
   and vanishes identically whenever `u ∈ ker Φ.J`.
2. **Part B transformation remainder**: `partB` picks up the exact distortion term
   `Dl (Φ.J (ψ.Q u_tilde v_tilde))`.
3. **Porteous gauge invariance**: at any in-stage stationary point (`Dl.comp Φ.J = 0`), the
   distortion term vanishes and both `partB` and `totalHessian` become exact `(0, 2)`-tensors.
4. **Irreversible stage ratchet**:
   - *Ascent*: on `u ∈ ker Φ.J`, `H_B(u, u) < 0` yields strict negative Hessian curvature
     `totalHessian(u, u) = H_B(u, u) < 0`;
   - *Lock*: once `u` has migrated into `im Φ.J` (`Φ.J u ≠ 0`) with absorbed Part B residual
     (`H_B(u, u) = 0`) and positive-definite `D²ℓ`, `totalHessian(u, u) = H_A(u, u) > 0`
     erects a positive-definite metric barrier. -/
theorem partA_partB_porteous_and_ratchet
    {P_tilde P F : Type*}
    [AddCommGroup P_tilde] [AddCommGroup P] [AddCommGroup F]
    [Module ℝ P_tilde] [Module ℝ P] [Module ℝ F]
    (Dl : F →ₗ[ℝ] ℝ) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (Φ : Jet2 P F) (ψ : Jet2 P_tilde P) :
    (∀ u_tilde v_tilde : P_tilde,
      partA D2l (compJet2 Φ ψ).J u_tilde v_tilde =
        partA D2l Φ.J (ψ.J u_tilde) (ψ.J v_tilde)) ∧
    (∀ u : P, u ∈ LinearMap.ker Φ.J → ∀ v : P, partA D2l Φ.J u v = 0) ∧
    (∀ u_tilde v_tilde : P_tilde,
      partB Dl (compJet2 Φ ψ).Q u_tilde v_tilde =
        partB Dl Φ.Q (ψ.J u_tilde) (ψ.J v_tilde) + Dl (Φ.J (ψ.Q u_tilde v_tilde))) ∧
    (Dl.comp Φ.J = 0 →
      ∀ u_tilde v_tilde : P_tilde,
        partB Dl (compJet2 Φ ψ).Q u_tilde v_tilde =
          partB Dl Φ.Q (ψ.J u_tilde) (ψ.J v_tilde) ∧
        totalHessian Dl D2l (compJet2 Φ ψ) u_tilde v_tilde =
          totalHessian Dl D2l Φ (ψ.J u_tilde) (ψ.J v_tilde)) ∧
    (∀ u : P, u ∈ LinearMap.ker Φ.J → partB Dl Φ.Q u u < 0 →
      totalHessian Dl D2l Φ u u = partB Dl Φ.Q u u ∧ totalHessian Dl D2l Φ u u < 0) ∧
    ((∀ y : F, y ≠ 0 → 0 < D2l y y) →
      ∀ u : P, Φ.J u ≠ 0 → partB Dl Φ.Q u u = 0 →
        totalHessian Dl D2l Φ u u = partA D2l Φ.J u u ∧ 0 < totalHessian Dl D2l Φ u u) := by
  have hA_cov : ∀ u_tilde v_tilde : P_tilde,
      partA D2l (compJet2 Φ ψ).J u_tilde v_tilde =
        partA D2l Φ.J (ψ.J u_tilde) (ψ.J v_tilde) := fun _ _ => rfl
  have hA_ker : ∀ u : P, u ∈ LinearMap.ker Φ.J → ∀ v : P, partA D2l Φ.J u v = 0 := by
    intro u hu v
    unfold partA
    rw [LinearMap.mem_ker.mp hu, map_zero, LinearMap.zero_apply]
  have hB_rem : ∀ u_tilde v_tilde : P_tilde,
      partB Dl (compJet2 Φ ψ).Q u_tilde v_tilde =
        partB Dl Φ.Q (ψ.J u_tilde) (ψ.J v_tilde) + Dl (Φ.J (ψ.Q u_tilde v_tilde)) := by
    intro u_tilde v_tilde
    unfold partB
    simp [compJet2_Q, map_add]
  refine ⟨hA_cov, hA_ker, hB_rem, ?_, ?_, ?_⟩
  · intro hstat u_tilde v_tilde
    have hkill : Dl (Φ.J (ψ.Q u_tilde v_tilde)) = 0 := by
      change (Dl.comp Φ.J) (ψ.Q u_tilde v_tilde) = 0
      rw [hstat, LinearMap.zero_apply]
    have hB : partB Dl (compJet2 Φ ψ).Q u_tilde v_tilde =
        partB Dl Φ.Q (ψ.J u_tilde) (ψ.J v_tilde) := by
      rw [hB_rem, hkill, add_zero]
    refine ⟨hB, ?_⟩
    unfold totalHessian
    rw [hA_cov, hB]
  · intro u hu hneg
    have htot : totalHessian Dl D2l Φ u u = partB Dl Φ.Q u u := by
      unfold totalHessian
      rw [hA_ker u hu u, zero_add]
    exact ⟨htot, htot ▸ hneg⟩
  · intro hpos u hne hB0
    have htot : totalHessian Dl D2l Φ u u = partA D2l Φ.J u u := by
      unfold totalHessian
      rw [hB0, add_zero]
    refine ⟨htot, ?_⟩
    rw [htot]
    exact hpos (Φ.J u) hne

end
end
end Paper.Chapters.Ch02_SecondJetAlgebra.HalfAdderStageRatchet
