module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Paper.Chapters.Ch18_LimitPurgedCalculus.TropicalOperatingPolytopes

Ordered-field Farkas dual certificate, trivial recession cone, explicit compact box enclosure,
and wall-deletion recession-ray classification for the 2D tropical operating polytope triangle
over any strictly ordered field `F` (no `ℝ` import or completeness assumption required):

1. `farkas_infeasibility_of_dual_cycle`: general ordered-field Farkas refutation from a
   nonnegative left-null vector `w ≥ 0`, `Aᵀ *ᵥ w = 0`, `w ⬝ᵥ b < 0`.
2. `InOperatingPolytope`, `triMatrix`, `triRhs`, `triDualCycle`, and the three wall-deletion
   rays `rayNyq = ![1, -1]`, `rayMem = ![0, 1]`, `rayGF = ![-1, 1]`.
3. `farkas_positive_cycle_no_recession_ray`: unifies (a) positive dual-cycle infeasibility,
   (b) trivial recession cone, (c) explicit compact box enclosure, and (d) the complete
   three-wall deletion unbounded recession-ray classification.
4. `operatingPolytope_nonempty_iff`: exact sharpness `∃ u, InOperatingPolytope ↔ c_birth ≤ c_nyq + c_mem`.
5. `operatingPolytope_rat_nonvacuity`: concrete feasible/infeasible/ray witnesses over `ℚ`.
-/

@[expose] public section
namespace Paper.Chapters.Ch18_LimitPurgedCalculus.TropicalOperatingPolytopes

open scoped BigOperators Matrix
set_option autoImplicit false

private lemma sum_fin_two {α : Type*} [AddCommMonoid α] (f : Fin 2 → α) :
    ∑ i : Fin 2, f i = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]

private lemma sum_fin_three {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) :
    ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    add_assoc]

/-! ## Section 1 — General Ordered-Field Farkas Dual Certificate -/

/-- General ordered-field Farkas infeasibility certificate: if `w ≥ 0` lies in `ker Aᵀ` and
satisfies `w ⬝ᵥ b < 0`, then the linear inequality system `A *ᵥ u ≤ b` is infeasible. -/
theorem farkas_infeasibility_of_dual_cycle
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (b w : Fin m → F)
    (hw_nonneg : ∀ i : Fin m, 0 ≤ w i)
    (hcycle : Aᵀ *ᵥ w = 0)
    (hneg : w ⬝ᵥ b < 0) :
    ¬ ∃ u : Fin n → F, ∀ i : Fin m, (A *ᵥ u) i ≤ b i := by
  rintro ⟨u, hu⟩
  have hzero : w ⬝ᵥ (A *ᵥ u) = 0 := by
    calc w ⬝ᵥ (A *ᵥ u)
        = (w ᵥ* A) ⬝ᵥ u := Matrix.dotProduct_mulVec w A u
      _ = (Aᵀ *ᵥ w) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
      _ = 0 ⬝ᵥ u := by rw [hcycle]
      _ = 0 := zero_dotProduct u
  have hle : w ⬝ᵥ (A *ᵥ u) ≤ w ⬝ᵥ b := by
    unfold dotProduct
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (hw_nonneg i)
  linarith

/-! ## Section 2 — Operating Polytope Triangle & Matrix Representation -/

/-- Membership in the 2D tropical operating polytope triangle:
`u 0 ≤ c_nyq` (Nyquist wall), `u 0 + u 1 ≤ c_mem` (memory/horizon wall), and
`-2 * u 0 - u 1 ≤ -c_birth` (birth/ignition wall). -/
def InOperatingPolytope
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (c_nyq c_mem c_birth : F) (u : Fin 2 → F) : Prop :=
  u 0 ≤ c_nyq ∧ u 0 + u 1 ≤ c_mem ∧ -2 * u 0 - u 1 ≤ -c_birth

/-- Constraint matrix `!![1, 0; 1, 1; -2, -1]` of the operating polytope triangle. -/
def triMatrix (F : Type*) [Field F] : Matrix (Fin 3) (Fin 2) F :=
  Matrix.of ![![1, 0], ![1, 1], ![-2, -1]]

/-- Right-hand side vector `![c_nyq, c_mem, -c_birth]`. -/
def triRhs {F : Type*} [Field F] (c_nyq c_mem c_birth : F) : Fin 3 → F := ![c_nyq, c_mem, -c_birth]

/-- Strictly positive dual-cycle certificate `![1, 1, 1]` on the three triangle walls. -/
def triDualCycle (F : Type*) [Field F] : Fin 3 → F := ![1, 1, 1]

/-- Unbounded recession ray `![1, -1]` opened when deleting the Nyquist wall. -/
def rayNyq (F : Type*) [Field F] : Fin 2 → F := ![1, -1]

/-- Unbounded recession ray `![0, 1]` opened when deleting the memory/horizon wall. -/
def rayMem (F : Type*) [Field F] : Fin 2 → F := ![0, 1]

/-- Unbounded recession ray `![-1, 1]` opened when deleting the birth/ignition wall. -/
def rayGF (F : Type*) [Field F] : Fin 2 → F := ![-1, 1]

/-- Equivalence between `InOperatingPolytope` and the matrix inequality
`triMatrix F *ᵥ u ≤ triRhs c_nyq c_mem c_birth`. -/
theorem inOperatingPolytope_iff_mulVec_le
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (c_nyq c_mem c_birth : F) (u : Fin 2 → F) :
    InOperatingPolytope c_nyq c_mem c_birth u ↔
      ∀ i : Fin 3, (triMatrix F *ᵥ u) i ≤ triRhs c_nyq c_mem c_birth i := by
  have h0 : (triMatrix F *ᵥ u) 0 = u 0 := by
    simp [triMatrix, Matrix.mulVec, dotProduct, sum_fin_two]
  have h1 : (triMatrix F *ᵥ u) 1 = u 0 + u 1 := by
    simp [triMatrix, Matrix.mulVec, dotProduct, sum_fin_two]
  have h2 : (triMatrix F *ᵥ u) 2 = -2 * u 0 - u 1 := by
    simp [triMatrix, Matrix.mulVec, dotProduct, sum_fin_two]
    ring
  constructor
  · rintro ⟨hnyq, hmem, hbirth⟩ i
    fin_cases i
    · simpa [triRhs, h0] using hnyq
    · simpa [triRhs, h1] using hmem
    · simpa [triRhs, h2] using hbirth
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [triRhs, h0] using h 0
    · simpa [triRhs, h1] using h 1
    · simpa [triRhs, h2] using h 2

/-- Every entry of `triDualCycle F = ![1, 1, 1]` is nonnegative. -/
theorem triDualCycle_nonneg {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    ∀ i : Fin 3, 0 ≤ triDualCycle F i := by
  intro i; fin_cases i <;> simp [triDualCycle]

/-- The dual cycle `![1, 1, 1]` lies in `ker (triMatrix F)ᵀ`. -/
theorem triMatrix_transpose_mulVec_triDualCycle (F : Type*) [Field F] :
    (triMatrix F)ᵀ *ᵥ triDualCycle F = 0 := by
  funext j
  fin_cases j
  · simp [triMatrix, triDualCycle, Matrix.mulVec, dotProduct, sum_fin_three]
    ring
  · simp [triMatrix, triDualCycle, Matrix.mulVec, dotProduct, sum_fin_three]

/-- Evaluation of the dual cycle against the triangle right-hand side. -/
theorem triDualCycle_dotProduct_triRhs {F : Type*} [Field F] (c_nyq c_mem c_birth : F) :
    triDualCycle F ⬝ᵥ triRhs c_nyq c_mem c_birth = c_nyq + c_mem - c_birth := by
  simp [triDualCycle, triRhs, dotProduct, sum_fin_three]
  ring

/-! ## Section 3 — Infeasibility, Sharpness, Compactness & Wall-Deletion Rays -/

/-- Farkas infeasibility of the operating polytope triangle whenever `c_nyq + c_mem < c_birth`. -/
theorem operatingPolytope_infeasible_of_sum_lt
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {c_nyq c_mem c_birth : F} (hlt : c_nyq + c_mem < c_birth) :
    ¬ ∃ u : Fin 2 → F, InOperatingPolytope c_nyq c_mem c_birth u := by
  have hneg : triDualCycle F ⬝ᵥ triRhs c_nyq c_mem c_birth < 0 := by
    rw [triDualCycle_dotProduct_triRhs]
    linarith
  intro ⟨u, hu⟩
  exact farkas_infeasibility_of_dual_cycle (triMatrix F) (triRhs c_nyq c_mem c_birth)
    (triDualCycle F) triDualCycle_nonneg (triMatrix_transpose_mulVec_triDualCycle F) hneg
    ⟨u, (inOperatingPolytope_iff_mulVec_le c_nyq c_mem c_birth u).mp hu⟩

/-- Exact feasibility characterization: the operating polytope triangle is nonempty if and only
if `c_birth ≤ c_nyq + c_mem`, matching the Farkas dual cycle sharply. -/
theorem operatingPolytope_nonempty_iff
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (c_nyq c_mem c_birth : F) :
    (∃ u : Fin 2 → F, InOperatingPolytope c_nyq c_mem c_birth u) ↔
      c_birth ≤ c_nyq + c_mem := by
  constructor
  · intro h
    by_contra hnot
    exact operatingPolytope_infeasible_of_sum_lt (lt_of_not_ge hnot) h
  · intro hle
    refine ⟨![c_nyq, c_mem - c_nyq], ?_, ?_, ?_⟩
    · simp
    · simp
    · simp; linarith

/-- The recession cone of the operating polytope triangle is trivial (`{0}`). -/
theorem operatingPolytope_recession_cone_trivial
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d : Fin 2 → F}
    (hd : d 0 ≤ 0 ∧ d 0 + d 1 ≤ 0 ∧ -2 * d 0 - d 1 ≤ 0) :
    d = 0 := by
  rcases hd with ⟨h0, h1, h2⟩
  have hd0 : d 0 = 0 := by linarith
  have hd1 : d 1 = 0 := by linarith
  funext i
  fin_cases i
  · exact hd0
  · exact hd1

/-- Explicit compact coordinate box enclosure for every feasible point of the triangle. -/
theorem operatingPolytope_box_enclosure
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {c_nyq c_mem c_birth : F} {u : Fin 2 → F}
    (hu : InOperatingPolytope c_nyq c_mem c_birth u) :
    c_birth - c_mem ≤ u 0 ∧ u 0 ≤ c_nyq ∧
      c_birth - 2 * c_nyq ≤ u 1 ∧ u 1 ≤ 2 * c_mem - c_birth := by
  rcases hu with ⟨hnyq, hmem, hbirth⟩
  exact ⟨by linarith, hnyq, by linarith, by linarith⟩

/-- Deleting the Nyquist wall opens the nonzero unbounded ray `rayNyq = ![1, -1]`,
keeping both remaining walls satisfied for all `t ≥ 0` and driving `u 0 → +∞`. -/
theorem delete_nyq_wall_ray
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (c_mem c_birth : F) :
    rayNyq F ≠ 0 ∧
      ∀ u₀ : Fin 2 → F,
        u₀ 0 + u₀ 1 ≤ c_mem ∧ -2 * u₀ 0 - u₀ 1 ≤ -c_birth →
        (∀ t : F, 0 ≤ t →
          (u₀ + t • rayNyq F) 0 + (u₀ + t • rayNyq F) 1 ≤ c_mem ∧
          -2 * (u₀ + t • rayNyq F) 0 - (u₀ + t • rayNyq F) 1 ≤ -c_birth) ∧
        (∀ M : F, ∃ t : F, 0 ≤ t ∧ M ≤ (u₀ + t • rayNyq F) 0) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrFun h 0; simp [rayNyq] at this
  · rintro u₀ ⟨hmem, hbirth⟩
    refine ⟨fun t ht => by constructor <;> simp [rayNyq] <;> linarith, fun M => ?_⟩
    let t : F := max 0 (M - u₀ 0)
    have ht1 : M - u₀ 0 ≤ t := le_max_right _ _
    have h0 : (u₀ + t • rayNyq F) 0 = u₀ 0 + t := by simp [rayNyq]
    exact ⟨t, le_max_left _ _, by rw [h0]; linarith⟩

/-- Deleting the memory/horizon wall opens the nonzero unbounded ray `rayMem = ![0, 1]`,
keeping both remaining walls satisfied for all `t ≥ 0` and driving `u 1 → +∞`. -/
theorem delete_mem_wall_ray
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (c_nyq c_birth : F) :
    rayMem F ≠ 0 ∧
      ∀ u₀ : Fin 2 → F,
        u₀ 0 ≤ c_nyq ∧ -2 * u₀ 0 - u₀ 1 ≤ -c_birth →
        (∀ t : F, 0 ≤ t →
          (u₀ + t • rayMem F) 0 ≤ c_nyq ∧
          -2 * (u₀ + t • rayMem F) 0 - (u₀ + t • rayMem F) 1 ≤ -c_birth) ∧
        (∀ M : F, ∃ t : F, 0 ≤ t ∧ M ≤ (u₀ + t • rayMem F) 1) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrFun h 1; simp [rayMem] at this
  · rintro u₀ ⟨hnyq, hbirth⟩
    refine ⟨fun t ht => by constructor <;> simp [rayMem] <;> linarith, fun M => ?_⟩
    let t : F := max 0 (M - u₀ 1)
    have ht1 : M - u₀ 1 ≤ t := le_max_right _ _
    have h1 : (u₀ + t • rayMem F) 1 = u₀ 1 + t := by simp [rayMem]
    exact ⟨t, le_max_left _ _, by rw [h1]; linarith⟩

/-- Deleting the birth/ignition wall opens the nonzero unbounded ray `rayGF = ![-1, 1]`,
keeping both remaining walls satisfied for all `t ≥ 0`, conserving `u 0 + u 1`, and driving
`u 0 → -∞`, `u 1 → +∞`. -/
theorem delete_birth_wall_ray
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (c_nyq c_mem : F) :
    rayGF F ≠ 0 ∧
      ∀ u₀ : Fin 2 → F,
        u₀ 0 ≤ c_nyq ∧ u₀ 0 + u₀ 1 ≤ c_mem →
        (∀ t : F, 0 ≤ t →
          (u₀ + t • rayGF F) 0 ≤ c_nyq ∧
          (u₀ + t • rayGF F) 0 + (u₀ + t • rayGF F) 1 ≤ c_mem ∧
          (u₀ + t • rayGF F) 0 + (u₀ + t • rayGF F) 1 = u₀ 0 + u₀ 1) ∧
        (∀ M : F, ∃ t : F, 0 ≤ t ∧
          (u₀ + t • rayGF F) 0 ≤ -M ∧ M ≤ (u₀ + t • rayGF F) 1) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrFun h 1; simp [rayGF] at this
  · rintro u₀ ⟨hnyq, hmem⟩
    refine ⟨fun t ht => ⟨by simp [rayGF]; linarith, by simp [rayGF]; linarith,
      by simp [rayGF]; linarith⟩, fun M => ?_⟩
    let t : F := max 0 (max (u₀ 0 + M) (M - u₀ 1))
    have ht1 : u₀ 0 + M ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
    have ht2 : M - u₀ 1 ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
    have h0 : (u₀ + t • rayGF F) 0 = u₀ 0 - t := by simp [rayGF]; ring
    have h1 : (u₀ + t • rayGF F) 1 = u₀ 1 + t := by simp [rayGF]
    exact ⟨t, le_max_left _ _, by rw [h0]; linarith, by rw [h1]; linarith⟩

/-- Unified characterization of the 2D tropical operating polytope triangle over any strictly
ordered field `F`:
- (a) Positive dual cycle `![1, 1, 1]` on `!![1, 0; 1, 1; -2, -1]` refuting feasibility whenever
  `c_nyq + c_mem < c_birth`;
- (b) Trivial recession cone (`d = 0`);
- (c) Explicit compact box enclosure `[c_birth - c_mem, c_nyq] × [c_birth - 2 * c_nyq, 2 * c_mem - c_birth]`;
- (d) Complete three-wall deletion unbounded recession-ray classification (`rayNyq`, `rayMem`, `rayGF`). -/
theorem farkas_positive_cycle_no_recession_ray
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (c_nyq c_mem c_birth : F) :
    ((∀ i : Fin 3, 0 ≤ triDualCycle F i) ∧
      (triMatrix F)ᵀ *ᵥ triDualCycle F = 0 ∧
      (c_nyq + c_mem < c_birth →
        ¬ ∃ u : Fin 2 → F, InOperatingPolytope c_nyq c_mem c_birth u)) ∧
    (∀ d : Fin 2 → F,
      d 0 ≤ 0 ∧ d 0 + d 1 ≤ 0 ∧ -2 * d 0 - d 1 ≤ 0 → d = 0) ∧
    (∀ u : Fin 2 → F, InOperatingPolytope c_nyq c_mem c_birth u →
      c_birth - c_mem ≤ u 0 ∧ u 0 ≤ c_nyq ∧
      c_birth - 2 * c_nyq ≤ u 1 ∧ u 1 ≤ 2 * c_mem - c_birth) ∧
    (rayNyq F ≠ 0 ∧
      ∀ u₀ : Fin 2 → F,
        u₀ 0 + u₀ 1 ≤ c_mem ∧ -2 * u₀ 0 - u₀ 1 ≤ -c_birth →
        (∀ t : F, 0 ≤ t →
          (u₀ + t • rayNyq F) 0 + (u₀ + t • rayNyq F) 1 ≤ c_mem ∧
          -2 * (u₀ + t • rayNyq F) 0 - (u₀ + t • rayNyq F) 1 ≤ -c_birth) ∧
        (∀ M : F, ∃ t : F, 0 ≤ t ∧ M ≤ (u₀ + t • rayNyq F) 0)) ∧
    (rayMem F ≠ 0 ∧
      ∀ u₀ : Fin 2 → F,
        u₀ 0 ≤ c_nyq ∧ -2 * u₀ 0 - u₀ 1 ≤ -c_birth →
        (∀ t : F, 0 ≤ t →
          (u₀ + t • rayMem F) 0 ≤ c_nyq ∧
          -2 * (u₀ + t • rayMem F) 0 - (u₀ + t • rayMem F) 1 ≤ -c_birth) ∧
        (∀ M : F, ∃ t : F, 0 ≤ t ∧ M ≤ (u₀ + t • rayMem F) 1)) ∧
    (rayGF F ≠ 0 ∧
      ∀ u₀ : Fin 2 → F,
        u₀ 0 ≤ c_nyq ∧ u₀ 0 + u₀ 1 ≤ c_mem →
        (∀ t : F, 0 ≤ t →
          (u₀ + t • rayGF F) 0 ≤ c_nyq ∧
          (u₀ + t • rayGF F) 0 + (u₀ + t • rayGF F) 1 ≤ c_mem ∧
          (u₀ + t • rayGF F) 0 + (u₀ + t • rayGF F) 1 = u₀ 0 + u₀ 1) ∧
        (∀ M : F, ∃ t : F, 0 ≤ t ∧
          (u₀ + t • rayGF F) 0 ≤ -M ∧ M ≤ (u₀ + t • rayGF F) 1)) :=
  ⟨⟨triDualCycle_nonneg, triMatrix_transpose_mulVec_triDualCycle F,
      operatingPolytope_infeasible_of_sum_lt⟩,
    fun _ hd => operatingPolytope_recession_cone_trivial hd,
    fun _ hu => operatingPolytope_box_enclosure hu,
    delete_nyq_wall_ray c_mem c_birth,
    delete_mem_wall_ray c_nyq c_birth,
    delete_birth_wall_ray c_nyq c_mem⟩

/-! ## Section 4 — Non-Complete Ordered Field (`ℚ`) Non-Vacuity Witness -/

/-- Non-vacuity witness over the non-complete ordered field `ℚ`:
feasible point `![0, 0]` for `(0, 1, 0)` with explicit box enclosure `[-1, 0] × [0, 2]`,
infeasibility for `(0, 0, 1)` via the positive dual cycle, and active wall-deletion rays. -/
theorem operatingPolytope_rat_nonvacuity :
    InOperatingPolytope (0 : ℚ) 1 0 ![0, 0] ∧
    ((-1 : ℚ) ≤ (![0, 0] : Fin 2 → ℚ) 0 ∧ (![0, 0] : Fin 2 → ℚ) 0 ≤ 0 ∧
      (0 : ℚ) ≤ (![0, 0] : Fin 2 → ℚ) 1 ∧ (![0, 0] : Fin 2 → ℚ) 1 ≤ 2) ∧
    (¬ ∃ u : Fin 2 → ℚ, InOperatingPolytope (0 : ℚ) 0 1 u) ∧
    (∀ t : ℚ, 0 ≤ t →
      let u₀ : Fin 2 → ℚ := ![0, 0]
      (u₀ + t • rayNyq ℚ) 0 + (u₀ + t • rayNyq ℚ) 1 ≤ 1 ∧
      (u₀ + t • rayMem ℚ) 0 ≤ 0 ∧
      (u₀ + t • rayGF ℚ) 0 + (u₀ + t • rayGF ℚ) 1 = 0) := by
  have hfeas : InOperatingPolytope (0 : ℚ) 1 0 ![0, 0] := by
    simp [InOperatingPolytope]
  have hbox := (farkas_positive_cycle_no_recession_ray (0 : ℚ) 1 0).2.2.1 ![0, 0] hfeas
  have hinfeas : ¬ ∃ u : Fin 2 → ℚ, InOperatingPolytope (0 : ℚ) 0 1 u :=
    (farkas_positive_cycle_no_recession_ray (0 : ℚ) 0 1).1.2.2 (by norm_num)
  refine ⟨hfeas, ?_, hinfeas, ?_⟩
  · simpa only [zero_sub, mul_zero, sub_zero, mul_one] using hbox
  · intro t _
    simp [rayNyq, rayMem, rayGF]

end Paper.Chapters.Ch18_LimitPurgedCalculus.TropicalOperatingPolytopes
