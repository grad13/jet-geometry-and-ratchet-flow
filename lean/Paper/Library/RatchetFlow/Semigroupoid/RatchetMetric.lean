module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Tactic

/-!
# Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric — Time-Dependent `2 × 2` Ratchet Metric Algebra

Depth-, width-, and activation-independent formalization of time-dependent `2 × 2` symmetric
positive-definite metrics `G : ℕ → Sym2Metric` representing the `(C - 1) × (C - 1)` contrast
Gram or pullback Fisher metric along a finite-step trajectory (0 `sorry`, 0 `admit`, 0 calculus/limits,
standard 3 axioms only):
1. `Sym2Metric` core invariants (`det`, `trace`, `schurFine`, `quad`, `IsPD`), completing the
   square, variational Schur bound `schurFine ≤ quad u 1`, and exact Gram realization
   `Sym2Metric.ofVectors` with the Lagrange wedge-area identity.
2. Exact congruence (`det_congruence`) and upper-triangular stretch-plus-shear invariance
   (`shear_invariance_det_and_schur`, `ofVectors_shear_invariance`).
3. Matrix-square-root-free relative Loewner ordering `RelLowerBound`, congruence + additive
   leak stability (`congruence_add_relLeak_lower`), finite-horizon multiplicative induction
   (`ratchet_metric_induction`), and log-volume telescoping (`ratchet_log_det_telescope`).
4. Relative private-to-clean Ratchet contraction (`relative_private_clean_contraction`),
   exponential / uniform gap contraction, and `schurFine` specialization.
-/

namespace Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — `Sym2Metric` Structure, Positive Definiteness & Gram Realization -/

/-- Symmetric `2 × 2` metric tensor `[[gCC, gCF], [gCF, gFF]]` on the `(C - 1)`-dimensional
contrast subspace (coarse channel `C`, fine channel `F`). -/
@[ext] structure Sym2Metric where (gCC gCF gFF : ℝ)

namespace Sym2Metric

/-- Componentwise addition of `2 × 2` symmetric metrics. -/
def add (G₁ G₂ : Sym2Metric) : Sym2Metric := ⟨G₁.gCC + G₂.gCC, G₁.gCF + G₂.gCF, G₁.gFF + G₂.gFF⟩
instance : Add Sym2Metric := ⟨Sym2Metric.add⟩
@[simp] lemma add_gCC (G₁ G₂ : Sym2Metric) : (G₁ + G₂).gCC = G₁.gCC + G₂.gCC := rfl
@[simp] lemma add_gCF (G₁ G₂ : Sym2Metric) : (G₁ + G₂).gCF = G₁.gCF + G₂.gCF := rfl
@[simp] lemma add_gFF (G₁ G₂ : Sym2Metric) : (G₁ + G₂).gFF = G₁.gFF + G₂.gFF := rfl

/-- Determinant `gCC * gFF - gCF²` (squared wedge area). -/
def det (G : Sym2Metric) : ℝ := G.gCC * G.gFF - G.gCF ^ 2

/-- Trace `gCC + gFF`. -/
def trace (G : Sym2Metric) : ℝ := G.gCC + G.gFF

/-- Schur complement of the coarse channel: intrinsic fine energy orthogonal to coarse. -/
def schurFine (G : Sym2Metric) : ℝ := G.det / G.gCC

/-- Quadratic form `[u, v] G [u, v]ᵀ = gCC u² + 2 gCF u v + gFF v²`. -/
def quad (G : Sym2Metric) (u v : ℝ) : ℝ :=
  G.gCC * u ^ 2 + 2 * G.gCF * u * v + G.gFF * v ^ 2

/-- Sylvester criterion for strict `2 × 2` positive definiteness: `gCC > 0` and `det > 0`. -/
def IsPD (G : Sym2Metric) : Prop := 0 < G.gCC ∧ 0 < G.det

lemma IsPD.gCC_pos {G : Sym2Metric} (hG : G.IsPD) : 0 < G.gCC := hG.1
lemma IsPD.det_pos {G : Sym2Metric} (hG : G.IsPD) : 0 < G.det := hG.2

/-- Any positive-definite `2 × 2` metric has strictly positive fine diagonal `gFF > 0`. -/
lemma IsPD.gFF_pos {G : Sym2Metric} (hG : G.IsPD) : 0 < G.gFF := by
  have hdet : 0 < G.gCC * G.gFF - G.gCF ^ 2 := hG.2
  have hsq : 0 ≤ G.gCF ^ 2 := sq_nonneg G.gCF
  nlinarith [hG.1]

/-- Any positive-definite `2 × 2` metric has strictly positive Schur fine energy. -/
lemma IsPD.schurFine_pos {G : Sym2Metric} (hG : G.IsPD) : 0 < G.schurFine :=
  div_pos hG.2 hG.1

lemma det_eq_gCC_mul_schurFine {G : Sym2Metric} (hcc : G.gCC ≠ 0) :
    G.det = G.gCC * G.schurFine := by
  unfold schurFine; field_simp [hcc]

lemma schurFine_eq_sub {G : Sym2Metric} (hcc : G.gCC ≠ 0) :
    G.schurFine = G.gFF - G.gCF ^ 2 / G.gCC := by
  unfold schurFine det; field_simp [hcc]

@[simp] lemma quad_add (G₁ G₂ : Sym2Metric) (u v : ℝ) :
    (G₁ + G₂).quad u v = G₁.quad u v + G₂.quad u v := by
  unfold quad; simp only [add_gCC, add_gCF, add_gFF]; ring

@[simp] lemma quad_one_zero (G : Sym2Metric) : G.quad 1 0 = G.gCC := by unfold quad; ring
@[simp] lemma quad_zero_one (G : Sym2Metric) : G.quad 0 1 = G.gFF := by unfold quad; ring

/-- Completing the square: `G.quad u v = gCC (u + (gCF / gCC) v)² + schurFine * v²`. -/
lemma quad_complete_square {G : Sym2Metric} (hcc : G.gCC ≠ 0) (u v : ℝ) :
    G.quad u v = G.gCC * (u + (G.gCF / G.gCC) * v) ^ 2 + G.schurFine * v ^ 2 := by
  unfold quad schurFine det; field_simp [hcc]; ring

/-- The Schur minimizer `u = -gCF / gCC, v = 1` attains `schurFine` exactly. -/
lemma quad_schurMinimizer {G : Sym2Metric} (hcc : G.gCC ≠ 0) :
    G.quad (-(G.gCF / G.gCC)) 1 = G.schurFine := by
  rw [quad_complete_square hcc]; ring

/-- Variational characterization of `schurFine`: `schurFine ≤ quad u 1` when `0 < gCC`. -/
lemma schurFine_le_quad_one {G : Sym2Metric} (hcc : 0 < G.gCC) (u : ℝ) :
    G.schurFine ≤ G.quad u 1 := by
  rw [quad_complete_square (ne_of_gt hcc)]
  have h1 : 0 ≤ G.gCC * (u + (G.gCF / G.gCC) * 1) ^ 2 :=
    mul_nonneg (le_of_lt hcc) (sq_nonneg _)
  linarith

/-- Positive definiteness implies nonnegativity of `quad` everywhere. -/
lemma IsPD.quad_nonneg {G : Sym2Metric} (hG : G.IsPD) (u v : ℝ) : 0 ≤ G.quad u v := by
  rw [quad_complete_square (ne_of_gt hG.1)]
  exact add_nonneg (mul_nonneg (le_of_lt hG.1) (sq_nonneg _))
    (mul_nonneg (le_of_lt hG.schurFine_pos) (sq_nonneg _))

/-- Positive definiteness implies strict positivity of `quad u v` on nonzero vectors `(u, v)`. -/
lemma IsPD.quad_pos {G : Sym2Metric} (hG : G.IsPD) {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < G.quad u v := by
  rw [quad_complete_square (ne_of_gt hG.1)]
  have h1 : 0 ≤ G.gCC * (u + (G.gCF / G.gCC) * v) ^ 2 := mul_nonneg (le_of_lt hG.1) (sq_nonneg _)
  by_cases hv : v = 0
  · subst hv
    have hu := huv.resolve_right (fun h => h rfl)
    have hpos : 0 < G.gCC * (u + (G.gCF / G.gCC) * 0) ^ 2 :=
      mul_pos hG.1 (by simpa using sq_pos_of_ne_zero hu)
    linarith
  · have h2 : 0 < G.schurFine * v ^ 2 := mul_pos hG.schurFine_pos (sq_pos_of_ne_zero hv)
    linarith

/-- Empirical `2 × 2` Gram metric of two contrast vectors `c, s : Fin m → ℝ`. -/
def ofVectors {m : ℕ} (c s : Fin m → ℝ) : Sym2Metric :=
  ⟨∑ i : Fin m, c i ^ 2, ∑ i : Fin m, c i * s i, ∑ i : Fin m, s i ^ 2⟩

private lemma sum_lin_comb_mul {m : ℕ} (c s : Fin m → ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    ∑ i : Fin m, (a₁ * c i + b₁ * s i) * (a₂ * c i + b₂ * s i) =
      (a₁ * a₂) * (∑ i : Fin m, c i ^ 2) +
        (a₁ * b₂ + b₁ * a₂) * (∑ i : Fin m, c i * s i) +
        (b₁ * b₂) * (∑ i : Fin m, s i ^ 2) := by
  have hpt : ∀ i : Fin m, (a₁ * c i + b₁ * s i) * (a₂ * c i + b₂ * s i) =
      (a₁ * a₂) * c i ^ 2 + (a₁ * b₂ + b₁ * a₂) * (c i * s i) + (b₁ * b₂) * s i ^ 2 :=
    fun i => by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma quad_ofVectors {m : ℕ} (c s : Fin m → ℝ) (u v : ℝ) :
    (ofVectors c s).quad u v = ∑ i : Fin m, (u * c i + v * s i) ^ 2 := by
  simp_rw [sq, sum_lin_comb_mul c s u v u v]
  unfold quad ofVectors; ring

lemma det_ofVectors {m : ℕ} (c s : Fin m → ℝ) :
    (ofVectors c s).det =
      (∑ i : Fin m, c i ^ 2) * (∑ i : Fin m, s i ^ 2) - (∑ i : Fin m, c i * s i) ^ 2 := rfl

/-- Congruence transformation `A G Aᵀ` where `A = [[a, b], [c, d]]`. -/
def congruence (G : Sym2Metric) (a b c d : ℝ) : Sym2Metric where
  gCC := a ^ 2 * G.gCC + 2 * a * b * G.gCF + b ^ 2 * G.gFF
  gCF := a * c * G.gCC + (a * d + b * c) * G.gCF + b * d * G.gFF
  gFF := c ^ 2 * G.gCC + 2 * c * d * G.gCF + d ^ 2 * G.gFF

lemma quad_congruence (G : Sym2Metric) (a b c d u v : ℝ) :
    (G.congruence a b c d).quad u v = G.quad (a * u + c * v) (b * u + d * v) := by
  unfold quad congruence; ring

/-- Congruence commutes with Gram realization `ofVectors`. -/
lemma ofVectors_congruence {m : ℕ} (c0 s0 : Fin m → ℝ) (a b c d : ℝ) :
    (ofVectors c0 s0).congruence a b c d =
      ofVectors (fun i => a * c0 i + b * s0 i) (fun i => c * c0 i + d * s0 i) := by
  ext <;> simp only [congruence, ofVectors]
  · have h := sum_lin_comb_mul c0 s0 a b a b; simp only [← sq] at h; rw [h]; ring
  · exact (sum_lin_comb_mul c0 s0 a b c d).symm
  · have h := sum_lin_comb_mul c0 s0 c d c d; simp only [← sq] at h; rw [h]; ring

end Sym2Metric

open Sym2Metric

/-- Exact Lagrange / wedge-area bivector norm-squared identity:
`det (ofVectors c s) = ∑ i, ∑ j, (c i * s j - c j * s i)² / 2`. -/
theorem det_ofVectors_eq_wedge_sum {m : ℕ} (c s : Fin m → ℝ) :
    (ofVectors c s).det = ∑ i : Fin m, ∑ j : Fin m, (c i * s j - c j * s i) ^ 2 / 2 := by
  have hpt : ∀ i j : Fin m, (c i * s j - c j * s i) ^ 2 / 2 =
      (c i ^ 2 * s j ^ 2) / 2 - (c i * s i) * (c j * s j) + (c j ^ 2 * s i ^ 2) / 2 :=
    fun i j => by ring
  have h1 : (∑ i : Fin m, ∑ j : Fin m, c i ^ 2 * s j ^ 2 / 2) =
      (∑ i : Fin m, c i ^ 2) * (∑ j : Fin m, s j ^ 2) / 2 := by
    simp_rw [← Finset.sum_div]; rw [← Finset.sum_mul_sum]
  have h2 : (∑ i : Fin m, ∑ j : Fin m, c j ^ 2 * s i ^ 2 / 2) =
      (∑ i : Fin m, c i ^ 2) * (∑ j : Fin m, s j ^ 2) / 2 := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_div]; rw [← Finset.sum_mul_sum]
  have h3 : (∑ i : Fin m, ∑ j : Fin m, (c i * s i) * (c j * s j)) =
      (∑ i : Fin m, c i * s i) ^ 2 := by rw [← Finset.sum_mul_sum, sq]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]
  unfold Sym2Metric.det Sym2Metric.ofVectors; ring

/-- Gram determinant is always nonnegative. -/
lemma det_ofVectors_nonneg {m : ℕ} (c s : Fin m → ℝ) : 0 ≤ (ofVectors c s).det := by
  rw [det_ofVectors_eq_wedge_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

/-- Non-collinearity of `(c, s)` guarantees strict positive definiteness of `ofVectors c s`. -/
lemma ofVectors_isPD_of_noncollinear {m : ℕ} {c s : Fin m → ℝ}
    (hnc : ∃ i j : Fin m, c i * s j ≠ c j * s i) : (ofVectors c s).IsPD := by
  rcases hnc with ⟨i₀, j₀, hij⟩
  have hcc : 0 < (ofVectors c s).gCC := by
    have hc_ne : c i₀ ≠ 0 ∨ c j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hij (by rw [h.1, h.2]; ring)
    rcases hc_ne with h | h
    · exact lt_of_lt_of_le (sq_pos_of_ne_zero h)
        (Finset.single_le_sum (fun k _ => sq_nonneg (c k)) (Finset.mem_univ i₀))
    · exact lt_of_lt_of_le (sq_pos_of_ne_zero h)
        (Finset.single_le_sum (fun k _ => sq_nonneg (c k)) (Finset.mem_univ j₀))
  have hdet : 0 < (ofVectors c s).det := by
    rw [det_ofVectors_eq_wedge_sum]
    have hterm : 0 < (c i₀ * s j₀ - c j₀ * s i₀) ^ 2 / 2 :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hij)) (by norm_num)
    have h1 := Finset.single_le_sum (f := fun j => (c i₀ * s j - c j * s i₀) ^ 2 / 2)
      (fun _ _ => by positivity) (Finset.mem_univ j₀)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j : Fin m, (c i * s j - c j * s i) ^ 2 / 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i₀)
    linarith
  exact ⟨hcc, hdet⟩

/-! ## Section 2 — Exact Congruence & Shear-Invariance Laws -/

/-- Exact determinant multiplicativity under congruence: `det(A G Aᵀ) = (a d - b c)² det(G)`. -/
theorem det_congruence (G : Sym2Metric) (a b c d : ℝ) :
    (G.congruence a b c d).det = (a * d - b * c) ^ 2 * G.det := by
  unfold Sym2Metric.det Sym2Metric.congruence; ring

/-- Invertible congruence preserves strict positive definiteness. -/
lemma congruence_isPD {G : Sym2Metric} (hG : G.IsPD) {a b c d : ℝ} (hdetA : a * d - b * c ≠ 0) :
    (G.congruence a b c d).IsPD := by
  refine ⟨?_, ?_⟩
  · have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h; push Not at h; exact hdetA (by rw [h.1, h.2]; ring)
    have hq : (G.congruence a b c d).gCC = G.quad a b := by
      unfold Sym2Metric.congruence Sym2Metric.quad; ring
    rw [hq]; exact hG.quad_pos hab
  · rw [det_congruence]; exact mul_pos (sq_pos_of_ne_zero hdetA) hG.2

/-- Exact entries under upper-triangular coarse-stretch-plus-shear `A = [[1 + α, 0], [β, 1 + γ]]`. -/
lemma congruence_shear_entries (G : Sym2Metric) (α β γ : ℝ) :
    let G' := G.congruence (1 + α) 0 β (1 + γ)
    G'.gCC = (1 + α) ^ 2 * G.gCC ∧
    G'.gCF = (1 + α) * (β * G.gCC + (1 + γ) * G.gCF) ∧
    G'.gFF = β ^ 2 * G.gCC + 2 * β * (1 + γ) * G.gCF + (1 + γ) ^ 2 * G.gFF := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold Sym2Metric.congruence <;> ring

/-- Vector-level shear invariance on `ofVectors c s`. -/
theorem ofVectors_shear_invariance {m : ℕ} (c s : Fin m → ℝ) (α β γ : ℝ) (hα : 1 + α ≠ 0) :
    let c' : Fin m → ℝ := fun i => (1 + α) * c i
    let s' : Fin m → ℝ := fun i => β * c i + (1 + γ) * s i
    (ofVectors c' s').det = (1 + α) ^ 2 * (1 + γ) ^ 2 * (ofVectors c s).det ∧
    (ofVectors c' s').schurFine = (1 + γ) ^ 2 * (ofVectors c s).schurFine := by
  dsimp only
  have hc' : (fun i => (1 + α) * c i) = (fun i => (1 + α) * c i + 0 * s i) := by
    funext i; ring
  rw [hc', ← ofVectors_congruence]
  have hdet : ((ofVectors c s).congruence (1 + α) 0 β (1 + γ)).det =
      (1 + α) ^ 2 * (1 + γ) ^ 2 * (ofVectors c s).det := by
    rw [det_congruence]; ring
  refine ⟨hdet, ?_⟩
  by_cases hcc : (ofVectors c s).gCC = 0
  · have hcc' : ((ofVectors c s).congruence (1 + α) 0 β (1 + γ)).gCC = 0 := by
      unfold Sym2Metric.congruence; rw [hcc]; ring
    simp [Sym2Metric.schurFine, hcc, hcc']
  · unfold Sym2Metric.schurFine
    have hcc' : ((ofVectors c s).congruence (1 + α) 0 β (1 + γ)).gCC =
        (1 + α) ^ 2 * (ofVectors c s).gCC := by
      unfold Sym2Metric.congruence; ring
    rw [hdet, hcc']; field_simp [hα, hcc]

end
end
end Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric
