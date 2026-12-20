module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
/-!
# Paper.Library.CoherentFitting.SpectralAndHinges.KurtosisFiberFreezingThreshold

Reusable coordinate-free directional-kurtosis fiber-freezing library primitives (limit-purged):
1. Rank-1 perturbation norm-square & orthogonal split (`normSq`, `rankOnePerturb_mulVec`,
   `rankOnePerturbNormSq`).
2. Distribution-free second-order log-drift functional & cumulant split
   (`distribution_free_fiber_log_drift_split`, `kurtosis_log_drift_factorization`).
3. `O(d)`-equivariant rotated ICA principal-axis and standard-basis threshold corollaries
   (`rotated_ica_principal_axis_kurtosis_threshold`, `independent_coord_universal_kurtosis_threshold`).
4. Sparse-Rademacher product-measure moment helpers (`sparseRadMarginal_moments`,
   `prod_expect_single`, `prod_expect_pair`, `prod_factor_sum`).

The monograph master theorem `universal_kurtosis_fiber_freezing_threshold` and its high-dimensional
sparse-Rademacher vs. elliptical barrier assembly live in
`Paper.Chapters.Ch11_SpectralFilterFlatMinima.KurtosisFiberFreezing`.
-/
@[expose] public section
namespace Paper.Library.CoherentFitting.SpectralAndHinges.KurtosisFiberFreezingThreshold
open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! ### Section 1: Coordinate-Free Rank-1 Perturbation Norm-Square & Orthogonal Split -/

/-- Euclidean squared norm `‖v‖₂² = v ⬝ᵥ v = ∑ i, v_i²` on any finite index domain `I`. -/
def normSq {I : Type*} [Fintype I] (v : I → ℝ) : ℝ := dotProduct v v

lemma normSq_eq_sum_sq {I : Type*} [Fintype I] (v : I → ℝ) : normSq v = ∑ i : I, (v i) ^ 2 := by
  unfold normSq dotProduct; exact Finset.sum_congr rfl fun _ _ => (sq _).symm

lemma normSq_nonneg {I : Type*} [Fintype I] (v : I → ℝ) : 0 ≤ normSq v := by
  rw [normSq_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Rank-1 matrix action `(I + η ξ x xᵀ) u = u + (η ξ (x ⬝ᵥ u)) • x`. -/
lemma rankOnePerturb_mulVec {I : Type*} [Fintype I] [DecidableEq I] (u x : I → ℝ) (η ξ : ℝ) :
    ((1 + (η * ξ) • Matrix.vecMulVec x x) : Matrix I I ℝ) *ᵥ u =
      u + (η * ξ * dotProduct x u) • x := by
  have hmv : Matrix.vecMulVec x x *ᵥ u = (dotProduct x u) • x := by
    ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hmv, smul_smul]

/-- Exact finite-`η` rank-1 norm-square expansion and orthogonal split along any unit vector `u`. -/
theorem rankOnePerturbNormSq {I : Type*} [Fintype I] {u : I → ℝ} (hu : dotProduct u u = 1) (x : I → ℝ) (η ξ : ℝ) :
    normSq (u + (η * ξ * dotProduct x u) • x) =
        1 + 2 * η * ξ * (dotProduct x u) ^ 2 + η ^ 2 * ξ ^ 2 * (dotProduct x u) ^ 2 * normSq x ∧
      normSq x = (dotProduct x u) ^ 2 + normSq (x - (dotProduct x u) • u) := by
  unfold normSq; refine ⟨?_, ?_⟩
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hu, dotProduct_comm u x]; ring
  · simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hu, dotProduct_comm u x]; ring

/-! ### Section 2: Distribution-Free Second-Order Log-Drift Functional & Cumulant Split -/

/-- Directional variance `λ_u = E[⟨x, u⟩²]` along probe vector `u`. -/
def longVar {S I : Type*} [Fintype S] [Fintype I] (w : S → ℝ) (x : S → I → ℝ) (u : I → ℝ) : ℝ :=
  ∑ s : S, w s * (dotProduct (x s) u) ^ 2

def totalTrace {S I : Type*} [Fintype S] [Fintype I] (w : S → ℝ) (x : S → I → ℝ) : ℝ :=
  ∑ s : S, w s * normSq (x s)

def fourthMom {S I : Type*} [Fintype S] [Fintype I] (w : S → ℝ) (x : S → I → ℝ) (u : I → ℝ) : ℝ :=
  ∑ s : S, w s * (dotProduct (x s) u) ^ 4

def crossPerpMom {S I : Type*} [Fintype S] [Fintype I] (w : S → ℝ) (x : S → I → ℝ) (u : I → ℝ) : ℝ :=
  ∑ s : S, w s * ((dotProduct (x s) u) ^ 2 * normSq (x s - (dotProduct (x s) u) • u))

/-- Derivative-free limit-purged second-order stochastic log-drift `(1/2) σ_ξ² (E[x_u² ‖x_⊥‖²] - E[x_u⁴])`. -/
def secondOrderLogDrift {S I : Type*} [Fintype S] [Fintype I]
    (w : S → ℝ) (x : S → I → ℝ) (σ_ξ_sq : ℝ) (u : I → ℝ) : ℝ :=
  (1 / 2 : ℝ) * σ_ξ_sq * (crossPerpMom w x u - fourthMom w x u)

def dirKurtosis {S I : Type*} [Fintype S] [Fintype I] (w : S → ℝ) (x : S → I → ℝ) (u : I → ℝ) : ℝ :=
  fourthMom w x u / (longVar w x u) ^ 2

def normCrossMom {S I : Type*} [Fintype S] [Fintype I] (w : S → ℝ) (x : S → I → ℝ) (u : I → ℝ) : ℝ :=
  crossPerpMom w x u / (longVar w x u) ^ 2

def effDim {S I : Type*} [Fintype S] [Fintype I] (w : S → ℝ) (x : S → I → ℝ) (u : I → ℝ) : ℝ :=
  totalTrace w x / longVar w x u

/-- **Theorem 1 (`distribution_free_fiber_log_drift_split`)**:
Exact second-order cumulant identity `E[(1/2) δ_2 - (1/4) δ_1²] = η² secondOrderLogDrift` for any
unit probe direction `u`, and universal distribution-free freezing criterion `χ_⊥(u) < κ_4(u)`. -/
theorem distribution_free_fiber_log_drift_split {S I : Type*} [Fintype S] [Fintype I]
    (w : S → ℝ) (x : S → I → ℝ) {u : I → ℝ} (hu : dotProduct u u = 1) (η σ_ξ_sq : ℝ) :
    (∑ s : S, w s * ((1 / 2 : ℝ) * (η ^ 2 * σ_ξ_sq * (dotProduct (x s) u) ^ 2 * normSq (x s)) -
        (1 / 4 : ℝ) * (2 * η * (dotProduct (x s) u) ^ 2) ^ 2 * σ_ξ_sq)) =
      η ^ 2 * secondOrderLogDrift w x σ_ξ_sq u ∧
    (0 < σ_ξ_sq → 0 < longVar w x u →
      (secondOrderLogDrift w x σ_ξ_sq u < 0 ↔ normCrossMom w x u < dirKurtosis w x u)) := by
  refine ⟨?_, fun hσ hlam => ?_⟩
  · unfold secondOrderLogDrift crossPerpMom fourthMom
    calc ∑ s : S, w s * ((1 / 2 : ℝ) * (η ^ 2 * σ_ξ_sq * (dotProduct (x s) u) ^ 2 * normSq (x s)) -
            (1 / 4 : ℝ) * (2 * η * (dotProduct (x s) u) ^ 2) ^ 2 * σ_ξ_sq)
        = ∑ s : S, ((1 / 2 : ℝ) * η ^ 2 * σ_ξ_sq *
            (w s * ((dotProduct (x s) u) ^ 2 * normSq (x s - (dotProduct (x s) u) • u)) -
             w s * (dotProduct (x s) u) ^ 4)) :=
          Finset.sum_congr rfl fun s _ => by rw [(rankOnePerturbNormSq hu (x s) 0 0).2]; ring
      _ = η ^ 2 * ((1 / 2 : ℝ) * σ_ξ_sq *
            ((∑ s : S, w s * ((dotProduct (x s) u) ^ 2 * normSq (x s - (dotProduct (x s) u) • u))) -
             (∑ s : S, w s * (dotProduct (x s) u) ^ 4))) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]; ring
  · unfold secondOrderLogDrift normCrossMom dirKurtosis
    have hcoeff : 0 < (1 / 2 : ℝ) * σ_ξ_sq := by positivity
    have hlam2 : 0 < (longVar w x u) ^ 2 := sq_pos_of_pos hlam
    refine ⟨fun hlt => (div_lt_div_iff_of_pos_right hlam2).mpr ?_, fun hlt => ?_⟩
    · by_contra hge; push Not at hge; linarith [mul_nonneg hcoeff.le (sub_nonneg.mpr hge)]
    · exact mul_neg_of_pos_of_neg hcoeff (sub_neg.mpr ((div_lt_div_iff_of_pos_right hlam2).mp hlt))

/-! ### Section 3: Algebraic Kurtosis Factorization & Rotated ICA Principal Axes -/

/-- Algebraic core behind the directional-kurtosis freezing threshold: under variance factorization
`crossPerpMom = longVar * (totalTrace - longVar)`, `secondOrderLogDrift` factors as
`(1/2) σ_ξ² λ_u² (d_eff(u) - (1 + κ_4(u)))`. -/
lemma kurtosis_log_drift_factorization {S I : Type*} [Fintype S] [Fintype I]
    (w : S → ℝ) (x : S → I → ℝ) {u : I → ℝ}
    {σ_ξ_sq : ℝ} (hσ : 0 < σ_ξ_sq) (hlam : 0 < longVar w x u)
    (hfact : crossPerpMom w x u = longVar w x u * (totalTrace w x - longVar w x u)) :
    crossPerpMom w x u = (longVar w x u) ^ 2 * (effDim w x u - 1) ∧
    secondOrderLogDrift w x σ_ξ_sq u =
      (1 / 2 : ℝ) * σ_ξ_sq * (longVar w x u) ^ 2 * (effDim w x u - (1 + dirKurtosis w x u)) ∧
    (secondOrderLogDrift w x σ_ξ_sq u < 0 ↔ effDim w x u < 1 + dirKurtosis w x u) := by
  have hcross : crossPerpMom w x u = (longVar w x u) ^ 2 * (effDim w x u - 1) := by
    rw [hfact]; unfold effDim; field_simp [hlam.ne']
  have hfourth : fourthMom w x u = (longVar w x u) ^ 2 * dirKurtosis w x u := by
    unfold dirKurtosis; field_simp [hlam.ne']
  have hdrift : secondOrderLogDrift w x σ_ξ_sq u =
      (1 / 2 : ℝ) * σ_ξ_sq * (longVar w x u) ^ 2 * (effDim w x u - (1 + dirKurtosis w x u)) := by
    unfold secondOrderLogDrift; rw [hcross, hfourth]; ring
  have hpos : 0 < (1 / 2 : ℝ) * σ_ξ_sq * (longVar w x u) ^ 2 := by positivity
  refine ⟨hcross, hdrift, ?_⟩; rw [hdrift]
  exact ⟨fun h => by by_contra hge; push Not at hge; linarith [mul_nonneg hpos.le (sub_nonneg.mpr hge)],
    fun h => mul_neg_of_pos_of_neg hpos (sub_neg.mpr h)⟩

/-- Orthogonal matrices preserve Euclidean dot products. -/
lemma dotProduct_mulVec_orthogonal {I : Type*} [Fintype I] [DecidableEq I]
    {O : Matrix I I ℝ} (hO : Oᵀ * O = 1) (a b : I → ℝ) :
    dotProduct (O *ᵥ a) (O *ᵥ b) = dotProduct a b := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]

/-- **Theorem 2B (`rotated_ica_principal_axis_kurtosis_threshold`)**:
In ANY rotated orthonormal basis `O : Matrix I I ℝ` (`Oᵀ * O = 1`) over latent features `z`
(`x s = O *ᵥ z s`) with pairwise second-moment factorization along `i₀`, the rotated principal axis
`u = O *ᵥ Pi.single i₀ 1` satisfies `O(d)` invariance and `secondOrderLogDrift < 0 ↔ d_eff < 1 + κ_4`. -/
theorem rotated_ica_principal_axis_kurtosis_threshold {S I : Type*} [Fintype S] [Fintype I]
    [DecidableEq I] (w : S → ℝ) (z : S → I → ℝ) {O : Matrix I I ℝ} (hO : Oᵀ * O = 1)
    (i₀ : I) {σ_ξ_sq : ℝ} (hσ : 0 < σ_ξ_sq) (hlam : 0 < ∑ s : S, w s * (z s i₀) ^ 2)
    (hindep : ∀ j : I, j ≠ i₀ →
      (∑ s : S, w s * ((z s i₀) ^ 2 * (z s j) ^ 2)) =
        (∑ s : S, w s * (z s i₀) ^ 2) * (∑ s : S, w s * (z s j) ^ 2)) :
    let x : S → I → ℝ := fun s => O *ᵥ z s; let u : I → ℝ := O *ᵥ Pi.single i₀ 1
    dotProduct u u = 1 ∧ longVar w x u = ∑ s : S, w s * (z s i₀) ^ 2 ∧
    totalTrace w x = totalTrace w z ∧
    crossPerpMom w x u = longVar w x u * (totalTrace w x - longVar w x u) ∧
    (secondOrderLogDrift w x σ_ξ_sq u < 0 ↔ effDim w x u < 1 + dirKurtosis w x u) := by
  intro x u
  have hu : dotProduct u u = 1 := by
    dsimp [u]; rw [dotProduct_mulVec_orthogonal hO]; simp [dotProduct, Pi.single_apply]
  have hproj : ∀ s : S, dotProduct (x s) u = z s i₀ := fun s => by
    dsimp [x, u]; rw [dotProduct_mulVec_orthogonal hO]; simp [dotProduct, Pi.single_apply]
  have hnorm : ∀ s : S, normSq (x s) = normSq (z s) := fun s =>
    dotProduct_mulVec_orthogonal hO (z s) (z s)
  have hlong : longVar w x u = ∑ s : S, w s * (z s i₀) ^ 2 :=
    Finset.sum_congr rfl fun s _ => by rw [hproj s]
  have htrace : totalTrace w x = totalTrace w z :=
    Finset.sum_congr rfl fun s _ => by rw [hnorm s]
  have hperp : ∀ s : S, normSq (x s - (dotProduct (x s) u) • u) =
      ∑ j ∈ Finset.univ.erase i₀, (z s j) ^ 2 := fun s => by
    have hsplit := (rankOnePerturbNormSq hu (x s) 0 0).2
    have hsum := Finset.add_sum_erase Finset.univ (fun j : I => (z s j) ^ 2) (Finset.mem_univ i₀)
    rw [hnorm s, normSq_eq_sum_sq (z s)] at hsplit; rw [← hproj s] at hsum; linarith
  have hfact : crossPerpMom w x u = longVar w x u * (totalTrace w x - longVar w x u) := by
    unfold crossPerpMom
    calc ∑ s : S, w s * ((dotProduct (x s) u) ^ 2 * normSq (x s - (dotProduct (x s) u) • u))
        = ∑ s : S, ∑ j ∈ Finset.univ.erase i₀, w s * ((z s i₀) ^ 2 * (z s j) ^ 2) :=
          Finset.sum_congr rfl fun s _ => by rw [hperp s, hproj s, Finset.mul_sum, Finset.mul_sum]
      _ = ∑ j ∈ Finset.univ.erase i₀, ∑ s : S, w s * ((z s i₀) ^ 2 * (z s j) ^ 2) := Finset.sum_comm
      _ = (∑ s : S, w s * (z s i₀) ^ 2) *
            ∑ j ∈ Finset.univ.erase i₀, ∑ s : S, w s * (z s j) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j hj => hindep j (Finset.ne_of_mem_erase hj)
      _ = longVar w x u * (totalTrace w x - longVar w x u) := by
          rw [hlong, htrace]; unfold totalTrace
          have htr_z : (∑ s : S, w s * normSq (z s)) = ∑ j : I, ∑ s : S, w s * (z s j) ^ 2 := by
            simp_rw [normSq_eq_sum_sq, Finset.mul_sum]; exact Finset.sum_comm
          have herase := Finset.add_sum_erase Finset.univ
            (fun j : I => ∑ s : S, w s * (z s j) ^ 2) (Finset.mem_univ i₀)
          rw [htr_z]; congr 1; linarith
  have hlam_x : 0 < longVar w x u := by rwa [hlong]
  exact ⟨hu, hlong, htrace, hfact,
    (kurtosis_log_drift_factorization w x hσ hlam_x hfact).2.2⟩

/-- **Corollary 2C (`independent_coord_universal_kurtosis_threshold`)**:
Standard-basis specialization (`O = 1`, `u = Pi.single i₀ 1`). -/
theorem independent_coord_universal_kurtosis_threshold {S I : Type*} [Fintype S] [Fintype I]
    [DecidableEq I] (w : S → ℝ) (x : S → I → ℝ) (i₀ : I) {σ_ξ_sq : ℝ} (hσ : 0 < σ_ξ_sq)
    (hlam : 0 < ∑ s : S, w s * (x s i₀) ^ 2)
    (hindep : ∀ j : I, j ≠ i₀ →
      (∑ s : S, w s * ((x s i₀) ^ 2 * (x s j) ^ 2)) =
        (∑ s : S, w s * (x s i₀) ^ 2) * (∑ s : S, w s * (x s j) ^ 2)) :
    let e : I → ℝ := Pi.single i₀ 1
    secondOrderLogDrift w x σ_ξ_sq e =
      (1 / 2 : ℝ) * σ_ξ_sq * (longVar w x e) ^ 2 * (effDim w x e - (1 + dirKurtosis w x e)) ∧
    (secondOrderLogDrift w x σ_ξ_sq e < 0 ↔ effDim w x e < 1 + dirKurtosis w x e) := by
  have hrot := rotated_ica_principal_axis_kurtosis_threshold w x
    (by simp : (1 : Matrix I I ℝ)ᵀ * 1 = 1) i₀ hσ hlam hindep
  dsimp only at hrot; simp only [Matrix.one_mulVec] at hrot
  have hlam_e : 0 < longVar w x (Pi.single i₀ 1) := by rwa [hrot.2.1]
  have hm := kurtosis_log_drift_factorization w x hσ hlam_e hrot.2.2.2.1
  exact ⟨hm.2.1, hm.2.2⟩

/-! ### Section 4: Sparse-Rademacher & Product-Measure Moment Primitives -/

def sparseRadMarginalW (p : ℝ) : Fin 3 → ℝ := ![1 - p, p / 2, p / 2]
def sparseRadMarginalVal (a : ℝ) : Fin 3 → ℝ := ![0, a, -a]
def sparseRadWeight (I : Type*) [Fintype I] (p : ℝ) (ω : I → Fin 3) : ℝ :=
  ∏ i : I, sparseRadMarginalW p (ω i)
def sparseRadFeat {I : Type*} [Fintype I] (O : Matrix I I ℝ) (a : ℝ) (ω : I → Fin 3) : I → ℝ :=
  O *ᵥ fun i => sparseRadMarginalVal a (ω i)

lemma sparseRadMarginal_moments {p a : ℝ} (hp : p ≠ 0) (hpa : p * a ^ 2 = 1) :
    (∑ c : Fin 3, sparseRadMarginalW p c) = 1 ∧
    (∑ c : Fin 3, sparseRadMarginalW p c * (sparseRadMarginalVal a c) ^ 2) = 1 ∧
    (∑ c : Fin 3, sparseRadMarginalW p c * (sparseRadMarginalVal a c) ^ 4) = 1 / p := by
  have ha2 : a ^ 2 = 1 / p := by field_simp [hp]; linarith
  refine ⟨by simp [Fin.sum_univ_three, sparseRadMarginalW]; ring,
    by simp [Fin.sum_univ_three, sparseRadMarginalW, sparseRadMarginalVal]; linarith, ?_⟩
  simp only [Fin.sum_univ_three, sparseRadMarginalW, sparseRadMarginalVal, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  calc (1 - p) * 0 ^ 4 + p / 2 * a ^ 4 + p / 2 * (-a) ^ 4 = (p * a ^ 2) * a ^ 2 := by ring
    _ = 1 / p := by rw [hpa, one_mul, ha2]

lemma prod_expect_single {I : Type*} [Fintype I] [DecidableEq I]
    {w₁ : Fin 3 → ℝ} (hw₁ : ∑ c : Fin 3, w₁ c = 1) (i₀ : I) (f : Fin 3 → ℝ) :
    (∑ ω : I → Fin 3, (∏ i : I, w₁ (ω i)) * f (ω i₀)) = ∑ c : Fin 3, w₁ c * f c := by
  have hpt : ∀ ω : I → Fin 3, (∏ i : I, w₁ (ω i)) * f (ω i₀) =
      ∏ i : I, (if i = i₀ then w₁ (ω i) * f (ω i) else w₁ (ω i)) := fun ω => by
    have h1 := Finset.mul_prod_erase Finset.univ
      (fun i : I => if i = i₀ then w₁ (ω i) * f (ω i) else w₁ (ω i)) (Finset.mem_univ i₀)
    have h2 := Finset.mul_prod_erase Finset.univ (fun i : I => w₁ (ω i)) (Finset.mem_univ i₀)
    have heq : (∏ i ∈ Finset.univ.erase i₀, if i = i₀ then w₁ (ω i) * f (ω i) else w₁ (ω i)) =
        ∏ i ∈ Finset.univ.erase i₀, w₁ (ω i) :=
      Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    rw [← h1, heq]; simp only [↓reduceIte]; rw [← h2]; ring
  simp_rw [hpt, ← Fintype.prod_sum (fun i c => if i = i₀ then w₁ c * f c else w₁ c)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i : I => ∑ c : Fin 3, if i = i₀ then w₁ c * f c else w₁ c) (Finset.mem_univ i₀)]
  rw [Finset.prod_eq_one fun i hi => by simpa [Finset.ne_of_mem_erase hi] using hw₁, mul_one]; simp

lemma prod_expect_pair {I : Type*} [Fintype I] [DecidableEq I]
    {w₁ : Fin 3 → ℝ} (hw₁ : ∑ c : Fin 3, w₁ c = 1) {i₀ j₀ : I} (hne : j₀ ≠ i₀) (f g : Fin 3 → ℝ) :
    (∑ ω : I → Fin 3, (∏ i : I, w₁ (ω i)) * (f (ω i₀) * g (ω j₀))) =
      (∑ c : Fin 3, w₁ c * f c) * (∑ c : Fin 3, w₁ c * g c) := by
  let F : I → Fin 3 → ℝ := fun i c =>
    if i = i₀ then w₁ c * f c else if i = j₀ then w₁ c * g c else w₁ c
  have hj : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₀⟩
  have hpt : ∀ ω : I → Fin 3, (∏ i : I, w₁ (ω i)) * (f (ω i₀) * g (ω j₀)) =
      ∏ i : I, F i (ω i) := fun ω => by
    have hF1 := Finset.mul_prod_erase Finset.univ (fun i => F i (ω i)) (Finset.mem_univ i₀)
    have hF2 := Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i => F i (ω i)) hj
    have hwA := Finset.mul_prod_erase Finset.univ (fun i : I => w₁ (ω i)) (Finset.mem_univ i₀)
    have hwB := Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i : I => w₁ (ω i)) hj
    have hrest : (∏ i ∈ (Finset.univ.erase i₀).erase j₀, F i (ω i)) =
        ∏ i ∈ (Finset.univ.erase i₀).erase j₀, w₁ (ω i) :=
      Finset.prod_congr rfl fun i hi => by
        simp [F, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
    have hFi : F i₀ (ω i₀) = w₁ (ω i₀) * f (ω i₀) := by simp [F]
    have hFj : F j₀ (ω j₀) = w₁ (ω j₀) * g (ω j₀) := by simp [F, hne]
    rw [← hF1, ← hF2, hrest, hFi, hFj, ← hwA, ← hwB]; ring
  simp_rw [hpt, ← Fintype.prod_sum F]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ c : Fin 3, F i c) (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i => ∑ c : Fin 3, F i c) hj]
  have hrest1 : (∏ i ∈ (Finset.univ.erase i₀).erase j₀, ∑ c : Fin 3, F i c) = 1 :=
    Finset.prod_eq_one fun i hi => by
      simpa [F, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
        (Finset.mem_erase.mp hi).1] using hw₁
  rw [hrest1, mul_one]; simp [F, hne]

lemma prod_factor_sum {R S : Type*} [Fintype R] [Fintype S] (a : R → ℝ) (b : S → ℝ) :
    (∑ qs : R × S, a qs.1 * b qs.2) = (∑ q : R, a q) * (∑ s : S, b s) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum Finset.univ b (a q)).symm

end
end Paper.Library.CoherentFitting.SpectralAndHinges.KurtosisFiberFreezingThreshold
end
