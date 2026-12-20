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
# Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerJetBundle — Interface Mean–Variance Primitives & Jet Cascade Algebra

Reusable algebraic primitives and identities for the interface mean–variance geometry and
multilayer 2-jet / 3-jet cascade (zero `sorry`, zero Taylor remainders, zero `η → 0`, zero calculus/limits):
1. Interface inner product, squared norm, bivector area `interfaceAreaSq`, dispersion, tension,
   permeability, and `interfaceTanSq`, together with `interfaceAreaSq_nonneg`,
   `interface_mean_variance_split`, `interface_area_step_law`, and `prod_one_add_ge_one_add_sum`.
2. Multilayer 2-jet budget `jet2Budget`, pairwise cross-layer 3-jet cascade `jet3CrossCascade`,
   and the exact identity `two_mul_jet3CrossCascade`.
(Assembled into Theorems 15.9 and 15.10 in
`Paper.Chapters.Ch13_CoherentFittingDynamics.LockStepAndEuler.InterfaceMeanVarianceCascade`.) -/

namespace Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerJetBundle

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## 1. Interface Mean–Variance Primitives & Dinh Gauge Invariance -/

/-- Euclidean inner product `∑ j, u j * v j` on `Fin m → ℝ`. -/
def vecDot {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, u j * v j

/-- Squared Euclidean norm `∑ j, (u j) ^ 2` on `Fin m → ℝ`. -/
def vecSqNorm {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (u j) ^ 2

/-- Squared bivector area `A_V² = ‖h‖² ‖p‖² - ⟨h, p⟩²` of an interface pair `(h, p)`. -/
def interfaceAreaSq {m : ℕ} (h p : Fin m → ℝ) : ℝ :=
  vecSqNorm h * vecSqNorm p - (vecDot h p) ^ 2

/-- Variance (dispersion) part `D_V = ‖p - (⟨h, p⟩ / ‖h‖²) h‖²` of `p` orthogonal to `h`. -/
def interfaceDispersion {m : ℕ} (h p : Fin m → ℝ) : ℝ :=
  vecSqNorm (fun j => p j - (vecDot h p / vecSqNorm h) * h j)

/-- Dinh-invariant interface tension `τ_V = ‖h‖² ‖p‖² / ⟨h, p⟩² = sec² θ_V`. -/
def interfaceTension {m : ℕ} (h p : Fin m → ℝ) : ℝ :=
  vecSqNorm h * vecSqNorm p / (vecDot h p) ^ 2

/-- Interface permeability `p_V = τ_V⁻¹ = ⟨h, p⟩² / (‖h‖² ‖p‖²) = cos² θ_V`. -/
def interfacePermeability {m : ℕ} (h p : Fin m → ℝ) : ℝ :=
  (vecDot h p) ^ 2 / (vecSqNorm h * vecSqNorm p)

/-- Variance-to-mean² ratio `tan² θ_V = A_V² / ⟨h, p⟩²`. -/
def interfaceTanSq {m : ℕ} (h p : Fin m → ℝ) : ℝ :=
  interfaceAreaSq h p / (vecDot h p) ^ 2

lemma vecSqNorm_nonneg {m : ℕ} (u : Fin m → ℝ) : 0 ≤ vecSqNorm u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma vecDot_comm {m : ℕ} (u v : Fin m → ℝ) : vecDot u v = vecDot v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _
lemma vecDot_add_left {m : ℕ} (u₁ u₂ v : Fin m → ℝ) :
    vecDot (fun j => u₁ j + u₂ j) v = vecDot u₁ v + vecDot u₂ v := by
  unfold vecDot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma vecDot_add_right {m : ℕ} (u v₁ v₂ : Fin m → ℝ) :
    vecDot u (fun j => v₁ j + v₂ j) = vecDot u v₁ + vecDot u v₂ := by
  unfold vecDot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma vecDot_smul_left {m : ℕ} (c : ℝ) (u v : Fin m → ℝ) :
    vecDot (fun j => c * u j) v = c * vecDot u v := by
  unfold vecDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma vecDot_smul_right {m : ℕ} (c : ℝ) (u v : Fin m → ℝ) :
    vecDot u (fun j => c * v j) = c * vecDot u v := by
  unfold vecDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma vecSqNorm_smul {m : ℕ} (c : ℝ) (u : Fin m → ℝ) :
    vecSqNorm (fun j => c * u j) = c ^ 2 * vecSqNorm u := by
  unfold vecSqNorm; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma vecSqNorm_add {m : ℕ} (u v : Fin m → ℝ) :
    vecSqNorm (fun j => u j + v j) = vecSqNorm u + 2 * vecDot u v + vecSqNorm v := by
  unfold vecSqNorm vecDot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
lemma vecSqNorm_add_of_orth {m : ℕ} {u v : Fin m → ℝ} (huv : vecDot u v = 0) :
    vecSqNorm (fun j => u j + v j) = vecSqNorm u + vecSqNorm v := by
  rw [vecSqNorm_add, huv]; ring

/-- Exact Cauchy–Schwarz / Lagrange bivector identity: `interfaceAreaSq h p ≥ 0`. -/
lemma interfaceAreaSq_nonneg {m : ℕ} (h p : Fin m → ℝ) : 0 ≤ interfaceAreaSq h p := by
  have hlag : 2 * interfaceAreaSq h p =
      ∑ i : Fin m, ∑ j : Fin m, (h i * p j - h j * p i) ^ 2 := by
    unfold interfaceAreaSq vecSqNorm vecDot
    have h1 :
        ∑ i : Fin m, ∑ j : Fin m, (h i * p j - h j * p i) ^ 2 =
          (∑ i : Fin m, ∑ j : Fin m, (h i) ^ 2 * (p j) ^ 2)
          - 2 * (∑ i : Fin m, ∑ j : Fin m, (h i * p i) * (h j * p j))
          + (∑ i : Fin m, ∑ j : Fin m, (h j) ^ 2 * (p i) ^ 2) := by
      have hpt : ∀ i j : Fin m, (h i * p j - h j * p i) ^ 2 =
          (h i) ^ 2 * (p j) ^ 2 - 2 * ((h i * p i) * (h j * p j)) + (h j) ^ 2 * (p i) ^ 2 :=
        fun i j => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h2 : ∑ i : Fin m, ∑ j : Fin m, 2 * ((h i * p i) * (h j * p j)) =
          2 * ∑ i : Fin m, ∑ j : Fin m, (h i * p i) * (h j * p j) := by
        simp_rw [← Finset.mul_sum]
      rw [h2]
    rw [h1]
    have hA : ∑ i : Fin m, ∑ j : Fin m, (h i) ^ 2 * (p j) ^ 2 =
        (∑ i : Fin m, (h i) ^ 2) * (∑ j : Fin m, (p j) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    have hB : ∑ i : Fin m, ∑ j : Fin m, (h j) ^ 2 * (p i) ^ 2 =
        (∑ i : Fin m, (h i) ^ 2) * (∑ j : Fin m, (p j) ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
    have hC : ∑ i : Fin m, ∑ j : Fin m, (h i * p i) * (h j * p j) =
        (∑ i : Fin m, h i * p i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    rw [hA, hB, hC]
    ring
  have hsum : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (h i * p j - h j * p i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Exact mean–variance split `(A1)`: `‖p‖² = F² / ‖h‖² + D_V` and `A_V² = ‖h‖² D_V`. -/
lemma interface_mean_variance_split {m : ℕ} (h p : Fin m → ℝ) (hh : 0 < vecSqNorm h) :
    vecSqNorm p = (vecDot h p) ^ 2 / vecSqNorm h + interfaceDispersion h p ∧
    interfaceAreaSq h p = vecSqNorm h * interfaceDispersion h p := by
  have hne : vecSqNorm h ≠ 0 := hh.ne'
  set c : ℝ := vecDot h p / vecSqNorm h
  have hdisp : interfaceDispersion h p =
      vecSqNorm p - 2 * c * vecDot h p + c ^ 2 * vecSqNorm h := by
    unfold interfaceDispersion
    change vecSqNorm (fun j => p j - c * h j) = vecSqNorm p - 2 * c * vecDot h p + c ^ 2 * vecSqNorm h
    unfold vecSqNorm vecDot
    have hpt : ∀ j : Fin m, (p j - c * h j) ^ 2 =
        (p j) ^ 2 - (2 * c) * (h j * p j) + c ^ 2 * (h j) ^ 2 := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => hpt j,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsimp : interfaceDispersion h p = vecSqNorm p - (vecDot h p) ^ 2 / vecSqNorm h := by
    rw [hdisp]
    dsimp [c]
    field_simp [hne]
    ring
  refine ⟨by linarith, ?_⟩
  unfold interfaceAreaSq
  rw [hsimp]
  field_simp [hne]

/-- Exact 2×2 in-plane + orthogonal out-of-plane area law `(A2)`. -/
lemma interface_area_step_law {m : ℕ} (h p x y : Fin m → ℝ)
    (m11 m12 m21 m22 : ℝ)
    (hhx : vecDot h x = 0) (hpx : vecDot p x = 0)
    (hhy : vecDot h y = 0) (hpy : vecDot p y = 0) :
    let u : Fin m → ℝ := fun j => m11 * h j + m12 * p j
    let v : Fin m → ℝ := fun j => m21 * h j + m22 * p j
    let h' : Fin m → ℝ := fun j => u j + x j
    let p' : Fin m → ℝ := fun j => v j + y j
    interfaceAreaSq h' p' =
      (m11 * m22 - m12 * m21) ^ 2 * interfaceAreaSq h p +
      (vecSqNorm u * vecSqNorm y + vecSqNorm x * vecSqNorm v - 2 * vecDot u v * vecDot x y) +
      interfaceAreaSq x y ∧
    (m11 * m22 - m12 * m21) ^ 2 * interfaceAreaSq h p ≤ interfaceAreaSq h' p' := by
  intro u v h' p'
  have hux : vecDot u x = 0 := by
    change vecDot (fun j => m11 * h j + m12 * p j) x = 0
    rw [vecDot_add_left, vecDot_smul_left, vecDot_smul_left, hhx, hpx]; ring
  have huy : vecDot u y = 0 := by
    change vecDot (fun j => m11 * h j + m12 * p j) y = 0
    rw [vecDot_add_left, vecDot_smul_left, vecDot_smul_left, hhy, hpy]; ring
  have hvx : vecDot v x = 0 := by
    change vecDot (fun j => m21 * h j + m22 * p j) x = 0
    rw [vecDot_add_left, vecDot_smul_left, vecDot_smul_left, hhx, hpx]; ring
  have hvy : vecDot v y = 0 := by
    change vecDot (fun j => m21 * h j + m22 * p j) y = 0
    rw [vecDot_add_left, vecDot_smul_left, vecDot_smul_left, hhy, hpy]; ring
  have hxv : vecDot x v = 0 := by rw [vecDot_comm, hvx]
  have hnh' : vecSqNorm h' = vecSqNorm u + vecSqNorm x := vecSqNorm_add_of_orth hux
  have hnp' : vecSqNorm p' = vecSqNorm v + vecSqNorm y := vecSqNorm_add_of_orth hvy
  have hdhp' : vecDot h' p' = vecDot u v + vecDot x y := by
    change vecDot (fun j => u j + x j) (fun j => v j + y j) = vecDot u v + vecDot x y
    rw [vecDot_add_left, vecDot_add_right u v y, vecDot_add_right x v y, huy, hxv]
    ring
  have hnu : vecSqNorm u = m11 ^ 2 * vecSqNorm h + 2 * m11 * m12 * vecDot h p + m12 ^ 2 * vecSqNorm p := by
    change vecSqNorm (fun j => m11 * h j + m12 * p j) = _
    rw [vecSqNorm_add, vecSqNorm_smul, vecSqNorm_smul, vecDot_smul_left, vecDot_smul_right]
    ring
  have hnv : vecSqNorm v = m21 ^ 2 * vecSqNorm h + 2 * m21 * m22 * vecDot h p + m22 ^ 2 * vecSqNorm p := by
    change vecSqNorm (fun j => m21 * h j + m22 * p j) = _
    rw [vecSqNorm_add, vecSqNorm_smul, vecSqNorm_smul, vecDot_smul_left, vecDot_smul_right]
    ring
  have hduv : vecDot u v =
      m11 * m21 * vecSqNorm h + (m11 * m22 + m12 * m21) * vecDot h p + m12 * m22 * vecSqNorm p := by
    change vecDot (fun j => m11 * h j + m12 * p j) (fun j => m21 * h j + m22 * p j) = _
    rw [vecDot_add_left, vecDot_add_right, vecDot_add_right,
      vecDot_smul_left, vecDot_smul_right, vecDot_smul_left, vecDot_smul_right,
      vecDot_smul_left, vecDot_smul_right, vecDot_smul_left, vecDot_smul_right, vecDot_comm p h]
    have hhh : vecDot h h = vecSqNorm h := by
      unfold vecDot vecSqNorm
      refine Finset.sum_congr rfl fun j _ => by ring
    have hpp : vecDot p p = vecSqNorm p := by
      unfold vecDot vecSqNorm
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hhh, hpp]
    ring
  have hgram : interfaceAreaSq u v = (m11 * m22 - m12 * m21) ^ 2 * interfaceAreaSq h p := by
    unfold interfaceAreaSq
    rw [hnu, hnv, hduv]
    ring
  have heq : interfaceAreaSq h' p' =
      (m11 * m22 - m12 * m21) ^ 2 * interfaceAreaSq h p +
      (vecSqNorm u * vecSqNorm y + vecSqNorm x * vecSqNorm v - 2 * vecDot u v * vecDot x y) +
      interfaceAreaSq x y := by
    rw [← hgram]
    unfold interfaceAreaSq
    rw [hnh', hnp', hdhp']
    ring
  refine ⟨heq, ?_⟩
  have hAxy : 0 ≤ interfaceAreaSq x y := interfaceAreaSq_nonneg x y
  have hAuv : 0 ≤ interfaceAreaSq u v := interfaceAreaSq_nonneg u v
  have hcs_uv : (vecDot u v) ^ 2 ≤ vecSqNorm u * vecSqNorm v := by
    unfold interfaceAreaSq at hAuv; linarith
  have hcs_xy : (vecDot x y) ^ 2 ≤ vecSqNorm x * vecSqNorm y := by
    unfold interfaceAreaSq at hAxy; linarith
  have hcross_nn :
      0 ≤ vecSqNorm u * vecSqNorm y + vecSqNorm x * vecSqNorm v - 2 * vecDot u v * vecDot x y := by
    have hhelper : ∀ A B C : ℝ, 0 ≤ A → 0 ≤ B → C ^ 2 ≤ A * B → 0 ≤ A + B - 2 * C := by
      intro A B C hA hB hC
      have h1 : (2 * C) ^ 2 ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
      nlinarith [sq_nonneg (A + B - 2 * C)]
    have hsq_bound : (vecDot u v * vecDot x y) ^ 2 ≤
        (vecSqNorm u * vecSqNorm y) * (vecSqNorm x * vecSqNorm v) := by
      have h1 : (vecDot u v * vecDot x y) ^ 2 = (vecDot u v) ^ 2 * (vecDot x y) ^ 2 := by ring
      rw [h1]
      calc (vecDot u v) ^ 2 * (vecDot x y) ^ 2
          ≤ (vecSqNorm u * vecSqNorm v) * (vecSqNorm x * vecSqNorm y) :=
            mul_le_mul hcs_uv hcs_xy (sq_nonneg _) (mul_nonneg (vecSqNorm_nonneg u) (vecSqNorm_nonneg v))
        _ = (vecSqNorm u * vecSqNorm y) * (vecSqNorm x * vecSqNorm v) := by ring
    have h := hhelper (vecSqNorm u * vecSqNorm y) (vecSqNorm x * vecSqNorm v) (vecDot u v * vecDot x y)
      (mul_nonneg (vecSqNorm_nonneg u) (vecSqNorm_nonneg y))
      (mul_nonneg (vecSqNorm_nonneg x) (vecSqNorm_nonneg v)) hsq_bound
    linarith
  linarith

/-- Product of `(1 + a V)` is at least `1 + ∑ V, a V` for nonnegative `a`. -/
lemma prod_one_add_ge_one_add_sum {L : ℕ} (a : Fin L → ℝ) (ha : ∀ V, 0 ≤ a V) :
    1 + ∑ V : Fin L, a V ≤ ∏ V : Fin L, (1 + a V) := by
  have hgen : ∀ (s : Finset (Fin L)), 1 + ∑ V ∈ s, a V ≤ ∏ V ∈ s, (1 + a V) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert V s hVs ih =>
      rw [Finset.sum_insert hVs, Finset.prod_insert hVs]
      have haV : 0 ≤ a V := ha V
      have hsum_nn : 0 ≤ ∑ U ∈ s, a U := Finset.sum_nonneg fun U _ => ha U
      have hprod_ge : 1 + ∑ U ∈ s, a U ≤ ∏ U ∈ s, (1 + a U) := ih
      nlinarith
  exact hgen Finset.univ

/-! ## 2. Multilayer 2-Jet / 3-Jet Cascade Primitives -/

/-- Total dimensionless 2-jet cascade budget `J₂(L) = ∑_{V=1}^L ρ_V`. -/
def jet2Budget {L : ℕ} (ρ : Fin L → ℝ) : ℝ :=
  ∑ V : Fin L, ρ V

/-- Pairwise cross-layer emergent 3-jet cascade `J₃^{cross}(L) = ∑_{U < V} ρ_U ρ_V`. -/
def jet3CrossCascade {L : ℕ} (ρ : Fin L → ℝ) : ℝ :=
  ∑ U : Fin L, ∑ V ∈ Finset.univ.filter (fun V : Fin L => U < V), ρ U * ρ V

/-- Exact elementary identity: `2 * ∑_{U < V} ρ_U ρ_V = (∑_V ρ_V)² - ∑_V ρ_V²`. -/
lemma two_mul_jet3CrossCascade {L : ℕ} (ρ : Fin L → ℝ) :
    2 * jet3CrossCascade ρ = (jet2Budget ρ) ^ 2 - ∑ V : Fin L, (ρ V) ^ 2 := by
  unfold jet3CrossCascade jet2Budget
  have hsq : (∑ V : Fin L, ρ V) ^ 2 = ∑ U : Fin L, ∑ V : Fin L, ρ U * ρ V := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ => by rw [Finset.mul_sum]
  rw [hsq]
  have hsplit : ∀ U : Fin L,
      ∑ V : Fin L, ρ U * ρ V =
        (∑ V ∈ Finset.univ.filter (fun V : Fin L => U < V), ρ U * ρ V) +
        (∑ V ∈ Finset.univ.filter (fun V : Fin L => V < U), ρ U * ρ V) +
        (ρ U) ^ 2 := by
    intro U
    have hlt_eq : Finset.univ.filter (fun V : Fin L => V ≠ U) =
        Finset.univ.filter (fun V : Fin L => U < V) ∪
        Finset.univ.filter (fun V : Fin L => V < U) := by
      ext V
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun h => (ne_iff_lt_or_gt.mp h).symm, fun h => by
        rcases h with h | h
        · exact h.ne'
        · exact h.ne⟩
    have hdisj : Disjoint (Finset.univ.filter (fun V : Fin L => U < V))
        (Finset.univ.filter (fun V : Fin L => V < U)) := by
      rw [Finset.disjoint_filter]
      intro V _ h1 h2
      exact lt_asymm h1 h2
    have hadd : ∑ V : Fin L, ρ U * ρ V =
        (∑ V ∈ Finset.univ.filter (fun V : Fin L => V ≠ U), ρ U * ρ V) + ρ U * ρ U := by
      have := Finset.add_sum_erase Finset.univ (fun V : Fin L => ρ U * ρ V) (Finset.mem_univ U)
      have herase : Finset.univ.erase U = Finset.univ.filter (fun V : Fin L => V ≠ U) := by
        ext V; simp [Finset.mem_erase]
      rw [herase] at this
      linarith
    rw [hadd, hlt_eq, Finset.sum_union hdisj, sq]
  have htot :
      ∑ U : Fin L, ∑ V : Fin L, ρ U * ρ V =
        (∑ U : Fin L, ∑ V ∈ Finset.univ.filter (fun V : Fin L => U < V), ρ U * ρ V) +
        (∑ U : Fin L, ∑ V ∈ Finset.univ.filter (fun V : Fin L => V < U), ρ U * ρ V) +
        ∑ U : Fin L, (ρ U) ^ 2 := by
    simp_rw [hsplit, Finset.sum_add_distrib]
  have hsym :
      ∑ U : Fin L, ∑ V ∈ Finset.univ.filter (fun V : Fin L => V < U), ρ U * ρ V =
        ∑ U : Fin L, ∑ V ∈ Finset.univ.filter (fun V : Fin L => U < V), ρ U * ρ V := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
    split_ifs <;> ring
  rw [htot, hsym]
  ring

end
end
end Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerJetBundle
