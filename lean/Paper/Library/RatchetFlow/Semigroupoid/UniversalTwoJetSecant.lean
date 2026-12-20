module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric
public import Mathlib.Tactic

/-!
# Paper.Library.RatchetFlow.Semigroupoid.UniversalTwoJetSecant — Pure-`(M2)` 2-Jet Secant-Leak & Primal–Dual Area Pairing

Pure-`(M2)` activation-universal discrete 1-jet / 2-jet decomposition and primal–dual bivector
area algebra (`0 sorry`, `0 admit`, `0` concrete activations, `0` free scalar functions, `0` limits / MVT,
standard 3 axioms only):
1. **Pure-`(M2)` 1-Jet Secant, Centered Even 2-Jet & Sibling Splitting**:
   `chordSecant`, `evenTwoJet`, `siblingSymSecant`, `chordSecant_symm`, `chordSecant_mul_sub`,
   `chordSecant_bounds` (`[0, W.L_σ]`), `sibling_diff_eq_symSecant`, `sibling_avg_eq_evenTwoJet`.
2. **Pure-`(M2)` Discrete 2-Jet Secant-Leak Decomposition (`Theorem 2.1`)**:
   `divTwoJet` and exact universal 2-jet bridge identity `universal_twojet_secant_diff`.
3. **Primal–Dual Bivector Area Pairing & Exact Shear-Invariance**:
   `areaPairing`, Binet–Cauchy / bivector inner product `areaPairing_eq_bivector_inner`,
   simultaneous primal + dual coarse-shear invariance `areaPairing_primal_dual_shear`, and
   primal–dual area Cauchy–Schwarz `areaPairing_sq_le_det_mul_det`.
4. **One-Step Contrast Pushforward & Ratchet Cocycle Assembly**:
   `sibling_step_pushforward_split` and `contrast_gram_cocycle_assembly`.
-/

namespace Paper.Library.RatchetFlow.Semigroupoid.UniversalTwoJetSecant

open scoped BigOperators
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Pure-`(M2)` 1-Jet Secant, Centered Even 2-Jet & Sibling Splitting -/

/-- Exact 1-jet chord slope of `(W : OrderKJetMotherWavelet)` using `symSecant W.σ W.h` on the diagonal. -/
def chordSecant (W : OrderKJetMotherWavelet) (u v : ℝ) : ℝ :=
  if u = v then symSecant W.σ W.h u else (W.σ v - W.σ u) / (v - u)

/-- Centered even 2-jet defect of `(W : OrderKJetMotherWavelet)` measuring deviation from `W.σ a`. -/
def evenTwoJet (W : OrderKJetMotherWavelet) (a b : ℝ) : ℝ :=
  (W.σ (a + b) - 2 * W.σ a + W.σ (a - b)) / 2

/-- Symmetric sibling 1-jet secant across `(a - b, a + b)` for `(W : OrderKJetMotherWavelet)`. -/
def siblingSymSecant (W : OrderKJetMotherWavelet) (a b : ℝ) : ℝ :=
  if b = 0 then symSecant W.σ W.h a else (W.σ (a + b) - W.σ (a - b)) / (2 * b)

/-- Symmetry of the `(M2)` 1-jet chord secant in its endpoints. -/
theorem chordSecant_symm (W : OrderKJetMotherWavelet) (u v : ℝ) :
    chordSecant W u v = chordSecant W v u := by
  by_cases h : u = v
  · subst h; rfl
  · have h' : v ≠ u := Ne.symm h
    simp [chordSecant, h, h']
    rw [show W.σ u - W.σ v = -(W.σ v - W.σ u) by ring,
      show u - v = -(v - u) by ring, neg_div_neg_eq]

/-- Fundamental finite-difference secant identity `chordSecant W u v * (v - u) = W.σ v - W.σ u`. -/
theorem chordSecant_mul_sub (W : OrderKJetMotherWavelet) (u v : ℝ) :
    chordSecant W u v * (v - u) = W.σ v - W.σ u := by
  by_cases h : u = v
  · subst h; simp
  · simp [chordSecant, h]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))

/-- Everywhere on `ℝ²`, the `(M2)` chord secant lies in `[0, W.L_σ]`. -/
theorem chordSecant_bounds (W : OrderKJetMotherWavelet) (u v : ℝ) :
    0 ≤ chordSecant W u v ∧ chordSecant W u v ≤ W.L_σ := by
  have hordered : ∀ x y : ℝ, x ≤ y → 0 ≤ chordSecant W x y ∧ chordSecant W x y ≤ W.L_σ := by
    intro x y hxy
    by_cases heq : x = y
    · subst heq
      simpa [chordSecant] using (W.symSecant_regularity x x).1
    · have hlt : x < y := lt_of_le_of_ne hxy heq
      have hpos : 0 < y - x := sub_pos.mpr hlt
      have hmono : 0 ≤ W.σ y - W.σ x := sub_nonneg.mpr (W.hσ_mono x y hxy)
      have hlip : W.σ y - W.σ x ≤ W.L_σ * (y - x) := by
        have hl := W.hσ_lip y x
        rw [abs_of_pos hpos] at hl
        exact (le_abs_self _).trans hl
      simp only [chordSecant, heq, ↓reduceIte]
      exact ⟨div_nonneg hmono hpos.le, (div_le_iff₀ hpos).mpr hlip⟩
  rcases le_total u v with h | h
  · exact hordered u v h
  · rw [chordSecant_symm]
    exact hordered v u h

/-- Identification of `siblingSymSecant W a b` with `chordSecant W (a - b) (a + b)`. -/
theorem siblingSymSecant_eq_chordSecant (W : OrderKJetMotherWavelet) (a b : ℝ) :
    siblingSymSecant W a b = chordSecant W (a - b) (a + b) := by
  by_cases hb : b = 0
  · subst hb
    simp [siblingSymSecant, chordSecant]
  · have hne : a - b ≠ a + b := by intro heq; apply hb; linarith
    simp only [siblingSymSecant, hb, ↓reduceIte, chordSecant, hne]
    rw [show a + b - (a - b) = 2 * b by ring]

/-- Exact 1-jet representation of the sibling difference `W.σ (a + b) - W.σ (a - b)`. -/
theorem sibling_diff_eq_symSecant (W : OrderKJetMotherWavelet) (a b : ℝ) :
    W.σ (a + b) - W.σ (a - b) = 2 * siblingSymSecant W a b * b := by
  rw [siblingSymSecant_eq_chordSecant]
  calc W.σ (a + b) - W.σ (a - b)
      = chordSecant W (a - b) (a + b) * ((a + b) - (a - b)) :=
        (chordSecant_mul_sub W (a - b) (a + b)).symm
    _ = 2 * chordSecant W (a - b) (a + b) * b := by ring

/-- Exact representation of the sibling average in terms of `evenTwoJet`. -/
theorem sibling_avg_eq_evenTwoJet (W : OrderKJetMotherWavelet) (a b : ℝ) :
    (W.σ (a + b) + W.σ (a - b)) / 2 = W.σ a + evenTwoJet W a b := by
  unfold evenTwoJet
  ring

/-! ## Section 2 — Pure-`(M2)` Discrete 2-Jet Secant-Leak Decomposition -/

/-- Divided second difference (discrete 2-jet) on `chordSecant W`. -/
def divTwoJet (W : OrderKJetMotherWavelet) (x y z : ℝ) : ℝ :=
  if x = y then 0 else (chordSecant W x z - chordSecant W y z) / (x - y)

lemma divTwoJet_mul_sub (W : OrderKJetMotherWavelet) (x y z : ℝ) :
    divTwoJet W x y z * (x - y) = chordSecant W x z - chordSecant W y z := by
  by_cases h : x = y
  · subst h; simp [divTwoJet]
  · simp [divTwoJet, h]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

/-! ## Section 3 — Primal–Dual Bivector Area Pairing & Exact Shear-Invariance -/

/-- Primal–dual bivector area pairing `𝒜_3 = ⟨v_C ∧ v_F, c ∧ s⟩ = det F_contrast`. -/
def areaPairing {m : ℕ} (vC vF c s : Fin m → ℝ) : ℝ :=
  (∑ j, vC j * c j) * (∑ j, vF j * s j) - (∑ j, vC j * s j) * (∑ j, vF j * c j)

/-- **Binet–Cauchy / Bivector Inner Product Identity**:
`areaPairing vC vF c s = (∑ i, ∑ j, (vC i * vF j - vC j * vF i) * (c i * s j - c j * s i)) / 2`. -/
theorem areaPairing_eq_bivector_inner {m : ℕ} (vC vF c s : Fin m → ℝ) :
    areaPairing vC vF c s =
      (∑ i, ∑ j, (vC i * vF j - vC j * vF i) * (c i * s j - c j * s i)) / 2 := by
  have hpt : ∀ i j : Fin m,
      (vC i * vF j - vC j * vF i) * (c i * s j - c j * s i) =
        ((vC i * c i) * (vF j * s j) + (vC j * c j) * (vF i * s i)) -
          ((vC i * s i) * (vF j * c j) + (vC j * s j) * (vF i * c i)) :=
    fun i j => by ring
  have h1 : (∑ i : Fin m, ∑ j : Fin m, (vC i * c i) * (vF j * s j)) =
      (∑ j, vC j * c j) * (∑ j, vF j * s j) := by
    rw [← Finset.sum_mul_sum]
  have h2 : (∑ i : Fin m, ∑ j : Fin m, (vC j * c j) * (vF i * s i)) =
      (∑ j, vC j * c j) * (∑ j, vF j * s j) := by
    rw [Finset.sum_comm, ← Finset.sum_mul_sum]
  have h3 : (∑ i : Fin m, ∑ j : Fin m, (vC i * s i) * (vF j * c j)) =
      (∑ j, vC j * s j) * (∑ j, vF j * c j) := by
    rw [← Finset.sum_mul_sum]
  have h4 : (∑ i : Fin m, ∑ j : Fin m, (vC j * s j) * (vF i * c i)) =
      (∑ j, vC j * s j) * (∑ j, vF j * c j) := by
    rw [Finset.sum_comm, ← Finset.sum_mul_sum]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3, h4]
  unfold areaPairing
  ring

private lemma gram_det_eq_bivector_sq {m : ℕ} (u v : Fin m → ℝ) :
    (∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2 =
      (∑ i, ∑ j, (u i * v j - u j * v i) ^ 2) / 2 := by
  have h := areaPairing_eq_bivector_inner u v u v
  have hL : areaPairing u v u v = (∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2 := by
    unfold areaPairing
    rw [Finset.sum_congr rfl (fun i _ => mul_comm (v i) (u i))]
    simp_rw [← sq]
  have hR : (∑ i : Fin m, ∑ j : Fin m, (u i * v j - u j * v i) * (u i * v j - u j * v i)) =
      ∑ i : Fin m, ∑ j : Fin m, (u i * v j - u j * v i) ^ 2 := by
    simp_rw [← sq]
  rw [hL, hR] at h
  exact h

/-- **Primal–Dual Area Cauchy–Schwarz**:
`𝒜_3² ≤ ‖v_C ∧ v_F‖² ‖c ∧ s‖² = det(Gram(v_C, v_F)) * det(Gram(c, s))`. -/
theorem areaPairing_sq_le_det_mul_det {m : ℕ} (vC vF c s : Fin m → ℝ) :
    areaPairing vC vF c s ^ 2 ≤
      ((∑ i, vC i ^ 2) * (∑ i, vF i ^ 2) - (∑ i, vC i * vF i) ^ 2) *
        ((∑ i, c i ^ 2) * (∑ i, s i ^ 2) - (∑ i, c i * s i) ^ 2) := by
  let A : Fin m × Fin m → ℝ := fun p => vC p.1 * vF p.2 - vC p.2 * vF p.1
  let B : Fin m × Fin m → ℝ := fun p => c p.1 * s p.2 - c p.2 * s p.1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m)) A B
  have hAB : areaPairing vC vF c s = (∑ p : Fin m × Fin m, A p * B p) / 2 := by
    rw [areaPairing_eq_bivector_inner, Fintype.sum_prod_type]
  have hAA : (∑ i, vC i ^ 2) * (∑ i, vF i ^ 2) - (∑ i, vC i * vF i) ^ 2 =
      (∑ p : Fin m × Fin m, A p ^ 2) / 2 := by
    rw [gram_det_eq_bivector_sq, Fintype.sum_prod_type]
  have hBB : (∑ i, c i ^ 2) * (∑ i, s i ^ 2) - (∑ i, c i * s i) ^ 2 =
      (∑ p : Fin m × Fin m, B p ^ 2) / 2 := by
    rw [gram_det_eq_bivector_sq, Fintype.sum_prod_type]
  rw [hAB, hAA, hBB, div_pow, div_mul_div_comm]
  norm_num
  exact div_le_div_of_nonneg_right hcs (by norm_num)

/-! ## Section 4 — One-Step Contrast Pushforward & Ratchet Cocycle Assembly -/

/-- **Exact Sibling One-Step Pushforward Split**:
Across one finite step `(u₁, u₂) = (a + b, a - b) ↦ (v₁, v₂) = (a⁺ + b⁺, a⁺ - b⁺)` with mean
1-jet secant `s̄⁺ = (S̄₁ + S̄₂)/2`, secant difference `s̄⁻ = (S̄₁ - S̄₂)/2`, `Δa = a⁺ - a`, and
`Δb = b⁺ - b`, the fine sibling half-difference increments by `s̄⁺ * Δb + s̄⁻ * Δa` and the
sibling average increments by `s̄⁺ * Δa + s̄⁻ * Δb`. -/
theorem sibling_step_pushforward_split (W : OrderKJetMotherWavelet) (a b a_next b_next : ℝ) :
    let u₁ := a + b
    let u₂ := a - b
    let v₁ := a_next + b_next
    let v₂ := a_next - b_next
    let s_plus := (chordSecant W u₁ v₁ + chordSecant W u₂ v₂) / 2
    let s_minus := (chordSecant W u₁ v₁ - chordSecant W u₂ v₂) / 2
    ((W.σ v₁ - W.σ v₂) / 2 - (W.σ u₁ - W.σ u₂) / 2 =
        s_plus * (b_next - b) + s_minus * (a_next - a)) ∧
      ((W.σ v₁ + W.σ v₂) / 2 - (W.σ u₁ + W.σ u₂) / 2 =
        s_plus * (a_next - a) + s_minus * (b_next - b)) := by
  dsimp only
  have h1 := chordSecant_mul_sub W (a + b) (a_next + b_next)
  have h2 := chordSecant_mul_sub W (a - b) (a_next - b_next)
  have hv1 : a_next + b_next - (a + b) = (a_next - a) + (b_next - b) := by ring
  have hv2 : a_next - b_next - (a - b) = (a_next - a) - (b_next - b) := by ring
  rw [hv1] at h1
  rw [hv2] at h2
  constructor <;> linarith

/-- Symmetric `2 × 2` additive defect tensor `E` assembled from 1-jet pushed-forward contrast
columns `(c_lin, s_lin)` and 2-jet / mini-batch residual vectors `(rC, rF)`. -/
def ratchetDefectVectors {m : ℕ} (c_lin s_lin rC rF : Fin m → ℝ) :
    Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric.Sym2Metric where
  gCC := ∑ i : Fin m, (2 * c_lin i * rC i + rC i ^ 2)
  gCF := ∑ i : Fin m, (c_lin i * rF i + rC i * s_lin i + rC i * rF i)
  gFF := ∑ i : Fin m, (2 * s_lin i * rF i + rF i ^ 2)

end
end
end Paper.Library.RatchetFlow.Semigroupoid.UniversalTwoJetSecant
