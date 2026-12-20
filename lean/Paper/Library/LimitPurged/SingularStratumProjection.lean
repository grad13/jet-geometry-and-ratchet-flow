module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.LimitPurged.ForgetfulProjection
import Mathlib.Tactic

/-!
# Paper.Library.LimitPurged.SingularStratumProjection

Singular-stratum non-commutativity results for §19.1:
1. Abstract `R_Σ ∘ P_lim ≠ P_lim ∘ R_Σ` on `TruncTensorTwo P` (`0 < P`) and the
   2-step skew commutator witness (`2 ≤ P`).
2. Polynomial `η`-step family `stepFamily F₁ F₂ η θ = θ + η • F₁ θ + η² • F₂ θ`,
   algebraic tangent projection `algLimProj`, discrete exit indicator `exitInd`,
   regular-point agreement `1 = 1`, and singular discrepancy `0 ≠ 1`.
3. Concrete `2 × 2` two-batch holonomy erasure witness (Example 19.1).
-/

namespace Paper.Library.LimitPurged.SingularStratumProjection

open scoped BigOperators
open Paper.Library.LimitPurged.ForgetfulProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Abstract Singular-Stratum Non-Commutativity -/

def singularLocus {P : ℕ} (x : TruncTensorTwo P) : Prop := x.s = 0
def forgetfulProj {P : ℕ} (x : TruncTensorTwo P) : TruncTensorTwo P := ⟨x.s, 0⟩
def rankBirthOp {P : ℕ} (x : TruncTensorTwo P) : TruncTensorTwo P :=
  ⟨fun i => x.s i + ∑ j : Fin P, x.c i j, x.c⟩

lemma rankBirthOp_forgetfulProj_eq {P : ℕ} (x : TruncTensorTwo P) :
    rankBirthOp (forgetfulProj x) = forgetfulProj x :=
  TruncTensorTwo.ext (funext fun _ => by
    dsimp only [rankBirthOp, forgetfulProj, Pi.zero_apply]
    simp only [Finset.sum_const_zero, add_zero]) rfl

theorem singular_non_commutativity (P : ℕ) (hP : 0 < P) :
    ∃ x : TruncTensorTwo P,
      singularLocus x ∧ singularLocus (rankBirthOp (forgetfulProj x)) ∧
      ¬ singularLocus (forgetfulProj (rankBirthOp x)) ∧
      rankBirthOp (forgetfulProj x) ≠ forgetfulProj (rankBirthOp x) ∧
      (@rankBirthOp P ∘ forgetfulProj) ≠ (forgetfulProj ∘ rankBirthOp) := by
  let x : TruncTensorTwo P := ⟨0, fun _ _ => 1⟩
  have htrap : singularLocus (rankBirthOp (forgetfulProj x)) := by
    rw [rankBirthOp_forgetfulProj_eq]
    rfl
  have hescape : ¬ singularLocus (forgetfulProj (rankBirthOp x)) := fun hsing => by
    have hi := congrFun hsing ⟨0, hP⟩
    dsimp only [forgetfulProj, rankBirthOp, x, Pi.zero_apply] at hi
    simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hi
    have hpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
    linarith
  have hne : rankBirthOp (forgetfulProj x) ≠ forgetfulProj (rankBirthOp x) :=
    fun h => hescape (h ▸ htrap)
  exact ⟨x, rfl, htrap, hescape, hne, fun h => hne (congrFun h x)⟩

theorem skew_commutator_non_commutativity (P : ℕ) (hP : 2 ≤ P) :
    let i0 : Fin P := ⟨0, by omega⟩
    let i1 : Fin P := ⟨1, by omega⟩
    let u : TruncTensorTwo P := ⟨fun i => if i = i0 then 1 else 0, 0⟩
    let v : TruncTensorTwo P := ⟨fun i => if i = i1 then 1 else 0, 0⟩
    let comm : TruncTensorTwo P := u * v * u⁻¹ * v⁻¹
    singularLocus comm ∧ singularLocus (rankBirthOp (forgetfulProj comm)) ∧
      ¬ singularLocus (forgetfulProj (rankBirthOp comm)) ∧
      rankBirthOp (forgetfulProj comm) ≠ forgetfulProj (rankBirthOp comm) := by
  intro i0 i1 u v comm
  have hcomm : comm = ⟨0, fun i j => 2 * skewPart (outerProd u.s v.s) i j⟩ :=
    commutator_eq_skew u v
  have hx : singularLocus comm := congrArg TruncTensorTwo.s hcomm
  have htrap : singularLocus (rankBirthOp (forgetfulProj comm)) := by
    rw [rankBirthOp_forgetfulProj_eq]
    exact hx
  have hne01 : i0 ≠ i1 := fun h => by
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hescape : ¬ singularLocus (forgetfulProj (rankBirthOp comm)) := fun hsing => by
    have hi := congrFun hsing i0
    rw [hcomm] at hi
    dsimp only [forgetfulProj, rankBirthOp, Pi.zero_apply] at hi
    simp_rw [fun j : Fin P => (by simp [skewPart, outerProd, u, v, hne01]; ring :
      2 * skewPart (outerProd u.s v.s) i0 j = if j = i1 then 1 else 0)] at hi
    simp only [zero_add, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
    exact one_ne_zero hi
  exact ⟨hx, htrap, hescape, fun h => hescape (h ▸ htrap)⟩

/-! ## Section 2: Polynomial Step Family, Exit Indicator & Agreement / Discrepancy -/

/-- Polynomial `η`-step family `U_η(θ) = θ + η • F₁ θ + η² • F₂ θ`. -/
def stepFamily {P : ℕ} (F₁ F₂ : (Fin P → ℝ) → (Fin P → ℝ))
    (η : ℝ) (θ : Fin P → ℝ) : Fin P → ℝ := θ + η • F₁ θ + (η ^ 2) • F₂ θ

/-- Algebraic first-order tangent projection `(F₁, F₂) ↦ (F₁, 0)`. -/
def algLimProj {P : ℕ}
    (p : ((Fin P → ℝ) → (Fin P → ℝ)) × ((Fin P → ℝ) → (Fin P → ℝ))) :
    ((Fin P → ℝ) → (Fin P → ℝ)) × ((Fin P → ℝ) → (Fin P → ℝ)) := (p.1, fun _ => 0)

/-- Discrete exit indicator `1_{U(θ₀) ∉ S}`. -/
def exitInd {P : ℕ} (S : Set (Fin P → ℝ))
    (U : (Fin P → ℝ) → (Fin P → ℝ)) (θ₀ : Fin P → ℝ) : ℝ :=
  @ite ℝ (U θ₀ ∈ S) (Classical.propDecidable _) 0 1

lemma exitInd_of_mem {P : ℕ} {S : Set (Fin P → ℝ)}
    {U : (Fin P → ℝ) → (Fin P → ℝ)} {θ₀ : Fin P → ℝ} (h : U θ₀ ∈ S) :
    exitInd S U θ₀ = 0 := by
  classical
  simp only [exitInd, h, ↓reduceIte]

lemma exitInd_of_not_mem {P : ℕ} {S : Set (Fin P → ℝ)}
    {U : (Fin P → ℝ) → (Fin P → ℝ)} {θ₀ : Fin P → ℝ} (h : U θ₀ ∉ S) :
    exitInd S U θ₀ = 1 := by
  classical
  simp only [exitInd, h, ↓reduceIte]

/-- Regular-point agreement for `stepFamily` and `algLimProj` on a linear subspace `W`. -/
lemma regular_point_agreement {P : ℕ} (W : Set (Fin P → ℝ))
    (F₁ F₂ : (Fin P → ℝ) → (Fin P → ℝ)) (θ₀ : Fin P → ℝ)
    (hadd : ∀ u v, u ∈ W → v ∈ W → u + v ∈ W) (hsmul : ∀ (c : ℝ) u, u ∈ W → c • u ∈ W)
    (hθ : θ₀ ∈ W) (hF1 : F₁ θ₀ ∉ W) :
    (∀ η : ℝ, 0 < η → η⁻¹ • (stepFamily F₁ F₂ η θ₀ - θ₀) = F₁ θ₀ + η • F₂ θ₀ ∧
      η⁻¹ • (stepFamily (algLimProj (F₁, F₂)).1 (algLimProj (F₁, F₂)).2 η θ₀ - θ₀) = F₁ θ₀) ∧
    (∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ → exitInd W (stepFamily F₁ F₂ η) θ₀ = 1 ∧
      exitInd W (stepFamily (algLimProj (F₁, F₂)).1 (algLimProj (F₁, F₂)).2 η) θ₀ = 1) ∧
    (F₂ θ₀ ∈ W → ∀ η : ℝ, 0 < η → exitInd W (stepFamily F₁ F₂ η) θ₀ = 1 ∧
      exitInd W (stepFamily (algLimProj (F₁, F₂)).1 (algLimProj (F₁, F₂)).2 η) θ₀ = 1) := by
  have hsub : ∀ u v, u ∈ W → v ∈ W → u - v ∈ W := fun u v hu hv => by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ v]
    exact hadd u ((-1 : ℝ) • v) hu (hsmul (-1) v hv)
  have hcancel : ∀ {c : ℝ} {u}, c ≠ 0 → c • u ∈ W → u ∈ W := fun {c} {u} hc hcu => by
    have h := hsmul c⁻¹ (c • u) hcu
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  have hss : ∀ η : ℝ, stepFamily F₁ F₂ η θ₀ - θ₀ = η • (F₁ θ₀ + η • F₂ θ₀) := fun η =>
    funext fun i => by
      change (θ₀ i + η * F₁ θ₀ i + η ^ 2 * F₂ θ₀ i) - θ₀ i = η * (F₁ θ₀ i + η * F₂ θ₀ i); ring
  have hno : ∀ η : ℝ, F₁ θ₀ + η • F₂ θ₀ ∈ W → F₂ θ₀ ∈ W → False := fun η hdir hF2 =>
    hF1 (by rw [← add_sub_cancel_right (F₁ θ₀) (η • F₂ θ₀)]; exact hsub _ _ hdir (hsmul η _ hF2))
  have hlim : ∀ η : ℝ, 0 < η →
      exitInd W (stepFamily (algLimProj (F₁, F₂)).1 (algLimProj (F₁, F₂)).2 η) θ₀ = 1 :=
    fun η hη => exitInd_of_not_mem fun hmem => by
      simp only [stepFamily, algLimProj, smul_zero, add_zero] at hmem
      exact hF1 (hcancel hη.ne' (by rw [← add_sub_cancel_left θ₀ (η • F₁ θ₀)]; exact hsub _ _ hmem hθ))
  refine ⟨fun η hη => ⟨by rw [hss, smul_smul, inv_mul_cancel₀ hη.ne', one_smul], by
      simp only [stepFamily, algLimProj, smul_zero, add_zero, add_sub_cancel_left,
        smul_smul, inv_mul_cancel₀ hη.ne', one_smul]⟩, ?_,
    fun hF2 η hη => ⟨exitInd_of_not_mem fun hmem =>
      hno η (hcancel hη.ne' (hss η ▸ hsub _ _ hmem hθ)) hF2, hlim η hη⟩⟩
  by_cases hex : ∃ η₁ : ℝ, 0 < η₁ ∧ F₁ θ₀ + η₁ • F₂ θ₀ ∈ W
  · obtain ⟨η₁, hη₁, hm₁⟩ := hex
    refine ⟨η₁, hη₁, fun η hη hlt => ⟨exitInd_of_not_mem fun hmem => ?_, hlim η hη⟩⟩
    have hdir := hcancel hη.ne' (hss η ▸ hsub _ _ hmem hθ)
    have hsub_mem : (η₁ - η) • F₂ θ₀ ∈ W := by
      rw [show (η₁ - η) • F₂ θ₀ = (F₁ θ₀ + η₁ • F₂ θ₀) - (F₁ θ₀ + η • F₂ θ₀) from
        funext fun i => by
          change (η₁ - η) * F₂ θ₀ i = (F₁ θ₀ i + η₁ * F₂ θ₀ i) - (F₁ θ₀ i + η * F₂ θ₀ i)
          ring]
      exact hsub _ _ hm₁ hdir
    exact hno η hdir (hcancel (sub_ne_zero.mpr hlt.ne') hsub_mem)
  · exact ⟨1, zero_lt_one, fun η hη _ => ⟨exitInd_of_not_mem fun hmem =>
      hex ⟨η, hη, hcancel hη.ne' (hss η ▸ hsub _ _ hmem hθ)⟩, hlim η hη⟩⟩

/-- Singular discrepancy `0 ≠ 1` on `S` where `F₁ θ₀ = 0` and `θ₀ + η² • F₂ θ₀ ∉ S`. -/
lemma singular_step_discrepancy {P : ℕ} (S : Set (Fin P → ℝ))
    (F₁ F₂ : (Fin P → ℝ) → (Fin P → ℝ)) (θ₀ : Fin P → ℝ) (η : ℝ)
    (hη : 0 < η) (hθ : θ₀ ∈ S) (hF1 : F₁ θ₀ = 0) (hexit : θ₀ + (η ^ 2) • F₂ θ₀ ∉ S) :
    exitInd S (stepFamily (algLimProj (F₁, F₂)).1 (algLimProj (F₁, F₂)).2 η) θ₀ = 0 ∧
    exitInd S (stepFamily F₁ F₂ η) θ₀ = 1 ∧ (η ^ 2)⁻¹ • (stepFamily F₁ F₂ η θ₀ - θ₀) = F₂ θ₀ ∧
    (η ^ 2)⁻¹ • (stepFamily (algLimProj (F₁, F₂)).1 (algLimProj (F₁, F₂)).2 η θ₀ - θ₀) = 0 := by
  have hl : stepFamily (algLimProj (F₁, F₂)).1 (algLimProj (F₁, F₂)).2 η θ₀ = θ₀ := by
    simp only [stepFamily, algLimProj, hF1, smul_zero, add_zero]
  have hf : stepFamily F₁ F₂ η θ₀ = θ₀ + (η ^ 2) • F₂ θ₀ := by
    simp only [stepFamily, hF1, smul_zero, add_zero]
  have hmem_lim : stepFamily (algLimProj (F₁, F₂)).1 (algLimProj (F₁, F₂)).2 η θ₀ ∈ S := by
    rw [hl]
    exact hθ
  have hnot_full : stepFamily F₁ F₂ η θ₀ ∉ S := by
    rw [hf]
    exact hexit
  exact ⟨exitInd_of_mem hmem_lim, exitInd_of_not_mem hnot_full,
    by rw [hf, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hη.ne'), one_smul],
    by rw [hl, sub_self, smul_zero]⟩

/-- Singular discrepancy `0 ≠ 1` on any `F₁`-invariant linear subspace `W` when `F₂ θ₀ ∉ W`. -/
lemma linear_subspace_non_commutativity {P : ℕ} (W : Set (Fin P → ℝ))
    (F₁ F₂ : (Fin P → ℝ) → (Fin P → ℝ)) (θ₀ : Fin P → ℝ) (η : ℝ)
    (hadd : ∀ u v, u ∈ W → v ∈ W → u + v ∈ W) (hsmul : ∀ (c : ℝ) u, u ∈ W → c • u ∈ W)
    (hinv : ∀ θ, θ ∈ W → F₁ θ ∈ W) (hθ : θ₀ ∈ W) (hF2 : F₂ θ₀ ∉ W) (hη : 0 < η) :
    exitInd W (stepFamily (algLimProj (F₁, F₂)).1 (algLimProj (F₁, F₂)).2 η) θ₀ = 0 ∧
    exitInd W (stepFamily F₁ F₂ η) θ₀ = 1 ∧
    exitInd W (stepFamily (algLimProj (F₁, F₂)).1 (algLimProj (F₁, F₂)).2 η) θ₀ ≠
      exitInd W (stepFamily F₁ F₂ η) θ₀ := by
  have hbase : θ₀ + η • F₁ θ₀ ∈ W := hadd _ _ hθ (hsmul η _ (hinv θ₀ hθ))
  have h0 : exitInd W (stepFamily (algLimProj (F₁, F₂)).1 (algLimProj (F₁, F₂)).2 η) θ₀ = 0 :=
    exitInd_of_mem (by simpa only [stepFamily, algLimProj, smul_zero, add_zero] using hbase)
  have h1 : exitInd W (stepFamily F₁ F₂ η) θ₀ = 1 := exitInd_of_not_mem fun hmem => by
    have hsq : (η ^ 2) • F₂ θ₀ ∈ W := by
      rw [show (η ^ 2) • F₂ θ₀ = stepFamily F₁ F₂ η θ₀ + (-1 : ℝ) • (θ₀ + η • F₁ θ₀) from
        funext fun i => by
          change η ^ 2 * F₂ θ₀ i = (θ₀ i + η * F₁ θ₀ i + η ^ 2 * F₂ θ₀ i) +
            (-1) * (θ₀ i + η * F₁ θ₀ i)
          ring]
      exact hadd _ _ hmem (hsmul (-1) _ hbase)
    have hb := hsmul (η ^ 2)⁻¹ ((η ^ 2) • F₂ θ₀) hsq
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hη.ne'), one_smul] at hb
    exact hF2 hb
  exact ⟨h0, h1, by rw [h0, h1]; exact zero_ne_one⟩

/-! ## Section 3: Concrete `2 × 2` Two-Batch Holonomy Erasure Witness (Example 19.1) -/

def matVec2 (A : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → ℝ) (i : Fin 2) : ℝ := ∑ j : Fin 2, A i j * v j
def matMul2 (A B : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : ℝ := ∑ k : Fin 2, A i k * B k j
def exS (i j : Fin 2) : ℝ := if i = 0 then (if j = 0 then 2 else 0) else (if j = 0 then 0 else 1)
def exK (i j : Fin 2) : ℝ := if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)
def exA1 (i j : Fin 2) : ℝ := exS i j + exK i j
def exA2 (i j : Fin 2) : ℝ := exS i j - exK i j
def exW : Set (Fin 2 → ℝ) := {θ | θ 1 = 0}
def exF1 (θ : Fin 2 → ℝ) : Fin 2 → ℝ := (-2 : ℝ) • matVec2 exS θ
def exF2 (θ : Fin 2 → ℝ) : Fin 2 → ℝ := matVec2 (matMul2 exA2 exA1) θ
def exE1 (i : Fin 2) : ℝ := if i = 0 then 1 else 0

/-- Concrete `2 × 2` two-batch holonomy erasure witness (Example 19.1). -/
theorem example_19_1_witness (η : ℝ) (hη : 0 < η) :
    IsSym exS ∧ IsSkew exK ∧
    (∀ θ : Fin 2 → ℝ, let mid := θ - η • matVec2 exA1 θ
      mid - η • matVec2 exA2 mid = stepFamily exF1 exF2 η θ) ∧
    (∀ θ : Fin 2 → ℝ, let m21 := θ - η • matVec2 exA1 θ
      let m12 := θ - η • matVec2 exA2 θ
      (m21 - η • matVec2 exA2 m21) - (m12 - η • matVec2 exA1 m12) =
        (2 * η ^ 2) • matVec2 (fun i j => matMul2 exS exK i j - matMul2 exK exS i j) θ) ∧
    exitInd exW (stepFamily (algLimProj (exF1, exF2)).1 (algLimProj (exF1, exF2)).2 η) exE1 = 0 ∧
    exitInd exW (stepFamily exF1 exF2 η) exE1 = 1 := by
  have hsep := linear_subspace_non_commutativity exW exF1 exF2 exE1 η
    (fun u v hu hv => by change u 1 + v 1 = 0; rw [hu, hv, add_zero])
    (fun c u hu => by change c * u 1 = 0; rw [hu, mul_zero])
    (fun θ hθ => by
      change (-2 : ℝ) * matVec2 exS θ 1 = 0
      simp [matVec2, exS, Fin.sum_univ_two, show θ 1 = 0 from hθ])
    (by change exE1 1 = 0; simp [exE1])
    (fun hm => by
      change exF2 exE1 1 = 0 at hm
      simp [exF2, exE1, exA1, exA2, exS, exK, matVec2, matMul2, Fin.sum_univ_two] at hm
      norm_num at hm) hη
  exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [exS],
    fun i j => by fin_cases i <;> fin_cases j <;> simp [exK],
    fun θ => funext fun i => by fin_cases i <;>
      simp [stepFamily, exF1, exF2, exA1, exA2, exS, exK, matVec2, matMul2, Fin.sum_univ_two] <;>
      ring,
    fun θ => funext fun i => by fin_cases i <;>
      simp [exA1, exA2, exS, exK, matVec2, matMul2, Fin.sum_univ_two] <;> ring,
    hsep.1, hsep.2.1⟩

end
end
end Paper.Library.LimitPurged.SingularStratumProjection
