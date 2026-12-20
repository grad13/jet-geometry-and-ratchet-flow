module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.LimitPurged.ForgetfulProjection
public import Paper.Library.LimitPurged.SingularStratumProjection
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch18_LimitPurgedCalculus.ForgetfulProjectionSeparation

Chapter-level wrapper packaging §19.1 results from
`Paper.Library.LimitPurged.ForgetfulProjection` and
`Paper.Library.LimitPurged.SingularStratumProjection`:
1. `half_adder_abelianization_and_kernel_split`: surjective `forgetfulContinuumProj`
   (`π_GF : (S, C) ↦ S`), central kernel `{0} × (Sym ⊕ Skew)`, Frobenius orthogonality
   `⟨Sym, Skew⟩_F = 0`, exact commutator subgroup `[T^(2), T^(2)] = {0} × Skew ⊊ ker π_GF`,
   and no left inverse when `0 < P`.
2. `singular_stratum_non_commutativity`: `R_Σ ∘ P_lim ≠ P_lim ∘ R_Σ`, 2-step commutator
   witness, polynomial step family `stepFamily` with `algLimProj`/`exitInd`, regular-point
   agreement, singular discrepancy `0 ≠ 1`, and Example 19.1 `2 × 2` witness.
3. `finite_window_ratio_separation`: non-sufficiency and non-necessity of asymptotic
   vanishing for both tail envelopes (`Z_tail ≥ 0, c > 0, κ_k > 0`) and margin-quenching
   profiles (`M_max, M_cap ∈ ℝ, c > 0`).
-/

namespace Paper.Chapters.Ch18_LimitPurgedCalculus.ForgetfulProjectionSeparation

open Paper.Library.LimitPurged.ForgetfulProjection
open Paper.Library.LimitPurged.SingularStratumProjection

export Paper.Library.LimitPurged.ForgetfulProjection
  (outerProd symPart skewPart IsSym IsSkew frobInner TruncTensorTwo
   forgetfulContinuumProj InCommSubgroup
   half_adder_abelianization_homomorphism
   finite_window_separation_non_sufficiency_and_non_necessity)

export Paper.Library.LimitPurged.SingularStratumProjection
  (singularLocus forgetfulProj rankBirthOp
   stepFamily algLimProj exitInd matVec2 matMul2 exS exK exA1 exA2 exW exF1 exF2 exE1
   singular_non_commutativity
   skew_commutator_non_commutativity
   regular_point_agreement
   singular_step_discrepancy
   linear_subspace_non_commutativity
   example_19_1_witness)

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Forgetful Continuum Projection and Kernel Decomposition**:
`π_GF : (S, C) ↦ S` is a surjective homomorphism onto `(Fin P → ℝ, +)` with central
Frobenius-orthogonal kernel `{0} × (Sym ⊕ Skew)`, exact commutator subgroup
`[T^(2), T^(2)] = {0} × Skew`, strict inclusion `(0, I) ∈ ker π_GF \ [T^(2), T^(2)]`,
and no left inverse whenever `0 < P`. -/
theorem half_adder_abelianization_and_kernel_split (P : ℕ) :
    (forgetfulContinuumProj (1 : TruncTensorTwo P) = 0 ∧
      (∀ x y : TruncTensorTwo P, forgetfulContinuumProj (x * y) =
        forgetfulContinuumProj x + forgetfulContinuumProj y) ∧
      (∀ x : TruncTensorTwo P, forgetfulContinuumProj x⁻¹ = -forgetfulContinuumProj x) ∧
      Function.Surjective (@forgetfulContinuumProj P)) ∧
    (∀ x : TruncTensorTwo P, forgetfulContinuumProj x = 0 ↔ x.s = 0) ∧
    (∀ a k : TruncTensorTwo P, forgetfulContinuumProj k = 0 →
      a * k = k * a ∧ a * k * a⁻¹ = k) ∧
    (∀ A B : Fin P → Fin P → ℝ, IsSym A → IsSkew B → frobInner A B = 0) ∧
    (∀ z : TruncTensorTwo P,
      InCommSubgroup z ↔ forgetfulContinuumProj z = 0 ∧ IsSkew z.c) ∧
    (∀ x : TruncTensorTwo P, forgetfulContinuumProj x = 0 →
      x = ⟨0, symPart x.c + skewPart x.c⟩ ∧
        IsSym (symPart x.c) ∧ IsSkew (skewPart x.c) ∧
        ∀ S K : Fin P → Fin P → ℝ, IsSym S → IsSkew K → x = ⟨0, S + K⟩ →
          S = symPart x.c ∧ K = skewPart x.c) ∧
    (0 < P →
      (∃ k : TruncTensorTwo P,
        k ≠ 1 ∧ forgetfulContinuumProj k = 0 ∧ IsSym k.c ∧ ¬ InCommSubgroup k) ∧
      ¬ ∃ Φ : (Fin P → ℝ) → TruncTensorTwo P,
        ∀ x : TruncTensorTwo P, Φ (forgetfulContinuumProj x) = x) :=
  half_adder_abelianization_homomorphism P

/-- **Singular-Stratum Non-Commutativity**:
combines `R_Σ ∘ P_lim ≠ P_lim ∘ R_Σ` on `TruncTensorTwo P`, the 2-step commutator witness,
regular-point agreement `1 = 1` and singular discrepancy `0 ≠ 1` for `stepFamily` /
`algLimProj` / `exitInd`, and the concrete `2 × 2` Example 19.1 witness. -/
theorem singular_stratum_non_commutativity (P : ℕ) (hP : 0 < P) :
    (∃ x : TruncTensorTwo P,
      singularLocus x ∧ singularLocus (rankBirthOp (forgetfulProj x)) ∧
      ¬ singularLocus (forgetfulProj (rankBirthOp x)) ∧
      rankBirthOp (forgetfulProj x) ≠ forgetfulProj (rankBirthOp x) ∧
      (@rankBirthOp P ∘ forgetfulProj) ≠ (forgetfulProj ∘ rankBirthOp)) ∧
    (∀ _hP2 : 2 ≤ P,
      let i0 : Fin P := ⟨0, by omega⟩
      let i1 : Fin P := ⟨1, by omega⟩
      let u : TruncTensorTwo P := ⟨fun i => if i = i0 then 1 else 0, 0⟩
      let v : TruncTensorTwo P := ⟨fun i => if i = i1 then 1 else 0, 0⟩
      let comm : TruncTensorTwo P := u * v * u⁻¹ * v⁻¹
      singularLocus comm ∧ singularLocus (rankBirthOp (forgetfulProj comm)) ∧
        ¬ singularLocus (forgetfulProj (rankBirthOp comm)) ∧
        rankBirthOp (forgetfulProj comm) ≠ forgetfulProj (rankBirthOp comm)) ∧
    (∀ (W : Set (Fin P → ℝ)) (F₁ F₂ : (Fin P → ℝ) → (Fin P → ℝ)) (θ₀ : Fin P → ℝ),
      (∀ u v, u ∈ W → v ∈ W → u + v ∈ W) →
      (∀ (c : ℝ) u, u ∈ W → c • u ∈ W) →
      θ₀ ∈ W → F₁ θ₀ ∉ W →
      (∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
        exitInd W (stepFamily F₁ F₂ η) θ₀ = 1 ∧
        exitInd W (stepFamily (algLimProj (F₁, F₂)).1 (algLimProj (F₁, F₂)).2 η) θ₀ = 1) ∧
      (F₂ θ₀ ∈ W → ∀ η : ℝ, 0 < η →
        exitInd W (stepFamily F₁ F₂ η) θ₀ = 1 ∧
        exitInd W (stepFamily (algLimProj (F₁, F₂)).1 (algLimProj (F₁, F₂)).2 η) θ₀ = 1)) ∧
    (∀ (S : Set (Fin P → ℝ)) (F₁ F₂ : (Fin P → ℝ) → (Fin P → ℝ))
        (θ₀ : Fin P → ℝ) (η : ℝ),
      0 < η → θ₀ ∈ S → F₁ θ₀ = 0 → θ₀ + (η ^ 2) • F₂ θ₀ ∉ S →
      exitInd S (stepFamily (algLimProj (F₁, F₂)).1 (algLimProj (F₁, F₂)).2 η) θ₀ = 0 ∧
      exitInd S (stepFamily F₁ F₂ η) θ₀ = 1) ∧
    (∀ η : ℝ, 0 < η →
      IsSym exS ∧ IsSkew exK ∧
      exitInd exW (stepFamily (algLimProj (exF1, exF2)).1 (algLimProj (exF1, exF2)).2 η) exE1 = 0 ∧
      exitInd exW (stepFamily exF1 exF2 η) exE1 = 1) :=
  ⟨singular_non_commutativity P hP,
   fun hP2 => skew_commutator_non_commutativity P hP2,
   fun W F₁ F₂ θ₀ hadd hsmul hθ hF1 =>
     (regular_point_agreement W F₁ F₂ θ₀ hadd hsmul hθ hF1).2,
   fun S F₁ F₂ θ₀ η hη hθ hF1 hexit =>
     let h := singular_step_discrepancy S F₁ F₂ θ₀ η hη hθ hF1 hexit
     ⟨h.1, h.2.1⟩,
   fun η hη =>
     let h := example_19_1_witness η hη
     ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- **Finite-Window Ratio Separation**:
asymptotic vanishing is neither sufficient nor necessary for single-cutoff closure,
both for tail envelopes (`Z_tail ≥ 0, c > 0, κ_k > 0`) and for margin-quenching profiles
(`M_max, M_cap ∈ ℝ, c > 0`). -/
theorem finite_window_ratio_separation :
    (∀ Z_tail Z_max c κ_k : ℝ, 0 ≤ Z_tail → Z_tail ≤ Z_max → 0 < c → 0 < κ_k →
      ∃ φ₁ : ℝ → ℝ, (∀ R : ℝ, Z_tail ≤ R → 0 < φ₁ R) ∧
        (∀ R₁ R₂ : ℝ, Z_tail ≤ R₁ → R₁ ≤ R₂ → φ₁ R₂ ≤ φ₁ R₁) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, Z_tail ≤ R ∧ φ₁ R ≤ ε) ∧
        c * κ_k < φ₁ Z_max ∧ (∀ R : ℝ, Z_tail ≤ R → R ≤ Z_max → c * κ_k < φ₁ R)) ∧
    (∀ Z_tail Z_cut c κ_k : ℝ, 0 ≤ Z_tail → Z_tail ≤ Z_cut → 0 < c → 0 < κ_k →
      ∃ (φ₂ : ℝ → ℝ) (ε_inf : ℝ), 0 < ε_inf ∧
        (∀ R₁ R₂ : ℝ, R₁ ≤ R₂ → φ₂ R₂ ≤ φ₂ R₁) ∧ (∀ R : ℝ, ε_inf ≤ φ₂ R) ∧
        ¬ (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, Z_tail ≤ R ∧ φ₂ R ≤ ε) ∧
        φ₂ Z_cut ≤ c * κ_k ∧ (∀ R : ℝ, Z_cut ≤ R → φ₂ R ≤ c * κ_k)) ∧
    (∀ M_max c : ℝ, 0 < c →
      ∃ ψ : ℝ → ℝ, (∀ m : ℝ, 0 < ψ m) ∧
        (∀ m₁ m₂ : ℝ, m₁ ≤ m₂ → ψ m₂ ≤ ψ m₁) ∧
        (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ψ M ≤ ε) ∧
        c < ψ M_max ∧ (∀ m : ℝ, m ≤ M_max → c < ψ m)) ∧
    (∀ M_cap c : ℝ, 0 < c →
      ∃ (ψ_inf : ℝ → ℝ) (floor : ℝ), 0 < floor ∧
        (∀ m₁ m₂ : ℝ, m₁ ≤ m₂ → ψ_inf m₂ ≤ ψ_inf m₁) ∧ (∀ m : ℝ, floor ≤ ψ_inf m) ∧
        ¬ (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ψ_inf M ≤ ε) ∧
        ψ_inf M_cap ≤ c ∧ (∀ m : ℝ, M_cap ≤ m → ψ_inf m ≤ c)) :=
  finite_window_separation_non_sufficiency_and_non_necessity

end
end
end Paper.Chapters.Ch18_LimitPurgedCalculus.ForgetfulProjectionSeparation
