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
public import Paper.Library.JetGeometry.SingularFiltration
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch02_SecondJetAlgebra.CodomainJetCovariance — Codomain Covariance & `C^{2,1}` Birth Radius

Proves two limit-free companion theorems for Chapters 2 and 4:
1. **Codomain Diffeomorphism `χ` Covariance on `K₁ × K₁` (`Thm 2.4(3)`)**:
   Under any codomain 2-jet diffeomorphism `χ = (A_χ, B_χ)` with invertible first jet `A_χ : F ≃ₗ[ℝ] G`,
   the composed second jet satisfies `Q_{χ ∘ Φ}(u, v) = A_χ (Q(u, v)) + B_χ (P u, P v)`, so whenever
   `u ∈ ker P ∨ v ∈ ker P` (in particular on `K₁ × K₁`), the nonlinear chart curvature `B_χ` vanishes
   identically, the cokernel map transforms purely tensorially via `cokernelEquiv A_χ P`,
   `Q(u, v) ∈ range P ↔ Q_{χ ∘ Φ}(u, v) ∈ range (A_χ ∘ P)`, and `K₂`, `K₂_str`, and Part B are invariant.
2. **Explicit `C^{2,1}` Remainder Radius `δ_R` (`Def 4.3(2)`)**:
   For any map with quadratic birth coefficient `γ > 0` and limit-free cubic Taylor remainder
   `‖R(t)‖ ≤ (L₃ / 6) * |t| ^ 3`, the explicit closed-form radius `δ_R = 3 * γ / L₃` guarantees
   `(γ / 2) * t ^ 2 ≤ ‖q_⊥(t)‖` for all `|t| ≤ δ_R` (with companion quartic-remainder radius
   `δ_R = √(3 * γ / L₃)` and `C^{2,1}` first-jet linear birth radius `δ_J = γ / L₃`).
-/

namespace Paper.Chapters.Ch02_SecondJetAlgebra.CodomainJetCovariance

open Paper.Library.JetGeometry.Jet2Monoid
open Paper.Library.JetGeometry.SingularFiltration

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Codomain Diffeomorphism `χ` Covariance on `K₁ × K₁` (`Thm 2.4(3)`) -/

/-- Canonical induced linear equivalence on cokernels
`F ⧸ range P ≃ₗ[ℝ] G ⧸ range (A_χ ∘ P)` associated to a codomain linear isomorphism `A_χ : F ≃ₗ[ℝ] G`. -/
def cokernelEquiv {E F G : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    (A_χ : F ≃ₗ[ℝ] G) (P : E →ₗ[ℝ] F) :
    (F ⧸ LinearMap.range P) ≃ₗ[ℝ] (G ⧸ LinearMap.range (A_χ.toLinearMap.comp P)) :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ (LinearMap.range P) (LinearMap.range (A_χ.toLinearMap.comp P))
      A_χ.toLinearMap (by
        rintro _ ⟨x, rfl⟩
        exact ⟨x, rfl⟩))
    (Submodule.mapQ (LinearMap.range (A_χ.toLinearMap.comp P)) (LinearMap.range P)
      A_χ.symm.toLinearMap (by
        rintro _ ⟨x, rfl⟩
        exact ⟨x, by simp⟩))
    (by ext z; simp)
    (by ext z; simp)

@[simp] lemma cokernelEquiv_mkQ {E F G : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    (A_χ : F ≃ₗ[ℝ] G) (P : E →ₗ[ℝ] F) (y : F) :
    cokernelEquiv A_χ P (Submodule.mkQ (LinearMap.range P) y) =
      Submodule.mkQ (LinearMap.range (A_χ.toLinearMap.comp P)) (A_χ y) := rfl

@[simp] lemma cokernelEquiv_symm_mkQ {E F G : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    (A_χ : F ≃ₗ[ℝ] G) (P : E →ₗ[ℝ] F) (y : G) :
    (cokernelEquiv A_χ P).symm (Submodule.mkQ (LinearMap.range (A_χ.toLinearMap.comp P)) y) =
      Submodule.mkQ (LinearMap.range P) (A_χ.symm y) := rfl

/-- Exact second-order Faà di Bruno formula for codomain 2-jet composition `χ ∘ Φ`. -/
lemma codomain_jet2_faa_di_bruno {E F G : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    (Φ : Jet2 E F) (A_χ : F ≃ₗ[ℝ] G) (B_χ : F →ₗ[ℝ] F →ₗ[ℝ] G) :
    let χ : Jet2 F G := ⟨A_χ.toLinearMap, B_χ⟩
    (compJet2 χ Φ).J = A_χ.toLinearMap.comp Φ.J ∧
    ∀ u v : E, (compJet2 χ Φ).Q u v = A_χ (Φ.Q u v) + B_χ (Φ.J u) (Φ.J v) := by
  intro χ
  refine ⟨rfl, fun u v => ?_⟩
  simp [χ, compJet2_Q, add_comm]

/-- **Theorem 2.4(3) (Codomain Diffeomorphism `χ` Covariance on `K₁ × K₁`)**:
Let `Φ = (P, Q) : Jet2 E F` and let `χ = (A_χ, B_χ) : Jet2 F G` be any codomain 2-jet change of
coordinates with invertible first jet `A_χ : F ≃ₗ[ℝ] G` and arbitrary bilinear curvature `B_χ`.
Then:
1. `ker(A_χ ∘ P) = ker P` and `range(A_χ ∘ P) = A_χ '' range P`.
2. Whenever `u ∈ ker P ∨ v ∈ ker P` (in particular for all `(u, v) ∈ K₁ × K₁`),
   `B_χ (P u) (P v) = 0` and `Q_{χ ∘ Φ}(u, v) = A_χ (Q(u, v))`.
3. On `(K₁ × E) ∪ (E × K₁)` (hence on `K₁ × K₁`), the intrinsic second-jet cokernel map transforms
   purely tensorially via `cokernelEquiv A_χ P`, independent of the nonlinear chart curvature `B_χ`.
4. Range-membership equivalence: `Q(u, v) ∈ range P ↔ Q_{χ ∘ Φ}(u, v) ∈ range (A_χ ∘ P)`.
5. Curvature `B_χ`-independence: any two codomain 2-jets sharing `A_χ` induce the identical
   composed second jet on `(K₁ × E) ∪ (E × K₁)`.
6. Invariance of both Porteous kernels `K₂` and `K₂_str`.
7. Pure tensorial invariance of Part B under pushed-forward covector `Dℓ ∘ A_χ⁻¹`. -/
theorem codomain_diffeomorphism_jet2_covariance {E F G : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    (Φ : Jet2 E F) (A_χ : F ≃ₗ[ℝ] G) (B_χ : F →ₗ[ℝ] F →ₗ[ℝ] G) :
    let χ : Jet2 F G := ⟨A_χ.toLinearMap, B_χ⟩
    let Φ_χ : Jet2 E G := compJet2 χ Φ
    (LinearMap.ker Φ_χ.J = LinearMap.ker Φ.J ∧
      LinearMap.range Φ_χ.J = Submodule.map A_χ.toLinearMap (LinearMap.range Φ.J)) ∧
    (∀ u v : E, (u ∈ LinearMap.ker Φ.J ∨ v ∈ LinearMap.ker Φ.J) →
      B_χ (Φ.J u) (Φ.J v) = 0 ∧ Φ_χ.Q u v = A_χ (Φ.Q u v)) ∧
    (∀ u v : E, (u ∈ LinearMap.ker Φ.J ∨ v ∈ LinearMap.ker Φ.J) →
      Submodule.mkQ (LinearMap.range Φ_χ.J) (Φ_χ.Q u v) =
        cokernelEquiv A_χ Φ.J (Submodule.mkQ (LinearMap.range Φ.J) (Φ.Q u v))) ∧
    (∀ u v : E, (u ∈ LinearMap.ker Φ.J ∨ v ∈ LinearMap.ker Φ.J) →
      (Φ.Q u v ∈ LinearMap.range Φ.J ↔ Φ_χ.Q u v ∈ LinearMap.range (A_χ.toLinearMap.comp Φ.J))) ∧
    (∀ (B_χ' : F →ₗ[ℝ] F →ₗ[ℝ] G) (u v : E),
      (u ∈ LinearMap.ker Φ.J ∨ v ∈ LinearMap.ker Φ.J) →
      Φ_χ.Q u v = (compJet2 ⟨A_χ.toLinearMap, B_χ'⟩ Φ).Q u v) ∧
    (porteousKernel Φ_χ.J Φ_χ.Q = porteousKernel Φ.J Φ.Q ∧
      strongPorteousKernel Φ_χ.J Φ_χ.Q = strongPorteousKernel Φ.J Φ.Q) ∧
    (∀ (Dl : F →ₗ[ℝ] ℝ) (u v : E),
      (u ∈ LinearMap.ker Φ.J ∨ v ∈ LinearMap.ker Φ.J) →
      partB (Dl.comp A_χ.symm.toLinearMap) Φ_χ.Q u v = partB Dl Φ.Q u v) := by
  intro χ Φ_χ
  have hker : LinearMap.ker Φ_χ.J = LinearMap.ker Φ.J := by
    ext u
    simp [Φ_χ, χ, LinearMap.mem_ker]
  have hrange : LinearMap.range Φ_χ.J = Submodule.map A_χ.toLinearMap (LinearMap.range Φ.J) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Φ.J x, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  have hkill : ∀ u v : E, (u ∈ LinearMap.ker Φ.J ∨ v ∈ LinearMap.ker Φ.J) →
      B_χ (Φ.J u) (Φ.J v) = 0 ∧ Φ_χ.Q u v = A_χ (Φ.Q u v) := by
    intro u v huv
    have hB0 : B_χ (Φ.J u) (Φ.J v) = 0 := by
      rcases huv with hu | hv
      · rw [LinearMap.mem_ker.mp hu, map_zero, LinearMap.zero_apply]
      · rw [LinearMap.mem_ker.mp hv, map_zero]
    refine ⟨hB0, ?_⟩
    rw [(codomain_jet2_faa_di_bruno Φ A_χ B_χ).2 u v, hB0, add_zero]
  have hcoker : ∀ u v : E, (u ∈ LinearMap.ker Φ.J ∨ v ∈ LinearMap.ker Φ.J) →
      Submodule.mkQ (LinearMap.range Φ_χ.J) (Φ_χ.Q u v) =
        cokernelEquiv A_χ Φ.J (Submodule.mkQ (LinearMap.range Φ.J) (Φ.Q u v)) := by
    intro u v huv
    rw [(hkill u v huv).2]
    rfl
  have hmem_iff : ∀ u v : E, (u ∈ LinearMap.ker Φ.J ∨ v ∈ LinearMap.ker Φ.J) →
      (Φ.Q u v ∈ LinearMap.range Φ.J ↔ Φ_χ.Q u v ∈ LinearMap.range (A_χ.toLinearMap.comp Φ.J)) := by
    intro u v huv
    rw [(hkill u v huv).2]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, by simp [hw]⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, A_χ.injective (by simpa using hw)⟩
  refine ⟨⟨hker, hrange⟩, hkill, hcoker, hmem_iff, ?_, ?_, ?_⟩
  · intro B_χ' u v huv
    have h1 := (hkill u v huv).2
    have hB'0 : B_χ' (Φ.J u) (Φ.J v) = 0 := by
      rcases huv with hu | hv
      · rw [LinearMap.mem_ker.mp hu, map_zero, LinearMap.zero_apply]
      · rw [LinearMap.mem_ker.mp hv, map_zero]
    rw [h1, (codomain_jet2_faa_di_bruno Φ A_χ B_χ').2 u v, hB'0, add_zero]
  · constructor
    · ext v
      change (v ∈ LinearMap.ker Φ_χ.J ∧ ∀ u ∈ LinearMap.ker Φ_χ.J, Φ_χ.Q u v ∈ LinearMap.range Φ_χ.J) ↔
        (v ∈ LinearMap.ker Φ.J ∧ ∀ u ∈ LinearMap.ker Φ.J, Φ.Q u v ∈ LinearMap.range Φ.J)
      rw [hker]
      constructor
      · rintro ⟨hv, h2⟩
        exact ⟨hv, fun u hu => (hmem_iff u v (Or.inr hv)).mpr (h2 u hu)⟩
      · rintro ⟨hv, h2⟩
        exact ⟨hv, fun u hu => (hmem_iff u v (Or.inr hv)).mp (h2 u hu)⟩
    · ext v
      change (v ∈ LinearMap.ker Φ_χ.J ∧ ∀ w : E, Φ_χ.Q w v ∈ LinearMap.range Φ_χ.J) ↔
        (v ∈ LinearMap.ker Φ.J ∧ ∀ w : E, Φ.Q w v ∈ LinearMap.range Φ.J)
      rw [hker]
      constructor
      · rintro ⟨hv, h2⟩
        exact ⟨hv, fun w => (hmem_iff w v (Or.inr hv)).mpr (h2 w)⟩
      · rintro ⟨hv, h2⟩
        exact ⟨hv, fun w => (hmem_iff w v (Or.inr hv)).mp (h2 w)⟩
  · intro Dl u v huv
    unfold partB
    rw [(hkill u v huv).2]
    simp

/-- Sharpness off `K₁ × K₁`: when `P u ≠ 0` and `P v ≠ 0`, the nonlinear codomain curvature `B_χ`
genuinely enters `Q_{χ ∘ Φ}(u, v)` and breaks purely linear transformation. -/
lemma codomain_curvature_nontrivial_off_ker :
    ∃ (Φ : Jet2 ℝ ℝ) (A_χ : ℝ ≃ₗ[ℝ] ℝ) (B_χ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) (u v : ℝ),
      Φ.J u ≠ 0 ∧ Φ.J v ≠ 0 ∧
      (compJet2 ⟨A_χ.toLinearMap, B_χ⟩ Φ).Q u v ≠ A_χ (Φ.Q u v) := by
  refine ⟨⟨LinearMap.id, 0⟩, LinearEquiv.refl ℝ ℝ, LinearMap.mul ℝ ℝ, 1, 1,
    one_ne_zero, one_ne_zero, ?_⟩
  simp [compJet2_Q]

/-! ## Section 2: Explicit `C^{2,1}` Remainder Radius `δ_R` (`Def 4.3(2)`) -/

/-- **Explicit `C^{2,1}` Cubic Taylor Remainder Radius (`Def 4.3(2)`)**:
For any curve `q_perp t = q_main t + R t` in a real normed space with quadratic birth lower bound
`γ * t ^ 2 ≤ ‖q_main t‖` (`γ > 0`) and limit-free cubic Taylor remainder
`‖R t‖ ≤ (L_3 / 6) * |t| ^ 3` (`L_3 > 0`), on the explicit closed-form radius `δ_R = 3 * γ / L_3`:
1. `0 < δ_R`;
2. Every `|t| ≤ δ_R` satisfies `(γ / 2) * t ^ 2 ≤ ‖q_perp t‖`;
3. Every `|t| ≤ δ_R` satisfies the squared metric floor `(γ ^ 2 / 4) * t ^ 4 ≤ ‖q_perp t‖ ^ 2`;
4. Every `t ≠ 0` with `|t| ≤ δ_R` satisfies `0 < ‖q_perp t‖` and `q_perp t ≠ 0`. -/
theorem c21_cubic_remainder_quadratic_birth_radius
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q_perp q_main R : ℝ → F) (γ L_3 : ℝ)
    (hγ : 0 < γ) (hL3 : 0 < L_3)
    (hdecomp : ∀ t : ℝ, q_perp t = q_main t + R t)
    (hmain : ∀ t : ℝ, γ * t ^ 2 ≤ ‖q_main t‖)
    (hrem : ∀ t : ℝ, ‖R t‖ ≤ (L_3 / 6) * |t| ^ 3) :
    let δ_R : ℝ := 3 * γ / L_3
    0 < δ_R ∧
    ∀ t : ℝ, |t| ≤ δ_R →
      (γ / 2) * t ^ 2 ≤ ‖q_perp t‖ ∧
      (γ ^ 2 / 4) * t ^ 4 ≤ ‖q_perp t‖ ^ 2 ∧
      (t ≠ 0 → 0 < ‖q_perp t‖ ∧ q_perp t ≠ 0) := by
  intro δ_R
  have hδ : 0 < δ_R := div_pos (by linarith) hL3
  refine ⟨hδ, fun t ht => ?_⟩
  have htri : ‖q_main t‖ - ‖R t‖ ≤ ‖q_perp t‖ := by
    have hsub : q_perp t - R t = q_main t := by rw [hdecomp t]; abel
    have := norm_sub_le (q_perp t) (R t)
    rw [hsub] at this
    linarith
  have hL3t : (L_3 / 6) * |t| ≤ γ / 2 := by
    have hmul : |t| * L_3 ≤ 3 * γ := (le_div_iff₀ hL3).mp ht
    linarith
  have hcube : |t| ^ 3 = t ^ 2 * |t| := by
    rw [pow_succ, sq_abs]
  have hR_le : ‖R t‖ ≤ (γ / 2) * t ^ 2 := by
    have h1 : (L_3 / 6) * |t| ^ 3 = ((L_3 / 6) * |t|) * t ^ 2 := by
      rw [hcube]; ring
    have h2 : ((L_3 / 6) * |t|) * t ^ 2 ≤ (γ / 2) * t ^ 2 :=
      mul_le_mul_of_nonneg_right hL3t (sq_nonneg t)
    linarith [hrem t]
  have hlb : (γ / 2) * t ^ 2 ≤ ‖q_perp t‖ := by
    linarith [hmain t]
  have hsq : (γ ^ 2 / 4) * t ^ 4 ≤ ‖q_perp t‖ ^ 2 := by
    have hnn : 0 ≤ (γ / 2) * t ^ 2 := by positivity
    have hmul := mul_le_mul hlb hlb hnn (norm_nonneg (q_perp t))
    nlinarith
  refine ⟨hlb, hsq, fun ht0 => ?_⟩
  have hpos : 0 < ‖q_perp t‖ := lt_of_lt_of_le (mul_pos (half_pos hγ) (sq_pos_of_ne_zero ht0)) hlb
  exact ⟨hpos, norm_pos_iff.mp hpos⟩

/-- **Second-Jet Cokernel Specialization of `δ_R`**:
For a singular curve `Φ_rel t = (t ^ 2 / 2) • q₀ + R t` projected by a contractive linear map
`P_perp` (`‖P_perp y‖ ≤ ‖y‖`) with non-zero cokernel second jet `P_perp q₀ ≠ 0` and cubic remainder
`‖R t‖ ≤ (L_3 / 6) * |t| ^ 3`, setting `γ = ‖P_perp q₀‖ / 2` and `δ_R = 3 * γ / L_3` yields
`(γ / 2) * t ^ 2 ≤ ‖P_perp (Φ_rel t)‖` for every `|t| ≤ δ_R`. -/
theorem c21_second_jet_cokernel_birth_radius
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P_perp : F →ₗ[ℝ] F) (hP_le : ∀ y : F, ‖P_perp y‖ ≤ ‖y‖)
    (Φ_rel R : ℝ → F) (q₀ : F) (L_3 : ℝ)
    (hq₀ : P_perp q₀ ≠ 0) (hL3 : 0 < L_3)
    (hdecomp : ∀ t : ℝ, Φ_rel t = (t ^ 2 / 2) • q₀ + R t)
    (hrem : ∀ t : ℝ, ‖R t‖ ≤ (L_3 / 6) * |t| ^ 3) :
    let γ : ℝ := ‖P_perp q₀‖ / 2
    let δ_R : ℝ := 3 * γ / L_3
    0 < γ ∧ 0 < δ_R ∧
    ∀ t : ℝ, |t| ≤ δ_R →
      (γ / 2) * t ^ 2 ≤ ‖P_perp (Φ_rel t)‖ ∧
      (t ≠ 0 → P_perp (Φ_rel t) ≠ 0) := by
  intro γ δ_R
  have hγ : 0 < γ := half_pos (norm_pos_iff.mpr hq₀)
  have hmain := c21_cubic_remainder_quadratic_birth_radius
    (fun t => P_perp (Φ_rel t))
    (fun t => (t ^ 2 / 2) • P_perp q₀)
    (fun t => P_perp (R t))
    γ L_3 hγ hL3
    (fun t => by rw [hdecomp t, map_add, map_smul])
    (fun t => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]
      dsimp [γ]; ring_nf; exact le_rfl)
    (fun t => le_trans (hP_le (R t)) (hrem t))
  exact ⟨hγ, hmain.1, fun t ht => ⟨(hmain.2 t ht).1, fun ht0 => ((hmain.2 t ht).2.2 ht0).2⟩⟩

/-- **Quartic-Remainder Square-Root Radius `δ_R = √(3 * γ / L_3)`**:
When a curve `q_perp t = q_main t + R t` satisfies a quartic remainder bound
`‖R t‖ ≤ (L_3 / 6) * t ^ 4` (`L_3 > 0`) against quadratic birth `γ * t ^ 2 ≤ ‖q_main t‖` (`γ > 0`),
the exact radius `δ_R = √(3 * γ / L_3)` guarantees `(γ / 2) * t ^ 2 ≤ ‖q_perp t‖` for all
`|t| ≤ δ_R`. -/
theorem quartic_remainder_quadratic_birth_radius
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q_perp q_main R : ℝ → F) (γ L_3 : ℝ)
    (hγ : 0 < γ) (hL3 : 0 < L_3)
    (hdecomp : ∀ t : ℝ, q_perp t = q_main t + R t)
    (hmain : ∀ t : ℝ, γ * t ^ 2 ≤ ‖q_main t‖)
    (hrem : ∀ t : ℝ, ‖R t‖ ≤ (L_3 / 6) * t ^ 4) :
    let δ_R : ℝ := Real.sqrt (3 * γ / L_3)
    0 < δ_R ∧
    ∀ t : ℝ, |t| ≤ δ_R →
      (γ / 2) * t ^ 2 ≤ ‖q_perp t‖ ∧
      (t ≠ 0 → 0 < ‖q_perp t‖ ∧ q_perp t ≠ 0) := by
  intro δ_R
  have hfrac : 0 < 3 * γ / L_3 := div_pos (by linarith) hL3
  have hδ : 0 < δ_R := Real.sqrt_pos.mpr hfrac
  refine ⟨hδ, fun t ht => ?_⟩
  have htri : ‖q_main t‖ - ‖R t‖ ≤ ‖q_perp t‖ := by
    have hsub : q_perp t - R t = q_main t := by rw [hdecomp t]; abel
    have := norm_sub_le (q_perp t) (R t)
    rw [hsub] at this
    linarith
  have ht2_le : t ^ 2 ≤ 3 * γ / L_3 := by
    have hsq := mul_le_mul ht ht (abs_nonneg t) (le_of_lt hδ)
    have h1 : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
    have h2 : δ_R * δ_R = 3 * γ / L_3 := Real.mul_self_sqrt hfrac.le
    linarith
  have hL3t2 : (L_3 / 6) * t ^ 2 ≤ γ / 2 := by
    have hmul : t ^ 2 * L_3 ≤ 3 * γ := (le_div_iff₀ hL3).mp ht2_le
    linarith
  have hR_le : ‖R t‖ ≤ (γ / 2) * t ^ 2 := by
    have h1 : (L_3 / 6) * t ^ 4 = ((L_3 / 6) * t ^ 2) * t ^ 2 := by ring
    have h2 : ((L_3 / 6) * t ^ 2) * t ^ 2 ≤ (γ / 2) * t ^ 2 :=
      mul_le_mul_of_nonneg_right hL3t2 (sq_nonneg t)
    linarith [hrem t]
  have hlb : (γ / 2) * t ^ 2 ≤ ‖q_perp t‖ := by linarith [hmain t]
  refine ⟨hlb, fun ht0 => ?_⟩
  have hpos : 0 < ‖q_perp t‖ := lt_of_lt_of_le (mul_pos (half_pos hγ) (sq_pos_of_ne_zero ht0)) hlb
  exact ⟨hpos, norm_pos_iff.mp hpos⟩

/-- **Companion `C^{2,1}` First-Jet Linear Birth Radius (`δ_J = γ / L_3`)**:
For the linearized pushforward curve `j_perp t = j_main t + R_J t` with `γ * |t| ≤ ‖j_main t‖`
and quadratic remainder `‖R_J t‖ ≤ (L_3 / 2) * t ^ 2`, every `|t| ≤ γ / L_3` satisfies
`(γ / 2) * |t| ≤ ‖j_perp t‖` and `(γ ^ 2 / 4) * t ^ 2 ≤ ‖j_perp t‖ ^ 2`. -/
theorem c21_first_jet_linear_birth_radius
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j_perp j_main R_J : ℝ → F) (γ L_3 : ℝ)
    (hγ : 0 < γ) (hL3 : 0 < L_3)
    (hdecomp : ∀ t : ℝ, j_perp t = j_main t + R_J t)
    (hmain : ∀ t : ℝ, γ * |t| ≤ ‖j_main t‖)
    (hrem : ∀ t : ℝ, ‖R_J t‖ ≤ (L_3 / 2) * t ^ 2) :
    let δ_J : ℝ := γ / L_3
    0 < δ_J ∧
    ∀ t : ℝ, |t| ≤ δ_J →
      (γ / 2) * |t| ≤ ‖j_perp t‖ ∧
      (γ ^ 2 / 4) * t ^ 2 ≤ ‖j_perp t‖ ^ 2 := by
  intro δ_J
  refine ⟨div_pos hγ hL3, fun t ht => ?_⟩
  have htri : ‖j_main t‖ - ‖R_J t‖ ≤ ‖j_perp t‖ := by
    have hsub : j_perp t - R_J t = j_main t := by rw [hdecomp t]; abel
    have := norm_sub_le (j_perp t) (R_J t)
    rw [hsub] at this
    linarith
  have hL3t : (L_3 / 2) * |t| ≤ γ / 2 := by
    have hmul : |t| * L_3 ≤ γ := (le_div_iff₀ hL3).mp ht
    linarith
  have hR_le : ‖R_J t‖ ≤ (γ / 2) * |t| := by
    have h1 : (L_3 / 2) * t ^ 2 = ((L_3 / 2) * |t|) * |t| := by
      rw [← sq_abs]; ring
    have h2 : ((L_3 / 2) * |t|) * |t| ≤ (γ / 2) * |t| :=
      mul_le_mul_of_nonneg_right hL3t (abs_nonneg t)
    linarith [hrem t]
  have hlb : (γ / 2) * |t| ≤ ‖j_perp t‖ := by linarith [hmain t]
  have hsq : (γ ^ 2 / 4) * t ^ 2 ≤ ‖j_perp t‖ ^ 2 := by
    have hnn : 0 ≤ (γ / 2) * |t| := by positivity
    have hmul := mul_le_mul hlb hlb hnn (norm_nonneg (j_perp t))
    have habs2 : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
    nlinarith
  exact ⟨hlb, hsq⟩

end
end
end Paper.Chapters.Ch02_SecondJetAlgebra.CodomainJetCovariance
