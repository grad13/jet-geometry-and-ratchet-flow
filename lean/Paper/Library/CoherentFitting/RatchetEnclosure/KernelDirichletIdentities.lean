module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.TrainingAxioms.T1_DataLaplacian
public import Mathlib.Tactic

/-!
# TrajectoryDischarge.Core: Kernel Dirichlet Identities & Margin Transfer
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
open scoped BigOperators
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Measure-Weighted Bilinear Kernel Dirichlet Algebra & Centered Logits -/
lemma vecSq_nonneg {C : Type*} [Fintype C] (z : C → ℝ) : 0 ≤ vecSq z :=
  Finset.sum_nonneg fun c _ => sq_nonneg (z c)
lemma kernelCrossDirichlet_nonneg {X C : Type*} [Fintype X] [Fintype C]
    (K : X → X → ℝ) (μ ν : X → ℝ) (f : X → C → ℝ)
    (hK : ∀ x x' : X, 0 ≤ K x x') (hμ : ∀ x : X, 0 ≤ μ x) (hν : ∀ x' : X, 0 ≤ ν x') :
    0 ≤ kernelCrossDirichlet K μ ν f :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hμ x) (hν x')) (hK x x')) (vecSq_nonneg (fun c => f x c - f x' c))
lemma kernelSelfDirichlet_nonneg {X C : Type*} [Fintype X] [Fintype C]
    (K : X → X → ℝ) (μ : X → ℝ) (f : X → C → ℝ)
    (hK : ∀ x x' : X, 0 ≤ K x x') (hμ : ∀ x : X, 0 ≤ μ x) : 0 ≤ kernelSelfDirichlet K μ f :=
  mul_nonneg (by norm_num) (kernelCrossDirichlet_nonneg K μ μ f hK hμ hμ)

/-- **Proposition 1A (`kernelDirichlet_symm_and_mixture_polarization`)**. -/
theorem kernelDirichlet_symm_and_mixture_polarization {X C : Type*} [Fintype X] [Fintype C]
    (K : X → X → ℝ) (hK_symm : ∀ x x' : X, K x x' = K x' x) (μ ν : X → ℝ) (f : X → C → ℝ) :
    kernelCrossDirichlet K μ ν f = kernelCrossDirichlet K ν μ f ∧
      kernelSelfDirichlet K (fun x => (μ x + ν x) / 2) f =
        (1 / 4 : ℝ) * kernelSelfDirichlet K μ f + (1 / 4 : ℝ) * kernelSelfDirichlet K ν f +
          (1 / 4 : ℝ) * kernelCrossDirichlet K μ ν f := by
  have hveq : ∀ x x' : X, vecSq (fun c => f x c - f x' c) = vecSq (fun c => f x' c - f x c) :=
    fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hsymm : kernelCrossDirichlet K μ ν f = kernelCrossDirichlet K ν μ f := by
    unfold kernelCrossDirichlet; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => by rw [hK_symm x x', hveq x x']; ring
  refine ⟨hsymm, ?_⟩
  have hexp : kernelCrossDirichlet K (fun x => (μ x + ν x) / 2) (fun x => (μ x + ν x) / 2) f =
      (1 / 4 : ℝ) * kernelCrossDirichlet K μ μ f + (1 / 4 : ℝ) * kernelCrossDirichlet K ν ν f +
        (1 / 4 : ℝ) * kernelCrossDirichlet K μ ν f + (1 / 4 : ℝ) * kernelCrossDirichlet K ν μ f := by
    unfold kernelCrossDirichlet; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold kernelSelfDirichlet; rw [hexp, ← hsymm]; ring

/-- **Proposition 1B (`kernelDirichlet_density_ratio_bounds`)**. -/
theorem kernelDirichlet_density_ratio_bounds {X C : Type*} [Fintype X] [Fintype C]
    (K : X → X → ℝ) (hK_nn : ∀ x x' : X, 0 ≤ K x x') (f : X → C → ℝ) :
    (∀ (π μ ν : X → ℝ) {c₁ C₁ c₂ C₂ : ℝ}, (∀ x : X, 0 ≤ π x) → 0 ≤ c₁ → 0 ≤ c₂ →
      (∀ x : X, c₁ * π x ≤ μ x ∧ μ x ≤ C₁ * π x) → (∀ x' : X, c₂ * π x' ≤ ν x' ∧ ν x' ≤ C₂ * π x') →
      (c₁ * c₂) * kernelCrossDirichlet K π π f ≤ kernelCrossDirichlet K μ ν f ∧
        kernelCrossDirichlet K μ ν f ≤ (C₁ * C₂) * kernelCrossDirichlet K π π f) ∧
    (∀ (μ ν : X → ℝ) {r : ℝ}, (∀ x : X, 0 ≤ μ x) → (∀ x' : X, ν x' ≤ r * μ x') →
      kernelCrossDirichlet K μ ν f ≤ 2 * r * kernelSelfDirichlet K μ f) := by
  refine ⟨fun π μ ν {c₁ C₁ c₂ C₂} hπ hc₁ hc₂ hμ hν => ⟨?_, ?_⟩, fun μ ν {r} hμ hν => ?_⟩
  · unfold kernelCrossDirichlet; simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_
    have h1 := mul_le_mul (hμ x).1 (hν x').1 (mul_nonneg hc₂ (hπ x')) ((mul_nonneg hc₁ (hπ x)).trans (hμ x).1)
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hK_nn x x') (vecSq_nonneg (fun c => f x c - f x' c)))
    linarith [show (c₁ * c₂) * (π x * π x' * K x x' * vecSq (fun c => f x c - f x' c)) =
      ((c₁ * π x) * (c₂ * π x')) * (K x x' * vecSq (fun c => f x c - f x' c)) by ring]
  · unfold kernelCrossDirichlet; simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_
    have h1 := mul_le_mul (hμ x).2 (hν x').2 ((mul_nonneg hc₂ (hπ x')).trans (hν x').1)
      (((mul_nonneg hc₁ (hπ x)).trans (hμ x).1).trans (hμ x).2)
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hK_nn x x') (vecSq_nonneg (fun c => f x c - f x' c)))
    linarith [show (C₁ * C₂) * (π x * π x' * K x x' * vecSq (fun c => f x c - f x' c)) =
      ((C₁ * π x) * (C₂ * π x')) * (K x x' * vecSq (fun c => f x c - f x' c)) by ring]
  · have hle : kernelCrossDirichlet K μ ν f ≤ r * kernelCrossDirichlet K μ μ f := by
      unfold kernelCrossDirichlet; simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_
      have hm := mul_le_mul_of_nonneg_right (hν x')
        (mul_nonneg (mul_nonneg (hμ x) (hK_nn x x')) (vecSq_nonneg (fun c => f x c - f x' c)))
      linarith
    unfold kernelSelfDirichlet; linarith

/-- **Proposition 1C (`kernelCrossDirichlet_unbiased_two_sample`)**: `𝔼[ℰ_{μ_ω,ν_{ω'}}(f)] = 2 ℰ_π(f)`. -/
theorem kernelCrossDirichlet_unbiased_two_sample
    {Ω_tr Ω_test X C : Type*} [Fintype Ω_tr] [Fintype Ω_test] [Fintype X] [Fintype C]
    (P_tr : Ω_tr → ℝ) (P_test : Ω_test → ℝ)
    (μ_draw : Ω_tr → X → ℝ) (ν_draw : Ω_test → X → ℝ) (π : X → ℝ)
    (hμ : ∀ x : X, ∑ ω : Ω_tr, P_tr ω * μ_draw ω x = π x)
    (hν : ∀ x' : X, ∑ ω' : Ω_test, P_test ω' * ν_draw ω' x' = π x')
    (K : X → X → ℝ) (f : X → C → ℝ) :
    ∑ ω : Ω_tr, ∑ ω' : Ω_test, P_tr ω * P_test ω' *
      kernelCrossDirichlet K (μ_draw ω) (ν_draw ω') f = 2 * kernelSelfDirichlet K π f := by
  have hpt : ∀ x x' : X, ∑ ω : Ω_tr, ∑ ω' : Ω_test,
      P_tr ω * P_test ω' * (μ_draw ω x * ν_draw ω' x' * K x x' * vecSq (fun c => f x c - f x' c)) =
      π x * π x' * K x x' * vecSq (fun c => f x c - f x' c) := fun x x' => by
    rw [← hμ x, ← hν x']; simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∀ ω : Ω_tr, ∑ ω' : Ω_test, P_tr ω * P_test ω' * kernelCrossDirichlet K (μ_draw ω) (ν_draw ω') f =
      ∑ x : X, ∑ x' : X, ∑ ω' : Ω_test,
        P_tr ω * P_test ω' * (μ_draw ω x * ν_draw ω' x' * K x x' * vecSq (fun c => f x c - f x' c)) := fun ω => by
    unfold kernelCrossDirichlet; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hCross : ∑ ω : Ω_tr, ∑ ω' : Ω_test, P_tr ω * P_test ω' *
      kernelCrossDirichlet K (μ_draw ω) (ν_draw ω') f = kernelCrossDirichlet K π π f := by
    rw [Finset.sum_congr rfl fun ω _ => h1 ω, Finset.sum_comm]
    refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
    unfold kernelCrossDirichlet; simp_rw [hpt]
  rw [hCross]; unfold kernelSelfDirichlet; ring

/-- **Proposition 1D (`centerLogits_margin_invariant_and_contractive`)**. -/
theorem centerLogits_margin_invariant_and_contractive
    {X C : Type*} [Fintype X] [Fintype C] [Nonempty C]
    (K : X → X → ℝ) (μ ν : X → ℝ) (f : X → C → ℝ) :
    (∀ {α γ : ℝ}, α ≠ 0 → kernelCrossDirichlet K μ ν (fun x c => α * f x c) / (α * γ) ^ 2 =
      kernelCrossDirichlet K μ ν f / γ ^ 2) ∧
    (∀ (z : C → ℝ) (y : C) (γ : ℝ),
      ∑ c : C, centerLogits z c = 0 ∧ (HasClassMargin (centerLogits z) y γ ↔ HasClassMargin z y γ) ∧
        marginErrInd (centerLogits z) y γ = marginErrInd z y γ ∧ vecSq (centerLogits z) ≤ vecSq z) ∧
    (∀ s : X → ℝ, (fun x => centerLogits (fun c => f x c + s x)) = (fun x => centerLogits (f x))) ∧
    ((∀ x x' : X, 0 ≤ K x x') → (∀ x : X, 0 ≤ μ x) → (∀ x' : X, 0 ≤ ν x') →
      kernelCrossDirichlet K μ ν (fun x => centerLogits (f x)) ≤ kernelCrossDirichlet K μ ν f) := by
  have hC_pos : (0 : ℝ) < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hScale : ∀ {α γ : ℝ}, α ≠ 0 → kernelCrossDirichlet K μ ν (fun x c => α * f x c) / (α * γ) ^ 2 =
      kernelCrossDirichlet K μ ν f / γ ^ 2 := fun {α γ} hα => by
    have hE : kernelCrossDirichlet K μ ν (fun x c => α * f x c) = α ^ 2 * kernelCrossDirichlet K μ ν f := by
      unfold kernelCrossDirichlet vecSq; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    rw [hE, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hα)]
  have hVecContr : ∀ z : C → ℝ, vecSq (centerLogits z) ≤ vecSq z := fun z => by
    let m : ℝ := (∑ k : C, z k) / (Fintype.card C : ℝ)
    have hsum_z : ∑ c : C, z c = (Fintype.card C : ℝ) * m := by dsimp [m]; field_simp [hC_pos.ne']
    have hexp : vecSq (centerLogits z) = vecSq z - (Fintype.card C : ℝ) * m ^ 2 := by
      unfold vecSq centerLogits
      change ∑ c : C, (z c - m) ^ 2 = ∑ c : C, (z c) ^ 2 - (Fintype.card C : ℝ) * m ^ 2
      simp_rw [show ∀ c : C, (z c - m) ^ 2 = (z c) ^ 2 - 2 * m * z c + m ^ 2 from fun _ => by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum_z, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    nlinarith [sq_nonneg m]
  have hCenter : ∀ (z : C → ℝ) (y : C) (γ : ℝ),
      ∑ c : C, centerLogits z c = 0 ∧ (HasClassMargin (centerLogits z) y γ ↔ HasClassMargin z y γ) ∧
        marginErrInd (centerLogits z) y γ = marginErrInd z y γ ∧ vecSq (centerLogits z) ≤ vecSq z := by
    intro z y γ
    have h0 : ∑ c : C, centerLogits z c = 0 := by
      unfold centerLogits; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hC_pos.ne']; ring
    have hdiff : ∀ c : C, centerLogits z y - centerLogits z c = z y - z c := fun _ => by dsimp [centerLogits]; ring
    have hsm : HasStrictClassMargin (centerLogits z) y γ ↔ HasStrictClassMargin z y γ :=
      ⟨fun h c hc => (hdiff c) ▸ h c hc, fun h c hc => (hdiff c).symm ▸ h c hc⟩
    have herr : marginErrInd (centerLogits z) y γ = marginErrInd z y γ := by
      classical
      unfold marginErrInd
      by_cases hs : HasStrictClassMargin z y γ
      · simp [hs, hsm.mpr hs]
      · have hns : ¬HasStrictClassMargin (centerLogits z) y γ := fun h => hs (hsm.mp h)
        simp [hs, hns]
    exact ⟨h0, ⟨fun h c hc => (hdiff c) ▸ h c hc, fun h c hc => (hdiff c).symm ▸ h c hc⟩, herr, hVecContr z⟩
  refine ⟨hScale, hCenter, fun s => by
      ext x c; dsimp [centerLogits]; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hC_pos.ne']; ring,
    fun hK hμ hν => Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_⟩
  rw [show (fun c => centerLogits (f x) c - centerLogits (f x') c) = centerLogits (fun c => f x c - f x' c) by
    ext c; dsimp [centerLogits]; rw [Finset.sum_sub_distrib]; ring]
  exact mul_le_mul_of_nonneg_left (hVecContr _) (mul_nonneg (mul_nonneg (hμ x) (hν x')) (hK x x'))

/-! ## Section 2 — Factor-`√2` Pairwise `ℓ₂` Multiclass Margin Transfer -/
/-- **Theorem 2A (`l2_logit_perturbation_sqrt_two_margin_transfer`)**: exact factor `√2` (independent of `|C|`). -/
theorem l2_logit_perturbation_sqrt_two_margin_transfer
    {C : Type*} [Fintype C] [DecidableEq C] (z z' : C → ℝ) (y : C) :
    (∀ {γ₀ Δ : ℝ}, 0 ≤ Δ → HasClassMargin z y γ₀ → 2 * vecSq (z' - z) ≤ Δ ^ 2 → HasClassMargin z' y (γ₀ - Δ)) ∧
    (∀ {γ_tr γ_test : ℝ}, HasClassMargin z y γ_tr → γ_test < γ_tr →
      ((γ_tr - γ_test) ^ 2 / 2) * marginErrInd z' y γ_test ≤ vecSq (z' - z)) := by
  have hpair_sq : ∀ c : C, c ≠ y → ((z' c - z c) - (z' y - z y)) ^ 2 ≤ 2 * vecSq (z' - z) := fun c hcy => by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({y, c} : Finset C))
      (f := fun k => (z' k - z k) ^ 2) (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair hcy.symm] at hs
    have hsub : (z' y - z y) ^ 2 + (z' c - z c) ^ 2 ≤ vecSq (z' - z) := by simpa [vecSq, Pi.sub_apply] using hs
    nlinarith [sq_nonneg ((z' c - z c) + (z' y - z y))]
  refine ⟨fun {γ₀ Δ} hΔ hm hbd c hcy => ?_, fun {γ_tr γ_test} hm hlt => ?_⟩
  · have h1 := sq_le_sq.mp ((hpair_sq c hcy).trans hbd); rw [abs_of_nonneg hΔ] at h1
    linarith [hm c hcy, (abs_le.mp h1).2]
  · classical
    unfold marginErrInd
    by_cases hs : HasStrictClassMargin z' y γ_test
    · simp only [hs, ↓reduceIte, mul_zero]; exact vecSq_nonneg _
    · simp only [hs, ↓reduceIte, mul_one]; by_contra hnot
      have hlt_sq : 2 * vecSq (z' - z) < (γ_tr - γ_test) ^ 2 := by linarith
      apply hs; intro c hcy
      have h2 := sq_lt_sq.mp (lt_of_le_of_lt (hpair_sq c hcy) hlt_sq)
      rw [abs_of_pos (sub_pos.mpr hlt)] at h2; linarith [hm c hcy, (abs_lt.mp h2).2]

end
end Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
