module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicLaplacian.Wavelets.TanhCalculusBounds
import Mathlib.Tactic

/-!
# Paper.Library.HarmonicLaplacian.Wavelets.SecondJetTaylor

Coarse-unit, split-block, and 2nd-jet mother wavelet definitions with 1st- and 2nd-order Taylor remainder bounds.
-/

namespace Paper.Library.HarmonicLaplacian.Wavelets.SecondJetTaylor

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber Paper.Library.HarmonicLaplacian.Wavelets.TanhCalculusBounds
open scoped BigOperators InnerProductSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Coarse parent unit `F_coarse(x) = v_bar * σ(⟨w_bar, x⟩)`. -/
def coarseUnit {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (σ : ℝ → ℝ) (v_bar : ℝ) (w_bar x : X) : ℝ :=
  v_bar * σ (inner ℝ w_bar x)

/-- Split `k`-unit smooth block `F_split(x) = ∑ j : Fin k, (v_bar / k + δv_j) * σ(⟨w_bar + δw_j, x⟩)`. -/
def splitBlock {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (σ : ℝ → ℝ) (v_bar : ℝ) (w_bar : X)
    (δv : Fin k → ℝ) (δw : Fin k → X) (x : X) : ℝ :=
  ∑ j : Fin k, (v_bar / (k : ℝ) + δv j) * σ (inner ℝ (w_bar + δw j) x)

/-- Explicit 2nd-jet differential mother wavelet:
`σ'(⟨w_bar, x⟩) ∑_j δv_j ⟨δw_j, x⟩ + (v_bar / (2 k)) σ''(⟨w_bar, x⟩) ∑_j ⟨δw_j, x⟩²`. -/
def secondJetWavelet {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (σ' σ'' : ℝ → ℝ) (v_bar : ℝ) (w_bar : X)
    (δv : Fin k → ℝ) (δw : Fin k → X) (x : X) : ℝ :=
  σ' (inner ℝ w_bar x) * (∑ j : Fin k, δv j * inner ℝ (δw j) x) +
    (v_bar / (2 * (k : ℝ))) * σ'' (inner ℝ w_bar x) *
      (∑ j : Fin k, (inner ℝ (δw j) x) ^ 2)

/-- Elementary 1D 1st-order Taylor remainder bound under bounded second derivative `|σ'' z| ≤ M₂`:
`|σ (z₀ + h) - (σ z₀ + σ' z₀ * h)| ≤ (1 / 2) * M₂ * |h| ^ 2`. -/
lemma taylor_first_order_remainder_bound
    {σ σ' σ'' : ℝ → ℝ} {M₂ : ℝ}
    (hσ : ∀ z : ℝ, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z : ℝ, HasDerivAt σ' (σ'' z) z)
    (hM₂ : ∀ z : ℝ, |σ'' z| ≤ M₂) (z₀ h : ℝ) :
    |σ (z₀ + h) - (σ z₀ + σ' z₀ * h)| ≤ (1 / 2) * M₂ * |h| ^ 2 := by
  let e₁ : ℝ → ℝ := fun t => σ (z₀ + t * h) - (σ z₀ + σ' z₀ * (t * h))
  let e₁' : ℝ → ℝ := fun t => (σ' (z₀ + t * h) - σ' z₀) * h
  let B : ℝ → ℝ := fun t => (1 / 2) * (M₂ * |h| ^ 2) * t ^ 2
  let B' : ℝ → ℝ := fun t => (M₂ * |h| ^ 2) * t
  have he₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt e₁ (e₁' t) t := by
    intro t _
    have haff : HasDerivAt (fun τ : ℝ => z₀ + τ * h) h t := by
      simpa using ((hasDerivAt_id t).mul_const h).const_add z₀
    have h1 := (hσ (z₀ + t * h)).comp t haff
    have h2 : HasDerivAt (fun τ : ℝ => σ z₀ + σ' z₀ * (τ * h)) (σ' z₀ * h) t := by
      have hlin : HasDerivAt (fun τ : ℝ => τ * (σ' z₀ * h)) (σ' z₀ * h) t := by
        simpa using (hasDerivAt_id t).mul_const (σ' z₀ * h)
      refine (hlin.const_add (σ z₀)).congr_of_eventuallyEq ?_
      filter_upwards with τ
      ring
    refine (h1.sub h2).congr_deriv ?_
    dsimp [e₁']
    ring
  have hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt B (B' t) t :=
    fun t _ => hasDerivAt_half_sq (M₂ * |h| ^ 2) t
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |e₁' t| ≤ B' t := by
    intro t ht
    dsimp [e₁', B']
    rw [abs_mul]
    have hlip := lipschitz_of_abs_deriv_le hσ' hM₂ z₀ (z₀ + t * h)
    have hdiff : |(z₀ + t * h) - z₀| = t * |h| := by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
    rw [hdiff] at hlip
    calc
      |σ' (z₀ + t * h) - σ' z₀| * |h| ≤ (M₂ * (t * |h|)) * |h| :=
        mul_le_mul_of_nonneg_right hlip (abs_nonneg h)
      _ = (M₂ * |h| ^ 2) * t := by ring
  have hres := abs_le_of_hasDerivAt_le he₁ hB hbound (by simp [e₁]) (by simp [B])
  have h1 : e₁ 1 = σ (z₀ + h) - (σ z₀ + σ' z₀ * h) := by simp [e₁]
  have hB1 : B 1 = (1 / 2) * M₂ * |h| ^ 2 := by dsimp [B]; ring
  rwa [h1, hB1] at hres

/-- Elementary 1D 2nd-order Taylor remainder bound under `M₃`-Lipschitz second derivative
`∀ a b, |σ'' b - σ'' a| ≤ M₃ * |b - a|` (zero Bochner integration):
`|σ (z₀ + h) - (σ z₀ + σ' z₀ * h + (1 / 2) * σ'' z₀ * h ^ 2)| ≤ (1 / 6) * M₃ * |h| ^ 3`. -/
lemma taylor_second_order_remainder_bound
    {σ σ' σ'' : ℝ → ℝ} {M₃ : ℝ}
    (hσ : ∀ z : ℝ, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z : ℝ, HasDerivAt σ' (σ'' z) z)
    (hM₃ : ∀ a b : ℝ, |σ'' b - σ'' a| ≤ M₃ * |b - a|) (z₀ h : ℝ) :
    |σ (z₀ + h) - (σ z₀ + σ' z₀ * h + (1 / 2) * σ'' z₀ * h ^ 2)| ≤
      (1 / 6) * M₃ * |h| ^ 3 := by
  -- Step 1: 1st-order remainder on σ' gives |σ'(z₀ + u) - σ' z₀ - σ'' z₀ * u| ≤ (1/2) M₃ |u|²
  have hσ'_rem : ∀ u : ℝ,
      |σ' (z₀ + u) - σ' z₀ - σ'' z₀ * u| ≤ (1 / 2) * M₃ * |u| ^ 2 := by
    intro u
    let d₁ : ℝ → ℝ := fun s => σ' (z₀ + s * u) - σ' z₀ - σ'' z₀ * (s * u)
    let d₁' : ℝ → ℝ := fun s => (σ'' (z₀ + s * u) - σ'' z₀) * u
    let Q : ℝ → ℝ := fun s => (1 / 2) * (M₃ * |u| ^ 2) * s ^ 2
    let Q' : ℝ → ℝ := fun s => (M₃ * |u| ^ 2) * s
    have hd₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt d₁ (d₁' s) s := by
      intro s _
      have haff : HasDerivAt (fun τ : ℝ => z₀ + τ * u) u s := by
        simpa using ((hasDerivAt_id s).mul_const u).const_add z₀
      have h1 := ((hσ' (z₀ + s * u)).comp s haff).sub_const (σ' z₀)
      have h2 : HasDerivAt (fun τ : ℝ => σ'' z₀ * (τ * u)) (σ'' z₀ * u) s := by
        have hlin : HasDerivAt (fun τ : ℝ => τ * (σ'' z₀ * u)) (σ'' z₀ * u) s := by
          simpa using (hasDerivAt_id s).mul_const (σ'' z₀ * u)
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards with τ
        ring
      refine (h1.sub h2).congr_deriv ?_
      dsimp [d₁']
      ring
    have hQ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q (Q' s) s :=
      fun s _ => hasDerivAt_half_sq (M₃ * |u| ^ 2) s
    have hQbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, |d₁' s| ≤ Q' s := by
      intro s hs
      dsimp [d₁', Q']
      rw [abs_mul]
      have hlip := hM₃ z₀ (z₀ + s * u)
      have hdiff : |(z₀ + s * u) - z₀| = s * |u| := by
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
      rw [hdiff] at hlip
      calc
        |σ'' (z₀ + s * u) - σ'' z₀| * |u| ≤ (M₃ * (s * |u|)) * |u| :=
          mul_le_mul_of_nonneg_right hlip (abs_nonneg u)
        _ = (M₃ * |u| ^ 2) * s := by ring
    have hres := abs_le_of_hasDerivAt_le hd₁ hQ hQbound (by simp [d₁]) (by simp [Q])
    have hd1_val : d₁ 1 = σ' (z₀ + u) - σ' z₀ - σ'' z₀ * u := by simp [d₁]
    have hQ1_val : Q 1 = (1 / 2) * M₃ * |u| ^ 2 := by dsimp [Q]; ring
    rwa [hd1_val, hQ1_val] at hres
  -- Step 2: Integrate along t ↦ z₀ + t * h against (1/6) M₃ |h|³ t³
  let e₂ : ℝ → ℝ :=
    fun t => σ (z₀ + t * h) - (σ z₀ + σ' z₀ * (t * h) + (1 / 2) * σ'' z₀ * (t * h) ^ 2)
  let e₂' : ℝ → ℝ :=
    fun t => (σ' (z₀ + t * h) - σ' z₀ - σ'' z₀ * (t * h)) * h
  let B : ℝ → ℝ := fun t => (1 / 6) * (M₃ * |h| ^ 3) * t ^ 3
  let B' : ℝ → ℝ := fun t => (1 / 2) * (M₃ * |h| ^ 3) * t ^ 2
  have he₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt e₂ (e₂' t) t := by
    intro t _
    have haff : HasDerivAt (fun τ : ℝ => z₀ + τ * h) h t := by
      simpa using ((hasDerivAt_id t).mul_const h).const_add z₀
    have h1 := (hσ (z₀ + t * h)).comp t haff
    have hlin : HasDerivAt (fun τ : ℝ => σ z₀ + τ * (σ' z₀ * h)) (σ' z₀ * h) t := by
      simpa using ((hasDerivAt_id t).mul_const (σ' z₀ * h)).const_add (σ z₀)
    have hquad : HasDerivAt (fun τ : ℝ => (1 / 2) * (σ'' z₀ * h ^ 2) * τ ^ 2)
        ((σ'' z₀ * h ^ 2) * t) t :=
      hasDerivAt_half_sq (σ'' z₀ * h ^ 2) t
    have hpoly : HasDerivAt
        (fun τ : ℝ => σ z₀ + σ' z₀ * (τ * h) + (1 / 2) * σ'' z₀ * (τ * h) ^ 2)
        (σ' z₀ * h + (σ'' z₀ * h ^ 2) * t) t := by
      refine (hlin.add hquad).congr_of_eventuallyEq ?_
      filter_upwards with τ
      simp only [Pi.add_apply]
      ring
    refine (h1.sub hpoly).congr_deriv ?_
    dsimp [e₂']
    ring
  have hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt B (B' t) t :=
    fun t _ => hasDerivAt_sixth_cube (M₃ * |h| ^ 3) t
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |e₂' t| ≤ B' t := by
    intro t ht
    dsimp [e₂', B']
    rw [abs_mul]
    have hrem_th := hσ'_rem (t * h)
    have habs_th : |t * h| = t * |h| := by
      rw [abs_mul, abs_of_nonneg ht.1]
    rw [habs_th] at hrem_th
    calc
      |σ' (z₀ + t * h) - σ' z₀ - σ'' z₀ * (t * h)| * |h|
        ≤ ((1 / 2) * M₃ * (t * |h|) ^ 2) * |h| :=
          mul_le_mul_of_nonneg_right hrem_th (abs_nonneg h)
      _ = (1 / 2) * (M₃ * |h| ^ 3) * t ^ 2 := by ring
  have hres := abs_le_of_hasDerivAt_le he₂ hB hbound (by simp [e₂]) (by simp [B])
  have he2_val : e₂ 1 = σ (z₀ + h) - (σ z₀ + σ' z₀ * h + (1 / 2) * σ'' z₀ * h ^ 2) := by
    simp [e₂]
  have hB1_val : B 1 = (1 / 6) * M₃ * |h| ^ 3 := by dsimp [B]; ring
  rwa [he2_val, hB1_val] at hres

end
end
end Paper.Library.HarmonicLaplacian.Wavelets.SecondJetTaylor
