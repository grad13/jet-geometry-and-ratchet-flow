module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.LimitPurged.DiscreteChenHolonomy
import Mathlib.Tactic

/-!
# Paper.Library.LimitPurged.EpochPartitionLevyArea — Collinear & Epoch-Partition Lévy Area

Schedule-space discrete Lévy area vanishing lemmas (single-step `K ≤ 1`, collinear schedules,
full-batch schedules, and commuting nonlinear fields) and the exact sequential `K`-batch
epoch-partition specialization `discreteLevyArea_epoch_partition`.
-/

namespace Paper.Library.LimitPurged.EpochPartitionLevyArea

open Paper.Library.LimitPurged.DiscreteLevyArea
open Paper.Library.LimitPurged.DiscreteChenHolonomy

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- For `K ≤ 1` steps, the discrete Lévy area vanishes identically. -/
lemma discreteLevyArea_eq_zero_of_le_one {K M : ℕ} (hK : K ≤ 1)
    (ξ : Fin K → Fin M → ℝ) (a b : Fin M) : discreteLevyArea ξ a b = 0 := by
  have hcarry : ∀ c e : Fin M, epochCarry ξ c e = 0 := fun c e => by
    unfold epochCarry
    refine Finset.sum_eq_zero fun t₁ _ => Finset.sum_eq_zero fun t₂ _ => ?_
    have hnot : ¬ t₁ < t₂ := fun hlt => by
      have h1 : t₁.val < t₂.val := hlt
      have h2 : t₂.val < K := t₂.isLt
      omega
    simp only [hnot, ↓reduceIte]
  unfold discreteLevyArea skewMat
  rw [hcarry a b, hcarry b a]; ring

/-- For any collinear schedule `ξ t a = w t * v a`, the discrete Lévy area vanishes identically. -/
lemma discreteLevyArea_eq_zero_of_collinear {K M : ℕ}
    (ξ : Fin K → Fin M → ℝ) (w : Fin K → ℝ) (v : Fin M → ℝ)
    (hξ : ∀ t a, ξ t a = w t * v a) (a b : Fin M) :
    discreteLevyArea ξ a b = 0 := by
  have hcarry : ∀ c e : Fin M, epochCarry ξ c e =
      (∑ t₁ : Fin K, ∑ t₂ : Fin K, if t₁ < t₂ then w t₁ * w t₂ else 0) * (v c * v e) := by
    intro c e
    unfold epochCarry outerMat
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    by_cases hlt : t₁ < t₂
    · simp only [hlt, ↓reduceIte, hξ]; ring
    · simp only [hlt, ↓reduceIte, zero_mul]
  unfold discreteLevyArea skewMat
  rw [hcarry a b, hcarry b a]; ring

/-- For a collinear full-batch schedule `ξ t a = w t`, the discrete Lévy area vanishes. -/
lemma discreteLevyArea_eq_zero_of_full_batch {K M : ℕ}
    (ξ : Fin K → Fin M → ℝ) (w : Fin K → ℝ) (hξ : ∀ t a, ξ t a = w t) (a b : Fin M) :
    discreteLevyArea ξ a b = 0 :=
  discreteLevyArea_eq_zero_of_collinear ξ w (fun _ => 1)
    (fun t c => by rw [hξ t c, mul_one]) a b

/-- **Corollary 2 (Commuting, Single-Step, or Collinear-Schedule Holonomy Annihilation)**:
If all discrete commutators vanish (`J a b θ₀ - J b a θ₀ = 0`), at most one step is taken
(`K ≤ 1`), or the schedule is collinear (`ξ t a = w t * v a`), the skew Lévy holonomy vanishes. -/
theorem discrete_chen_holonomy_commuting_or_single_step_kill {K M d : ℕ}
    (J : Fin M → Fin M → (Fin d → ℝ) → (Fin d → ℝ))
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ)
    (h : (∀ a b : Fin M, J a b θ₀ - J b a θ₀ = 0) ∨ K ≤ 1 ∨
      (∃ (w : Fin K → ℝ) (v : Fin M → ℝ), ∀ t a, ξ t a = w t * v a)) :
    (∑ a : Fin M, ∑ b : Fin M,
      if a < b then discreteLevyArea ξ a b • (J a b θ₀ - J b a θ₀) else 0) = 0 := by
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hlt : a < b
  · rcases h with hcomm | hK | ⟨w, v, hξ⟩
    · simp only [hlt, ↓reduceIte, hcomm a b, smul_zero]
    · simp only [hlt, ↓reduceIte, discreteLevyArea_eq_zero_of_le_one hK ξ a b, zero_smul]
    · simp only [hlt, ↓reduceIte, discreteLevyArea_eq_zero_of_collinear ξ w v hξ a b, zero_smul]
  · simp only [hlt, ↓reduceIte]

/-- **Epoch-Partition Macro-Step Specialization**: for a sequential `K`-batch epoch partition
(`M = K`) with `ξ t c = if t = c then η_ep else 0`, the discrete Lévy area equals
`(1 / 2) * η_ep ^ 2` for `a < b`, `-((1 / 2) * η_ep ^ 2)` for `b < a`, and `0` for `a = b`. -/
lemma discreteLevyArea_epoch_partition {K : ℕ} (η_ep : ℝ)
    (ξ : Fin K → Fin K → ℝ) (hξ : ∀ t c, ξ t c = if t = c then η_ep else 0)
    (a b : Fin K) :
    (a < b → discreteLevyArea ξ a b = (1 / 2 : ℝ) * η_ep ^ 2) ∧
    (b < a → discreteLevyArea ξ a b = -((1 / 2 : ℝ) * η_ep ^ 2)) ∧
    (a = b → discreteLevyArea ξ a b = 0) := by
  have hcarry : ∀ c e : Fin K, epochCarry ξ c e = if c < e then η_ep ^ 2 else 0 := by
    intro c e
    unfold epochCarry outerMat
    calc
      (∑ t₁ : Fin K, ∑ t₂ : Fin K, if t₁ < t₂ then ξ t₁ c * ξ t₂ e else 0)
          = ∑ t₁ : Fin K, if t₁ = c then
              (∑ t₂ : Fin K, if t₂ = e then (if c < e then η_ep ^ 2 else 0) else 0)
            else 0 := by
            refine Finset.sum_congr rfl fun t₁ _ => ?_
            by_cases h1 : t₁ = c
            · simp only [h1, ↓reduceIte]
              refine Finset.sum_congr rfl fun t₂ _ => ?_
              by_cases h2 : t₂ = e
              · rw [h2, hξ c c, hξ e e]; simp [sq]
              · rw [hξ t₂ e]; simp [h2]
            · simp only [h1, ↓reduceIte]
              refine Finset.sum_eq_zero fun t₂ _ => ?_
              rw [hξ t₁ c]; simp [h1]
      _ = if c < e then η_ep ^ 2 else 0 := by
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨fun hlt => ?_, fun hgt => ?_, fun heq => ?_⟩
  · unfold discreteLevyArea skewMat; rw [hcarry a b, hcarry b a]
    simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte]; ring
  · unfold discreteLevyArea skewMat; rw [hcarry a b, hcarry b a]
    simp only [hgt, not_lt.mpr hgt.le, ↓reduceIte]; ring
  · subst heq; unfold discreteLevyArea skewMat; rw [hcarry a a]
    simp only [lt_irrefl, ↓reduceIte]; ring

end
end
end Paper.Library.LimitPurged.EpochPartitionLevyArea
