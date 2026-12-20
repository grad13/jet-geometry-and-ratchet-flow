module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.JetGeometry.PitchforkNormalForm
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch03_SingularFiltration.PitchforkNormalForm — Quadratic-Jet Pitchfork GD Theorem

Proves `pitchfork_normal_form_gd` of Chapter 3 for the end-to-end discrete
gradient-descent dynamics on the quadratic-jet normal form `Φ(r) = Φ₀ + (1 / 2) r² q`.
-/

namespace Paper.Chapters.Ch03_SingularFiltration.PitchforkNormalForm

open Paper.Library.JetGeometry.PitchforkNormalForm

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 2.2b (End-to-End Pitchfork GD on the Quadratic-Jet Normal Form)**:
For `η > 0`, `μ_B > 0`, `r_star > 0` with `η * μ_B ≤ 1 / 2`, along
`r (t + 1) = pitchforkStep η μ_B r_star (r t)`:
1. **Non-overshoot monotonic invariance**: if `0 < r 0 ≤ r_star`, then `0 < r t`,
   `r t ≤ r (t + 1)`, and `r t ≤ r_star` for all `t : ℕ`.
2. **Phase I Part B escape rate**: whenever `0 < r t ≤ r_esc < r_star`,
   `(1 + η * μ_B * (1 - r_esc ^ 2 / r_star ^ 2)) * r t ≤ r (t + 1)`.
3. **Exact equilibrium and Part A curvature at `r_star`**: `pitchforkStep η μ_B r_star r_star = r_star`,
   and the loss-gradient derivative `-μ_B * (1 - 3 * r_star ^ 2 / r_star ^ 2)` equals `2 * μ_B > 0`.
4. **Sharp local linear convergence for `r 0 ≥ r_star / 2`**: if `r_star / 2 ≤ r 0 ≤ r_star`, then
   `|r t - r_star| ≤ (1 - (3 / 4) * η * μ_B) ^ t * |r 0 - r_star|` for all `t : ℕ`. -/
theorem pitchfork_normal_form_gd
    {η μ_B r_star : ℝ} (hη : 0 < η) (hμ : 0 < μ_B) (hrs : 0 < r_star)
    (hstep : η * μ_B ≤ 1 / 2) :
    (∀ (r : ℕ → ℝ), (∀ t, r (t + 1) = pitchforkStep η μ_B r_star (r t)) →
      0 < r 0 → r 0 ≤ r_star →
      ∀ t, 0 < r t ∧ r t ≤ r (t + 1) ∧ r t ≤ r_star) ∧
    (∀ (r_esc r : ℝ), 0 < r → r ≤ r_esc → r_esc < r_star →
      (1 + η * μ_B * (1 - r_esc ^ 2 / r_star ^ 2)) * r ≤ pitchforkStep η μ_B r_star r) ∧
    (pitchforkStep η μ_B r_star r_star = r_star ∧
      -μ_B * (1 - 3 * r_star ^ 2 / r_star ^ 2) = 2 * μ_B) ∧
    (∀ (r : ℕ → ℝ), (∀ t, r (t + 1) = pitchforkStep η μ_B r_star (r t)) →
      r_star / 2 ≤ r 0 → r 0 ≤ r_star →
      ∀ t, |r t - r_star| ≤ (1 - (3 / 4) * η * μ_B) ^ t * |r 0 - r_star|) := by
  have hrs2 : 0 < r_star ^ 2 := sq_pos_of_pos hrs
  have hημ : 0 < η * μ_B := mul_pos hη hμ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hrec hr0 hrle
    have hpair : ∀ t, 0 < r t ∧ r t ≤ r_star := by
      intro t
      induction t with
      | zero => exact ⟨hr0, hrle⟩
      | succ k ih =>
        rw [hrec k]
        have hst := pitchforkStep_invariant hη hμ hrs hstep ih.1 ih.2
        exact ⟨hst.1, hst.2.2⟩
    intro t
    have ht := hpair t
    exact ⟨ht.1, by rw [hrec t]; exact (pitchforkStep_invariant hη hμ hrs hstep ht.1 ht.2).2.1, ht.2⟩
  · intro r_esc r hr hre _hlt
    unfold pitchforkStep
    have hsq : r ^ 2 ≤ r_esc ^ 2 := by nlinarith
    have hdiv : r ^ 2 / r_star ^ 2 ≤ r_esc ^ 2 / r_star ^ 2 :=
      div_le_div_of_nonneg_right hsq hrs2.le
    have hcoeff : 0 ≤ η * μ_B * r := mul_nonneg hημ.le hr.le
    nlinarith
  · constructor
    · unfold pitchforkStep
      rw [div_self hrs2.ne', sub_self, mul_zero, add_zero]
    · have : 3 * r_star ^ 2 / r_star ^ 2 = 3 := by field_simp [hrs2.ne']
      rw [this]; ring
  · intro r hrec hlo hrle
    have hbounds : ∀ t, r_star / 2 ≤ r t ∧ r t ≤ r_star := by
      intro t
      induction t with
      | zero => exact ⟨hlo, hrle⟩
      | succ k ih =>
        rw [hrec k]
        have hpos_k : 0 < r k := by linarith
        have hst := pitchforkStep_invariant hη hμ hrs hstep hpos_k ih.2
        exact ⟨le_trans ih.1 hst.2.1, hst.2.2⟩
    have hgap : ∀ t, r_star - r t ≤ (1 - (3 / 4) * η * μ_B) ^ t * (r_star - r 0) := by
      intro t
      induction t with
      | zero => simp
      | succ k ih =>
        rw [hrec k, pow_succ']
        have hk := hbounds k
        have hc_nonneg : 0 ≤ 1 - (3 / 4) * η * μ_B := by linarith
        calc
          r_star - pitchforkStep η μ_B r_star (r k)
              ≤ (1 - (3 / 4) * η * μ_B) * (r_star - r k) :=
                pitchforkStep_local_contraction hη hμ hrs hk.1 hk.2
          _ ≤ (1 - (3 / 4) * η * μ_B) * ((1 - (3 / 4) * η * μ_B) ^ k * (r_star - r 0)) :=
                mul_le_mul_of_nonneg_left ih hc_nonneg
          _ = (1 - (3 / 4) * η * μ_B) * (1 - (3 / 4) * η * μ_B) ^ k * (r_star - r 0) := by ring
    intro t
    have ht_le : r t ≤ r_star := (hbounds t).2
    rw [abs_of_nonpos (sub_nonpos.mpr ht_le), abs_of_nonpos (sub_nonpos.mpr hrle)]
    simpa [neg_sub] using hgap t

end
end
end Paper.Chapters.Ch03_SingularFiltration.PitchforkNormalForm
