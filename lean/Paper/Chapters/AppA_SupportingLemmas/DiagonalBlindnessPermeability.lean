module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_HingePrimitives
public import Paper.Library.HarmonicLaplacian.Uncertainty.RedundantEnergyCore
public import Paper.Library.CoherentFitting.SpectralAndHinges.HingePoincare
public import Paper.Library.HarmonicLaplacian.Uncertainty.RedundantEnergyCore
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# `Paper.Chapters.AppA_SupportingLemmas.DiagonalBlindnessPermeability`

Appendix A Supporting Lemmas (`\label{thm:hinge-blindness}`, `\label{thm:hinge-permeability-ratio}`):
Constructive `JM_3` Full-Parameter Diagonal-Blindness Witness and Permeability Cascade & Ratio.
-/

namespace Paper.Chapters.AppA_SupportingLemmas.DiagonalBlindnessPermeability

open scoped BigOperators
open Paper.Definition.ModelAxioms.M1_HingePrimitives
open Paper.Library.HarmonicLaplacian.Uncertainty.RedundantEnergyCore
open Paper.Library.CoherentFitting.SpectralAndHinges.HingePoincare
open Paper.Library.HarmonicLaplacian.Uncertainty.RedundantEnergyCore

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 5.1 (Full-Parameter Diagonal Blindness & Gauge-Invariant Joint Schur Instability)**:
1. Full 3-layer trainable `ℓ₁`-tent diagonal blindness (`d ≥ 2`), Fisher–Rao bound, and
   AM–GM 3-layer Dinh-rescaling lower bound (`‖M‖_F² ≥ 2 d α (ℓ'')² / r²`).
2. Exact residual-driven Joint-Hessian Schur complement `Q(t_opt) = (1 - (1 + ℓ'/α)²) (c_s² / r²)`. -/
theorem diagonal_blindness_and_joint_schur
    (d : ℕ) (r l'' l' c_s : ℝ) (x x0 : Fin d → ℝ)
    (_hd : 2 ≤ d) (hr_pos : 0 < r) (hl''_pos : 0 < l'')
    (hx_pos : 0 < ∑ j : Fin d, |x j - x0 j|)
    (hx_lt : ∑ j : Fin d, |x j - x0 j| < r)
    (hcs_ne : c_s ≠ 0) :
    let l1 := ∑ j : Fin d, |x j - x0 j|
    let α := 1 - l1 / r
    let trG := l'' * (α ^ 2 + 1 + ∑ j : Fin d, ((x j - x0 j) / r) ^ 2 +
      (d : ℝ) + (d : ℝ) * ∑ j : Fin d, (x j) ^ 2)
    let hessPhiSq := 2 + 2 * ∑ j : Fin d, ((x j - x0 j) / r) ^ 2 +
      4 * (d : ℝ) * (1 + ∑ j : Fin d, (x j) ^ 2)
    let fisherRao := l'' * (3 * α - 1) ^ 2
    let Q_joint : ℝ → ℝ := fun t =>
      t ^ 2 * α ^ 2 + 2 * t * (-(α + l') * c_s / r) + c_s ^ 2 / r ^ 2
    let t_opt : ℝ := (α + l') * c_s / (r * α ^ 2)
    ((0 < α ∧ α < 1) ∧
      trG ≤ l'' * (3 + (d : ℝ) * (1 + ∑ j : Fin d, (x j) ^ 2)) ∧
      hessPhiSq ≤ 4 + 4 * (d : ℝ) * (1 + ∑ j : Fin d, (x j) ^ 2) ∧
      fisherRao ≤ 4 * l'' ∧
      (d : ℝ) * l'' ^ 2 / r ^ 2 = ∑ _j : Fin d, (l'' / r) ^ 2 ∧
      (∀ κ : ℝ, 0 < κ → 2 * (d : ℝ) * α * l'' ^ 2 / r ^ 2 ≤
        l'' ^ 2 * ((α / κ) ^ 2 + κ ^ 2) * ((d : ℝ) / r ^ 2))) ∧
    (Q_joint t_opt = (1 - (1 + l' / α) ^ 2) * (c_s ^ 2 / r ^ 2) ∧
      (l' = 0 → Q_joint t_opt = 0) ∧
      (0 < l' → Q_joint t_opt < 0) ∧
      (l' = α → Q_joint t_opt = -3 * c_s ^ 2 / r ^ 2 ∧ Q_joint t_opt < 0)) := by
  intro l1 α trG hessPhiSq fisherRao Q_joint t_opt
  have hl1_div_pos : 0 < l1 / r := div_pos hx_pos hr_pos
  have hl1_div_lt : l1 / r < 1 := (div_lt_one hr_pos).mpr hx_lt
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_lt : α < 1 := by dsimp [α]; linarith
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hcs_sq_pos : 0 < c_s ^ 2 / r ^ 2 := div_pos (sq_pos_of_ne_zero hcs_ne) (sq_pos_of_pos hr_pos)
  have hsum_sq_le : ∑ j : Fin d, ((x j - x0 j) / r) ^ 2 ≤ 1 :=
    l1_tent_sum_sq_le_one x x0 hr_pos hx_lt
  have htr_le : trG ≤ l'' * (3 + (d : ℝ) * (1 + ∑ j : Fin d, (x j) ^ 2)) := by
    have hα_sq : α ^ 2 ≤ 1 := by nlinarith
    have hinner : α ^ 2 + 1 + ∑ j : Fin d, ((x j - x0 j) / r) ^ 2 +
        (d : ℝ) + (d : ℝ) * ∑ j : Fin d, (x j) ^ 2 ≤
        3 + (d : ℝ) * (1 + ∑ j : Fin d, (x j) ^ 2) := by linarith
    exact mul_le_mul_of_nonneg_left hinner (le_of_lt hl''_pos)
  have hhess_le : hessPhiSq ≤ 4 + 4 * (d : ℝ) * (1 + ∑ j : Fin d, (x j) ^ 2) := by
    dsimp [hessPhiSq]; linarith
  have hfr_le : fisherRao ≤ 4 * l'' := by
    dsimp [fisherRao]
    have hsq : (3 * α - 1) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have hM_eq : (d : ℝ) * l'' ^ 2 / r ^ 2 = ∑ _j : Fin d, (l'' / r) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
    ring
  have hAMGM : ∀ κ : ℝ, 0 < κ → 2 * (d : ℝ) * α * l'' ^ 2 / r ^ 2 ≤
      l'' ^ 2 * ((α / κ) ^ 2 + κ ^ 2) * ((d : ℝ) / r ^ 2) := by
    intro κ hκ
    have hsq : 2 * α ≤ (α / κ) ^ 2 + κ ^ 2 := dinh_rescaling_amgm_bound hκ
    have hfac : 0 ≤ l'' ^ 2 * ((d : ℝ) / r ^ 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsq hfac
    linarith [show 2 * (d : ℝ) * α * l'' ^ 2 / r ^ 2 = 2 * α * (l'' ^ 2 * ((d : ℝ) / r ^ 2)) by ring,
      show l'' ^ 2 * ((α / κ) ^ 2 + κ ^ 2) * ((d : ℝ) / r ^ 2) =
        ((α / κ) ^ 2 + κ ^ 2) * (l'' ^ 2 * ((d : ℝ) / r ^ 2)) by ring]
  have hQ_eq : Q_joint t_opt = (1 - (1 + l' / α) ^ 2) * (c_s ^ 2 / r ^ 2) :=
    joint_schur_quad_min hα_ne hr_ne
  refine ⟨⟨⟨hα_pos, hα_lt⟩, htr_le, hhess_le, hfr_le, hM_eq, hAMGM⟩, hQ_eq, ?_, ?_, ?_⟩
  · intro hl0
    rw [hQ_eq, hl0]; ring
  · intro hl'pos
    rw [hQ_eq]
    have hfrac : 0 < l' / α := div_pos hl'pos hα_pos
    have hneg : 1 - (1 + l' / α) ^ 2 < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos hneg hcs_sq_pos
  · intro hl'eq
    rw [hQ_eq, hl'eq, div_self hα_ne]
    constructor
    · ring
    · linarith


/-- **Theorem 15.2 (Bottom-Up Partial Alignment & Permeability Cascade)**:
1. *Exact permeability formula*: for `1 ≤ k` and `blockNet V ≠ 0`,
   `layerPermeability V = (1 + (k : ℝ) * excessTension V)⁻¹`, and `layerPermeability V = 1 ↔ redundantEnergy V = 0`.
2. *Strict monotone opening under aligned-fiber dilution*: if `V' j := V j - η • g_v` satisfies
   `0 < ‖blockNet V‖ < ‖blockNet V'‖` and `0 < redundantEnergy V`, then `layerPermeability V < layerPermeability V'`.
3. *Partial-alignment domino*: if `p_j ≥ p_* > 0` and `0 < α_j ≤ α_max` for all `j : Fin L`,
   then `(∏ j, p_j) / (∏ j, α_j) ≥ (p_* / α_max) ^ L > 0`. -/
theorem bottom_up_permeability_cascade :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        {k : ℕ} (_hk : 1 ≤ k) (V : Fin k → E) (_hv : blockNet V ≠ 0),
        layerPermeability V = (1 + (k : ℝ) * excessTension V)⁻¹ ∧
        (layerPermeability V = 1 ↔ redundantEnergy V = 0)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        {k : ℕ} (_hk : 1 ≤ k) (V : Fin k → E) (η : ℝ) (g_v : E),
        let V' : Fin k → E := fun j => V j - η • g_v
        0 < ‖blockNet V‖ → ‖blockNet V‖ < ‖blockNet V'‖ → 0 < redundantEnergy V →
        layerPermeability V < layerPermeability V') ∧
    (∀ {L : ℕ} (p α : Fin L → ℝ) {p_star α_max : ℝ},
        0 < p_star → 0 < α_max →
        (∀ j, p_star ≤ p j) → (∀ j, 0 < α j ∧ α j ≤ α_max) →
        0 < (p_star / α_max) ^ L ∧
        (p_star / α_max) ^ L ≤ (∏ j : Fin L, p j) / (∏ j : Fin L, α j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ k hk V hv
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnv : 0 < ‖blockNet V‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hD_nn : 0 ≤ redundantEnergy V := redundantEnergy_nonneg V
    have hden_pos : 0 < ‖blockNet V‖ ^ 2 / (k : ℝ) + redundantEnergy V := by positivity
    have hform : layerPermeability V = (1 + (k : ℝ) * excessTension V)⁻¹ := by
      dsimp [layerPermeability, excessTension]
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hnv0 : ‖blockNet V‖ ^ 2 ≠ 0 := ne_of_gt hnv
      have h1 : 1 + (k : ℝ) * (redundantEnergy V / ‖blockNet V‖ ^ 2) ≠ 0 := by positivity
      field_simp
    refine ⟨hform, ?_⟩
    constructor
    · intro h1
      dsimp [layerPermeability] at h1
      rw [div_eq_one_iff_eq (ne_of_gt hden_pos)] at h1
      linarith
    · intro h0
      dsimp [layerPermeability]
      rw [h0, add_zero, div_self (ne_of_gt (div_pos hnv hk_pos))]
  · intro E _ _ k hk V η g_v V' hv_pos hv_lt hD_pos
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hD_eq : redundantEnergy V' = redundantEnergy V := redundantEnergy_fiber_invariant hk V η g_v
    have hnv : 0 < ‖blockNet V‖ ^ 2 := sq_pos_of_pos hv_pos
    have hnv' : ‖blockNet V‖ ^ 2 < ‖blockNet V'‖ ^ 2 := by nlinarith
    have hv_ne : blockNet V ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hv_pos)
    have hv'_ne : blockNet V' ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans hv_pos hv_lt))
    have hτ_lt : excessTension V' < excessTension V := by
      dsimp [excessTension]
      rw [hD_eq]
      exact div_lt_div_of_pos_left hD_pos hnv hnv'
    have hf1 := redundantEnergy_nonneg V
    have hf2 := redundantEnergy_nonneg V'
    have hpos1 : 0 < 1 + (k : ℝ) * excessTension V := by
      dsimp [excessTension]; positivity
    have hpos2 : 0 < 1 + (k : ℝ) * excessTension V' := by
      dsimp [excessTension]; positivity
    have hform1 : layerPermeability V = (1 + (k : ℝ) * excessTension V)⁻¹ := by
      dsimp [layerPermeability, excessTension]
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hnv0 : ‖blockNet V‖ ^ 2 ≠ 0 := ne_of_gt hnv
      field_simp
    have hform2 : layerPermeability V' = (1 + (k : ℝ) * excessTension V')⁻¹ := by
      dsimp [layerPermeability, excessTension]
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      have hnv0' : ‖blockNet V'‖ ^ 2 ≠ 0 := ne_of_gt (lt_trans hnv hnv')
      field_simp
    rw [hform1, hform2]
    exact inv_strictAnti₀ hpos2 (by nlinarith)
  · intro L p α p_star α_max hp_pos hα_pos hp hα
    have hbase_pos : 0 < p_star / α_max := div_pos hp_pos hα_pos
    refine ⟨pow_pos hbase_pos L, ?_⟩
    have h_eq : (p_star / α_max) ^ L = ∏ _j : Fin L, (p_star / α_max) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h_div : (∏ j : Fin L, p j) / (∏ j : Fin L, α j) = ∏ j : Fin L, (p j / α j) := by
      rw [Finset.prod_div_distrib]
    rw [h_eq, h_div]
    have hgen : ∀ s : Finset (Fin L),
        ∏ _j ∈ s, (p_star / α_max) ≤ ∏ j ∈ s, (p j / α j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hstep_a : p_star / α_max ≤ p a / α a := by
          have hαa_pos : 0 < α a := (hα a).1
          calc p_star / α_max
              ≤ p_star / α a := div_le_div_of_nonneg_left (le_of_lt hp_pos) hαa_pos (hα a).2
            _ ≤ p a / α a := div_le_div_of_nonneg_right (hp a) (le_of_lt hαa_pos)
        exact mul_le_mul hstep_a ih (Finset.prod_nonneg fun _ _ => le_of_lt hbase_pos)
          (le_trans (le_of_lt hbase_pos) hstep_a)
    exact hgen Finset.univ

/-- **Theorem 15.3 (Trunk-Cancelling Sensitivity Ratio Law)**:
For input-layer backpropagated sensitivities `δ₀ : Fin n → E` on a valley (`1 ≤ n`) with
valley mean `δ̄₀ := empMean δ₀ ≠ 0` and fluctuation `δ̃₀ s := δ₀ s - δ̄₀`:
1. *Pointwise ratio bound*: for any `s : Fin n`,
   `‖δ₀ s‖² / ‖δ̄₀‖² ≤ (1 + ‖δ̃₀ s‖ / ‖δ̄₀‖)²`.
2. *Exact trunk-amplification cancellation*: for any grown trunk factor `Γ > 0`,
   `‖Γ • δ₀ s‖² / ‖Γ • δ̄₀‖² = ‖δ₀ s‖² / ‖δ̄₀‖²`.
3. *Exact valley-averaged Pythagorean ratio*:
   `((n : ℝ)⁻¹ * ∑ s, ‖δ₀ s‖²) / ‖δ̄₀‖² = 1 + empVar δ₀ / ‖δ̄₀‖²`. -/
theorem trunk_cancelling_sensitivity_ratio
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n) (δ₀ : Fin n → E) (hmean : empMean δ₀ ≠ 0) :
    (∀ s : Fin n,
      ‖δ₀ s‖ ^ 2 / ‖empMean δ₀‖ ^ 2 ≤ (1 + ‖δ₀ s - empMean δ₀‖ / ‖empMean δ₀‖) ^ 2) ∧
    (∀ (s : Fin n) {Γ : ℝ}, 0 < Γ →
      ‖Γ • δ₀ s‖ ^ 2 / ‖Γ • empMean δ₀‖ ^ 2 = ‖δ₀ s‖ ^ 2 / ‖empMean δ₀‖ ^ 2) ∧
    (((n : ℝ)⁻¹ * ∑ s : Fin n, ‖δ₀ s‖ ^ 2) / ‖empMean δ₀‖ ^ 2 =
      1 + empVar δ₀ / ‖empMean δ₀‖ ^ 2) := by
  have hm_pos : 0 < ‖empMean δ₀‖ := norm_pos_iff.mpr hmean
  have hm_sq : 0 < ‖empMean δ₀‖ ^ 2 := sq_pos_of_pos hm_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have htri : ‖δ₀ s‖ ≤ ‖empMean δ₀‖ + ‖δ₀ s - empMean δ₀‖ := by
      have h1 := norm_add_le (empMean δ₀) (δ₀ s - empMean δ₀)
      rwa [add_sub_cancel] at h1
    have hdiv : ‖δ₀ s‖ / ‖empMean δ₀‖ ≤ 1 + ‖δ₀ s - empMean δ₀‖ / ‖empMean δ₀‖ := by
      calc ‖δ₀ s‖ / ‖empMean δ₀‖
          ≤ (‖empMean δ₀‖ + ‖δ₀ s - empMean δ₀‖) / ‖empMean δ₀‖ :=
            div_le_div_of_nonneg_right htri (le_of_lt hm_pos)
        _ = 1 + ‖δ₀ s - empMean δ₀‖ / ‖empMean δ₀‖ := by
            rw [add_div, div_self (ne_of_gt hm_pos)]
    have hnn : 0 ≤ ‖δ₀ s‖ / ‖empMean δ₀‖ := by positivity
    rw [← div_pow]
    nlinarith
  · intro s Γ hΓ
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hΓ, mul_pow, mul_pow]
    have hΓ2 : Γ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hΓ)
    field_simp
  · have hsum_zero : ∑ s : Fin n, (δ₀ s - empMean δ₀) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [empMean, smul_smul, one_div, mul_inv_cancel₀ hn0, one_smul, sub_self]
    have hpyth : (n : ℝ)⁻¹ * ∑ s : Fin n, ‖δ₀ s‖ ^ 2 = ‖empMean δ₀‖ ^ 2 + empVar δ₀ := by
      have h1 : ∀ s : Fin n,
          ‖δ₀ s‖ ^ 2 = ‖δ₀ s - empMean δ₀‖ ^ 2 +
            2 * inner ℝ (δ₀ s - empMean δ₀) (empMean δ₀) + ‖empMean δ₀‖ ^ 2 := by
        intro s
        have hd : δ₀ s = (δ₀ s - empMean δ₀) + empMean δ₀ := (sub_add_cancel _ _).symm
        conv_lhs => rw [hd]
        rw [norm_add_sq_real]
      simp_rw [h1, Finset.sum_add_distrib]
      have hcross : ∑ s : Fin n, 2 * inner ℝ (δ₀ s - empMean δ₀) (empMean δ₀) = 0 := by
        rw [← Finset.mul_sum, ← sum_inner, hsum_zero, inner_zero_left, mul_zero]
      have hconst : ∑ _s : Fin n, ‖empMean δ₀‖ ^ 2 = (n : ℝ) * ‖empMean δ₀‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hcross, add_zero, hconst, mul_add]
      dsimp [empVar]
      have hcancel : (n : ℝ)⁻¹ * ((n : ℝ) * ‖empMean δ₀‖ ^ 2) = ‖empMean δ₀‖ ^ 2 := by
        field_simp
      rw [hcancel, add_comm, one_div]
    rw [hpyth, add_div, div_self (ne_of_gt hm_sq)]



end
end
end Paper.Chapters.AppA_SupportingLemmas.DiagonalBlindnessPermeability
