module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicLaplacian.Uncertainty.ActivationFiniteDiffBounds
public import Paper.Library.HarmonicLaplacian.Uncertainty.TensionSplitBounds
public import Paper.Chapters.Ch08_Uncertainty.LipschitzSmoothUncertainty

/-!
# `Paper.Chapters.Ch08_Uncertainty.DipoleUncertaintyWitness`

Chapter 8 concrete 2-unit antisymmetric dipole uncertainty saturation witness (`Real.tanh`
small-split `[1/4, 9/16]` and all-scale `s_i = 0` witnesses, plus `relu` witness).
-/

namespace Paper.Chapters.Ch08_Uncertainty.DipoleUncertaintyWitness

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicLaplacian.Uncertainty.ActivationFiniteDiffBounds
open Paper.Library.HarmonicLaplacian.Uncertainty.TensionSplitBounds
open Paper.Chapters.Ch08_Uncertainty.LipschitzSmoothUncertainty
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 3.4 (Antisymmetric 2-Unit Dipole Uncertainty Saturation Witness)**:
For `a = dipoleAlloc α`, `w = dipoleWeights δ`, `x = dipoleInputs`, `p = dipoleWeightsProb`,
`Y(x_i) = η_high * x_i`: (1) exact product `4 * α² * δ²` & tangent-jet equality;
(2) `Real.tanh` small-split (`0 < δ ≤ 1/2`) `[1/4, 9/16] * (η_high² / v_out²)` witness;
(3) `relu` witness with `(36 / 25) * (η_high² / v_out²)`; (4) all-scale (`δ > 0`) `s_i = 0` witness. -/
theorem dipole_uncertainty_saturation_witness :
    (∀ α δ : ℝ,
      IsCCAlloc (dipoleAlloc α) ∧ blockCentroid (dipoleWeights δ) = 0 ∧
      (ccTension (dipoleAlloc α) - 1 / 2) * ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) =
        4 * α ^ 2 * δ ^ 2 ∧
      (∀ v_out η_high : ℝ, v_out ≠ 0 → 2 * α * v_out * (tanhSlope 0 * δ) = η_high / 2 →
        (ccTension (dipoleAlloc α) - 1 / 2) *
          ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) = η_high ^ 2 / (4 * v_out ^ 2))) ∧
    (∀ η_high v_out δ : ℝ, 0 < η_high → v_out ≠ 0 → 0 < δ → δ ≤ 1 / 2 →
      let a := dipoleAlloc (η_high / (4 * v_out * Real.tanh δ))
      let w := dipoleWeights δ
      let Y : Fin 2 → ℝ := fun i => η_high * dipoleInputs i
      ∑ i : Fin 2, dipoleWeightsProb i * (Y i - coarsePredictor Real.tanh v_out w (dipoleInputs i)) ^ 2 =
        η_high ^ 2 ∧
      ∑ i : Fin 2, dipoleWeightsProb i *
          (expansionBlock Real.tanh v_out a w (dipoleInputs i) - Y i) ^ 2 = (η_high / 2) ^ 2 ∧
      (ccTension a - 1 / 2) * ((w 0) ^ 2 + (w 1) ^ 2) =
        (η_high ^ 2 / (4 * v_out ^ 2)) * (δ / Real.tanh δ) ^ 2 ∧
      η_high ^ 2 / (4 * v_out ^ 2) ≤ (ccTension a - 1 / 2) * ((w 0) ^ 2 + (w 1) ^ 2) ∧
      (ccTension a - 1 / 2) * ((w 0) ^ 2 + (w 1) ^ 2) ≤ (9 / 16 : ℝ) * (η_high ^ 2 / v_out ^ 2)) ∧
    (∀ η_high v_out : ℝ, 0 < η_high → 0 < v_out →
      let a := dipoleAlloc 1
      let w := dipoleWeights (3 * η_high / (5 * v_out))
      let Y : Fin 2 → ℝ := fun i => η_high * dipoleInputs i
      ∑ i : Fin 2, dipoleWeightsProb i * (Y i - coarsePredictor relu v_out w (dipoleInputs i)) ^ 2 =
        η_high ^ 2 ∧
      ∑ i : Fin 2, dipoleWeightsProb i *
          (expansionBlock relu v_out a w (dipoleInputs i) - Y i) ^ 2 = (η_high / 2) ^ 2 ∧
      (ccTension a - 1 / 2) * ((w 0) ^ 2 + (w 1) ^ 2) = (36 / 25) * (η_high ^ 2 / v_out ^ 2)) ∧
    (∀ η_high v_out δ : ℝ, 0 < η_high → v_out ≠ 0 → 0 < δ →
      let a := dipoleAlloc (η_high / (4 * v_out * Real.tanh δ))
      let w := dipoleWeights δ
      let Y : Fin 2 → ℝ := fun i => η_high * dipoleInputs i
      (∀ i : Fin 2, ∑ j : Fin 2,
        (Real.tanh (inner ℝ (w j) (dipoleInputs i)) -
          Real.tanh (inner ℝ (blockCentroid w) (dipoleInputs i))) = 0) ∧
      ∑ i : Fin 2, dipoleWeightsProb i * (Y i - coarsePredictor Real.tanh v_out w (dipoleInputs i)) ^ 2 =
        η_high ^ 2 ∧
      ∑ i : Fin 2, dipoleWeightsProb i *
          (expansionBlock Real.tanh v_out a w (dipoleInputs i) - Y i) ^ 2 = (η_high / 2) ^ 2 ∧
      (ccTension a - 1 / 2) * ((w 0) ^ 2 + (w 1) ^ 2) =
        (η_high ^ 2 / (4 * v_out ^ 2)) * (δ / Real.tanh δ) ^ 2 ∧
      1 / (2 : ℝ) < ccTension a ∧
      η_high ^ 2 / (4 * v_out ^ 2) ≤ (ccTension a - 1 / 2) * ((w 0) ^ 2 + (w 1) ^ 2)) := by
  have hinner_real : ∀ u v : ℝ, inner ℝ u v = u * v := fun u v => by simp [mul_comm]
  have halloc : ∀ α : ℝ, IsCCAlloc (dipoleAlloc α) := fun α => by
    unfold IsCCAlloc dipoleAlloc; rw [Fin.sum_univ_two]; simp; ring
  have hcent : ∀ δ : ℝ, blockCentroid (dipoleWeights δ) = 0 := fun δ => by
    unfold blockCentroid dipoleWeights; rw [Fin.sum_univ_two]; simp
  have hprod : ∀ α δ : ℝ,
      (ccTension (dipoleAlloc α) - 1 / 2) * ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) =
        4 * α ^ 2 * δ ^ 2 := fun α δ => by
    unfold ccTension dipoleAlloc dipoleWeights; rw [Fin.sum_univ_two]; simp; ring
  have htanh_pos_all : ∀ δ : ℝ, 0 < δ → 0 < Real.tanh δ := fun δ hδ => by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_pos (by linarith [Real.exp_lt_exp.mpr (by linarith : -δ < δ)]) (Real.cosh_pos δ)
  have htanh_sep : ∀ η_high v_out δ : ℝ,
      ∑ i : Fin 2, dipoleWeightsProb i * (η_high * dipoleInputs i -
        coarsePredictor Real.tanh v_out (dipoleWeights δ) (dipoleInputs i)) ^ 2 = η_high ^ 2 := by
    intro η_high v_out δ; unfold coarsePredictor dipoleWeightsProb dipoleInputs
    rw [hcent δ, Fin.sum_univ_two]; simp [Real.tanh_zero]; ring
  have htanh_fit : ∀ η_high v_out δ : ℝ, v_out ≠ 0 → 0 < δ →
      ∑ i : Fin 2, dipoleWeightsProb i *
        (expansionBlock Real.tanh v_out (dipoleAlloc (η_high / (4 * v_out * Real.tanh δ)))
          (dipoleWeights δ) (dipoleInputs i) - η_high * dipoleInputs i) ^ 2 = (η_high / 2) ^ 2 := by
    intro η_high v_out δ hv hδ_pos
    unfold expansionBlock dipoleAlloc dipoleWeights dipoleWeightsProb dipoleInputs
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hinner_real,
      mul_neg, mul_one, Real.tanh_neg]
    field_simp [(htanh_pos_all δ hδ_pos).ne']; ring
  have htanh_exact : ∀ η_high v_out δ : ℝ, v_out ≠ 0 → 0 < δ →
      (ccTension (dipoleAlloc (η_high / (4 * v_out * Real.tanh δ))) - 1 / 2) *
        ((dipoleWeights δ 0) ^ 2 + (dipoleWeights δ 1) ^ 2) =
        (η_high ^ 2 / (4 * v_out ^ 2)) * (δ / Real.tanh δ) ^ 2 := by
    intro η_high v_out δ hv hδ_pos
    rw [hprod _ δ]; field_simp [(htanh_pos_all δ hδ_pos).ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α δ; refine ⟨halloc α, hcent δ, hprod α δ, fun v_out η_high hv hmatch => ?_⟩
    have hslope0 : tanhSlope 0 = 1 := by simp [tanhSlope, Real.tanh_zero]
    rw [hslope0, one_mul] at hmatch; rw [hprod α δ]
    have hv_sq : v_out ^ 2 ≠ 0 := pow_ne_zero 2 hv
    field_simp; nlinarith [show (2 * α * v_out * δ) ^ 2 = (η_high / 2) ^ 2 by rw [hmatch]]
  · intro η_high v_out δ _ hv hδ_pos hδ_le; dsimp only
    have htanh_pos := htanh_pos_all δ hδ_pos
    have hlow := tanh_ge_div_one_add hδ_pos.le
    have htanh_le : Real.tanh δ ≤ δ := by
      have hlip := tanh_one_lipschitz δ 0
      rwa [Real.tanh_zero, sub_zero, sub_zero, one_mul, abs_of_pos htanh_pos, abs_of_pos hδ_pos] at hlip
    have hexact := htanh_exact η_high v_out δ hv hδ_pos
    have h1 : (1 : ℝ) ≤ (δ / Real.tanh δ) ^ 2 := by
      nlinarith [(one_le_div htanh_pos).mpr htanh_le]
    have hratio_le : δ / Real.tanh δ ≤ 3 / 2 := by
      have hmul : δ ≤ Real.tanh δ * (1 + δ) := (div_le_iff₀ (by linarith : 0 < 1 + δ)).mp hlow
      have hdiv : δ / Real.tanh δ ≤ 1 + δ := (div_le_iff₀ htanh_pos).mpr (by rwa [mul_comm] at hmul)
      linarith
    have h2 : (δ / Real.tanh δ) ^ 2 ≤ 9 / 4 := by
      have hsq := pow_le_pow_left₀ (div_nonneg hδ_pos.le htanh_pos.le) hratio_le 2
      norm_num at hsq; exact hsq
    have hbase_nn : 0 ≤ η_high ^ 2 / (4 * v_out ^ 2) := by positivity
    exact ⟨htanh_sep η_high v_out δ, htanh_fit η_high v_out δ hv hδ_pos, hexact,
      by rw [hexact]; exact le_mul_of_one_le_right hbase_nn h1,
      by rw [hexact]; exact (mul_le_mul_of_nonneg_left h2 hbase_nn).trans_eq (by ring)⟩
  · intro η_high v_out hη hv; dsimp only
    set δ : ℝ := 3 * η_high / (5 * v_out)
    have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
    refine ⟨?_, ?_, by rw [hprod 1 δ]; dsimp [δ]; field_simp; ring⟩
    · unfold coarsePredictor dipoleWeightsProb dipoleInputs
      rw [hcent δ, Fin.sum_univ_two]; simp [show relu 0 = 0 by unfold relu; simp]; ring
    · unfold expansionBlock dipoleAlloc dipoleWeights dipoleWeightsProb dipoleInputs
      rw [Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hinner_real,
        mul_neg, mul_one, neg_neg, show relu δ = δ from max_eq_left hδ_pos.le,
        show relu (-δ) = 0 from max_eq_right (by linarith)]; dsimp [δ]; field_simp; ring
  · intro η_high v_out δ hη hv hδ_pos; dsimp only
    have h_zero_sym : ∀ i : Fin 2, ∑ j : Fin 2,
        (Real.tanh (inner ℝ (dipoleWeights δ j) (dipoleInputs i)) -
          Real.tanh (inner ℝ (blockCentroid (dipoleWeights δ)) (dipoleInputs i))) = 0 := fun i => by
      rw [hcent δ, Fin.sum_univ_two]
      simp only [dipoleWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
        hinner_real, zero_mul, Real.tanh_zero, sub_zero, neg_mul, Real.tanh_neg]; ring
    have hp_nn : ∀ i : Fin 2, 0 ≤ dipoleWeightsProb i :=
      Fin.cases (by simp [dipoleWeightsProb])
        (Fin.cases (by change 0 ≤ dipoleWeightsProb 1; simp [dipoleWeightsProb]) (fun i => i.elim0))
    have h_mom : ∑ i : Fin 2, dipoleWeightsProb i * ‖dipoleInputs i‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [Fin.sum_univ_two]; simp [dipoleWeightsProb, dipoleInputs]; norm_num
    have hq_floor := zero_second_diff_excess_tension_sharp_quarter (k := 2) (N := 2)
      (by norm_num) (by norm_num : (0 : ℝ) < 1) tanh_one_lipschitz hv (halloc _) (dipoleWeights δ)
      hp_nn dipoleInputs (by norm_num : (0 : ℝ) < 1) h_mom h_zero_sym
      (fun i => η_high * dipoleInputs i) hη
      (le_of_eq (htanh_sep η_high v_out δ).symm) (le_of_eq (htanh_fit η_high v_out δ hv hδ_pos))
    exact ⟨h_zero_sym, htanh_sep η_high v_out δ, htanh_fit η_high v_out δ hv hδ_pos,
      htanh_exact η_high v_out δ hv hδ_pos, by simpa using hq_floor.1,
      by simpa [hcent δ, Fin.sum_univ_two] using hq_floor.2⟩

end
end
end Paper.Chapters.Ch08_Uncertainty.DipoleUncertaintyWitness
