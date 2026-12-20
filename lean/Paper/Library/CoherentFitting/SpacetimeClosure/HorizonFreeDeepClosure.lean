module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.GaussNewtonHarmonicDecay

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure` — Pure `(M2)` Non-Gronwall Multilayer Closure

Pure-Mathlib (`v4.35.0`), limit-purged (limit-purged, `0 sorry`) formalization strictly above the Axiom
`(M2)` jet-wavelet abstraction barrier (zero concrete activation formulas, zero `η T` horizon
parameterization, zero smuggled dissipation cap):
1. `gauss_newton_contraction_le_self` & `coupled_gn_residual_step_and_product`,
2. `ce_harmonic_residual_telescoping_log_bound`, `ce_polynomial_goal_amplification_bound`, &
   `ce_polynomial_goal_perturbation_closure` (`(T, η)`-free polynomial `(L_0 / ε_goal)^(...)` bound),
3. `subset_energy_l2_contrast_outlier_pairing_bound` & `subset_energy_markov_outlier_pairing_bound`
   (all-neuron `ℓ_∞`-free subset-energy outlier pairing suppression without 1-jet tail decay).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
open Paper.Library.Common.LinearAlgebra
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity
noncomputable section
set_option autoImplicit false

/-! ## Section 3 — Subset-Energy Markov Outlier Pairing (All-Neuron `ℓ_∞`-Free, Zero 1-Jet Tail Decay) -/

private lemma outlier_card_le_markov {m : ℕ} (z : Fin m → ℝ) {Z_0 E_l2 : ℝ}
    (hZ0 : 0 < Z_0) (hEnergy : ∑ j : Fin m, (z j) ^ 2 ≤ E_l2) :
    ((Finset.univ.filter (fun j : Fin m => Z_0 ≤ |z j|)).card : ℝ) ≤ E_l2 / Z_0 ^ 2 := by
  let S : Finset (Fin m) := Finset.univ.filter (fun j => Z_0 ≤ |z j|)
  rw [le_div_iff₀ (sq_pos_of_pos hZ0)]
  have h1 : (S.card : ℝ) * Z_0 ^ 2 ≤ ∑ j ∈ S, (z j) ^ 2 := by
    calc (S.card : ℝ) * Z_0 ^ 2
        = ∑ _j ∈ S, Z_0 ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, (z j) ^ 2 := Finset.sum_le_sum fun j hj =>
            (pow_le_pow_left₀ hZ0.le (Finset.mem_filter.mp hj).2 2).trans_eq (sq_abs _)
  exact (h1.trans (Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg (z j))).trans hEnergy

private lemma kernel_subset_pairing_entry_eq {m r : ℕ} (w : ℝ → ℝ)
    (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin r) :
    (((kernelDual w V z)ᵀ * subsetProj S * C) a b) =
      ∑ j ∈ S, V j a * (w (z j) * C j b) := by
  have hSC : ∀ j : Fin m, (subsetProj S * C) j b = if j ∈ S then C j b else 0 := fun j => by
    simp [subsetProj, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Matrix.mul_assoc]
  simp only [kernelDual, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hSC]
  refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hj]).symm.trans ?_
  exact Finset.sum_congr rfl fun j hj => by simp only [hj, ↓reduceIte]; ring

private theorem subset_energy_l2_contrast_outlier_pairing_bound_aux {m r : ℕ}
    (w : ℝ → ℝ) (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) (S_out : Finset (Fin m))
    {L_σ B_C ε_S : ℝ}
    (hw_bdd : ∀ u : ℝ, |w u| ≤ L_σ)
    (hC_l2 : ∀ b : Fin r, ∑ j : Fin m, (C j b) ^ 2 ≤ B_C ^ 2)
    (hSub : ∑ j ∈ S_out, ∑ a : Fin r, (V j a) ^ 2 ≤ ε_S * frobSq V) :
    let F_out : Matrix (Fin r) (Fin r) ℝ := (kernelDual w V z)ᵀ * subsetProj S_out * C
    frobSq F_out ≤ (r : ℝ) * L_σ ^ 2 * B_C ^ 2 * ε_S * frobSq V := by
  intro F_out
  have hW_col : ∀ b : Fin r, ∑ j ∈ S_out, (w (z j) * C j b) ^ 2 ≤ L_σ ^ 2 * B_C ^ 2 := by
    intro b
    have h1 : ∑ j ∈ S_out, (w (z j) * C j b) ^ 2 ≤ L_σ ^ 2 * ∑ j ∈ S_out, (C j b) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_pow, ← sq_abs (w (z j))]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hw_bdd (z j)) 2) (sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg (C j b)).trans (hC_l2 b))
      (sq_nonneg L_σ))
  have hV_sub : ∑ a : Fin r, ∑ j ∈ S_out, (V j a) ^ 2 ≤ ε_S * frobSq V := by
    rw [Finset.sum_comm]; exact hSub
  unfold frobSq
  have ha_le : ∀ a : Fin r, ∑ b : Fin r, (F_out a b) ^ 2 ≤
      ((r : ℝ) * L_σ ^ 2 * B_C ^ 2) * ∑ j ∈ S_out, (V j a) ^ 2 := by
    intro a
    calc ∑ b : Fin r, (F_out a b) ^ 2
        ≤ ∑ _b : Fin r, ((∑ j ∈ S_out, (V j a) ^ 2) * (L_σ ^ 2 * B_C ^ 2)) := by
            refine Finset.sum_le_sum fun b _ => ?_
            dsimp [F_out]; rw [kernel_subset_pairing_entry_eq]
            exact (Finset.sum_mul_sq_le_sq_mul_sq S_out _ _).trans
              (mul_le_mul_of_nonneg_left (hW_col b) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = ((r : ℝ) * L_σ ^ 2 * B_C ^ 2) * ∑ j ∈ S_out, (V j a) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc ∑ a : Fin r, ∑ b : Fin r, (F_out a b) ^ 2
      ≤ ∑ a : Fin r, ((r : ℝ) * L_σ ^ 2 * B_C ^ 2) * ∑ j ∈ S_out, (V j a) ^ 2 :=
          Finset.sum_le_sum fun a _ => ha_le a
    _ = ((r : ℝ) * L_σ ^ 2 * B_C ^ 2) * ∑ a : Fin r, ∑ j ∈ S_out, (V j a) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ ((r : ℝ) * L_σ ^ 2 * B_C ^ 2) * (ε_S * frobSq V) :=
          mul_le_mul_of_nonneg_left hV_sub (by positivity)
    _ = (r : ℝ) * L_σ ^ 2 * B_C ^ 2 * ε_S * frobSq V := by ring

/-- **Theorem 3A (Subset-Energy Outlier Pairing on `OrderKJetMotherWavelet` — Direct Subset Form)**:
For every `W : OrderKJetMotherWavelet` (automatically `|symSecant W.σ W.h u| ≤ W.L_σ`, zero 1-jet tail
decay assumed!), column-`ℓ_2` contrast `∑_j C_{j,b}² ≤ B_C²`, and pure subset-energy control
`∑_{j ∈ S_out} ∑_a V_{j,a}² ≤ ε_S * frobSq V` on an outlier set `S_out` (with zero all-neuron `ℓ_∞`
row cap!), outlier pairing satisfies `‖F_out‖_F² ≤ r L_σ² B_C² ε_S ‖V‖_F²`. -/
theorem subset_energy_l2_contrast_outlier_pairing_bound (W : OrderKJetMotherWavelet)
    {m r : ℕ} (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) (S_out : Finset (Fin m))
    {B_C ε_S : ℝ}
    (hC_l2 : ∀ b : Fin r, ∑ j : Fin m, (C j b) ^ 2 ≤ B_C ^ 2)
    (hSub : ∑ j ∈ S_out, ∑ a : Fin r, (V j a) ^ 2 ≤ ε_S * frobSq V) :
    let F_out : Matrix (Fin r) (Fin r) ℝ :=
      (kernelDual (symSecant W.σ W.h) V z)ᵀ * subsetProj S_out * C
    frobSq F_out ≤ (r : ℝ) * W.L_σ ^ 2 * B_C ^ 2 * ε_S * frobSq V :=
  subset_energy_l2_contrast_outlier_pairing_bound_aux (symSecant W.σ W.h) V C z S_out
    (fun u => abs_le.mpr ⟨by linarith [(W.symSecant_regularity u u).1.1, W.hL_pos],
      (W.symSecant_regularity u u).1.2⟩) hC_l2 hSub

/-- **Theorem 3B (Subset-Energy Markov Outlier Pairing on `OrderKJetMotherWavelet`)**:
Chains the `ℓ_2`-Markov outlier cardinality ceiling `|S| ≤ E_l2 / Z_0² ≤ α_out * m` with uniform
subset-energy control over all subsets `|S| ≤ α_out * m` (requiring zero all-neuron `ℓ_∞` row cap
and zero 1-jet tail decay). -/
theorem subset_energy_markov_outlier_pairing_bound (W : OrderKJetMotherWavelet)
    {m r : ℕ} (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ)
    {Z_0 E_l2 B_C α_out ε_S : ℝ}
    (hZ0 : 0 < Z_0)
    (hEnergy : ∑ j : Fin m, (z j) ^ 2 ≤ E_l2)
    (hAlpha : E_l2 / Z_0 ^ 2 ≤ α_out * (m : ℝ))
    (hC_l2 : ∀ b : Fin r, ∑ j : Fin m, (C j b) ^ 2 ≤ B_C ^ 2)
    (hSubAll : ∀ S : Finset (Fin m), (S.card : ℝ) ≤ α_out * (m : ℝ) →
      ∑ j ∈ S, ∑ a : Fin r, (V j a) ^ 2 ≤ ε_S * frobSq V) :
    let S : Finset (Fin m) := Finset.univ.filter (fun j => Z_0 ≤ |z j|)
    let F_out : Matrix (Fin r) (Fin r) ℝ := (kernelDual (symSecant W.σ W.h) V z)ᵀ * subsetProj S * C
    (S.card : ℝ) ≤ E_l2 / Z_0 ^ 2 ∧
    (S.card : ℝ) ≤ α_out * (m : ℝ) ∧
    frobSq F_out ≤ (r : ℝ) * W.L_σ ^ 2 * B_C ^ 2 * ε_S * frobSq V := by
  intro S F_out
  have hS_card : (S.card : ℝ) ≤ E_l2 / Z_0 ^ 2 := outlier_card_le_markov z hZ0 hEnergy
  have hS_alpha : (S.card : ℝ) ≤ α_out * (m : ℝ) := hS_card.trans hAlpha
  exact ⟨hS_card, hS_alpha,
    subset_energy_l2_contrast_outlier_pairing_bound W V C z S hC_l2 (hSubAll S hS_alpha)⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
