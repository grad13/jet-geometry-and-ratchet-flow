module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Tactic
public import Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerJetBundle

/-!
# `Paper.Chapters.AppA_SupportingLemmas.MultilayerJetCascade`

Appendix A Supporting Lemma (`\label{thm:hinge-jet-cascade}`):
Multilayer 2-Jet and 3-Jet Cascade Budgets.
-/

namespace Paper.Chapters.AppA_SupportingLemmas.MultilayerJetCascade

open scoped BigOperators
open Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerJetBundle

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## 2. Theorem 15.10 — Multilayer 2-Jet / 3-Jet Cascade, Laplacian Distortion & ResNet Law -/

/-- **Theorem 15.10 (Multilayer 2-Jet / 3-Jet Cascade, Laplacian Distortion & ResNet Identity Law)**:
1. **Exact Cross-Layer 3-Jet Domination**:
   `2 * J₃^{cross}(L) = J₂(L)² - ∑_V ρ_V²`, so `J₃^{cross}(L) ≤ J₂(L)² / 2`, and inside the
   jet-coherence window `J₂(L) ≤ θ`, combined nonlinear leakage obeys
   `J₂(L) + J₃^{cross}(L) ≤ θ + θ² / 2`.
2. **Data-Laplacian Distortion Split (CNN vs. MLP)**:
   A shift-equivariant CNN (`δ₁ = 0`) strictly reduces cumulative Laplacian distortion by
   `≥ L * δ_min` relative to an MLP with `δ₁_MLP(V) ≥ δ_min`.
3. **Plain MLP Ceiling & ResNet Identity-Jet `ε`-Perturbation**:
   - Plain MLP with `ρ_V ≥ ρ_min > 0` forces `(L : ℝ) ≤ θ / ρ_min`.
   - ResNet (`ρ_res(V) = ε * ρ(V)`) stays uniform in depth `L` at `ε = 1 / L`. -/
theorem multilayer_jet_cascade_and_architectures
    {L : ℕ} (ρ δ1_mlp : Fin L → ℝ) {θ ρ_min ρ_max δ_min ε : ℝ}
    (hρ_nn : ∀ V, 0 ≤ ρ V)
    (hθ_nn : 0 ≤ θ) (hJ2_le : jet2Budget ρ ≤ θ)
    (hδ1 : ∀ V, δ_min ≤ δ1_mlp V)
    (hρ_min_pos : 0 < ρ_min) (hρ_ge : ∀ V, ρ_min ≤ ρ V)
    (hρ_le : ∀ V, ρ V ≤ ρ_max) (hρ_max_nn : 0 ≤ ρ_max)
    (hL_pos : 0 < L) :
    -- (1) Exact 3-jet domination & jet-coherence window
    (2 * jet3CrossCascade ρ = (jet2Budget ρ) ^ 2 - ∑ V : Fin L, (ρ V) ^ 2 ∧
      jet3CrossCascade ρ ≤ (jet2Budget ρ) ^ 2 / 2 ∧
      jet2Budget ρ + jet3CrossCascade ρ ≤ θ + θ ^ 2 / 2) ∧
    -- (2) Data-Laplacian distortion split: CNN (δ1 = 0) vs MLP (δ1 ≥ δ_min)
    (∑ V : Fin L, ((0 : ℝ) + ρ V) + (L : ℝ) * δ_min ≤ ∑ V : Fin L, (δ1_mlp V + ρ V)) ∧
    -- (3) Plain MLP jet-coherence depth ceiling
    ((L : ℝ) * ρ_min ≤ jet2Budget ρ ∧ (L : ℝ) ≤ θ / ρ_min) ∧
    -- (4) ResNet ε-perturbation & depth-uniform O(1) scaling at ε = 1 / L
    (jet2Budget (fun V => ε * ρ V) = ε * jet2Budget ρ ∧
      jet3CrossCascade (fun V => ε * ρ V) = ε ^ 2 * jet3CrossCascade ρ ∧
      jet2Budget (fun V => ((L : ℝ)⁻¹) * ρ V) ≤ ρ_max ∧
      jet3CrossCascade (fun V => ((L : ℝ)⁻¹) * ρ V) ≤ ρ_max ^ 2 / 2) := by
  -- (1) Cross-layer 3-jet domination
  have hid := two_mul_jet3CrossCascade ρ
  have hsq_nn : 0 ≤ ∑ V : Fin L, (ρ V) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJ2_nn : 0 ≤ jet2Budget ρ := Finset.sum_nonneg fun V _ => hρ_nn V
  have hJ3_ub : jet3CrossCascade ρ ≤ (jet2Budget ρ) ^ 2 / 2 := by linarith
  have hwin : jet2Budget ρ + jet3CrossCascade ρ ≤ θ + θ ^ 2 / 2 := by
    have hsq_le : (jet2Budget ρ) ^ 2 ≤ θ ^ 2 := by nlinarith
    linarith
  -- (2) CNN vs MLP Laplacian distortion split
  have hcnn_mlp :
      ∑ V : Fin L, ((0 : ℝ) + ρ V) + (L : ℝ) * δ_min ≤ ∑ V : Fin L, (δ1_mlp V + ρ V) := by
    have hsum_δ : (L : ℝ) * δ_min ≤ ∑ V : Fin L, δ1_mlp V := by
      calc (L : ℝ) * δ_min = ∑ _V : Fin L, δ_min := by simp
        _ ≤ ∑ V : Fin L, δ1_mlp V := Finset.sum_le_sum fun V _ => hδ1 V
    simp_rw [zero_add, Finset.sum_add_distrib]
    linarith
  -- (3) Plain MLP depth ceiling
  have hmlp_lb : (L : ℝ) * ρ_min ≤ jet2Budget ρ := by
    unfold jet2Budget
    calc (L : ℝ) * ρ_min = ∑ _V : Fin L, ρ_min := by simp
      _ ≤ ∑ V : Fin L, ρ V := Finset.sum_le_sum fun V _ => hρ_ge V
  have hmlp_ceil : (L : ℝ) ≤ θ / ρ_min := by
    rw [le_div_iff₀ hρ_min_pos]
    linarith
  -- (4) ResNet ε-perturbation & depth-uniformity at ε = 1 / L
  have hres_J2 : ∀ c : ℝ, jet2Budget (fun V => c * ρ V) = c * jet2Budget ρ := by
    intro c
    unfold jet2Budget
    rw [Finset.mul_sum]
  have hres_J3 : ∀ c : ℝ, jet3CrossCascade (fun V => c * ρ V) = c ^ 2 * jet3CrossCascade ρ := by
    intro c
    unfold jet3CrossCascade
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun V _ => by ring
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hJ2_ub_L : jet2Budget ρ ≤ (L : ℝ) * ρ_max := by
    unfold jet2Budget
    calc ∑ V : Fin L, ρ V ≤ ∑ _V : Fin L, ρ_max := Finset.sum_le_sum fun V _ => hρ_le V
      _ = (L : ℝ) * ρ_max := by simp
  have hres_unif_J2 : jet2Budget (fun V => ((L : ℝ)⁻¹) * ρ V) ≤ ρ_max := by
    rw [hres_J2]
    have h1 := mul_le_mul_of_nonneg_left hJ2_ub_L (inv_nonneg.mpr hL_real_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hL_real_pos.ne', one_mul] at h1
    exact h1
  have hres_unif_J3 : jet3CrossCascade (fun V => ((L : ℝ)⁻¹) * ρ V) ≤ ρ_max ^ 2 / 2 := by
    have h3 := two_mul_jet3CrossCascade (fun V => ((L : ℝ)⁻¹) * ρ V)
    have hsq_res : 0 ≤ ∑ V : Fin L, (((L : ℝ)⁻¹) * ρ V) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hJ2_res_nn : 0 ≤ jet2Budget (fun V => ((L : ℝ)⁻¹) * ρ V) := by
      rw [hres_J2]
      exact mul_nonneg (inv_nonneg.mpr hL_real_pos.le) hJ2_nn
    have hsq_le : (jet2Budget (fun V => ((L : ℝ)⁻¹) * ρ V)) ^ 2 ≤ ρ_max ^ 2 := by
      nlinarith
    linarith
  exact ⟨⟨hid, hJ3_ub, hwin⟩, hcnn_mlp, ⟨hmlp_lb, hmlp_ceil⟩,
    ⟨hres_J2 ε, hres_J3 ε, hres_unif_J2, hres_unif_J3⟩⟩

end
end
end Paper.Chapters.AppA_SupportingLemmas.MultilayerJetCascade
