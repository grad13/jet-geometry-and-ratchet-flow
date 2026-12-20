module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Tactic
public import Mathlib.Analysis.MeanInequalities
public import Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerJetBundle

/-!
# `Paper.Chapters.Ch10_RatchetSemigroup.DinhInvariantShearElevation`

Chapter 10 (`\label{thm:hinge-dinh-mv}`):
Dinh-Invariant Shear Elevation and Mean–Variance Interface Law.
-/

namespace Paper.Chapters.Ch10_RatchetSemigroup.DinhInvariantShearElevation

open scoped BigOperators
open Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerJetBundle

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## 1. Theorem 15.9 — Universal Dinh-Invariant Mean–Variance Interface Law & Joint K-Tension -/

/-- **Theorem 15.9 (Universal Dinh-Invariant Mean–Variance Law, Shear Dilution & Joint K-Tension)**:
1. **Mean–Variance Split `(A1)`**: At any hidden interface `(h, p)` with `‖h‖² > 0`,
   `‖p‖² = F²/‖h‖² + D_V`, `A_V² = ‖h‖² D_V ≥ 0`, `τ_V = 1 + tan²θ_V`, and
   `p_V = (1 + tan²θ_V)⁻¹` (when `F ≠ 0`).
2. **Dinh Gauge Invariance `(A7)`**: Under `(h, p) ↦ (λ • h, λ⁻¹ • p)` (`λ ≠ 0`),
   `F`, `A_V²`, and `τ_V` are strictly invariant.
3. **Laplacian Valley Accumulation via Shear Dilution `(A3)`**: Under a coherent shear
   `p⁺ = p + g • h`, variance/area `A_V²` is strictly invariant while the valley signal accumulates
   into the mean `F⁺ = F + g‖h‖²`, diluting `tan²θ⁺ = tan²θ · F² / (F⁺)²`.
4. **Simultaneous Joint `L`-Layer K-Tension Lower Bound `(A6)`** (zero layerwise time-scale
   separation): if `K_0, ..., K_L ≥ 0` obey `∏ k, K k = C_F * ∏ V, (1 + r V)` (`C_F ≥ 0`, `r V ≥ 0`),
   then `((∑ k, K k) / (L + 1)) ^ (L + 1) ≥ C_F * ∏ V, (1 + r V) ≥ C_F * (1 + ∑ V, r V)`. -/
theorem dinh_invariant_interface_mean_variance_law
    {m L : ℕ} (h p : Fin m → ℝ) {lam g C_F : ℝ}
    (hh : 0 < vecSqNorm h) (hF : vecDot h p ≠ 0) (hlam : lam ≠ 0)
    (hF_plus : vecDot h p + g * vecSqNorm h ≠ 0)
    (K : Fin (L + 1) → ℝ) (hK_nn : ∀ k, 0 ≤ K k)
    (r : Fin L → ℝ) (hr_nn : ∀ V, 0 ≤ r V) (hCF : 0 ≤ C_F)
    (hprod : ∏ k : Fin (L + 1), K k = C_F * ∏ V : Fin L, (1 + r V)) :
    -- (1) Mean–variance split & permeability
    (vecSqNorm p = (vecDot h p) ^ 2 / vecSqNorm h + interfaceDispersion h p ∧
      interfaceAreaSq h p = vecSqNorm h * interfaceDispersion h p ∧
      interfaceTension h p = 1 + interfaceTanSq h p ∧
      interfacePermeability h p = (1 + interfaceTanSq h p)⁻¹) ∧
    -- (2) Dinh gauge invariance
    (vecDot (fun j => lam * h j) (fun j => lam⁻¹ * p j) = vecDot h p ∧
      interfaceAreaSq (fun j => lam * h j) (fun j => lam⁻¹ * p j) = interfaceAreaSq h p ∧
      interfaceTension (fun j => lam * h j) (fun j => lam⁻¹ * p j) = interfaceTension h p) ∧
    -- (3) Coherent shear invariance of area & exact valley-mean dilution
    (let p_plus : Fin m → ℝ := fun j => p j + g * h j;
      interfaceAreaSq h p_plus = interfaceAreaSq h p ∧
      vecDot h p_plus = vecDot h p + g * vecSqNorm h ∧
      interfaceTanSq h p_plus =
        interfaceTanSq h p * ((vecDot h p) ^ 2 / (vecDot h p_plus) ^ 2)) ∧
    -- (4) Simultaneous joint K-tension lower bound (AM–GM, no time-scale separation)
    (C_F * (1 + ∑ V : Fin L, r V) ≤ C_F * ∏ V : Fin L, (1 + r V) ∧
      C_F * ∏ V : Fin L, (1 + r V) ≤ ((∑ k : Fin (L + 1), K k) / ((L + 1 : ℕ) : ℝ)) ^ (L + 1)) := by
  -- (1) Mean-variance split
  have hmv := interface_mean_variance_split h p hh
  have hF2 : (vecDot h p) ^ 2 ≠ 0 := pow_ne_zero 2 hF
  have hτ : interfaceTension h p = 1 + interfaceTanSq h p := by
    unfold interfaceTension interfaceTanSq interfaceAreaSq
    field_simp [hF2]
    ring
  have hperm : interfacePermeability h p = (1 + interfaceTanSq h p)⁻¹ := by
    rw [← hτ]
    unfold interfacePermeability interfaceTension
    rw [inv_div]
  -- (2) Dinh gauge invariance
  have hdinh_dot : vecDot (fun j => lam * h j) (fun j => lam⁻¹ * p j) = vecDot h p := by
    rw [vecDot_smul_left, vecDot_smul_right, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul]
  have hdinh_area :
      interfaceAreaSq (fun j => lam * h j) (fun j => lam⁻¹ * p j) = interfaceAreaSq h p := by
    unfold interfaceAreaSq
    rw [vecSqNorm_smul, vecSqNorm_smul, hdinh_dot]
    have hl2 : lam ^ 2 * (lam⁻¹) ^ 2 = 1 := by field_simp [hlam]
    calc lam ^ 2 * vecSqNorm h * ((lam⁻¹) ^ 2 * vecSqNorm p) - (vecDot h p) ^ 2
        = (lam ^ 2 * (lam⁻¹) ^ 2) * (vecSqNorm h * vecSqNorm p) - (vecDot h p) ^ 2 := by ring
      _ = vecSqNorm h * vecSqNorm p - (vecDot h p) ^ 2 := by rw [hl2, one_mul]
  have hdinh_tau :
      interfaceTension (fun j => lam * h j) (fun j => lam⁻¹ * p j) = interfaceTension h p := by
    unfold interfaceTension
    rw [vecSqNorm_smul, vecSqNorm_smul, hdinh_dot]
    have hl2 : lam ^ 2 * (lam⁻¹) ^ 2 = 1 := by field_simp [hlam]
    calc lam ^ 2 * vecSqNorm h * ((lam⁻¹) ^ 2 * vecSqNorm p) / (vecDot h p) ^ 2
        = (lam ^ 2 * (lam⁻¹) ^ 2) * (vecSqNorm h * vecSqNorm p) / (vecDot h p) ^ 2 := by ring
      _ = vecSqNorm h * vecSqNorm p / (vecDot h p) ^ 2 := by rw [hl2, one_mul]
  -- (3) Coherent shear dilution
  have hshear_dot : vecDot h (fun j => p j + g * h j) = vecDot h p + g * vecSqNorm h := by
    rw [vecDot_add_right, vecDot_smul_right]
    have hhh : vecDot h h = vecSqNorm h := by
      unfold vecDot vecSqNorm
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hhh]
  have hshear_area : interfaceAreaSq h (fun j => p j + g * h j) = interfaceAreaSq h p := by
    unfold interfaceAreaSq
    rw [hshear_dot, vecSqNorm_add, vecSqNorm_smul, vecDot_smul_right, vecDot_comm p h]
    ring
  have hshear_tan :
      interfaceTanSq h (fun j => p j + g * h j) =
        interfaceTanSq h p *
          ((vecDot h p) ^ 2 / (vecDot h (fun j => p j + g * h j)) ^ 2) := by
    unfold interfaceTanSq
    rw [hshear_area, hshear_dot]
    have hFp2 : (vecDot h p + g * vecSqNorm h) ^ 2 ≠ 0 := pow_ne_zero 2 hF_plus
    field_simp [hF2, hFp2]
  -- (4) Joint K-tension AM-GM lower bound
  have hprod_lb : C_F * (1 + ∑ V : Fin L, r V) ≤ C_F * ∏ V : Fin L, (1 + r V) :=
    mul_le_mul_of_nonneg_left (prod_one_add_ge_one_add_sum r hr_nn) hCF
  have hamgm :
      C_F * ∏ V : Fin L, (1 + r V) ≤
        ((∑ k : Fin (L + 1), K k) / ((L + 1 : ℕ) : ℝ)) ^ (L + 1) := by
    rw [← hprod]
    have hLpos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos L)
    have hw_sum : ∑ _k : Fin (L + 1), (((L + 1 : ℕ) : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hLpos.ne'
    have hmean := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin (L + 1) => (((L + 1 : ℕ) : ℝ)⁻¹)) K
      (fun _ _ => inv_nonneg.mpr hLpos.le) hw_sum (fun k _ => hK_nn k)
    have hprod_nn : 0 ≤ ∏ k : Fin (L + 1), K k := Finset.prod_nonneg fun k _ => hK_nn k
    have hlhs : ∏ k : Fin (L + 1), K k ^ (((L + 1 : ℕ) : ℝ)⁻¹) =
        (∏ k : Fin (L + 1), K k) ^ (((L + 1 : ℕ) : ℝ)⁻¹) := by
      rw [Real.finsetProd_rpow _ _ (fun k _ => hK_nn k)]
    have hrhs : ∑ k : Fin (L + 1), (((L + 1 : ℕ) : ℝ)⁻¹) * K k =
        (∑ k : Fin (L + 1), K k) / ((L + 1 : ℕ) : ℝ) := by
      rw [← Finset.mul_sum, inv_mul_eq_div]
    rw [hlhs, hrhs] at hmean
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hmean (L + 1)
    have hcancel :
        ((∏ k : Fin (L + 1), K k) ^ (((L + 1 : ℕ) : ℝ)⁻¹)) ^ (L + 1) =
          ∏ k : Fin (L + 1), K k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn,
        inv_mul_cancel₀ hLpos.ne', Real.rpow_one]
    linarith
  exact ⟨⟨hmv.1, hmv.2, hτ, hperm⟩,
    ⟨hdinh_dot, hdinh_area, hdinh_tau⟩,
    ⟨hshear_area, hshear_dot, hshear_tan⟩,
    ⟨hprod_lb, hamgm⟩⟩

end
end
end Paper.Chapters.Ch10_RatchetSemigroup.DinhInvariantShearElevation
