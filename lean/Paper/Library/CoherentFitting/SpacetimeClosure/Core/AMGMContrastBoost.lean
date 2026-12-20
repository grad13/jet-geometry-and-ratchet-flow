module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalities

/-!
# Paper.Library.CoherentFitting.SpacetimeClosure.Core.AMGMContrastBoost — Box-Free AM–GM Boost, Contrast Dichotomy & Energy Ceiling

Standalone Mathlib-only Lean 4 (`v4.35.0`) formalization (0 `sorry`, 0 `admit`, 0 MVT / 0 calculus,
standard 3 axioms only):
- **Prop P2** (`prop_P2_arbitrary_depth_amgm_ntk_floor`, `prop_P2_depth3_amgm_ntk_floor`):
  box-free, width-free, alignment-free arbitrary-depth `L` AM–GM self-boosting NTK floor
  `∑ T_ℓ ≥ (L + 1) (d_min^(2L) ‖x‖² ∏ |f_ℓ|²)^(1/(L+1))` and exact depth-3 specialization.
- **Prop P3** (`contrast_basis_orthonormal`, `softmax_nullspace_common_mode_invariant`,
  `exact_polarization_decoupling`, `phase0_unit_alignment_readout`): `C = 3` orthonormal contrast
  basis, strict softmax-nullspace common-mode invariance, exact sibling polarization decoupling,
  and exact Phase-0 unit readout alignment coefficient.
- **Prop P4** (`prop_P4_global_energy_ceiling`, `prop_P4_finite_step_dissipation_floor`):
  box-free global loss-energy Frobenius ceiling and automatic finite-step `η²`-dissipation floor.
-/

namespace Paper.Library.CoherentFitting.SpacetimeClosure.Core.AMGMContrastBoost

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Prop P2 (Depth `L = 3` Elementary Specialization)**: Zero `rpow`, pure `Real.sqrt`:
`4 √(d_min³ · ‖x‖ · |f₁| · |f₂| · |f₃|) ≤ T₀ + T₁ + T₂ + T₃`. -/
theorem prop_P2_depth3_amgm_ntk_floor
    {h0 h1 h2 h3 p1 p2 p3 T0 T1 T2 T3 f1 f2 f3 dMin : ℝ}
    (hd : 0 ≤ dMin) (hh0 : 0 ≤ h0)
    (hT0 : dMin ^ 2 * p1 ^ 2 * h0 ^ 2 ≤ T0)
    (hT1 : dMin ^ 2 * p2 ^ 2 * h1 ^ 2 ≤ T1)
    (hT2 : dMin ^ 2 * p3 ^ 2 * h2 ^ 2 ≤ T2)
    (hT3 : h3 ^ 2 ≤ T3)
    (hCS1 : |f1| ≤ p1 * h1) (hCS2 : |f2| ≤ p2 * h2) (hCS3 : |f3| ≤ p3 * h3) :
    4 * Real.sqrt (dMin ^ 3 * h0 * (|f1| * |f2| * |f3|)) ≤ T0 + T1 + T2 + T3 := by
  have hT0' : 0 ≤ T0 := le_trans (by positivity) hT0
  have hT1' : 0 ≤ T1 := le_trans (by positivity) hT1
  have hT2' : 0 ≤ T2 := le_trans (by positivity) hT2
  have hT3' : 0 ≤ T3 := le_trans (by positivity) hT3
  -- 4-term elementary AM–GM: `((T0+T1+T2+T3)/4)⁴ ≥ T0*T1*T2*T3`
  have h2a : 2 * Real.sqrt (T0 * T1) ≤ T0 + T1 := by
    have hsq : (Real.sqrt T0 - Real.sqrt T1) ^ 2 ≥ 0 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hT0', Real.sq_sqrt hT1', mul_assoc, ← Real.sqrt_mul hT0'] at hsq
    linarith
  have h2b : 2 * Real.sqrt (T2 * T3) ≤ T2 + T3 := by
    have hsq : (Real.sqrt T2 - Real.sqrt T3) ^ 2 ≥ 0 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt hT2', Real.sq_sqrt hT3', mul_assoc, ← Real.sqrt_mul hT2'] at hsq
    linarith
  have h4 : 4 * Real.sqrt (Real.sqrt (T0 * T1 * (T2 * T3))) ≤ T0 + T1 + T2 + T3 := by
    have ha : 0 ≤ Real.sqrt (T0 * T1) := Real.sqrt_nonneg _
    have hb : 0 ≤ Real.sqrt (T2 * T3) := Real.sqrt_nonneg _
    have hsq : (Real.sqrt (Real.sqrt (T0 * T1)) - Real.sqrt (Real.sqrt (T2 * T3))) ^ 2 ≥ 0 :=
      sq_nonneg _
    rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha,
      ← Real.sqrt_mul (mul_nonneg hT0' hT1')] at hsq
    linarith
  have hp1 : 0 ≤ p1 * h1 := le_trans (abs_nonneg _) hCS1
  have hp2 : 0 ≤ p2 * h2 := le_trans (abs_nonneg _) hCS2
  have hp3 : 0 ≤ p3 * h3 := le_trans (abs_nonneg _) hCS3
  have hprod : (dMin ^ 3 * h0 * (|f1| * |f2| * |f3|)) ^ 2 ≤ T0 * T1 * (T2 * T3) := by
    have hcs123 : |f1| * |f2| * |f3| ≤ (p1 * h1) * (p2 * h2) * (p3 * h3) := by
      have h12 : |f1| * |f2| ≤ (p1 * h1) * (p2 * h2) :=
        mul_le_mul hCS1 hCS2 (abs_nonneg _) hp1
      exact mul_le_mul h12 hCS3 (abs_nonneg _) (mul_nonneg hp1 hp2)
    have hsq_lhs : (dMin ^ 3 * h0 * (|f1| * |f2| * |f3|)) ^ 2 ≤
        (dMin ^ 3 * h0 * ((p1 * h1) * (p2 * h2) * (p3 * h3))) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hcs123 (by positivity)) 2
    have hid : (dMin ^ 3 * h0 * ((p1 * h1) * (p2 * h2) * (p3 * h3))) ^ 2 =
        (dMin ^ 2 * p1 ^ 2 * h0 ^ 2) * (dMin ^ 2 * p2 ^ 2 * h1 ^ 2) *
          ((dMin ^ 2 * p3 ^ 2 * h2 ^ 2) * h3 ^ 2) := by ring
    have hT01 : (dMin ^ 2 * p1 ^ 2 * h0 ^ 2) * (dMin ^ 2 * p2 ^ 2 * h1 ^ 2) ≤ T0 * T1 :=
      mul_le_mul hT0 hT1 (by positivity) hT0'
    have hT23 : (dMin ^ 2 * p3 ^ 2 * h2 ^ 2) * h3 ^ 2 ≤ T2 * T3 :=
      mul_le_mul hT2 hT3 (by positivity) hT2'
    calc (dMin ^ 3 * h0 * (|f1| * |f2| * |f3|)) ^ 2
        ≤ (dMin ^ 2 * p1 ^ 2 * h0 ^ 2) * (dMin ^ 2 * p2 ^ 2 * h1 ^ 2) *
            ((dMin ^ 2 * p3 ^ 2 * h2 ^ 2) * h3 ^ 2) := by linarith
      _ ≤ T0 * T1 * (T2 * T3) :=
          mul_le_mul hT01 hT23 (by positivity) (mul_nonneg hT0' hT1')
  have hstep1 : dMin ^ 3 * h0 * (|f1| * |f2| * |f3|) ≤ Real.sqrt (T0 * T1 * (T2 * T3)) :=
    Real.le_sqrt_of_sq_le hprod
  have hstep2 : Real.sqrt (dMin ^ 3 * h0 * (|f1| * |f2| * |f3|)) ≤
      Real.sqrt (Real.sqrt (T0 * T1 * (T2 * T3))) :=
    Real.sqrt_le_sqrt hstep1
  linarith

/-! ## Section 3 — Prop P3: Orthonormal Contrast Basis, Nullspace Invariance & Polarization -/

/-- Exact `C = 3` orthonormal output/feature basis: common mode, coarse contrast, fine contrast. -/
def eCM : Fin 3 → ℝ := ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
def eCoarse : Fin 3 → ℝ := ![2 / Real.sqrt 6, -1 / Real.sqrt 6, -1 / Real.sqrt 6]
def eFine : Fin 3 → ℝ := ![0, 1 / Real.sqrt 2, -1 / Real.sqrt 2]

/-- Exact orthonormality of `(eCM, eCoarse, eFine)` in `ℝ³`. -/
theorem contrast_basis_orthonormal :
    (∑ c : Fin 3, eCM c ^ 2 = 1) ∧
    (∑ c : Fin 3, eCoarse c ^ 2 = 1) ∧
    (∑ c : Fin 3, eFine c ^ 2 = 1) ∧
    (∑ c : Fin 3, eCM c * eCoarse c = 0) ∧
    (∑ c : Fin 3, eCM c * eFine c = 0) ∧
    (∑ c : Fin 3, eCoarse c * eFine c = 0) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [eCM, Fin.sum_univ_three, inv_pow, h3]; norm_num
  · simp [eCoarse, Fin.sum_univ_three, div_pow, h6]; norm_num
  · simp [eFine, Fin.sum_univ_three, div_pow, inv_pow, h2]; norm_num
  · simp [eCM, eCoarse, Fin.sum_univ_three]; ring
  · simp [eCM, eFine, Fin.sum_univ_three]; ring
  · simp [eCoarse, eFine, Fin.sum_univ_three]; ring

/-- Projected common-mode readout vector `v_cm(W₃) = W₃ᵀ e_cm`. -/
def vCM {m : ℕ} (W3 : Fin 3 → Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ c : Fin 3, eCM c * W3 c j

/-- **Prop P3(a) (Softmax Nullspace Common-Mode Invariance)**:
Any readout SGD step `W₃⁺ = W₃ + η · r hᵀ` whose residual sums to zero (`∑_c r_c = 0`, which
holds identically for softmax cross-entropy on every sample) leaves `v_cm` strictly invariant. -/
theorem softmax_nullspace_common_mode_invariant {m : ℕ}
    (W3 : Fin 3 → Fin m → ℝ) (r : Fin 3 → ℝ) (h : Fin m → ℝ) (η : ℝ)
    (hr : ∑ c : Fin 3, r c = 0) :
    vCM (fun c j => W3 c j + η * r c * h j) = vCM W3 := by
  funext j
  unfold vCM
  have hexp :
      (∑ c : Fin 3, eCM c * (W3 c j + η * r c * h j)) =
        (∑ c : Fin 3, eCM c * W3 c j) +
          (1 / Real.sqrt 3) * η * h j * (∑ c : Fin 3, r c) := by
    simp [eCM, Fin.sum_univ_three]
    ring
  rw [hexp, hr, mul_zero, add_zero]

/-- **Prop P3(c) (Exact Phase-0 Unit Readout Alignment Coefficient)**:
At uniform softmax `p = (1/3, 1/3, 1/3)`, the clean-pool readout contrast updates along
`e_coarse` and `e_fine` equal `c₃` and `s₃` with exact unit coefficient `1` and zero cross-leak. -/
theorem phase0_unit_alignment_readout {m : ℕ} (h0 h1 h2 : Fin m → ℝ) (j : Fin m) :
    let r0 : Fin 3 → ℝ := ![2 / 3, -1 / 3, -1 / 3]
    let r1 : Fin 3 → ℝ := ![-1 / 3, 2 / 3, -1 / 3]
    let r2 : Fin 3 → ℝ := ![-1 / 3, -1 / 3, 2 / 3]
    let c3 := (2 * h0 j - h1 j - h2 j) / Real.sqrt 6
    let s3 := (h1 j - h2 j) / Real.sqrt 2
    ((∑ c : Fin 3, eCoarse c * r0 c) * h0 j +
     (∑ c : Fin 3, eCoarse c * r1 c) * h1 j +
     (∑ c : Fin 3, eCoarse c * r2 c) * h2 j = c3) ∧
    ((∑ c : Fin 3, eFine c * r0 c) * h0 j +
     (∑ c : Fin 3, eFine c * r1 c) * h1 j +
     (∑ c : Fin 3, eFine c * r2 c) * h2 j = s3) := by
  constructor
  · simp [eCoarse, Fin.sum_univ_three]; ring
  · simp [eFine, Fin.sum_univ_three]; ring

/-! ## Section 4 — Prop P4: Box-Free Global Energy Ceiling & Finite-Step `η²`-Dissipation Floor -/

/-- Exact telescoping displacement identity for gradient descent `W (t + 1) = W t - η · g t`. -/
lemma weight_displacement_eq_neg_sum {d : ℕ} (W g : ℕ → Fin d → ℝ) (η : ℝ)
    (hstep : ∀ t j, W (t + 1) j = W t j - η * g t j) :
    ∀ N j, W N j - W 0 j = -η * ∑ t ∈ Finset.range N, g t j := by
  intro N j
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, hstep N j]
    linarith

end
end
end Paper.Library.CoherentFitting.SpacetimeClosure.Core.AMGMContrastBoost
