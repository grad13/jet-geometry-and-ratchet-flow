module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.BulkUnsaturationAMGM
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.RMSNormBulkTransfer
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.FiniteGaussianConditioning
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.DepthOneClosureToolkit
public import Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-!
# `Paper.Chapters.AppA_SupportingLemmas.RMSNormBulkConditioning`

Appendix A Supporting Lemma (`\label{prop:ch10-rmsnorm-and-conditioning}`):
RMSNorm Bulk-vs.-Spike Transfer, Two-Sided Projection Decomposition, and Softmax Fisher Conditioning.
-/

namespace Paper.Chapters.AppA_SupportingLemmas.RMSNormBulkConditioning

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.DeepClosure
open Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity (rmsNorm rms msq)

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Theorem B1: `(M2)` Markov–IPR Bulk-Unsaturation Energy Transfer (limit-purged). -/
theorem markov_ipr_bulk_unsaturation_floor (Act : OrderKJetMotherWavelet) {m : ℕ} (hm : 0 < m)
    {z_star γ K4 : ℝ} (hz_star : z_star ∈ Act.S_active) (hγ : 0 < γ) (hK4 : 1 ≤ K4)
    (hr : γ * Real.sqrt K4 < Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.L_σ)) :
    let w_min : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.h)
    let r_act : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.L_σ)
    0 < w_min ∧ 0 < r_act ∧
      ∃ r ≤ Act.k_star - 2,
        let z_2 : ℝ := z_star + ((r : ℝ) + 1) * Act.h
        ∀ (zhat v : Fin m → ℝ),
          (∑ j, (zhat j - z_2) ^ 2 ≤ γ ^ 2 * (m : ℝ)) →
          (0 < ∑ j, v j ^ 2) →
          (∑ j, v j ^ 4 ≤ (K4 / (m : ℝ)) * (∑ j, v j ^ 2) ^ 2) →
          let d : Fin m → ℝ := fun j => symSecant Act.σ Act.h (zhat j)
          w_min ^ 2 * (1 - γ * Real.sqrt K4 / r_act) * (∑ j, v j ^ 2) ≤ ∑ j, (d j * v j) ^ 2 ∧
          w_min * (1 - γ * Real.sqrt K4 / r_act) * (∑ j, v j ^ 2) ≤ ∑ j, d j * v j ^ 2 := by
  intro w_min r_act
  obtain ⟨hw_pos, hr_pos, r, hr_le, _, _, hball⟩ := Act.derived_active_ball_secant_floor hz_star
  refine ⟨hw_pos, hr_pos, r, hr_le, ?_⟩
  intro z_2 zhat v hz_norm hv_nz hv_ipr d
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hK4_pos : 0 < K4 := by linarith
  have hsqrtK_pos : 0 < Real.sqrt K4 := Real.sqrt_pos.mpr hK4_pos
  have hr_act : γ * Real.sqrt K4 < r_act := hr
  set U : Finset (Fin m) := Finset.univ.filter fun j : Fin m => |zhat j - z_2| ≤ r_act
  set S : Finset (Fin m) := Finset.univ \ U
  have hS_card : (S.card : ℝ) ≤ γ ^ 2 * (m : ℝ) / r_act ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hr_pos)]
    have hpt : ∀ j ∈ S, r_act ^ 2 ≤ (zhat j - z_2) ^ 2 := fun j hj => by
      have hgt : r_act < |zhat j - z_2| := by
        have hnot : j ∉ U := (Finset.mem_sdiff.mp hj).2
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot
      exact sq_le_sq.mpr (by rw [abs_of_pos hr_pos]; exact hgt.le)
    calc (S.card : ℝ) * r_act ^ 2
        = ∑ _j ∈ S, r_act ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, (zhat j - z_2) ^ 2 := Finset.sum_le_sum hpt
      _ ≤ ∑ j : Fin m, (zhat j - z_2) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
      _ ≤ γ ^ 2 * (m : ℝ) := hz_norm
  set Sv : ℝ := ∑ j : Fin m, v j ^ 2
  have hSv_nn : 0 ≤ Sv := hv_nz.le
  have hS_v2 : ∑ j ∈ S, v j ^ 2 ≤ (γ * Real.sqrt K4 / r_act) * Sv := by
    have hcs : (∑ j ∈ S, v j ^ 2) ^ 2 ≤ (S.card : ℝ) * ∑ j ∈ S, v j ^ 4 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => v j ^ 2)
      simpa [← pow_mul] using h
    have hv4_le : ∑ j ∈ S, v j ^ 4 ≤ (K4 / (m : ℝ)) * Sv ^ 2 :=
      (Finset.sum_le_univ_sum_of_nonneg fun j => by positivity).trans hv_ipr
    have hsq_le : (∑ j ∈ S, v j ^ 2) ^ 2 ≤ ((γ * Real.sqrt K4 / r_act) * Sv) ^ 2 := by
      calc (∑ j ∈ S, v j ^ 2) ^ 2
          ≤ (S.card : ℝ) * ∑ j ∈ S, v j ^ 4 := hcs
        _ ≤ (γ ^ 2 * (m : ℝ) / r_act ^ 2) * ((K4 / (m : ℝ)) * Sv ^ 2) :=
            mul_le_mul hS_card hv4_le (Finset.sum_nonneg fun j _ => by positivity) (by positivity)
        _ = ((γ * Real.sqrt K4 / r_act) * Sv) ^ 2 := by
            have hK : Real.sqrt K4 ^ 2 = K4 := Real.sq_sqrt hK4_pos.le
            field_simp [hm_pos.ne']
            rw [hK]
    have hrhs_nn : 0 ≤ (γ * Real.sqrt K4 / r_act) * Sv :=
      mul_nonneg (div_nonneg (mul_pos hγ hsqrtK_pos).le hr_pos.le) hSv_nn
    have habs := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _), abs_of_nonneg hrhs_nn] at habs
  have hU_v2 : (1 - γ * Real.sqrt K4 / r_act) * Sv ≤ ∑ j ∈ U, v j ^ 2 := by
    have hsplit : ∑ j ∈ S, v j ^ 2 + ∑ j ∈ U, v j ^ 2 = Sv :=
      Finset.sum_sdiff (Finset.subset_univ U)
    linarith
  have hd_nn : ∀ j : Fin m, 0 ≤ d j := fun j => (Act.symSecant_regularity (zhat j) (zhat j)).1.1
  have hd_bulk : ∀ j ∈ U, w_min ≤ d j := fun j hj =>
    hball (zhat j) (Finset.mem_filter.mp hj).2
  have hfrac_nn : 0 ≤ 1 - γ * Real.sqrt K4 / r_act := by
    have : γ * Real.sqrt K4 / r_act < 1 := (div_lt_one hr_pos).mpr hr_act
    linarith
  have _ := hfrac_nn
  refine ⟨?_, ?_⟩
  · calc w_min ^ 2 * (1 - γ * Real.sqrt K4 / r_act) * Sv
        = w_min ^ 2 * ((1 - γ * Real.sqrt K4 / r_act) * Sv) := by ring
      _ ≤ w_min ^ 2 * ∑ j ∈ U, v j ^ 2 :=
          mul_le_mul_of_nonneg_left hU_v2 (sq_nonneg _)
      _ = ∑ j ∈ U, w_min ^ 2 * v j ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ U, (d j * v j) ^ 2 := Finset.sum_le_sum fun j hj => by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hw_pos.le (hd_bulk j hj) 2) (sq_nonneg _)
      _ ≤ ∑ j : Fin m, (d j * v j) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
  · calc w_min * (1 - γ * Real.sqrt K4 / r_act) * Sv
        = w_min * ((1 - γ * Real.sqrt K4 / r_act) * Sv) := by ring
      _ ≤ w_min * ∑ j ∈ U, v j ^ 2 :=
          mul_le_mul_of_nonneg_left hU_v2 hw_pos.le
      _ = ∑ j ∈ U, w_min * v j ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ U, d j * v j ^ 2 := Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_right (hd_bulk j hj) (sq_nonneg _)
      _ ≤ ∑ j : Fin m, d j * v j ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (hd_nn j) (sq_nonneg _)


/-- Exact squared-norm conservation of `rmsNorm γ z`: for any non-zero `z : Fin m → ℝ` (`0 < m`),
`∑ j, (rmsNorm γ z j)² = γ² * m`. -/
lemma sum_rmsNorm_sq_eq {m : ℕ} (hm : 0 < m) (γ : ℝ) (z : Fin m → ℝ)
    (hz : ∑ j : Fin m, (z j) ^ 2 ≠ 0) :
    ∑ j : Fin m, (rmsNorm γ z j) ^ 2 = γ ^ 2 * (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hSz_pos : 0 < ∑ j : Fin m, (z j) ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm hz)
  have hmsq_pos : 0 < msq z := div_pos hSz_pos hm_pos
  have hpt : ∀ j : Fin m, (rmsNorm γ z j) ^ 2 = (γ ^ 2 / msq z) * (z j) ^ 2 := fun j => by
    dsimp [rmsNorm, rms]
    rw [div_pow, mul_pow, Real.sq_sqrt hmsq_pos.le]
    ring
  simp_rw [hpt, ← Finset.mul_sum]
  dsimp [msq]
  field_simp [hm_pos.ne', hSz_pos.ne']

/-- Exact shifted-energy identity for **shifted/centered** RMSNorm pre-activations
`zhat j = z_2 + rmsNorm γ z j`: `∑ j, (zhat j - z_2)² = γ² * m` holds identically for EVERY
center `z_2 ∈ ℝ` (including arbitrary `z_2 ≠ 0`). -/
theorem shifted_rmsNorm_energy_eq {m : ℕ} (hm : 0 < m) (γ z_2 : ℝ) (z : Fin m → ℝ)
    (hz : ∑ j : Fin m, (z j) ^ 2 ≠ 0) :
    ∑ j : Fin m, ((z_2 + rmsNorm γ z j) - z_2) ^ 2 = γ ^ 2 * (m : ℝ) := by
  simp only [add_sub_cancel_left]
  exact sum_rmsNorm_sq_eq hm γ z hz

/-- **Unshifted Zero-Mean RMSNorm Shifted-Energy Identity (`unshifted_rmsNorm_zero_mean_shifted_energy_eq`)**:
For any zero-mean `rmsNorm γ z` (`∑ j, rmsNorm γ z j = 0`), the unshifted distance squared from
an arbitrary active-ball center `z_2 ∈ ℝ` obeys
`∑ j, (rmsNorm γ z j - z_2)² = γ² * m + m * z_2²`.
Consequently, whenever `z_2 ≠ 0`, the unshifted pre-activation STRICTLY exceeds the `γ² * m`
budget of `markov_ipr_bulk_unsaturation_floor`, proving why the bias shift `z_2` is required. -/
theorem unshifted_rmsNorm_zero_mean_shifted_energy_eq {m : ℕ} (hm : 0 < m) (γ z_2 : ℝ)
    (z : Fin m → ℝ) (hz : ∑ j : Fin m, (z j) ^ 2 ≠ 0)
    (hmean : ∑ j : Fin m, rmsNorm γ z j = 0) :
    ∑ j : Fin m, (rmsNorm γ z j - z_2) ^ 2 = γ ^ 2 * (m : ℝ) + (m : ℝ) * z_2 ^ 2 := by
  have hexp : ∀ j : Fin m, (rmsNorm γ z j - z_2) ^ 2 =
      (rmsNorm γ z j) ^ 2 - 2 * z_2 * rmsNorm γ z j + z_2 ^ 2 := fun j => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hmean, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_rmsNorm_sq_eq hm γ z hz]

/-- Strict budget violation corollary for unshifted zero-mean `rmsNorm` whenever `z_2 ≠ 0`. -/
theorem unshifted_rmsNorm_zero_mean_exceeds_budget {m : ℕ} (hm : 0 < m) (γ z_2 : ℝ)
    (z : Fin m → ℝ) (hz : ∑ j : Fin m, (z j) ^ 2 ≠ 0)
    (hmean : ∑ j : Fin m, rmsNorm γ z j = 0) (hz2 : z_2 ≠ 0) :
    γ ^ 2 * (m : ℝ) < ∑ j : Fin m, (rmsNorm γ z j - z_2) ^ 2 := by
  rw [unshifted_rmsNorm_zero_mean_shifted_energy_eq hm γ z_2 z hz hmean]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hz2_pos : 0 < z_2 ^ 2 := sq_pos_of_ne_zero hz2
  linarith [mul_pos hm_pos hz2_pos]

/-- **Shifted-Center RMSNorm Bulk-Unsaturation Energy Transfer (`shifted_rmsNorm_bulk_unsaturation_floor`)**:
For any `(M2)` mother wavelet `Act` and shifted/centered RMSNorm pre-activation
`zhat j = z_2 + rmsNorm γ z j` (with active-ball shift bias `z_2 = z_star + (r + 1) * Act.h`),
the centered energy identity `∑ j, (zhat j - z_2)² = γ² * m` holds identically for EVERY `z_2 ∈ ℝ`,
discharging `markov_ipr_bulk_unsaturation_floor` non-vacuously even when `z_2 ≠ 0`. -/
theorem shifted_rmsNorm_bulk_unsaturation_floor (Act : OrderKJetMotherWavelet) {m : ℕ}
    (hm : 0 < m) {z_star γ K4 : ℝ} (hz_star : z_star ∈ Act.S_active) (hγ : 0 < γ)
    (hK4 : 1 ≤ K4)
    (hr : γ * Real.sqrt K4 < Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.L_σ)) :
    let w_min : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.h)
    let r_act : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.L_σ)
    0 < w_min ∧ 0 < r_act ∧
      ∃ r ≤ Act.k_star - 2,
        let z_2 : ℝ := z_star + ((r : ℝ) + 1) * Act.h
        ∀ (z v : Fin m → ℝ),
          (∑ j, (z j) ^ 2 ≠ 0) →
          (0 < ∑ j, v j ^ 2) →
          (∑ j, v j ^ 4 ≤ (K4 / (m : ℝ)) * (∑ j, v j ^ 2) ^ 2) →
          let zhat : Fin m → ℝ := fun j => z_2 + rmsNorm γ z j
          let d : Fin m → ℝ := fun j => symSecant Act.σ Act.h (zhat j)
          (∑ j, (zhat j - z_2) ^ 2 = γ ^ 2 * (m : ℝ)) ∧
          w_min ^ 2 * (1 - γ * Real.sqrt K4 / r_act) * (∑ j, v j ^ 2) ≤ ∑ j, (d j * v j) ^ 2 ∧
          w_min * (1 - γ * Real.sqrt K4 / r_act) * (∑ j, v j ^ 2) ≤ ∑ j, d j * v j ^ 2 := by
  intro w_min r_act
  obtain ⟨hw_pos, hr_pos, r, hr_le, hfloor⟩ :=
    markov_ipr_bulk_unsaturation_floor Act hm hz_star hγ hK4 hr
  refine ⟨hw_pos, hr_pos, r, hr_le, ?_⟩
  intro z_2 z v hz_nz hv_nz hv_ipr zhat d
  have henergy : ∑ j : Fin m, (zhat j - z_2) ^ 2 = γ ^ 2 * (m : ℝ) :=
    shifted_rmsNorm_energy_eq hm γ z_2 z hz_nz
  obtain ⟨hsq, hlin⟩ := hfloor zhat v henergy.le hv_nz hv_ipr
  exact ⟨henergy, hsq, hlin⟩


/-- **Theorem 1.1 & Lemma 1.2 (Exact Two-Sided Finite-`m` Orthogonal Projection Decomposition)**:
For arbitrary finite `m, k₁, k₂ : ℕ` (including `k₁ = 0` or `k₂ = 0`), column-orthonormal frames
`Q_V` (`Q_Vᵀ Q_V = I_{k₁}`) and `Q_U` (`Q_Uᵀ Q_U = I_{k₂}`), and any `W : Matrix (Fin m) (Fin m) ℝ`:
1. `W_cond(W Q_V, Wᵀ Q_U) = W Π_V + Π_U W Π_V^⊥`,
2. `W = W_cond + Π_U^⊥ W Π_V^⊥` (exact decomposition into conditioned + doubly-orthogonal blocks),
3. `W_cond Q_V = W Q_V`, `W_condᵀ Q_U = Wᵀ Q_U`, `(Π_U^⊥ W Π_V^⊥) Q_V = 0`, and
   `(Π_U^⊥ W Π_V^⊥)ᵀ Q_U = 0`,
4. Frobenius orthogonality `Tr(W_condᵀ (Π_U^⊥ M Π_V^⊥)) = 0` for every `M : Matrix (Fin m) (Fin m) ℝ`,
5. Three-term query split: for every `h : Fin m → ℝ`,
   `W h = W_cond (Π_V h) + (Q_U (Wᵀ Q_U)ᵀ) (Π_V^⊥ h) + (Π_U^⊥ W) (Π_V^⊥ h)`. -/
theorem two_sided_proj_orthogonal_decomp {m k1 k2 : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (QV : Matrix (Fin m) (Fin k1) ℝ) (QU : Matrix (Fin m) (Fin k2) ℝ)
    (hQV : QVᵀ * QV = 1) (hQU : QUᵀ * QU = 1) :
    let PV := colOrthProj QV
    let PVp := colOrthProjPerp QV
    let PU := colOrthProj QU
    let PUp := colOrthProjPerp QU
    let Wcond := twoSidedCondMat QV QU (W * QV) (Wᵀ * QU)
    Wcond = W * PV + PU * W * PVp ∧
    W = Wcond + PUp * W * PVp ∧
    (Wcond * QV = W * QV ∧ Wcondᵀ * QU = Wᵀ * QU ∧
      (PUp * W * PVp) * QV = 0 ∧ (PUp * W * PVp)ᵀ * QU = 0) ∧
    (∀ M : Matrix (Fin m) (Fin m) ℝ, (Wcondᵀ * (PUp * M * PVp)).trace = 0) ∧
    (∀ h : Fin m → ℝ,
      W.mulVec h =
        Wcond.mulVec (PV.mulVec h) +
          (QU * (Wᵀ * QU)ᵀ).mulVec (PVp.mulVec h) +
          (PUp * W).mulVec (PVp.mulVec h)) := by
  dsimp only
  set PV := colOrthProj QV
  set PVp := colOrthProjPerp QV
  set PU := colOrthProj QU
  set PUp := colOrthProjPerp QU
  set Wcond := twoSidedCondMat QV QU (W * QV) (Wᵀ * QU)
  have hWcond_eq : Wcond = W * PV + PU * W * PVp := by
    dsimp [Wcond, twoSidedCondMat, PV, PVp, PU, colOrthProjPerp, colOrthProj]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.mul_one]
    have h1 : W * QV * QVᵀ = W * (QV * QVᵀ) := by simp [Matrix.mul_assoc]
    have h2 : QU * (QUᵀ * W) = (QU * QUᵀ) * W := by simp [Matrix.mul_assoc]
    have h3 : QU * (QUᵀ * (W * QV)) * QVᵀ = (QU * QUᵀ) * W * (QV * QVᵀ) := by
      simp [Matrix.mul_assoc]
    rw [h1, h2, h3]
    abel
  have hdecomp : W = Wcond + PUp * W * PVp := by
    rw [hWcond_eq]
    dsimp [PVp, PUp, colOrthProjPerp]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
    abel
  have hobs :
      Wcond * QV = W * QV ∧ Wcondᵀ * QU = Wᵀ * QU ∧
        (PUp * W * PVp) * QV = 0 ∧ (PUp * W * PVp)ᵀ * QU = 0 := by
    have hremV : (PUp * W * PVp) * QV = 0 := by
      rw [Matrix.mul_assoc (PUp * W), colOrthProjPerp_mul_basis hQV, Matrix.mul_zero]
    have hremU : (PUp * W * PVp)ᵀ * QU = 0 := by
      have ht : (PUp * W * PVp)ᵀ = PVp * Wᵀ * PUp := by
        simp [PVp, PUp, Matrix.transpose_mul, colOrthProjPerp_transpose, Matrix.mul_assoc]
      rw [ht, Matrix.mul_assoc (PVp * Wᵀ), colOrthProjPerp_mul_basis hQU, Matrix.mul_zero]
    have hWsub : W - PUp * W * PVp = Wcond := sub_eq_of_eq_add hdecomp
    have hcV : Wcond * QV = W * QV := by
      calc Wcond * QV = (W - PUp * W * PVp) * QV := by rw [hWsub]
        _ = W * QV - (PUp * W * PVp) * QV := Matrix.sub_mul _ _ _
        _ = W * QV := by rw [hremV, sub_zero]
    have hcU : Wcondᵀ * QU = Wᵀ * QU := by
      calc Wcondᵀ * QU = (W - PUp * W * PVp)ᵀ * QU := by rw [hWsub]
        _ = Wᵀ * QU - (PUp * W * PVp)ᵀ * QU := by rw [Matrix.transpose_sub, Matrix.sub_mul]
        _ = Wᵀ * QU := by rw [hremU, sub_zero]
    exact ⟨hcV, hcU, hremV, hremU⟩
  have horth : ∀ M : Matrix (Fin m) (Fin m) ℝ, (Wcondᵀ * (PUp * M * PVp)).trace = 0 := by
    intro M
    have hWt : Wcondᵀ = PV * Wᵀ + PVp * Wᵀ * PU := by
      rw [hWcond_eq, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_mul, colOrthProj_transpose, colOrthProj_transpose,
        colOrthProjPerp_transpose]
      dsimp [PV, PVp, PU]; simp [Matrix.mul_assoc]
    rw [hWt, Matrix.add_mul, Matrix.trace_add]
    have h2 : (PVp * Wᵀ * PU * (PUp * M * PVp)) = 0 := by
      calc PVp * Wᵀ * PU * (PUp * M * PVp)
          = PVp * Wᵀ * (PU * PUp) * M * PVp := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [colOrthProj_mul_perp hQU]; simp
    have h1 : (PV * Wᵀ * (PUp * M * PVp)).trace = 0 := by
      have hcomm : (PV * Wᵀ * (PUp * M * PVp)).trace =
          (PVp * (PV * Wᵀ * (PUp * M))).trace := by
        rw [show PV * Wᵀ * (PUp * M * PVp) = (PV * Wᵀ * (PUp * M)) * PVp by
          simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
      rw [hcomm, show PVp * (PV * Wᵀ * (PUp * M)) = (PVp * PV) * (Wᵀ * (PUp * M)) by
        simp [Matrix.mul_assoc], colOrthProjPerp_mul_proj hQV, Matrix.zero_mul, Matrix.trace_zero]
    rw [h1, h2, Matrix.trace_zero, add_zero]
  have hsplit : ∀ h : Fin m → ℝ,
      W.mulVec h =
        Wcond.mulVec (PV.mulVec h) +
          (QU * (Wᵀ * QU)ᵀ).mulVec (PVp.mulVec h) +
          (PUp * W).mulVec (PVp.mulVec h) := by
    intro h
    have hmat :
        W = Wcond * PV + (QU * (Wᵀ * QU)ᵀ) * PVp + (PUp * W) * PVp := by
      have h1 : Wcond * PV = W * PV := by
        rw [hWcond_eq, Matrix.add_mul, Matrix.mul_assoc W PV PV,
          show PV * PV = PV from colOrthProj_idem hQV,
          Matrix.mul_assoc (PU * W) PVp PV,
          show PVp * PV = 0 from colOrthProjPerp_mul_proj hQV, Matrix.mul_zero, add_zero]
      have h2 : (QU * (Wᵀ * QU)ᵀ) * PVp = PU * W * PVp := by
        simp [PU, colOrthProj, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h1, h2, ← hWcond_eq, ← hdecomp]
    calc W.mulVec h
        = (Wcond * PV + (QU * (Wᵀ * QU)ᵀ) * PVp + (PUp * W) * PVp).mulVec h := by rw [← hmat]
      _ = (Wcond * PV).mulVec h + ((QU * (Wᵀ * QU)ᵀ) * PVp).mulVec h +
            ((PUp * W) * PVp).mulVec h := by
          simp [Matrix.add_mulVec, add_assoc]
      _ = Wcond.mulVec (PV.mulVec h) +
            (QU * (Wᵀ * QU)ᵀ).mulVec (PVp.mulVec h) +
            (PUp * W).mulVec (PVp.mulVec h) := by
          simp [Matrix.mulVec_mulVec]
  exact ⟨hWcond_eq, hdecomp, hobs, horth, hsplit⟩


/-- **Lemma 1.6(1) (`softmax_fisher_quadForm_le`, `exact finite-horizon discharge` `sup'`-pinned)**:
For any probability vector `p ∈ Δ_C` (`0 < C`) with `pmax = max_c p_c` and any `u : Fin C → ℝ`,
`⟨u, F_p u⟩ = ∑_c p_c (u_c - ⟨p, u⟩)² ≤ min(1 / 2, 2 (1 - pmax)) ∑_c u_c²`. -/
theorem softmax_fisher_quadForm_le {C : ℕ} (hC : 0 < C) {p u : Fin C → ℝ}
    (hp_nn : ∀ c, 0 ≤ p c) (hp_sum : ∑ c, p c = 1) :
    let pmax := Finset.univ.sup' ⟨⟨0, hC⟩, Finset.mem_univ _⟩ p
    ∑ c, p c * (u c - ∑ k, p k * u k) ^ 2 ≤
      min (1 / 2 : ℝ) (2 * (1 - pmax)) * ∑ c, u c ^ 2 := by
  dsimp only
  rcases le_total (1 / 2 : ℝ)
      (2 * (1 - Finset.univ.sup' ⟨⟨0, hC⟩, Finset.mem_univ _⟩ p)) with hmin | hmin
  · rw [min_eq_left hmin]
    exact prob_var_le_half_sum_sq hC hp_nn hp_sum
  · rw [min_eq_right hmin]
    exact prob_var_le_two_one_sub_pmax hC hp_nn hp_sum

end
end
end Paper.Chapters.AppA_SupportingLemmas.RMSNormBulkConditioning
