module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCWitness.ValleyDataBasis
public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCWitness.Phase1Init

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCNonlazyWitness`

General `(N = K * C, C ≥ 2, K ≥ 1, D_perp ≥ 0, k : ℕ)` direct anti-vacuity instantiation witness
of `two_phase_nonlazy_full_trajectory_discharge`:
- Arbitrary class count `C ≥ 2`, arbitrary samples-per-valley `K ≥ 1` (`N = K * C` arbitrary `≥ 2`),
  arbitrary depth `k : ℕ`, and arbitrary transverse within-valley diameter `D_perp ≥ 0`
  (making all `K` within-valley samples strictly distinct whenever `2 ≤ K` and `0 < D_perp`, with
  exact `L^2(μ)` moment `≤ 1 + D_perp ^ 2`).
- Bare multiclass MLP `BareMLPParam k (C + 1) (C + K) C` (zero `P_⊥`, trainable biases), with
  strictly positive `0 < frobSq θ_0.W₁`, strictly un-converged initialization
  `(1 / 4 : ℝ) < bareMLPEmpCELoss W.σ θ_0 X y`, strictly positive Phase-I & Phase-II step sizes,
  exact Law-4 output common-mode conservation, finite CE arrival `≤ 1 / 4`, and persistent
  macroscopic non-lazy Layer-1 displacement `0 < frobSq ((traj τ_star).W₁ - θ_0.W₁)`.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCNonlazyWitness

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNorm_nonneg)
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobSq_nonneg)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (m2StageLipCoeff m2StageLipCoeff_nonneg frobSq_transpose frobSq_mul_le)
open Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure

noncomputable section
set_option autoImplicit false

private lemma general_phase2_params_exist (W : OrderKJetMotherWavelet) (k m : ℕ)
    {R_X Δ_1 G_11 B_b11 G_st1 B_bst1 Λ_0 L_1 W_out1 μ_act c_U : ℝ}
    (hRX : 0 ≤ R_X) (hΔ1 : 0 < Δ_1) (hG11 : 0 ≤ G_11) (hBb11 : 0 ≤ B_b11)
    (hGst1 : 0 ≤ G_st1) (hBbst1 : 0 ≤ B_bst1) (hΛ0 : 0 ≤ Λ_0) (hL1 : 0 ≤ L_1)
    (hWout1 : 0 ≤ W_out1) (hμ_act : 0 < μ_act) (hcU : 0 < c_U) :
    let c_act : ℝ := (1 - (1 / 2 : ℝ)) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
    let Λ_W1 : ℝ := W_out1 + Real.sqrt ((4 * L_1 / c_act + 1) * (4 * L_1))
    ∃ (B_H2 B_hid2 η_out_II η_hid_II : ℝ),
      0 < B_H2 ∧ 0 < B_hid2 ∧ 0 < η_out_II ∧ η_out_II ≤ 1 ∧ 0 < η_hid_II ∧
      B_H2 ≤ (1 / 4 : ℝ) * Real.sqrt μ_act ∧
      ((0 : ℝ) + B_H2) ^ 2 * 2 ≤ (1 / 2 : ℝ) ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U) ∧
      B_hid2 ≤ Δ_1 / 2 ∧
      (W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
        (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)) * B_hid2 ≤ B_H2 ∧
      η_out_II * 2 * (Λ_0 + B_H2) ^ 2 ≤ 1 / 2 ∧
      η_out_II * (Λ_0 + B_H2) * Real.sqrt 2 ≤ 1 ∧
      (4 * L_1 / c_act + 1) *
          (η_hid_II * bareMLPHidGradCap W k m G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W1) ≤
        η_out_II * B_hid2 ∧
      Real.sqrt 2 * ((W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
        (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)) * (Λ_W1 + 1) *
        bareMLPHidGradCap W k m G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W1) * η_hid_II ≤
        (η_out_II / 8) * c_act ∧
      2 * ((W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
        (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)) * (Λ_W1 + 1) *
        bareMLPHidGradCap W k m G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W1) ^ 2 * η_hid_II ^ 2 ≤
        (η_out_II / 8) * c_act := by
  intro c_act Λ_W1
  have hc_act_pos : 0 < c_act := by dsimp [c_act]; positivity
  have hΛW1_nn : 0 ≤ Λ_W1 := add_nonneg hWout1 (Real.sqrt_nonneg _)
  let B_H2 : ℝ := min ((1 / 4 : ℝ) * Real.sqrt μ_act) ((1 / 4 : ℝ) * Real.sqrt (μ_act * c_U))
  have hBH2_pos : 0 < B_H2 := lt_min (by positivity) (by positivity)
  have hLeakCap : ((0 : ℝ) + B_H2) ^ 2 * 2 ≤ (1 / 2 : ℝ) ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U) := by
    have hsq := pow_le_pow_left₀ hBH2_pos.le (min_le_right _ _) 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hμ_act.le hcU.le)] at hsq
    nlinarith [mul_pos hμ_act hcU]
  have hΔhalf_pos : 0 < Δ_1 / 2 := half_pos hΔ1
  let L_H_max : ℝ := W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + Δ_1 / 2) (B_b11 + Δ_1 / 2)
    (G_st1 + Δ_1 / 2) (B_bst1 + Δ_1 / 2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)
  have hLHmax_nn : 0 ≤ L_H_max :=
    mul_nonneg (mul_nonneg W.hL_pos.le (m2StageLipCoeff_nonneg W (fun _ => m)
      (by linarith) (by linarith) (by linarith) (by linarith) zero_le_one (k + 1)))
      (Real.sqrt_nonneg _)
  let B_hid2 : ℝ := min (Δ_1 / 2) (B_H2 / (L_H_max + 1))
  have hLHmax1_pos : 0 < L_H_max + 1 := by linarith
  have hBhid2_pos : 0 < B_hid2 := lt_min hΔhalf_pos (div_pos hBH2_pos hLHmax1_pos)
  have hBH2_hid : (W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
      (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)) * B_hid2 ≤ B_H2 := by
    have hB_le : B_hid2 ≤ Δ_1 / 2 := min_le_left _ _
    have hL_mono : W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
        (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1) ≤ L_H_max :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (m2StageLipCoeff_mono W (fun _ => m)
        (by linarith) (by linarith) (by linarith) (by linarith) zero_le_one
        (by linarith) (by linarith) (by linarith) (by linarith) (k + 1)) W.hL_pos.le)
        (Real.sqrt_nonneg _)
    calc _ ≤ (L_H_max + 1) * B_hid2 := mul_le_mul_of_nonneg_right (by linarith) hBhid2_pos.le
      _ ≤ (L_H_max + 1) * (B_H2 / (L_H_max + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hLHmax1_pos.le
      _ = B_H2 := mul_div_cancel₀ _ hLHmax1_pos.ne'
  let η_out_II : ℝ :=
    min 1 (min (1 / (4 * ((Λ_0 + B_H2) ^ 2 + 1))) (1 / ((Λ_0 + B_H2) * Real.sqrt 2 + 1)))
  have hden_o1 : (0 : ℝ) < 4 * ((Λ_0 + B_H2) ^ 2 + 1) := by positivity
  have hden_o2 : (0 : ℝ) < (Λ_0 + B_H2) * Real.sqrt 2 + 1 := by positivity
  have hη_out_pos : 0 < η_out_II := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hη_out_curv : η_out_II * 2 * (Λ_0 + B_H2) ^ 2 ≤ 1 / 2 := by
    have h1 : η_out_II ≤ 1 / (4 * ((Λ_0 + B_H2) ^ 2 + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    calc η_out_II * 2 * (Λ_0 + B_H2) ^ 2
        ≤ (1 / (4 * ((Λ_0 + B_H2) ^ 2 + 1))) * (2 * ((Λ_0 + B_H2) ^ 2 + 1)) := by
            have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (Λ_0 + B_H2) ^ 2)
            have hadd := mul_le_mul_of_nonneg_left
              (show 2 * (Λ_0 + B_H2) ^ 2 ≤ 2 * ((Λ_0 + B_H2) ^ 2 + 1) by linarith)
              (div_nonneg zero_le_one hden_o1.le)
            linarith
      _ = 1 / 2 := by field_simp [hden_o1.ne']; ring
  have hη_out_W : η_out_II * (Λ_0 + B_H2) * Real.sqrt 2 ≤ 1 := by
    have h1 : η_out_II ≤ 1 / ((Λ_0 + B_H2) * Real.sqrt 2 + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc η_out_II * (Λ_0 + B_H2) * Real.sqrt 2
        ≤ (1 / ((Λ_0 + B_H2) * Real.sqrt 2 + 1)) * ((Λ_0 + B_H2) * Real.sqrt 2 + 1) := by
            have := mul_le_mul_of_nonneg_right h1
              (by positivity : (0 : ℝ) ≤ (Λ_0 + B_H2) * Real.sqrt 2)
            have hadd := mul_le_mul_of_nonneg_left
              (show (Λ_0 + B_H2) * Real.sqrt 2 ≤ (Λ_0 + B_H2) * Real.sqrt 2 + 1 by linarith)
              (div_nonneg zero_le_one hden_o2.le)
            linarith
      _ = 1 := one_div_mul_cancel hden_o2.ne'
  let L_H_l2 : ℝ := W.L_σ * m2StageLipCoeff W (fun _ => m) (G_11 + B_hid2) (B_b11 + B_hid2)
    (G_st1 + B_hid2) (B_bst1 + B_hid2) 1 (k + 1) * Real.sqrt (R_X ^ 2 + 1)
  let G_hid_cap : ℝ := bareMLPHidGradCap W k m G_11 B_b11 G_st1 B_bst1 R_X B_hid2 Λ_W1
  have hLHl2_nn : 0 ≤ L_H_l2 :=
    mul_nonneg (mul_nonneg W.hL_pos.le (m2StageLipCoeff_nonneg W (fun _ => m)
      (by linarith) (by linarith) (by linarith) (by linarith) zero_le_one (k + 1)))
      (Real.sqrt_nonneg _)
  have hGhid_nn : 0 ≤ G_hid_cap :=
    bareMLPHidGradCap_nonneg W k m hG11 hBb11 hGst1 hBbst1 hRX hBhid2_pos.le hΛW1_nn
  let C_H : ℝ := L_H_l2 * (Λ_W1 + 1) * G_hid_cap
  have hCH_nn : 0 ≤ C_H := by dsimp [C_H]; positivity
  let η_hid_II : ℝ := min
    (η_out_II * B_hid2 / ((4 * L_1 / c_act + 1) * G_hid_cap + 1))
    (min ((η_out_II / 8) * c_act / (Real.sqrt 2 * C_H + 1))
         (Real.sqrt ((η_out_II / 8) * c_act / (2 * C_H ^ 2 + 1))))
  have hden_h1 : (0 : ℝ) < (4 * L_1 / c_act + 1) * G_hid_cap + 1 := by positivity
  have hden_h2 : (0 : ℝ) < Real.sqrt 2 * C_H + 1 := by positivity
  have hden_h3 : (0 : ℝ) < 2 * C_H ^ 2 + 1 := by positivity
  have hrhs_pos : 0 < (η_out_II / 8) * c_act := by positivity
  have hη_hid_pos : 0 < η_hid_II :=
    lt_min (div_pos (mul_pos hη_out_pos hBhid2_pos) hden_h1)
      (lt_min (div_pos hrhs_pos hden_h2) (Real.sqrt_pos.mpr (div_pos hrhs_pos hden_h3)))
  have hη_drift : (4 * L_1 / c_act + 1) * (η_hid_II * G_hid_cap) ≤ η_out_II * B_hid2 := by
    calc (4 * L_1 / c_act + 1) * (η_hid_II * G_hid_cap)
        = η_hid_II * ((4 * L_1 / c_act + 1) * G_hid_cap) := by ring
      _ ≤ (η_out_II * B_hid2 / ((4 * L_1 / c_act + 1) * G_hid_cap + 1)) *
            ((4 * L_1 / c_act + 1) * G_hid_cap + 1) :=
          mul_le_mul (min_le_left _ _) (by linarith) (by positivity) (by positivity)
      _ = η_out_II * B_hid2 := div_mul_cancel₀ _ hden_h1.ne'
  have hη_lin : Real.sqrt 2 * C_H * η_hid_II ≤ (η_out_II / 8) * c_act := by
    calc Real.sqrt 2 * C_H * η_hid_II
        = η_hid_II * (Real.sqrt 2 * C_H) := by ring
      _ ≤ ((η_out_II / 8) * c_act / (Real.sqrt 2 * C_H + 1)) * (Real.sqrt 2 * C_H + 1) :=
          mul_le_mul ((min_le_right _ _).trans (min_le_left _ _))
            (by linarith) (by positivity) (by positivity)
      _ = (η_out_II / 8) * c_act := div_mul_cancel₀ _ hden_h2.ne'
  have hη_quad : 2 * C_H ^ 2 * η_hid_II ^ 2 ≤ (η_out_II / 8) * c_act := by
    have hsq : η_hid_II ^ 2 ≤ (η_out_II / 8) * c_act / (2 * C_H ^ 2 + 1) :=
      (pow_le_pow_left₀ hη_hid_pos.le ((min_le_right _ _).trans (min_le_right _ _)) 2).trans_eq
        (Real.sq_sqrt (div_nonneg hrhs_pos.le hden_h3.le))
    calc 2 * C_H ^ 2 * η_hid_II ^ 2
        = η_hid_II ^ 2 * (2 * C_H ^ 2) := by ring
      _ ≤ ((η_out_II / 8) * c_act / (2 * C_H ^ 2 + 1)) * (2 * C_H ^ 2 + 1) :=
          mul_le_mul hsq (by linarith) (by positivity) (by positivity)
      _ = (η_out_II / 8) * c_act := div_mul_cancel₀ _ hden_h3.ne'
  exact ⟨B_H2, B_hid2, η_out_II, η_hid_II, hBH2_pos, hBhid2_pos, hη_out_pos, min_le_left _ _,
    hη_hid_pos, min_le_left _ _, hLeakCap, min_le_left _ _, hBH2_hid, hη_out_curv, hη_out_W,
    hη_drift, hη_lin, hη_quad⟩

/-- **General `(N = K * C, C ≥ 2, K ≥ 1, D_perp ≥ 0, k : ℕ)` Direct Anti-Vacuity Witness of
`two_phase_nonlazy_full_trajectory_discharge`**:
for ANY `(M2)` jet-mother wavelet `W` with `z_star ∈ W.S_active`, ANY depth `k : ℕ`, ANY class
count `C ≥ 2`, ANY samples-per-valley `K ≥ 1`, and ANY transverse within-valley diameter
`D_perp ≥ 0`, constructs a concrete dataset `(X, y)` of size `N = K * C` in `ℝ^{C + K}` with
`L^2(μ)` moment `≤ 1 + D_perp ^ 2` and strictly distinct within-valley samples whenever `2 ≤ K`
and `0 < D_perp`, together with a bare multiclass MLP `BareMLPParam k (C + 1) (C + K) C`, and
**literally instantiates `two_phase_nonlazy_full_trajectory_discharge`** to certify:
1. Strictly positive `0 < frobSq θ_0.W₁` and strictly un-converged `(1 / 4) < L(θ_0)`;
2. Strictly positive Phase-I & Phase-II step sizes `0 < η_I, η_hid_II, η_out_II`;
3. Exact Law-4 output common-mode conservation for ALL `t : ℕ`;
4. Finite CE arrival `∃ τ_star ≥ 1, L(traj τ_star) ≤ 1 / 4` with persistent macroscopic non-lazy
   Layer-1 displacement `0 < frobSq ((traj τ_star).W₁ - θ_0.W₁)` and `(traj τ_star).W₁ ≠ θ_0.W₁`. -/
theorem general_nc_two_phase_nonlazy_discharge_witness
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    (k C K : ℕ) (hC : 2 ≤ C) (hK : 1 ≤ K) (D_perp : ℝ) (_hD : 0 ≤ D_perp) :
    let X := generalNCData (K := K) hC D_perp
    let y := generalNCLabel (K := K) hC
    ∃ (θ_0 : BareMLPParam k (C + 1) (C + K) C) (η_I η_hid_II η_out_II : ℝ),
      0 < frobSq θ_0.W₁ ∧
      (1 / ((K * C : ℕ) : ℝ)) * ∑ s : Fin (K * C), vecNormSq (X s) ≤ 1 + D_perp ^ 2 ∧
      (2 ≤ K → 0 < D_perp → ∀ (c : Fin C) (j₁ j₂ : Fin K), j₁ ≠ j₂ →
        X (generalNCValleyIdx c j₁) ≠ X (generalNCValleyIdx c j₂)) ∧
      (1 / 4 : ℝ) < bareMLPEmpCELoss W.σ θ_0 X y ∧
      0 < η_I ∧ 0 < η_hid_II ∧ 0 < η_out_II ∧
      let traj := bareMLPTwoPhaseCESGDTraj W X y 1
        η_I η_I (fun _ => η_I) (fun _ => η_I) η_I η_I
        η_hid_II η_hid_II (fun _ => η_hid_II) (fun _ => η_hid_II) η_out_II η_out_II θ_0
      (∀ t : ℕ,
        ((traj t).W_out)ᵀ *ᵥ (fun _ => 1) = θ_0.W_outᵀ *ᵥ (fun _ => 1) ∧
        ∑ c : Fin C, (traj t).b_out c = ∑ c : Fin C, θ_0.b_out c) ∧
      ∃ τ_star : ℕ, 1 ≤ τ_star ∧
        bareMLPEmpCELoss W.σ (traj τ_star) X y ≤ 1 / 4 ∧
        0 < frobSq ((traj τ_star).W₁ - θ_0.W₁) ∧
        (traj τ_star).W₁ ≠ θ_0.W₁ := by
  intro X y
  let U := generalNCValleyBasis (K := K) hC
  obtain ⟨θ_0, hW1_pos, hloss0_gt, ⟨Δ_1, hΔ1_pos, hPhase1_disp⟩, hLeak1,
      ⟨μ_act, hμ_act_pos, hCoerc1⟩⟩ :=
    generalNCInit_phase1 W hz_star k C K hC hK D_perp
  let θ_1 := bareMLPCESGDTraj W X y 1 1 (fun _ => 1) (fun _ => 1) 1 1 θ_0 1
  let R_X : ℝ := Real.sqrt (1 + D_perp ^ 2)
  have hRX_nn : 0 ≤ R_X := Real.sqrt_nonneg _
  have hX_l2 : (1 / ((K * C : ℕ) : ℝ)) * ∑ s : Fin (K * C), vecNormSq (X s) ≤ R_X ^ 2 := by
    rw [show R_X ^ 2 = 1 + D_perp ^ 2 from Real.sq_sqrt (by positivity)]
    exact generalNCData_l2_le hC hK D_perp
  let G_11 := Real.sqrt (frobSq θ_1.W₁)
  let B_b11 := vecNorm θ_1.b₁
  let G_st1 := ∑ ℓ : Fin (k + 1), Real.sqrt (frobSq (θ_1.W_hid ℓ))
  let B_bst1 := ∑ ℓ : Fin (k + 1), vecNorm (θ_1.b_hid ℓ)
  let Λ_0 := Real.sqrt (frobSq ((1 / Real.sqrt ((K * C : ℕ) : ℝ)) • bareMLPAugFeatRaw W.σ X θ_1))
  have hG11_nn : 0 ≤ G_11 := Real.sqrt_nonneg _
  have hBb11_nn : 0 ≤ B_b11 := vecNorm_nonneg _
  have hGst1_nn : 0 ≤ G_st1 := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hBbst1_nn : 0 ≤ B_bst1 := Finset.sum_nonneg fun _ _ => vecNorm_nonneg _
  have hΛ0_nn : 0 ≤ Λ_0 := Real.sqrt_nonneg _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  let c_U : ℝ := (1 - Real.exp (-(1 / 4 : ℝ))) ^ 2 / ((K : ℝ) ^ 2 * (C : ℝ))
  have hcU_pos : 0 < c_U := by
    have hgap : 0 < 1 - Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 4 : ℝ) < 0)]
    dsimp [c_U]
    positivity
  let L_1 : ℝ := bareMLPEmpCELoss W.σ θ_1 X y
  have hL1_nn : 0 ≤ L_1 := bareMLPEmpCELoss_nonneg W.σ θ_1 X y
  obtain ⟨B_H2, B_hid2, η_out_II, η_hid_II, hBH2_pos, hBhid2_pos, hη_out_pos, hη_out_1, hη_hid_pos,
      hBH2_act, hLeakCap, hBhid2_nonlazy, hBH2_hid, hη_out_curv, hη_out_W, hη_drift, hη_lin,
      hη_quad⟩ :=
    general_phase2_params_exist W k (C + 1)
      (W_out1 := Real.sqrt (frobSq θ_1.W_out + vecNormSq θ_1.b_out))
      hRX_nn hΔ1_pos hG11_nn hBb11_nn hGst1_nn hBbst1_nn hΛ0_nn hL1_nn
      (Real.sqrt_nonneg _) hμ_act_pos hcU_pos
  have hWst1_op : ∀ ℓ : Fin (k + 1), ∀ v : Fin (C + 1) → ℝ,
      vecNorm (θ_1.W_hid ℓ *ᵥ v) ≤ G_st1 * vecNorm v :=
    fun ℓ v => (mat_mulVec_norm_le_frob _ v).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun r : Fin (k + 1) => Real.sqrt (frobSq (θ_1.W_hid r)))
        (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ ℓ)) (vecNorm_nonneg v))
  have hWstT1_op : ∀ ℓ : Fin (k + 1), ∀ v : Fin (C + 1) → ℝ,
      vecNorm ((θ_1.W_hid ℓ)ᵀ *ᵥ v) ≤ G_st1 * vecNorm v := fun ℓ v => by
    have hT : Real.sqrt (frobSq (θ_1.W_hid ℓ)ᵀ) ≤ G_st1 := by
      rw [frobSq_transpose]
      exact Finset.single_le_sum (f := fun r : Fin (k + 1) => Real.sqrt (frobSq (θ_1.W_hid r)))
        (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ ℓ)
    exact (mat_mulVec_norm_le_frob _ v).trans (mul_le_mul_of_nonneg_right hT (vecNorm_nonneg v))
  have hbst1_op : ∀ ℓ : Fin (k + 1), vecNorm (θ_1.b_hid ℓ) ≤ B_bst1 := fun ℓ =>
    Finset.single_le_sum (f := fun r : Fin (k + 1) => vecNorm (θ_1.b_hid r))
      (fun _ _ => vecNorm_nonneg _) (Finset.mem_univ ℓ)
  have h2ph := two_phase_nonlazy_full_trajectory_discharge W
    (k := k) (m := C + 1) (d := C + K) (C := C) (N := K * C) (r_task := C)
    (Nat.mul_pos (by omega) (by omega)) hC X y U 1 le_rfl
    1 1 (fun _ => 1) (fun _ => 1) 1 1
    η_hid_II η_hid_II (fun _ => η_hid_II) (fun _ => η_hid_II) η_out_II θ_0
    (Δ_1 := Δ_1) (R_X := R_X) (G_11 := G_11) (B_b11 := B_b11) (G_st1 := G_st1) (B_bst1 := B_bst1)
    (μ_act := μ_act) (δ_0 := 0) (Λ_0 := Λ_0) (B_H2 := B_H2) (B_hid2 := B_hid2)
    (c_U := c_U) (θ_leak := 1 / 2) (η_hid_sc := η_hid_II) (ε_goal := 1 / 4)
    (generalNCValleyBasis_orthonormal hC hK) hΔ1_pos hRX_nn hG11_nn hBb11_nn hGst1_nn hBbst1_nn
    hμ_act_pos le_rfl hΛ0_nn hBH2_pos.le hBhid2_pos.le hcU_pos (by norm_num) (by norm_num)
    (by norm_num) hX_l2 hPhase1_disp
    (fun v => mat_mulVec_norm_le_frob _ v)
    le_rfl hWst1_op hWstT1_op hbst1_op
    hCoerc1 hLeak1
    (fun G => (frobSq_mul_le _ G).trans_eq (by dsimp [Λ_0]; rw [Real.sq_sqrt (frobSq_nonneg _)]))
    hLeakCap (fun θ _ _ hlt => generalNC_subspace_residual_floor hC hK W X θ hlt)
    hBH2_act hBH2_hid hBhid2_nonlazy
    hη_out_pos hη_out_1 hη_out_curv hη_out_W hη_hid_pos.le
    hη_hid_pos.le le_rfl hη_hid_pos.le le_rfl (fun _ => hη_hid_pos.le) (fun _ => le_rfl)
    (fun _ => hη_hid_pos.le) (fun _ => le_rfl)
    hη_drift hη_lin hη_quad
  obtain ⟨_, hLaw4, _, τ_star, hT1_le, _, hloss_arr, _, _, _, _, hmacro_sq, hne⟩ := h2ph
  exact ⟨θ_0, 1, η_hid_II, η_out_II, hW1_pos, generalNCData_l2_le hC hK D_perp,
    fun _ hDpos c j₁ j₂ hne_j => generalNCData_within_valley_ne hC hDpos c j₁ j₂ hne_j,
    hloss0_gt, zero_lt_one, hη_hid_pos, hη_out_pos, hLaw4,
    τ_star, hT1_le, hloss_arr, lt_of_lt_of_le (by positivity) hmacro_sq, hne⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCNonlazyWitness
