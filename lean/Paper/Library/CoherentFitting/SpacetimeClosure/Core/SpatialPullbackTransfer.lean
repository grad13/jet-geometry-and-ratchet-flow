module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle
public import Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear
public import Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
public import Paper.Library.RatchetFlow.Semigroupoid.UniversalTwoJetSecant
public import Paper.Library.CoherentFitting.PillarNecessity.WaveletAbsorbedRatchetClosure
public import Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.Core.SpatialPullbackTransfer` — Spatial Coherent Pullback & `(M2)` Secant Transfer

Pure-Mathlib (`v4.35.0`), limit-purged spatial ratchet primitives shared by `SpatialRatchetFlow`:
1. Orthogonal coherent pullback projection (`coherentPullbackProj`, `coherentPullbackProj_spec`).
2. Active-bulk unsaturation and `(M2)` wavelet tail outlier silencing (`preact_active_and_tail_of_vec`).
3. Scale-`W.h` and `(W.h + r_act)` monotonicity floors (`m2_active_ball_contrasts`) and signed
   sibling secant transfer inequalities (`sibling_w_eff_transfer`, `sibling_macro_subset_transfer`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetFlow

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le
    vecNorm_sum_le dotProduct_le_vecNorm_mul)
open Paper.Library.RatchetFlow.Semigroupoid.UniversalTwoJetSecant
  (siblingSymSecant chordSecant_bounds siblingSymSecant_eq_chordSecant sibling_diff_eq_symSecant)
open Paper.Library.CoherentFitting.PillarNecessity.WaveletAbsorbedRatchetClosure
  (waveletDual tailOutliers waveletOutlierPairing wavelet_tail_outlier_pairing_discharge)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (pairing dot_self_eq_zero_iff)
open Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
  (HasClassMargin spikeMemorizer)

noncomputable section
set_option autoImplicit false

lemma abs_dot_le_vecNorm_mul {m : ℕ} (x y : Fin m → ℝ) :
    |x ⬝ᵥ y| ≤ vecNorm x * vecNorm y := by
  refine abs_le.mpr ⟨?_, dotProduct_le_vecNorm_mul x y⟩
  have hn := dotProduct_le_vecNorm_mul (-x) y
  have hvn : vecNorm (-x) = vecNorm x := by unfold vecNorm vecNormSq; simp
  rw [neg_dotProduct, hvn] at hn
  linarith

private lemma vecNormSq_eq_dot {p : ℕ} (v : Fin p → ℝ) : vecNormSq v = v ⬝ᵥ v := by
  simp [vecNormSq, dotProduct, sq]

/-! ## Section 1 — Orthogonal Coherent Pullback Projection (`coherentPullbackProj`) -/

/-- Orthogonal coherent pullback projection of `x` onto `col(Q) + span(u_B)`. -/
def coherentPullbackProj {m r_task : ℕ} (Q : Matrix (Fin m) (Fin r_task) ℝ)
    (u_B x : Fin m → ℝ) : Fin m → ℝ :=
  let r_B := u_B - Q *ᵥ (Qᵀ *ᵥ u_B)
  Q *ᵥ (Qᵀ *ᵥ x) + ((r_B ⬝ᵥ x) / vecNormSq r_B) • r_B

/-- **Orthogonal Coherent Pullback Splitting Specification**:
given `Qᵀ * Q = 1`, splitting `x = H_coh + H_perp` with `H_coh = coherentPullbackProj Q u_B x`
annihilates both `Qᵀ *ᵥ H_perp = 0` and `u_B ⬝ᵥ H_perp = 0`, is orthogonal (`H_coh ⬝ᵥ H_perp = 0`),
and preserves exact Pythagorean energy `vecNormSq H_coh + vecNormSq H_perp = vecNormSq x`. -/
theorem coherentPullbackProj_spec {m r_task : ℕ}
    (Q : Matrix (Fin m) (Fin r_task) ℝ) (u_B x : Fin m → ℝ) (hQ : Qᵀ * Q = 1) :
    let H_coh : Fin m → ℝ := coherentPullbackProj Q u_B x
    let H_perp : Fin m → ℝ := x - H_coh
    H_coh + H_perp = x ∧ Qᵀ *ᵥ H_perp = 0 ∧ u_B ⬝ᵥ H_perp = 0 ∧ H_coh ⬝ᵥ H_perp = 0 ∧
    vecNormSq H_coh + vecNormSq H_perp = vecNormSq x ∧
    vecNorm H_coh ≤ vecNorm x ∧ vecNorm H_perp ≤ vecNorm x := by
  intro H_coh H_perp
  set r_B : Fin m → ℝ := u_B - Q *ᵥ (Qᵀ *ᵥ u_B)
  set α : ℝ := (r_B ⬝ᵥ x) / vecNormSq r_B
  have hsum : H_coh + H_perp = x := add_sub_cancel H_coh x
  have hQ_proj : ∀ v : Fin m → ℝ, Qᵀ *ᵥ (Q *ᵥ (Qᵀ *ᵥ v)) = Qᵀ *ᵥ v := fun v => by
    rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hQrB : Qᵀ *ᵥ r_B = 0 := by
    dsimp [r_B]
    rw [Matrix.mulVec_sub, hQ_proj u_B, sub_self]
  have hQperp : Qᵀ *ᵥ H_perp = 0 := by
    have hQH : Qᵀ *ᵥ H_coh = Qᵀ *ᵥ x := by
      change Qᵀ *ᵥ (Q *ᵥ (Qᵀ *ᵥ x) + α • r_B) = Qᵀ *ᵥ x
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hQ_proj x, hQrB, smul_zero, add_zero]
    dsimp [H_perp]
    rw [Matrix.mulVec_sub, hQH, sub_self]
  have hQ_orth : ∀ w : Fin r_task → ℝ, (Q *ᵥ w) ⬝ᵥ H_perp = 0 := fun w => by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQperp,
      zero_dotProduct]
  have hrB_perp : r_B ⬝ᵥ H_perp = 0 := by
    have hrQ : r_B ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ x)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQrB, zero_dotProduct]
    change r_B ⬝ᵥ (x - (Q *ᵥ (Qᵀ *ᵥ x) + α • r_B)) = 0
    rw [dotProduct_sub, dotProduct_add, hrQ, zero_add, dotProduct_smul, smul_eq_mul,
      ← vecNormSq_eq_dot]
    by_cases h0 : vecNormSq r_B = 0
    · have hr0 : r_B = 0 := (dot_self_eq_zero_iff r_B).mp ((vecNormSq_eq_dot r_B).symm.trans h0)
      rw [h0, mul_zero]; simp [hr0]
    · dsimp [α]
      rw [div_mul_cancel₀ _ h0, sub_self]
  have huB_perp : u_B ⬝ᵥ H_perp = 0 := by
    have hu_eq : u_B = Q *ᵥ (Qᵀ *ᵥ u_B) + r_B := (add_sub_cancel (Q *ᵥ (Qᵀ *ᵥ u_B)) u_B).symm
    rw [hu_eq, add_dotProduct, hQ_orth _, hrB_perp, add_zero]
  have hcoh_perp : H_coh ⬝ᵥ H_perp = 0 := by
    change (Q *ᵥ (Qᵀ *ᵥ x) + α • r_B) ⬝ᵥ H_perp = 0
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hQ_orth _, hrB_perp, mul_zero, add_zero]
  have hpyth : vecNormSq H_coh + vecNormSq H_perp = vecNormSq x := by
    rw [← hsum, vecNormSq_eq_dot, vecNormSq_eq_dot, vecNormSq_eq_dot, add_dotProduct,
      dotProduct_add, dotProduct_add, hcoh_perp, dotProduct_comm H_perp H_coh, hcoh_perp]
    ring
  exact ⟨hsum, hQperp, huB_perp, hcoh_perp, hpyth,
    Real.sqrt_le_sqrt (by linarith [vecNormSq_nonneg H_perp]),
    Real.sqrt_le_sqrt (by linarith [vecNormSq_nonneg H_coh])⟩

/-! ## Section 2 — Active-Bulk Unsaturation, Tail Outlier Silencing & Secant Transfer Helpers -/

lemma preact_active_and_tail_of_vec (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) {m r_task : ℕ} (hm : 0 < m)
    (W_0 Δ_res : Matrix (Fin m) (Fin m) ℝ) (U_coh Q : Matrix (Fin m) (Fin r_task) ℝ)
    (b_t h : Fin m → ℝ) (V_mat C_mat : Matrix (Fin m) (Fin r_task) ℝ)
    {σ_hid B_res B_dc B_h B_val ρ_out Z_0 : ℝ} (hBres : 0 ≤ B_res) (hBh : 0 ≤ B_h)
    (hop : ∀ u : Fin m → ℝ, vecNorm (W_0 *ᵥ u) ≤ 4 * σ_hid * vecNorm u)
    (hres : frobSq Δ_res ≤ B_res ^ 2) (hZ0 : 0 < Z_0) (hZ_tail : W.Z_tail ≤ Z_0)
    (hC_mat : ∀ j : Fin m, ∀ b : Fin r_task, |C_mat j b| ≤ 1)
    (hbt : vecNorm (b_t - ((fun _ : Fin m => m2ActiveCenter W hz_star) -
      (W_0 + U_coh * Qᵀ + Δ_res) *ᵥ (fun _ => W.σ (m2ActiveCenter W hz_star)))) ≤
      B_dc * Real.sqrt (m : ℝ))
    (hh : vecNormSq (h - fun _ => W.σ (m2ActiveCenter W hz_star)) ≤ (m : ℝ) * B_h ^ 2)
    (hQh : vecNorm (Qᵀ *ᵥ (h - fun _ => W.σ (m2ActiveCenter W hz_star))) ≤ B_val)
    (hρ : (((4 * σ_hid + B_res) * B_h +
      Real.sqrt (frobSq U_coh) * B_val / Real.sqrt (m : ℝ) + B_dc) /
      (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ))) ^ 2 ≤ ρ_out) :
    let z_2 := m2ActiveCenter W hz_star
    let w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    let B_eff :=
      (4 * σ_hid + B_res) * B_h + Real.sqrt (frobSq U_coh) * B_val / Real.sqrt (m : ℝ) + B_dc
    let E_l2 := (B_eff + |z_2|) ^ 2 * (m : ℝ)
    let z : Fin m → ℝ := fun i => ((W_0 + U_coh * Qᵀ + Δ_res) *ᵥ h) i + b_t i
    let U_act := Finset.univ.filter (fun i : Fin m => |z i - z_2| ≤ r_act)
    let S_out := tailOutliers z Z_0
    let F_tilde := pairing (waveletDual W V_mat z) C_mat
    let F_out := waveletOutlierPairing W V_mat C_mat z S_out
    (1 - ρ_out) * (m : ℝ) ≤ (U_act.card : ℝ) ∧
    (∀ i ∈ U_act, w_min ≤ symSecant W.σ W.h (z i)) ∧
    w_min * (1 - ρ_out) ≤ (1 / (m : ℝ)) * ∑ i : Fin m, symSecant W.σ W.h (z i) ∧
    ∑ j : Fin m, (z j) ^ 2 ≤ E_l2 ∧ (S_out.card : ℝ) ≤ E_l2 / Z_0 ^ 2 ∧
    frobSq F_out ≤ (r_task : ℝ) * (S_out.card : ℝ) * (W.φ_tail Z_0) ^ 2 * frobSq V_mat ∧
    frobSq F_out ≤ ((r_task : ℝ) * E_l2 / Z_0 ^ 2) * (W.φ_tail Z_0) ^ 2 * frobSq V_mat ∧
    (∀ {θ_out μ_F : ℝ}, 0 ≤ θ_out → θ_out ≤ 1 →
      (r_task : ℝ) * (S_out.card : ℝ) * (W.φ_tail Z_0) ^ 2 * frobSq V_mat ≤
        θ_out ^ 2 * μ_F ^ 2 →
      (∀ u : Fin r_task → ℝ,
        μ_F ^ 2 * ∑ i : Fin r_task, (u i) ^ 2 ≤ ∑ i : Fin r_task, (F_tilde.mulVec u i) ^ 2) →
      (∀ u : Fin r_task → ℝ,
        ∑ i : Fin r_task, (F_out.mulVec u i) ^ 2 ≤
          θ_out ^ 2 * ∑ i : Fin r_task, (F_tilde.mulVec u i) ^ 2) ∧
      (1 - θ_out) ^ r_task * |F_tilde.det| ≤ |(F_tilde - F_out).det|) := by
  intro z_2 w_min r_act B_eff E_l2 z U_act S_out F_tilde F_out
  obtain ⟨_, hw_pos, hr_pos, _, _, _, hball⟩ := m2ActiveCenter_spec W hz_star
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hres_op : ∀ v : Fin m → ℝ, vecNorm (Δ_res *ᵥ v) ≤ B_res * vecNorm v := fun v =>
    (mat_mulVec_norm_le_frob Δ_res v).trans
      (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hres).trans_eq (Real.sqrt_sq hBres))
        (vecNorm_nonneg v))
  let constσ : Fin m → ℝ := fun _ => W.σ z_2
  let δh : Fin m → ℝ := h - constσ
  let dc : Fin m → ℝ := b_t - ((fun _ : Fin m => z_2) - (W_0 + U_coh * Qᵀ + Δ_res) *ᵥ constσ)
  have hh_vn : vecNorm δh ≤ Real.sqrt (m : ℝ) * B_h := by
    have hrt := Real.sqrt_le_sqrt hh
    rwa [Real.sqrt_mul hm_pos.le, Real.sqrt_sq hBh] at hrt
  have h4σ_nn : 0 ≤ 4 * σ_hid := by
    have hv_pos : 0 < vecNorm (1 : Fin m → ℝ) := by
      have hsq : vecNormSq (1 : Fin m → ℝ) = (m : ℝ) := by simp [vecNormSq]
      unfold vecNorm; rw [hsq]; exact hsqrt_m
    exact nonneg_of_mul_nonneg_left ((vecNorm_nonneg _).trans (hop 1)) hv_pos
  have hWt_vn : vecNorm ((W_0 + U_coh * Qᵀ + Δ_res) *ᵥ δh) ≤
      ((4 * σ_hid + B_res) * B_h + Real.sqrt (frobSq U_coh) * B_val / Real.sqrt (m : ℝ)) *
        Real.sqrt (m : ℝ) := by
    rw [Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    have ht12 := vecNorm_add_le (W_0 *ᵥ δh + U_coh *ᵥ (Qᵀ *ᵥ δh)) (Δ_res *ᵥ δh)
    have ht1 := vecNorm_add_le (W_0 *ᵥ δh) (U_coh *ᵥ (Qᵀ *ᵥ δh))
    have hb0 : vecNorm (W_0 *ᵥ δh) ≤ 4 * σ_hid * (Real.sqrt (m : ℝ) * B_h) :=
      (hop δh).trans (mul_le_mul_of_nonneg_left hh_vn h4σ_nn)
    have hbc : vecNorm (U_coh *ᵥ (Qᵀ *ᵥ δh)) ≤ Real.sqrt (frobSq U_coh) * B_val :=
      (mat_mulVec_norm_le_frob U_coh (Qᵀ *ᵥ δh)).trans
        (mul_le_mul_of_nonneg_left hQh (Real.sqrt_nonneg _))
    have hbr : vecNorm (Δ_res *ᵥ δh) ≤ B_res * (Real.sqrt (m : ℝ) * B_h) :=
      (hres_op δh).trans (mul_le_mul_of_nonneg_left hh_vn hBres)
    have hrew : 4 * σ_hid * (Real.sqrt (m : ℝ) * B_h) + Real.sqrt (frobSq U_coh) * B_val +
        B_res * (Real.sqrt (m : ℝ) * B_h) = ((4 * σ_hid + B_res) * B_h +
          Real.sqrt (frobSq U_coh) * B_val / Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) := by
      field_simp [hsqrt_m.ne']; ring
    linarith
  have hz_diff : z - (fun _ : Fin m => z_2) = (W_0 + U_coh * Qᵀ + Δ_res) *ᵥ δh + dc := by
    ext i
    simp only [z, δh, dc, constσ, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]
    ring
  have hz_diff_vn : vecNorm (z - fun _ : Fin m => z_2) ≤ B_eff * Real.sqrt (m : ℝ) := by
    rw [hz_diff]
    have hadd := vecNorm_add_le ((W_0 + U_coh * Qᵀ + Δ_res) *ᵥ δh) dc
    have hbt' : vecNorm dc ≤ B_dc * Real.sqrt (m : ℝ) := hbt
    dsimp [B_eff]
    linarith
  have hz_diff_sq : vecNormSq (z - fun _ : Fin m => z_2) ≤ B_eff ^ 2 * (m : ℝ) := by
    rw [← sq_vecNorm]
    exact (pow_le_pow_left₀ (vecNorm_nonneg _) hz_diff_vn 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hm_pos.le])
  let S_bulk : Finset (Fin m) := Finset.univ \ U_act
  have hS_mul : (S_bulk.card : ℝ) * r_act ^ 2 ≤ vecNormSq (z - fun _ : Fin m => z_2) := by
    calc (S_bulk.card : ℝ) * r_act ^ 2 = ∑ _i ∈ S_bulk, r_act ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S_bulk, ((z - fun _ : Fin m => z_2) i) ^ 2 := Finset.sum_le_sum fun i hi => by
          have hnot : ¬ (|z i - z_2| ≤ r_act) := (Finset.mem_sdiff.mp hi).2 ∘
            fun hm' => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm'⟩
          have hgt : r_act < |(z - fun _ : Fin m => z_2) i| := by
            simp only [Pi.sub_apply]; linarith
          exact (pow_le_pow_left₀ hr_pos.le hgt.le 2).trans_eq (sq_abs _)
      _ ≤ vecNormSq (z - fun _ : Fin m => z_2) := by
          unfold vecNormSq; exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hS_le : (S_bulk.card : ℝ) ≤ ρ_out * (m : ℝ) := by
    have hdiv : (S_bulk.card : ℝ) ≤ (B_eff / r_act) ^ 2 * (m : ℝ) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hr_pos)]
      exact hS_mul.trans hz_diff_sq
    exact hdiv.trans (mul_le_mul_of_nonneg_right hρ hm_pos.le)
  have hUS : (U_act.card : ℝ) + (S_bulk.card : ℝ) = (m : ℝ) := by
    exact_mod_cast (by simpa [S_bulk, Finset.compl_eq_univ_sdiff, Fintype.card_fin] using
      Finset.card_add_card_compl U_act : U_act.card + S_bulk.card = m)
  have hU_lb : (1 - ρ_out) * (m : ℝ) ≤ (U_act.card : ℝ) := by linarith
  have hU_sec : ∀ i ∈ U_act, w_min ≤ symSecant W.σ W.h (z i) := fun i hi =>
    hball (z i) (Finset.mem_filter.mp hi).2
  have havg : w_min * (1 - ρ_out) ≤ (1 / (m : ℝ)) * ∑ i : Fin m, symSecant W.σ W.h (z i) := by
    have hsumU : (U_act.card : ℝ) * w_min ≤ ∑ i : Fin m, symSecant W.σ W.h (z i) :=
      ((show (U_act.card : ℝ) * w_min = ∑ _i ∈ U_act, w_min by
          simp [Finset.sum_const, nsmul_eq_mul]).le.trans (Finset.sum_le_sum hU_sec)).trans
        (Finset.sum_le_univ_sum_of_nonneg fun i => (W.symSecant_regularity (z i) 0).1.1)
    calc w_min * (1 - ρ_out)
        = (1 / (m : ℝ)) * (((1 - ρ_out) * (m : ℝ)) * w_min) := by field_simp [hm_pos.ne']
      _ ≤ (1 / (m : ℝ)) * ((U_act.card : ℝ) * w_min) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU_lb hw_pos.le) (by positivity)
      _ ≤ (1 / (m : ℝ)) * ∑ i : Fin m, symSecant W.σ W.h (z i) :=
            mul_le_mul_of_nonneg_left hsumU (by positivity)
  have hc_vn : vecNorm (fun _ : Fin m => z_2) = |z_2| * Real.sqrt (m : ℝ) := by
    unfold vecNorm vecNormSq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq_eq_abs, mul_comm]
  have hz_vn : vecNorm z ≤ (B_eff + |z_2|) * Real.sqrt (m : ℝ) := by
    rw [show z = (z - fun _ : Fin m => z_2) + (fun _ : Fin m => z_2) by ext i; simp]
    have hadd := vecNorm_add_le (z - fun _ : Fin m => z_2) (fun _ : Fin m => z_2)
    rw [hc_vn] at hadd
    linarith
  have hz_sq : ∑ j : Fin m, (z j) ^ 2 ≤ E_l2 := by
    change vecNormSq z ≤ E_l2
    rw [← sq_vecNorm]
    exact (pow_le_pow_left₀ (vecNorm_nonneg _) hz_vn 2).trans_eq
      (by dsimp [E_l2]; rw [mul_pow, Real.sq_sqrt hm_pos.le])
  have htail := wavelet_tail_outlier_pairing_discharge W V_mat C_mat z hZ0 hZ_tail hC_mat hz_sq
  dsimp only at htail
  exact ⟨hU_lb, hU_sec, havg, hz_sq, htail.1, htail.2.1, htail.2.2.1, htail.2.2.2⟩

private lemma half_diff_abs_arg_le (W : OrderKJetMotherWavelet) (z_bar Δz : ℝ) :
    (W.σ (z_bar + |Δz|) - W.σ (z_bar - |Δz|)) / 2 ≤
      |(W.σ (z_bar + Δz) - W.σ (z_bar - Δz)) / 2| := by
  rcases le_total 0 Δz with h | h
  · rw [abs_of_nonneg h]; exact le_abs_self _
  · rw [abs_of_nonpos h, ← sub_eq_add_neg, sub_neg_eq_add, ← abs_neg]
    have heq : (W.σ (z_bar - Δz) - W.σ (z_bar + Δz)) / 2 =
        -((W.σ (z_bar + Δz) - W.σ (z_bar - Δz)) / 2) := by
      ring
    rw [heq]; exact le_abs_self _

lemma m2_active_ball_contrasts (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) {z_bar Δz : ℝ}
    (hz : |z_bar - m2ActiveCenter W hz_star| ≤ W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) :
    (W.h ≤ |Δz| →
      (W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)) / 2 ≤ |(W.σ (z_bar + Δz) - W.σ (z_bar - Δz)) / 2|) ∧
    (W.h + W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ) ≤ |Δz| →
      W.κ_wave / (2 : ℝ) ^ (W.k_star - 1) ≤ |(W.σ (z_bar + Δz) - W.σ (z_bar - Δz)) / 2|) := by
  obtain ⟨_, _, _, _, hgap, _, _⟩ := m2ActiveCenter_spec W hz_star
  set z_2 : ℝ := m2ActiveCenter W hz_star
  set Δ_star : ℝ := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
  set r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
  have habs := half_diff_abs_arg_le W z_bar Δz
  refine ⟨fun hΔ => ?_, fun hΔ => ?_⟩
  · have hL_pos : W.σ (z_2 + W.h) - W.σ (z_bar + W.h) ≤ W.L_σ * r_act := by
      have hl := W.hσ_lip (z_2 + W.h) (z_bar + W.h)
      rw [show (z_2 + W.h) - (z_bar + W.h) = -(z_bar - z_2) by ring, abs_neg] at hl
      exact (le_abs_self _).trans (hl.trans (mul_le_mul_of_nonneg_left hz W.hL_pos.le))
    have hL_neg : W.σ (z_bar - W.h) - W.σ (z_2 - W.h) ≤ W.L_σ * r_act := by
      have hl := W.hσ_lip (z_bar - W.h) (z_2 - W.h)
      rw [show (z_bar - W.h) - (z_2 - W.h) = z_bar - z_2 by ring] at hl
      exact (le_abs_self _).trans (hl.trans (mul_le_mul_of_nonneg_left hz W.hL_pos.le))
    have hLr_eq : W.L_σ * r_act = Δ_star / 2 := by
      dsimp [r_act, Δ_star]
      have hk : W.k_star = (W.k_star - 1) + 1 := by have := W.hk_ge_two; omega
      nth_rw 1 [hk]; rw [pow_succ]; field_simp [W.hL_pos.ne']
    have hmono : W.σ (z_bar + W.h) - W.σ (z_bar - W.h) ≤
        W.σ (z_bar + |Δz|) - W.σ (z_bar - |Δz|) :=
      sub_le_sub (W.hσ_mono _ _ (by linarith)) (W.hσ_mono _ _ (by linarith))
    linarith
  · obtain ⟨_, _⟩ := abs_le.mp hz
    have hpos : W.σ (z_2 + W.h) ≤ W.σ (z_bar + |Δz|) := W.hσ_mono _ _ (by linarith)
    have hneg : W.σ (z_bar - |Δz|) ≤ W.σ (z_2 - W.h) := W.hσ_mono _ _ (by linarith)
    linarith

lemma sibling_w_eff_transfer {m : ℕ} (v Δz σ_diff s : Fin m → ℝ) {L_σ w_eff : ℝ}
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ L_σ ∧ σ_diff i = s i * Δz i) :
    let S_low := Finset.univ.filter (fun i : Fin m => s i < w_eff)
    let S_neg := Finset.univ.filter (fun i : Fin m => v i * Δz i < 0)
    w_eff * (v ⬝ᵥ Δz) - w_eff * ∑ i ∈ S_low, |v i * Δz i| -
      (L_σ - w_eff) * ∑ i ∈ S_neg, |v i * Δz i| ≤ v ⬝ᵥ σ_diff := by
  intro S_low S_neg
  have hpt : ∀ i : Fin m, w_eff * (v i * Δz i) - (if i ∈ S_low then w_eff * |v i * Δz i| else 0) -
      (if i ∈ S_neg then (L_σ - w_eff) * |v i * Δz i| else 0) ≤ v i * σ_diff i := fun i => by
    obtain ⟨hs0, hsL, hσ⟩ := hs i
    rw [hσ, show v i * (s i * Δz i) = s i * (v i * Δz i) by ring]
    by_cases hneg : v i * Δz i < 0 <;> by_cases hlow : s i < w_eff
    · have h1 : i ∈ S_low := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlow⟩
      have h2 : i ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩
      simp only [h1, h2, ↓reduceIte, abs_of_neg hneg]
      linarith [mul_nonneg (by linarith : 0 ≤ w_eff + (L_σ - s i))
        (by linarith : 0 ≤ -(v i * Δz i))]
    · have h1 : i ∉ S_low := fun hm => hlow (Finset.mem_filter.mp hm).2
      have h2 : i ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩
      simp only [h1, h2, ↓reduceIte, abs_of_neg hneg, sub_zero]
      linarith [mul_nonneg (sub_nonneg.mpr hsL) (by linarith : 0 ≤ -(v i * Δz i))]
    · have h1 : i ∈ S_low := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlow⟩
      have h2 : i ∉ S_neg := fun hm => hneg (Finset.mem_filter.mp hm).2
      have hnn : 0 ≤ v i * Δz i := le_of_not_gt hneg
      simp only [h1, h2, ↓reduceIte, abs_of_nonneg hnn, sub_zero]
      linarith [mul_nonneg hs0 hnn]
    · have h1 : i ∉ S_low := fun hm => hlow (Finset.mem_filter.mp hm).2
      have h2 : i ∉ S_neg := fun hm => hneg (Finset.mem_filter.mp hm).2
      have hnn : 0 ≤ v i * Δz i := le_of_not_gt hneg
      simp only [h1, h2, ↓reduceIte, sub_zero]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt hlow) hnn
  have hlhs : ∑ i : Fin m, (w_eff * (v i * Δz i) - (if i ∈ S_low then w_eff * |v i * Δz i| else 0) -
      (if i ∈ S_neg then (L_σ - w_eff) * |v i * Δz i| else 0)) =
      w_eff * (v ⬝ᵥ Δz) - w_eff * ∑ i ∈ S_low, |v i * Δz i| -
        (L_σ - w_eff) * ∑ i ∈ S_neg, |v i * Δz i| := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  exact hlhs ▸ Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i

lemma sibling_macro_subset_transfer {m : ℕ} (v Δz σ_diff s : Fin m → ℝ) {L_σ M_floor : ℝ}
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ L_σ ∧ σ_diff i = s i * Δz i)
    (M_sub : Finset (Fin m)) (hM_sub : ∀ i ∈ M_sub, 0 ≤ v i * Δz i ∧ M_floor ≤ |σ_diff i|) :
    let S_neg := Finset.univ.filter (fun i : Fin m => v i * Δz i < 0)
    M_floor * ∑ i ∈ M_sub, |v i| - L_σ * ∑ i ∈ S_neg, |v i * Δz i| ≤ v ⬝ᵥ σ_diff := by
  intro S_neg
  have hpt : ∀ i : Fin m, (if i ∈ M_sub then M_floor * |v i| else 0) -
      (if i ∈ S_neg then L_σ * |v i * Δz i| else 0) ≤ v i * σ_diff i := fun i => by
    obtain ⟨hs0, hsL, hσ⟩ := hs i
    have hmul_eq : v i * σ_diff i = s i * (v i * Δz i) := by rw [hσ]; ring
    by_cases hneg : v i * Δz i < 0
    · have hiM : i ∉ M_sub := fun hm => not_le.mpr hneg (hM_sub i hm).1
      have hiN : i ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩
      simp only [hiM, hiN, ↓reduceIte, zero_sub, abs_of_neg hneg]
      rw [hmul_eq]; linarith [mul_nonneg (sub_nonneg.mpr hsL) (by linarith : 0 ≤ -(v i * Δz i))]
    · have hnn : 0 ≤ v i * Δz i := le_of_not_gt hneg
      have hiN : i ∉ S_neg := fun hm => hneg (Finset.mem_filter.mp hm).2
      have hvs_nn : 0 ≤ v i * σ_diff i := hmul_eq ▸ mul_nonneg hs0 hnn
      by_cases hiM : i ∈ M_sub
      · simp only [hiM, hiN, ↓reduceIte, sub_zero]
        have hM_le : M_floor * |v i| ≤ |v i| * |σ_diff i| := by
          rw [mul_comm M_floor]; exact mul_le_mul_of_nonneg_left (hM_sub i hiM).2 (abs_nonneg (v i))
        rwa [← abs_mul, abs_of_nonneg hvs_nn] at hM_le
      · simp only [hiM, hiN, ↓reduceIte, sub_zero]; exact hvs_nn
  have hlhs : ∑ i : Fin m, ((if i ∈ M_sub then M_floor * |v i| else 0) -
      (if i ∈ S_neg then L_σ * |v i * Δz i| else 0)) =
      M_floor * ∑ i ∈ M_sub, |v i| - L_σ * ∑ i ∈ S_neg, |v i * Δz i| := by
    rw [Finset.sum_sub_distrib,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.mul_sum, ← Finset.mul_sum]
  exact hlhs ▸ Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i

lemma data_laplacian_pair_contraction (W : OrderKJetMotherWavelet) {m r_task : ℕ}
    (W_0 Δ_res : Matrix (Fin m) (Fin m) ℝ) (U_coh Q : Matrix (Fin m) (Fin r_task) ℝ)
    (b_t : Fin m → ℝ) {σ_hid B_res : ℝ} (hBres : 0 ≤ B_res)
    (hop : ∀ u : Fin m → ℝ, vecNorm (W_0 *ᵥ u) ≤ 4 * σ_hid * vecNorm u)
    (hres : frobSq Δ_res ≤ B_res ^ 2) (h₁ h₂ : Fin m → ℝ) (hker : Qᵀ *ᵥ (h₁ - h₂) = 0) :
    let W_t : Matrix (Fin m) (Fin m) ℝ := W_0 + U_coh * Qᵀ + Δ_res
    let f : (Fin m → ℝ) → (Fin m → ℝ) := fun h i => W.σ ((W_t *ᵥ h) i + b_t i)
    let c_trans : ℝ := W.L_σ * (4 * σ_hid + B_res)
    (U_coh * Qᵀ) *ᵥ (h₁ - h₂) = 0 ∧
    vecNormSq (f h₁ - f h₂) ≤ c_trans ^ 2 * vecNormSq (h₁ - h₂) := by
  intro W_t f c_trans
  have hU0 : (U_coh * Qᵀ) *ᵥ (h₁ - h₂) = 0 := by
    rw [← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero]
  have hlip_sq : vecNormSq (f h₁ - f h₂) ≤ W.L_σ ^ 2 * vecNormSq (W_t *ᵥ (h₁ - h₂)) := by
    unfold vecNormSq; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hl := W.hσ_lip ((W_t *ᵥ h₁) i + b_t i) ((W_t *ᵥ h₂) i + b_t i)
    have harg : ((W_t *ᵥ h₁) i + b_t i) - ((W_t *ᵥ h₂) i + b_t i) = (W_t *ᵥ (h₁ - h₂)) i := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]; ring
    rw [harg] at hl
    have hp := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rwa [sq_abs, mul_pow, sq_abs] at hp
  have hW_vn : vecNorm (W_t *ᵥ (h₁ - h₂)) ≤ (4 * σ_hid + B_res) * vecNorm (h₁ - h₂) := by
    have hsplit : W_t *ᵥ (h₁ - h₂) = W_0 *ᵥ (h₁ - h₂) + Δ_res *ᵥ (h₁ - h₂) := by
      dsimp [W_t]; rw [Matrix.add_mulVec, Matrix.add_mulVec, hU0, add_zero]
    have hres_op : vecNorm (Δ_res *ᵥ (h₁ - h₂)) ≤ B_res * vecNorm (h₁ - h₂) :=
      (mat_mulVec_norm_le_frob Δ_res (h₁ - h₂)).trans
        (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hres).trans_eq (Real.sqrt_sq hBres))
          (vecNorm_nonneg _))
    rw [hsplit]
    linarith [vecNorm_add_le (W_0 *ᵥ (h₁ - h₂)) (Δ_res *ᵥ (h₁ - h₂)), hop (h₁ - h₂)]
  have hW_sq : vecNormSq (W_t *ᵥ (h₁ - h₂)) ≤ (4 * σ_hid + B_res) ^ 2 * vecNormSq (h₁ - h₂) := by
    rw [← sq_vecNorm, ← sq_vecNorm (h₁ - h₂), ← mul_pow]
    exact pow_le_pow_left₀ (vecNorm_nonneg _) hW_vn 2
  exact ⟨hU0, hlip_sq.trans ((mul_le_mul_of_nonneg_left hW_sq (sq_nonneg _)).trans_eq
    (by dsimp [c_trans]; ring))⟩

lemma opposite_label_bijection_collapse {m N : ℕ} (π : Fin N ≃ Fin N)
    (g : Fin N → (Fin m → ℝ)) (y : Fin N → ℝ)
    (hy_opp : ∀ s : Fin N, y (π s) = -y s) (hy_bdd : ∀ s : Fin N, |y s| ≤ 1) :
    vecNorm (∑ s : Fin N, y s • g s) ≤ (1 / 2 : ℝ) * ∑ s : Fin N, vecNorm (g s - g (π s)) ∧
    ((∀ s : Fin N, g (π s) = g s) → ∑ s : Fin N, y s • g s = 0) := by
  have hsum_neg : ∑ s : Fin N, y s • g s = -∑ s : Fin N, y s • g (π s) := by
    rw [← Equiv.sum_comp π (fun s => y s • g s)]
    simp_rw [hy_opp, neg_smul, Finset.sum_neg_distrib]
  have hsum_eq : ∑ s : Fin N, y s • g s = (1 / 2 : ℝ) • ∑ s : Fin N, y s • (g s - g (π s)) := by
    have h2 : (2 : ℝ) • (∑ s : Fin N, y s • g s) = ∑ s : Fin N, y s • (g s - g (π s)) := by
      rw [two_smul]
      nth_rw 2 [hsum_neg]
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => (smul_sub (y s) (g s) (g (π s))).symm
    rw [← h2, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  have hnorm_le : vecNorm (∑ s : Fin N, y s • g s) ≤
      (1 / 2 : ℝ) * ∑ s : Fin N, vecNorm (g s - g (π s)) := by
    rw [hsum_eq, vecNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((vecNorm_sum_le Finset.univ _).trans ?_) (by norm_num)
    refine Finset.sum_le_sum fun s _ => ?_
    rw [vecNorm_smul]
    exact (mul_le_mul_of_nonneg_right (hy_bdd s) (vecNorm_nonneg _)).trans_eq (one_mul _)
  exact ⟨hnorm_le, fun hsame => by
    have hsub0 : ∀ s : Fin N, g s - g (π s) = 0 := fun s => by rw [hsame s, sub_self]
    rw [hsum_eq]; simp [hsub0]⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetFlow
