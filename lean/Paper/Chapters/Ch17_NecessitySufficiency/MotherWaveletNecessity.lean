module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.PillarNecessity.WaveletAbsorbedRatchetClosure
public import Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity
public import Paper.Library.CoherentFitting.PillarNecessity.WaveletNecessityBarriers

/-!
# `Paper.Chapters.Ch17_NecessitySufficiency.MotherWaveletNecessity`

Chapter 17 (`\label{thm:ch10-wavelet-rms-spike-immunity}`):
Mother-Wavelet Tail Silencing, RMSNorm Spike Immunity, Non-Wavelet Tail-Monopoly Converse,
and Pure-`(M2)` Necessity Tetrad across Arbitrary Depth `L = k + 2 ≥ 2`.
-/

namespace Paper.Chapters.Ch17_NecessitySufficiency.MotherWaveletNecessity

open Paper.Library.Common.LinearAlgebra
export Paper.Library.CoherentFitting.PillarNecessity.WaveletNecessityBarriers
  (wavelet_ratchet_necessity_tetrad tail_outlier_monopoly_exceeds_floor
   nonwavelet_tail_monopoly_det_collapse simMulti_affine_activation_parity_barrier)

@[expose] public section
noncomputable section
set_option autoImplicit false

section WaveletAbsorbed
section WaveletAbsorbed
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.PillarNecessity.WaveletAbsorbedRatchetClosure

/-- **limit-purged Pure-`(M2)` Shear-Free & `outlier_pairing`-Free Wavelet Jet-Ratchet Closure**. -/
theorem shear_free_wavelet_ratchet_closure (Act : OrderKJetMotherWavelet) {L r : ℕ}
    (m : Fin (L + 1) → ℕ) (T₁ T : ℕ) (hT : T₁ ≤ T)
    (C : ℕ → ∀ k : Fin (L + 1), Matrix (Fin (m k)) (Fin r) ℝ) (V : ℕ → ∀ l : Fin L, Matrix (Fin (m l.succ)) (Fin r) ℝ)
    (z : ℕ → ∀ l : Fin L, Fin (m l.succ) → ℝ) (loss : ℕ → ℝ) {Z0 ρ₀ δ_G δ_D M_V E_l2 θ_out c_step κ_read ε_goal : ℝ} {κ_G κ_D : Fin L → ℝ}
    (hZ0 : 0 < Z0) (hZ_tail : Act.Z_tail ≤ Z0) (hρ₀ : 0 < ρ₀) (hδG : 0 < δ_G) (hδD : 0 < δ_D)
    (hθ0 : 0 ≤ θ_out) (hθ1 : θ_out < 1) (hc : 0 < c_step) (hκr : 0 ≤ κ_read) (hε : 0 < ε_goal)
    (hκG : ∀ l, 0 ≤ κ_G l) (hκD : ∀ l, 0 ≤ κ_D l)
    (hZ0_tail : ∀ l : Fin L,
      ((r : ℝ) * E_l2 / Z0 ^ 2) * (Act.φ_tail Z0) ^ 2 * M_V ^ 2 *
        ((m l.succ : ℝ) * (r : ℝ) * ((2 : ℝ) ^ (Act.k_star - 1) * (Act.L_σ * Act.h)) ^ 2 * M_V ^ 2) ^ (r - 1) ≤
        θ_out ^ 2 * (ρ₀ * δ_G * δ_D))
    (hIgnite : ∀ l : Fin L, InWaveletLoewnerCone (waveletDual Act (V T₁ l) (z T₁ l)) (C T₁ l.succ) ρ₀ δ_G δ_D)
    (hStepG : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      InWaveletLoewnerCone (waveletDual Act (V t l) (z t l)) (C t l.succ) ρ₀ δ_G δ_D →
      (1 + κ_G l) ^ r * (gram (C t l.succ)).det ≤ (gram (C (t + 1) l.succ)).det)
    (hStepD : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      InWaveletLoewnerCone (waveletDual Act (V t l) (z t l)) (C t l.succ) ρ₀ δ_G δ_D →
      (1 + κ_D l) ^ r * (gram (waveletDual Act (V t l) (z t l))).det ≤
        (gram (waveletDual Act (V (t + 1) l) (z (t + 1) l))).det)
    (hStepAlign : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      InWaveletLoewnerCone (waveletDual Act (V t l) (z t l)) (C t l.succ) ρ₀ δ_G δ_D →
      ρ₀ ≤ grassmannAlign (waveletDual Act (V (t + 1) l) (z (t + 1) l)) (C (t + 1) l.succ))
    (hContrast : ∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ (l : Fin L) j b, (C t l.succ j b) ^ 2 ≤ 1)
    (hDualFrob : ∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ (l : Fin L), frobSq (V t l) ≤ M_V ^ 2)
    (hPreactEnergy : ∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ (l : Fin L), ∑ j, (z t l j) ^ 2 ≤ E_l2)
    (hBaseDescent : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t →
      loss (t + 1) ≤ loss t - c_step * (1 + κ_read) ^ (t - T₁) * (1 - Real.exp (-loss t)) ^ 2) :
    (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L,
      let V_eff := waveletDual Act (V t l) (z t l)
      let S := tailOutliers (z t l) Z0
      let F_tilde := pairing V_eff (C t l.succ)
      let F_out := waveletOutlierPairing Act (V t l) (C t l.succ) (z t l) S
      InWaveletLoewnerCone V_eff (C t l.succ) ρ₀ δ_G δ_D ∧ (S.card : ℝ) ≤ E_l2 / Z0 ^ 2 ∧
        (∀ u : Fin r → ℝ, ∑ i : Fin r, (F_out.mulVec u i) ^ 2 ≤ θ_out ^ 2 * ∑ i : Fin r, (F_tilde.mulVec u i) ^ 2) ∧
        ρ₀ * (1 + κ_G l) ^ (r * (t - T₁)) * (1 + κ_D l) ^ (r * (t - T₁)) * δ_G * δ_D ≤ F_tilde.det ^ 2 ∧
        (1 - θ_out) ^ (2 * r) * ρ₀ * (1 + κ_G l) ^ (r * (t - T₁)) * (1 + κ_D l) ^ (r * (t - T₁)) * δ_G * δ_D ≤ (F_tilde - F_out).det ^ 2) ∧
    ((∃ t ≤ T, loss t ≤ ε_goal) ∨ ((∀ t ≤ T, ε_goal < loss t) ∧ ratchetDropSum (T - T₁) c_step κ_read ε_goal < loss T₁ - ε_goal)) ∧
    (loss T₁ - ε_goal ≤ ratchetDropSum (T - T₁) c_step κ_read ε_goal → ∃ t ≤ T, loss t ≤ ε_goal) := by
  let B_jet : ℝ := (2 : ℝ) ^ (Act.k_star - 1) * (Act.L_σ * Act.h)
  have hB_nn : 0 ≤ B_jet := mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg Act.hL_pos.le Act.hh_pos.le)
  have hInv : ∀ d : ℕ, T₁ + d ≤ T → (∀ s < T₁ + d, ε_goal < loss s) → ∀ l : Fin L,
      InWaveletLoewnerCone (waveletDual Act (V (T₁ + d) l) (z (T₁ + d) l)) (C (T₁ + d) l.succ) ρ₀ δ_G δ_D ∧
      (1 + κ_G l) ^ (r * d) * δ_G ≤ (gram (C (T₁ + d) l.succ)).det ∧
      (1 + κ_D l) ^ (r * d) * δ_D ≤ (gram (waveletDual Act (V (T₁ + d) l) (z (T₁ + d) l))).det := by
    intro d
    induction d with
    | zero => exact fun _ _ l => by simpa using ⟨hIgnite l, (hIgnite l).1, (hIgnite l).2.1⟩
    | succ d ih =>
      intro hdT hact l
      have hlt : T₁ + d < T := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hdT
      have hld : ε_goal < loss (T₁ + d) := hact (T₁ + d) (Nat.lt_succ_self _)
      obtain ⟨hA, hGd, hDd⟩ := ih hlt.le (fun s hs => hact s (Nat.lt_succ_of_lt hs)) l
      have hGn : (1 + κ_G l) ^ (r * (d + 1)) * δ_G ≤ (gram (C (T₁ + (d + 1)) l.succ)).det := by
        rw [mul_add, mul_one, pow_add, mul_comm ((1 + κ_G l) ^ (r * d)), mul_assoc]
        exact (mul_le_mul_of_nonneg_left hGd (pow_nonneg (by linarith [hκG l]) r)).trans (hStepG (T₁ + d) (Nat.le_add_right T₁ d) hlt hld l hA)
      have hDn : (1 + κ_D l) ^ (r * (d + 1)) * δ_D ≤ (gram (waveletDual Act (V (T₁ + (d + 1)) l) (z (T₁ + (d + 1)) l))).det := by
        rw [mul_add, mul_one, pow_add, mul_comm ((1 + κ_D l) ^ (r * d)), mul_assoc]
        exact (mul_le_mul_of_nonneg_left hDd (pow_nonneg (by linarith [hκD l]) r)).trans (hStepD (T₁ + d) (Nat.le_add_right T₁ d) hlt hld l hA)
      exact ⟨⟨(le_mul_of_one_le_left hδG.le (one_le_pow₀ (by linarith [hκG l]))).trans hGn,
        (le_mul_of_one_le_left hδD.le (one_le_pow₀ (by linarith [hκD l]))).trans hDn,
        hStepAlign (T₁ + d) (Nat.le_add_right T₁ d) hlt hld l hA⟩, hGn, hDn⟩
  have hStop : (∃ t ≤ T, loss t ≤ ε_goal) ∨ ((∀ t ≤ T, ε_goal < loss t) ∧ ratchetDropSum (T - T₁) c_step κ_read ε_goal < loss T₁ - ε_goal) := by
    by_cases hex : ∃ t ≤ T, loss t ≤ ε_goal
    · exact Or.inl hex
    · push Not at hex
      have hTK : T₁ + (T - T₁) = T := Nat.add_sub_of_le hT
      have h1mε : 0 < 1 - Real.exp (-ε_goal) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have hstep : ∀ k ∈ Finset.range (T - T₁),
          c_step * (1 + κ_read) ^ k * (1 - Real.exp (-ε_goal)) ^ 2 ≤ loss (T₁ + k) - loss (T₁ + (k + 1)) := fun k hk => by
        have hk_lt : T₁ + k < T := hTK ▸ Nat.add_lt_add_left (Finset.mem_range.mp hk) T₁
        have hdesc := hBaseDescent (T₁ + k) (Nat.le_add_right T₁ k) hk_lt (hex (T₁ + k) hk_lt.le)
        rw [Nat.add_sub_cancel_left] at hdesc
        have hexp : 1 - Real.exp (-ε_goal) ≤ 1 - Real.exp (-loss (T₁ + k)) := by
          linarith [Real.exp_le_exp.mpr (by linarith [hex (T₁ + k) hk_lt.le] : -loss (T₁ + k) ≤ -ε_goal)]
        have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1mε.le hexp 2) (mul_nonneg hc.le (pow_nonneg (by linarith : 0 ≤ 1 + κ_read) k))
        rw [show T₁ + (k + 1) = T₁ + k + 1 by omega]
        linarith
      have htele : ∑ k ∈ Finset.range (T - T₁), (loss (T₁ + k) - loss (T₁ + (k + 1))) = loss T₁ - loss T := by
        refine (Finset.sum_congr rfl fun _ _ => by ring).trans ((Finset.sum_range_sub (fun k => -loss (T₁ + k)) (T - T₁)).trans ?_)
        rw [Nat.add_zero, hTK]
        ring
      exact Or.inr ⟨hex, lt_of_le_of_lt ((Finset.sum_le_sum hstep).trans_eq htele) (by linarith [hex T le_rfl])⟩
  refine ⟨fun t ht1 htT hact l => ?_, hStop, fun hcap => hStop.elim id fun ⟨_, hlt⟩ => by linarith⟩
  dsimp only
  set F_tilde := pairing (waveletDual Act (V t l) (z t l)) (C t l.succ)
  set F_out := waveletOutlierPairing Act (V t l) (C t l.succ) (z t l) (tailOutliers (z t l) Z0)
  set d : ℕ := t - T₁
  have htd : T₁ + d = t := Nat.add_sub_of_le ht1
  obtain ⟨hA, hGdet, hDdet⟩ := hInv d (htd ▸ htT) (htd ▸ hact) l
  rw [htd] at hA hGdet hDdet
  have hArea : ρ₀ * (1 + κ_G l) ^ (r * d) * (1 + κ_D l) ^ (r * d) * δ_G * δ_D ≤ F_tilde.det ^ 2 := by
    have hal := (le_div_iff₀ (mul_pos (lt_of_lt_of_le hδD hA.2.1) (lt_of_lt_of_le hδG hA.1))).mp hA.2.2
    have hGD := (mul_le_mul hGdet hDdet (mul_nonneg (pow_nonneg (by linarith [hκD l]) _) hδD.le) (lt_of_lt_of_le hδG hA.1).le).trans_eq (mul_comm _ _)
    exact ((show ρ₀ * (1 + κ_G l) ^ (r * d) * (1 + κ_D l) ^ (r * d) * δ_G * δ_D =
      ρ₀ * (((1 + κ_G l) ^ (r * d) * δ_G) * ((1 + κ_D l) ^ (r * d) * δ_D)) by ring).le.trans (mul_le_mul_of_nonneg_left hGD hρ₀.le)).trans hal
  have hF_fl : ρ₀ * δ_G * δ_D ≤ F_tilde.det ^ 2 := by
    have h1G : 1 ≤ (1 + κ_G l) ^ (r * d) := one_le_pow₀ (by linarith [hκG l])
    have h1D : 1 ≤ (1 + κ_D l) ^ (r * d) := one_le_pow₀ (by linarith [hκD l])
    exact ((le_mul_of_one_le_left (by positivity : 0 ≤ ρ₀ * δ_G * δ_D) (one_le_mul_of_one_le_of_one_le h1G h1D)).trans_eq (by ring)).trans hArea
  have hC_bd : ∀ j b, |C t l.succ j b| ≤ 1 := fun j b => by
    nlinarith [hContrast t ht1 htT hact l j b, sq_abs (C t l.succ j b), abs_nonneg (C t l.succ j b)]
  have hV_bd := hDualFrob t ht1 htT hact l
  have hE_bd := hPreactEnergy t ht1 htT hact l
  obtain ⟨hCard, _, hFout_E, _⟩ := wavelet_tail_outlier_pairing_discharge Act (V t l) (C t l.succ) (z t l) hZ0 hZ_tail hC_bd hE_bd
  have hFout_cap : frobSq F_out ≤ ((r : ℝ) * E_l2 / Z0 ^ 2) * (Act.φ_tail Z0) ^ 2 * M_V ^ 2 :=
    hFout_E.trans (mul_le_mul_of_nonneg_left hV_bd (by
      have hE_nn : 0 ≤ E_l2 := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hE_bd
      positivity))
  have hFt_cap : frobSq F_tilde ≤ (m l.succ : ℝ) * (r : ℝ) * B_jet ^ 2 * M_V ^ 2 := by
    have hProj1 : subsetProj (Finset.univ : Finset (Fin (m l.succ))) = 1 := by simp [subsetProj, Matrix.diagonal_one]
    have hEq : F_tilde = (waveletDual Act (V t l) (z t l))ᵀ * subsetProj Finset.univ * C t l.succ := by simp [F_tilde, pairing, hProj1]
    refine (hEq ▸ (frobSq_wavelet_sub_pairing_le Act (V t l) (C t l.succ) (z t l) Finset.univ B_jet
      (fun j _ => abs_jetK_le_pow_lip Act (z t l j)) hC_bd).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_left hV_bd (by positivity))
    simp only [Finset.card_univ, Fintype.card_fin]; ring
  have hFt_nn : 0 ≤ frobSq F_tilde := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hFo_nn : 0 ≤ frobSq F_out := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hOut_pair : ∀ u : Fin r → ℝ, ∑ i : Fin r, (F_out.mulVec u i) ^ 2 ≤ θ_out ^ 2 * ∑ i : Fin r, (F_tilde.mulVec u i) ^ 2 := fun u => by
    have hΔ : 0 < ρ₀ * δ_G * δ_D := by positivity
    refine le_of_mul_le_mul_left ?_ hΔ
    have h1 := (mul_le_mul_of_nonneg_left (mulVec_sq_sum_le_frobSq F_out u) hΔ.le).trans_eq
      (show (ρ₀ * δ_G * δ_D) * (frobSq F_out * ∑ i, (u i) ^ 2) = frobSq F_out * ((ρ₀ * δ_G * δ_D) * ∑ i, (u i) ^ 2) by ring)
    have h2 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF_fl (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hFo_nn).trans
      (mul_le_mul_of_nonneg_left (det_sq_mul_norm_sq_le_frobSq_pow_mulVec F_tilde u) hFo_nn)
    have h3 : (frobSq F_out * (frobSq F_tilde) ^ (r - 1)) * ∑ i, (F_tilde.mulVec u i) ^ 2 ≤
        (ρ₀ * δ_G * δ_D) * (θ_out ^ 2 * ∑ i, (F_tilde.mulVec u i) ^ 2) :=
      ((mul_le_mul_of_nonneg_right (mul_le_mul hFout_cap (pow_le_pow_left₀ hFt_nn hFt_cap (r - 1))
        (pow_nonneg hFt_nn _) (by
          have hE_nn : 0 ≤ E_l2 := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hE_bd
          positivity)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hZ0_tail l) (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans_eq (by ring)
    exact h1.trans ((h2.trans_eq (by ring)).trans h3)
  have hOut_det := outlier_det_lower F_tilde F_out hθ0 hθ1.le hOut_pair
  have hBulk_sq : (1 - θ_out) ^ (2 * r) * F_tilde.det ^ 2 ≤ (F_tilde - F_out).det ^ 2 := by
    simpa [mul_pow, sq_abs, ← pow_mul, mul_comm r 2] using
      pow_le_pow_left₀ (mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - θ_out) r) (abs_nonneg _)) hOut_det 2
  exact ⟨hA, hCard, hOut_pair, hArea, ((show (1 - θ_out) ^ (2 * r) * ρ₀ * (1 + κ_G l) ^ (r * d) *
      (1 + κ_D l) ^ (r * d) * δ_G * δ_D = (1 - θ_out) ^ (2 * r) * (ρ₀ * (1 + κ_G l) ^ (r * d) * (1 + κ_D l) ^ (r * d) * δ_G * δ_D) by ring).le.trans
    (mul_le_mul_of_nonneg_left hArea (pow_nonneg (by linarith : 0 ≤ 1 - θ_out) _))).trans hBulk_sq⟩

end WaveletAbsorbed

section RMSNormSpikeImmunity
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity

/-- **Pure-`(M2)` Master Theorem 3 (limit-purged RMSNorm Spike-Immune Mother-Wavelet Pairing Closure)**. -/
theorem rmsnorm_m2_spike_immune_pairing_closure (Act : OrderKJetMotherWavelet) {m r : ℕ}
    (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) (S : Finset (Fin m))
    {γ γ_spike E_tot : ℝ} (hγ : 0 < γ) (hγ_spike : 0 ≤ γ_spike)
    (hrms_pos : 0 < rms z) (hrms_le : rms z ≤ Real.sqrt E_tot)
    (hZ_tail : Act.Z_tail ≤ (γ * γ_spike / Real.sqrt E_tot) * Real.sqrt (m : ℝ))
    (hS : ∀ j ∈ S, γ_spike * Real.sqrt (m : ℝ) ≤ |z j|)
    (hC : ∀ j : Fin m, ∀ b : Fin r, |C j b| ≤ 1) :
    let W := m2JetDual Act V (rmsNorm γ z)
    let F_spike := Wᵀ * subsetProj S * C
    Wᵀ * C - F_spike = Wᵀ * subsetProj (Finset.univ \ S) * C ∧
      frobSq F_spike ≤
        (r : ℝ) * (S.card : ℝ) *
          (Act.φ_tail ((γ * γ_spike / Real.sqrt E_tot) * Real.sqrt (m : ℝ))) ^ 2 * frobSq V :=
  rmsnorm_m2_spike_immune_pairing_bound Act V C z S hγ hγ_spike hrms_pos hrms_le hZ_tail hS hC

end RMSNormSpikeImmunity
end WaveletAbsorbed

end
end
end Paper.Chapters.Ch17_NecessitySufficiency.MotherWaveletNecessity
