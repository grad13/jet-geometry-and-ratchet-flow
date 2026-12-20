module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.GateMismatchRatio

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.Core.TrunkDispersionRatio` — Multilayer Trunk-Dispersion RR Ratio Law

Pure-Mathlib (`v4.35.0`), limit-purged (limit-purged, `0 sorry`) formalization strictly above the `(M2)`
jet-wavelet abstraction barrier: `per_sample_trunk_gradient_mismatch_bound`,
`multilayer_rr_ratio_under_gate_mismatch`, `batch_coherent_work_floor_under_dispersion`, and
`multilayer_rotating_rr_private_to_coherent_ratio_under_dispersion` (`0` frozen-anchor `ε_drift`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.Core.TrunkDispersionRatio
open Paper.Library.Common.LinearAlgebra

open scoped BigOperators
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure

noncomputable section
set_option autoImplicit false

/-! ## Section 2 — Rotating-Axis Multi-Epoch RR Private-to-Coherent Ratio Law (`0` `ε_drift`) -/

/-- Instantaneous unit coherent trunk axis `(vecNorm g_bar)⁻¹ • g_bar` at a batch step. -/
def unitCoherentAxis {d : ℕ} (g_bar : Fin d → ℝ) : Fin d → ℝ :=
  (vecNorm g_bar)⁻¹ • g_bar

/-- **Lemma 2D (limit-purged Instantaneous Rotating-Axis Per-Batch Coherent Work Floor)**:
Projecting clean-valley slot gradients `g_slot s` satisfying the Lemma 2A dispersion bound
`vecNorm (g_slot s - g_bar) ≤ (exp Δ * (1 + η_gate) - 1) * vecNorm g_bar` onto the instantaneous
unit axis `unitCoherentAxis g_bar` yields per-batch coherent work
`≥ (η / m_b) * m_clean * β_c * (2 - exp Δ * (1 + η_gate)) * vecNorm g_bar` with zero frozen-anchor
drift assumption. -/
lemma batch_coherent_work_floor_under_dispersion {m_clean d : ℕ}
    (g_bar : Fin d → ℝ) (g_slot : Fin m_clean → (Fin d → ℝ))
    {η m_b_real β_c Δ η_gate : ℝ}
    (hη : 0 ≤ η) (hmb : 0 < m_b_real) (hβ_c : 0 ≤ β_c)
    (hgbar_pos : 0 < vecNorm g_bar)
    (hslot : ∀ s : Fin m_clean,
      vecNorm (g_slot s - g_bar) ≤ (Real.exp Δ * (1 + η_gate) - 1) * vecNorm g_bar) :
    (η / m_b_real) * (m_clean : ℝ) * β_c * (2 - Real.exp Δ * (1 + η_gate)) * vecNorm g_bar ≤
      ∑ s : Fin m_clean, (η / m_b_real) * β_c * (g_slot s ⬝ᵥ unitCoherentAxis g_bar) := by
  have hu_norm : vecNorm (unitCoherentAxis g_bar) = 1 := by
    dsimp [unitCoherentAxis]
    rw [vecNorm_smul, abs_of_pos (inv_pos.mpr hgbar_pos), inv_mul_cancel₀ hgbar_pos.ne']
  have hbar_dot : g_bar ⬝ᵥ unitCoherentAxis g_bar = vecNorm g_bar := by
    dsimp [unitCoherentAxis]
    have hself : g_bar ⬝ᵥ g_bar = vecNorm g_bar ^ 2 := by
      rw [sq_vecNorm]; simp [dotProduct, vecNormSq, sq]
    have hsmul : g_bar ⬝ᵥ ((vecNorm g_bar)⁻¹ • g_bar) = (vecNorm g_bar)⁻¹ * (g_bar ⬝ᵥ g_bar) := by
      simp [dotProduct, Finset.mul_sum, mul_left_comm]
    rw [hsmul, hself, sq, inv_mul_cancel_left₀ hgbar_pos.ne']
  have hslot_dot : ∀ s : Fin m_clean,
      (2 - Real.exp Δ * (1 + η_gate)) * vecNorm g_bar ≤ g_slot s ⬝ᵥ unitCoherentAxis g_bar := by
    intro s
    have hdiff_eq : g_bar ⬝ᵥ unitCoherentAxis g_bar - g_slot s ⬝ᵥ unitCoherentAxis g_bar =
        (g_bar - g_slot s) ⬝ᵥ unitCoherentAxis g_bar := by
      simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
    have hnorm_symm : vecNorm (g_bar - g_slot s) = vecNorm (g_slot s - g_bar) := by
      have hneg : g_bar - g_slot s = (-1 : ℝ) • (g_slot s - g_bar) := by ext j; simp
      rw [hneg, vecNorm_smul]; norm_num
    have hcs := dotProduct_le_vecNorm_mul (g_bar - g_slot s) (unitCoherentAxis g_bar)
    rw [hu_norm, mul_one, hnorm_symm] at hcs
    linarith [hbar_dot, hslot s]
  have hcoef_nn : 0 ≤ (η / m_b_real) * β_c := mul_nonneg (div_nonneg hη hmb.le) hβ_c
  calc (η / m_b_real) * (m_clean : ℝ) * β_c * (2 - Real.exp Δ * (1 + η_gate)) * vecNorm g_bar
      = ∑ _s : Fin m_clean,
          (η / m_b_real) * β_c * ((2 - Real.exp Δ * (1 + η_gate)) * vecNorm g_bar) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ s : Fin m_clean, (η / m_b_real) * β_c * (g_slot s ⬝ᵥ unitCoherentAxis g_bar) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hslot_dot s) hcoef_nn

/-- **Theorem 2E (limit-purged Rotating-Axis Multi-Epoch RR Private-to-Coherent Ratio Law)**:
Across `E` Random-Reshuffling epochs of `K` mini-batches (`m_clean` clean valley samples/batch,
at most `1` private sample hit/epoch, within-epoch anchor ratio `κ_ep`, and within-valley trunk
dispersion `exp Δ * (1 + η_gate) < 2`), the accumulated private displacement to rotating coherent
work ratio is `O(1 / (K * m_clean))` with **zero** frozen-anchor `ε_drift` premise. -/
theorem multilayer_rotating_rr_private_to_coherent_ratio_under_dispersion
    {E K m_b m_clean d : ℕ}
    (hE : 0 < E) (hK : 0 < K) (hmb : 0 < m_b) (hmclean : 0 < m_clean)
    (g_bar : Fin E → Fin K → (Fin d → ℝ))
    (hits_star : Fin E → Fin K → ℕ)
    (step_priv : Fin E → Fin K → (Fin d → ℝ))
    (work_coh : Fin E → Fin K → ℝ)
    {η r_star β_c Δ η_gate c_priv κ_ep : ℝ}
    (hη : 0 < η) (hr_star : 0 < r_star) (hβ_c : 0 < β_c)
    (hΔ : 0 ≤ Δ) (hη_gate : 0 ≤ η_gate) (hc_priv : 0 ≤ c_priv)
    (hbudget : Real.exp Δ * (1 + η_gate) < 2)
    (hgbar_pos : ∀ e b, 0 < vecNorm (g_bar e b))
    (hκ_ep : ∀ e b₁ b₂, vecNorm (g_bar e b₁) ≤ κ_ep * vecNorm (g_bar e b₂))
    (hhits : ∀ e, ∑ b : Fin K, hits_star e b ≤ 1)
    (hpriv : ∀ e b, vecNorm (step_priv e b) ≤
      (η / (m_b : ℝ)) * (hits_star e b : ℝ) * r_star * (c_priv * vecNorm (g_bar e b)))
    (hcoh : ∀ e b,
      (η / (m_b : ℝ)) * (m_clean : ℝ) * β_c * (2 - Real.exp Δ * (1 + η_gate)) *
        vecNorm (g_bar e b) ≤ work_coh e b) :
    let Δ_priv : Fin d → ℝ := ∑ e : Fin E, ∑ b : Fin K, step_priv e b
    let W_coh : ℝ := ∑ e : Fin E, ∑ b : Fin K, work_coh e b
    0 < W_coh ∧
    vecNorm Δ_priv / W_coh ≤
      (κ_ep / ((K : ℝ) * (m_clean : ℝ))) * (r_star / β_c) *
        (c_priv / (2 - Real.exp Δ * (1 + η_gate))) := by
  have _ := hΔ; have _ := hη_gate
  intro Δ_priv W_coh
  let e0 : Fin E := ⟨0, hE⟩
  let b0 : Fin K := ⟨0, hK⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hmb_pos : (0 : ℝ) < (m_b : ℝ) := Nat.cast_pos.mpr hmb
  have hmclean_pos : (0 : ℝ) < (m_clean : ℝ) := Nat.cast_pos.mpr hmclean
  have hcoh_gap : 0 < 2 - Real.exp Δ * (1 + η_gate) := by linarith
  have hκ_pos : 0 < κ_ep := by
    have h0 := hκ_ep e0 b0 b0
    have hg0 := hgbar_pos e0 b0
    exact pos_of_mul_pos_left (lt_of_lt_of_le hg0 h0) hg0.le
  have hepoch_hit : ∀ e : Fin E,
      ∑ b : Fin K, (hits_star e b : ℝ) * vecNorm (g_bar e b) ≤
        (κ_ep / (K : ℝ)) * ∑ b : Fin K, vecNorm (g_bar e b) := by
    intro e
    have hb_le : ∀ b₁ : Fin K,
        vecNorm (g_bar e b₁) ≤ (κ_ep / (K : ℝ)) * ∑ b₂ : Fin K, vecNorm (g_bar e b₂) := by
      intro b₁
      rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos]
      calc vecNorm (g_bar e b₁) * (K : ℝ)
          = ∑ _b₂ : Fin K, vecNorm (g_bar e b₁) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ b₂ : Fin K, κ_ep * vecNorm (g_bar e b₂) :=
              Finset.sum_le_sum fun b₂ _ => hκ_ep e b₁ b₂
        _ = κ_ep * ∑ b₂ : Fin K, vecNorm (g_bar e b₂) := (Finset.mul_sum _ _ _).symm
    have hsum1 : ∑ b : Fin K, (hits_star e b : ℝ) * vecNorm (g_bar e b) ≤
        (∑ b : Fin K, (hits_star e b : ℝ)) *
          ((κ_ep / (K : ℝ)) * ∑ b₂ : Fin K, vecNorm (g_bar e b₂)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (hb_le b) (Nat.cast_nonneg _)
    have hhits_real : ∑ b : Fin K, (hits_star e b : ℝ) ≤ 1 := by
      exact_mod_cast hhits e
    have hrhs_nn : 0 ≤ (κ_ep / (K : ℝ)) * ∑ b₂ : Fin K, vecNorm (g_bar e b₂) :=
      mul_nonneg (div_nonneg hκ_pos.le hK_pos.le)
        (Finset.sum_nonneg fun b₂ _ => (hgbar_pos e b₂).le)
    exact hsum1.trans (by simpa [one_mul] using mul_le_mul_of_nonneg_right hhits_real hrhs_nn)
  set S_g : ℝ := ∑ e : Fin E, ∑ b : Fin K, vecNorm (g_bar e b)
  have hSg_pos : 0 < S_g := by
    have he0_pos : 0 < ∑ b : Fin K, vecNorm (g_bar e0 b) :=
      lt_of_lt_of_le (hgbar_pos e0 b0)
        (Finset.single_le_sum (fun b _ => (hgbar_pos e0 b).le) (Finset.mem_univ b0))
    exact lt_of_lt_of_le he0_pos
      (Finset.single_le_sum
        (fun e _ => Finset.sum_nonneg fun b _ => (hgbar_pos e b).le) (Finset.mem_univ e0))
  have hpriv_ub :
      vecNorm Δ_priv ≤ ((η / (m_b : ℝ)) * S_g) * ((κ_ep / (K : ℝ)) * r_star * c_priv) := by
    have htri1 : vecNorm Δ_priv ≤ ∑ e : Fin E, ∑ b : Fin K, vecNorm (step_priv e b) :=
      (vecNorm_sum_le Finset.univ _).trans
        (Finset.sum_le_sum fun e _ => vecNorm_sum_le Finset.univ _)
    have htri2 : ∑ e : Fin E, ∑ b : Fin K, vecNorm (step_priv e b) ≤
        ((η / (m_b : ℝ)) * r_star * c_priv) *
          ∑ e : Fin E, ∑ b : Fin K, (hits_star e b : ℝ) * vecNorm (g_bar e b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      exact (hpriv e b).trans_eq (by ring)
    have htri3 : ∑ e : Fin E, ∑ b : Fin K, (hits_star e b : ℝ) * vecNorm (g_bar e b) ≤
        (κ_ep / (K : ℝ)) * S_g := by
      dsimp [S_g]; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => hepoch_hit e
    have hfac_nn : 0 ≤ (η / (m_b : ℝ)) * r_star * c_priv :=
      mul_nonneg (mul_nonneg (div_nonneg hη.le hmb_pos.le) hr_star.le) hc_priv
    exact (htri1.trans htri2).trans
      ((mul_le_mul_of_nonneg_left htri3 hfac_nn).trans_eq (by ring))
  have hW_lb :
      ((η / (m_b : ℝ)) * S_g) * ((m_clean : ℝ) * β_c * (2 - Real.exp Δ * (1 + η_gate))) ≤
        W_coh := by
    have h1 : ((η / (m_b : ℝ)) * (m_clean : ℝ) * β_c * (2 - Real.exp Δ * (1 + η_gate))) * S_g ≤
        W_coh := by
      dsimp [S_g, W_coh]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => (by simpa [mul_assoc] using hcoh e b)
    linarith
  have hW_pos : 0 < W_coh := lt_of_lt_of_le
    (mul_pos (mul_pos (div_pos hη hmb_pos) hSg_pos)
      (mul_pos (mul_pos hmclean_pos hβ_c) hcoh_gap)) hW_lb
  refine ⟨hW_pos, (div_le_iff₀ hW_pos).mpr ?_⟩
  set R_target : ℝ :=
    (κ_ep / ((K : ℝ) * (m_clean : ℝ))) * (r_star / β_c) *
      (c_priv / (2 - Real.exp Δ * (1 + η_gate)))
  have hR_nn : 0 ≤ R_target :=
    mul_nonneg (mul_nonneg (div_nonneg hκ_pos.le (mul_pos hK_pos hmclean_pos).le)
      (div_nonneg hr_star.le hβ_c.le)) (div_nonneg hc_priv hcoh_gap.le)
  have hident :
      ((η / (m_b : ℝ)) * S_g) * ((κ_ep / (K : ℝ)) * r_star * c_priv) =
        R_target *
          (((η / (m_b : ℝ)) * S_g) *
            ((m_clean : ℝ) * β_c * (2 - Real.exp Δ * (1 + η_gate)))) := by
    dsimp [R_target]
    field_simp [hK_pos.ne', hmclean_pos.ne', hβ_c.ne', hcoh_gap.ne']
  exact (hpriv_ub.trans_eq hident).trans (mul_le_mul_of_nonneg_left hW_lb hR_nn)

/-- Clean-valley private sample specialization (`c_priv = exp Δ * (1 + η_gate)`). -/
theorem multilayer_rotating_rr_clean_private_ratio
    {E K m_b m_clean d : ℕ}
    (hE : 0 < E) (hK : 0 < K) (hmb : 0 < m_b) (hmclean : 0 < m_clean)
    (g_bar : Fin E → Fin K → (Fin d → ℝ))
    (hits_star : Fin E → Fin K → ℕ)
    (step_priv : Fin E → Fin K → (Fin d → ℝ))
    (work_coh : Fin E → Fin K → ℝ)
    {η r_star β_c Δ η_gate κ_ep : ℝ}
    (hη : 0 < η) (hr_star : 0 < r_star) (hβ_c : 0 < β_c)
    (hΔ : 0 ≤ Δ) (hη_gate : 0 ≤ η_gate)
    (hbudget : Real.exp Δ * (1 + η_gate) < 2)
    (hgbar_pos : ∀ e b, 0 < vecNorm (g_bar e b))
    (hκ_ep : ∀ e b₁ b₂, vecNorm (g_bar e b₁) ≤ κ_ep * vecNorm (g_bar e b₂))
    (hhits : ∀ e, ∑ b : Fin K, hits_star e b ≤ 1)
    (hpriv : ∀ e b, vecNorm (step_priv e b) ≤
      (η / (m_b : ℝ)) * (hits_star e b : ℝ) * r_star *
        ((Real.exp Δ * (1 + η_gate)) * vecNorm (g_bar e b)))
    (hcoh : ∀ e b,
      (η / (m_b : ℝ)) * (m_clean : ℝ) * β_c * (2 - Real.exp Δ * (1 + η_gate)) *
        vecNorm (g_bar e b) ≤ work_coh e b) :
    vecNorm (∑ e : Fin E, ∑ b : Fin K, step_priv e b) /
        (∑ e : Fin E, ∑ b : Fin K, work_coh e b) ≤
      (κ_ep / ((K : ℝ) * (m_clean : ℝ))) * (r_star / β_c) *
        ((Real.exp Δ * (1 + η_gate)) / (2 - Real.exp Δ * (1 + η_gate))) :=
  (multilayer_rotating_rr_private_to_coherent_ratio_under_dispersion
    hE hK hmb hmclean g_bar hits_star step_priv work_coh hη hr_star hβ_c hΔ hη_gate
    (mul_nonneg (Real.exp_pos Δ).le (by linarith)) hbudget hgbar_pos hκ_ep hhits hpriv hcoh).2

/-- Mislabeled / noisy private sample specialization (`c_priv = 1 / ω_min`, `0 < ω_min`). -/
theorem multilayer_rotating_rr_mislabeled_private_ratio
    {E K m_b m_clean d : ℕ}
    (hE : 0 < E) (hK : 0 < K) (hmb : 0 < m_b) (hmclean : 0 < m_clean)
    (g_bar : Fin E → Fin K → (Fin d → ℝ))
    (hits_star : Fin E → Fin K → ℕ)
    (step_priv : Fin E → Fin K → (Fin d → ℝ))
    (work_coh : Fin E → Fin K → ℝ)
    {η r_star β_c Δ η_gate ω_min κ_ep : ℝ}
    (hη : 0 < η) (hr_star : 0 < r_star) (hβ_c : 0 < β_c)
    (hΔ : 0 ≤ Δ) (hη_gate : 0 ≤ η_gate) (hω : 0 < ω_min)
    (hbudget : Real.exp Δ * (1 + η_gate) < 2)
    (hgbar_pos : ∀ e b, 0 < vecNorm (g_bar e b))
    (hκ_ep : ∀ e b₁ b₂, vecNorm (g_bar e b₁) ≤ κ_ep * vecNorm (g_bar e b₂))
    (hhits : ∀ e, ∑ b : Fin K, hits_star e b ≤ 1)
    (hpriv : ∀ e b, vecNorm (step_priv e b) ≤
      (η / (m_b : ℝ)) * (hits_star e b : ℝ) * r_star *
        ((1 / ω_min) * vecNorm (g_bar e b)))
    (hcoh : ∀ e b,
      (η / (m_b : ℝ)) * (m_clean : ℝ) * β_c * (2 - Real.exp Δ * (1 + η_gate)) *
        vecNorm (g_bar e b) ≤ work_coh e b) :
    vecNorm (∑ e : Fin E, ∑ b : Fin K, step_priv e b) /
        (∑ e : Fin E, ∑ b : Fin K, work_coh e b) ≤
      (κ_ep / ((K : ℝ) * (m_clean : ℝ))) * (r_star / β_c) *
        ((1 / ω_min) / (2 - Real.exp Δ * (1 + η_gate))) :=
  (multilayer_rotating_rr_private_to_coherent_ratio_under_dispersion
    hE hK hmb hmclean g_bar hits_star step_priv work_coh hη hr_star hβ_c hΔ hη_gate
    (div_nonneg zero_le_one hω.le) hbudget hgbar_pos hκ_ep hhits hpriv hcoh).2

end
end Paper.Library.CoherentFitting.SpacetimeClosure.Core.TrunkDispersionRatio
