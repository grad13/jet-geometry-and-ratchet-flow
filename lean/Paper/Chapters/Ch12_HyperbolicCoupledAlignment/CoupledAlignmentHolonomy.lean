module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.HyperbolicCoupled.CoupledOptimizerSelfAlignment
public import Paper.Chapters.Ch12_HyperbolicCoupledAlignment.OddRankHolonomyEscape

/-!
# `Paper.Chapters.Ch12_HyperbolicCoupledAlignment.CoupledAlignmentHolonomy`

Chapter 12 (`\label{thm:ch10-coupled-bonding-holonomy}`):
Coupled Sum–Difference Self-Alignment and Two-Batch Discrete Holonomy Saddle Escape.
-/

namespace Paper.Chapters.Ch12_HyperbolicCoupledAlignment.CoupledAlignmentHolonomy

open Matrix
open scoped BigOperators Matrix
open Paper.Library.RatchetFlow.HyperbolicCoupled.CoupledOptimizerSelfAlignment

@[expose] public section
export Paper.Chapters.Ch12_HyperbolicCoupledAlignment.OddRankHolonomyEscape
  (odd_rank_skew_commutator_det_zero rank_one_skew_eq_zero
   odd_rank_single_pair_bonding_gram_singular two_step_holonomy_commutator_kick
   three_batch_two_skew_holonomy_saddle_escape witnessK₁ witnessK₂
   odd_rank_three_concrete_holonomy_witness odd_rank_three_concrete_saddle_escape)
noncomputable section
set_option autoImplicit false

section CoupledOptimizer
open Matrix
open scoped BigOperators Matrix
open Paper.Library.RatchetFlow.HyperbolicCoupled.CoupledOptimizerSelfAlignment

/-- **Finite-Step Anti-Alignment Self-Healing & `InBilateralLoewnerCone` Discharge**. -/
theorem coupledIso_anti_alignment_self_healing {m r : ℕ}
    (CV₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ)
    {η μ_U M_W : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hμ : 0 < μ_U) (hMW : 0 ≤ M_W)
    (hU : ∀ u : Fin r → ℝ, μ_U * (u ⬝ᵥ u) ≤ quadForm (gram (bonding CV₀)) u)
    (hW : ∀ u : Fin r → ℝ, quadForm (gram (antiBonding CV₀)) u ≤ M_W * (u ⬝ᵥ u)) :
    (∀ t : ℕ,
      let CV_t := coupledIsoIter η t CV₀
      (1 / 2 : ℝ) • (pairing CV_t.2 CV_t.1 + (pairing CV_t.2 CV_t.1)ᵀ) =
          (1 / 4 : ℝ) • ((1 + η) ^ (2 * t) • gram (bonding CV₀) - (1 - η) ^ (2 * t) • gram (antiBonding CV₀)) ∧
        gram CV_t.1 + gram CV_t.2 =
          (1 / 2 : ℝ) • ((1 + η) ^ (2 * t) • gram (bonding CV₀) + (1 - η) ^ (2 * t) • gram (antiBonding CV₀))) ∧
    (∀ t : ℕ, (1 - η) ^ (2 * t) * M_W ≤ (1 / 4 : ℝ) * (1 + η) ^ (2 * t) * μ_U →
      let CV_t := coupledIsoIter η t CV₀
      let δ := ((1 / 16 : ℝ) * (1 + η) ^ (2 * t) * μ_U) ^ r
      (gram CV_t.1).PosDef ∧ (gram CV_t.2).PosDef ∧
        ((1 / 2 : ℝ) • (pairing CV_t.2 CV_t.1 + (pairing CV_t.2 CV_t.1)ᵀ)).PosDef ∧
        δ ≤ (gram CV_t.1).det ∧ δ ≤ (gram CV_t.2).det ∧
        0 < (pairing CV_t.2 CV_t.1).det ^ 2 ∧ 0 < grassmannAlign CV_t.2 CV_t.1 ∧
        ∃ ρ₀ > 0, InBilateralLoewnerCone CV_t.2 CV_t.1 ρ₀ δ δ) ∧
    (∃ T : ℕ, ∀ t ≥ T, (1 - η) ^ (2 * t) * M_W ≤ (1 / 4 : ℝ) * (1 + η) ^ (2 * t) * μ_U) := by
  refine ⟨fun t => coupledIso_polarization η t CV₀, fun t hdom => ?_, ?_⟩
  · intro CV_t δ; obtain ⟨hBt, hAt⟩ := coupledIso_bonding_antibonding_closed_form η t CV₀
    let A : Matrix (Fin m) (Fin r) ℝ := (1 + η) ^ t • bonding CV₀
    let B : Matrix (Fin m) (Fin r) ℝ := (1 - η) ^ t • antiBonding CV₀
    have hCV1 : CV_t.1 = (1 / 2 : ℝ) • (A - (-B)) :=
      (show CV_t.1 = (1 / 2 : ℝ) • (bonding CV_t + antiBonding CV_t) by ext i j; simp [bonding, antiBonding]; ring).trans
        (by simp [CV_t, A, B, hBt, hAt, sub_neg_eq_add])
    have hCV2 : CV_t.2 = (1 / 2 : ℝ) • (A - B) :=
      (show CV_t.2 = (1 / 2 : ℝ) • (bonding CV_t - antiBonding CV_t) by ext i j; simp [bonding, antiBonding]; ring).trans
        (by simp [CV_t, A, B, hBt, hAt])
    have hA_lb : ∀ u, ((1 + η) ^ (2 * t) * μ_U) * (u ⬝ᵥ u) ≤ quadForm (gram A) u := fun u => by
      have hq : quadForm (gram A) u = (1 + η) ^ (2 * t) * quadForm (gram (bonding CV₀)) u := by
        simp [A, gram_smul, ← pow_mul, mul_comm t 2, quadForm, Matrix.smul_mulVec, dotProduct_smul]
      rw [hq, mul_assoc]; exact mul_le_mul_of_nonneg_left (hU u) (pow_nonneg (by linarith) _)
    have hB_ub : ∀ u, quadForm (gram B) u ≤ (1 / 4 : ℝ) * ((1 + η) ^ (2 * t) * μ_U) * (u ⬝ᵥ u) := fun u => by
      have hq : quadForm (gram B) u = (1 - η) ^ (2 * t) * quadForm (gram (antiBonding CV₀)) u := by
        simp [B, gram_smul, ← pow_mul, mul_comm t 2, quadForm, Matrix.smul_mulVec, dotProduct_smul]
      have h1 := mul_le_mul_of_nonneg_left (hW u) (pow_nonneg (by linarith : 0 ≤ 1 - η) (2 * t))
      rw [hq]; nlinarith [mul_le_mul_of_nonneg_right hdom (dotProduct_self_nonneg u)]
    have hrel1 := hCV1 ▸ half_sub_gram_relLower A (-B) hA_lb (fun u => by simpa [gram] using hB_ub u)
    have hrel2 := hCV2 ▸ half_sub_gram_relLower A B hA_lb hB_ub
    have hc_pos : 0 < (1 / 16 : ℝ) * ((1 + η) ^ (2 * t) * μ_U) := by positivity
    have hpos1 := relLower_posDef posDef_one (gram_isHermitian CV_t.1) hc_pos hrel1
    have hpos2 := relLower_posDef posDef_one (gram_isHermitian CV_t.2) hc_pos hrel2
    have hdet1 : δ ≤ (gram CV_t.1).det := by
      simpa [δ, mul_assoc] using relLower_det_transfer posDef_one (gram_isHermitian CV_t.1) hc_pos.le hrel1
    have hdet2 : δ ≤ (gram CV_t.2).det := by
      simpa [δ, mul_assoc] using relLower_det_transfer posDef_one (gram_isHermitian CV_t.2) hc_pos.le hrel2
    let St := (1 / 2 : ℝ) • (pairing CV_t.2 CV_t.1 + (pairing CV_t.2 CV_t.1)ᵀ)
    have hSt_herm : St.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (by simp [St, Matrix.IsSymm, add_comm])
    have hSt_pos : St.PosDef := relLower_posDef posDef_one hSt_herm
      (by positivity : 0 < (3 / 16 : ℝ) * (1 + η) ^ (2 * t) * μ_U) fun u => by
        have hqU := mul_le_mul_of_nonneg_left (hU u) (pow_nonneg (by linarith : 0 ≤ 1 + η) (2 * t))
        have hqW := mul_le_mul_of_nonneg_left (hW u) (pow_nonneg (by linarith : 0 ≤ 1 - η) (2 * t))
        have hdu := mul_le_mul_of_nonneg_right hdom (dotProduct_self_nonneg u)
        have hqSt : quadForm St u = (1 / 4 : ℝ) * ((1 + η) ^ (2 * t) * quadForm (gram (bonding CV₀)) u -
            (1 - η) ^ (2 * t) * quadForm (gram (antiBonding CV₀)) u) := by
          change quadForm ((1 / 2 : ℝ) • (pairing CV_t.2 CV_t.1 + (pairing CV_t.2 CV_t.1)ᵀ)) u = _
          rw [(coupledIso_polarization η t CV₀).1]
          simp [quadForm, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul]
        rw [hqSt, show quadForm (1 : Matrix (Fin r) (Fin r) ℝ) u = u ⬝ᵥ u by simp [quadForm]]; nlinarith
    have hdetP_sq_pos : 0 < (pairing CV_t.2 CV_t.1).det ^ 2 :=
      sq_pos_of_ne_zero (posDef_symmPart_det_sq_le (pairing CV_t.2 CV_t.1) hSt_pos).2
    have halign_pos : 0 < grassmannAlign CV_t.2 CV_t.1 :=
      div_pos hdetP_sq_pos (mul_pos (posDef_det_pos hpos2) (posDef_det_pos hpos1))
    exact ⟨hpos1, hpos2, hSt_pos, hdet1, hdet2, hdetP_sq_pos, halign_pos,
      ⟨grassmannAlign CV_t.2 CV_t.1, halign_pos, hpos1, hpos2, hdet1, hdet2, le_rfl⟩⟩
  · obtain ⟨T, hT⟩ := exists_nat_gt ((4 * M_W) / (2 * η * μ_U))
    refine ⟨T, fun t ht => ?_⟩
    have h1_sub : (1 - η) ^ (2 * t) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hbern : 1 + 2 * (t : ℝ) * η ≤ (1 + η) ^ (2 * t) := by
      simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using one_add_mul_le_pow hη0.le (2 * t)
    have hmul : 4 * M_W < (t : ℝ) * (2 * η * μ_U) :=
      (div_lt_iff₀ (by positivity : 0 < 2 * η * μ_U)).mp (hT.trans_le (Nat.cast_le.mpr ht))
    nlinarith [mul_le_mul_of_nonneg_right h1_sub hMW, mul_le_mul_of_nonneg_right hbern hμ.le]

/-- **Discrete Holonomy One-Epoch Strict-Saddle Escape**. -/
theorem two_batch_discrete_holonomy_saddle_escape {m r : ℕ} {η : ℝ} (hη : 0 < η)
    {S K : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef) (hK : Kᵀ = -K) (hKne : K ≠ 0)
    (C₀ V₀ : Matrix (Fin m) (Fin r) ℝ) (hdead : bonding (C₀, V₀) = 0) (hC₀ : (gram C₀).PosDef) :
    let CV_12 := coupledStep η (S - K) (coupledStep η (S + K) (C₀, V₀))
    bonding CV_12 ≠ 0 ∧ ((S * K + K * S).det ≠ 0 → (gram (bonding CV_12)).PosDef) := by
  intro CV_12; have hST : Sᵀ = S := (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).eq
  have hkick : bonding CV_12 = (2 * η ^ 2) • (C₀ * (S * K + K * S)) :=
    (two_batch_discrete_holonomy_bonding_kick η S K hST hK C₀ V₀ hdead).1
  let A : Matrix (Fin r) (Fin r) ℝ := S * K + K * S
  have hA_ne : A ≠ 0 := fun h0 => hKne ((posDef_anticommutator_eq_zero_iff hS K).mp h0)
  have hc_ne : 2 * η ^ 2 ≠ 0 := (by positivity : 0 < 2 * η ^ 2).ne'
  refine ⟨fun hB0 => hA_ne ?_, fun hAdet => ?_⟩
  · rw [hkick] at hB0
    have hGCA : gram C₀ * A = 0 := by
      rw [gram, Matrix.mul_assoc, (smul_eq_zero.mp hB0).resolve_left hc_ne, Matrix.mul_zero]
    have hGdet : IsUnit (gram C₀).det := isUnit_iff_ne_zero.mpr (posDef_det_pos hC₀).ne'
    rw [← Matrix.one_mul A, ← Matrix.nonsing_inv_mul _ hGdet, Matrix.mul_assoc, hGCA, Matrix.mul_zero]
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (gram_isHermitian (bonding CV_12)) fun u hu => ?_
    have hAu_ne : A *ᵥ u ≠ 0 := fun h0 => hAdet (det_eq_zero_of_mulVec_eq_zero A hu h0)
    have hq_eq : u ⬝ᵥ (gram (bonding CV_12) *ᵥ u) =
        (2 * η ^ 2) ^ 2 * ((A *ᵥ u) ⬝ᵥ (gram C₀ *ᵥ (A *ᵥ u))) := by
      change quadForm (gram (bonding CV_12)) u = (2 * η ^ 2) ^ 2 * quadForm (gram C₀) (A *ᵥ u)
      rw [hkick, ← quadForm_congruence A (gram C₀) u]; dsimp only [A]
      simp [quadForm, gram, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_smul, smul_eq_mul, sq, Matrix.mul_assoc]
    simpa [hq_eq] using mul_pos (sq_pos_of_ne_zero hc_ne) (hC₀.dotProduct_mulVec_pos hAu_ne)

end CoupledOptimizer

open Paper.Library.RatchetFlow.HyperbolicCoupled.CoupledOptimizerSelfAlignment in
open scoped Matrix in
/-- **Unconditional `r = 2` Discrete Holonomy Full-Rank Saddle Escape**. -/
theorem two_batch_discrete_holonomy_saddle_escape_two {m : ℕ} {η : ℝ} (hη : 0 < η)
    {S K : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (hK : Kᵀ = -K) (hKne : K ≠ 0)
    (C₀ V₀ : Matrix (Fin m) (Fin 2) ℝ) (hdead : bonding (C₀, V₀) = 0) (hC₀ : (gram C₀).PosDef) :
    let CV_12 := coupledStep η (S - K) (coupledStep η (S + K) (C₀, V₀))
    bonding CV_12 ≠ 0 ∧ (gram (bonding CV_12)).PosDef := by
  intro CV_12; have hST : Sᵀ = S := (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).eq
  have hesc := two_batch_discrete_holonomy_saddle_escape hη hS hK hKne C₀ V₀ hdead hC₀
  exact ⟨hesc.1, hesc.2 ((two_by_two_symm_skew_anticommutator S K hST hK).2 hS hKne)⟩

end
end
end Paper.Chapters.Ch12_HyperbolicCoupledAlignment.CoupledAlignmentHolonomy
