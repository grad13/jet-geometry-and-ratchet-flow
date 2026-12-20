module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.VanillaModels.VanillaModel
import Mathlib.Tactic

/-!
# Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerRatioLaw — Arbitrary-Depth Vanilla CE-SGD Sensitivity-Ratio Law

Connects `Theorem 15.3` directly to **actual arbitrary-depth `L`-hidden-layer vanilla mini-batch
CE-SGD** (`Paper.Definition.VanillaModels.VanillaModel`, `(M2)` `OrderKJetMotherWavelet`, arbitrary widths, arbitrary
biases, arbitrary finite `η > 0`, arbitrary mini-batches `B`, zero Taylor remainders, zero
`η → 0`, zero `hw_step` assumption):

1. `firstLayerStepAction_eq_neg_smul_sum`: exact algebraic identity for `(W_0⁺ - W_0) e` as a
   batch-averaged sum of first-layer backpropagated sensitivities `δ_0(B_slot)` weighted by
   `⟨X (B_slot), e⟩`.
2. `private_step_norm_le` and `coherent_step_inner_ge`: reusable 1-step upper/lower bounds for
   private-axis norm and valley-aligned coherent inner product (assembled into Theorems 15.6–15.7
   in `Paper.Chapters.Ch13_CoherentFittingDynamics.PermeabilityAndRatio.MultilayerSensitivityRatio`).
-/

namespace Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerRatioLaw

open scoped BigOperators
open Paper.Definition.VanillaModels.VanillaModel

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Standard Euclidean inner product `∑ c, x c * e c` on input coordinates `Fin d → ℝ`. -/
def inputDot {d : ℕ} (x e : Fin d → ℝ) : ℝ :=
  ∑ c : Fin d, x c * e c

/-- Number of mini-batch slots landing in a sample subset `S : Finset (Fin n)`. -/
def batchHits {n m_b : ℕ} (B : Fin m_b → Fin n) (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun slot : Fin m_b => B slot ∈ S).card

/-- Exact 1-step first-layer update action along any input direction `e` for an arbitrary-depth
`L`-layer vanilla MLP (`(M2)` `OrderKJetMotherWavelet`, any widths, any biases, any `η`). -/
lemma firstLayerStepAction_eq_neg_smul_sum (arch : MLPArch) {n m_b : ℕ}
    (X : Fin n → Fin (arch.widths 0) → ℝ)
    (Y : Fin n → Fin (arch.widths (Fin.last (arch.depth + 1))))
    (η : ℝ) (B : Fin m_b → Fin n) (θ : MLPParams arch)
    (e : Fin (arch.widths 0) → ℝ) :
    firstLayerStepAction arch X Y η B θ e =
      (-(η / (m_b : ℝ))) • ∑ slot : Fin m_b,
        inputDot (X (B slot)) e • firstLayerSens arch θ (X (B slot)) (Y (B slot)) := by
  ext r
  simp only [firstLayerStepAction, firstLayerSGDStep, firstLayerSens, inputDot,
    WithLp.equiv_symm_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, smul_eq_mul, sub_sub_cancel_left]
  calc ∑ c : Fin (arch.widths 0),
        (-(η / (m_b : ℝ) * ∑ slot : Fin m_b,
          backpropSens arch θ (X (B slot)) (Y (B slot)) 0 r * X (B slot) c)) * e c
      = -(η / (m_b : ℝ)) * ∑ c : Fin (arch.widths 0),
          (∑ slot : Fin m_b,
            backpropSens arch θ (X (B slot)) (Y (B slot)) 0 r * X (B slot) c) * e c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
    _ = -(η / (m_b : ℝ)) * ∑ c : Fin (arch.widths 0),
          ∑ slot : Fin m_b,
            (X (B slot) c * e c) * backpropSens arch θ (X (B slot)) (Y (B slot)) 0 r := by
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun slot _ => by ring
    _ = -(η / (m_b : ℝ)) * ∑ slot : Fin m_b,
          (∑ c : Fin (arch.widths 0), X (B slot) c * e c) *
            backpropSens arch θ (X (B slot)) (Y (B slot)) 0 r := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun slot _ => by rw [Finset.sum_mul]

/-- Exact 1-step norm bound on a private axis `e_*` active only on a single sample `s_*`. -/
lemma private_step_norm_le (arch : MLPArch) {n m_b : ℕ}
    (X : Fin n → Fin (arch.widths 0) → ℝ)
    (Y : Fin n → Fin (arch.widths (Fin.last (arch.depth + 1))))
    {η r_star ε : ℝ} (hη : 0 < η) (hm_b : 0 < m_b) (hr : 0 < r_star)
    (B : Fin m_b → Fin n) (θ : MLPParams arch)
    (s_star : Fin n) (e_star : Fin (arch.widths 0) → ℝ)
    (hpriv : ∀ s : Fin n, inputDot (X s) e_star = if s = s_star then r_star else 0)
    (δ_bar : EuclideanSpace ℝ (Fin (arch.widths 1)))
    (hdisp : ‖firstLayerSens arch θ (X s_star) (Y s_star) - δ_bar‖ ≤ ε * ‖δ_bar‖) :
    ‖firstLayerStepAction arch X Y η B θ e_star‖ ≤
      (η / (m_b : ℝ)) * (batchHits B {s_star} : ℝ) * r_star * (1 + ε) * ‖δ_bar‖ := by
  have hm_pos : (0 : ℝ) < (m_b : ℝ) := Nat.cast_pos.mpr hm_b
  have hηm : 0 ≤ η / (m_b : ℝ) := div_nonneg (le_of_lt hη) (le_of_lt hm_pos)
  rw [firstLayerStepAction_eq_neg_smul_sum, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hηm]
  have hsum_eq :
      ∑ slot : Fin m_b,
        inputDot (X (B slot)) e_star • firstLayerSens arch θ (X (B slot)) (Y (B slot)) =
      ((batchHits B {s_star} : ℝ) * r_star) •
        firstLayerSens arch θ (X s_star) (Y s_star) := by
    have hfilt :
        ∑ slot : Fin m_b,
          inputDot (X (B slot)) e_star • firstLayerSens arch θ (X (B slot)) (Y (B slot)) =
        ∑ slot ∈ Finset.univ.filter (fun slot : Fin m_b => B slot ∈ ({s_star} : Finset (Fin n))),
          r_star • firstLayerSens arch θ (X s_star) (Y s_star) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun slot : Fin m_b => B slot ∈ ({s_star} : Finset (Fin n)))]
      have hzero :
          ∑ slot ∈ Finset.univ.filter (fun slot : Fin m_b => ¬ B slot ∈ ({s_star} : Finset (Fin n))),
            inputDot (X (B slot)) e_star • firstLayerSens arch θ (X (B slot)) (Y (B slot)) = 0 := by
        refine Finset.sum_eq_zero fun slot hslot => ?_
        have hne : B slot ≠ s_star := by
          simpa using (Finset.mem_filter.mp hslot).2
        simp [hpriv (B slot), hne]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun slot hslot => ?_
      have heq : B slot = s_star := by
        simpa using (Finset.mem_filter.mp hslot).2
      simp [heq, hpriv s_star]
    rw [hfilt, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rfl
  rw [hsum_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hr))]
  have hsens : ‖firstLayerSens arch θ (X s_star) (Y s_star)‖ ≤ (1 + ε) * ‖δ_bar‖ := by
    have htri := norm_add_le δ_bar (firstLayerSens arch θ (X s_star) (Y s_star) - δ_bar)
    rw [add_sub_cancel] at htri
    linarith
  have hfac : 0 ≤ (η / (m_b : ℝ)) * ((batchHits B {s_star} : ℝ) * r_star) :=
    mul_nonneg hηm (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hr))
  calc (η / (m_b : ℝ)) * ((batchHits B {s_star} : ℝ) * r_star *
          ‖firstLayerSens arch θ (X s_star) (Y s_star)‖)
      = ((η / (m_b : ℝ)) * ((batchHits B {s_star} : ℝ) * r_star)) *
          ‖firstLayerSens arch θ (X s_star) (Y s_star)‖ := by ring
    _ ≤ ((η / (m_b : ℝ)) * ((batchHits B {s_star} : ℝ) * r_star)) *
          ((1 + ε) * ‖δ_bar‖) := mul_le_mul_of_nonneg_left hsens hfac
    _ = (η / (m_b : ℝ)) * (batchHits B {s_star} : ℝ) * r_star * (1 + ε) * ‖δ_bar‖ := by ring

/-- Exact 1-step lower bound on the valley-aligned coherent update along any unit direction `u_hat`
with alignment `⟨u_hat, -δ̄_0⟩ ≥ c_ang * ‖δ̄_0‖` and relative dispersion `≤ ε`. -/
lemma coherent_step_inner_ge (arch : MLPArch) {n m_b : ℕ}
    (X : Fin n → Fin (arch.widths 0) → ℝ)
    (Y : Fin n → Fin (arch.widths (Fin.last (arch.depth + 1))))
    {η β_c c_ang ε : ℝ} (hη : 0 < η) (hm_b : 0 < m_b) (hβ : 0 < β_c) (hε_lt : ε < c_ang)
    (B : Fin m_b → Fin n) (θ : MLPParams arch)
    (U : Finset (Fin n)) (hB_in_U : ∀ slot : Fin m_b, B slot ∈ U)
    (e_coh : Fin (arch.widths 0) → ℝ)
    (hcoh : ∀ s ∈ U, β_c ≤ inputDot (X s) e_coh)
    (u_hat δ_bar : EuclideanSpace ℝ (Fin (arch.widths 1)))
    (hu_norm : ‖u_hat‖ = 1)
    (halign : c_ang * ‖δ_bar‖ ≤ inner ℝ u_hat (-δ_bar))
    (hdisp : ∀ s ∈ U, ‖firstLayerSens arch θ (X s) (Y s) - δ_bar‖ ≤ ε * ‖δ_bar‖) :
    (η / (m_b : ℝ)) * (batchHits B U : ℝ) * β_c * (c_ang - ε) * ‖δ_bar‖ ≤
      inner ℝ u_hat (firstLayerStepAction arch X Y η B θ e_coh) := by
  have hm_pos : (0 : ℝ) < (m_b : ℝ) := Nat.cast_pos.mpr hm_b
  have hηm : 0 ≤ η / (m_b : ℝ) := div_nonneg (le_of_lt hη) (le_of_lt hm_pos)
  rw [firstLayerStepAction_eq_neg_smul_sum, inner_smul_right, inner_sum]
  have hhits : batchHits B U = m_b := by
    dsimp [batchHits]
    rw [Finset.filter_true_of_mem (fun slot _ => hB_in_U slot), Finset.card_univ, Fintype.card_fin]
  rw [hhits]
  have hslot : ∀ slot : Fin m_b,
      β_c * (c_ang - ε) * ‖δ_bar‖ ≤
        -(inner ℝ u_hat (inputDot (X (B slot)) e_coh •
          firstLayerSens arch θ (X (B slot)) (Y (B slot)))) := by
    intro slot
    have hsU : B slot ∈ U := hB_in_U slot
    have hdot_ge : β_c ≤ inputDot (X (B slot)) e_coh := hcoh (B slot) hsU
    have hdot_nn : 0 ≤ inputDot (X (B slot)) e_coh := le_trans (le_of_lt hβ) hdot_ge
    rw [inner_smul_right]
    have hsens_lb : (c_ang - ε) * ‖δ_bar‖ ≤
        -(inner ℝ u_hat (firstLayerSens arch θ (X (B slot)) (Y (B slot)))) := by
      set d := firstLayerSens arch θ (X (B slot)) (Y (B slot)) - δ_bar
      have hdecomp : firstLayerSens arch θ (X (B slot)) (Y (B slot)) = δ_bar + d :=
        (add_sub_cancel _ _).symm
      rw [hdecomp, inner_add_right]
      have hcs : |inner ℝ u_hat d| ≤ ‖u_hat‖ * ‖d‖ := abs_real_inner_le_norm u_hat d
      rw [hu_norm, one_mul] at hcs
      have hd_le : ‖d‖ ≤ ε * ‖δ_bar‖ := hdisp (B slot) hsU
      have h_upper : inner ℝ u_hat d ≤ ε * ‖δ_bar‖ := le_trans (le_abs_self _) (le_trans hcs hd_le)
      have hneg : inner ℝ u_hat (-δ_bar) = -inner ℝ u_hat δ_bar := inner_neg_right _ _
      linarith
    have hpos_gap : 0 ≤ (c_ang - ε) * ‖δ_bar‖ :=
      mul_nonneg (sub_nonneg.mpr (le_of_lt hε_lt)) (norm_nonneg _)
    calc β_c * (c_ang - ε) * ‖δ_bar‖
        = β_c * ((c_ang - ε) * ‖δ_bar‖) := by ring
      _ ≤ inputDot (X (B slot)) e_coh * ((c_ang - ε) * ‖δ_bar‖) :=
          mul_le_mul_of_nonneg_right hdot_ge hpos_gap
      _ ≤ inputDot (X (B slot)) e_coh *
            (-(inner ℝ u_hat (firstLayerSens arch θ (X (B slot)) (Y (B slot))))) :=
          mul_le_mul_of_nonneg_left hsens_lb hdot_nn
      _ = -(inputDot (X (B slot)) e_coh *
            inner ℝ u_hat (firstLayerSens arch θ (X (B slot)) (Y (B slot)))) := by ring
  have hsum_lb : (m_b : ℝ) * (β_c * (c_ang - ε) * ‖δ_bar‖) ≤
      ∑ slot : Fin m_b,
        -(inner ℝ u_hat (inputDot (X (B slot)) e_coh •
          firstLayerSens arch θ (X (B slot)) (Y (B slot)))) := by
    calc (m_b : ℝ) * (β_c * (c_ang - ε) * ‖δ_bar‖)
        = ∑ _slot : Fin m_b, (β_c * (c_ang - ε) * ‖δ_bar‖) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ slot : Fin m_b,
            -(inner ℝ u_hat (inputDot (X (B slot)) e_coh •
              firstLayerSens arch θ (X (B slot)) (Y (B slot)))) :=
          Finset.sum_le_sum fun slot _ => hslot slot
  rw [Finset.sum_neg_distrib] at hsum_lb
  have hmul := mul_le_mul_of_nonneg_left hsum_lb hηm
  linarith

end
end
end Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerRatioLaw
