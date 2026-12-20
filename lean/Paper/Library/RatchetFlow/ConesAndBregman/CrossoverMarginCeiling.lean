module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.GramLoewner
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic
public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.Common.SchurLDLTAlgebra

/-!
# Paper.Library.RatchetFlow.ConesAndBregman.CrossoverMarginCeiling — Softmax Residual Decay & Precision Masking Gap

Standalone pure-Mathlib Lean 4 (`v4.35.0`) formalization at full finite generality
(`0 sorry`, `0 admit`, `0 native_decide`, `0` limits / `HasDerivAt` / `sSup`, `0 *Cert`, standard 3 axioms only),
supporting `Paper.Chapters.Ch13_BilateralConesBregmanQuenching.BilateralConesCrossover`:
- `softmax_residual_decay_and_m2_bounded_slice`: softmax residual decay, unmemorized `1/2` floor, and `(M2)` `ℓ₂`-slice bounded Gram trace plateau
- `channel_wise_schur_vs_precision_masking_gap`: arbitrary-rank channel-wise leave-`k`-out precision masking gap
-/

namespace Paper.Library.RatchetFlow.ConesAndBregman.CrossoverMarginCeiling

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.GramLoewner
export Paper.Library.Common.GramLoewner (quadForm gram)
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet

@[expose] public section
noncomputable section
set_option autoImplicit false


private lemma quadForm_bilin {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.IsSymm)
    (a b : ℝ) (u v : Fin r → ℝ) : quadForm G (a • u + b • v) =
      a ^ 2 * quadForm G u + 2 * a * b * (u ⬝ᵥ (G *ᵥ v)) + b ^ 2 * quadForm G v := by
  have hsym : v ⬝ᵥ (G *ᵥ u) = u ⬝ᵥ (G *ᵥ v) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG.eq, dotProduct_comm]
  unfold quadForm
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hsym]
  ring

private lemma dot_self_eq_zero_iff {m : ℕ} (v : Fin m → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 :=
  ⟨fun h => funext fun k => mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp h k (Finset.mem_univ k)),
   fun h => by subst h; simp⟩

/-- Softmax residual decay, unmemorized `1/2` floor,
and `(M2)` `ℓ₂`-slice bounded Gram trace plateau. -/
theorem softmax_residual_decay_and_m2_bounded_slice
    (Act : OrderKJetMotherWavelet) {C m : ℕ} (hC : 2 ≤ C) (y : Fin C) (f : Fin C → ℝ)
    {M E_slice : ℝ} (hE_nn : 0 ≤ E_slice)
    (hMargin : ∀ c : Fin C, c ≠ y → M ≤ f y - f c)
    (z : Fin C → Fin m → ℝ)
    (hz_l2 : ∀ c : Fin C, ∑ i : Fin m, (z c i) ^ 2 ≤ E_slice) :
    let Z : ℝ := ∑ c : Fin C, Real.exp (f c)
    let p : Fin C → ℝ := fun c => Real.exp (f c) / Z
    let H_proto : Matrix (Fin m) (Fin C) ℝ := Matrix.of fun i c => Act.σ (z c i) - Act.σ 0
    (1 - p y ≤ ((C - 1 : ℕ) : ℝ) * Real.exp (-M)) ∧
    (∑ c : Fin C, ((if c = y then (1 : ℝ) else 0) - p c) ^ 2 ≤
      2 * (((C - 1 : ℕ) : ℝ) * Real.exp (-M)) ^ 2) ∧
    ((∃ c₀ : Fin C, c₀ ≠ y ∧ f y ≤ f c₀) → (1 / 2 : ℝ) ≤ 1 - p y) ∧
    (gram H_proto).trace ≤ (C : ℝ) * Act.L_σ ^ 2 * E_slice := by
  dsimp only; have _ := hC; have _ := hE_nn
  set Z : ℝ := ∑ c : Fin C, Real.exp (f c); set p : Fin C → ℝ := fun c => Real.exp (f c) / Z
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos (f y))
    (Finset.single_le_sum (fun c _ => (Real.exp_pos (f c)).le) (Finset.mem_univ y))
  have hp_nn : ∀ c : Fin C, 0 ≤ p c := fun c => div_nonneg (Real.exp_pos (f c)).le hZ_pos.le
  have hp_erase : ∑ c ∈ Finset.univ.erase y, p c = 1 - p y := by
    have hsp := Finset.add_sum_erase Finset.univ p (Finset.mem_univ y)
    rw [show ∑ c : Fin C, p c = 1 by rw [← Finset.sum_div, div_self hZ_pos.ne']] at hsp; linarith
  have h1 : 1 - p y ≤ ((C - 1 : ℕ) : ℝ) * Real.exp (-M) := by
    rw [← hp_erase]
    calc ∑ c ∈ Finset.univ.erase y, p c
        ≤ ∑ _c ∈ Finset.univ.erase y, Real.exp (-M) := Finset.sum_le_sum fun c hc => by
          have hfy := Finset.single_le_sum (fun a _ => (Real.exp_pos (f a)).le) (Finset.mem_univ y)
          calc p c ≤ Real.exp (f c) / Real.exp (f y) :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hfy
            _ = Real.exp (f c - f y) := (Real.exp_sub _ _).symm
            _ ≤ Real.exp (-M) := Real.exp_le_exp.mpr (by linarith [hMargin c (Finset.mem_erase.mp hc).1])
      _ = ((C - 1 : ℕ) : ℝ) * Real.exp (-M) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ y),
            Finset.card_univ, Fintype.card_fin]
  have h2 : ∑ c : Fin C, ((if c = y then (1 : ℝ) else 0) - p c) ^ 2 ≤
      2 * (((C - 1 : ℕ) : ℝ) * Real.exp (-M)) ^ 2 := by
    have hsp : ∑ c : Fin C, ((if c = y then (1 : ℝ) else 0) - p c) ^ 2 =
        (1 - p y) ^ 2 + ∑ c ∈ Finset.univ.erase y, p c ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]; simp only [ite_true]; congr 1
      exact Finset.sum_congr rfl fun c hc => by rw [ite_eq_right (Finset.mem_erase.mp hc).1]; ring
    have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ.erase y) (f := p) (fun c _ => hp_nn c)
    rw [hp_erase] at hsq
    have hb := pow_le_pow_left₀ (by rw [← hp_erase]; exact Finset.sum_nonneg fun c _ => hp_nn c) h1 2
    linarith
  have h3 : (∃ c₀ : Fin C, c₀ ≠ y ∧ f y ≤ f c₀) → (1 / 2 : ℝ) ≤ 1 - p y := fun ⟨c₀, hc₀, hfc⟩ => by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({y, c₀} : Finset (Fin C)))
      (fun c _ _ => (Real.exp_pos (f c)).le)
    rw [Finset.sum_pair hc₀.symm] at hle
    have : p y ≤ 1 / 2 := by dsimp [p]; rw [div_le_iff₀ hZ_pos]; linarith [Real.exp_le_exp.mpr hfc]
    linarith
  have h4 : (gram (Matrix.of fun i c => Act.σ (z c i) - Act.σ 0)).trace ≤
      (C : ℝ) * Act.L_σ ^ 2 * E_slice := by
    have hlip_sq : ∀ (c : Fin C) (i : Fin m),
        (Act.σ (z c i) - Act.σ 0) ^ 2 ≤ Act.L_σ ^ 2 * (z c i) ^ 2 := fun c i => by
      have hl := Act.hσ_lip (z c i) 0
      rw [sub_zero] at hl
      calc (Act.σ (z c i) - Act.σ 0) ^ 2
          = |Act.σ (z c i) - Act.σ 0| ^ 2 := (sq_abs _).symm
        _ ≤ (Act.L_σ * |z c i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
        _ = Act.L_σ ^ 2 * (z c i) ^ 2 := by rw [mul_pow, sq_abs]
    calc (gram (Matrix.of fun i c => Act.σ (z c i) - Act.σ 0)).trace
        = ∑ c : Fin C, ∑ i : Fin m, (Act.σ (z c i) - Act.σ 0) ^ 2 := by
            simp [gram, Matrix.trace, Matrix.mul_apply, sq]
      _ ≤ ∑ c : Fin C, ∑ i : Fin m, Act.L_σ ^ 2 * (z c i) ^ 2 :=
            Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => hlip_sq c i
      _ = ∑ c : Fin C, Act.L_σ ^ 2 * ∑ i : Fin m, (z c i) ^ 2 :=
            Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ _c : Fin C, Act.L_σ ^ 2 * E_slice :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hz_l2 c) (sq_nonneg Act.L_σ)
      _ = (C : ℝ) * Act.L_σ ^ 2 * E_slice := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  exact ⟨h1, h2, h3, h4⟩

/-- Arbitrary-rank channel-wise leave-`k`-out precision masking gap. -/
theorem channel_wise_schur_vs_precision_masking_gap {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (k : Fin n) :
    0 < (G⁻¹ k k)⁻¹ ∧
    (∀ r : Fin n → ℝ, r k ^ 2 * (G⁻¹ k k)⁻¹ ≤ quadForm G r) ∧
    (∃ r_min : Fin n → ℝ, r_min k = 1 ∧ quadForm G r_min = (G⁻¹ k k)⁻¹) := by
  have hG_sym : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  let ek : Fin n → ℝ := Pi.single k 1; let v : Fin n → ℝ := G⁻¹ *ᵥ ek
  have hGv : G *ᵥ v = ek := by
    dsimp [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hG).ne'),
      Matrix.one_mulVec]
  have hv_ne : v ≠ 0 := fun h0 => by
    have := congrFun (by rw [← hGv, h0, Matrix.mulVec_zero] : ek = 0) k; simp [ek] at this
  have hqv : quadForm G v = G⁻¹ k k := by unfold quadForm; rw [hGv, dotProduct_comm]; simp [ek, v]
  have hGinv_pos : 0 < G⁻¹ k k := by rw [← hqv]; simpa [quadForm] using hG.dotProduct_mulVec_pos hv_ne
  refine ⟨inv_pos.mpr hGinv_pos, fun r => ?_, (G⁻¹ k k)⁻¹ • v, ?_, ?_⟩
  · let c : ℝ := r k * (G⁻¹ k k)⁻¹
    have hnn : 0 ≤ quadForm G (r - c • v) := by
      simpa [quadForm, star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg (r - c • v)
    have hbilin := quadForm_bilin hG_sym 1 (-c) r v
    rw [show (1 : ℝ) • r + (-c) • v = r - c • v by simp [sub_eq_add_neg],
      show r ⬝ᵥ (G *ᵥ v) = r k by simp [hGv, ek], hqv] at hbilin
    have hexp : quadForm G (r - c • v) = quadForm G r - r k ^ 2 * (G⁻¹ k k)⁻¹ := by
      rw [hbilin]; dsimp [c]
      field_simp [hGinv_pos.ne']; ring
    linarith
  · simp [show v k = G⁻¹ k k by simp [v, ek], inv_mul_cancel₀ hGinv_pos.ne']
  · have hq := quadForm_bilin hG_sym (G⁻¹ k k)⁻¹ 0 v 0
    simp only [zero_smul, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      mul_zero, zero_mul] at hq
    rw [hq, hqv, sq, mul_assoc, inv_mul_cancel₀ hGinv_pos.ne', mul_one]

end
end
end Paper.Library.RatchetFlow.ConesAndBregman.CrossoverMarginCeiling
