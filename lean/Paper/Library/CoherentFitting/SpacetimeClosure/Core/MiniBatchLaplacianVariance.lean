module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.PowersetCardVariance

/-!
# Mini-Batch Non-Fixation Below `log C` & Data-Laplacian Variance Attenuation (limit-purged)

Standalone pure-Mathlib (`v4.35.0`), limit-purged (limit-purged) formalization of Theorem M2(1)–(2) of
companion derivation notes.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.Core.MiniBatchLaplacianVariance
set_option autoImplicit false
open scoped BigOperators
noncomputable section
/-- **Theorem M2(1) (limit-purged Strict Mini-Batch Gradient Variance / Second-Moment Floor Below `log C`)**:
For `1 ≤ B < N` and `2 ≤ C` with readout logits `f_{i,c} = ∑_j W_{c,j} h_{i,j}`, whenever empirical
Cross-Entropy loss satisfies `ℓ < log C`, the finite-population sampling factor
`c_B = (N - B) / (B (N - 1)) > 0` yields a strictly positive mini-batch gradient second-moment floor
(and exact critical-point variance floor when `gBar = 0`), so no point below `log C` is a fixed point. -/
theorem minibatch_variance_no_critical_fixed_point {N B C m P : ℕ}
    (hN : 2 ≤ N) (hB_pos : 1 ≤ B) (hB_lt : B < N) (hC : 2 ≤ C)
    (W_L : Fin C → Fin m → ℝ) (h : Fin N → Fin m → ℝ) (y : Fin N → Fin C)
    (g : Fin N → Fin P → ℝ)
    (hreadout : ∀ i : Fin N,
      (let f := fun c : Fin C => ∑ j : Fin m, W_L c j * h i j
       let p := fun c : Fin C => Real.exp (f c) / ∑ k : Fin C, Real.exp (f k)
       (∑ c : Fin C, (p c - if c = y i then (1 : ℝ) else 0) ^ 2) * ∑ j : Fin m, (h i j) ^ 2) ≤
        ∑ q : Fin P, (g i q) ^ 2)
    (hloss : (1 / (N : ℝ)) * ∑ i : Fin N,
      (Real.log (∑ c : Fin C, Real.exp (∑ j : Fin m, W_L c j * h i j)) -
        ∑ j : Fin m, W_L (y i) j * h i j) < Real.log (C : ℝ)) :
    let F_B := (Finset.univ : Finset (Fin N)).powersetCard B
    let f := fun (i : Fin N) (c : Fin C) => ∑ j : Fin m, W_L c j * h i j
    let p := fun (i : Fin N) (c : Fin C) => Real.exp (f i c) / ∑ k : Fin C, Real.exp (f i k)
    let floor := (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) *
      (((C : ℝ) / ((C : ℝ) - 1)) *
        ((1 / (N : ℝ)) * ∑ i : Fin N, (1 - p i (y i)) ^ 2 * ∑ j : Fin m, (h i j) ^ 2))
    0 < floor ∧
      floor ≤ (1 / (F_B.card : ℝ)) *
        ∑ s ∈ F_B, ∑ q : Fin P, ((1 / (B : ℝ)) * ∑ i ∈ s, g i q) ^ 2 ∧
      ∃ s ∈ F_B, ∃ q : Fin P, (1 / (B : ℝ)) * ∑ i ∈ s, g i q ≠ 0 := by
  intro F_B f p floor
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_posR : (0 : ℝ) < (N : ℝ) := by linarith
  have hB_posR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hNB_pos : (0 : ℝ) < (N : ℝ) - (B : ℝ) := by
    have : (B : ℝ) < (N : ℝ) := by exact_mod_cast hB_lt
    linarith
  have hcB_pos : 0 < ((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1)) :=
    div_pos hNB_pos (mul_pos hB_posR hNm1_pos)
  have hcB_le_one : ((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1)) ≤ 1 := by
    rw [div_le_one (mul_pos hB_posR hNm1_pos)]
    have h1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
    nlinarith
  have hC_ratio_pos : 0 < (C : ℝ) / ((C : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    exact div_pos (by linarith) (by linarith)
  have hp_sum : ∀ i : Fin N, ∑ c : Fin C, p i c = 1 := fun i => by
    have hS : 0 < ∑ k : Fin C, Real.exp (f i k) :=
      Finset.sum_pos (fun k _ => Real.exp_pos (f i k)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    dsimp [p]
    rw [← Finset.sum_div]
    exact div_self hS.ne'
  have hp_lt_one : ∀ i : Fin N, 0 < 1 - p i (y i) := fun i => by
    let c₁ : Fin C := if (y i).val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hc₁_ne : c₁ ≠ y i := by
      dsimp [c₁]
      split_ifs with hz
      · intro hEq
        simpa [hz] using congrArg Fin.val hEq
      · intro hEq
        exact hz (by simpa using (congrArg Fin.val hEq).symm)
    have herase := Finset.add_sum_erase Finset.univ (fun k => Real.exp (f i k))
      (Finset.mem_univ (y i))
    have hrem_pos : 0 < ∑ k ∈ Finset.univ.erase (y i), Real.exp (f i k) :=
      lt_of_lt_of_le (Real.exp_pos (f i c₁))
        (Finset.single_le_sum (fun k _ => (Real.exp_pos (f i k)).le)
          (Finset.mem_erase.mpr ⟨hc₁_ne, Finset.mem_univ c₁⟩))
    have hS_pos : 0 < ∑ k : Fin C, Real.exp (f i k) := by
      linarith [Real.exp_pos (f i (y i))]
    have hlt : p i (y i) < 1 := (div_lt_one hS_pos).mpr (by linarith)
    linarith
  have hh_nonzero : ∃ i₀ : Fin N, 0 < ∑ j : Fin m, (h i₀ j) ^ 2 := by
    by_contra hzero_all
    push Not at hzero_all
    have hh0 : ∀ i : Fin N, ∀ j : Fin m, h i j = 0 := fun i j =>
      sq_eq_zero_iff.mp <| le_antisymm
        ((Finset.single_le_sum (fun k _ => sq_nonneg (h i k)) (Finset.mem_univ j)).trans
          (hzero_all i))
        (sq_nonneg (h i j))
    have hloss_eq : (1 / (N : ℝ)) * ∑ i : Fin N,
        (Real.log (∑ c : Fin C, Real.exp (∑ j : Fin m, W_L c j * h i j)) -
          ∑ j : Fin m, W_L (y i) j * h i j) = Real.log (C : ℝ) := by
      simp only [hh0, mul_zero, Finset.sum_const_zero, Real.exp_zero, sub_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hN_posR.ne']
    linarith
  obtain ⟨i₀, hi₀⟩ := hh_nonzero
  have hsum_pos : 0 < ∑ i : Fin N, (1 - p i (y i)) ^ 2 * ∑ j : Fin m, (h i j) ^ 2 :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos (hp_lt_one i₀)) hi₀)
      (Finset.single_le_sum
        (f := fun i : Fin N => (1 - p i (y i)) ^ 2 * ∑ j : Fin m, (h i j) ^ 2)
        (fun i _ => mul_nonneg (sq_nonneg (1 - p i (y i)))
          (Finset.sum_nonneg fun j _ => sq_nonneg (h i j)))
        (Finset.mem_univ i₀))
  have hfloor_pos : 0 < floor :=
    mul_pos hcB_pos (mul_pos hC_ratio_pos (mul_pos (one_div_pos.mpr hN_posR) hsum_pos))
  let gBar : Fin P → ℝ := fun q => (1 / (N : ℝ)) * ∑ i : Fin N, g i q
  have hsecond_ge : (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) *
      ((1 / (N : ℝ)) * ∑ i : Fin N, ∑ q : Fin P, (g i q) ^ 2) ≤
      (1 / (F_B.card : ℝ)) * ∑ s ∈ F_B, ∑ q : Fin P, ((1 / (B : ℝ)) * ∑ i ∈ s, g i q) ^ 2 := by
    have hcoord : ∀ q : Fin P,
        (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) *
          ((1 / (N : ℝ)) * ∑ i : Fin N, (g i q) ^ 2) ≤
          (1 / (F_B.card : ℝ)) * ∑ s ∈ F_B, ((1 / (B : ℝ)) * ∑ i ∈ s, g i q) ^ 2 := by
      intro q
      let v : Fin N → ℝ := fun i => g i q - gBar q
      have hv_sum : ∑ i : Fin N, v i = 0 := by
        dsimp [v, gBar]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hN_posR.ne']
        ring
      have hvar_B := powersetCard_centered_sq_avg hN hB_pos hB_lt v hv_sum
      have havg_B := powersetCard_linear_avg (by omega) hB_pos hB_lt.le (fun i => g i q)
      have hF_pos : (0 : ℝ) < (F_B.card : ℝ) := by exact_mod_cast powersetCard_pos hB_lt.le
      have hpyth_B : (1 / (F_B.card : ℝ)) * ∑ s ∈ F_B, ((1 / (B : ℝ)) * ∑ i ∈ s, g i q) ^ 2 =
          (gBar q) ^ 2 +
            (1 / (F_B.card : ℝ)) * ∑ s ∈ F_B, ((1 / (B : ℝ)) * ∑ i ∈ s, v i) ^ 2 := by
        have hpt : ∀ s ∈ F_B, ((1 / (B : ℝ)) * ∑ i ∈ s, v i) ^ 2 =
            ((1 / (B : ℝ)) * ∑ i ∈ s, g i q) ^ 2 -
              2 * gBar q * ((1 / (B : ℝ)) * ∑ i ∈ s, g i q) + (gBar q) ^ 2 := by
          intro s hs
          have hcard : (s.card : ℝ) = (B : ℝ) := by
            exact_mod_cast (Finset.mem_powersetCard.mp hs).2
          have hsub : (1 / (B : ℝ)) * ∑ i ∈ s, v i =
              ((1 / (B : ℝ)) * ∑ i ∈ s, g i q) - gBar q := by
            dsimp [v]
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
            field_simp [hB_posR.ne']
          rw [hsub]
          ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        have hscaled : (1 / (F_B.card : ℝ)) * ∑ s ∈ F_B, ((1 / (B : ℝ)) * ∑ i ∈ s, g i q) =
            gBar q := havg_B
        field_simp [hF_pos.ne'] at hscaled ⊢
        rw [hscaled]
        ring
      have hpyth_N : (1 / (N : ℝ)) * ∑ i : Fin N, (v i) ^ 2 =
          ((1 / (N : ℝ)) * ∑ i : Fin N, (g i q) ^ 2) - (gBar q) ^ 2 := by
        have hptN : ∀ i : Fin N, (v i) ^ 2 =
            (g i q) ^ 2 - 2 * gBar q * g i q + (gBar q) ^ 2 := fun _ => by
          dsimp [v]
          ring
        simp_rw [hptN, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [gBar]
        field_simp [hN_posR.ne']
        ring
      rw [hpyth_B, hvar_B, hpyth_N]
      nlinarith [sq_nonneg (gBar q), hcB_le_one]
    have hsum_q := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hcoord q
    have hL_swap : ∑ q : Fin P, (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) *
        ((1 / (N : ℝ)) * ∑ i : Fin N, (g i q) ^ 2) =
        (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) *
          ((1 / (N : ℝ)) * ∑ i : Fin N, ∑ q : Fin P, (g i q) ^ 2) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have hR_swap : ∑ q : Fin P, (1 / (F_B.card : ℝ)) *
        ∑ s ∈ F_B, ((1 / (B : ℝ)) * ∑ i ∈ s, g i q) ^ 2 =
        (1 / (F_B.card : ℝ)) * ∑ s ∈ F_B, ∑ q : Fin P, ((1 / (B : ℝ)) * ∑ i ∈ s, g i q) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    linarith
  have hfloor_le : floor ≤
      (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) *
        ((1 / (N : ℝ)) * ∑ i : Fin N, ∑ q : Fin P, (g i q) ^ 2) := by
    dsimp [floor]
    refine mul_le_mul_of_nonneg_left ?_ hcB_pos.le
    have hpullC : ((C : ℝ) / ((C : ℝ) - 1)) *
        ((1 / (N : ℝ)) * ∑ i : Fin N, (1 - p i (y i)) ^ 2 * ∑ j : Fin m, (h i j) ^ 2) =
        (1 / (N : ℝ)) * ∑ i : Fin N,
          ((C : ℝ) / ((C : ℝ) - 1)) * ((1 - p i (y i)) ^ 2 * ∑ j : Fin m, (h i j) ^ 2) := by
      rw [← Finset.mul_sum]
      ring
    rw [hpullC]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
      (one_div_nonneg.mpr hN_posR.le)
    calc ((C : ℝ) / ((C : ℝ) - 1)) * ((1 - p i (y i)) ^ 2 * ∑ j : Fin m, (h i j) ^ 2)
        = (((C : ℝ) / ((C : ℝ) - 1)) * (1 - p i (y i)) ^ 2) * ∑ j : Fin m, (h i j) ^ 2 := by ring
      _ ≤ (∑ c : Fin C, (p i c - if c = y i then (1 : ℝ) else 0) ^ 2) *
            ∑ j : Fin m, (h i j) ^ 2 :=
            mul_le_mul_of_nonneg_right (ce_residual_norm_sq_lower_bound hC (p i) (y i) (hp_sum i))
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ ∑ q : Fin P, (g i q) ^ 2 := hreadout i
  have hmain_le := hfloor_le.trans hsecond_ge
  refine ⟨hfloor_pos, hmain_le, ?_⟩
  by_contra hall0
  push Not at hall0
  have hzero : (1 / (F_B.card : ℝ)) *
      ∑ s ∈ F_B, ∑ q : Fin P, ((1 / (B : ℝ)) * ∑ i ∈ s, g i q) ^ 2 = 0 := by
    have : ∑ s ∈ F_B, ∑ q : Fin P, ((1 / (B : ℝ)) * ∑ i ∈ s, g i q) ^ 2 = 0 :=
      Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun q _ =>
        sq_eq_zero_iff.mpr (hall0 s hs q)
    rw [this, mul_zero]
  linarith

end

end Paper.Library.CoherentFitting.SpacetimeClosure.Core.MiniBatchLaplacianVariance
