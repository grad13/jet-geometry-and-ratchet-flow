module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.RatchetFlow.ConesAndBregman.BilateralLoewnerCones
public import Paper.Library.RatchetFlow.ConesAndBregman.CrossoverMarginCeiling
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic
public import Paper.Library.Common.SchurLDLTAlgebra

/-!
# `Paper.Chapters.Ch13_BilateralConesBregmanQuenching.BilateralConesCrossover`

Chapter 13 (`\label{prop:ch10-bilateral-cones-horizon}`):
Bilateral PSD Loewner Cone Retention, Schur Rank Restoration, and Simplex Crossover Margin `M_cross`.
-/

namespace Paper.Chapters.Ch13_BilateralConesBregmanQuenching.BilateralConesCrossover

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

section Horizon
section Horizon
open Paper.Library.RatchetFlow.ConesAndBregman.BilateralLoewnerCones

/-- **Thm L1**: Bilateral Anti-Trapped Forward Invariance, Area-Lock Floor,
Leading-Minor No-Return, & Sharp `ρ₀`-Free Arbitrary-`(L, r, m_k)` Matrix AM–GM Boost. -/
theorem bilateralLoewner_cone_invariant_and_amgm_boost
    {L r : ℕ} (hr : 0 < r) (m : Fin (L + 1) → ℕ)
    (C : ℕ → ∀ k : Fin (L + 1), Matrix (Fin (m k)) (Fin r) ℝ)
    (V : ℕ → ∀ l : Fin L, Matrix (Fin (m l.succ)) (Fin r) ℝ) (M : Matrix (Fin r) (Fin r) ℝ)
    {dMin ρ₀ δ_G δ_D : ℝ} (hd : 0 < dMin) (hρ₀ : 0 < ρ₀) (hδG : 0 < δ_G) (hδD : 0 < δ_D)
    (κ_G κ_D : Fin L → ℝ) (hκG : ∀ l, 0 ≤ κ_G l) (hκD : ∀ l, 0 ≤ κ_D l) (t₀ N : ℕ) (htN : t₀ ≤ N)
    (hInit : ∀ l : Fin L, InBilateralLoewnerCone (V t₀ l) (C t₀ l.succ) ρ₀ δ_G δ_D)
    (hStepG : ∀ t, t₀ ≤ t → t < N → ∀ l : Fin L,
      InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ δ_G δ_D →
      RelLower (gram (C t l.succ)) (gram (C (t + 1) l.succ)) (1 + κ_G l))
    (hStepD : ∀ t, t₀ ≤ t → t < N → ∀ l : Fin L,
      InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ δ_G δ_D →
      RelLower (gram (V t l)) (gram (V (t + 1) l)) (1 + κ_D l))
    (hStepAlign : ∀ t, t₀ ≤ t → t < N → ∀ l : Fin L,
      InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ δ_G δ_D →
      ρ₀ ≤ grassmannAlign (V (t + 1) l) (C (t + 1) l.succ)) :
    ∀ t, t₀ ≤ t → t ≤ N →
      (∀ l : Fin L, InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ δ_G δ_D ∧
        (1 + κ_G l) ^ (r * (t - t₀)) * (gram (C t₀ l.succ)).det ≤ (gram (C t l.succ)).det ∧
        (1 + κ_D l) ^ (r * (t - t₀)) * (gram (V t₀ l)).det ≤ (gram (V t l)).det ∧
        ρ₀ * ((1 + κ_G l) ^ (r * (t - t₀)) * (gram (C t₀ l.succ)).det) *
             ((1 + κ_D l) ^ (r * (t - t₀)) * (gram (V t₀ l)).det) ≤ areaDet (V t l) (C t l.succ) ^ 2 ∧
        ∀ (k : ℕ) (hk : k ≤ r), (1 + κ_G l) ^ (k * (t - t₀)) *
          (leadingSubmatrix k hk (gram (C t₀ l.succ))).det ≤
          (leadingSubmatrix k hk (gram (C t l.succ))).det) ∧
      ((L + 1 : ℕ) : ℝ) * (r : ℝ) * (|M.det| ^ 2) ^ ((1 : ℝ) / (r : ℝ)) *
        dMin ^ ((2 * (L : ℝ)) / ((L + 1 : ℕ) : ℝ)) *
        ((gram (C t 0)).det * ∏ l : Fin L,
            ((1 + κ_G l) ^ (r * (t - t₀)) * (gram (C t₀ l.succ)).det) *
            ((1 + κ_D l) ^ (r * (t - t₀)) * (gram (V t₀ l)).det)) ^
          ((1 : ℝ) / ((r : ℝ) * ((L + 1 : ℕ) : ℝ))) ≤
        (((Mᵀ * M) * gram (C t (Fin.last L))).trace +
          ∑ l : Fin L, dMin ^ 2 * ((Mᵀ * gram (V t l) * M) * gram (C t l.castSucc)).trace) := by
  have _ := htN; have _ := hδG; have _ := hδD
  have hInv : ∀ d : ℕ, t₀ + d ≤ N → ∀ l : Fin L,
      InBilateralLoewnerCone (V (t₀ + d) l) (C (t₀ + d) l.succ) ρ₀ δ_G δ_D ∧
      RelLower (gram (C t₀ l.succ)) (gram (C (t₀ + d) l.succ)) ((1 + κ_G l) ^ d) ∧
      RelLower (gram (V t₀ l)) (gram (V (t₀ + d) l)) ((1 + κ_D l) ^ d) := fun d hdN l => by
    induction d with
    | zero => simpa using ⟨hInit l, fun u => by simp, fun u => by simp⟩
    | succ d ih =>
      have hlt := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hdN
      obtain ⟨hA, hRG, hRD⟩ := ih (Nat.le_of_lt hlt)
      have h1G : 1 ≤ 1 + κ_G l := by linarith [hκG l]
      have h1D : 1 ≤ 1 + κ_D l := by linarith [hκD l]
      have hSG := hStepG (t₀ + d) (Nat.le_add_right t₀ d) hlt l hA
      have hSD := hStepD (t₀ + d) (Nat.le_add_right t₀ d) hlt l hA
      exact ⟨⟨relLower_posDef hA.1 (gram_isHermitian _) (by linarith) hSG,
          relLower_posDef hA.2.1 (gram_isHermitian _) (by linarith) hSD,
          le_trans hA.2.2.1 (le_trans (le_mul_of_one_le_left (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hA.1).le (one_le_pow₀ h1G))
            (relLower_det_transfer hA.1 (gram_isHermitian _) (by linarith) hSG)),
          le_trans hA.2.2.2.1 (le_trans (le_mul_of_one_le_left (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hA.2.1).le (one_le_pow₀ h1D))
            (relLower_det_transfer hA.2.1 (gram_isHermitian _) (by linarith) hSD)),
          hStepAlign (t₀ + d) (Nat.le_add_right t₀ d) hlt l hA⟩,
        by rw [pow_succ]; exact relLower_trans hRG hSG (by linarith),
        by rw [pow_succ]; exact relLower_trans hRD hSD (by linarith)⟩
  intro t ht0 htN'
  set d : ℕ := t - t₀; have htd : t₀ + d = t := Nat.add_sub_of_le ht0
  have hLayer := fun l : Fin L => by
    obtain ⟨hA, hRG, hRD⟩ := hInv d (by rw [htd]; exact htN') l
    rw [htd] at hA hRG hRD
    have hGdet := relLower_pow_det (hInit l).1 (gram_isHermitian _) (by linarith [hκG l]) hRG
    have hDdet := relLower_pow_det (hInit l).2.1 (gram_isHermitian _) (by linarith [hκD l]) hRD
    have hArea : ρ₀ * ((1 + κ_G l) ^ (r * d) * (gram (C t₀ l.succ)).det) *
        ((1 + κ_D l) ^ (r * d) * (gram (V t₀ l)).det) ≤ areaDet (V t l) (C t l.succ) ^ 2 := by
      have hal := hA.2.2.2.2; unfold grassmannAlign at hal
      rw [le_div_iff₀ (mul_pos (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hA.2.1) (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hA.1))] at hal
      have hpl := mul_le_mul hGdet hDdet
        (mul_nonneg (pow_nonneg (by linarith [hκD l]) _) (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (hInit l).2.1).le) (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hA.1).le
      nlinarith [hρ₀]
    have hLead : ∀ (k : ℕ) (hk : k ≤ r), (1 + κ_G l) ^ (k * d) *
        (leadingSubmatrix k hk (gram (C t₀ l.succ))).det ≤
        (leadingSubmatrix k hk (gram (C t l.succ))).det := fun k hk =>
      relLower_pow_det (posDef_leadingSubmatrix hk (hInit l).1) (posDef_leadingSubmatrix hk hA.1).isHermitian
        (by linarith [hκG l]) (fun u => by rw [quadForm_leadingSubmatrix, quadForm_leadingSubmatrix]; exact hRG _)
    exact And.intro hA (And.intro hGdet (And.intro hDdet (And.intro hArea hLead)))
  refine ⟨hLayer, ?_⟩
  let detG : Fin (L + 1) → ℝ := fun k => (gram (C t k)).det
  let detD : Fin L → ℝ := fun l => (gram (V t l)).det
  let R : ℝ := (r : ℝ); let N_real : ℝ := ((L + 1 : ℕ) : ℝ); let c : ℝ := (|M.det| ^ 2) ^ ((1 : ℝ) / R)
  have hRpos : 0 < R := Nat.cast_pos.mpr hr; have hNpos : 0 < N_real := by positivity
  have hG_nn : ∀ k, 0 ≤ detG k := fun k => (Paper.Library.Common.SchurLDLTAlgebra.posSemidef_det_ge_zero (posSemidef_transpose_mul_self (C t k)))
  have hD_nn : ∀ l, 0 ≤ detD l := fun l => (Paper.Library.Common.SchurLDLTAlgebra.posSemidef_det_ge_zero (posSemidef_transpose_mul_self (V t l)))
  let f : Fin (L + 1) → ℝ := Fin.lastCases (detG (Fin.last L) ^ ((1 : ℝ) / R))
    (fun l => dMin ^ 2 * (detD l * detG l.castSucc) ^ ((1 : ℝ) / R))
  let K : Fin (L + 1) → ℝ := Fin.lastCases (((Mᵀ * M) * gram (C t (Fin.last L))).trace)
    (fun l => dMin ^ 2 * ((Mᵀ * gram (V t l) * M) * gram (C t l.castSucc)).trace)
  have hf_nn : ∀ k, 0 ≤ f k := Fin.lastCases
    (by dsimp [f]; rw [Fin.lastCases_last]; exact Real.rpow_nonneg (hG_nn _) _)
    (fun l => by dsimp [f]; rw [Fin.lastCases_castSucc]
                 exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (mul_nonneg (hD_nn l) (hG_nn _)) _))
  have hKf : ∀ k : Fin (L + 1), R * c * f k ≤ K k := Fin.lastCases
    (by
      have h1_psd : (1 : Matrix (Fin r) (Fin r) ℝ).PosSemidef := by
        simpa using posSemidef_transpose_mul_self (1 : Matrix (Fin r) (Fin r) ℝ)
      have htr := trace_cong_gram_ge hr M h1_psd (C t (Fin.last L))
      simp only [Matrix.mul_one, Matrix.det_one, one_mul] at htr
      dsimp [K, f, R, c] at htr ⊢; rw [Fin.lastCases_last, Fin.lastCases_last]; linarith)
    (fun l => by
      have hV_psd : (gram (V t l)).PosSemidef := posSemidef_transpose_mul_self (V t l)
      have hm := mul_le_mul_of_nonneg_left (trace_cong_gram_ge hr M hV_psd (C t l.castSucc)) (sq_nonneg dMin)
      dsimp [K, f, R, c] at hm ⊢; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]; linarith)
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (L + 1)))
    (fun _ => (1 : ℝ) / N_real) f (fun _ _ => by positivity)
    (by dsimp [N_real]; simp [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ (by positivity))
    (fun k _ => hf_nn k)
  rw [Real.finsetProd_rpow _ _ (fun k _ => hf_nn k), ← Finset.mul_sum, one_div_mul_eq_div] at hamgm
  let baseProd : ℝ := detG 0 * ∏ l : Fin L,
    ((1 + κ_G l) ^ (r * d) * (gram (C t₀ l.succ)).det) *
    ((1 + κ_D l) ^ (r * d) * (gram (V t₀ l)).det)
  have hbase_nn : 0 ≤ baseProd := mul_nonneg (hG_nn 0) (Finset.prod_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hκG l]) _) (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (hInit l).1).le)
      (mul_nonneg (pow_nonneg (by linarith [hκD l]) _) (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (hInit l).2.1).le))
  have hbase_le : baseProd ≤ detG (Fin.last L) * ∏ l : Fin L, (detD l * detG l.castSucc) := by
    have hshift : detG (Fin.last L) * ∏ l : Fin L, detG l.castSucc = detG 0 * ∏ l : Fin L, detG l.succ := by
      have h1 := Fin.prod_univ_castSucc detG; have h2 := Fin.prod_univ_succ detG; linarith
    rw [show detG (Fin.last L) * ∏ l : Fin L, (detD l * detG l.castSucc) =
        detG 0 * ∏ l : Fin L, (detG l.succ * detD l) by
      simp only [Finset.prod_mul_distrib]
      rw [mul_comm (∏ x : Fin L, detD x) (∏ x : Fin L, detG x.castSucc), ← mul_assoc, hshift]; ring]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun l _ => mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hκG l]) _) (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (hInit l).1).le)
        (mul_nonneg (pow_nonneg (by linarith [hκD l]) _) (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (hInit l).2.1).le))
      (fun l _ => mul_le_mul (hLayer l).2.1 (hLayer l).2.2.1
        (mul_nonneg (pow_nonneg (by linarith [hκD l]) _) (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero (hInit l).2.1).le) (hG_nn _))) (hG_nn 0)
  have hprod_f : ∏ k : Fin (L + 1), f k =
      dMin ^ (2 * L) * (detG (Fin.last L) * ∏ l : Fin L, (detD l * detG l.castSucc)) ^ ((1 : ℝ) / R) := by
    rw [Fin.prod_univ_castSucc]; simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc]
    conv_lhs =>
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
        Real.finsetProd_rpow Finset.univ _ (fun l _ => mul_nonneg (hD_nn l) (hG_nn _)), mul_assoc,
        ← Real.mul_rpow (Finset.prod_nonneg fun l _ => mul_nonneg (hD_nn l) (hG_nn _)) (hG_nn _),
        mul_comm (∏ l : Fin L, detD l * detG l.castSucc) (detG (Fin.last L))]
  have hpow_le : dMin ^ ((2 * (L : ℝ)) / N_real) * baseProd ^ ((1 : ℝ) / (R * N_real)) ≤
      (∏ k : Fin (L + 1), f k) ^ ((1 : ℝ) / N_real) := by
    have h2 := Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hbase_nn hbase_le (by positivity : (0 : ℝ) ≤ 1 / R)) (pow_nonneg hd.le (2 * L)))
      (by positivity : (0 : ℝ) ≤ 1 / N_real)
    rw [← hprod_f, Real.mul_rpow (pow_nonneg hd.le (2 * L)) (Real.rpow_nonneg hbase_nn _),
      ← Real.rpow_natCast dMin (2 * L), ← Real.rpow_mul hd.le, ← Real.rpow_mul hbase_nn,
      one_div_mul_one_div] at h2
    simpa [div_eq_mul_inv] using h2
  have hsum_le : N_real * (R * c) * ((∑ k : Fin (L + 1), f k) / N_real) ≤ ∑ k : Fin (L + 1), K k := by
    calc N_real * (R * c) * ((∑ k : Fin (L + 1), f k) / N_real) = R * c * ∑ k, f k := by field_simp [hNpos.ne']
      _ ≤ ∑ k, K k := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hKf k
  have hsumK : ∑ k : Fin (L + 1), K k = (((Mᵀ * M) * gram (C t (Fin.last L))).trace +
      ∑ l : Fin L, dMin ^ 2 * ((Mᵀ * gram (V t l) * M) * gram (C t l.castSucc)).trace) := by
    rw [Fin.sum_univ_castSucc, add_comm]; simp [K]
  have hchain := le_trans (mul_le_mul_of_nonneg_left (le_trans hpow_le hamgm) (by positivity)) hsum_le
  rw [← hsumK]; linarith


end Horizon


section Cone
section Cone
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.RatchetFlow.ConesAndBregman.CrossoverMarginCeiling

/-- **Thm L4**: Coherent Generalization Interior vs. Tight Denominator-`C`
Memorization Event Horizon. -/
theorem coherent_generalization_cone_vs_crossover_margin
    (C : ℕ) (hC : 2 ≤ C)
    (C_clean P_priv M_cl r_cl r_priv θ_clean θ_priv θ_priv_low : ℕ → ℝ)
    {η w_cl ρ_noise K_cl_max K_priv_min r_priv_min γ_mem δ_gap θ_max τ_mem : ℝ}
    (hη : 0 < η) (hw : 0 < w_cl) (hρ : 0 < ρ_noise)
    (hKcl : 0 < K_cl_max) (hKpriv : 0 < K_priv_min) (hrN : 0 < r_priv_min)
    (hClean_decay : ∀ t, r_cl t ≤ Real.sqrt 2 * ((C - 1 : ℕ) : ℝ) * Real.exp (-M_cl t))
    (hPriv_floor : ∀ t, r_priv_min ≤ r_priv t)
    (hClean_cap : ∀ t, θ_clean t ≤ K_cl_max * η * (w_cl / (C : ℝ)) * r_cl t)
    (hPriv_low : ∀ t, K_priv_min * η * ρ_noise * r_priv t ≤ θ_priv_low t)
    (hθ_pos : ∀ t, 0 < 1 + θ_clean t) (hθ_le : ∀ t, θ_clean t ≤ θ_max)
    (hP_nn : ∀ t, 0 ≤ P_priv t) (hC_pos : ∀ t, 0 < C_clean t) :
    (∀ t₀ t₁ : ℕ, t₀ ≤ t₁ →
      (∀ t, t₀ ≤ t → t < t₁ → 0 ≤ 1 + θ_priv t ∧ θ_priv t ≤ θ_clean t - δ_gap ∧
        (1 + θ_clean t) * C_clean t ≤ C_clean (t + 1) ∧ P_priv (t + 1) ≤ (1 + θ_priv t) * P_priv t) →
      0 ≤ δ_gap →
      P_priv t₁ / C_clean t₁ ≤
        Real.exp (-((t₁ - t₀ : ℕ) : ℝ) * δ_gap / (1 + θ_max)) * (P_priv t₀ / C_clean t₀)) ∧
    (∀ t : ℕ,
      Real.log (Real.sqrt 2 * ((C - 1 : ℕ) : ℝ) * K_cl_max * w_cl /
        ((C : ℝ) * K_priv_min * ρ_noise * r_priv_min)) < M_cl t →
      θ_clean t < θ_priv_low t) ∧
    (∀ T_sat K : ℕ, 0 < γ_mem → 0 < P_priv T_sat → 0 < τ_mem →
      (∀ t, T_sat ≤ t → t < T_sat + K →
        C_clean (t + 1) ≤ (1 + θ_clean t) * C_clean t ∧
        (1 + θ_priv_low t) * P_priv t ≤ P_priv (t + 1) ∧
        (1 + γ_mem) * (1 + θ_clean t) ≤ 1 + θ_priv_low t) →
      Real.log (τ_mem / (P_priv T_sat / C_clean T_sat)) / Real.log (1 + γ_mem) ≤ (K : ℝ) →
      τ_mem ≤ P_priv (T_sat + K) / C_clean (T_sat + K)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t₀ t₁ ht01 hstep hδ
    have hind : ∀ k : ℕ, t₀ + k ≤ t₁ → P_priv (t₀ + k) / C_clean (t₀ + k) ≤
        Real.exp (-(k : ℝ) * δ_gap / (1 + θ_max)) * (P_priv t₀ / C_clean t₀) := fun k hk => by
      induction k with
      | zero => simp
      | succ k ih =>
        have hlt := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hk
        obtain ⟨hpriv_nn, hgap, hC_step, hP_step⟩ := hstep (t₀ + k) (Nat.le_add_right t₀ k) hlt
        have hα := hθ_pos (t₀ + k)
        have hratio : (1 + θ_priv (t₀ + k)) / (1 + θ_clean (t₀ + k)) ≤ Real.exp (-δ_gap / (1 + θ_max)) := by
          have h1 : (1 + θ_priv (t₀ + k)) / (1 + θ_clean (t₀ + k)) ≤ 1 - δ_gap / (1 + θ_clean (t₀ + k)) := by
            rw [div_le_iff₀ hα]; field_simp [hα.ne']; linarith
          have h2 : δ_gap / (1 + θ_max) ≤ δ_gap / (1 + θ_clean (t₀ + k)) :=
            div_le_div_of_nonneg_left hδ hα (by linarith [hθ_le (t₀ + k)])
          have h3 := Real.add_one_le_exp (-δ_gap / (1 + θ_max)); nth_rw 1 [neg_div] at h3; linarith
        have hdiv : P_priv (t₀ + k + 1) / C_clean (t₀ + k + 1) ≤
            ((1 + θ_priv (t₀ + k)) / (1 + θ_clean (t₀ + k))) * (P_priv (t₀ + k) / C_clean (t₀ + k)) := by
          have hle := div_le_div₀ (mul_nonneg hpriv_nn (hP_nn _)) hP_step (mul_pos hα (hC_pos _)) hC_step
          rwa [mul_div_mul_comm] at hle
        calc P_priv (t₀ + k + 1) / C_clean (t₀ + k + 1)
            ≤ Real.exp (-δ_gap / (1 + θ_max)) *
                (Real.exp (-(k : ℝ) * δ_gap / (1 + θ_max)) * (P_priv t₀ / C_clean t₀)) :=
              le_trans hdiv (mul_le_mul hratio (ih (Nat.le_of_lt hlt)) (div_nonneg (hP_nn _) (hC_pos _).le)
                (Real.exp_pos _).le)
          _ = Real.exp (-((k + 1 : ℕ) : ℝ) * δ_gap / (1 + θ_max)) * (P_priv t₀ / C_clean t₀) := by
              rw [← mul_assoc, ← Real.exp_add]
              congr 2; push_cast; ring
    have hfin := hind (t₁ - t₀) (Nat.add_sub_of_le ht01).le; rwa [Nat.add_sub_of_le ht01] at hfin
  · intro t hM
    have hCm1 : (0 : ℝ) < ((C - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hC)
    have hCpos : (0 : ℝ) < (C : ℝ) := by positivity
    let X : ℝ := Real.sqrt 2 * ((C - 1 : ℕ) : ℝ) * K_cl_max * w_cl /
      ((C : ℝ) * K_priv_min * ρ_noise * r_priv_min)
    have hX : 0 < X := by positivity
    have hexp_lt : Real.exp (-M_cl t) < X⁻¹ := by
      calc Real.exp (-M_cl t) < Real.exp (-Real.log X) := Real.exp_lt_exp.mpr (by linarith)
        _ = X⁻¹ := by rw [Real.exp_neg, Real.exp_log hX]
    have hclean_lt : K_cl_max * η * (w_cl / (C : ℝ)) * r_cl t < K_priv_min * η * ρ_noise * r_priv_min := by
      have hpre : 0 < K_cl_max * η * (w_cl / (C : ℝ)) * (Real.sqrt 2 * ((C - 1 : ℕ) : ℝ)) := by positivity
      calc K_cl_max * η * (w_cl / (C : ℝ)) * r_cl t
          ≤ (K_cl_max * η * (w_cl / (C : ℝ)) * (Real.sqrt 2 * ((C - 1 : ℕ) : ℝ))) * Real.exp (-M_cl t) := by
            nlinarith [hClean_decay t, show 0 ≤ K_cl_max * η * (w_cl / (C : ℝ)) by positivity]
        _ < (K_cl_max * η * (w_cl / (C : ℝ)) * (Real.sqrt 2 * ((C - 1 : ℕ) : ℝ))) * X⁻¹ :=
            mul_lt_mul_of_pos_left hexp_lt hpre
        _ = K_priv_min * η * ρ_noise * r_priv_min := by
            dsimp [X]; field_simp [hCpos.ne', hCm1.ne', hKcl.ne', hw.ne', hKpriv.ne', hρ.ne', hrN.ne']
    have hpriv := le_trans (mul_le_mul_of_nonneg_left (hPriv_floor t) (by positivity)) (hPriv_low t)
    linarith [hClean_cap t]
  · intro T_sat K hγ hP0 hτ hstep hK
    have hind : ∀ j : ℕ, j ≤ K → (1 + γ_mem) ^ j * (P_priv T_sat / C_clean T_sat) ≤
        P_priv (T_sat + j) / C_clean (T_sat + j) := fun j hj => by
      induction j with
      | zero => simp
      | succ j ih =>
        have hlt := Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hj) T_sat
        obtain ⟨hC_step, hP_step, hγ_step⟩ := hstep (T_sat + j) (Nat.le_add_right T_sat j) hlt
        have hα := hθ_pos (T_sat + j)
        have hP_mul : (1 + γ_mem) * ((1 + θ_clean (T_sat + j)) * P_priv (T_sat + j)) ≤
            P_priv (T_sat + j + 1) := by
          have := mul_le_mul_of_nonneg_right hγ_step (hP_nn (T_sat + j)); linarith
        have hdiv : (1 + γ_mem) * (P_priv (T_sat + j) / C_clean (T_sat + j)) ≤
            P_priv (T_sat + j + 1) / C_clean (T_sat + j + 1) := by
          have hle := div_le_div₀ (hP_nn (T_sat + j + 1)) hP_mul (hC_pos (T_sat + j + 1)) hC_step
          calc (1 + γ_mem) * (P_priv (T_sat + j) / C_clean (T_sat + j))
              = (1 + γ_mem) * ((1 + θ_clean (T_sat + j)) * P_priv (T_sat + j)) /
                  ((1 + θ_clean (T_sat + j)) * C_clean (T_sat + j)) := by
                field_simp [hα.ne', (hC_pos (T_sat + j)).ne']
            _ ≤ P_priv (T_sat + j + 1) / C_clean (T_sat + j + 1) := hle
        calc (1 + γ_mem) ^ (j + 1) * (P_priv T_sat / C_clean T_sat)
            = (1 + γ_mem) * ((1 + γ_mem) ^ j * (P_priv T_sat / C_clean T_sat)) := by rw [pow_succ']; ring
          _ ≤ P_priv (T_sat + j + 1) / C_clean (T_sat + j + 1) :=
              le_trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hj)) (by linarith)) hdiv
    have hr0 : 0 < P_priv T_sat / C_clean T_sat := div_pos hP0 (hC_pos T_sat)
    have hlog_le : Real.log (τ_mem / (P_priv T_sat / C_clean T_sat)) ≤ Real.log ((1 + γ_mem) ^ K) := by
      rw [Real.log_pow]; exact (div_le_iff₀ (Real.log_pos (by linarith))).mp hK
    have hexp_le := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos hτ hr0), Real.exp_log (pow_pos (by linarith) K)] at hexp_le
    exact le_trans ((div_le_iff₀ hr0).mp hexp_le) (hind K le_rfl)


end Cone
end Cone
end Horizon

end
end
end Paper.Chapters.Ch13_BilateralConesBregmanQuenching.BilateralConesCrossover
