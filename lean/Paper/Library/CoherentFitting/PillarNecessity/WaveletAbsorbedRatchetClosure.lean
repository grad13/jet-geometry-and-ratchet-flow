module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.GramLoewner
public import Paper.Library.Common.SchurRationalMatrixLemmas
public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet

/-! # Wavelet-Absorbed Shear-Free & `outlier_pairing`-Free Jet-Ratchet Closure (limit-purged)
Standalone pure-Mathlib (`v4.35.0`), limit-purged (limit-purged) and pure-`(M2)` formalization absorbing
the order-`k_*` discrete mother wavelet `jetK Act.σ Act.h Act.k_star (z_j)` into
`Ṽ_{j,a} = Δ_h^(k_*) σ(z_j) V_{j,a}`: planted-row-immune `outlier_pairing` discharge, `C¹`
non-wavelet tail-monopoly converse witness, Borel-shear-invariant determinant growth, and unbundled
shear-free CE closure. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.PillarNecessity.WaveletAbsorbedRatchetClosure
open Matrix
open Paper.Library.Common.LinearAlgebra
open Paper.Library.Common.GramLoewner
export Paper.Library.Common.GramLoewner (gram pairing grassmannAlign)
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — `(M2)` Mother-Wavelet Tail Decay & Planted-Row-Immune Outlier Discharge -/
def InWaveletLoewnerCone {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) (ρ₀ δ_G δ_D : ℝ) : Prop :=
  δ_G ≤ (gram H).det ∧ δ_D ≤ (gram V).det ∧ ρ₀ ≤ grassmannAlign V H
def waveletDual (Act : OrderKJetMotherWavelet) {m r : ℕ} (V : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) :
    Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun j a => jetK Act.σ Act.h Act.k_star (z j) * V j a
def tailOutliers {m : ℕ} (z : Fin m → ℝ) (Z0 : ℝ) : Finset (Fin m) := Finset.univ.filter (fun j => Z0 ≤ |z j|)
def subsetProj {m : ℕ} (S : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun j => if j ∈ S then 1 else 0)
def waveletOutlierPairing (Act : OrderKJetMotherWavelet) {m r : ℕ} (V C : Matrix (Fin m) (Fin r) ℝ)
    (z : Fin m → ℝ) (S : Finset (Fin m)) :
    Matrix (Fin r) (Fin r) ℝ := (waveletDual Act V z)ᵀ * subsetProj S * C

private lemma abs_jetK_le_pow_lip_aux (σ : ℝ → ℝ) (h L_σ : ℝ) (hh : 0 ≤ h)
    (hσ_lip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|) :
    ∀ (k : ℕ) (u : ℝ), |jetK σ h (k + 1) u| ≤ (2 : ℝ) ^ k * (L_σ * h)
  | 0, u => by
    simp only [jetK, pow_zero, one_mul]
    have h1 := hσ_lip (u + h) u
    rwa [add_sub_cancel_left, abs_of_nonneg hh] at h1
  | k + 1, u => by
    simp only [jetK]
    have htri := abs_sub (jetK σ h (k + 1) (u + h)) (jetK σ h (k + 1) u)
    have h1 := abs_jetK_le_pow_lip_aux σ h L_σ hh hσ_lip k (u + h)
    have h2 := abs_jetK_le_pow_lip_aux σ h L_σ hh hσ_lip k u
    calc |jetK σ h (k + 1) (u + h) - jetK σ h (k + 1) u|
        ≤ |jetK σ h (k + 1) (u + h)| + |jetK σ h (k + 1) u| := htri
      _ ≤ (2 : ℝ) ^ k * (L_σ * h) + (2 : ℝ) ^ k * (L_σ * h) := add_le_add h1 h2
      _ = (2 : ℝ) ^ (k + 1) * (L_σ * h) := by rw [pow_succ']; ring

lemma abs_jetK_le_pow_lip (Act : OrderKJetMotherWavelet) (u : ℝ) :
    |jetK Act.σ Act.h Act.k_star u| ≤ (2 : ℝ) ^ (Act.k_star - 1) * (Act.L_σ * Act.h) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by have := Act.hk_ge_two; omega : Act.k_star ≠ 0)
  rw [hk, Nat.succ_sub_one]
  exact abs_jetK_le_pow_lip_aux Act.σ Act.h Act.L_σ Act.hh_pos.le Act.hσ_lip k u

lemma outlier_det_lower {r : ℕ} (F B : Matrix (Fin r) (Fin r) ℝ) {θ_out : ℝ}
    (hθ0 : 0 ≤ θ_out) (hθ1 : θ_out ≤ 1)
    (hB : ∀ u : Fin r → ℝ,
      ∑ i, (B.mulVec u i) ^ 2 ≤ θ_out ^ 2 * ∑ i, (F.mulVec u i) ^ 2) :
    (1 - θ_out) ^ r * |F.det| ≤ |(F - B).det| := by
  by_cases hF : F.det = 0
  · simp [hF]
  · have huF : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
    let K : Matrix (Fin r) (Fin r) ℝ := 1 - B * F⁻¹
    have hI_pd : (1 : Matrix (Fin r) (Fin r) ℝ).PosDef :=
      Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun u hu => by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
        simpa [dotProduct, sq] using lt_of_lt_of_le (sq_pos_of_ne_zero hi)
          (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))
    have hrel : RelLower (1 : Matrix (Fin r) (Fin r) ℝ) (gram K) ((1 - θ_out) ^ 2) :=
      fun v => by
        have hFu : F *ᵥ (F⁻¹ *ᵥ v) = v := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv F huF, Matrix.one_mulVec]
        have hBu : ∑ i, ((B *ᵥ (F⁻¹ *ᵥ v)) i) ^ 2 ≤ θ_out ^ 2 * ∑ i, (v i) ^ 2 := by
          simpa [hFu] using hB (F⁻¹ *ᵥ v)
        have hKv : (1 - θ_out) ^ 2 * ∑ i : Fin r, (v i) ^ 2 ≤
            ∑ i : Fin r, (K.mulVec v i) ^ 2 :=
          (rev_triangle_sq_sum v (B *ᵥ (F⁻¹ *ᵥ v)) hθ0 hθ1 hBu).trans_eq
            (Finset.sum_congr rfl fun i _ => by
              dsimp [K]
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Pi.sub_apply])
        have hlhs : quadForm (1 : Matrix (Fin r) (Fin r) ℝ) v = ∑ i : Fin r, (v i) ^ 2 := by
          simp [quadForm, dotProduct, sq]
        rw [hlhs, quadForm_gram_eq_sum_sq K v]
        exact hKv
    have hdetK : (gram K).det = K.det ^ 2 := by
      simp [gram, Matrix.det_mul, Matrix.det_transpose, sq]
    have hsq : ((1 - θ_out) ^ r) ^ 2 ≤ |K.det| ^ 2 := by
      have htr := relLower_det_transfer hI_pd (gram_isHermitian K) (sq_nonneg _) hrel
      rw [Matrix.det_one, mul_one, hdetK, ← sq_abs K.det, ← pow_mul, mul_comm 2 r,
        pow_mul] at htr
      exact htr
    have hKF : K * F = F - B := by
      simp [K, Matrix.sub_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul F huF]
    rw [← hKF, Matrix.det_mul, abs_mul]
    have hK_lb : (1 - θ_out) ^ r ≤ |K.det| := by
      nlinarith [pow_nonneg (by linarith : 0 ≤ 1 - θ_out) r, abs_nonneg K.det]
    exact mul_le_mul_of_nonneg_right hK_lb (abs_nonneg F.det)

lemma det_sq_mul_norm_sq_le_frobSq_pow_mulVec {r : ℕ}
    (F : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) :
    F.det ^ 2 * ∑ i : Fin r, (u i) ^ 2 ≤
      (frobSq F) ^ (r - 1) * ∑ i : Fin r, (F.mulVec u i) ^ 2 := by
  cases r with
  | zero => simp
  | succ n =>
    have hF_nn : 0 ≤ frobSq F :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hFdet : F.det = 0
    · rw [hFdet, zero_pow two_ne_zero, zero_mul]
      exact mul_nonneg (pow_nonneg hF_nn _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · let G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := gram F
      have hG_psd : G.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (gram_isHermitian F) fun v => by
          rw [star_trivial]
          exact quadForm_gram_nonneg F v
      have hG_det : G.det = F.det ^ 2 := by
        simp [G, gram, Matrix.det_mul, Matrix.det_transpose, sq]
      have hG_pd : G.PosDef :=
        Paper.Library.Common.SchurLDLTAlgebra.posDef_of_posSemidef_det_pos hG_psd
          (hG_det ▸ sq_pos_of_ne_zero hFdet)
      have hG_tr : G.trace = frobSq F := by
        simp only [G, gram, frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.transpose_apply, ← sq]
        exact Finset.sum_comm
      have htr_pos : 0 < G.trace := Finset.sum_pos
        (fun i _ => Paper.Library.Common.SchurLDLTAlgebra.posDef_diag_gt hG_pd i)
        ⟨0, Finset.mem_univ _⟩
      obtain ⟨_, hfl⟩ :=
        Paper.Library.Common.SchurRationalMatrixLemmas.posDef_rational_floor (Nat.succ_pos n) hG_pd
      have hpow_pos : 0 < G.trace ^ n := pow_pos htr_pos n
      have hmul := mul_le_mul_of_nonneg_left (hfl u) hpow_pos.le
      have hcancel : G.trace ^ n * ((G.det / G.trace ^ n) * (u ⬝ᵥ u)) =
          G.det * (u ⬝ᵥ u) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hpow_pos.ne']
      have hu_dot : u ⬝ᵥ u = ∑ i : Fin (n + 1), (u i) ^ 2 := by simp [dotProduct, sq]
      have hGu_dot : u ⬝ᵥ (G *ᵥ u) = ∑ i : Fin (n + 1), (F.mulVec u i) ^ 2 :=
        quadForm_gram_eq_sum_sq F u
      change G.trace ^ n * ((G.det / G.trace ^ n) * (u ⬝ᵥ u)) ≤
        G.trace ^ n * (u ⬝ᵥ (G *ᵥ u)) at hmul
      rw [hcancel, hG_det, hG_tr, hu_dot, hGu_dot] at hmul
      exact hmul

lemma mulVec_sq_sum_le_frobSq {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (u : Fin r → ℝ) :
    ∑ a : Fin r, (M.mulVec u a) ^ 2 ≤ frobSq M * ∑ b : Fin r, (u b) ^ 2 := by
  rw [frobSq, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => by
    simpa [Matrix.mulVec, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M a) u

lemma frobSq_wavelet_sub_pairing_le (Act : OrderKJetMotherWavelet) {m r : ℕ}
    (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) (S : Finset (Fin m)) (B : ℝ)
    (hB : ∀ j ∈ S, |jetK Act.σ Act.h Act.k_star (z j)| ≤ B) (hC : ∀ j b, |C j b| ≤ 1) :
    frobSq ((waveletDual Act V z)ᵀ * subsetProj S * C) ≤ (r : ℝ) * (S.card : ℝ) * B ^ 2 * frobSq V := by
  have hEntry : ∀ a b : Fin r,
      (((waveletDual Act V z)ᵀ * subsetProj S * C) a b) ^ 2 ≤
        ((S.card : ℝ) * B ^ 2) * ∑ j : Fin m, (V j a) ^ 2 := fun a b => by
    have hSC : ∀ j : Fin m, (subsetProj S * C) j b = if j ∈ S then C j b else 0 := fun j => by
      simp [subsetProj, Matrix.mul_apply, Matrix.diagonal_apply]
    have hEq : ((waveletDual Act V z)ᵀ * subsetProj S * C) a b =
        ∑ j ∈ S, V j a * (jetK Act.σ Act.h Act.k_star (z j) * C j b) := by
      rw [Matrix.mul_assoc]
      simp only [waveletDual, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hSC]
      refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hj]).symm.trans ?_
      exact Finset.sum_congr rfl fun j hj => by
        simp only [hj, ↓reduceIte]
        ring
    have hW : ∑ j ∈ S, (jetK Act.σ Act.h Act.k_star (z j) * C j b) ^ 2 ≤ (S.card : ℝ) * B ^ 2 := by
      refine (Finset.sum_le_sum (g := fun _ => B ^ 2) fun j hj => ?_).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
      have habs : |jetK Act.σ Act.h Act.k_star (z j) * C j b| ≤ B := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hC j b) (abs_nonneg _)).trans ((mul_one _).trans_le (hB j hj))
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) habs 2)
    rw [hEq]
    exact ((Finset.sum_mul_sq_le_sq_mul_sq S (fun j => V j a)
        (fun j => jetK Act.σ Act.h Act.k_star (z j) * C j b)).trans
      (mul_le_mul (Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg (V j a)) hW
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans_eq (by ring)
  unfold frobSq
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hEntry a b).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

/-- **limit-purged Pure-`(M2)` Planted-Row-Immune Wavelet Tail Outlier Pairing & Determinant Discharge**. -/
theorem wavelet_tail_outlier_pairing_discharge (Act : OrderKJetMotherWavelet) {m r : ℕ}
    (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) {Z0 E_l2 : ℝ}
    (hZ0 : 0 < Z0) (hZ_tail : Act.Z_tail ≤ Z0)
    (hC : ∀ j : Fin m, ∀ b : Fin r, |C j b| ≤ 1) (hE : ∑ j : Fin m, (z j) ^ 2 ≤ E_l2) :
    let S := tailOutliers z Z0
    let F_tilde := pairing (waveletDual Act V z) C
    let F_out := waveletOutlierPairing Act V C z S
    (S.card : ℝ) ≤ E_l2 / Z0 ^ 2 ∧
      frobSq F_out ≤ (r : ℝ) * (S.card : ℝ) * (Act.φ_tail Z0) ^ 2 * frobSq V ∧
      frobSq F_out ≤ ((r : ℝ) * E_l2 / Z0 ^ 2) * (Act.φ_tail Z0) ^ 2 * frobSq V ∧
      (∀ {θ_out μ_F : ℝ}, 0 ≤ θ_out → θ_out ≤ 1 →
        (r : ℝ) * (S.card : ℝ) * (Act.φ_tail Z0) ^ 2 * frobSq V ≤ θ_out ^ 2 * μ_F ^ 2 →
        (∀ u : Fin r → ℝ, μ_F ^ 2 * ∑ i : Fin r, (u i) ^ 2 ≤ ∑ i : Fin r, (F_tilde.mulVec u i) ^ 2) →
        (∀ u : Fin r → ℝ, ∑ i : Fin r, (F_out.mulVec u i) ^ 2 ≤ θ_out ^ 2 * ∑ i : Fin r, (F_tilde.mulVec u i) ^ 2) ∧
          (1 - θ_out) ^ r * |F_tilde.det| ≤ |(F_tilde - F_out).det|) := by
  intro S F_tilde F_out
  have hCard : (S.card : ℝ) ≤ E_l2 / Z0 ^ 2 := (le_div_iff₀ (sq_pos_of_pos hZ0)).mpr <|
    (show (S.card : ℝ) * Z0 ^ 2 = ∑ _j ∈ S, Z0 ^ 2 by simp [Finset.sum_const, nsmul_eq_mul]).le.trans
      (((Finset.sum_le_sum fun j hj => (pow_le_pow_left₀ hZ0.le (Finset.mem_filter.mp hj).2 2).trans_eq
        (sq_abs (z j))).trans (Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg (z j))).trans hE)
  have hFS : frobSq F_out ≤ (r : ℝ) * (S.card : ℝ) * (Act.φ_tail Z0) ^ 2 * frobSq V :=
    frobSq_wavelet_sub_pairing_le Act V C z S (Act.φ_tail Z0)
      (fun j hj => (Act.htail_localized (z j) (hZ_tail.trans (Finset.mem_filter.mp hj).2)).trans
        (Act.hφ_anti hZ_tail (Finset.mem_filter.mp hj).2)) hC
  have hFE : frobSq F_out ≤ ((r : ℝ) * E_l2 / Z0 ^ 2) * (Act.φ_tail Z0) ^ 2 * frobSq V := by
    refine hFS.trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [mul_div_assoc (r : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCard (Nat.cast_nonneg r)) (sq_nonneg _)
  refine ⟨hCard, hFS, hFE, fun {θ_out μ_F} hθ0 hθ1 hcap hfl => ?_⟩
  have hOut : ∀ u : Fin r → ℝ,
      ∑ i, (F_out.mulVec u i) ^ 2 ≤ θ_out ^ 2 * ∑ i, (F_tilde.mulVec u i) ^ 2 :=
    fun u => (mulVec_sq_sum_le_frobSq F_out u).trans <|
      ((mul_le_mul_of_nonneg_right (hFS.trans hcap)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (by ring)).trans <|
      mul_le_mul_of_nonneg_left (hfl u) (sq_nonneg θ_out)
  exact ⟨hOut, outlier_det_lower F_tilde F_out hθ0 hθ1 hOut⟩

/-! ## Section 2 — Converse Witness: Non-Wavelet `C¹` Shifted `ReLU²` Tail Monopoly -/
def maliciousTailAct (Z0 z : ℝ) : ℝ := (max 0 (z - Z0)) ^ 2
def maliciousTailSlope (Z0 z : ℝ) : ℝ := 2 * max 0 (z - Z0)
def slopeDual {m r : ℕ} (slope : ℝ → ℝ) (V : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun j a => slope (z j) * V j a

/-- **limit-purged Malicious Non-Wavelet Tail Monopoly Witness (Necessity of Wavelet Decay)**. -/
theorem malicious_nonwavelet_tail_monopoly_witness :
    (∀ {Z0 B : ℝ}, 0 ≤ B →
      maliciousTailSlope Z0 (Z0 + B) * maliciousTailAct Z0 (Z0 + B) = 2 * B ^ 3) ∧
    (∀ {m r : ℕ} {Z0 : ℝ}, 0 ≤ Z0 → ∀ (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ),
      let V_mal := slopeDual (maliciousTailSlope Z0) V z
      pairing V_mal C - V_malᵀ * subsetProj (tailOutliers z Z0) * C = 0) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∀ {Z0 : ℝ}, 0 < Z0 → ∃ (z : Fin (r + 1) → ℝ) (V C : Matrix (Fin (r + 1)) (Fin r) ℝ),
        (∀ j : Fin (r + 1), ∀ b : Fin r, |C j b| ≤ 1) ∧
        (0 : Fin (r + 1)) ∉ tailOutliers z Z0 ∧ (∀ a : Fin r, V 0 a = 1) ∧
        let V_mal := slopeDual (maliciousTailSlope Z0) V z
        let F_mal := pairing V_mal C
        let F_mal_out := V_malᵀ * subsetProj (tailOutliers z Z0) * C
        |F_mal.det| = (2 : ℝ) ^ r ∧ |(F_mal - F_mal_out).det| = 0 ∧
          ∀ {θ_out : ℝ}, θ_out < 1 → |(F_mal - F_mal_out).det| < (1 - θ_out) ^ r * |F_mal.det|) := by
  have hGrow : ∀ {Z0 B : ℝ}, 0 ≤ B → maliciousTailSlope Z0 (Z0 + B) * maliciousTailAct Z0 (Z0 + B) = 2 * B ^ 3 := by
    intro Z0 B hB
    simp only [maliciousTailSlope, maliciousTailAct, add_sub_cancel_left, max_eq_right hB]
    ring
  have hMon : ∀ {m r : ℕ} {Z0 : ℝ}, 0 ≤ Z0 → ∀ (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ),
      let V_mal := slopeDual (maliciousTailSlope Z0) V z
      pairing V_mal C - V_malᵀ * subsetProj (tailOutliers z Z0) * C = 0 := by
    intro m r Z0 _ V C z
    ext a b
    have hSC : ∀ j : Fin m, (subsetProj (tailOutliers z Z0) * C) j b = if Z0 ≤ |z j| then C j b else 0 :=
      fun j => by simp [subsetProj, tailOutliers, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Matrix.mul_assoc]
    simp only [pairing, slopeDual, Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, hSC, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : Z0 ≤ |z j|
    · simp [hj]
    · have hz0 : max (0 : ℝ) (z j - Z0) = 0 := max_eq_left (by linarith [(le_abs_self (z j)).trans (le_of_not_ge hj)])
      simp [hj, maliciousTailSlope, hz0]
  refine ⟨hGrow, hMon, fun {r} hr {Z0} hZ0 => ?_⟩
  let z : Fin (r + 1) → ℝ := Fin.cases 0 (fun _ => Z0 + 1)
  let V : Matrix (Fin (r + 1)) (Fin r) ℝ := Matrix.of fun j a => Fin.cases 1 (fun i => if i = a then 1 else 0) j
  let C : Matrix (Fin (r + 1)) (Fin r) ℝ :=
    Matrix.of fun j b =>
      Fin.cases (maliciousTailAct Z0 0) (fun i => if i = b then maliciousTailAct Z0 (Z0 + 1) else 0) j
  have hA0 : maliciousTailAct Z0 0 = 0 := by
    rw [maliciousTailAct, max_eq_left (by linarith : (0 : ℝ) - Z0 ≤ 0), zero_pow (by decide)]
  have hS0 : maliciousTailSlope Z0 0 = 0 := by
    rw [maliciousTailSlope, max_eq_left (by linarith : (0 : ℝ) - Z0 ≤ 0), mul_zero]
  have hA1 : maliciousTailAct Z0 (Z0 + 1) = 1 := by simp [maliciousTailAct]
  have hS1 : maliciousTailSlope Z0 (Z0 + 1) = 2 := by simp [maliciousTailSlope]
  have hCle : ∀ j : Fin (r + 1), ∀ b : Fin r, |C j b| ≤ 1 := fun j b => Fin.cases (by simp [C, hA0]) (fun i => by
    dsimp [C]
    rw [hA1]
    by_cases hib : i = b
    · simp [hib]
    · simp [hib]) j
  have hDiag : pairing (slopeDual (maliciousTailSlope Z0) V z) C = Matrix.diagonal (fun _ : Fin r => (2 : ℝ)) := by
    ext a b
    simp [pairing, slopeDual, V, C, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ,
      z, hS0, hS1, hA1, eq_comm]
  have hDet : |(pairing (slopeDual (maliciousTailSlope Z0) V z) C).det| = (2 : ℝ) ^ r := by
    rw [hDiag, Matrix.det_diagonal]
    simp [abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) r)]
  have hZero : |(pairing (slopeDual (maliciousTailSlope Z0) V z) C -
      (slopeDual (maliciousTailSlope Z0) V z)ᵀ * subsetProj (tailOutliers z Z0) * C).det| = 0 := by
    rw [hMon hZ0.le V C z, ← Matrix.diagonal_zero, Matrix.det_diagonal]
    simp [Nat.ne_of_gt hr]
  exact ⟨z, V, C, hCle, by simp [tailOutliers, z, not_le.mpr hZ0], fun _ => rfl, hDet, hZero,
    fun {θ_out} hθ => hZero.trans_lt (hDet.symm ▸ mul_pos (pow_pos (by linarith) r) (pow_pos (by norm_num) r))⟩

/-! ## Section 3 — Borel-Shear-Invariant Determinant Growth & Shear-Free Wavelet Closure -/
private lemma lower_triangular_det_eq_prod {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (hA_tri : ∀ i j : Fin r, i < j → A i j = 0) : A.det = ∏ i : Fin r, A i i :=
  (Matrix.det_transpose A).symm.trans
    (Matrix.det_of_isUpperTriangular (fun i j hij => hA_tri j i hij : (Aᵀ).IsUpperTriangular))

/-- **Unit Lower-Triangular Borel Shear Determinant Invariance (limit-purged)**. -/
theorem borel_lower_shear_det_one {r : ℕ} (L G : Matrix (Fin r) (Fin r) ℝ)
    (hL_tri : ∀ i j : Fin r, i < j → L i j = 0) (hL_diag : ∀ i : Fin r, L i i = 1) :
    L.det = 1 ∧ (L * G * Lᵀ).det = G.det := by
  have hdet : L.det = 1 := by simpa [hL_diag] using lower_triangular_det_eq_prod L hL_tri
  exact ⟨hdet, by simp [Matrix.det_mul, Matrix.det_transpose, hdet]⟩

/-- **Borel-Shear-Invariant Gram Determinant Growth (limit-purged)**. -/
theorem borel_shear_invariant_gram_det_growth {r : ℕ} (A G : Matrix (Fin r) (Fin r) ℝ) (α : Fin r → ℝ)
    (hA_tri : ∀ i j : Fin r, i < j → A i j = 0) (hα_nn : ∀ i : Fin r, 0 ≤ 1 + α i)
    (hA_diag : ∀ i : Fin r, 1 + α i ≤ A i i) (hG_nn : 0 ≤ G.det) :
    A.det = ∏ i : Fin r, A i i ∧
      (A * G * Aᵀ).det = (∏ i : Fin r, (A i i) ^ 2) * G.det ∧
      (∏ i : Fin r, (1 + α i) ^ 2) * G.det ≤ (A * G * Aᵀ).det := by
  have hAdet : A.det = ∏ i : Fin r, A i i := lower_triangular_det_eq_prod A hA_tri
  have hEq : (A * G * Aᵀ).det = (∏ i : Fin r, (A i i) ^ 2) * G.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hAdet,
      show (∏ i : Fin r, A i i) * G.det * (∏ i : Fin r, A i i) =
        ((∏ i : Fin r, A i i) ^ 2) * G.det by ring,
      ← Finset.prod_pow]
  have hProd : ∏ i : Fin r, (1 + α i) ^ 2 ≤ ∏ i : Fin r, (A i i) ^ 2 :=
    Finset.prod_le_prod₀ (fun i _ => sq_nonneg (1 + α i)) (fun i _ => pow_le_pow_left₀ (hα_nn i) (hA_diag i) 2)
  exact ⟨hAdet, hEq, hEq ▸ mul_le_mul_of_nonneg_right hProd hG_nn⟩

def ratchetDropSum (K : ℕ) (c_step κ_read ε_goal : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, c_step * (1 + κ_read) ^ k * (1 - Real.exp (-ε_goal)) ^ 2

end
end Paper.Library.CoherentFitting.PillarNecessity.WaveletAbsorbedRatchetClosure
