module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicLaplacian.Uncertainty.ActivationFiniteDiffBounds
public import Paper.Library.HarmonicLaplacian.Uncertainty.TensionSplitBounds

/-!
# `Paper.Chapters.Ch08_Uncertainty.LipschitzSmoothUncertainty`

Chapter 8 (`\label{thm:3-1}`, `\label{thm:3-2}`, and `\label{rem:ch3-tube-necessity}`):
Universal Lipschitz Tension–Split Uncertainty Principle, All-Scale Two-Channel Mother-Wavelet
Excess-Tension Uncertainty Law, Antipodal Pure Second-Difference Variant, and Zero-2nd-Difference
Sharp `1 / 4` Floor (dipole saturation witnesses live in `DipoleUncertaintyWitness`).
-/

namespace Paper.Chapters.Ch08_Uncertainty.LipschitzSmoothUncertainty

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicLaplacian.Uncertainty.ActivationFiniteDiffBounds
open Paper.Library.HarmonicLaplacian.Uncertainty.TensionSplitBounds
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Weighted `L²(p)` Minkowski triangle inequality via `Finset.sum_mul_sq_le_sq_mul_sq`. -/
private lemma weighted_l2_add_le {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i)
    (f g : Fin N → ℝ) :
    Real.sqrt (∑ i : Fin N, p i * (f i + g i) ^ 2) ≤
      Real.sqrt (∑ i : Fin N, p i * (f i) ^ 2) + Real.sqrt (∑ i : Fin N, p i * (g i) ^ 2) := by
  set Sf := ∑ i, p i * (f i) ^ 2
  set Sg := ∑ i, p i * (g i) ^ 2
  have hSf : 0 ≤ Sf := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hSg : 0 ≤ Sg := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (p i) * f i) (fun i => Real.sqrt (p i) * g i)
  have hm : ∀ i, (Real.sqrt (p i) * f i) * (Real.sqrt (p i) * g i) = p i * f i * g i :=
    fun i => by rw [mul_mul_mul_comm, Real.mul_self_sqrt (hp i), ← mul_assoc]
  have hsqf : ∀ i, (Real.sqrt (p i) * f i) ^ 2 = p i * (f i) ^ 2 :=
    fun i => by rw [mul_pow, Real.sq_sqrt (hp i)]
  have hsqg : ∀ i, (Real.sqrt (p i) * g i) ^ 2 = p i * (g i) ^ 2 :=
    fun i => by rw [mul_pow, Real.sq_sqrt (hp i)]
  simp_rw [hm, hsqf, hsqg] at hcs
  have hcross : ∑ i, p i * f i * g i ≤ Real.sqrt Sf * Real.sqrt Sg := by
    have hsq_prod : (Real.sqrt Sf * Real.sqrt Sg) ^ 2 = Sf * Sg := by
      rw [mul_pow, Real.sq_sqrt hSf, Real.sq_sqrt hSg]
    by_contra hnot
    have hgt := lt_of_not_ge hnot
    have hnn := mul_nonneg (Real.sqrt_nonneg Sf) (Real.sqrt_nonneg Sg)
    nlinarith [mul_pos (sub_pos.mpr hgt)
      (by linarith : 0 < ∑ i, p i * f i * g i + Real.sqrt Sf * Real.sqrt Sg)]
  have hexp : ∑ i, p i * (f i + g i) ^ 2 = Sf + Sg + 2 * ∑ i, p i * f i * g i := by
    simp_rw [show ∀ i, p i * (f i + g i) ^ 2 =
        (p i * (f i) ^ 2 + p i * (g i) ^ 2) + 2 * (p i * f i * g i) from fun i => by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hsr : (Real.sqrt Sf + Real.sqrt Sg) ^ 2 = Sf + Sg + 2 * (Real.sqrt Sf * Real.sqrt Sg) := by
    nlinarith [Real.sq_sqrt hSf, Real.sq_sqrt hSg]
  exact (Real.sqrt_le_sqrt (by linarith)).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private lemma weighted_l2_half_separation {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i)
    (Y f g : Fin N → ℝ) {η_high : ℝ} (hη : 0 ≤ η_high)
    (h_sep : η_high ^ 2 ≤ ∑ i, p i * (Y i - g i) ^ 2)
    (h_fit : ∑ i, p i * (f i - Y i) ^ 2 ≤ (η_high / 2) ^ 2) :
    η_high / 2 ≤ Real.sqrt (∑ i, p i * (f i - g i) ^ 2) := by
  have htri := weighted_l2_add_le hp (fun i => Y i - f i) (fun i => f i - g i)
  simp_rw [show ∀ i, (Y i - f i) + (f i - g i) = Y i - g i from fun i => by ring,
    show ∀ i, (Y i - f i) ^ 2 = (f i - Y i) ^ 2 from fun i => by ring] at htri
  have hlow : η_high ≤ Real.sqrt (∑ i, p i * (Y i - g i) ^ 2) :=
    (Real.sqrt_sq hη).symm.trans_le (Real.sqrt_le_sqrt h_sep)
  have hhigh : Real.sqrt (∑ i, p i * (f i - Y i) ^ 2) ≤ η_high / 2 :=
    (Real.sqrt_le_sqrt h_fit).trans_eq (Real.sqrt_sq (by linarith))
  linarith

private lemma avg_sq_le_of_pt {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i)
    (hp_sum : ∑ i : Fin N, p i = 1) (g : Fin N → ℝ) (B : ℝ)
    (hpt : ∀ i : Fin N, (g i) ^ 2 ≤ B) : ∑ i : Fin N, p i * (g i) ^ 2 ≤ B :=
  calc ∑ i : Fin N, p i * (g i) ^ 2
      ≤ ∑ i : Fin N, p i * B := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hp i)
    _ = B := by rw [← Finset.sum_mul, hp_sum, one_mul]

private lemma excess_pos_of_prod_pos {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℝ} (ha : IsCCAlloc a)
    {S : ℝ} (hprod : 0 < (ccTension a - 1 / (k : ℝ)) * S) : 1 / (k : ℝ) < ccTension a := by
  have hex_nn : 0 ≤ ccTension a - 1 / (k : ℝ) := by
    rw [ccTension_excess_identity hk ha]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  by_contra hnot
  rw [le_antisymm (by linarith [le_of_not_gt hnot]) hex_nn, zero_mul] at hprod
  exact lt_irrefl 0 hprod

/-- **Theorem 3.1 (Universal `ReLU` & `tanh` All-Regime Tension `×` Split Uncertainty Principle)**:
Pointwise and weighted-`L²(p)` tension–split bounds; separation `η_high` and fit `η_high / 2` force
`0 < ∑ j, ‖w j - w_bar‖²` and `η_high² / (4 L_σ² v_out² R_sq) ≤ τ_k(a) ∑ j, ‖w j - w_bar‖²`. -/
theorem universal_lipschitz_tension_split_uncertainty
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {k N : ℕ} (hk : 1 ≤ k)
    {σ : ℝ → ℝ} {L_σ : ℝ} (hL : 0 < L_σ) (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    {v_out : ℝ} (hv : v_out ≠ 0) {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X)
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (x : Fin N → X)
    {R_sq : ℝ} (hR_sq : 0 < R_sq) (h_moment : ∑ i : Fin N, p i * ‖x i‖ ^ 2 ≤ R_sq)
    (Y : Fin N → ℝ) {η_high : ℝ} (hη : 0 < η_high)
    (h_sep : η_high ^ 2 ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2)
    (h_fit : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤ (η_high / 2) ^ 2) :
    (∑ j : Fin k, (w j - blockCentroid w) = 0 ∧
      ∀ z : X, (expansionBlock σ v_out a w z - coarsePredictor σ v_out w z) ^ 2 ≤
          L_σ ^ 2 * v_out ^ 2 * ‖z‖ ^ 2 * ccTension a * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i)) ^ 2 ≤
      L_σ ^ 2 * v_out ^ 2 * R_sq * ccTension a * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (0 < ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 ∧
      η_high ^ 2 / (4 * L_σ ^ 2 * v_out ^ 2 * R_sq) ≤
        ccTension a * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) := by
  have h1 := pointwise_lipschitz_tension_split_bound hL.le hLip v_out ha w
  have h2 := weighted_l2_lipschitz_tension_split_bound hL.le hLip v_out ha w hp x h_moment
  have hq := weighted_l2_quarter_separation hp Y (fun i => expansionBlock σ v_out a w (x i))
    (fun i => coarsePredictor σ v_out w (x i)) h_sep h_fit
  have hden : 0 < 4 * L_σ ^ 2 * v_out ^ 2 * R_sq :=
    mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero hv)) hR_sq
  have h3 : η_high ^ 2 / (4 * L_σ ^ 2 * v_out ^ 2 * R_sq) ≤
      ccTension a * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := (div_le_iff₀ hden).mpr (by linarith)
  have hprod_pos := lt_of_lt_of_le (div_pos (sq_pos_of_pos hη) hden) h3
  have hsplit_pos : 0 < ∑ j, ‖w j - blockCentroid w‖ ^ 2 := by
    by_contra hnot
    have hz : ∑ j, ‖w j - blockCentroid w‖ ^ 2 = 0 :=
      le_antisymm (le_of_not_gt hnot) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    rw [hz, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
  exact ⟨⟨sum_sub_blockCentroid_eq_zero hk w, h1⟩, h2, ⟨hsplit_pos, h3⟩⟩

/-! ## 4. Theorem 3.2 — All-Scale Two-Channel Mother-Wavelet Uncertainty Law -/

private lemma excess_tension_heisenberg_of_sym_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {k N : ℕ} (hk : 1 ≤ k)
    {σ : ℝ → ℝ} {L_σ κ : ℝ} (hL : 0 < L_σ) (hκ : 0 ≤ κ)
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    {v_out : ℝ} (hv : v_out ≠ 0) {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X)
    (h1 : ∀ z : X, |(v_out / (k : ℝ)) * ∑ j : Fin k, (σ (inner ℝ (w j) z) - σ (inner ℝ (blockCentroid w) z))| ≤
        (|v_out| * κ / (2 * (k : ℝ))) * ‖z‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2))
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (hp_sum : ∑ i : Fin N, p i = 1)
    (x : Fin N → X) {R : ℝ} (hR : 0 < R) (hx : ∀ i : Fin N, ‖x i‖ ≤ R)
    (Y : Fin N → ℝ) {η_high : ℝ} (hη : 0 < η_high)
    (h_sep : η_high ^ 2 ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2)
    (h_fit : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤ (η_high / 2) ^ 2) :
    (η_high / 2 ≤ L_σ * |v_out| * R *
        Real.sqrt ((ccTension a - 1 / (k : ℝ)) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) +
      (|v_out| * κ * R ^ 2 / (2 * (k : ℝ))) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (η_high ^ 2 / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
      max ((ccTension a - 1 / (k : ℝ)) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2))
        ((κ ^ 2 * R ^ 2 / (4 * (k : ℝ) ^ 2 * L_σ ^ 2)) *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) ^ 2)) ∧
    ((|v_out| * κ * R ^ 2 / (2 * (k : ℝ))) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) ≤ η_high / 4 →
      1 / (k : ℝ) < ccTension a ∧ η_high ^ 2 / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
        (ccTension a - 1 / (k : ℝ)) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  set S := ∑ j, ‖w j - blockCentroid w‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have he : 0 ≤ ccTension a - 1 / (k : ℝ) := by
    rw [ccTension_excess_identity hk ha]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  set u := fun i => v_out * ∑ j, (a j - 1 / (k : ℝ)) *
      (σ (inner ℝ (w j) (x i)) - σ (inner ℝ (blockCentroid w) (x i)))
  set s := fun i => (v_out / (k : ℝ)) * ∑ j,
      (σ (inner ℝ (w j) (x i)) - σ (inner ℝ (blockCentroid w) (x i)))
  set A := L_σ * |v_out| * R * Real.sqrt ((ccTension a - 1 / (k : ℝ)) * S)
  set B := (|v_out| * κ * R ^ 2 / (2 * (k : ℝ))) * S
  have hA_sq : A ^ 2 = L_σ ^ 2 * v_out ^ 2 * R ^ 2 * ((ccTension a - 1 / (k : ℝ)) * S) := by
    dsimp [A]; rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg he hS_nn)]
  have hsep : η_high / 2 ≤ Real.sqrt (∑ i, p i * (u i + s i) ^ 2) := by
    have h := weighted_l2_half_separation hp Y (fun i => expansionBlock σ v_out a w (x i))
      (fun i => coarsePredictor σ v_out w (x i)) hη.le h_sep h_fit
    simp_rw [expansionBlock_sub_coarse_excess_decomp hk σ v_out ha w] at h; exact h
  have hmink := weighted_l2_add_le hp u s
  have hu_norm : Real.sqrt (∑ i, p i * (u i) ^ 2) ≤ A :=
    (Real.sqrt_le_sqrt <| avg_sq_le_of_pt hp hp_sum u (A ^ 2) fun i => by
      have h1u := mul_le_mul_of_nonneg_left
        (asymmetric_excess_tension_split_bound hk hL.le hLip ha w (x i)) (sq_nonneg v_out)
      have h2u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx i) 2)
        (mul_nonneg (mul_nonneg (sq_nonneg v_out) (sq_nonneg L_σ)) (mul_nonneg he hS_nn))
      dsimp [u]
      rw [mul_pow, hA_sq]
      exact (h1u.trans_eq (by dsimp [S]; ring)).trans (h2u.trans_eq (by dsimp [S]; ring))
    ).trans_eq (Real.sqrt_sq (by positivity))
  have hs_norm : Real.sqrt (∑ i, p i * (s i) ^ 2) ≤ B :=
    (Real.sqrt_le_sqrt <| avg_sq_le_of_pt hp hp_sum s (B ^ 2) fun i => by
      have hxi_sq : ‖x i‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
      have hs_1 : |s i| ≤ (|v_out| * κ / (2 * (k : ℝ))) * (‖x i‖ ^ 2 * S) :=
        (h1 (x i)).trans_eq (by ring)
      have hs_abs : |s i| ≤ B := (hs_1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hxi_sq hS_nn) (by positivity))).trans_eq (by dsimp [B]; ring)
      exact (sq_abs (s i)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hs_abs 2)).trans_eq
      (Real.sqrt_sq (by positivity))
  have hden16 : 0 < 16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2 :=
    mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero hv)) (sq_pos_of_pos hR)
  have h16_of_A : η_high / 4 ≤ A →
      η_high ^ 2 / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤ (ccTension a - 1 / (k : ℝ)) * S := by
    intro hA_ge
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ η_high / 4) hA_ge 2
    rw [hA_sq] at hsq; rw [div_le_iff₀ hden16]; linarith
  refine ⟨by linarith, ?_, fun hB_le => ?_⟩
  · by_cases hA_ge : η_high / 4 ≤ A
    · exact le_trans (h16_of_A hA_ge) (le_max_left _ _)
    · have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ η_high / 4) (by linarith : η_high / 4 ≤ B) 2
      have hB_eq : B ^ 2 = L_σ ^ 2 * v_out ^ 2 * R ^ 2 *
          ((κ ^ 2 * R ^ 2 / (4 * (k : ℝ) ^ 2 * L_σ ^ 2)) * S ^ 2) := by
        dsimp [B]; simp only [mul_pow, div_pow, sq_abs]; field_simp [hL.ne', hk_pos.ne']; ring
      exact le_trans ((div_le_iff₀ hden16).mpr (by rw [hB_eq] at hsq; linarith)) (le_max_right _ _)
  · have h16 := h16_of_A (by linarith)
    exact ⟨excess_pos_of_prod_pos hk ha (lt_of_lt_of_le (div_pos (sq_pos_of_pos hη) hden16) h16), h16⟩

/-- **Theorem 3.2 (All-Scale Two-Channel Mother-Wavelet Excess-Tension Uncertainty Law)**:
Two-channel bound for any `L_σ`-Lipschitz `σ` with 1st-jet carrier `d_σ` and quadratic remainder
`L_σ'` (valid for `Real.tanh` with `L_σ = 1`, `d_σ = tanhSlope`, `L_σ' = 2`), at every split scale. -/
theorem smooth_excess_tension_heisenberg_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {k N : ℕ} (hk : 1 ≤ k)
    {σ d_σ : ℝ → ℝ} {L_σ L_σ' : ℝ} (hL : 0 < L_σ) (hL' : 0 ≤ L_σ')
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    (hQuad : ∀ z h : ℝ, |σ (z + h) - σ z - d_σ z * h| ≤ (1 / 2) * L_σ' * h ^ 2)
    {v_out : ℝ} (hv : v_out ≠ 0) {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X)
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (hp_sum : ∑ i : Fin N, p i = 1)
    (x : Fin N → X) {R : ℝ} (hR : 0 < R) (hx : ∀ i : Fin N, ‖x i‖ ≤ R)
    (Y : Fin N → ℝ) {η_high : ℝ} (hη : 0 < η_high)
    (h_sep : η_high ^ 2 ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2)
    (h_fit : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤ (η_high / 2) ^ 2) :
    (∀ z : X, |(v_out / (k : ℝ)) * ∑ j : Fin k, (σ (inner ℝ (w j) z) - σ (inner ℝ (blockCentroid w) z))| ≤
        (|v_out| * L_σ' / (2 * (k : ℝ))) * ‖z‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (∀ z : X, (∑ j : Fin k, (a j - 1 / (k : ℝ)) *
          (σ (inner ℝ (w j) z) - σ (inner ℝ (blockCentroid w) z))) ^ 2 ≤
        (ccTension a - 1 / (k : ℝ)) * L_σ ^ 2 * ‖z‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (η_high / 2 ≤ L_σ * |v_out| * R *
        Real.sqrt ((ccTension a - 1 / (k : ℝ)) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) +
      (|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (η_high ^ 2 / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
      max ((ccTension a - 1 / (k : ℝ)) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2))
        (((L_σ') ^ 2 * R ^ 2 / (4 * (k : ℝ) ^ 2 * L_σ ^ 2)) *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) ^ 2)) ∧
    ((|v_out| * L_σ' * R ^ 2 / (2 * (k : ℝ))) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) ≤ η_high / 4 →
      1 / (k : ℝ) < ccTension a ∧ η_high ^ 2 / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
        (ccTension a - 1 / (k : ℝ)) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) := by
  have hsym := smooth_symmetric_centroid_shift_bound hk hL' hQuad v_out w
  have hb := excess_tension_heisenberg_of_sym_bound hk hL hL' hLip hv ha w hsym
    hp hp_sum x hR hx Y hη h_sep h_fit
  exact ⟨hsym, asymmetric_excess_tension_split_bound hk hL.le hLip ha w, hb.1, hb.2.1, hb.2.2⟩

private lemma antipodal_symmetric_centroid_shift_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (hk : 1 ≤ k) {σ : ℝ → ℝ} {κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂)
    (hDiff2 : ∀ z₀ δ : ℝ, |σ (z₀ + δ) - 2 * σ z₀ + σ (z₀ - δ)| ≤ κ₂ * δ ^ 2)
    (v_out : ℝ) (w : Fin k → X) (pair : Fin k ≃ Fin k)
    (hpair_inv : ∀ j : Fin k, pair (pair j) = j)
    (hanti : ∀ j : Fin k, w (pair j) - blockCentroid w = -(w j - blockCentroid w)) (x : X) :
    |(v_out / (k : ℝ)) * ∑ j : Fin k,
        (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x))| ≤
      (|v_out| * κ₂ / (2 * (k : ℝ))) * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  set w_bar : X := blockCentroid w
  set z₀ : ℝ := inner ℝ w_bar x
  set δ : Fin k → ℝ := fun j => inner ℝ (w j - w_bar) x
  have hw_inner : ∀ j : Fin k, inner ℝ (w j) x = z₀ + δ j := fun j => by
    dsimp [z₀, δ]; rw [← inner_add_left, add_sub_cancel]
  have hpair_inner : ∀ j : Fin k, inner ℝ (w (pair j)) x = z₀ - δ j := fun j => by
    rw [hw_inner (pair j)]; dsimp [δ]
    rw [show w (pair j) - w_bar = -(w j - w_bar) from hanti j, inner_neg_left]; ring
  have hsymm : ∀ j : Fin k, pair.symm j = pair j := fun j =>
    pair.symm_apply_eq.mpr (hpair_inv j).symm
  have hdouble : 2 * ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ z₀) =
      ∑ j : Fin k, (σ (z₀ + δ j) - 2 * σ z₀ + σ (z₀ - δ j)) := by
    have hsp : ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ z₀) = ∑ j : Fin k, (σ (z₀ + δ j) - σ z₀) :=
      Finset.sum_congr rfl fun j _ => by rw [hw_inner j]
    have hsn : ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ z₀) = ∑ j : Fin k, (σ (z₀ - δ j) - σ z₀) := by
      rw [← Equiv.sum_comp pair.symm (fun j => σ (inner ℝ (w j) x) - σ z₀)]
      exact Finset.sum_congr rfl fun j _ => by rw [hsymm j, hpair_inner j]
    rw [show 2 * ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ z₀) =
        (∑ j : Fin k, (σ (z₀ + δ j) - σ z₀)) + (∑ j : Fin k, (σ (z₀ - δ j) - σ z₀)) by
          linarith [hsp, hsn], ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2abs : 2 * |∑ j : Fin k, (σ (inner ℝ (w j) x) - σ z₀)| ≤
      κ₂ * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - w_bar‖ ^ 2) := calc
    2 * |∑ j : Fin k, (σ (inner ℝ (w j) x) - σ z₀)|
        = |∑ j : Fin k, (σ (z₀ + δ j) - 2 * σ z₀ + σ (z₀ - δ j))| := by
          rw [← hdouble, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ ∑ j : Fin k, |σ (z₀ + δ j) - 2 * σ z₀ + σ (z₀ - δ j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, (κ₂ * ‖x‖ ^ 2 * ‖w j - w_bar‖ ^ 2) := Finset.sum_le_sum fun j _ => by
        have hcs : (δ j) ^ 2 ≤ (‖w j - w_bar‖ * ‖x‖) ^ 2 := by
          dsimp [δ]; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        linarith [hDiff2 z₀ (δ j), mul_le_mul_of_nonneg_left hcs hκ₂,
          show κ₂ * (‖w j - w_bar‖ * ‖x‖) ^ 2 = κ₂ * ‖x‖ ^ 2 * ‖w j - w_bar‖ ^ 2 by ring]
    _ = κ₂ * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - w_bar‖ ^ 2) := by rw [← Finset.mul_sum]
  rw [abs_mul, abs_div, abs_of_pos hk_pos]
  exact (mul_le_mul_of_nonneg_left (by linarith : |∑ j, (σ (inner ℝ (w j) x) - σ z₀)| ≤
      (κ₂ / 2) * ‖x‖ ^ 2 * ∑ j, ‖w j - w_bar‖ ^ 2) (by positivity)).trans_eq
    (by field_simp [hk_pos.ne'])

/-- **Antipodal Pure Second-Difference Excess-Tension Uncertainty Law**:
Replaces `d_σ`/`hQuad` with an antipodal involution `pair : Fin k ≃ Fin k` and centered
2nd-difference bound `|σ (z₀ + δ) - 2 σ z₀ + σ (z₀ - δ)| ≤ κ₂ * δ²` (`Real.tanh`: `κ₂ = 2`),
including the equal-share (`Δτ_k = 0`) macroscopic split floor. -/
theorem antipodal_second_diff_excess_tension_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k N : ℕ} (hk : 1 ≤ k) {σ : ℝ → ℝ} {L_σ κ₂ : ℝ} (hL : 0 < L_σ) (hκ₂ : 0 ≤ κ₂)
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    (hDiff2 : ∀ z₀ δ : ℝ, |σ (z₀ + δ) - 2 * σ z₀ + σ (z₀ - δ)| ≤ κ₂ * δ ^ 2)
    {v_out : ℝ} (hv : v_out ≠ 0) {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X)
    (pair : Fin k ≃ Fin k) (hpair_inv : ∀ j : Fin k, pair (pair j) = j)
    (hanti : ∀ j : Fin k, w (pair j) - blockCentroid w = -(w j - blockCentroid w))
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (hp_sum : ∑ i : Fin N, p i = 1)
    (x : Fin N → X) {R : ℝ} (hR : 0 < R) (hx : ∀ i : Fin N, ‖x i‖ ≤ R)
    (Y : Fin N → ℝ) {η_high : ℝ} (hη : 0 < η_high)
    (h_sep : η_high ^ 2 ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2)
    (h_fit : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤ (η_high / 2) ^ 2) :
    (∀ z : X, |(v_out / (k : ℝ)) * ∑ j : Fin k, (σ (inner ℝ (w j) z) - σ (inner ℝ (blockCentroid w) z))| ≤
        (|v_out| * κ₂ / (2 * (k : ℝ))) * ‖z‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (∀ z : X, (∑ j : Fin k, (a j - 1 / (k : ℝ)) *
          (σ (inner ℝ (w j) z) - σ (inner ℝ (blockCentroid w) z))) ^ 2 ≤
        (ccTension a - 1 / (k : ℝ)) * L_σ ^ 2 * ‖z‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (η_high / 2 ≤ L_σ * |v_out| * R *
        Real.sqrt ((ccTension a - 1 / (k : ℝ)) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) +
      (|v_out| * κ₂ * R ^ 2 / (2 * (k : ℝ))) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (η_high ^ 2 / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
      max ((ccTension a - 1 / (k : ℝ)) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2))
        ((κ₂ ^ 2 * R ^ 2 / (4 * (k : ℝ) ^ 2 * L_σ ^ 2)) *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) ^ 2)) ∧
    ((|v_out| * κ₂ * R ^ 2 / (2 * (k : ℝ))) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) ≤ η_high / 4 →
      1 / (k : ℝ) < ccTension a ∧ η_high ^ 2 / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
        (ccTension a - 1 / (k : ℝ)) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ∧
    (0 < κ₂ → ccTension a - 1 / (k : ℝ) = 0 →
      (k : ℝ) * η_high / (|v_out| * κ₂ * R ^ 2) ≤ ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
  have hsym := antipodal_symmetric_centroid_shift_bound hk hκ₂ hDiff2 v_out w pair hpair_inv hanti
  have hb := excess_tension_heisenberg_of_sym_bound hk hL hκ₂ hLip hv ha w hsym
    hp hp_sum x hR hx Y hη h_sep h_fit
  refine ⟨hsym, asymmetric_excess_tension_split_bound hk hL.le hLip ha w, hb.1, hb.2.1, hb.2.2,
    fun hκ₂_pos hzero => ?_⟩
  have hadd := hb.1
  rw [hzero, zero_mul, Real.sqrt_zero, mul_zero, zero_add] at hadd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hden : 0 < |v_out| * κ₂ * R ^ 2 := mul_pos (mul_pos (abs_pos.mpr hv) hκ₂_pos) (sq_pos_of_pos hR)
  have hmul := mul_le_mul_of_nonneg_left hadd (by positivity : 0 ≤ 2 * (k : ℝ))
  have hlhs : 2 * (k : ℝ) * (η_high / 2) = (k : ℝ) * η_high := by ring
  have hrhs : 2 * (k : ℝ) * ((|v_out| * κ₂ * R ^ 2 / (2 * (k : ℝ))) *
      ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) =
      (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) * (|v_out| * κ₂ * R ^ 2) := by
    field_simp [hk_pos.ne']
  exact (div_le_iff₀ hden).mpr (by linarith)

/-- **Zero-2nd-Difference Wavelet-Node Sharp `1 / 4` Excess-Tension Floor**:
Under `∑ i, p i * ‖x i‖² ≤ R²` and `∀ i, ∑ j, (σ ⟨w j, x i⟩ - σ ⟨w_bar, x i⟩) = 0`, no `L_σ'`
or `d_σ` is needed, giving the sharp `1 / 4` excess-tension floor and `1 / k < τ_k(a)`. -/
theorem zero_second_diff_excess_tension_sharp_quarter
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k N : ℕ} (hk : 1 ≤ k) {σ : ℝ → ℝ} {L_σ : ℝ} (hL : 0 < L_σ)
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    {v_out : ℝ} (hv : v_out ≠ 0) {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X)
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i)
    (x : Fin N → X) {R : ℝ} (hR : 0 < R) (h_moment : ∑ i : Fin N, p i * ‖x i‖ ^ 2 ≤ R ^ 2)
    (h_zero_sym : ∀ i : Fin N,
      ∑ j : Fin k, (σ (inner ℝ (w j) (x i)) - σ (inner ℝ (blockCentroid w) (x i))) = 0)
    (Y : Fin N → ℝ) {η_high : ℝ} (hη : 0 < η_high)
    (h_sep : η_high ^ 2 ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2)
    (h_fit : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤ (η_high / 2) ^ 2) :
    1 / (k : ℝ) < ccTension a ∧
      η_high ^ 2 / (4 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) ≤
        (ccTension a - 1 / (k : ℝ)) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
  set f := fun i => expansionBlock σ v_out a w (x i)
  set g := fun i => coarsePredictor σ v_out w (x i)
  set S := ∑ j, ‖w j - blockCentroid w‖ ^ 2
  set C := L_σ ^ 2 * v_out ^ 2 * ((ccTension a - 1 / (k : ℝ)) * S)
  have hex_nn : 0 ≤ ccTension a - 1 / (k : ℝ) := by
    rw [ccTension_excess_identity hk ha]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg hex_nn (Finset.sum_nonneg fun j _ => sq_nonneg _))
  have hl2_upper : ∑ i, p i * (f i - g i) ^ 2 ≤ R ^ 2 * C := by
    calc ∑ i, p i * (f i - g i) ^ 2
        ≤ ∑ i, (p i * ‖x i‖ ^ 2) * C := Finset.sum_le_sum fun i _ => by
          have hdecomp : f i - g i = v_out * ∑ j, (a j - 1 / (k : ℝ)) *
              (σ (inner ℝ (w j) (x i)) - σ (inner ℝ (blockCentroid w) (x i))) := by
            have hd := expansionBlock_sub_coarse_excess_decomp hk σ v_out ha w (x i)
            rw [h_zero_sym i, mul_zero, add_zero] at hd; exact hd
          have hpt := mul_le_mul_of_nonneg_left
            (asymmetric_excess_tension_split_bound hk hL.le hLip ha w (x i)) (sq_nonneg v_out)
          have hsq : (f i - g i) ^ 2 ≤ ‖x i‖ ^ 2 * C := by
            rw [hdecomp, mul_pow]; exact hpt.trans_eq (by dsimp [C, S]; ring)
          exact (mul_le_mul_of_nonneg_left hsq (hp i)).trans_eq (by ring)
      _ = (∑ i, p i * ‖x i‖ ^ 2) * C := by rw [← Finset.sum_mul]
      _ ≤ R ^ 2 * C := mul_le_mul_of_nonneg_right h_moment hC_nn
  have hq := weighted_l2_quarter_separation hp Y f g h_sep h_fit
  have hden4 : 0 < 4 * L_σ ^ 2 * v_out ^ 2 * R ^ 2 :=
    mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero hv)) (sq_pos_of_pos hR)
  have hRC4 : 4 * (R ^ 2 * C) = (ccTension a - 1 / (k : ℝ)) * S * (4 * L_σ ^ 2 * v_out ^ 2 * R ^ 2) := by
    dsimp [C]; ring
  have h4 := (div_le_iff₀ hden4).mpr (by linarith :
    η_high ^ 2 ≤ (ccTension a - 1 / (k : ℝ)) * S * (4 * L_σ ^ 2 * v_out ^ 2 * R ^ 2))
  exact ⟨excess_pos_of_prod_pos hk ha (lt_of_lt_of_le (div_pos (sq_pos_of_pos hη) hden4) h4), h4⟩

end
end
end Paper.Chapters.Ch08_Uncertainty.LipschitzSmoothUncertainty
