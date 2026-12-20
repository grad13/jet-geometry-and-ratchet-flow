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
import Mathlib.Tactic

/-!
# Paper.Library.HarmonicLaplacian.Uncertainty.TensionSplitBounds

Pointwise and weighted-`L²` tension-split bounds, excess-tension decomposition, dipole saturation definitions, and relative tension definitions.
-/

namespace Paper.Library.HarmonicLaplacian.Uncertainty.TensionSplitBounds

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber Paper.Library.HarmonicLaplacian.Uncertainty.ActivationFiniteDiffBounds
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Expansion-block residual decomposition for any CC allocation `∑ j, a j = 1` and reference
weight `w_ref : X`: `f_θ(x) - v_out * σ ⟨w_ref, x⟩ = v_out * ∑ j, a j * (σ ⟨w j, x⟩ - σ ⟨w_ref, x⟩)`. -/
lemma expansionBlock_sub_ref {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (σ : ℝ → ℝ) (v_out : ℝ) {a : Fin k → ℝ} (ha : IsCCAlloc a)
    (w : Fin k → X) (w_ref : X) (x : X) :
    expansionBlock σ v_out a w x - v_out * σ (inner ℝ w_ref x) =
      v_out * ∑ j : Fin k, a j * (σ (inner ℝ (w j) x) - σ (inner ℝ w_ref x)) := by
  unfold expansionBlock IsCCAlloc at *
  have href : v_out * σ (inner ℝ w_ref x) =
      ∑ j : Fin k, (a j * v_out) * σ (inner ℝ w_ref x) := by
    calc v_out * σ (inner ℝ w_ref x)
        = (∑ j : Fin k, a j) * (v_out * σ (inner ℝ w_ref x)) := by rw [ha, one_mul]
      _ = ∑ j : Fin k, (a j * v_out) * σ (inner ℝ w_ref x) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  rw [href, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Pointwise Tension `×` Split Bound for any `L_σ`-Lipschitz activation (`0 ≤ L_σ`). -/
lemma pointwise_lipschitz_tension_split_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} {σ : ℝ → ℝ} {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    (v_out : ℝ) {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X) (x : X) :
    (expansionBlock σ v_out a w x - coarsePredictor σ v_out w x) ^ 2 ≤
      L_σ ^ 2 * v_out ^ 2 * ‖x‖ ^ 2 * ccTension a *
        (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
  unfold coarsePredictor
  rw [expansionBlock_sub_ref σ v_out ha w (blockCentroid w) x, mul_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    a (fun j => σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x))
  have hterm_sq : ∀ j : Fin k,
      (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2 ≤
        L_σ ^ 2 * ‖x‖ ^ 2 * ‖w j - blockCentroid w‖ ^ 2 := by
    intro j
    have habs : |σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)| ≤
        L_σ * ‖x‖ * ‖w j - blockCentroid w‖ := by
      calc |σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)|
          ≤ L_σ * |inner ℝ (w j) x - inner ℝ (blockCentroid w) x| := hLip _ _
        _ = L_σ * |inner ℝ (w j - blockCentroid w) x| := by rw [← inner_sub_left]
        _ ≤ L_σ * (‖w j - blockCentroid w‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hL
        _ = L_σ * ‖x‖ * ‖w j - blockCentroid w‖ := by ring
    have hsq : |σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)| ^ 2 ≤
        (L_σ * ‖x‖ * ‖w j - blockCentroid w‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    calc (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2
        ≤ (L_σ * ‖x‖ * ‖w j - blockCentroid w‖) ^ 2 := hsq
      _ = L_σ ^ 2 * ‖x‖ ^ 2 * ‖w j - blockCentroid w‖ ^ 2 := by ring
  have hsum_sq : ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2 ≤
      L_σ ^ 2 * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
    calc ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2
        ≤ ∑ j : Fin k, (L_σ ^ 2 * ‖x‖ ^ 2 * ‖w j - blockCentroid w‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => hterm_sq j
      _ = L_σ ^ 2 * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
          rw [← Finset.mul_sum]
  have hτ_nn : 0 ≤ ccTension a := Finset.sum_nonneg fun j _ => sq_nonneg (a j)
  unfold ccTension at hτ_nn ⊢
  calc v_out ^ 2 * (∑ j : Fin k, a j * (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x))) ^ 2
      ≤ v_out ^ 2 * ((∑ j : Fin k, a j ^ 2) *
          ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg v_out)
    _ ≤ v_out ^ 2 * ((∑ j : Fin k, a j ^ 2) *
          (L_σ ^ 2 * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_sq hτ_nn) (sq_nonneg v_out)
    _ = L_σ ^ 2 * v_out ^ 2 * ‖x‖ ^ 2 * (∑ j : Fin k, a j ^ 2) *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by ring

/-- Weighted `L²(p)` Tension `×` Split Bound under second-moment bound `∑ i, p i * ‖x i‖² ≤ R_sq`. -/
lemma weighted_l2_lipschitz_tension_split_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k N : ℕ} {σ : ℝ → ℝ} {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    (v_out : ℝ) {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X)
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (x : Fin N → X)
    {R_sq : ℝ} (h_moment : ∑ i : Fin N, p i * ‖x i‖ ^ 2 ≤ R_sq) :
    ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i)) ^ 2 ≤
      L_σ ^ 2 * v_out ^ 2 * R_sq * ccTension a *
        (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
  set C : ℝ := L_σ ^ 2 * v_out ^ 2 * ccTension a * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    refine mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_) ?_
    · exact Finset.sum_nonneg fun j _ => sq_nonneg (a j)
    · exact Finset.sum_nonneg fun j _ => sq_nonneg _
  calc ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i)) ^ 2
      ≤ ∑ i : Fin N, (p i * ‖x i‖ ^ 2) * C := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hpt := pointwise_lipschitz_tension_split_bound hL hLip v_out ha w (x i)
        have hmul := mul_le_mul_of_nonneg_left hpt (hp i)
        calc p i * (expansionBlock σ v_out a w (x i) - coarsePredictor σ v_out w (x i)) ^ 2
            ≤ p i * (L_σ ^ 2 * v_out ^ 2 * ‖x i‖ ^ 2 * ccTension a *
                (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) := hmul
          _ = (p i * ‖x i‖ ^ 2) * C := by dsimp [C]; ring
    _ = (∑ i : Fin N, p i * ‖x i‖ ^ 2) * C := by rw [← Finset.sum_mul]
    _ ≤ R_sq * C := mul_le_mul_of_nonneg_right h_moment hC_nn
    _ = L_σ ^ 2 * v_out ^ 2 * R_sq * ccTension a *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by dsimp [C]; ring

/-- Elementary weighted `L²(p)` separation transfer (square-root-free via `(A - B)² ≤ 2(C - A)² + 2(C - B)²`):
if `Y` is `η_high`-separated from `g` and `f` fits `Y` within `η_high / 2`, then
`η_high ^ 2 / 4 ≤ ∑ i, p i * (f i - g i) ^ 2`. -/
lemma weighted_l2_quarter_separation
    {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i)
    (Y f g : Fin N → ℝ) {η_high : ℝ}
    (h_sep : η_high ^ 2 ≤ ∑ i : Fin N, p i * (Y i - g i) ^ 2)
    (h_fit : ∑ i : Fin N, p i * (f i - Y i) ^ 2 ≤ (η_high / 2) ^ 2) :
    η_high ^ 2 / 4 ≤ ∑ i : Fin N, p i * (f i - g i) ^ 2 := by
  have hsum : ∑ i : Fin N, p i * (Y i - g i) ^ 2 ≤
      2 * (∑ i : Fin N, p i * (f i - Y i) ^ 2) +
        2 * (∑ i : Fin N, p i * (f i - g i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpt : (Y i - g i) ^ 2 ≤ 2 * (f i - Y i) ^ 2 + 2 * (f i - g i) ^ 2 := by
      have hsq : 0 ≤ (2 * f i - Y i - g i) ^ 2 := sq_nonneg _
      linarith
    calc p i * (Y i - g i) ^ 2
        ≤ p i * (2 * (f i - Y i) ^ 2 + 2 * (f i - g i) ^ 2) :=
          mul_le_mul_of_nonneg_left hpt (hp i)
      _ = 2 * (p i * (f i - Y i) ^ 2) + 2 * (p i * (f i - g i) ^ 2) := by ring
  linarith

/-- Exact asymmetric + symmetric decomposition of `f_θ(x) - f_coarse(x)` around the uniform
Kronecker allocation `1 / k`. -/
lemma expansionBlock_sub_coarse_excess_decomp
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (hk : 1 ≤ k) (σ : ℝ → ℝ) (v_out : ℝ) {a : Fin k → ℝ} (ha : IsCCAlloc a)
    (w : Fin k → X) (x : X) :
    expansionBlock σ v_out a w x - coarsePredictor σ v_out w x =
      v_out * (∑ j : Fin k, (a j - 1 / (k : ℝ)) *
          (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x))) +
        (v_out / (k : ℝ)) * ∑ j : Fin k,
          (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  unfold coarsePredictor
  rw [expansionBlock_sub_ref σ v_out ha w (blockCentroid w) x]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

/-- Symmetric centroid first-order cancellation: for any activation `σ` satisfying the quadratic
remainder bound `|σ (z + h) - σ z - σ' z * h| ≤ (1 / 2) * L_σ' * h ^ 2` (`0 ≤ L_σ'`), the linear
term `∑ j, σ' ⟨w_bar, x⟩ * ⟨w j - w_bar, x⟩ = 0` vanishes identically, leaving a purely quadratic
shift in the transverse split. -/
lemma smooth_symmetric_centroid_shift_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (hk : 1 ≤ k) {σ σ' : ℝ → ℝ} {L_σ' : ℝ} (hL' : 0 ≤ L_σ')
    (hQuad : ∀ z h : ℝ, |σ (z + h) - σ z - σ' z * h| ≤ (1 / 2) * L_σ' * h ^ 2)
    (v_out : ℝ) (w : Fin k → X) (x : X) :
    |(v_out / (k : ℝ)) * ∑ j : Fin k,
        (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x))| ≤
      (|v_out| * L_σ' / (2 * (k : ℝ))) * ‖x‖ ^ 2 *
        (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  set w_bar : X := blockCentroid w
  have hzero_inner : ∑ j : Fin k, inner ℝ (w j - w_bar) x = 0 := by
    rw [← sum_inner, sum_sub_blockCentroid_eq_zero hk w, inner_zero_left]
  have hlin_zero : ∑ j : Fin k, σ' (inner ℝ w_bar x) * inner ℝ (w j - w_bar) x = 0 := by
    rw [← Finset.mul_sum, hzero_inner, mul_zero]
  have hsum_eq : ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ w_bar x)) =
      ∑ j : Fin k, (σ (inner ℝ w_bar x + inner ℝ (w j - w_bar) x) -
        σ (inner ℝ w_bar x) - σ' (inner ℝ w_bar x) * inner ℝ (w j - w_bar) x) := by
    symm
    rw [Finset.sum_sub_distrib, hlin_zero, sub_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw_eq : w_bar + (w j - w_bar) = w j := add_sub_cancel w_bar (w j)
    rw [← inner_add_left, hw_eq]
  have hsum_abs : |∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ w_bar x))| ≤
      (L_σ' / 2) * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - w_bar‖ ^ 2) := by
    rw [hsum_eq]
    calc |∑ j : Fin k, (σ (inner ℝ w_bar x + inner ℝ (w j - w_bar) x) -
            σ (inner ℝ w_bar x) - σ' (inner ℝ w_bar x) * inner ℝ (w j - w_bar) x)|
        ≤ ∑ j : Fin k, |σ (inner ℝ w_bar x + inner ℝ (w j - w_bar) x) -
            σ (inner ℝ w_bar x) - σ' (inner ℝ w_bar x) * inner ℝ (w j - w_bar) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin k, ((L_σ' / 2) * ‖x‖ ^ 2 * ‖w j - w_bar‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hq := hQuad (inner ℝ w_bar x) (inner ℝ (w j - w_bar) x)
          have hcs_j : (inner ℝ (w j - w_bar) x) ^ 2 ≤ (‖w j - w_bar‖ * ‖x‖) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
          calc |σ (inner ℝ w_bar x + inner ℝ (w j - w_bar) x) -
                σ (inner ℝ w_bar x) - σ' (inner ℝ w_bar x) * inner ℝ (w j - w_bar) x|
              ≤ (1 / 2) * L_σ' * (inner ℝ (w j - w_bar) x) ^ 2 := hq
            _ ≤ (1 / 2) * L_σ' * (‖w j - w_bar‖ * ‖x‖) ^ 2 :=
                mul_le_mul_of_nonneg_left hcs_j (by positivity)
            _ = (L_σ' / 2) * ‖x‖ ^ 2 * ‖w j - w_bar‖ ^ 2 := by ring
      _ = (L_σ' / 2) * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - w_bar‖ ^ 2) := by
          rw [← Finset.mul_sum]
  rw [abs_mul, abs_div, abs_of_pos hk_pos]
  calc (|v_out| / (k : ℝ)) * |∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ w_bar x))|
      ≤ (|v_out| / (k : ℝ)) * ((L_σ' / 2) * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - w_bar‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ = (|v_out| * L_σ' / (2 * (k : ℝ))) * ‖x‖ ^ 2 *
          (∑ j : Fin k, ‖w j - w_bar‖ ^ 2) := by
        have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
        field_simp

/-- Excess-tension Cauchy–Schwarz bound on the asymmetric deviation sum:
`(∑ j, (a j - 1/k) * (σ ⟨w j, x⟩ - σ ⟨w_bar, x⟩))² ≤ (ccTension a - 1/k) * L_σ² * ‖x‖² * ∑ j, ‖w j - w_bar‖²`. -/
lemma asymmetric_excess_tension_split_bound
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (hk : 1 ≤ k) {σ : ℝ → ℝ} {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X) (x : X) :
    (∑ j : Fin k, (a j - 1 / (k : ℝ)) *
        (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x))) ^ 2 ≤
      (ccTension a - 1 / (k : ℝ)) * L_σ ^ 2 * ‖x‖ ^ 2 *
        (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun j => a j - 1 / (k : ℝ))
    (fun j => σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x))
  rw [← ccTension_excess_identity hk ha] at hcs
  have hex_nn : 0 ≤ ccTension a - 1 / (k : ℝ) := by
    rw [ccTension_excess_identity hk ha]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsum_sq : ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2 ≤
      L_σ ^ 2 * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
    calc ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2
        ≤ ∑ j : Fin k, (L_σ ^ 2 * ‖x‖ ^ 2 * ‖w j - blockCentroid w‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have habs : |σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)| ≤
              L_σ * ‖x‖ * ‖w j - blockCentroid w‖ := by
            calc |σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)|
                ≤ L_σ * |inner ℝ (w j) x - inner ℝ (blockCentroid w) x| := hLip _ _
              _ = L_σ * |inner ℝ (w j - blockCentroid w) x| := by rw [← inner_sub_left]
              _ ≤ L_σ * (‖w j - blockCentroid w‖ * ‖x‖) :=
                  mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hL
              _ = L_σ * ‖x‖ * ‖w j - blockCentroid w‖ := by ring
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [sq_abs] at hsq
          calc (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2
              ≤ (L_σ * ‖x‖ * ‖w j - blockCentroid w‖) ^ 2 := hsq
            _ = L_σ ^ 2 * ‖x‖ ^ 2 * ‖w j - blockCentroid w‖ ^ 2 := by ring
      _ = L_σ ^ 2 * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
          rw [← Finset.mul_sum]
  calc (∑ j : Fin k, (a j - 1 / (k : ℝ)) *
          (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x))) ^ 2
      ≤ (ccTension a - 1 / (k : ℝ)) *
          ∑ j : Fin k, (σ (inner ℝ (w j) x) - σ (inner ℝ (blockCentroid w) x)) ^ 2 := hcs
    _ ≤ (ccTension a - 1 / (k : ℝ)) *
          (L_σ ^ 2 * ‖x‖ ^ 2 * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_sq hex_nn
    _ = (ccTension a - 1 / (k : ℝ)) * L_σ ^ 2 * ‖x‖ ^ 2 *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by ring

/-- 2-unit antisymmetric dipole CC allocation `a = (1/2 + α, 1/2 - α)`. -/
def dipoleAlloc (α : ℝ) : Fin 2 → ℝ := ![1 / 2 + α, 1 / 2 - α]

/-- 2-unit antisymmetric dipole incoming weights `w = (δ, -δ)`. -/
def dipoleWeights (δ : ℝ) : Fin 2 → ℝ := ![δ, -δ]

/-- 2-point symmetric Rademacher inputs `x = (-1, 1)`. -/
def dipoleInputs : Fin 2 → ℝ := ![-1, 1]

/-- 2-point uniform Rademacher distribution `p = (1/2, 1/2)`. -/
def dipoleWeightsProb : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Dimensionless relative Redundancy Tension `τ̃_k(a) := k * ccTension a = (D₂ / D₁) * ∑ a_j²`,
invariant under simultaneous scaling `(D₁, D₂) ↦ (m D₁, m D₂)` at fixed refinement ratio `k`. -/
def relTension {k : ℕ} (a : Fin k → ℝ) : ℝ :=
  (k : ℝ) * ccTension a

/-- 50%-dead non-negative symmetry-breaking allocation on an even refinement block `k = 2 * r`:
half the units carry `2 / (2 * r) = 1 / r` and half are completely dead (`0`). -/
def halfDeadAlloc (r : ℕ) : Fin (2 * r) → ℝ :=
  fun j => if j.val < r then 1 / (r : ℝ) else 0

end
end
end Paper.Library.HarmonicLaplacian.Uncertainty.TensionSplitBounds
