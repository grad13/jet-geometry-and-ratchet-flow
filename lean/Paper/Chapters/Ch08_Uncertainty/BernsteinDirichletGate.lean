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
public import Paper.Chapters.Ch08_Uncertainty.LipschitzSmoothUncertainty
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch08_Uncertainty.BernsteinDirichletGate

Chapter 8 proofs of the Neural Bernstein–Dirichlet Gate (`neural_bernstein_dirichlet_gate`),
the Zero-2nd-Difference Sharp `1 / 4` Gate (`zero_second_diff_bernstein_dirichlet_gate`), and
Relative-Dimension Tension Renormalization (`relative_dimension_tension_renormalization`).
-/

namespace Paper.Chapters.Ch08_Uncertainty.BernsteinDirichletGate

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicLaplacian.Uncertainty.ActivationFiniteDiffBounds
open Paper.Library.HarmonicLaplacian.Uncertainty.TensionSplitBounds
open Paper.Chapters.Ch08_Uncertainty.LipschitzSmoothUncertainty
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Shared Pythagorean coarse separation and Dirichlet band lower bound helper. -/
private lemma pyth_dirichlet_part1
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k N : ℕ} {σ : ℝ → ℝ} {v_out : ℝ} (w : Fin k → X)
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i)
    (L_U : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → X)
    (Y : Fin N → ℝ) {lam_high E_Y : ℝ} (hlam : 0 < lam_high)
    (h_band : lam_high * (∑ i : Fin N, p i * Y i ^ 2) ≤ dirichletEnergy1D p L_U Y)
    (h_energy : E_Y ≤ ∑ i : Fin N, p i * Y i ^ 2)
    (h_orth : ∑ i : Fin N, p i * Y i * coarsePredictor σ v_out w (x i) = 0) :
    ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 =
        (∑ i : Fin N, p i * Y i ^ 2) +
          (∑ i : Fin N, p i * coarsePredictor σ v_out w (x i) ^ 2) ∧
      E_Y ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 ∧
      lam_high * E_Y ≤ dirichletEnergy1D p L_U Y ∧
      (∀ lam_max : ℝ, 0 < lam_max →
        dirichletEnergy1D p L_U Y ≤ lam_max * (∑ i : Fin N, p i * Y i ^ 2) →
        dirichletEnergy1D p L_U Y / lam_max ≤
          ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2) := by
  have hpyth : ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 =
      (∑ i : Fin N, p i * Y i ^ 2) +
        (∑ i : Fin N, p i * coarsePredictor σ v_out w (x i) ^ 2) := by
    have hpt : ∀ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 =
        (p i * Y i ^ 2 + p i * coarsePredictor σ v_out w (x i) ^ 2) -
          2 * (p i * Y i * coarsePredictor σ v_out w (x i)) := fun i => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h_orth,
      mul_zero, sub_zero]
  have hcoarse_nn : 0 ≤ ∑ i : Fin N, p i * coarsePredictor σ v_out w (x i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hsep_EY : E_Y ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 := by
    linarith
  have hdir_low : lam_high * E_Y ≤ dirichletEnergy1D p L_U Y :=
    le_trans (mul_le_mul_of_nonneg_left h_energy hlam.le) h_band
  have hdir_ratio : ∀ lam_max : ℝ, 0 < lam_max →
      dirichletEnergy1D p L_U Y ≤ lam_max * (∑ i : Fin N, p i * Y i ^ 2) →
      dirichletEnergy1D p L_U Y / lam_max ≤
        ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 := by
    intro lam_max hlam_max h_ub
    have h1 : dirichletEnergy1D p L_U Y / lam_max ≤ ∑ i : Fin N, p i * Y i ^ 2 := by
      rw [div_le_iff₀ hlam_max]
      linarith
    linarith
  exact ⟨hpyth, hsep_EY, hdir_low, hdir_ratio⟩

/-- **Theorem 3.3 (Neural Bernstein–Nikolskii Frequency Gate, Antipodal All-Scale Form)**:
Suppose `Y : Fin N → ℝ` lies in a high-frequency data-space Laplacian band
`lam_high * (∑ i, p i * Y i ^ 2) ≤ dirichletEnergy1D p L_U Y` (`0 < lam_high`) with energy
`E_Y ≤ ∑ i, p i * Y i ^ 2` (`0 < E_Y`), and `f_coarse` is orthogonal in `L²(p)` to `Y`:
1. Pythagorean coarse separation and Dirichlet band lower bound.
2. Derivative-free two-channel gate via `antipodal_second_diff_excess_tension_bound` (`κ₂`, no `d_σ`):
   whenever `((|v_out| * κ₂ * R ^ 2 / (2 * k)) * S_split) ^ 2 ≤ E_Y / 16` and
   `(ccTension a - 1 / k) * S_split < E_Y / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2)`,
   `E_Y / 4 < ∑ i, p i * (f_θ (x i) - Y i) ^ 2`. -/
theorem neural_bernstein_dirichlet_gate
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k N : ℕ} (hk : 1 ≤ k)
    {σ : ℝ → ℝ} {L_σ κ₂ : ℝ} (hL : 0 < L_σ) (hκ₂ : 0 ≤ κ₂)
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    (hDiff2 : ∀ z₀ δ : ℝ, |σ (z₀ + δ) - 2 * σ z₀ + σ (z₀ - δ)| ≤ κ₂ * δ ^ 2)
    {v_out : ℝ} (hv : v_out ≠ 0)
    {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X)
    (pair : Fin k ≃ Fin k) (hpair_inv : ∀ j : Fin k, pair (pair j) = j)
    (hanti : ∀ j : Fin k, w (pair j) - blockCentroid w = -(w j - blockCentroid w))
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (hp_sum : ∑ i : Fin N, p i = 1)
    (L_U : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → X) {R : ℝ} (hR : 0 < R) (hx : ∀ i : Fin N, ‖x i‖ ≤ R)
    (Y : Fin N → ℝ) {lam_high E_Y : ℝ} (hlam : 0 < lam_high) (hEY : 0 < E_Y)
    (h_band : lam_high * (∑ i : Fin N, p i * Y i ^ 2) ≤ dirichletEnergy1D p L_U Y)
    (h_energy : E_Y ≤ ∑ i : Fin N, p i * Y i ^ 2)
    (h_orth : ∑ i : Fin N, p i * Y i * coarsePredictor σ v_out w (x i) = 0)
    (h_quad_tube :
      ((|v_out| * κ₂ * R ^ 2 / (2 * (k : ℝ))) *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ^ 2 ≤ E_Y / 16)
    (h_below_heisenberg :
      (ccTension a - 1 / (k : ℝ)) *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) <
        E_Y / (16 * L_σ ^ 2 * v_out ^ 2 * R ^ 2)) :
    (∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 =
        (∑ i : Fin N, p i * Y i ^ 2) +
          (∑ i : Fin N, p i * coarsePredictor σ v_out w (x i) ^ 2) ∧
      E_Y ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 ∧
      lam_high * E_Y ≤ dirichletEnergy1D p L_U Y ∧
      (∀ lam_max : ℝ, 0 < lam_max →
        dirichletEnergy1D p L_U Y ≤ lam_max * (∑ i : Fin N, p i * Y i ^ 2) →
        dirichletEnergy1D p L_U Y / lam_max ≤
          ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2)) ∧
    (E_Y / 4 < ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2) := by
  have h1 := pyth_dirichlet_part1 w hp L_U x Y hlam h_band h_energy h_orth
  have hgate : E_Y / 4 < ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 := by
    by_contra hnot
    have hle_fit : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤ E_Y / 4 :=
      le_of_not_gt hnot
    set η_high : ℝ := Real.sqrt E_Y
    have hη_pos : 0 < η_high := Real.sqrt_pos.mpr hEY
    have hη_sq : η_high ^ 2 = E_Y := Real.sq_sqrt hEY.le
    have hsep_η : η_high ^ 2 ≤
        ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 := by
      rw [hη_sq]
      exact h1.2.1
    have hfit_η : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤
        (η_high / 2) ^ 2 := by
      rw [div_pow, hη_sq]
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hS_nn : 0 ≤ ∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hlhs_nn : 0 ≤ (|v_out| * κ₂ * R ^ 2 / (2 * (k : ℝ))) *
        (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) := by
      positivity
    have hquad_η : (|v_out| * κ₂ * R ^ 2 / (2 * (k : ℝ))) *
        (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) ≤ η_high / 4 := by
      have hsq_le : ((|v_out| * κ₂ * R ^ 2 / (2 * (k : ℝ))) *
          (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2)) ^ 2 ≤ (η_high / 4) ^ 2 := by
        rw [div_pow, hη_sq]
        linarith
      have hrt := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq hlhs_nn, Real.sqrt_sq (by linarith : 0 ≤ η_high / 4)] at hrt
      exact hrt
    obtain ⟨_, _, _, _, h_auto, _⟩ :=
      antipodal_second_diff_excess_tension_bound hk hL hκ₂ hLip hDiff2 hv ha w
        pair hpair_inv hanti hp hp_sum x hR hx Y hη_pos hsep_η hfit_η
    have h16 := (h_auto hquad_η).2
    rw [hη_sq] at h16
    linarith
  exact ⟨h1, hgate⟩

/-- **Zero-2nd-Difference Sharp `1 / 4` Neural Bernstein–Nikolskii Frequency Gate**:
Under `∀ i, ∑ j, (σ ⟨w j, x i⟩ - σ ⟨w_bar, x i⟩) = 0`, no `L_σ'` or 1st-jet carrier `d_σ` is
needed, and `(ccTension a - 1 / k) * (∑ j, ‖w j - w_bar‖ ^ 2) < E_Y / (4 * L_σ ^ 2 * v_out ^ 2 * R ^ 2)`
forbids fitting `Y`: `E_Y / 4 < ∑ i, p i * (f_θ (x i) - Y i) ^ 2`. -/
theorem zero_second_diff_bernstein_dirichlet_gate
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k N : ℕ} (hk : 1 ≤ k)
    {σ : ℝ → ℝ} {L_σ : ℝ} (hL : 0 < L_σ)
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    {v_out : ℝ} (hv : v_out ≠ 0)
    {a : Fin k → ℝ} (ha : IsCCAlloc a) (w : Fin k → X)
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i) (hp_sum : ∑ i : Fin N, p i = 1)
    (L_U : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → X) {R : ℝ} (hR : 0 < R) (hx : ∀ i : Fin N, ‖x i‖ ≤ R)
    (h_zero_sym : ∀ i : Fin N,
      ∑ j : Fin k, (σ (inner ℝ (w j) (x i)) - σ (inner ℝ (blockCentroid w) (x i))) = 0)
    (Y : Fin N → ℝ) {lam_high E_Y : ℝ} (hlam : 0 < lam_high) (hEY : 0 < E_Y)
    (h_band : lam_high * (∑ i : Fin N, p i * Y i ^ 2) ≤ dirichletEnergy1D p L_U Y)
    (h_energy : E_Y ≤ ∑ i : Fin N, p i * Y i ^ 2)
    (h_orth : ∑ i : Fin N, p i * Y i * coarsePredictor σ v_out w (x i) = 0)
    (h_below_quarter :
      (ccTension a - 1 / (k : ℝ)) * (∑ j : Fin k, ‖w j - blockCentroid w‖ ^ 2) <
        E_Y / (4 * L_σ ^ 2 * v_out ^ 2 * R ^ 2)) :
    (∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 =
        (∑ i : Fin N, p i * Y i ^ 2) +
          (∑ i : Fin N, p i * coarsePredictor σ v_out w (x i) ^ 2) ∧
      E_Y ≤ ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 ∧
      lam_high * E_Y ≤ dirichletEnergy1D p L_U Y ∧
      (∀ lam_max : ℝ, 0 < lam_max →
        dirichletEnergy1D p L_U Y ≤ lam_max * (∑ i : Fin N, p i * Y i ^ 2) →
        dirichletEnergy1D p L_U Y / lam_max ≤
          ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2)) ∧
    (E_Y / 4 < ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2) := by
  have h1 := pyth_dirichlet_part1 w hp L_U x Y hlam h_band h_energy h_orth
  have hgate : E_Y / 4 < ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 := by
    by_contra hnot
    have hle_fit : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤ E_Y / 4 :=
      le_of_not_gt hnot
    set η_high : ℝ := Real.sqrt E_Y
    have hη_pos : 0 < η_high := Real.sqrt_pos.mpr hEY
    have hη_sq : η_high ^ 2 = E_Y := Real.sq_sqrt hEY.le
    have hsep_η : η_high ^ 2 ≤
        ∑ i : Fin N, p i * (Y i - coarsePredictor σ v_out w (x i)) ^ 2 := by
      rw [hη_sq]
      exact h1.2.1
    have hfit_η : ∑ i : Fin N, p i * (expansionBlock σ v_out a w (x i) - Y i) ^ 2 ≤
        (η_high / 2) ^ 2 := by
      rw [div_pow, hη_sq]
      linarith
    have h_moment : ∑ i : Fin N, p i * ‖x i‖ ^ 2 ≤ R ^ 2 := calc
      ∑ i : Fin N, p i * ‖x i‖ ^ 2
          ≤ ∑ i : Fin N, p i * R ^ 2 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hx i) 2) (hp i)
      _ = R ^ 2 := by rw [← Finset.sum_mul, hp_sum, one_mul]
    have h4 := (zero_second_diff_excess_tension_sharp_quarter hk hL hLip hv ha w
      hp x hR h_moment h_zero_sym Y hη_pos hsep_η hfit_η).2
    rw [hη_sq] at h4
    linarith
  exact ⟨h1, hgate⟩

/-! ## 6. Theorem 3.4 — Explicit 2-Unit Antisymmetric Dipole Saturation Witness -/

/-- **Theorem 3.5 (Relative-Dimension `D₂ / D₁` Tension Degeneration & Dimensionless Renormalization)**:
1. **Universal Lower Bound & Exact Symmetry Characterization for `relTension`**:
   For any finite refinement ratio `k ≥ 1` and any valid allocation `IsCCAlloc a` (`∑ a_j = 1`),
   `1 ≤ relTension a`, with `relTension a = 1 ↔ ∀ j, a j = 1 / k`.
2. **Exact Collapse of Unnormalized Tension under `k = D₂ / D₁ → ∞` (50%-Dead Counterexample)**:
   For every `r ≥ 1` (refinement ratio `k = 2 * r`), the 50%-dead allocation `halfDeadAlloc r`
   satisfies `IsCCAlloc (halfDeadAlloc r)`, yet its unnormalized tension and excess tension both
   decay as `1 / k`:
   - `ccTension (halfDeadAlloc r) = 2 / (2 * r : ℝ)`,
   - `ccTension (halfDeadAlloc r) - 1 / (2 * r : ℝ) = 1 / (2 * r : ℝ)`,
   so sending `k = D₂ / D₁ → ∞` collapses unnormalized `τ_k` and `Δτ_k` to `0` despite 50% dead
   units — whereas the dimensionless relative tension stays identically invariant:
   - `relTension (halfDeadAlloc r) = 2` for every `r ≥ 1`. -/
theorem relative_dimension_tension_renormalization :
    -- (1) Universal lower bound & exact symmetry characterization for relTension
    (∀ {k : ℕ}, 1 ≤ k → ∀ {a : Fin k → ℝ}, IsCCAlloc a →
      1 ≤ relTension a ∧ (relTension a = 1 ↔ ∀ j : Fin k, a j = 1 / (k : ℝ))) ∧
    -- (2) Exact 50%-dead counterexample: unnormalized τ_k, Δτ_k = O(1/k) → 0, relTension = 2
    (∀ {r : ℕ}, 1 ≤ r →
      IsCCAlloc (halfDeadAlloc r) ∧
      ccTension (halfDeadAlloc r) = 2 / ((2 * r : ℕ) : ℝ) ∧
      ccTension (halfDeadAlloc r) - 1 / ((2 * r : ℕ) : ℝ) = 1 / ((2 * r : ℕ) : ℝ) ∧
      relTension (halfDeadAlloc r) = 2) := by
  refine ⟨?_, ?_⟩
  · intro k hk a ha
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hex := ccTension_excess_identity hk ha
    have hsum_nn : 0 ≤ ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hrel_eq : relTension a - 1 = (k : ℝ) * ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 := by
      unfold relTension
      have h1 : ccTension a = 1 / (k : ℝ) + ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 := by linarith
      rw [h1, mul_add]
      field_simp [hk_ne]
      ring
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro h1
      have hmul0 : (k : ℝ) * ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 = 0 := by linarith
      have hsum0 : ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left hk_ne
      intro j
      have hj0 : (a j - 1 / (k : ℝ)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum0 j (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj0)
    · intro hall
      have hsum0 : ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hall j, sub_self, sq, mul_zero]
      rw [hsum0, mul_zero] at hrel_eq
      linarith
  · intro r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hcard : (Finset.univ.filter (fun j : Fin (2 * r) => j.val < r)).card = r := by
      have hbij : (Finset.univ.filter (fun j : Fin (2 * r) => j.val < r)).card =
          (Finset.univ : Finset (Fin r)).card := by
        refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a₁ _ a₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro b _
          refine ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, ?_⟩
          exact Fin.ext rfl
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have halloc : IsCCAlloc (halfDeadAlloc r) := by
      unfold IsCCAlloc halfDeadAlloc
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, nsmul_eq_mul]
      field_simp [hr_ne]
    have htens : ccTension (halfDeadAlloc r) = 2 / ((2 * r : ℕ) : ℝ) := by
      unfold ccTension halfDeadAlloc
      have hpt : ∀ j : Fin (2 * r),
          (if j.val < r then 1 / (r : ℝ) else 0) ^ 2 =
            if j.val < r then (1 / (r : ℝ)) ^ 2 else 0 := fun j => by
        split_ifs <;> norm_num
      simp_rw [hpt]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast
      field_simp [hr_ne]
    have hexcess : ccTension (halfDeadAlloc r) - 1 / ((2 * r : ℕ) : ℝ) = 1 / ((2 * r : ℕ) : ℝ) := by
      rw [htens]; ring
    have hrel : relTension (halfDeadAlloc r) = 2 := by
      unfold relTension
      rw [htens]
      have h2r_ne : ((2 * r : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h2r_ne]
    exact ⟨halloc, htens, hexcess, hrel⟩

end
end
end Paper.Chapters.Ch08_Uncertainty.BernsteinDirichletGate
