module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.WaveletNonlinearityDefect
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetKFiniteDifference
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.AMGMContrastBoost
public import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalities

/-!
# Chapter 14 Part 1 — `(M2)` Nonlinearity Floor, Box-Free AM–GM Self-Boost & Energy Ceiling

Assembles the core Sec 14.1–14.2 monograph theorems from `Paper.Library.CoherentFitting.SpacetimeClosure.Core.AMGMContrastBoost`:
- `m2_active_nonlinearity_floor`
- `arbitrary_depth_amgm_ntk_floor`
- `exact_polarization_decoupling`
- `global_energy_ceiling`
- `finite_step_dissipation_floor`
-/

namespace Paper.Chapters.AppA_SupportingLemmas.NonlinearitySelfBoost

open scoped BigOperators
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.WaveletNonlinearityDefect
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.AMGMContrastBoost

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Prop P1 (`(M2)` Active-Support Nonlinearity Floor)**:
For an order-`2` `(M2)` mother wavelet `W` (`W.k_star = 2`) and active index set `A` with
`z j - W.h ∈ W.S_active`, the 3-point stencil residual against any affine activation `affineAct α β`
is bounded below by `(|A| * W.κ_wave²) / 6` (zero extra assumptions on `W.σ`). -/
theorem m2_active_nonlinearity_floor (W : OrderKJetMotherWavelet)
    (h2 : W.k_star = 2) {m : ℕ} (z : Fin m → ℝ) (A : Finset (Fin m))
    (hA : ∀ j ∈ A, z j - W.h ∈ W.S_active) (α β : ℝ) :
    ((A.card : ℝ) * W.κ_wave ^ 2) / 6 ≤
      ∑ j : Fin m,
        ((W.σ (z j - W.h) - affineAct α β (z j - W.h)) ^ 2 +
         (W.σ (z j) - affineAct α β (z j)) ^ 2 +
         (W.σ (z j + W.h) - affineAct α β (z j + W.h)) ^ 2) := by
  let S : Fin m → ℝ := fun j =>
    (W.σ (z j - W.h) - affineAct α β (z j - W.h)) ^ 2 +
    (W.σ (z j) - affineAct α β (z j)) ^ 2 +
    (W.σ (z j + W.h) - affineAct α β (z j + W.h)) ^ 2
  have hS_A : ∀ j ∈ A, W.κ_wave ^ 2 / 6 ≤ S j := fun j hj => by
    have hfl := W.hactive_floor (z j - W.h) (hA j hj)
    rw [h2] at hfl
    have heq : jetK W.σ W.h 2 (z j - W.h) = jet2 W.σ W.h (z j) := by
      simp only [jetK, jet2, sub_add_cancel]
      ring
    rw [heq] at hfl
    have hsq : W.κ_wave ^ 2 ≤ (jet2 W.σ W.h (z j)) ^ 2 := by
      rw [← sq_abs (jet2 W.σ W.h (z j))]
      exact pow_le_pow_left₀ W.hκ_pos.le hfl 2
    have huniv := universal_two_jet_affine_floor W.σ W.h (z j) α β
    have hS_eq : S j =
        (W.σ (z j - W.h) - (α * (z j - W.h) + β)) ^ 2 +
        (W.σ (z j) - (α * (z j) + β)) ^ 2 +
        (W.σ (z j + W.h) - (α * (z j + W.h) + β)) ^ 2 := by
      simp only [S, affineAct]
    rw [hS_eq]
    exact (div_le_div_of_nonneg_right hsq (by norm_num)).trans huniv
  have hsumA : (A.card : ℝ) * (W.κ_wave ^ 2 / 6) ≤ ∑ j : Fin m, S j := by
    calc (A.card : ℝ) * (W.κ_wave ^ 2 / 6)
        = ∑ _j ∈ A, (W.κ_wave ^ 2 / 6) := by simp
      _ ≤ ∑ j ∈ A, S j := Finset.sum_le_sum hS_A
      _ ≤ ∑ j : Fin m, S j := Finset.sum_le_univ_sum_of_nonneg fun j => by dsimp [S]; positivity
  calc ((A.card : ℝ) * W.κ_wave ^ 2) / 6
      = (A.card : ℝ) * (W.κ_wave ^ 2 / 6) := by ring
    _ ≤ ∑ j : Fin m, S j := hsumA

/-- **Prop P2 (Arbitrary Depth `L`)**: Box-free, width-free, alignment-free AM–GM self-boosting
NTK lower bound. Pairing `‖p_ℓ‖ ‖h_ℓ‖ ≥ |f_ℓ|` across all `L + 1` weight layers gives the exact
optimal superlinear exponent `2L / (L + 1)`:
`∑_{k=0}^L T_k ≥ (L + 1) · (d_min^(2L) · ‖x‖² · ∏_{ℓ=1}^L |f_ℓ|²)^(1 / (L + 1))`. -/
theorem arbitrary_depth_amgm_ntk_floor {L : ℕ}
    (hNorm : Fin (L + 1) → ℝ) (pNorm : Fin L → ℝ)
    (T : Fin (L + 1) → ℝ) (fVal : Fin L → ℝ)
    {dMin : ℝ} (hd : 0 < dMin)
    (hT_top : hNorm (Fin.last L) ^ 2 ≤ T (Fin.last L))
    (hT_hid : ∀ l : Fin L, dMin ^ 2 * pNorm l ^ 2 * hNorm l.castSucc ^ 2 ≤ T l.castSucc)
    (hCS : ∀ l : Fin L, |fVal l| ≤ pNorm l * hNorm l.succ) :
    ((L + 1 : ℕ) : ℝ) *
      (dMin ^ (2 * L) * hNorm 0 ^ 2 * ∏ l : Fin L, |fVal l| ^ 2) ^
        ((1 : ℝ) / ((L + 1 : ℕ) : ℝ)) ≤
      ∑ k : Fin (L + 1), T k := by
  have hT_nonneg : ∀ k : Fin (L + 1), 0 ≤ T k := by
    intro k
    refine Fin.lastCases ?_ ?_ k
    · exact le_trans (by positivity) hT_top
    · intro l
      exact le_trans (by positivity) (hT_hid l)
  have hprod_split :
      ∏ k : Fin (L + 1), T k = T (Fin.last L) * ∏ l : Fin L, T l.castSucc := by
    rw [Fin.prod_univ_castSucc, mul_comm]
  have hprod_lower :
      hNorm (Fin.last L) ^ 2 * ∏ l : Fin L, (dMin ^ 2 * pNorm l ^ 2 * hNorm l.castSucc ^ 2) ≤
        ∏ k : Fin (L + 1), T k := by
    rw [hprod_split]
    apply mul_le_mul hT_top _ (Finset.prod_nonneg fun l _ => by positivity) (hT_nonneg _)
    exact Finset.prod_le_prod₀ (fun l _ => by positivity) (fun l _ => hT_hid l)
  have hshift :
      hNorm (Fin.last L) ^ 2 * ∏ l : Fin L, hNorm l.castSucc ^ 2 =
        hNorm 0 ^ 2 * ∏ l : Fin L, hNorm l.succ ^ 2 := by
    have h1 : ∏ k : Fin (L + 1), hNorm k ^ 2 =
        (∏ l : Fin L, hNorm l.castSucc ^ 2) * hNorm (Fin.last L) ^ 2 :=
      Fin.prod_univ_castSucc (fun k => hNorm k ^ 2)
    have h2 : ∏ k : Fin (L + 1), hNorm k ^ 2 =
        hNorm 0 ^ 2 * ∏ l : Fin L, hNorm l.succ ^ 2 :=
      Fin.prod_univ_succ (fun k => hNorm k ^ 2)
    linarith
  have hrearrange :
      hNorm (Fin.last L) ^ 2 * ∏ l : Fin L, (dMin ^ 2 * pNorm l ^ 2 * hNorm l.castSucc ^ 2) =
        dMin ^ (2 * L) * hNorm 0 ^ 2 * ∏ l : Fin L, (pNorm l * hNorm l.succ) ^ 2 := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdL : (dMin ^ 2) ^ L = dMin ^ (2 * L) := by rw [← pow_mul]
    have hmul : (∏ l : Fin L, (pNorm l * hNorm l.succ) ^ 2) =
        (∏ l : Fin L, pNorm l ^ 2) * (∏ l : Fin L, hNorm l.succ ^ 2) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun l _ => by ring
    rw [hdL, hmul]
    calc hNorm (Fin.last L) ^ 2 *
          (dMin ^ (2 * L) * (∏ l : Fin L, pNorm l ^ 2) * (∏ l : Fin L, hNorm l.castSucc ^ 2))
        = dMin ^ (2 * L) * (∏ l : Fin L, pNorm l ^ 2) *
            (hNorm (Fin.last L) ^ 2 * ∏ l : Fin L, hNorm l.castSucc ^ 2) := by ring
      _ = dMin ^ (2 * L) * (∏ l : Fin L, pNorm l ^ 2) *
            (hNorm 0 ^ 2 * ∏ l : Fin L, hNorm l.succ ^ 2) := by rw [hshift]
      _ = dMin ^ (2 * L) * hNorm 0 ^ 2 *
            ((∏ l : Fin L, pNorm l ^ 2) * (∏ l : Fin L, hNorm l.succ ^ 2)) := by ring
  have hcs_prod :
      ∏ l : Fin L, |fVal l| ^ 2 ≤ ∏ l : Fin L, (pNorm l * hNorm l.succ) ^ 2 := by
    refine Finset.prod_le_prod₀ (fun l _ => by positivity) fun l _ => ?_
    exact pow_le_pow_left₀ (abs_nonneg _) (hCS l) 2
  have hprod_f :
      dMin ^ (2 * L) * hNorm 0 ^ 2 * ∏ l : Fin L, |fVal l| ^ 2 ≤ ∏ k : Fin (L + 1), T k := by
    calc dMin ^ (2 * L) * hNorm 0 ^ 2 * ∏ l : Fin L, |fVal l| ^ 2
        ≤ dMin ^ (2 * L) * hNorm 0 ^ 2 * ∏ l : Fin L, (pNorm l * hNorm l.succ) ^ 2 :=
          mul_le_mul_of_nonneg_left hcs_prod (by positivity)
      _ = hNorm (Fin.last L) ^ 2 *
            ∏ l : Fin L, (dMin ^ 2 * pNorm l ^ 2 * hNorm l.castSucc ^ 2) := hrearrange.symm
      _ ≤ ∏ k : Fin (L + 1), T k := hprod_lower
  -- Apply weighted AM–GM with uniform weight `w = 1 / (L + 1)`
  let N : ℝ := ((L + 1 : ℕ) : ℝ)
  have hNpos : 0 < N := by positivity
  have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin (L + 1))), (0 : ℝ) ≤ 1 / N := fun _ _ =>
    by positivity
  have hw_sum : ∑ _k : Fin (L + 1), (1 / N) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hNpos)
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (L + 1)))
    (fun _ => 1 / N) T hw_nonneg hw_sum (fun k _ => hT_nonneg k)
  have hgeom : ∏ k : Fin (L + 1), T k ^ (1 / N) = (∏ k : Fin (L + 1), T k) ^ (1 / N) := by
    rw [Real.finsetProd_rpow _ _ (fun k _ => hT_nonneg k)]
  have harith : ∑ k : Fin (L + 1), (1 / N) * T k = (∑ k : Fin (L + 1), T k) / N := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  rw [hgeom, harith] at hamgm
  have hrpow :
      (dMin ^ (2 * L) * hNorm 0 ^ 2 * ∏ l : Fin L, |fVal l| ^ 2) ^ (1 / N) ≤
        (∏ k : Fin (L + 1), T k) ^ (1 / N) :=
    Real.rpow_le_rpow (by positivity) hprod_f (by positivity)
  have hfinal := le_trans hrpow hamgm
  rw [le_div_iff₀ hNpos] at hfinal
  linarith


/-- **Prop P3(b) (Exact Polarization Decoupling)**:
At every layer, the sibling outer-product sum `p₁ h₁ᵀ + p₂ h₂ᵀ` splits into `q₊ u₊ᵀ + q₋ u₋ᵀ`
with exact zero cross-terms between the coarse-sibling sum `(+)` and fine-sibling difference `(-)`. -/
theorem exact_polarization_decoupling {m₁ m₂ : ℕ}
    (p1 p2 : Fin m₁ → ℝ) (h1 h2 : Fin m₂ → ℝ) (i : Fin m₁) (j : Fin m₂) :
    p1 i * h1 j + p2 i * h2 j =
      ((p1 i + p2 i) / Real.sqrt 2) * ((h1 j + h2 j) / Real.sqrt 2) +
      ((p1 i - p2 i) / Real.sqrt 2) * ((h1 j - h2 j) / Real.sqrt 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [h2ne]
  rw [h2]
  ring


/-- **Prop P4(a) (Box-Free Global Loss-Energy Weight Ceiling)**:
Given any finite-step trajectory with `L(t + 1) - L(t) ≤ -η ‖g(t)‖_F² + err(t)` and `L(N) ≥ 0`,
telescoping and Cauchy–Schwarz give the global Frobenius ceiling
`‖W(N) - W(0)‖_F² ≤ η · N · (L(0) + ∑_{t < N} err(t))`,
which permits `O(1)` feature learning without any small perturbation box. -/
theorem global_energy_ceiling {d : ℕ} (W g : ℕ → Fin d → ℝ)
    (L err : ℕ → ℝ) {η : ℝ} (hη : 0 ≤ η) (N : ℕ)
    (hstep : ∀ t j, W (t + 1) j = W t j - η * g t j)
    (hL_nonneg : 0 ≤ L N)
    (hdesc : ∀ t < N, L (t + 1) - L t ≤ -η * (∑ j : Fin d, g t j ^ 2) + err t) :
    ∑ j : Fin d, (W N j - W 0 j) ^ 2 ≤
      η * (N : ℝ) * (L 0 + ∑ t ∈ Finset.range N, err t) := by
  -- Step 1: Telescope the loss inequality to bound `η ∑_{t < N} ‖g(t)‖_F²`
  have htele :
      L N - L 0 ≤
        -η * (∑ t ∈ Finset.range N, ∑ j : Fin d, g t j ^ 2) +
          ∑ t ∈ Finset.range N, err t := by
    have hsum :
        ∑ t ∈ Finset.range N, (L (t + 1) - L t) ≤
          ∑ t ∈ Finset.range N, (-η * (∑ j : Fin d, g t j ^ 2) + err t) :=
      Finset.sum_le_sum fun t ht => hdesc t (Finset.mem_range.mp ht)
    rw [Finset.sum_range_sub L N, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum
  have henergy :
      η * (∑ t ∈ Finset.range N, ∑ j : Fin d, g t j ^ 2) ≤
        L 0 + ∑ t ∈ Finset.range N, err t := by
    linarith
  -- Step 2: Cauchy–Schwarz across the `N` time steps for each coordinate `j`
  have hcs_coord : ∀ j : Fin d,
      (W N j - W 0 j) ^ 2 ≤ η ^ 2 * (N : ℝ) * ∑ t ∈ Finset.range N, g t j ^ 2 := by
    intro j
    rw [weight_displacement_eq_neg_sum W g η hstep N j]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun _ => (1 : ℝ)) (fun t => g t j)
    have h1 : (∑ t ∈ Finset.range N, g t j) ^ 2 ≤
        (N : ℝ) * ∑ t ∈ Finset.range N, g t j ^ 2 := by
      simpa using hcs
    have h2 : (-η * ∑ t ∈ Finset.range N, g t j) ^ 2 =
        η ^ 2 * (∑ t ∈ Finset.range N, g t j) ^ 2 := by ring
    rw [h2]
    have hη2 : 0 ≤ η ^ 2 := by positivity
    calc η ^ 2 * (∑ t ∈ Finset.range N, g t j) ^ 2
        ≤ η ^ 2 * ((N : ℝ) * ∑ t ∈ Finset.range N, g t j ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hη2
      _ = η ^ 2 * (N : ℝ) * ∑ t ∈ Finset.range N, g t j ^ 2 := by ring
  have hsum_j :
      ∑ j : Fin d, (W N j - W 0 j) ^ 2 ≤
        η ^ 2 * (N : ℝ) * ∑ t ∈ Finset.range N, ∑ j : Fin d, g t j ^ 2 := by
    calc ∑ j : Fin d, (W N j - W 0 j) ^ 2
        ≤ ∑ j : Fin d, (η ^ 2 * (N : ℝ) * ∑ t ∈ Finset.range N, g t j ^ 2) :=
          Finset.sum_le_sum fun j _ => hcs_coord j
      _ = η ^ 2 * (N : ℝ) * ∑ j : Fin d, ∑ t ∈ Finset.range N, g t j ^ 2 := by
          rw [← Finset.mul_sum]
      _ = η ^ 2 * (N : ℝ) * ∑ t ∈ Finset.range N, ∑ j : Fin d, g t j ^ 2 := by
          rw [Finset.sum_comm]
  have hfac :
      η ^ 2 * (N : ℝ) * ∑ t ∈ Finset.range N, ∑ j : Fin d, g t j ^ 2 =
        η * (N : ℝ) * (η * ∑ t ∈ Finset.range N, ∑ j : Fin d, g t j ^ 2) := by ring
  rw [hfac] at hsum_j
  exact le_trans hsum_j (mul_le_mul_of_nonneg_left henergy (by positivity))

/-- **Prop P4(b) (Automatic Finite-Step `η²`-Dissipation Floor / Anti-Gradient-Flow)**:
Any finite-horizon trajectory with nonzero net weight motion automatically satisfies the
second-order finite-step dissipation lower bound
`‖W(N) - W(0)‖_F² / N ≤ ∑_{t < N} η² ‖g(t)‖_F²`. -/
theorem finite_step_dissipation_floor {d : ℕ} (W g : ℕ → Fin d → ℝ) (η : ℝ)
    {N : ℕ} (hN : 0 < N)
    (hstep : ∀ t j, W (t + 1) j = W t j - η * g t j) :
    (∑ j : Fin d, (W N j - W 0 j) ^ 2) / (N : ℝ) ≤
      ∑ t ∈ Finset.range N, η ^ 2 * ∑ j : Fin d, g t j ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_le_iff₀ hNpos]
  have hcs_coord : ∀ j : Fin d,
      (W N j - W 0 j) ^ 2 ≤ (N : ℝ) * ∑ t ∈ Finset.range N, η ^ 2 * g t j ^ 2 := by
    intro j
    rw [weight_displacement_eq_neg_sum W g η hstep N j]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun _ => (1 : ℝ)) (fun t => g t j)
    have h1 : (∑ t ∈ Finset.range N, g t j) ^ 2 ≤
        (N : ℝ) * ∑ t ∈ Finset.range N, g t j ^ 2 := by
      simpa using hcs
    have h2 : (-η * ∑ t ∈ Finset.range N, g t j) ^ 2 =
        η ^ 2 * (∑ t ∈ Finset.range N, g t j) ^ 2 := by ring
    rw [h2, ← Finset.mul_sum]
    calc η ^ 2 * (∑ t ∈ Finset.range N, g t j) ^ 2
        ≤ η ^ 2 * ((N : ℝ) * ∑ t ∈ Finset.range N, g t j ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (N : ℝ) * (η ^ 2 * ∑ t ∈ Finset.range N, g t j ^ 2) := by ring
  calc ∑ j : Fin d, (W N j - W 0 j) ^ 2
      ≤ ∑ j : Fin d, ((N : ℝ) * ∑ t ∈ Finset.range N, η ^ 2 * g t j ^ 2) :=
        Finset.sum_le_sum fun j _ => hcs_coord j
    _ = (N : ℝ) * ∑ j : Fin d, ∑ t ∈ Finset.range N, η ^ 2 * g t j ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (N : ℝ) * ∑ t ∈ Finset.range N, ∑ j : Fin d, η ^ 2 * g t j ^ 2 := by
        rw [Finset.sum_comm]
    _ = (∑ t ∈ Finset.range N, η ^ 2 * ∑ j : Fin d, g t j ^ 2) * (N : ℝ) := by
        rw [mul_comm]
        congr 1
        refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm

/-- **Vector Finite-Width Affine Nonlinearity Floor** across all `(M2)` mother wavelets. -/
theorem _root_.Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.OrderKJetMotherWavelet.vector_affine_nonlinearity_floor
    (W : OrderKJetMotherWavelet) {m : ℕ} (hm : 0 < m)
    (z α β : Fin m → ℝ) (A : Finset (Fin m)) {c_act : ℝ} (hc : 0 < c_act)
    (hA : ∀ i ∈ A, z i ∈ W.S_active) (hcard : c_act * (m : ℝ) ≤ (A.card : ℝ)) :
    let C_floor := c_act * W.κ_wave ^ 2 / (((W.k_star : ℝ) + 1) * (Nat.choose (2 * W.k_star) W.k_star : ℝ))
    0 < C_floor ∧ C_floor ≤ (1 / (((W.k_star : ℝ) + 1) * (m : ℝ))) *
      ∑ i : Fin m, ∑ r ∈ Finset.range (W.k_star + 1),
        (W.σ (z i + (r : ℝ) * W.h) - (α i * (z i + (r : ℝ) * W.h) + β i)) ^ 2 := by
  intro C_floor
  have hbinom_pos : (0 : ℝ) < (Nat.choose (2 * W.k_star) W.k_star : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < (W.k_star : ℝ) + 1 := by positivity
  have hκ_pos := W.hκ_pos
  refine ⟨by dsimp [C_floor]; positivity, ?_⟩
  let S : Fin m → ℝ := fun i =>
    ∑ r ∈ Finset.range (W.k_star + 1), (W.σ (z i + (r : ℝ) * W.h) - (α i * (z i + (r : ℝ) * W.h) + β i)) ^ 2
  have hS_A : ∀ i ∈ A, W.κ_wave ^ 2 / (Nat.choose (2 * W.k_star) W.k_star : ℝ) ≤ S i := fun i hi =>
    Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet.m2_active_affine_stencil_floor W (hA i hi) (α i) (β i)
  have hsumA : (c_act * (m : ℝ)) * (W.κ_wave ^ 2 / (Nat.choose (2 * W.k_star) W.k_star : ℝ)) ≤ ∑ i : Fin m, S i :=
    calc (c_act * (m : ℝ)) * (W.κ_wave ^ 2 / (Nat.choose (2 * W.k_star) W.k_star : ℝ))
        ≤ (A.card : ℝ) * (W.κ_wave ^ 2 / (Nat.choose (2 * W.k_star) W.k_star : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ ∑ i ∈ A, S i := by simpa using Finset.sum_le_sum hS_A
      _ ≤ ∑ i : Fin m, S i := Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc C_floor = (1 / (((W.k_star : ℝ) + 1) * (m : ℝ))) *
        ((c_act * (m : ℝ)) * (W.κ_wave ^ 2 / (Nat.choose (2 * W.k_star) W.k_star : ℝ))) := by
        dsimp [C_floor]; field_simp [hm_pos.ne', hk_pos.ne', hbinom_pos.ne']
    _ ≤ (1 / (((W.k_star : ℝ) + 1) * (m : ℝ))) * ∑ i : Fin m, S i := mul_le_mul_of_nonneg_left hsumA (by positivity)

end
end
end Paper.Chapters.AppA_SupportingLemmas.NonlinearitySelfBoost
