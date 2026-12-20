module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.SecantJetAgreement`

Rock 4b: Exact Pointwise Chain-Rule Slope Agreement (`JM_2` `O(h^2)`, `C^{1,1}` `O(h)`, and `ReLU / JM_3`
off-crease exactness + finite-step switching crease carry).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_add_le)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobSq_nonneg)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge (frob_add_le frob_smul)
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Rock 4b: Exact Pointwise Slope Agreement (`JM_2` `O(h^2)` & `ReLU / JM_3` Crease Carry) -/

/-- **Smooth `C^{2,1}` (`tanh`, etc.) Symmetric Secant `O(h^2)` Agreement with Exact Pointwise Slope**:
purely algebraic (limit-free) second-order cancellation on the three stencil evaluations
`y_0 = σ z`, `y_plus = σ (z + h)`, `y_minus = σ (z - h)`: whenever local quadratic Taylor
remainders satisfy `|y_plus - (y_0 + g * h + (1 / 2) * g2 * h ^ 2)| ≤ (L_3 / 6) * h ^ 3` and
`|y_minus - (y_0 - g * h + (1 / 2) * g2 * h ^ 2)| ≤ (L_3 / 6) * h ^ 3`, the symmetric discrete-jet
secant `(y_plus - y_minus) / (2 * h)` (`= symSecant σ h z`) satisfies
`|(y_plus - y_minus) / (2 * h) - g| ≤ (L_3 / 6) * h ^ 2`.
(Contrast general `C^{1,1}` below, which yields `O(h)`.) -/
theorem symmetric_secant_slope_c21_o_h_sq (y_0 y_plus y_minus g g2 L_3 h : ℝ)
    (hh : 0 < h) (_hL3 : 0 ≤ L_3)
    (hplus : |y_plus - (y_0 + g * h + (1 / 2) * g2 * h ^ 2)| ≤ (L_3 / 6) * h ^ 3)
    (hminus : |y_minus - (y_0 - g * h + (1 / 2) * g2 * h ^ 2)| ≤ (L_3 / 6) * h ^ 3) :
    |(y_plus - y_minus) / (2 * h) - g| ≤ (L_3 / 6) * h ^ 2 := by
  have h2h : 0 < 2 * h := by linarith
  let r_p : ℝ := y_plus - (y_0 + g * h + (1 / 2) * g2 * h ^ 2)
  let r_m : ℝ := y_minus - (y_0 - g * h + (1 / 2) * g2 * h ^ 2)
  have hrew : (y_plus - y_minus) / (2 * h) - g = (r_p - r_m) / (2 * h) := by
    dsimp [r_p, r_m]; field_simp [hh.ne']; ring
  rw [hrew, abs_div, abs_of_pos h2h, div_le_iff₀ h2h]
  have htri : |r_p - r_m| ≤ |r_p| + |r_m| := abs_sub r_p r_m
  have hmul : (L_3 / 6) * h ^ 2 * (2 * h) = (L_3 / 6) * h ^ 3 + (L_3 / 6) * h ^ 3 := by ring
  linarith [htri, hplus, hminus, hmul]

/-- **Smooth `C^{1,1}` Symmetric Secant `O(h)` Agreement with Exact Pointwise Slope**:
purely algebraic first-order agreement under linear Taylor remainders `≤ (L_2 / 2) * h ^ 2` on
`y_0 = σ z`, `y_plus = σ (z + h)`, `y_minus = σ (z - h)`. -/
theorem symmetric_secant_slope_c11_o_h (y_0 y_plus y_minus g L_2 h : ℝ)
    (hh : 0 < h) (_hL2 : 0 ≤ L_2)
    (hplus : |y_plus - (y_0 + g * h)| ≤ (L_2 / 2) * h ^ 2)
    (hminus : |y_minus - (y_0 - g * h)| ≤ (L_2 / 2) * h ^ 2) :
    |(y_plus - y_minus) / (2 * h) - g| ≤ (L_2 / 2) * h := by
  have h2h : 0 < 2 * h := by linarith
  let r_p : ℝ := y_plus - (y_0 + g * h)
  let r_m : ℝ := y_minus - (y_0 - g * h)
  have hrew : (y_plus - y_minus) / (2 * h) - g = (r_p - r_m) / (2 * h) := by
    dsimp [r_p, r_m]; field_simp [hh.ne']; ring
  rw [hrew, abs_div, abs_of_pos h2h, div_le_iff₀ h2h]
  have htri : |r_p - r_m| ≤ |r_p| + |r_m| := abs_sub r_p r_m
  have hmul : (L_2 / 2) * h * (2 * h) = (L_2 / 2) * h ^ 2 + (L_2 / 2) * h ^ 2 := by ring
  linarith [htri, hplus, hminus, hmul]

/-- Exact complementarity characterization of the positive part (`ReLU`, `JM_3`):
`IsPositivePart u y` holds iff `y = max 0 u` (pure polynomial/order complementarity, zero concrete
activation syntax). -/
def IsPositivePart (u y : ℝ) : Prop :=
  0 ≤ y ∧ u ≤ y ∧ y * (y - u) = 0

/-- Exact Clarke / pointwise chain-rule subdifferential characterization of `ReLU` (`JM_3`):
`g_sub = 1` for `z > 0`, `g_sub = 0` for `z < 0`, and `g_sub ∈ [0, 1]` at the crease origin `z = 0`
(strictly covering `1_{z > 0}` and every subgradient tie-breaking convention at `z = 0`). -/
def IsPositivePartSubgrad (z g_sub : ℝ) : Prop :=
  0 ≤ g_sub ∧ g_sub ≤ 1 ∧ (0 < z → g_sub = 1) ∧ (z < 0 → g_sub = 0)

private lemma isPositivePart_eq_self {u y : ℝ} (h : IsPositivePart u y) (hu : 0 ≤ u) : y = u := by
  rcases mul_eq_zero.mp h.2.2 with hy0 | hyu
  · linarith [h.1, h.2.1]
  · linarith

private lemma isPositivePart_eq_zero {u y : ℝ} (h : IsPositivePart u y) (hu : u ≤ 0) : y = 0 := by
  rcases mul_eq_zero.mp h.2.2 with hy0 | hyu
  · exact hy0
  · linarith [h.1, h.2.1]

/-- **`ReLU` (`JM_3`) Exact Off-Crease Agreement with Exact Pointwise Slope**:
for every `h > 0` and every `z` outside the `|z| ≤ h` crease band (`|z| > h`), any `ReLU` stencil
pair `y_plus = (z + h)_+`, `y_minus = (z - h)_+` and any pointwise subgradient `g_sub ∈ ∂ReLU(z)`
satisfy exact equality `(y_plus - y_minus) / (2 * h) = g_sub` (`= 1_{z > 0}`). -/
theorem relu_symmetric_secant_exact_subgradient_off_crease (z h y_plus y_minus g_sub : ℝ)
    (hh : 0 < h) (hoff : h < |z|)
    (hp : IsPositivePart (z + h) y_plus) (hm : IsPositivePart (z - h) y_minus)
    (hg : IsPositivePartSubgrad z g_sub) :
    (y_plus - y_minus) / (2 * h) = g_sub := by
  rcases lt_abs.mp hoff with hpos | hneg
  · have hz_pos : 0 < z := by linarith
    rw [isPositivePart_eq_self hp (by linarith), isPositivePart_eq_self hm (by linarith),
      hg.2.2.1 hz_pos]
    field_simp [hh.ne']; ring
  · have hz_neg : z < 0 := by linarith
    rw [isPositivePart_eq_zero hp (by linarith), isPositivePart_eq_zero hm (by linarith),
      hg.2.2.2 hz_neg]
    simp

/-- **`ReLU` (`JM_3`) Crease-Band Bounds & Exact Finite-Step Switching Carry (`jet2`)**:
for every `h > 0` and every `z : ℝ`, any `ReLU` stencil `(y_0, y_plus, y_minus) = (z_+, (z+h)_+, (z-h)_+)`
and any pointwise subgradient `g_sub ∈ ∂ReLU(z)` satisfy:
1. `(y_plus - y_minus) / (2 * h) ∈ [0, 1]`,
2. the single-neuron crease-band discrepancy `|(y_plus - y_minus) / (2 * h) - g_sub| ≤ 1`,
3. the discrete 2-jet `y_plus - 2 * y_0 + y_minus` equals the exact hat switching carry
   `(h - |z|)_+` (`IsPositivePart (h - |z|) (y_plus - 2 * y_0 + y_minus)`, matching Theorem 18.6),
4. strictly inside the crease `|z| < h`, `(y_plus - y_minus) / (2 * h) = (z + h) / (2 * h) ∈ (0, 1)`
   and `y_plus - 2 * y_0 + y_minus = h - |z| > 0`, whereas off the open crease `h ≤ |z|`,
   `y_plus - 2 * y_0 + y_minus = 0`. -/
theorem relu_symmetric_secant_crease_bounds_and_carry (z h y_0 y_plus y_minus g_sub : ℝ)
    (hh : 0 < h)
    (h0 : IsPositivePart z y_0) (hp : IsPositivePart (z + h) y_plus)
    (hm : IsPositivePart (z - h) y_minus) (hg : IsPositivePartSubgrad z g_sub) :
    (0 ≤ (y_plus - y_minus) / (2 * h) ∧ (y_plus - y_minus) / (2 * h) ≤ 1) ∧
    |(y_plus - y_minus) / (2 * h) - g_sub| ≤ 1 ∧
    IsPositivePart (h - |z|) (y_plus - 2 * y_0 + y_minus) ∧
    (|z| < h →
      (y_plus - y_minus) / (2 * h) = (z + h) / (2 * h) ∧
      0 < (y_plus - y_minus) / (2 * h) ∧ (y_plus - y_minus) / (2 * h) < 1 ∧
      y_plus - 2 * y_0 + y_minus = h - |z| ∧ 0 < y_plus - 2 * y_0 + y_minus) ∧
    (h ≤ |z| → y_plus - 2 * y_0 + y_minus = 0) := by
  have h2h : 0 < 2 * h := by linarith
  have hsec_bounds : 0 ≤ (y_plus - y_minus) / (2 * h) ∧ (y_plus - y_minus) / (2 * h) ≤ 1 := by
    have hdiff_bounds : 0 ≤ y_plus - y_minus ∧ y_plus - y_minus ≤ 2 * h := by
      rcases le_total 0 (z + h) with hzp | hzp <;> rcases le_total 0 (z - h) with hzm | hzm
      · rw [isPositivePart_eq_self hp hzp, isPositivePart_eq_self hm hzm]; constructor <;> linarith
      · rw [isPositivePart_eq_self hp hzp, isPositivePart_eq_zero hm hzm]; constructor <;> linarith
      · linarith
      · rw [isPositivePart_eq_zero hp hzp, isPositivePart_eq_zero hm hzm]; constructor <;> linarith
    exact ⟨div_nonneg hdiff_bounds.1 h2h.le, (div_le_iff₀ h2h).mpr (by linarith [hdiff_bounds.2])⟩
  have hdisc : |(y_plus - y_minus) / (2 * h) - g_sub| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hsec_bounds.1, hsec_bounds.2, hg.1, hg.2.1]
  have hjet_eq_in : |z| ≤ h → y_plus - 2 * y_0 + y_minus = h - |z| := fun hle => by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hle
    rw [isPositivePart_eq_self hp (by linarith), isPositivePart_eq_zero hm (by linarith)]
    rcases le_total 0 z with hz | hz
    · rw [isPositivePart_eq_self h0 hz, abs_of_nonneg hz]; ring
    · rw [isPositivePart_eq_zero h0 hz, abs_of_nonpos hz]; ring
  have hjet_eq_out : h ≤ |z| → y_plus - 2 * y_0 + y_minus = 0 := fun hge => by
    rcases le_abs.mp hge with hpos | hneg
    · rw [isPositivePart_eq_self hp (by linarith), isPositivePart_eq_self h0 (by linarith),
        isPositivePart_eq_self hm (by linarith)]; ring
    · rw [isPositivePart_eq_zero hp (by linarith), isPositivePart_eq_zero h0 (by linarith),
        isPositivePart_eq_zero hm (by linarith)]; ring
  have hjet_pospart : IsPositivePart (h - |z|) (y_plus - 2 * y_0 + y_minus) := by
    rcases le_total |z| h with hle | hge
    · rw [hjet_eq_in hle]; exact ⟨by linarith, le_rfl, by ring⟩
    · rw [hjet_eq_out hge]; exact ⟨le_rfl, by linarith, by ring⟩
  refine ⟨hsec_bounds, hdisc, hjet_pospart, fun hlt => ?_, hjet_eq_out⟩
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hlt
  have heq : (y_plus - y_minus) / (2 * h) = (z + h) / (2 * h) := by
    rw [isPositivePart_eq_self hp (by linarith), isPositivePart_eq_zero hm (by linarith), sub_zero]
  have hcarry : y_plus - 2 * y_0 + y_minus = h - |z| := hjet_eq_in hlt.le
  refine ⟨heq, ?_, ?_, hcarry, by linarith⟩
  · rw [heq]; exact div_pos (by linarith) h2h
  · rw [heq, div_lt_one h2h]; linarith

/-- Empirical Layer-1 weight gradient matrix `(1 / N) ∑_s (g_slope s j * upstream s j) * X s r`
parameterized by an arbitrary per-sample per-neuron activation slope field `g_slope`. -/
def layer1SlopeGrad {N m d : ℕ}
    (g_slope : Fin N → Fin m → ℝ) (upstream : Fin N → Fin m → ℝ) (X : Fin N → Fin d → ℝ) :
    Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun j r => (1 / (N : ℝ)) * ∑ s : Fin N, (g_slope s j * upstream s j) * X s r

private lemma frobSq_outer_eq {m d : ℕ} (u : Fin m → ℝ) (v : Fin d → ℝ) :
    frobSq (Matrix.of fun j r => u j * v r) = vecNormSq u * vecNormSq v := by
  unfold frobSq vecNormSq
  simp only [Matrix.of_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

lemma frob_sum_finset_le {m d : ℕ} {ι : Type*} (S : Finset ι)
    (F : ι → Matrix (Fin m) (Fin d) ℝ) :
    Real.sqrt (frobSq (∑ s ∈ S, F s)) ≤ ∑ s ∈ S, Real.sqrt (frobSq (F s)) := by
  classical
  refine Finset.induction_on S (by simp [frobSq]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (frob_add_le (F a) (∑ b ∈ s, F b)).trans (add_le_add_right ih _)

/-- **Layer-1 Discrete-Jet vs. Pointwise Chain-Rule Slope Gradient Discrepancy Bridge**:
for arbitrary `N ≥ 1` samples, `m` neurons, input dimension `d`, pure `L^2(μ)` input energy
`(1 / N) ∑_s ‖X s‖^2 ≤ R_X^2` and upstream energy `(1 / N) ∑_s ‖upstream s‖^2 ≤ U_l2^2`
(ZERO all-neuron `ℓ_∞` caps), decomposing neurons on each sample `s` into a crease-band set
`S_crease s` of size `≤ K_crease` (slope error `≤ δ_crease`, mean-square crease upstream energy
`≤ K_crease * u_crease^2`) and off-crease / smooth neurons (slope error `≤ δ_slope`), bounds the
exact Frobenius-norm discrepancy between the discrete-jet and pointwise chain-rule Layer-1 gradients.
In particular, `δ_slope = 0` and `K_crease = 0` yields exact matrix equality (`0` discrepancy). -/
theorem slope_vs_discrete_jet_gradient_discrepancy {N m d K_crease : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Fin d → ℝ) (upstream d_jet d_auto : Fin N → Fin m → ℝ)
    (S_crease : Fin N → Finset (Fin m))
    {δ_slope δ_crease U_l2 u_crease R_X : ℝ}
    (hδ_slope : 0 ≤ δ_slope) (hδ_crease : 0 ≤ δ_crease)
    (hU_l2_nn : 0 ≤ U_l2) (hu_crease_nn : 0 ≤ u_crease) (hRX_nn : 0 ≤ R_X)
    (hX_l2 : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ R_X ^ 2)
    (hU_l2 : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (upstream s) ≤ U_l2 ^ 2)
    (hU_crease : (1 / (N : ℝ)) * ∑ s : Fin N, ∑ j ∈ S_crease s, (upstream s j) ^ 2 ≤
      (K_crease : ℝ) * u_crease ^ 2)
    (hoff : ∀ s : Fin N, ∀ j : Fin m, j ∉ S_crease s → |d_jet s j - d_auto s j| ≤ δ_slope)
    (hon : ∀ s : Fin N, ∀ j ∈ S_crease s, |d_jet s j - d_auto s j| ≤ δ_crease) :
    let G_jet := layer1SlopeGrad d_jet upstream X
    let G_slope := layer1SlopeGrad d_auto upstream X
    Real.sqrt (frobSq (G_jet - G_slope)) ≤
      Real.sqrt (δ_slope ^ 2 * U_l2 ^ 2 + δ_crease ^ 2 * (K_crease : ℝ) * u_crease ^ 2) * R_X ∧
    Real.sqrt (frobSq (G_jet - G_slope)) ≤
      (δ_slope * U_l2 + δ_crease * Real.sqrt (K_crease : ℝ) * u_crease) * R_X ∧
    (δ_slope = 0 → K_crease = 0 → G_jet = G_slope) := by
  intro G_jet G_slope
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let e : Fin N → Fin m → ℝ := fun s j => (d_jet s j - d_auto s j) * upstream s j
  let M : Fin N → Matrix (Fin m) (Fin d) ℝ := fun s => Matrix.of fun j r => e s j * X s r
  have hdiff_eq : G_jet - G_slope = (1 / (N : ℝ)) • ∑ s : Fin N, M s := by
    ext j r
    simp only [G_jet, G_slope, layer1SlopeGrad, M, e, Matrix.sub_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  have hfrob_M : ∀ s : Fin N, Real.sqrt (frobSq (M s)) = vecNorm (e s) * vecNorm (X s) := fun s => by
    dsimp [M]
    rw [frobSq_outer_eq (e s) (X s), Real.sqrt_mul (vecNormSq_nonneg _)]
    rfl
  have htri : Real.sqrt (frobSq (G_jet - G_slope)) ≤
      (1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (e s) * vecNorm (X s) := by
    rw [hdiff_eq, frob_smul, abs_of_pos (one_div_pos.mpr hN_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hN_pos.le)
    refine (frob_sum_finset_le Finset.univ M).trans_eq ?_
    exact Finset.sum_congr rfl fun s _ => hfrob_M s
  have hcs_sq : ((1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (e s) * vecNorm (X s)) ^ 2 ≤
      ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (e s)) *
        ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun s => vecNorm (e s)) (fun s => vecNorm (X s))
    simp_rw [sq_vecNorm] at hcs
    have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (1 / (N : ℝ)))
    calc ((1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (e s) * vecNorm (X s)) ^ 2
        = (1 / (N : ℝ)) ^ 2 * (∑ s : Fin N, vecNorm (e s) * vecNorm (X s)) ^ 2 := by ring
      _ ≤ (1 / (N : ℝ)) ^ 2 * ((∑ s : Fin N, vecNormSq (e s)) * (∑ s : Fin N, vecNormSq (X s))) := hmul
      _ = ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (e s)) *
            ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s)) := by ring
  have he_sample : ∀ s : Fin N, vecNormSq (e s) ≤
      δ_slope ^ 2 * vecNormSq (upstream s) +
        δ_crease ^ 2 * ∑ j ∈ S_crease s, (upstream s j) ^ 2 := fun s => by
    unfold vecNormSq
    have hsplit : ∑ j : Fin m, (e s j) ^ 2 =
        (∑ j ∈ S_crease s, (e s j) ^ 2) + (∑ j ∈ (Finset.univ \ S_crease s), (e s j) ^ 2) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext j; simp
    rw [hsplit]
    have hon_sum : ∑ j ∈ S_crease s, (e s j) ^ 2 ≤
        δ_crease ^ 2 * ∑ j ∈ S_crease s, (upstream s j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      dsimp [e]; rw [mul_pow]
      have hsq : (d_jet s j - d_auto s j) ^ 2 ≤ δ_crease ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hon s j hj) 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hoff_sum : ∑ j ∈ (Finset.univ \ S_crease s), (e s j) ^ 2 ≤
        δ_slope ^ 2 * ∑ j : Fin m, (upstream s j) ^ 2 := by
      calc ∑ j ∈ (Finset.univ \ S_crease s), (e s j) ^ 2
          ≤ ∑ j ∈ (Finset.univ \ S_crease s), δ_slope ^ 2 * (upstream s j) ^ 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hnot : j ∉ S_crease s := (Finset.mem_sdiff.mp hj).2
            dsimp [e]; rw [mul_pow]
            have hsq : (d_jet s j - d_auto s j) ^ 2 ≤ δ_slope ^ 2 := by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hoff s j hnot) 2
            exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ ≤ ∑ j : Fin m, δ_slope ^ 2 * (upstream s j) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (sq_nonneg _) (sq_nonneg _)
        _ = δ_slope ^ 2 * ∑ j : Fin m, (upstream s j) ^ 2 := (Finset.mul_sum ..).symm
    linarith
  have he_avg : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (e s) ≤
      δ_slope ^ 2 * U_l2 ^ 2 + δ_crease ^ 2 * (K_crease : ℝ) * u_crease ^ 2 := by
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => he_sample s
    have hmul := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hN_pos.le)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add] at hmul
    have h1 : (1 / (N : ℝ)) * (δ_slope ^ 2 * ∑ s : Fin N, vecNormSq (upstream s)) ≤
        δ_slope ^ 2 * U_l2 ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hU_l2 (sq_nonneg δ_slope)
      linarith [show (1 / (N : ℝ)) * (δ_slope ^ 2 * ∑ s : Fin N, vecNormSq (upstream s)) =
        δ_slope ^ 2 * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (upstream s)) by ring]
    have h2 : (1 / (N : ℝ)) * (δ_crease ^ 2 * ∑ s : Fin N, ∑ j ∈ S_crease s, (upstream s j) ^ 2) ≤
        δ_crease ^ 2 * (K_crease : ℝ) * u_crease ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hU_crease (sq_nonneg δ_crease)
      linarith [show (1 / (N : ℝ)) * (δ_crease ^ 2 * ∑ s : Fin N, ∑ j ∈ S_crease s, (upstream s j) ^ 2) =
        δ_crease ^ 2 * ((1 / (N : ℝ)) * ∑ s : Fin N, ∑ j ∈ S_crease s, (upstream s j) ^ 2) by ring,
        show δ_crease ^ 2 * ((K_crease : ℝ) * u_crease ^ 2) =
          δ_crease ^ 2 * (K_crease : ℝ) * u_crease ^ 2 by ring]
    linarith
  have hB_nn : 0 ≤ δ_slope ^ 2 * U_l2 ^ 2 + δ_crease ^ 2 * (K_crease : ℝ) * u_crease ^ 2 := by
    positivity
  have hprod_le : ((1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (e s) * vecNorm (X s)) ^ 2 ≤
      (δ_slope ^ 2 * U_l2 ^ 2 + δ_crease ^ 2 * (K_crease : ℝ) * u_crease ^ 2) * R_X ^ 2 :=
    hcs_sq.trans (mul_le_mul he_avg hX_l2
      (mul_nonneg (one_div_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun s _ => vecNormSq_nonneg _)) hB_nn)
  have hsqrt_bound : Real.sqrt (frobSq (G_jet - G_slope)) ≤
      Real.sqrt (δ_slope ^ 2 * U_l2 ^ 2 + δ_crease ^ 2 * (K_crease : ℝ) * u_crease ^ 2) * R_X := by
    have havg_nn : 0 ≤ (1 / (N : ℝ)) * ∑ s : Fin N, vecNorm (e s) * vecNorm (X s) :=
      mul_nonneg (one_div_nonneg.mpr hN_pos.le)
        (Finset.sum_nonneg fun s _ => mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
    have hrt := Real.sqrt_le_sqrt hprod_le
    rw [Real.sqrt_sq havg_nn, Real.sqrt_mul hB_nn, Real.sqrt_sq hRX_nn] at hrt
    exact htri.trans hrt
  have hlin_bound : Real.sqrt (frobSq (G_jet - G_slope)) ≤
      (δ_slope * U_l2 + δ_crease * Real.sqrt (K_crease : ℝ) * u_crease) * R_X := by
    have hrad : Real.sqrt (δ_slope ^ 2 * U_l2 ^ 2 + δ_crease ^ 2 * (K_crease : ℝ) * u_crease ^ 2) ≤
        δ_slope * U_l2 + δ_crease * Real.sqrt (K_crease : ℝ) * u_crease := by
      have hsq : δ_slope ^ 2 * U_l2 ^ 2 + δ_crease ^ 2 * (K_crease : ℝ) * u_crease ^ 2 ≤
          (δ_slope * U_l2 + δ_crease * Real.sqrt (K_crease : ℝ) * u_crease) ^ 2 := by
        have hK_nn : (0 : ℝ) ≤ (K_crease : ℝ) := Nat.cast_nonneg _
        have hcross : 0 ≤ 2 * (δ_slope * U_l2) * (δ_crease * Real.sqrt (K_crease : ℝ) * u_crease) := by
          positivity
        have hsqK : (δ_crease * Real.sqrt (K_crease : ℝ) * u_crease) ^ 2 =
            δ_crease ^ 2 * (K_crease : ℝ) * u_crease ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hK_nn]
        nlinarith [hcross, hsqK]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    exact hsqrt_bound.trans (mul_le_mul_of_nonneg_right hrad hRX_nn)
  refine ⟨hsqrt_bound, hlin_bound, fun hδ0 hK0 => ?_⟩
  have hzero_sqrt : Real.sqrt (frobSq (G_jet - G_slope)) ≤ 0 := by
    simpa [hδ0, hK0] using hlin_bound
  have hzero_sq : frobSq (G_jet - G_slope) = 0 := by
    have hnn := frobSq_nonneg (G_jet - G_slope)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hzero_sqrt 2
    rw [Real.sq_sqrt hnn] at hsq
    linarith
  ext j r
  have hterm0 : ((G_jet - G_slope) j r) ^ 2 ≤ 0 := by
    have hrow : ∑ r' : Fin d, ((G_jet - G_slope) j r') ^ 2 ≤ frobSq (G_jet - G_slope) :=
      Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun r' _ => sq_nonneg _) (Finset.mem_univ j)
    have hcell : ((G_jet - G_slope) j r) ^ 2 ≤ ∑ r' : Fin d, ((G_jet - G_slope) j r') ^ 2 :=
      Finset.single_le_sum (fun r' _ => sq_nonneg _) (Finset.mem_univ r)
    linarith
  have hsub0 : G_jet j r - G_slope j r = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hterm0 (sq_nonneg _))
  linarith

/-- **Smooth `C^{2,1}` (`tanh`, etc.) Layer-1 Pointwise Slope vs. Discrete-Jet `O(h^2)` Gradient Discrepancy**:
specializes `slope_vs_discrete_jet_gradient_discrepancy` via `symmetric_secant_slope_c21_o_h_sq`
(`S_crease = ∅`, `K_crease = 0`) on the stencil evaluations `y_0 s j = σ (Z s j)`,
`y_plus s j = σ (Z s j + h)`, `y_minus s j = σ (Z s j - h)`, proving
`‖G_jet - G_slope‖_F ≤ ((L_3 / 6) * h ^ 2) * U_l2 * R_X`. -/
theorem slope_vs_discrete_jet_gradient_smooth_jm2_o_h_sq {N m d : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Fin d → ℝ) (y_0 y_plus y_minus upstream g_deriv g2 : Fin N → Fin m → ℝ)
    {L_3 h U_l2 R_X : ℝ} (hh : 0 < h) (hL3 : 0 ≤ L_3) (hU_l2_nn : 0 ≤ U_l2) (hRX_nn : 0 ≤ R_X)
    (hX_l2 : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ R_X ^ 2)
    (hU_l2 : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (upstream s) ≤ U_l2 ^ 2)
    (hplus : ∀ s : Fin N, ∀ j : Fin m,
      |y_plus s j - (y_0 s j + g_deriv s j * h + (1 / 2) * g2 s j * h ^ 2)| ≤ (L_3 / 6) * h ^ 3)
    (hminus : ∀ s : Fin N, ∀ j : Fin m,
      |y_minus s j - (y_0 s j - g_deriv s j * h + (1 / 2) * g2 s j * h ^ 2)| ≤ (L_3 / 6) * h ^ 3) :
    Real.sqrt (frobSq (layer1SlopeGrad (fun s j => (y_plus s j - y_minus s j) / (2 * h)) upstream X -
      layer1SlopeGrad g_deriv upstream X)) ≤ ((L_3 / 6) * h ^ 2) * U_l2 * R_X := by
  have hbr := slope_vs_discrete_jet_gradient_discrepancy (K_crease := 0) hN X upstream
    (fun s j => (y_plus s j - y_minus s j) / (2 * h)) g_deriv (fun _ => ∅)
    (by positivity : 0 ≤ (L_3 / 6) * h ^ 2) zero_le_one hU_l2_nn le_rfl hRX_nn
    hX_l2 hU_l2 (by simp)
    (fun s j _ => symmetric_secant_slope_c21_o_h_sq (y_0 s j) (y_plus s j) (y_minus s j)
      (g_deriv s j) (g2 s j) L_3 h hh hL3 (hplus s j) (hminus s j))
    (fun _ _ hj => (Finset.notMem_empty _ hj).elim)
  simpa using hbr.2.1

/-- **`ReLU` (`JM_3`) Layer-1 Pointwise Slope vs. Discrete-Jet Exact Off-Crease + Finite-Crease Carry Bridge**:
for any `ReLU` stencil evaluations `(y_0, y_plus, y_minus)` satisfying `IsPositivePart` and any
pointwise subgradient field `g_sub` satisfying `IsPositivePartSubgrad`, decomposes neurons into the crease
band `S_crease s = {j | |Z s j| ≤ h}` and off-crease neurons (`|Z s j| > h`, where
`(y_plus - y_minus) / (2 * h) = g_sub` and `y_plus - 2 * y_0 + y_minus = 0`), yielding
`‖G_jet - G_slope‖_F ≤ √K_crease * u_crease * R_X` and exact equality when `K_crease = 0`. -/
theorem slope_vs_discrete_jet_gradient_relu_crease_carry {N m d K_crease : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Fin d → ℝ) (Z y_0 y_plus y_minus upstream g_sub : Fin N → Fin m → ℝ)
    {h U_l2 u_crease R_X : ℝ} (hh : 0 < h) (hU_l2_nn : 0 ≤ U_l2) (hu_crease_nn : 0 ≤ u_crease)
    (hRX_nn : 0 ≤ R_X)
    (hX_l2 : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ R_X ^ 2)
    (hU_l2 : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (upstream s) ≤ U_l2 ^ 2)
    (hU_crease : (1 / (N : ℝ)) * ∑ s : Fin N,
      ∑ j ∈ (Finset.univ.filter fun j : Fin m => |Z s j| ≤ h), (upstream s j) ^ 2 ≤
        (K_crease : ℝ) * u_crease ^ 2)
    (hrelu : ∀ s : Fin N, ∀ j : Fin m,
      IsPositivePart (Z s j) (y_0 s j) ∧
      IsPositivePart (Z s j + h) (y_plus s j) ∧
      IsPositivePart (Z s j - h) (y_minus s j) ∧
      IsPositivePartSubgrad (Z s j) (g_sub s j)) :
    let G_jet := layer1SlopeGrad (fun s j => (y_plus s j - y_minus s j) / (2 * h)) upstream X
    let G_slope := layer1SlopeGrad g_sub upstream X
    Real.sqrt (frobSq (G_jet - G_slope)) ≤ Real.sqrt (K_crease : ℝ) * u_crease * R_X ∧
    (K_crease = 0 → G_jet = G_slope) ∧
    (∀ s : Fin N, ∀ j : Fin m, h < |Z s j| →
      (y_plus s j - y_minus s j) / (2 * h) = g_sub s j ∧
      y_plus s j - 2 * y_0 s j + y_minus s j = 0) ∧
    (∀ s : Fin N, ∀ j : Fin m, |Z s j| < h →
      y_plus s j - 2 * y_0 s j + y_minus s j = h - |Z s j| ∧
      0 < y_plus s j - 2 * y_0 s j + y_minus s j) := by
  intro G_jet G_slope
  let S_cr : Fin N → Finset (Fin m) := fun s => Finset.univ.filter fun j : Fin m => |Z s j| ≤ h
  have hbr := slope_vs_discrete_jet_gradient_discrepancy (K_crease := K_crease) hN X upstream
    (fun s j => (y_plus s j - y_minus s j) / (2 * h)) g_sub S_cr
    le_rfl zero_le_one hU_l2_nn hu_crease_nn hRX_nn hX_l2 hU_l2 hU_crease
    (fun s j hj => by
      have hgt : h < |Z s j| := lt_of_not_ge (fun hle => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩))
      obtain ⟨_, hp, hm, hg⟩ := hrelu s j
      rw [relu_symmetric_secant_exact_subgradient_off_crease (Z s j) h (y_plus s j) (y_minus s j)
        (g_sub s j) hh hgt hp hm hg, sub_self, abs_zero])
    (fun s j _ => by
      obtain ⟨h0, hp, hm, hg⟩ := hrelu s j
      exact (relu_symmetric_secant_crease_bounds_and_carry (Z s j) h (y_0 s j) (y_plus s j)
        (y_minus s j) (g_sub s j) hh h0 hp hm hg).2.1)
  refine ⟨by simpa using hbr.2.1, fun hK0 => hbr.2.2 rfl hK0, fun s j hgt => ?_, fun s j hlt => ?_⟩
  · obtain ⟨h0, hp, hm, hg⟩ := hrelu s j
    exact ⟨relu_symmetric_secant_exact_subgradient_off_crease (Z s j) h (y_plus s j) (y_minus s j)
        (g_sub s j) hh hgt hp hm hg,
      (relu_symmetric_secant_crease_bounds_and_carry (Z s j) h (y_0 s j) (y_plus s j)
        (y_minus s j) (g_sub s j) hh h0 hp hm hg).2.2.2.2 hgt.le⟩
  · obtain ⟨h0, hp, hm, hg⟩ := hrelu s j
    have hcr := (relu_symmetric_secant_crease_bounds_and_carry (Z s j) h (y_0 s j) (y_plus s j)
      (y_minus s j) (g_sub s j) hh h0 hp hm hg).2.2.2.1 hlt
    exact ⟨hcr.2.2.2.1, hcr.2.2.2.2⟩


end
end Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
