module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
public import Paper.Library.CoherentFitting.SpacetimeClosure.TwoPhaseJetRatchetClosure
public import Paper.Library.RatchetFlow.HyperbolicCoupled.EulerEqualRateCore
public import Paper.Chapters.AppA_SupportingLemmas.TwoPhaseJetClosure
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.ElementaryExpBounds
public import Paper.Library.Common.SchurLDLTAlgebra
public import Paper.Library.Common.SchurSandwichAMGM
import Mathlib.Tactic

/-!
# `UnfrozenEulerRatchetClosure`

Unfrozen discrete-time Euler contraction, decoupled-stencil Phase-Ib ratchet closure (with full
Phase-I/II outlier cardinality bounds, all-step `SL_r` Borel-shear invariance, and pure-polynomial
Matrix AM–GM via `SchurSandwichAMGM.poly_amgm_fin`), and bounded non-homogeneous `(1 + Λ_log)⁻²`
quadratic step-ceiling converse (`0 sorry`).
-/

@[expose] public section
namespace Paper.Chapters.Ch15_SpacetimeRatchetClosure.UnfrozenEulerRatchetClosure

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.TwoPhaseJetRatchetClosure
open Paper.Library.RatchetFlow.HyperbolicCoupled.EulerEqualRateCore
open Paper.Chapters.AppA_SupportingLemmas.TwoPhaseJetClosure
open Paper.Library.Common.LinearAlgebra
open Paper.Library.Common.ElementaryExpBounds
open Paper.Library.Common.SchurLDLTAlgebra
open Paper.Library.Common.SchurSandwichAMGM

export Paper.Library.RatchetFlow.HyperbolicCoupled.EulerEqualRateCore
  (activeBatchGradVec twoLayerRectifier binaryLogisticPairLoss antipodalPairResidualFor
   antipodalEqualRateTrajFor rademacher_two_class_init_prob_ge)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — `1`-Homogeneous `unitRamp` Euler Contraction & Equal-Rate Closure -/

/-- Two-layer scalar `unitRamp` network `∑_j w₂_j * unitRamp (w₁_j ⬝ᵥ x)`. -/
abbrev twoLayerUnitRamp {m d : ℕ} (w₁ : Fin m → Fin d → ℝ) (w₂ : Fin m → ℝ) (x : Fin d → ℝ) : ℝ :=
  twoLayerRectifier unitRamp w₁ w₂ x

/-- Full-batch binary logistic residuals on the antipodal pair `(μ, -μ)`. -/
abbrev antipodalPairResidual {m d : ℕ} (μ : Fin d → ℝ) (w₁ : Fin m → Fin d → ℝ) (w₂ : Fin m → ℝ) : Fin 2 → ℝ :=
  antipodalPairResidualFor unitRamp μ w₁ w₂

/-- Exact `1:1` equal-rate discrete CE-SGD trajectory on the antipodal two-layer `unitRamp` net. -/
abbrev antipodalEqualRateTraj {m d : ℕ} (η : ℝ) (μ : Fin d → ℝ)
    (w₁₀ : Fin m → Fin d → ℝ) (w₂₀ : Fin m → ℝ) : ℕ → (Fin m → Fin d → ℝ) × (Fin m → ℝ) :=
  antipodalEqualRateTrajFor unitRamp η μ w₁₀ w₂₀

/-- **Theorem 1 (`two_layer_homogeneous_relu_euler_contraction_and_equal_rate_closure`)**:
Exact discrete Euler imbalance identity (with nonnegative Cauchy–Schwarz Lagrange defect vanishing
on collinear updates), parallel-projection contraction, and exact `1:1` equal-rate antipodal
two-class `unitRamp` arrival (`G_+`, `G_-` invariant, cross-silent, loss `≤ ε_goal`). -/
theorem two_layer_homogeneous_relu_euler_contraction_and_equal_rate_closure
    {m d : ℕ} (η : ℝ) (w₁_u : Fin d → ℝ) (w₂_u : ℝ) (u μ : Fin d → ℝ)
    (w₁₀ : Fin m → Fin d → ℝ) (w₂₀ : Fin m → ℝ)
    {ε_goal : ℝ} (hμ : 0 < vecNormSq μ) (hη0 : 0 < η) (hη_step : η * vecNorm μ ≤ 2) (hε : 0 < ε_goal)
    (hGpos : ∃ j : Fin m, 0 < w₂₀ j ∧ 0 < w₁₀ j ⬝ᵥ μ)
    (hGneg : ∃ j : Fin m, w₂₀ j < 0 ∧ w₁₀ j ⬝ᵥ μ < 0) :
    let w₁' : Fin d → ℝ := w₁_u - η • (w₂_u • u)
    let w₂' : ℝ := w₂_u - η * (w₁_u ⬝ᵥ u)
    let defect := vecNormSq w₁_u * vecNormSq u - (w₁_u ⬝ᵥ u) ^ 2
    (w₂' ^ 2 - vecNormSq w₁' = (1 - η ^ 2 * vecNormSq u) * (w₂_u ^ 2 - vecNormSq w₁_u) - η ^ 2 * defect ∧
      0 ≤ defect ∧
      (defect = 0 → w₂' ^ 2 - vecNormSq w₁' = (1 - η ^ 2 * vecNormSq u) * (w₂_u ^ 2 - vecNormSq w₁_u)) ∧
      (defect = 0 → η ^ 2 * vecNormSq u ≤ 1 → |w₂' ^ 2 - vecNormSq w₁'| ≤ |w₂_u ^ 2 - vecNormSq w₁_u|) ∧
      (∀ c : ℝ, let u_par := c • μ; let w₁p := w₁_u - η • (w₂_u • u_par); let w₂p := w₂_u - η * (w₁_u ⬝ᵥ u_par)
        w₂p ^ 2 - (w₁p ⬝ᵥ μ) ^ 2 / vecNormSq μ = (1 - η ^ 2 * vecNormSq u_par) * (w₂_u ^ 2 - (w₁_u ⬝ᵥ μ) ^ 2 / vecNormSq μ))) ∧
    (let traj := antipodalEqualRateTraj η μ w₁₀ w₂₀;
      (∀ t : ℕ, ∀ j : Fin m,
        (0 < w₂₀ j → 0 < w₁₀ j ⬝ᵥ μ → 0 < (traj t).2 j ∧ 0 < (traj t).1 j ⬝ᵥ μ ∧ unitRamp ((traj t).1 j ⬝ᵥ (-μ)) = 0) ∧
        (w₂₀ j < 0 → w₁₀ j ⬝ᵥ μ < 0 → (traj t).2 j < 0 ∧ (traj t).1 j ⬝ᵥ μ < 0 ∧ unitRamp ((traj t).1 j ⬝ᵥ μ) = 0)) ∧
      (∀ t : ℕ, twoLayerUnitRamp (traj t).1 (traj t).2 μ ≤ twoLayerUnitRamp (traj (t + 1)).1 (traj (t + 1)).2 μ ∧
        twoLayerUnitRamp (traj (t + 1)).1 (traj (t + 1)).2 (-μ) ≤ twoLayerUnitRamp (traj t).1 (traj t).2 (-μ)) ∧
      (∃ T : ℕ, ∀ t : ℕ, T ≤ t → binaryLogisticPairLoss (twoLayerUnitRamp (traj t).1 (traj t).2 μ)
        (twoLayerUnitRamp (traj t).1 (traj t).2 (-μ)) ≤ ε_goal)) :=
  euler_imbalance_contraction_and_antipodal_closure
    (σ := unitRamp) (fun _ hz => max_eq_right hz) (fun _ hz => max_eq_left hz)
    η w₁_u w₂_u u μ w₁₀ w₂₀ hμ hη0 hη_step hε hGpos hGneg

/-- Global Lipschitz bound on a two-layer `unitRamp` network and AM–GM energy ceiling. -/
lemma twoLayerUnitRamp_lipschitz {m d : ℕ} (w₁ : Fin m → Fin d → ℝ) (w₂ : Fin m → ℝ)
    (x x₀ : Fin d → ℝ) :
    let L_lip : ℝ := ∑ j : Fin m, |w₂ j| * vecNorm (w₁ j)
    |twoLayerUnitRamp w₁ w₂ x - twoLayerUnitRamp w₁ w₂ x₀| ≤ L_lip * vecNorm (x - x₀) ∧
      L_lip ≤ (1 / 2) * ∑ j : Fin m, (w₂ j ^ 2 + vecNormSq (w₁ j)) :=
  twoLayerRectifier_lipschitz (fun a b => by
    unfold unitRamp
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
      simp only [max_eq_right, max_eq_left, ha, hb] <;>
      exact abs_le.mpr ⟨by linarith [neg_le_abs (a - b), le_abs_self (a - b)],
        by linarith [neg_le_abs (a - b), le_abs_self (a - b)]⟩) w₁ w₂ x x₀

/-- **Theorem 1b (`equal_rate_relu_macroscopic_ball_test_enclosure`)**:
End-to-end `t = 0 → unseen macroscopic ball` test-margin enclosure along the exact `1:1`
equal-rate antipodal two-layer `unitRamp` CE-SGD trajectory (`0` phase switching, `0` hidden-layer
freeze ball), combining `two_layer_homogeneous_relu_euler_contraction_and_equal_rate_closure`,
exact transverse-weight invariance, the AM–GM Lipschitz ceiling, and the aligned/specialized
exact margin-to-Lipschitz identity `f(μ) - f(-μ) = L_lip(t) ‖μ‖₂` (`r_b = Θ(‖μ‖₂)`). -/
theorem equal_rate_relu_macroscopic_ball_test_enclosure
    {m d : ℕ} (η : ℝ) (μ : Fin d → ℝ) (w₁₀ : Fin m → Fin d → ℝ) (w₂₀ : Fin m → ℝ)
    {γ_tr : ℝ} (hμ : 0 < vecNormSq μ) (hη0 : 0 < η) (hη_step : η * vecNorm μ ≤ 2) (hγ_tr : 0 < γ_tr)
    (hGpos : ∃ j : Fin m, 0 < w₂₀ j ∧ 0 < w₁₀ j ⬝ᵥ μ)
    (hGneg : ∃ j : Fin m, w₂₀ j < 0 ∧ w₁₀ j ⬝ᵥ μ < 0) :
    let traj := antipodalEqualRateTraj η μ w₁₀ w₂₀
    let L_lip : ℕ → ℝ := fun t => ∑ j : Fin m, |(traj t).2 j| * vecNorm ((traj t).1 j)
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      γ_tr ≤ twoLayerUnitRamp (traj t).1 (traj t).2 μ ∧
      γ_tr ≤ -(twoLayerUnitRamp (traj t).1 (traj t).2 (-μ)) ∧
      (∀ j : Fin m, (∀ v : Fin d → ℝ, v ⬝ᵥ μ = 0 → (traj t).1 j ⬝ᵥ v = w₁₀ j ⬝ᵥ v) ∧
        (traj t).1 j - (((traj t).1 j ⬝ᵥ μ) / vecNormSq μ) • μ =
          w₁₀ j - ((w₁₀ j ⬝ᵥ μ) / vecNormSq μ) • μ) ∧
      0 < L_lip t ∧
      L_lip t ≤ (1 / 2) * ∑ j : Fin m, ((traj t).2 j ^ 2 + vecNormSq ((traj t).1 j)) ∧
      (∀ γ_test r_b : ℝ, γ_test ≤ γ_tr → 0 ≤ r_b →
        (r_b ≤ (γ_tr - γ_test) / L_lip t ↔ L_lip t * r_b ≤ γ_tr - γ_test) ∧
        (L_lip t * r_b ≤ γ_tr - γ_test →
          ∀ x : Fin d → ℝ,
            (vecNorm (x - μ) ≤ r_b → γ_test ≤ twoLayerUnitRamp (traj t).1 (traj t).2 x) ∧
            (vecNorm (x + μ) ≤ r_b → γ_test ≤ -(twoLayerUnitRamp (traj t).1 (traj t).2 x)))) ∧
      ((∃ c₀ : Fin m → ℝ, ∀ j : Fin m,
          w₁₀ j = c₀ j • μ ∧ ((0 ≤ w₂₀ j ∧ 0 ≤ c₀ j) ∨ (w₂₀ j ≤ 0 ∧ c₀ j ≤ 0))) →
        twoLayerUnitRamp (traj t).1 (traj t).2 μ + (-(twoLayerUnitRamp (traj t).1 (traj t).2 (-μ))) =
          L_lip t * vecNorm μ) := by
  intro traj L_lip
  let ε_goal : ℝ := Real.log (1 + Real.exp (-γ_tr)) / 2
  have hε : 0 < ε_goal := by
    dsimp [ε_goal]; linarith [Real.log_pos (by linarith [Real.exp_pos (-γ_tr)] : 1 < 1 + Real.exp (-γ_tr))]
  obtain ⟨_, _, ⟨T, hT⟩⟩ := (two_layer_homogeneous_relu_euler_contraction_and_equal_rate_closure
    η (0 : Fin d → ℝ) 0 0 μ w₁₀ w₂₀ hμ hη0 hη_step hε hGpos hGneg).2
  have hμμ : μ ⬝ᵥ μ = vecNormSq μ := Finset.sum_congr rfl fun _ _ => (sq _).symm
  have hμn : 0 < vecNorm μ := Real.sqrt_pos.mpr hμ
  refine ⟨T, fun t ht => ?_⟩
  have hloss : Real.log (1 + Real.exp (-(twoLayerUnitRamp (traj t).1 (traj t).2 μ))) +
      Real.log (1 + Real.exp (twoLayerUnitRamp (traj t).1 (traj t).2 (-μ))) ≤
      Real.log (1 + Real.exp (-γ_tr)) := by
    have h := hT t ht; unfold binaryLogisticPairLoss at h; dsimp [ε_goal] at h; linarith
  have hmargin : ∀ u : ℝ, Real.log (1 + Real.exp (-u)) ≤ Real.log (1 + Real.exp (-γ_tr)) → γ_tr ≤ u := fun u hu => by
    have h1 := Real.exp_le_exp.mpr hu; rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at h1
    linarith [Real.exp_le_exp.mp (by linarith : Real.exp (-u) ≤ Real.exp (-γ_tr))]
  have hfp := hmargin (twoLayerUnitRamp (traj t).1 (traj t).2 μ)
    (by linarith [Real.log_pos (by linarith [Real.exp_pos (twoLayerUnitRamp (traj t).1 (traj t).2 (-μ))] : 1 < 1 + Real.exp (twoLayerUnitRamp (traj t).1 (traj t).2 (-μ)))])
  have hfn := hmargin (-(twoLayerUnitRamp (traj t).1 (traj t).2 (-μ)))
    (by rw [neg_neg]; linarith [Real.log_pos (by linarith [Real.exp_pos (-(twoLayerUnitRamp (traj t).1 (traj t).2 μ))] : 1 < 1 + Real.exp (-(twoLayerUnitRamp (traj t).1 (traj t).2 μ)))])
  have htrans : ∀ j : Fin m, (∀ v : Fin d → ℝ, v ⬝ᵥ μ = 0 → (traj t).1 j ⬝ᵥ v = w₁₀ j ⬝ᵥ v) ∧
      (traj t).1 j - (((traj t).1 j ⬝ᵥ μ) / vecNormSq μ) • μ = w₁₀ j - ((w₁₀ j ⬝ᵥ μ) / vecNormSq μ) • μ := by
    intro j; obtain ⟨α, hα⟩ := antipodalEqualRateTrajFor_span_mu (σ := unitRamp) η μ w₁₀ w₂₀ t j
    refine ⟨fun v hv => by rw [hα, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm μ v, hv]; ring, ?_⟩
    rw [hα, add_dotProduct, smul_dotProduct, smul_eq_mul, hμμ]
    have hsc : (w₁₀ j ⬝ᵥ μ + α * vecNormSq μ) / vecNormSq μ = w₁₀ j ⬝ᵥ μ / vecNormSq μ + α := by field_simp [hμ.ne']
    rw [hsc]; ext i; simp; ring
  have hL_pos : 0 < L_lip t := by
    have h0 : twoLayerUnitRamp (traj t).1 (traj t).2 0 = 0 := by
      simp [twoLayerUnitRamp, twoLayerRectifier, unitRamp]
    have hlip0 := (twoLayerUnitRamp_lipschitz (traj t).1 (traj t).2 μ 0).1
    rw [h0, sub_zero, sub_zero] at hlip0
    nlinarith [(le_abs_self _).trans hlip0]
  refine ⟨hfp, hfn, htrans, hL_pos, (twoLayerUnitRamp_lipschitz (traj t).1 (traj t).2 μ μ).2,
    fun γ_test r_b _ _ => ⟨le_div_iff₀' hL_pos, fun hrb x => ⟨fun hx => ?_, fun hx => ?_⟩⟩, ?_⟩
  · have hbd := (twoLayerUnitRamp_lipschitz (traj t).1 (traj t).2 x μ).1.trans
      ((mul_le_mul_of_nonneg_left hx hL_pos.le).trans hrb)
    linarith [(abs_le.mp hbd).1]
  · have hl := (twoLayerUnitRamp_lipschitz (traj t).1 (traj t).2 x (-μ)).1
    rw [sub_neg_eq_add] at hl
    have hbd := hl.trans ((mul_le_mul_of_nonneg_left hx hL_pos.le).trans hrb)
    linarith [(abs_le.mp hbd).2]
  · rintro ⟨c₀, hc₀⟩
    dsimp [twoLayerUnitRamp, twoLayerRectifier, L_lip]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨c, hc, hs⟩ := antipodalEqualRateTrajFor_aligned_sign (σ := unitRamp) hη0 μ w₁₀ w₂₀ j (hc₀ j).1 (hc₀ j).2 t
    have hvn : vecNorm (c • μ) = |c| * vecNorm μ := by
      unfold vecNorm vecNormSq; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    have hwc : (traj t).2 j * c = |(traj t).2 j| * |c| := by
      rcases hs with ⟨hw, hc'⟩ | ⟨hw, hc'⟩
      · rw [abs_of_nonneg hw, abs_of_nonneg hc']
      · rw [abs_of_nonpos hw, abs_of_nonpos hc']; ring
    have hramp : unitRamp (c * vecNormSq μ) - unitRamp (-(c * vecNormSq μ)) = c * vecNormSq μ := by
      unfold unitRamp; rcases le_or_gt (c * vecNormSq μ) 0 with hz | hz
      · rw [max_eq_right hz, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hz.le, max_eq_right (by linarith)]; ring
    rw [hc, smul_dotProduct, smul_eq_mul, dotProduct_neg, smul_dotProduct, smul_eq_mul, hμμ, hvn]
    calc (traj t).2 j * unitRamp (c * vecNormSq μ) + -((traj t).2 j * unitRamp (-(c * vecNormSq μ)))
        = (traj t).2 j * (unitRamp (c * vecNormSq μ) - unitRamp (-(c * vecNormSq μ))) := by ring
      _ = (traj t).2 j * c * vecNormSq μ := by rw [hramp]; ring
      _ = |(traj t).2 j| * |c| * vecNorm μ ^ 2 := by rw [hwc, sq_vecNorm]
      _ = |(traj t).2 j| * (|c| * vecNorm μ) * vecNorm μ := by ring

/-! ## Section 2 — Decoupled-Stencil Alignment, Matrix AM–GM & Phase-Ib Unfrozen Ratchet Closure -/

private lemma prod_le_prod_nn {n : ℕ} {f g : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    ∏ i : Fin n, f i ≤ ∏ i : Fin n, g i := by
  have h : ∀ s : Finset (Fin n), ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := fun s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      simp only [Finset.prod_cons]
      exact mul_le_mul (hfg a) ih (Finset.prod_nonneg fun i _ => hf i) ((hf a).trans (hfg a))
  exact h Finset.univ

private lemma posDef_det_le_prod_diag : ∀ {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ},
    M.PosDef → M.det ≤ ∏ i : Fin r, M i i
  | 0, _, _ => by simp
  | _ + 1, M, hM => by
      have hMs : Mᵀ = M := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
      have h0 : 0 < M 0 0 := posDef_diag_gt hM 0
      rw [schur_det_step hMs h0.ne', Fin.prod_univ_succ]
      refine mul_le_mul_of_nonneg_left ((posDef_det_le_prod_diag (schurStep_pd hM h0)).trans ?_) h0.le
      exact prod_le_prod_nn (fun i => (posDef_diag_gt (schurStep_pd hM h0) i).le) fun i => by
        simpa [subMat, dotProduct, Matrix.mulVec, Pi.single_apply] using
          schurStep_quad_le_subMat hMs h0 (Pi.single i 1)

/-- Pure-polynomial Matrix AM–GM (`det M ≤ (tr M / r)^r`) for `PosDef` real matrices (`1 ≤ r`),
derived from `SchurSandwichAMGM.poly_amgm_fin` and `SchurLDLTAlgebra` (zero eigenvalues, zero `rpow`). -/
lemma posDef_det_le_trace_div_pow {r : ℕ} (hr : 1 ≤ r) {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosDef) :
    (r : ℝ) ^ r * M.det ≤ (Matrix.trace M) ^ r ∧ M.det ≤ (Matrix.trace M / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (r : ℝ) ^ r * M.det ≤ (Matrix.trace M) ^ r :=
    (mul_le_mul_of_nonneg_left (posDef_det_le_prod_diag hM) (pow_nonneg hr_pos.le r)).trans
      (by simpa [Matrix.trace, Matrix.diag] using
        poly_amgm_fin (fun i : Fin r => M i i) fun i => (posDef_diag_gt hM i).le)
  exact ⟨h1, by rw [div_pow, le_div_iff₀ (pow_pos hr_pos r), mul_comm]; exact h1⟩

/-- Decoupled backward secant bounds hold for any `h_back > 0`, independent of `Act.h`. -/
lemma symSecant_bounds_any_scale (Act : OrderKJetMotherWavelet) {h_back : ℝ} (hh : 0 < h_back) (z : ℝ) :
    0 ≤ symSecant Act.σ h_back z ∧ symSecant Act.σ h_back z ≤ Act.L_σ := by
  have h2h : 0 < 2 * h_back := by linarith
  refine ⟨div_nonneg (sub_nonneg.mpr (Act.hσ_mono _ _ (by linarith))) h2h.le, (div_le_iff₀ h2h).mpr ?_⟩
  have hab := Act.hσ_lip (z + h_back) (z - h_back)
  rw [show (z + h_back) - (z - h_back) = 2 * h_back by ring, abs_of_pos h2h] at hab
  exact (le_abs_self _).trans hab

/-- On piecewise-linear `unitRamp` chambers away from the kink, `symSecant` is exact for all `h_back > 0`. -/
lemma unitRamp_decoupled_chamber_exact {h_back z : ℝ} (hh : 0 < h_back) :
    (h_back < z → symSecant unitRamp h_back z = 1) ∧ (z < -h_back → symSecant unitRamp h_back z = 0) :=
  ⟨fun _ => by unfold symSecant unitRamp; rw [max_eq_left (by linarith), max_eq_left (by linarith)]; field_simp [hh.ne']; ring,
   fun _ => by unfold symSecant unitRamp; rw [max_eq_right (by linarith), max_eq_right (by linarith)]; simp⟩

/-- Doubly `SL_r`-shear-invariant pairing determinant `det((V A)ᵀ (H B)) = det(Vᵀ H)`. -/
lemma pairing_det_sl_shear_invariant {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    (A B : Matrix (Fin r) (Fin r) ℝ) (hA : A.det = 1) (hB : B.det = 1) :
    pairing (V * A) (H * B) = Aᵀ * pairing V H * B ∧ (pairing (V * A) (H * B)).det = (pairing V H).det := by
  have hm : pairing (V * A) (H * B) = Aᵀ * pairing V H * B := by
    unfold pairing; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  exact ⟨hm, by rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hA, hB, one_mul, mul_one]⟩

/-- First-order decoupled forward/backward alignment bound eliminating adverse drift. -/
lemma decoupled_stencil_alignment_bound {n_out n_in : ℕ}
    (J_fwd J_back : Matrix (Fin n_out) (Fin n_in) ℝ) (R : Fin n_out → ℝ) {ε_ally σ_min_R : ℝ} (hε : 0 ≤ ε_ally)
    (hdiff : ∀ v : Fin n_in → ℝ, vecNorm ((J_fwd - J_back) *ᵥ v) ≤ ε_ally * vecNorm v) :
    let g := J_backᵀ *ᵥ R
    vecNormSq g - ε_ally * vecNorm R * vecNorm g ≤ R ⬝ᵥ (J_fwd *ᵥ g) ∧
      (0 < σ_min_R → σ_min_R * vecNorm R ≤ vecNorm g → ε_ally ≤ σ_min_R →
        0 ≤ (1 - ε_ally / σ_min_R) * vecNormSq g ∧ (1 - ε_ally / σ_min_R) * vecNormSq g ≤ R ⬝ᵥ (J_fwd *ᵥ g)) ∧
      (J_fwd = J_back → R ⬝ᵥ (J_fwd *ᵥ g) = vecNormSq g ∧ 0 ≤ vecNormSq g) := by
  intro g
  have hsplit : R ⬝ᵥ (J_fwd *ᵥ g) = vecNormSq g + R ⬝ᵥ ((J_fwd - J_back) *ᵥ g) := by
    rw [show J_fwd *ᵥ g = J_back *ᵥ g + (J_fwd - J_back) *ᵥ g by rw [Matrix.sub_mulVec]; abel,
      dotProduct_add, show R ⬝ᵥ (J_back *ᵥ g) = vecNormSq g by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        exact Finset.sum_congr rfl fun _ _ => (sq _).symm]
  have hcs : |R ⬝ᵥ ((J_fwd - J_back) *ᵥ g)| ≤ ε_ally * vecNorm R * vecNorm g :=
    (abs_dot_le_vecNorm_mul R _).trans
      ((mul_le_mul_of_nonneg_left (hdiff g) (vecNorm_nonneg R)).trans_eq (by ring))
  refine ⟨by linarith [(abs_le.mp hcs).1, hsplit], fun hσ hlow hle => ?_, fun hEq => ?_⟩
  · have herr : ε_ally * vecNorm R * vecNorm g ≤ (ε_ally / σ_min_R) * vecNormSq g :=
      (show ε_ally * vecNorm R * vecNorm g = (ε_ally / σ_min_R) * (σ_min_R * vecNorm R) * vecNorm g by
        field_simp [hσ.ne']).le.trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow (div_nonneg hε hσ.le)) (vecNorm_nonneg g)).trans_eq
          (by rw [mul_assoc, ← sq, sq_vecNorm]))
    exact ⟨mul_nonneg (sub_nonneg.mpr ((div_le_one hσ).mpr hle)) (vecNormSq_nonneg g),
      by linarith [(abs_le.mp hcs).1, hsplit]⟩
  · subst hEq; rw [hsplit, sub_self, Matrix.zero_mulVec, dotProduct_zero, add_zero]
    exact ⟨rfl, vecNormSq_nonneg g⟩

/-- **Theorem 2 (`decoupled_stencil_phase1b_unfrozen_ratchet_closure`)**:
Combines decoupled observation/backward scales (`Act.h` vs. `h_back > 0`), first-order alignment,
all-step `SL_r` Borel-shear invariance of `det(Vᵀ C)`, pure-polynomial Matrix AM–GM
(`det G ≤ (tr G / r)^r` for `1 ≤ r`), Phase-I/II outlier cardinality bounds (`U₁` and `E_l2 / r_act²`),
and Phase-Ib bilateral Loewner ignition via `TwoPhaseJetClosure.unified_two_phase_jet_ratchet_closure`
with zero hidden-freeze ball and zero dead hypotheses. -/
theorem decoupled_stencil_phase1b_unfrozen_ratchet_closure (Act : OrderKJetMotherWavelet)
    {z_2 h_back : ℝ} (hz2 : z_2 ∈ Act.S_active) (hh_back : 0 < h_back)
    {L r r_samp n_out n_in : ℕ} (hr : 1 ≤ r) (m : Fin (L + 1) → ℕ) (T₁ T : ℕ) (hT : T₁ ≤ T)
    (J_fwd J_back : Matrix (Fin n_out) (Fin n_in) ℝ) (R : Fin n_out → ℝ)
    {ε_ally σ_min_R : ℝ} (hε_ally : 0 ≤ ε_ally) (hσR : 0 < σ_min_R) (hally_le : ε_ally ≤ σ_min_R)
    (hdiff : ∀ v : Fin n_in → ℝ, vecNorm ((J_fwd - J_back) *ᵥ v) ≤ ε_ally * vecNorm v)
    (hR_low : σ_min_R * vecNorm R ≤ vecNorm (J_backᵀ *ᵥ R))
    (C : ℕ → ∀ k : Fin (L + 1), Matrix (Fin (m k)) (Fin r) ℝ)
    (V : ℕ → ∀ l : Fin L, Matrix (Fin (m l.succ)) (Fin r) ℝ)
    (z : ℕ → ∀ l : Fin L, Fin r_samp → Fin (m l.succ) → ℝ)
    (K4_phase1 E_l2 : ℕ → Fin L → ℝ) (loss : ℕ → ℝ)
    {ρ₀ δ_G δ_D θ_out c_step κ_read ε_goal : ℝ} {κ_G κ_D : Fin L → ℝ}
    (hρ₀ : 0 < ρ₀) (hδG : 0 < δ_G) (hδD : 0 < δ_D)
    (hθ0 : 0 ≤ θ_out) (hθ1 : θ_out < 1) (hc : 0 < c_step) (hκr : 0 ≤ κ_read) (hε : 0 < ε_goal)
    (hκG : ∀ l, 0 ≤ κ_G l) (hκD : ∀ l, 0 ≤ κ_D l)
    (hIgnite : ∀ l : Fin L, InBilateralLoewnerCone (V T₁ l) (C T₁ l.succ) ρ₀ δ_G δ_D)
    (hStepG : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ δ_G δ_D → RelLower (gram (C t l.succ)) (gram (C (t + 1) l.succ)) (1 + κ_G l))
    (hStepD : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ δ_G δ_D → RelLower (gram (V t l)) (gram (V (t + 1) l)) (1 + κ_D l))
    (hStepAlign : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ δ_G δ_D → ρ₀ ≤ grassmannAlign (V (t + 1) l) (C (t + 1) l.succ))
    (hDescent : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t →
      loss (t + 1) ≤ loss t - c_step * (1 + κ_read) ^ (t - T₁) * (1 - Real.exp (-loss t)) ^ 2) :
    let w_min : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.h)
    let r_act : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.L_σ)
    (∀ z_pt : ℝ, 0 ≤ symSecant Act.σ h_back z_pt ∧ symSecant Act.σ h_back z_pt ≤ Act.L_σ) ∧
    (∀ z_pt : ℝ, h_back < z_pt → symSecant unitRamp h_back z_pt = 1) ∧
    (0 ≤ (1 - ε_ally / σ_min_R) * vecNormSq (J_backᵀ *ᵥ R) ∧
      (1 - ε_ally / σ_min_R) * vecNormSq (J_backᵀ *ᵥ R) ≤ R ⬝ᵥ (J_fwd *ᵥ (J_backᵀ *ᵥ R)) ∧
      (J_fwd = J_back → R ⬝ᵥ (J_fwd *ᵥ (J_backᵀ *ᵥ R)) = vecNormSq (J_backᵀ *ᵥ R))) ∧
    (∀ t, T₁ ≤ t → t ≤ T → ∀ l : Fin L, ∀ A B : Matrix (Fin r) (Fin r) ℝ, A.det = 1 → B.det = 1 →
      (pairing (V t l * A) (C t l.succ * B)).det = (pairing (V t l) (C t l.succ)).det) ∧
    (0 < w_min ∧ 0 < r_act ∧ ∃ r_shift ≤ Act.k_star - 2,
      let z_c : ℝ := z_2 + ((r_shift : ℝ) + 1) * Act.h
      (∀ t ≤ T₁, ∀ l : Fin L, ∑ a : Fin r_samp, ∑ j : Fin (m l.succ), (z t l a j - z_c) ^ 4 ≤ K4_phase1 t l * (m l.succ : ℝ)) →
      (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L, ∀ u : Fin r → ℝ,
        ∑ i : Fin r, ((outlierPairing (V t l) (C t l.succ) (bulkNeurons (z t l) z_c r_act)).mulVec u i) ^ 2 ≤
          θ_out ^ 2 * ∑ i : Fin r, ((pairing (V t l) (C t l.succ)).mulVec u i) ^ 2) →
      (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L,
        ∑ a : Fin r_samp, ∑ j : Fin (m l.succ), (z t l a j - z_c) ^ 2 ≤ E_l2 t l) →
      (∀ t ≤ T₁, ∀ l : Fin L,
        let U₁ := bulkNeurons (z t l) z_c r_act
        ((Finset.univ \ U₁).card : ℝ) ≤ (K4_phase1 t l * (m l.succ : ℝ)) / r_act ^ 4 ∧
          ∀ j ∈ U₁, ∀ a : Fin r_samp, w_min ≤ symSecant Act.σ Act.h (z t l a j)) ∧
      (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L,
        let U := bulkNeurons (z t l) z_c r_act
        InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ δ_G δ_D ∧
          ((Finset.univ \ U).card : ℝ) ≤ E_l2 t l / r_act ^ 2 ∧
          (gram (C t l.succ)).det ≤ (Matrix.trace (gram (C t l.succ)) / (r : ℝ)) ^ r ∧
          (gram (V t l)).det ≤ (Matrix.trace (gram (V t l)) / (r : ℝ)) ^ r ∧
          (1 - θ_out) ^ (2 * r) * ρ₀ * (1 + κ_G l) ^ (r * (t - T₁)) * (1 + κ_D l) ^ (r * (t - T₁)) * δ_G * δ_D ≤
            (pairing (V t l) (C t l.succ) - outlierPairing (V t l) (C t l.succ) U).det ^ 2) ∧
      (loss T₁ - ε_goal ≤ ratchetDropSum (T - T₁) c_step κ_read ε_goal → ∃ t ≤ T, loss t ≤ ε_goal)) := by
  have ha := decoupled_stencil_alignment_bound (σ_min_R := σ_min_R) J_fwd J_back R hε_ally hdiff
  have hrel := ha.2.1 hσR hR_low hally_le
  refine ⟨fun z_pt => symSecant_bounds_any_scale Act hh_back z_pt,
    fun _ hz => (unitRamp_decoupled_chamber_exact hh_back).1 hz,
    ⟨hrel.1, hrel.2, fun hEq => (ha.2.2 hEq).1⟩,
    fun t _ _ l A B hA hB => (pairing_det_sl_shear_invariant (V t l) (C t l.succ) A B hA hB).2, ?_⟩
  obtain ⟨hw, hr_pos, r_shift, hr_le, hU⟩ := unified_two_phase_jet_ratchet_closure Act hz2 m T₁ T hT C V z K4_phase1
    E_l2 loss hρ₀ hδG hδD hθ0 hθ1 hc hκr hε hκG hκD hIgnite hStepG hStepD hStepAlign hDescent
  refine ⟨hw, hr_pos, r_shift, hr_le, fun hP1 hOut hEn => ?_⟩
  obtain ⟨hP1_out, hCone, _, hReach⟩ := hU hP1 hOut hEn
  refine ⟨hP1_out, fun t ht1 ht2 hact l => ?_, hReach⟩
  obtain ⟨hc_t, hcard_t, hdet_t⟩ := hCone t ht1 ht2 hact l
  exact ⟨hc_t, hcard_t,
    (posDef_det_le_trace_div_pow hr hc_t.1).2,
    (posDef_det_le_trace_div_pow hr hc_t.2.1).2,
    hdet_t⟩

/-! ## Section 3 — Bounded Non-Homogeneous `(1 + Λ_log)⁻²` Quadratic Step-Ceiling Converse -/

/-- **Theorem 3 (`bounded_nonhomogeneous_quadratic_step_ceiling_converse`)**:
Derivative-free necessity converse for bounded activations:
1. Readout `L₁` norm necessity `(1 / B_σ) * log (1 / ε_goal - 1) ≤ ∑ j, |w₂ j|` (and pigeonhole unit
   bound for `0 < m`).
2. Global quadratic Bregman upper majorizer `log (1 + exp (-u)) ≤ log 2 - u / 2 + u² / 8` via
   `ElementaryExpBounds.exp_avg_le_exp_half_sq`.
3. Sharp step-size stability ceiling of the **quadratic Bregman upper majorizer** (`f' ≤ 4 ⇔
   η₁ ≤ 8 / (s₀² W_min² ‖x‖²)` — not an overshoot of the decreasing single-point positive-label
   loss `log (1 + exp (-f'))`), paired with **genuine actual-loss overshoot** on the balanced
   opposing-label pair `(x, +1)` and `(x, -1)`: whenever `8 < η₁ s₀² w₂² ‖x‖²` (`4 < f'`),
   `log 2 < 2 < f' / 2 < binaryLogisticPairLoss f' f'`.
4. Substitution `W_min = Λ_log / (m B_σ)` (`1 ≤ Λ_log`) yielding the `32 m² B_σ² / (s₀² ‖x‖² (1 + Λ_log)²)`
   majorizer stability ceiling. -/
theorem bounded_nonhomogeneous_quadratic_step_ceiling_converse
    {σ : ℝ → ℝ} {B_σ s₀ r₀ ε_goal : ℝ} (hBσ : 0 < B_σ) (hs₀ : 0 < s₀)
    (hσ_bd : ∀ z : ℝ, |σ z| ≤ B_σ)
    (hσ_slope : ∀ δ : ℝ, 0 ≤ δ → δ ≤ r₀ → s₀ * δ ≤ σ δ) (hε_pos : 0 < ε_goal) (hε_lt : ε_goal < Real.log 2) :
    (∀ {m d : ℕ} (w₁ : Fin m → Fin d → ℝ) (w₂ : Fin m → ℝ) (x : Fin d → ℝ),
      Real.log (1 + Real.exp (-(∑ j : Fin m, w₂ j * σ (w₁ j ⬝ᵥ x)))) ≤ ε_goal →
        (1 / B_σ) * Real.log (1 / ε_goal - 1) ≤ ∑ j : Fin m, |w₂ j| ∧
        (0 < m → ∃ j : Fin m, (1 / ((m : ℝ) * B_σ)) * Real.log (1 / ε_goal - 1) ≤ |w₂ j|)) ∧
    (∀ u : ℝ, Real.log (1 + Real.exp (-u)) ≤ Real.log 2 - u / 2 + u ^ 2 / 8) ∧
    (∀ {d : ℕ} (w₂ W_min η₁ : ℝ) (x : Fin d → ℝ), 0 < W_min → W_min ≤ w₂ → 0 < vecNormSq x → 0 < η₁ →
      let Δz := (1 / 2) * η₁ * s₀ * w₂ * vecNormSq x; let f' := w₂ * σ Δz
      Δz ≤ r₀ → (1 / 2) * η₁ * s₀ ^ 2 * w₂ ^ 2 * vecNormSq x ≤ f' ∧
        (8 < η₁ * s₀ ^ 2 * w₂ ^ 2 * vecNormSq x →
          4 < f' ∧ Real.log 2 < Real.log 2 - f' / 2 + f' ^ 2 / 8 ∧
          f' / 2 < binaryLogisticPairLoss f' f' ∧ 2 < binaryLogisticPairLoss f' f' ∧
          Real.log 2 < binaryLogisticPairLoss f' f') ∧
        (Real.log 2 - f' / 2 + f' ^ 2 / 8 ≤ Real.log 2 → η₁ ≤ 8 / (s₀ ^ 2 * W_min ^ 2 * vecNormSq x))) ∧
    (∀ {m d : ℕ} (η₁ : ℝ) (x : Fin d → ℝ), 0 < m → 0 < vecNormSq x →
      let Λ_log := Real.log (1 / ε_goal - 1); let W_min := Λ_log / ((m : ℝ) * B_σ)
      1 ≤ Λ_log → η₁ ≤ 8 / (s₀ ^ 2 * W_min ^ 2 * vecNormSq x) →
        η₁ ≤ 32 * (m : ℝ) ^ 2 * B_σ ^ 2 / (s₀ ^ 2 * vecNormSq x * (1 + Λ_log) ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m d w₁ w₂ x hloss
    set f := ∑ j : Fin m, w₂ j * σ (w₁ j ⬝ᵥ x)
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
      rwa [Real.log_exp] at this
    have h1mε : 0 < 1 - ε_goal := sub_pos.mpr (lt_of_lt_of_le hε_lt hlog2)
    have hinv_pos : 0 < 1 / ε_goal - 1 := by
      rw [show 1 / ε_goal - 1 = (1 - ε_goal) / ε_goal by field_simp [hε_pos.ne']]; exact div_pos h1mε hε_pos
    have hexp_le : 1 + Real.exp (-f) ≤ Real.exp ε_goal := by
      have := Real.exp_le_exp.mpr hloss; rwa [Real.exp_log (by positivity)] at this
    have hexp_ub : Real.exp ε_goal ≤ 1 / (1 - ε_goal) := by
      have h1 : 1 - ε_goal ≤ Real.exp (-ε_goal) := by linarith [Real.add_one_le_exp (-ε_goal)]
      rw [Real.exp_neg, le_inv_comm₀ h1mε (Real.exp_pos ε_goal)] at h1; simpa [one_div] using h1
    have hexp_f : 1 / ε_goal - 1 ≤ Real.exp f := by
      have hneg : Real.exp (-f) ≤ (1 / ε_goal - 1)⁻¹ := by
        rw [show (1 / ε_goal - 1)⁻¹ = ε_goal / (1 - ε_goal) by field_simp [hε_pos.ne', h1mε.ne']]
        linarith [show 1 / (1 - ε_goal) - 1 = ε_goal / (1 - ε_goal) by field_simp [h1mε.ne']; ring]
      have h := (le_inv_comm₀ (Real.exp_pos (-f)) hinv_pos).mp hneg
      rwa [Real.exp_neg, inv_inv] at h
    have hf_lb : Real.log (1 / ε_goal - 1) ≤ f := by have := Real.log_le_log hinv_pos hexp_f; rwa [Real.log_exp] at this
    have hf_ub : f ≤ B_σ * ∑ j : Fin m, |w₂ j| :=
      (le_abs_self f).trans ((Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun j => |w₂ j| * B_σ) fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hσ_bd _) (abs_nonneg _)).trans_eq
          (by rw [← Finset.sum_mul, mul_comm]))
    have hL1 : (1 / B_σ) * Real.log (1 / ε_goal - 1) ≤ ∑ j : Fin m, |w₂ j| := by
      rw [one_div_mul_eq_div, div_le_iff₀ hBσ]; linarith
    refine ⟨hL1, fun hm => by
      by_contra hall; push Not at hall
      have hs := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun j _ => hall j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      linarith [show (m : ℝ) * ((1 / ((m : ℝ) * B_σ)) * Real.log (1 / ε_goal - 1)) =
        (1 / B_σ) * Real.log (1 / ε_goal - 1) by field_simp [hm_ne, hBσ.ne']]⟩
  · intro u
    have hfac : 1 + Real.exp (-u) = 2 * Real.exp (-u / 2) * ((Real.exp (u / 2) + Real.exp (-(u / 2))) / 2) := by
      have h1 : Real.exp (-u / 2) * Real.exp (u / 2) = 1 := by
        rw [← Real.exp_add, show -u / 2 + u / 2 = 0 by ring, Real.exp_zero]
      have h2 : Real.exp (-u / 2) * Real.exp (-(u / 2)) = Real.exp (-u) := by rw [← Real.exp_add]; ring_nf
      linarith
    have hle : 1 + Real.exp (-u) ≤ 2 * Real.exp (-u / 2 + u ^ 2 / 8) :=
      hfac.le.trans ((mul_le_mul_of_nonneg_left (exp_avg_le_exp_half_sq (u / 2)) (by positivity)).trans_eq
        (by rw [mul_assoc, ← Real.exp_add]; ring_nf))
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog; linarith
  · intro d w₂ W_min η₁ x hWm hw₂ hx hη Δz f' hΔ_le
    have hw_pos : 0 < w₂ := lt_of_lt_of_le hWm hw₂
    have hf_lb : (1 / 2) * η₁ * s₀ ^ 2 * w₂ ^ 2 * vecNormSq x ≤ f' :=
      (show (1 / 2) * η₁ * s₀ ^ 2 * w₂ ^ 2 * vecNormSq x = w₂ * (s₀ * Δz) by dsimp [Δz]; ring).le.trans
        (mul_le_mul_of_nonneg_left (hσ_slope Δz (by dsimp [Δz]; positivity) hΔ_le) hw_pos.le)
    refine ⟨hf_lb, fun hgt => ?_, fun hstab => ?_⟩
    · have hf4 : 4 < f' := by linarith
      have hlog2_le : Real.log 2 ≤ 1 := by
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
          (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
        rwa [Real.log_exp] at h
      have hneg_pos : 0 < Real.log (1 + Real.exp (-f')) := Real.log_pos (by linarith [Real.exp_pos (-f')])
      have hpos_gt : f' < Real.log (1 + Real.exp f') := by
        have h := Real.log_lt_log (Real.exp_pos f') (by linarith : Real.exp f' < 1 + Real.exp f')
        rwa [Real.log_exp] at h
      have hpair_gt : f' / 2 < binaryLogisticPairLoss f' f' := by unfold binaryLogisticPairLoss; linarith
      exact ⟨hf4, by nlinarith, hpair_gt, by linarith, by linarith⟩
    · have hf4 : f' ≤ 4 := by
        have hnn : 0 ≤ (1 / 2) * η₁ * s₀ ^ 2 * w₂ ^ 2 * vecNormSq x := by positivity
        nlinarith
      rw [le_div_iff₀ (by positivity : 0 < s₀ ^ 2 * W_min ^ 2 * vecNormSq x)]
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWm.le hw₂ 2) (by positivity : 0 ≤ η₁ * s₀ ^ 2 * vecNormSq x)]
  · intro m d η₁ x hm hx Λ_log W_min hΛ1 hbound
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    refine hbound.trans ?_; rw [div_le_div_iff₀ (by dsimp [W_min]; positivity) (by positivity)]
    have hc : (m : ℝ) ^ 2 * B_σ ^ 2 * (Λ_log / ((m : ℝ) * B_σ)) ^ 2 = Λ_log ^ 2 := by field_simp [hm_pos.ne', hBσ.ne']
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith : (1 + Λ_log) ^ 2 ≤ 4 * Λ_log ^ 2)
      (by positivity)) (by norm_num)).trans_eq
      (by rw [show 8 * (s₀ ^ 2 * vecNormSq x * (4 * Λ_log ^ 2)) = 32 * Λ_log ^ 2 * s₀ ^ 2 * vecNormSq x by ring, ← hc]
          dsimp [W_min]; ring)

end
end Paper.Chapters.Ch15_SpacetimeRatchetClosure.UnfrozenEulerRatchetClosure
