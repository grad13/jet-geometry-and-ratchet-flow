module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.Common.RationalLyapunovCone
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.SpatialFilteringAnisotropic
public import Paper.Chapters.Ch15_SpacetimeRatchetClosure.ResidualDepthBypass

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.PerronTransverseDischarge`

Pure-rational `2×2` coupled coherent-transverse Lyapunov cone discharge replacing quadratic-radical
spectral roots and fractional-power coupling bounds via `Common.RationalLyapunovCone`:
1. `rationalConeAdmissible`, `rationalGapRate`, decoupling at `η_c = 0`, monotonicity, and one-step
   cone contraction (`rationalConeAdmissible_one_step`).
2. Strictly positive Lyapunov weights (`perronLyapunovWeights`), exact boundary eigenvector identity,
   and `L`-layer (`L ≥ 2`) exponential ratio contraction for arbitrary `η_c ≥ 0`.
3. Residual specialization `c_eff = c_trans_0 + W.L_σ * B_res_max`
   (`perron_transverse_discharge_with_residual`) and coupled spatial-layer bridge
   (`skipSpatialLayerAct_coupled_perron_step`).
4. Pure-rational quartic-majorant active-shell bulk fallback
   (`coherence_free_active_shell_bulk_fallback`) via `rational_quartic_active_shell_fallback` and
   `rational_quartic_majorant_transfer`.
5. Concrete non-vacuous `η_c > 0` witness (`perron_transverse_nonvacuous_witness`) via
   `rationalLyapunovCone_nine_tenths_witness`.
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.RationalLyapunovCone
  (rationalLyapunovCone rationalLyapunovCone_one_step rationalLyapunovCone_depth_le
   rationalLyapunovCone_ratio_depth_le rational_quartic_coupling_le
   rational_quartic_majorant_transfer rational_quartic_active_shell_fallback
   rationalLyapunovCone_nine_tenths_witness)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNorm_nonneg vecNorm_add_le)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear
  (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
  (skipSpatialLayerAct skipSpatialLayerAct_anisotropic_contraction)
open Paper.Chapters.Ch15_SpacetimeRatchetClosure.ResidualDepthBypass
  (orthPerp orthPerp_pythagoras)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Pure-Rational Coupling Admissibility & Explicit Gap Rate -/

/-- Pure-rational `2×2` coupling admissibility certificate for `[[a, b], [η_c, c]]` at upper
rate `lam_ub`: `a < lam_ub`, `c < lam_ub`, and `b * η_c ≤ (lam_ub - a) * (lam_ub - c)`. -/
def rationalConeAdmissible (a b η_c c lam_ub : ℝ) : Prop :=
  a < lam_ub ∧ c < lam_ub ∧ b * η_c ≤ (lam_ub - a) * (lam_ub - c)

/-- Exact decoupling equivalence at `η_c = 0`: admissibility reduces to `max a c < lam_ub`. -/
theorem rationalConeAdmissible_zero_coupling (a b c lam_ub : ℝ) :
    rationalConeAdmissible a b 0 c lam_ub ↔ max a c < lam_ub := by
  unfold rationalConeAdmissible; rw [mul_zero, max_lt_iff]
  exact ⟨fun ⟨ha, hc, _⟩ => ⟨ha, hc⟩,
    fun ⟨ha, hc⟩ => ⟨ha, hc, mul_nonneg (sub_pos.mpr ha).le (sub_pos.mpr hc).le⟩⟩

/-- Coordinatewise monotonicity of `rationalConeAdmissible` on nonnegative couplings. -/
theorem rationalConeAdmissible_mono {a₁ b₁ η₁ c₁ a₂ b₂ η₂ c₂ lam_ub : ℝ}
    (hb₁ : 0 ≤ b₁) (hη₁ : 0 ≤ η₁) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hη : η₁ ≤ η₂) (hc : c₁ ≤ c₂) (hadm : rationalConeAdmissible a₂ b₂ η₂ c₂ lam_ub) :
    rationalConeAdmissible a₁ b₁ η₁ c₁ lam_ub := by
  obtain ⟨ha₂, hc₂, hprod₂⟩ := hadm
  have h1 : b₁ * η₁ ≤ b₂ * η₂ := mul_le_mul hb hη hη₁ (hb₁.trans hb)
  have h2 : (lam_ub - a₂) * (lam_ub - c₂) ≤ (lam_ub - a₁) * (lam_ub - c₁) :=
    mul_le_mul (by linarith) (by linarith) (sub_pos.mpr hc₂).le (by linarith)
  exact ⟨lt_of_le_of_lt ha ha₂, lt_of_le_of_lt hc hc₂, (h1.trans hprod₂).trans h2⟩

/-- Explicit radical-free contraction rate strictly inside `(max a c, lam_coh)` whenever
`a < lam_coh`, `c < lam_coh`, and `b * η_c < (lam_coh - a) * (lam_coh - c)`. -/
def rationalGapRate (a b η_c c lam_coh : ℝ) : ℝ :=
  let ga := lam_coh - a
  let gc := lam_coh - c
  let δ := ga * gc - b * η_c
  lam_coh - min (ga / 2) (min (gc / 2) (δ / (2 * (ga + gc))))

/-- Pure-rational admissibility of `rationalGapRate` strictly below `lam_coh`. -/
theorem rationalGapRate_admissible {a b η_c c lam_coh : ℝ}
    (ha_lt : a < lam_coh) (hc_lt : c < lam_coh)
    (hprod_lt : b * η_c < (lam_coh - a) * (lam_coh - c)) :
    let ρ := rationalGapRate a b η_c c lam_coh
    a < ρ ∧ c < ρ ∧ ρ < lam_coh ∧ b * η_c < (ρ - a) * (ρ - c) ∧
      rationalConeAdmissible a b η_c c ρ := by
  intro ρ
  set ga : ℝ := lam_coh - a with hga_eq
  set gc : ℝ := lam_coh - c with hgc_eq
  set δ : ℝ := ga * gc - b * η_c with hδ_eq
  set ε : ℝ := min (ga / 2) (min (gc / 2) (δ / (2 * (ga + gc))))
  have hga : 0 < ga := sub_pos.mpr ha_lt
  have hgc : 0 < gc := sub_pos.mpr hc_lt
  have hδ : 0 < δ := sub_pos.mpr hprod_lt
  have hsum : 0 < ga + gc := add_pos hga hgc
  have hε_pos : 0 < ε :=
    lt_min (by linarith) (lt_min (by linarith) (div_pos hδ (mul_pos (by norm_num) hsum)))
  have hε_a : ε ≤ ga / 2 := min_le_left _ _
  have hε_c : ε ≤ gc / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_δ : ε ≤ δ / (2 * (ga + gc)) := (min_le_right _ _).trans (min_le_right _ _)
  have hρ_eq : ρ = lam_coh - ε := rfl
  have hε_sum : ε * (ga + gc) ≤ δ / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hε_δ hsum.le
    have hsimp : δ / (2 * (ga + gc)) * (ga + gc) = δ / 2 := by field_simp [hsum.ne']
    linarith
  have hρ_a : a < ρ := by linarith [hρ_eq, hga_eq, hε_a, hga]
  have hρ_c : c < ρ := by linarith [hρ_eq, hgc_eq, hε_c, hgc]
  have hρ_lt : ρ < lam_coh := by linarith [hρ_eq, hε_pos]
  have hρ_prod : b * η_c < (ρ - a) * (ρ - c) := by
    have hexp : (ρ - a) * (ρ - c) = ga * gc - ε * (ga + gc) + ε ^ 2 := by
      rw [hρ_eq, show lam_coh - ε - a = ga - ε by rw [hga_eq]; ring,
        show lam_coh - ε - c = gc - ε by rw [hgc_eq]; ring]; ring
    rw [hexp]; linarith [hδ, hε_sum, hδ_eq, sq_nonneg ε]
  exact ⟨hρ_a, hρ_c, hρ_lt, hρ_prod, ⟨hρ_a, hρ_c, hρ_prod.le⟩⟩

/-- One-step rational cone contraction for `x' ≤ a * x + b * y`, `y' ≤ η_c * x + c * y`. -/
theorem rationalConeAdmissible_one_step {lam_ub a b η_c c x y x' y' : ℝ}
    (hη : 0 ≤ η_c) (hadm : rationalConeAdmissible a b η_c c lam_ub) (hy : 0 ≤ y)
    (hx_step : x' ≤ a * x + b * y) (hy_step : y' ≤ η_c * x + c * y) :
    rationalLyapunovCone lam_ub a η_c y' x' ≤ lam_ub * rationalLyapunovCone lam_ub a η_c y x :=
  rationalLyapunovCone_one_step (lam_ub := lam_ub) (a := c) (b := b) (c_eff := a) (η_c := η_c)
    hη hadm.1 (by rw [mul_comm (lam_ub - c)]; exact hadm.2.2)
    hy (hy_step.trans_eq (by ring)) (hx_step.trans_eq (by ring))

/-! ## Section 2 — Positive Lyapunov Weights & Multi-Layer (`L ≥ 2`) Exponential Contraction -/

/-- Explicit strictly positive left Lyapunov weight vector `(w₁, w₂) > (0, 0)` for any strict
admissible upper rate `ρ`, valid uniformly even at `b = 0`, `η_c = 0`, or `a = c`. -/
def perronLyapunovWeights (a b η_c c ρ : ℝ) : ℝ × ℝ :=
  (η_c + ((ρ - a) * (ρ - c) - b * η_c) / (b + 1), ρ - a)

/-- Positivity and one-step left sub-eigenvector contraction of `perronLyapunovWeights`. -/
theorem perron_lyapunov_weights_pos_and_contract {a b η_c c ρ : ℝ}
    (hb : 0 ≤ b) (hη : 0 ≤ η_c) (ha_lt : a < ρ) (_hc_lt : c < ρ)
    (hprod_lt : b * η_c < (ρ - a) * (ρ - c)) :
    let w := perronLyapunovWeights a b η_c c ρ
    0 < w.1 ∧ 0 < w.2 ∧ w.1 * a + w.2 * η_c ≤ ρ * w.1 ∧ w.1 * b + w.2 * c ≤ ρ * w.2 := by
  intro w
  set δ : ℝ := (ρ - a) * (ρ - c) - b * η_c
  have hδ_pos : 0 < δ := sub_pos.mpr hprod_lt
  have hb1_pos : 0 < b + 1 := by linarith
  have hdiv_pos : 0 < δ / (b + 1) := div_pos hδ_pos hb1_pos
  have hmul_le : δ / (b + 1) * b ≤ δ := by
    rw [show δ / (b + 1) * b = δ * (b / (b + 1)) by ring]
    exact (mul_le_mul_of_nonneg_left ((div_le_one hb1_pos).mpr (by linarith)) hδ_pos.le).trans_eq
      (mul_one δ)
  dsimp [w, perronLyapunovWeights]; exact ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

/-- Exact strictly positive left eigenvector `(η_c, lam_ub - a)` at a rational boundary rate
`(lam_ub - a) * (lam_ub - c) = b * η_c`, matching `rationalLyapunovCone` up to scaling. -/
theorem perron_exact_eigenvector_contract {a b η_c c lam_ub : ℝ}
    (hb : 0 < b) (hη : 0 < η_c) (ha_le : a ≤ lam_ub)
    (hchar : (lam_ub - a) * (lam_ub - c) = b * η_c) :
    let w₁ := η_c
    let w₂ := lam_ub - a
    0 < w₁ ∧ 0 < w₂ ∧ w₁ * a + w₂ * η_c = lam_ub * w₁ ∧ w₁ * b + w₂ * c = lam_ub * w₂ ∧
    (∀ x y : ℝ, rationalLyapunovCone lam_ub a η_c y x = (w₁ * x + w₂ * y) / w₂) := by
  intro w₁ w₂
  have hw2_pos : 0 < w₂ := by
    by_contra hle; push Not at hle
    have h0 : lam_ub - a = 0 := le_antisymm hle (sub_nonneg.mpr ha_le)
    rw [h0, zero_mul] at hchar; linarith [mul_pos hb hη]
  refine ⟨hη, hw2_pos, by dsimp [w₁, w₂]; ring, by dsimp [w₁, w₂]; nlinarith [hchar], fun x y => ?_⟩
  unfold rationalLyapunovCone
  dsimp [w₁, w₂] at hw2_pos ⊢
  field_simp [hw2_pos.ne']
  ring

private lemma perron_weighted_multilayer_induction {L : ℕ} (hL : 2 ≤ L)
    {a b η_c c w₁ w₂ ρ lam_coh : ℝ} (hw1 : 0 < w₁) (hw2 : 0 < w₂)
    (hρ_nn : 0 ≤ ρ) (hlam : 0 < lam_coh)
    (hc1 : w₁ * a + w₂ * η_c ≤ ρ * w₁) (hc2 : w₁ * b + w₂ * c ≤ ρ * w₂)
    (x y z : ℕ → ℝ) (hx_nn : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → 0 ≤ x ℓ)
    (hy_nn : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → 0 ≤ y ℓ)
    (hx_step : ∀ ℓ, 1 ≤ ℓ → ℓ < L → x (ℓ + 1) ≤ a * x ℓ + b * y ℓ)
    (hy_step : ∀ ℓ, 1 ≤ ℓ → ℓ < L → y (ℓ + 1) ≤ η_c * x ℓ + c * y ℓ)
    (hz_step : ∀ ℓ, 1 ≤ ℓ → ℓ < L → lam_coh * z ℓ ≤ z (ℓ + 1)) :
    let V : ℕ → ℝ := fun ℓ => w₁ * x ℓ + w₂ * y ℓ
    (∀ ℓ, 1 ≤ ℓ → ℓ < L → V (ℓ + 1) ≤ ρ * V ℓ) ∧ V L ≤ ρ ^ (L - 1) * V 1 ∧
    lam_coh ^ (L - 1) * z 1 ≤ z L ∧
    (∀ ζ : ℝ, 0 ≤ ζ → V 1 ≤ ζ * z 1 → V L ≤ (ρ / lam_coh) ^ (L - 1) * ζ * z L) ∧
    (0 < z 1 → V L / z L ≤ (ρ / lam_coh) ^ (L - 1) * (V 1 / z 1)) := by
  intro V
  have hV_step : ∀ ℓ, 1 ≤ ℓ → ℓ < L → V (ℓ + 1) ≤ ρ * V ℓ := fun ℓ h1 hlt => by
    have h1x := mul_le_mul_of_nonneg_left (hx_step ℓ h1 hlt) hw1.le
    have h2y := mul_le_mul_of_nonneg_left (hy_step ℓ h1 hlt) hw2.le
    have hcomb := add_le_add (mul_le_mul_of_nonneg_right hc1 (hx_nn ℓ h1 (Nat.le_of_lt hlt)))
      (mul_le_mul_of_nonneg_right hc2 (hy_nn ℓ h1 (Nat.le_of_lt hlt)))
    dsimp [V]; linarith
  have hind : ∀ k : ℕ, 1 + k ≤ L → V (1 + k) ≤ ρ ^ k * V 1 ∧ lam_coh ^ k * z 1 ≤ z (1 + k) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkL; obtain ⟨hVk, hzk⟩ := ih (by omega)
      have hidx : 1 + (k + 1) = (1 + k) + 1 := by omega
      refine ⟨?_, ?_⟩
      · rw [hidx]
        calc V ((1 + k) + 1) ≤ ρ * V (1 + k) := hV_step (1 + k) (by omega) (by omega)
          _ ≤ ρ * (ρ ^ k * V 1) := mul_le_mul_of_nonneg_left hVk hρ_nn
          _ = ρ ^ (k + 1) * V 1 := by rw [pow_succ]; ring
      · rw [hidx]
        calc lam_coh ^ (k + 1) * z 1 = lam_coh * (lam_coh ^ k * z 1) := by rw [pow_succ]; ring
          _ ≤ lam_coh * z (1 + k) := mul_le_mul_of_nonneg_left hzk hlam.le
          _ ≤ z ((1 + k) + 1) := hz_step (1 + k) (by omega) (by omega)
  have h1L : 1 + (L - 1) = L := by omega
  obtain ⟨hVL, hzL⟩ := h1L ▸ hind (L - 1) (by omega)
  have hlam_p : 0 < lam_coh ^ (L - 1) := pow_pos hlam (L - 1)
  have hV1_nn : 0 ≤ V 1 := add_nonneg (mul_nonneg hw1.le (hx_nn 1 le_rfl (by omega)))
    (mul_nonneg hw2.le (hy_nn 1 le_rfl (by omega)))
  refine ⟨hV_step, hVL, hzL, fun ζ hζ hcone => ?_, fun hz1_pos => ?_⟩
  · calc V L ≤ ρ ^ (L - 1) * V 1 := hVL
      _ ≤ ρ ^ (L - 1) * (ζ * z 1) := mul_le_mul_of_nonneg_left hcone (pow_nonneg hρ_nn _)
      _ = (ρ / lam_coh) ^ (L - 1) * ζ * (lam_coh ^ (L - 1) * z 1) := by
          rw [div_pow]; field_simp [hlam_p.ne']
      _ ≤ (ρ / lam_coh) ^ (L - 1) * ζ * z L :=
          mul_le_mul_of_nonneg_left hzL (mul_nonneg (pow_nonneg (div_nonneg hρ_nn hlam.le) _) hζ)
  · have hden_pos : 0 < lam_coh ^ (L - 1) * z 1 := mul_pos hlam_p hz1_pos
    calc V L / z L ≤ (ρ ^ (L - 1) * V 1) / z L :=
          div_le_div_of_nonneg_right hVL (lt_of_lt_of_le hden_pos hzL).le
      _ ≤ (ρ ^ (L - 1) * V 1) / (lam_coh ^ (L - 1) * z 1) :=
          div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hρ_nn _) hV1_nn) hden_pos hzL
      _ = (ρ / lam_coh) ^ (L - 1) * (V 1 / z 1) := by
          rw [div_pow]; field_simp [hlam_p.ne', hz1_pos.ne']

private lemma shifted_cone_contraction {L : ℕ} (hL : 2 ≤ L) {a b η_c c lam_ub lam_coh : ℝ}
    (hlam_nn : 0 ≤ lam_ub) (hlam : 0 < lam_coh) (hη : 0 ≤ η_c)
    (hadm : rationalConeAdmissible a b η_c c lam_ub) (x y z : ℕ → ℝ)
    (hx_nn : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → 0 ≤ x ℓ) (hy_nn : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → 0 ≤ y ℓ)
    (hx_step : ∀ ℓ, 1 ≤ ℓ → ℓ < L → x (ℓ + 1) ≤ a * x ℓ + b * y ℓ)
    (hy_step : ∀ ℓ, 1 ≤ ℓ → ℓ < L → y (ℓ + 1) ≤ η_c * x ℓ + c * y ℓ)
    (hz_step : ∀ ℓ, 1 ≤ ℓ → ℓ < L → lam_coh * z ℓ ≤ z (ℓ + 1)) :
    let Φ : ℕ → ℝ := fun ℓ => rationalLyapunovCone lam_ub a η_c (y ℓ) (x ℓ)
    Φ L ≤ lam_ub ^ (L - 1) * Φ 1 ∧ y L ≤ lam_ub ^ (L - 1) * Φ 1 ∧
    (0 < η_c → x L ≤ ((lam_ub - a) / η_c) * lam_ub ^ (L - 1) * Φ 1) ∧
    (0 < z 1 → Φ L / z L ≤ (lam_ub / lam_coh) ^ (L - 1) * (Φ 1 / z 1)) := by
  have h1L : 1 + (L - 1) = L := by omega
  have hcouple : b * η_c ≤ (lam_ub - c) * (lam_ub - a) := by
    rw [mul_comm (lam_ub - c)]; exact hadm.2.2
  have hyn : ∀ k, k ≤ L - 1 → 0 ≤ y (1 + k) := fun k hk => hy_nn (1 + k) (by omega) (by omega)
  have hxn : ∀ k, k ≤ L - 1 → 0 ≤ x (1 + k) := fun k hk => hx_nn (1 + k) (by omega) (by omega)
  have hys : ∀ k, k < L - 1 → y (1 + (k + 1)) ≤ c * y (1 + k) + η_c * x (1 + k) := fun k hk => by
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega]
    exact (hy_step (1 + k) (by omega) (by omega)).trans_eq (by ring)
  have hxs : ∀ k, k < L - 1 → x (1 + (k + 1)) ≤ b * y (1 + k) + a * x (1 + k) := fun k hk => by
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega]
    exact (hx_step (1 + k) (by omega) (by omega)).trans_eq (by ring)
  have hcone := rationalLyapunovCone_depth_le (L := L - 1) hlam_nn hη hadm.1 hcouple hyn hxn hys hxs
  dsimp only at hcone; rw [h1L, Nat.add_zero] at hcone
  refine ⟨hcone.1, hcone.2.1, hcone.2.2, fun hz1 => ?_⟩
  have hzs : ∀ k, k < L - 1 → lam_coh * z (1 + k) ≤ z (1 + (k + 1)) := fun k hk => by
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega]; exact hz_step (1 + k) (by omega) (by omega)
  have hrat := (rationalLyapunovCone_ratio_depth_le (L := L - 1) hlam_nn hlam hη hadm.1 hcouple
    hyn hxn hys hxs hzs (by simpa only [Nat.add_zero] using hz1)).2
  dsimp only at hrat; rw [h1L, Nat.add_zero] at hrat; exact hrat

/-- **Multi-Layer (`L ≥ 2`) Rational Lyapunov Contraction for Arbitrary `b ≥ 0, η_c ≥ 0`**:
Whenever `a < lam_coh`, `c < lam_coh`, and `b * η_c < (lam_coh - a) * (lam_coh - c)`, the
radical-free rate `ρ = rationalGapRate a b η_c c lam_coh < lam_coh` yields `(L - 1)`-step
exponential ratio decay for both `perronLyapunovWeights` and `rationalLyapunovCone`. -/
theorem perron_multilayer_ratio_contraction {L : ℕ} (hL : 2 ≤ L) {a b η_c c lam_coh : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η_c) (hlam : 0 < lam_coh)
    (ha_lt : a < lam_coh) (hc_lt : c < lam_coh)
    (hprod_lt : b * η_c < (lam_coh - a) * (lam_coh - c)) (x y z : ℕ → ℝ)
    (hx_nn : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → 0 ≤ x ℓ) (hy_nn : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → 0 ≤ y ℓ)
    (hx_step : ∀ ℓ, 1 ≤ ℓ → ℓ < L → x (ℓ + 1) ≤ a * x ℓ + b * y ℓ)
    (hy_step : ∀ ℓ, 1 ≤ ℓ → ℓ < L → y (ℓ + 1) ≤ η_c * x ℓ + c * y ℓ)
    (hz_step : ∀ ℓ, 1 ≤ ℓ → ℓ < L → lam_coh * z ℓ ≤ z (ℓ + 1)) :
    let ρ : ℝ := rationalGapRate a b η_c c lam_coh
    let w := perronLyapunovWeights a b η_c c ρ
    let V : ℕ → ℝ := fun ℓ => w.1 * x ℓ + w.2 * y ℓ
    let Φ : ℕ → ℝ := fun ℓ => rationalLyapunovCone ρ a η_c (y ℓ) (x ℓ)
    0 < w.1 ∧ 0 < w.2 ∧ 0 < ρ ∧ ρ < lam_coh ∧ 0 < ρ / lam_coh ∧ ρ / lam_coh < 1 ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ < L → V (ℓ + 1) ≤ ρ * V ℓ) ∧ V L ≤ ρ ^ (L - 1) * V 1 ∧
    lam_coh ^ (L - 1) * z 1 ≤ z L ∧
    (∀ ζ : ℝ, 0 ≤ ζ → V 1 ≤ ζ * z 1 → V L ≤ (ρ / lam_coh) ^ (L - 1) * ζ * z L) ∧
    (0 < z 1 → V L / z L ≤ (ρ / lam_coh) ^ (L - 1) * (V 1 / z 1)) ∧
    Φ L ≤ ρ ^ (L - 1) * Φ 1 ∧ y L ≤ ρ ^ (L - 1) * Φ 1 ∧
    (0 < η_c → x L ≤ ((ρ - a) / η_c) * ρ ^ (L - 1) * Φ 1) ∧
    (0 < z 1 → Φ L / z L ≤ (ρ / lam_coh) ^ (L - 1) * (Φ 1 / z 1)) := by
  intro ρ w V Φ
  obtain ⟨hρ_a, hρ_c, hρ_lt, hρ_prod, hρ_adm⟩ := rationalGapRate_admissible ha_lt hc_lt hprod_lt
  have hρ_pos : 0 < ρ := lt_of_le_of_lt ha hρ_a
  obtain ⟨hw1, hw2, hc1, hc2⟩ := perron_lyapunov_weights_pos_and_contract hb hη hρ_a hρ_c hρ_prod
  obtain ⟨hVs, hVL, hzL, hVζ, hVrat⟩ := perron_weighted_multilayer_induction hL hw1 hw2 hρ_pos.le
    hlam hc1 hc2 x y z hx_nn hy_nn hx_step hy_step hz_step
  obtain ⟨hΦL, hyL, hxL, hΦrat⟩ := shifted_cone_contraction hL hρ_pos.le hlam hη hρ_adm
    x y z hx_nn hy_nn hx_step hy_step hz_step
  exact ⟨hw1, hw2, hρ_pos, hρ_lt, div_pos hρ_pos hlam, (div_lt_one hlam).mpr hρ_lt,
    hVs, hVL, hzL, hVζ, hVrat, hΦL, hyL, hxL, hΦrat⟩

/-- **Exact-Rate Multi-Layer (`L ≥ 2`) Rational Cone Contraction (`0 < b, 0 < η_c`)**:
Attains contraction directly at any admissible rational upper rate `lam_ub < lam_coh`. -/
theorem perron_exact_multilayer_ratio_contraction {L : ℕ} (hL : 2 ≤ L)
    {a b η_c c lam_ub lam_coh : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hη : 0 < η_c) (hlam : 0 < lam_coh)
    (hlam_lt : lam_ub < lam_coh) (hadm : rationalConeAdmissible a b η_c c lam_ub) (x y z : ℕ → ℝ)
    (hx_nn : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → 0 ≤ x ℓ) (hy_nn : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → 0 ≤ y ℓ)
    (hx_step : ∀ ℓ, 1 ≤ ℓ → ℓ < L → x (ℓ + 1) ≤ a * x ℓ + b * y ℓ)
    (hy_step : ∀ ℓ, 1 ≤ ℓ → ℓ < L → y (ℓ + 1) ≤ η_c * x ℓ + c * y ℓ)
    (hz_step : ∀ ℓ, 1 ≤ ℓ → ℓ < L → lam_coh * z ℓ ≤ z (ℓ + 1)) :
    let V : ℕ → ℝ := fun ℓ => η_c * x ℓ + (lam_ub - a) * y ℓ
    let Φ : ℕ → ℝ := fun ℓ => rationalLyapunovCone lam_ub a η_c (y ℓ) (x ℓ)
    0 < lam_ub ∧ lam_ub < lam_coh ∧ 0 < lam_ub / lam_coh ∧ lam_ub / lam_coh < 1 ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ < L → V (ℓ + 1) ≤ lam_ub * V ℓ) ∧ V L ≤ lam_ub ^ (L - 1) * V 1 ∧
    lam_coh ^ (L - 1) * z 1 ≤ z L ∧
    (∀ ζ : ℝ, 0 ≤ ζ → V 1 ≤ ζ * z 1 → V L ≤ (lam_ub / lam_coh) ^ (L - 1) * ζ * z L) ∧
    (0 < z 1 → V L / z L ≤ (lam_ub / lam_coh) ^ (L - 1) * (V 1 / z 1)) ∧
    Φ L ≤ lam_ub ^ (L - 1) * Φ 1 ∧
    (0 < z 1 → Φ L / z L ≤ (lam_ub / lam_coh) ^ (L - 1) * (Φ 1 / z 1)) := by
  intro V Φ
  have _ := hb
  have hlam_pos : 0 < lam_ub := lt_of_le_of_lt ha hadm.1
  have hw2 : 0 < lam_ub - a := sub_pos.mpr hadm.1
  have hc1 : η_c * a + (lam_ub - a) * η_c ≤ lam_ub * η_c := by linarith
  have hc2 : η_c * b + (lam_ub - a) * c ≤ lam_ub * (lam_ub - a) := by
    have hmul : (lam_ub - a) * (lam_ub - c) = lam_ub * (lam_ub - a) - (lam_ub - a) * c := by ring
    linarith [hadm.2.2]
  obtain ⟨hVs, hVL, hzL, hVζ, hVrat⟩ := perron_weighted_multilayer_induction hL hη hw2 hlam_pos.le
    hlam hc1 hc2 x y z hx_nn hy_nn hx_step hy_step hz_step
  obtain ⟨hΦL, _, _, hΦrat⟩ := shifted_cone_contraction hL hlam_pos.le hlam hη.le hadm
    x y z hx_nn hy_nn hx_step hy_step hz_step
  exact ⟨hlam_pos, hlam_lt, div_pos hlam_pos hlam, (div_lt_one hlam).mpr hlam_lt,
    hVs, hVL, hzL, hVζ, hVrat, hΦL, hΦrat⟩

/-! ## Section 3 — Specialization to `c_trans_0 + W.L_σ * B_res_max` & Spatial Layer Bridge -/

/-- **Rational-Cone Transverse Discharge with Residual Drift (`c_eff = c_trans_0 + W.L_σ * B_res_max`)**:
Gives the residual budget equivalence in `B_res_max`, clean `η_c = 0` reduction to
`max a c_eff < lam_coh`, and multi-layer (`L ≥ 2`) exponential ratio decay. -/
theorem perron_transverse_discharge_with_residual (W : OrderKJetMotherWavelet)
    {a b η_c c_trans_0 B_res_max lam_coh : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η_c) (hlam : 0 < lam_coh) :
    let c_eff : ℝ := c_trans_0 + W.L_σ * B_res_max
    ((a < lam_coh ∧ c_eff < lam_coh ∧ b * η_c < (lam_coh - a) * (lam_coh - c_eff)) ↔
      a < lam_coh ∧ B_res_max < ((lam_coh - c_trans_0) - b * η_c / (lam_coh - a)) / W.L_σ) ∧
    (rationalConeAdmissible a b 0 c_eff lam_coh ↔ max a c_eff < lam_coh) ∧
    ((a < lam_coh ∧ c_eff < lam_coh ∧ b * η_c < (lam_coh - a) * (lam_coh - c_eff)) →
      ∀ {L : ℕ}, 2 ≤ L → ∀ x y z : ℕ → ℝ,
        (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → 0 ≤ x ℓ) → (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → 0 ≤ y ℓ) →
        (∀ ℓ, 1 ≤ ℓ → ℓ < L → x (ℓ + 1) ≤ a * x ℓ + b * y ℓ) →
        (∀ ℓ, 1 ≤ ℓ → ℓ < L → y (ℓ + 1) ≤ η_c * x ℓ + c_eff * y ℓ) →
        (∀ ℓ, 1 ≤ ℓ → ℓ < L → lam_coh * z ℓ ≤ z (ℓ + 1)) →
        let ρ : ℝ := rationalGapRate a b η_c c_eff lam_coh
        let w := perronLyapunovWeights a b η_c c_eff ρ
        let V : ℕ → ℝ := fun ℓ => w.1 * x ℓ + w.2 * y ℓ
        let Φ : ℕ → ℝ := fun ℓ => rationalLyapunovCone ρ a η_c (y ℓ) (x ℓ)
        0 < w.1 ∧ 0 < w.2 ∧ 0 < ρ / lam_coh ∧ ρ / lam_coh < 1 ∧
        V L ≤ ρ ^ (L - 1) * V 1 ∧
        (0 < z 1 → V L / z L ≤ (ρ / lam_coh) ^ (L - 1) * (V 1 / z 1)) ∧
        Φ L ≤ ρ ^ (L - 1) * Φ 1 ∧
        (0 < z 1 → Φ L / z L ≤ (ρ / lam_coh) ^ (L - 1) * (Φ 1 / z 1))) := by
  intro c_eff
  have hbud :
      (a < lam_coh ∧ c_eff < lam_coh ∧ b * η_c < (lam_coh - a) * (lam_coh - c_eff)) ↔
      a < lam_coh ∧ B_res_max < ((lam_coh - c_trans_0) - b * η_c / (lam_coh - a)) / W.L_σ := by
    constructor
    · rintro ⟨ha_lt, _, hprod⟩
      have hdiv : b * η_c / (lam_coh - a) < lam_coh - c_eff :=
        (div_lt_iff₀ (sub_pos.mpr ha_lt)).mpr (by linarith)
      exact ⟨ha_lt, (lt_div_iff₀ W.hL_pos).mpr (by dsimp [c_eff] at hdiv; linarith)⟩
    · rintro ⟨ha_lt, hB⟩
      have hda : 0 < lam_coh - a := sub_pos.mpr ha_lt
      have hmul : B_res_max * W.L_σ < (lam_coh - c_trans_0) - b * η_c / (lam_coh - a) :=
        (lt_div_iff₀ W.hL_pos).mp hB
      have hdiv_nn : 0 ≤ b * η_c / (lam_coh - a) := div_nonneg (mul_nonneg hb hη) hda.le
      have hdiv_lt : b * η_c / (lam_coh - a) < lam_coh - c_eff := by dsimp [c_eff]; linarith
      exact ⟨ha_lt, by dsimp [c_eff]; linarith, by linarith [(div_lt_iff₀ hda).mp hdiv_lt]⟩
  refine ⟨hbud, rationalConeAdmissible_zero_coupling a b c_eff lam_coh,
    fun ⟨ha_lt, hc_lt, hprod⟩ {L} hL x y z hx_nn hy_nn hx_st hy_st hz_st => ?_⟩
  obtain ⟨hw1, hw2, _, _, hr_pos, hr_lt, _, hVL, _, _, hVrat, hΦL, _, _, hΦrat⟩ :=
    perron_multilayer_ratio_contraction hL ha hb hη hlam ha_lt hc_lt hprod
      x y z hx_nn hy_nn hx_st hy_st hz_st
  exact ⟨hw1, hw2, hr_pos, hr_lt, hVL, hVrat, hΦL, hΦrat⟩

/-- **1-Stage Coupled `skipSpatialLayerAct` Transverse Recursion with Nonzero Leak `η_c ≥ 0`**:
Relaxes `orthPerp Q₂ (f h_mid - f h₂) = 0` (`η_c = 0`) in `skipSpatialLayerAct_cone_contraction_step`
to `‖P_⊥(f h_mid - f h₂)‖₂ ≤ η_c ‖Q₁ᵀ (h₁ - h₂)‖₂`. -/
theorem skipSpatialLayerAct_coupled_perron_step
    (W : OrderKJetMotherWavelet) {m₁ m₂ r_task : ℕ}
    (α_skip : ℝ) (S_skip W_0 Δ_res : Matrix (Fin m₂) (Fin m₁) ℝ) (U_coh : Matrix (Fin m₂) (Fin r_task) ℝ)
    (Q₁ : Matrix (Fin m₁) (Fin r_task) ℝ) (Q₂ : Matrix (Fin m₂) (Fin r_task) ℝ) (b_t : Fin m₂ → ℝ)
    {S_op σ_hid B_res η_c : ℝ} (hσ : 0 ≤ σ_hid) (hBres : 0 ≤ B_res)
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1)
    (hS : ∀ u : Fin m₁ → ℝ, vecNorm (S_skip *ᵥ u) ≤ S_op * vecNorm u)
    (hop : ∀ u : Fin m₁ → ℝ, vecNorm (W_0 *ᵥ u) ≤ 4 * σ_hid * vecNorm u)
    (hres : frobSq Δ_res ≤ B_res ^ 2) (h₁ h₂ : Fin m₁ → ℝ)
    (hcoh_leak : let f := skipSpatialLayerAct W α_skip S_skip W_0 Δ_res U_coh Q₁ b_t
      vecNorm (orthPerp Q₂ (f (h₂ + Q₁ *ᵥ (Q₁ᵀ *ᵥ (h₁ - h₂))) - f h₂)) ≤ η_c * vecNorm (Q₁ᵀ *ᵥ (h₁ - h₂))) :
    let f := skipSpatialLayerAct W α_skip S_skip W_0 Δ_res U_coh Q₁ b_t
    let c_trans_0 : ℝ := |α_skip| * S_op + W.L_σ * (4 * σ_hid)
    vecNorm (orthPerp Q₂ (f h₁ - f h₂)) ≤
      (c_trans_0 + W.L_σ * B_res) * vecNorm (orthPerp Q₁ (h₁ - h₂)) + η_c * vecNorm (Q₁ᵀ *ᵥ (h₁ - h₂)) := by
  intro f c_trans_0
  let h_mid : Fin m₁ → ℝ := h₂ + Q₁ *ᵥ (Q₁ᵀ *ᵥ (h₁ - h₂))
  have hdiff_mid : h₁ - h_mid = orthPerp Q₁ (h₁ - h₂) := by
    ext i; simp only [h_mid, orthPerp, Pi.sub_apply, Pi.add_apply]; ring
  have hker_mid : Q₁ᵀ *ᵥ (h₁ - h_mid) = 0 := by rw [hdiff_mid]; exact (orthPerp_pythagoras Q₁ hQ₁ (h₁ - h₂)).1
  have hadd : orthPerp Q₂ (f h₁ - f h₂) = orthPerp Q₂ (f h₁ - f h_mid) + orthPerp Q₂ (f h_mid - f h₂) := by
    unfold orthPerp
    rw [show f h₁ - f h₂ = (f h₁ - f h_mid) + (f h_mid - f h₂) by abel, Matrix.mulVec_add, Matrix.mulVec_add]; abel
  have haniso := skipSpatialLayerAct_anisotropic_contraction W α_skip S_skip W_0 Δ_res U_coh Q₁ b_t
    (S_op := S_op) (σ_hid := σ_hid) (B_res := B_res) (B_coh := Real.sqrt (frobSq U_coh))
    hσ hBres (Real.sqrt_nonneg _) hS hop hres (fun v => mat_mulVec_norm_le_frob U_coh v) h₁ h_mid
  have hzero_vn : vecNorm (Q₁ᵀ *ᵥ (h₁ - h_mid)) = 0 := by rw [hker_mid]; simp [vecNorm, vecNormSq]
  dsimp only at haniso; rw [hzero_vn, mul_zero, add_zero, hdiff_mid] at haniso
  have hperp_mid : vecNorm (orthPerp Q₂ (f h₁ - f h_mid)) ≤
      (c_trans_0 + W.L_σ * B_res) * vecNorm (orthPerp Q₁ (h₁ - h₂)) :=
    ((orthPerp_pythagoras Q₂ hQ₂ (f h₁ - f h_mid)).2.2).trans (haniso.trans_eq (by dsimp [c_trans_0]; ring))
  rw [hadd]; exact (vecNorm_add_le _ _).trans (add_le_add hperp_mid hcoh_leak)

/-! ## Section 4 — Pure-Rational Coherence-Free Active-Shell Bulk Fallback -/

/-- **Pure-Rational Active-Shell Bulk Fallback (`coherence_free_active_shell_bulk_fallback`)**:
Replaces fractional-power roots on `ρ_out` with polynomial majorants `s_out ^ 2 ≤ ρ_out ≤ q_rad ^ 4`
and `333 * r_task ≤ C_pair ^ 2`, transferring directly into `rationalConeAdmissible` and depth-`L`
contraction via `rational_quartic_active_shell_fallback` and `rational_quartic_majorant_transfer`. -/
theorem coherence_free_active_shell_bulk_fallback
    {r_task : ℕ} {ρ_out s_out q_rad E_out E_tot η_pair C_pair a b c_eff lam_ub lam_coh : ℝ}
    (hE_tot_pos : 0 < E_tot) (hs_nn : 0 ≤ s_out) (hη_nn : 0 ≤ η_pair)
    (hC : 0 ≤ C_pair) (hq : 0 < q_rad) (hb : 0 ≤ b)
    (hs_sq : s_out ^ 2 ≤ ρ_out) (hρ_maj : ρ_out ≤ q_rad ^ 4)
    (hE_out_le : E_out ≤ (333 * (r_task : ℝ) * s_out) * E_tot)
    (hη_sq : η_pair ^ 2 ≤ E_out / E_tot) (hC_sq : 333 * (r_task : ℝ) ≤ C_pair ^ 2)
    (hlam_nn : 0 ≤ lam_ub) (ha_lt : a < lam_ub) (hc_lt : c_eff < lam_ub)
    (hlam_lt : lam_ub < lam_coh) :
    let η_maj : ℝ := C_pair * q_rad
    s_out ≤ q_rad ^ 2 ∧ η_pair ^ 4 ≤ C_pair ^ 4 * ρ_out ∧ η_pair ≤ η_maj ∧
    (333 * (r_task : ℝ) * q_rad ^ 2 < 1 → η_pair < 1) ∧
    (b ≤ (lam_ub - a) * (lam_ub - c_eff) → 333 * (r_task : ℝ) * q_rad ^ 2 < 1 →
      rationalConeAdmissible a b η_pair c_eff lam_ub ∧
      rationalConeAdmissible a b η_pair c_eff lam_coh) ∧
    (b * η_maj ≤ (lam_ub - a) * (lam_ub - c_eff) →
      b * η_pair ≤ (lam_ub - a) * (lam_ub - c_eff) ∧
      b ^ 4 * C_pair ^ 4 * ρ_out ≤ ((lam_ub - a) * (lam_ub - c_eff)) ^ 4 ∧
      rationalConeAdmissible a b η_pair c_eff lam_ub ∧
      rationalConeAdmissible a b η_maj c_eff lam_ub ∧
      rationalConeAdmissible a b η_pair c_eff lam_coh ∧
      ∀ {L : ℕ} (x y : ℕ → ℝ),
        (∀ ℓ, ℓ ≤ L → 0 ≤ x ℓ) → (∀ ℓ, ℓ ≤ L → 0 ≤ y ℓ) →
        (∀ ℓ, ℓ < L → x (ℓ + 1) ≤ a * x ℓ + b * y ℓ) →
        (∀ ℓ, ℓ < L → y (ℓ + 1) ≤ η_pair * x ℓ + c_eff * y ℓ) →
        let Φ : ℕ → ℝ := fun ℓ => rationalLyapunovCone lam_ub a η_pair (y ℓ) (x ℓ)
        Φ L ≤ lam_ub ^ L * Φ 0 ∧ y L ≤ lam_ub ^ L * Φ 0 ∧
        (0 < η_pair → x L ≤ ((lam_ub - a) / η_pair) * lam_ub ^ L * Φ 0)) := by
  intro η_maj
  obtain ⟨hs_le, hη4, hη_le, hη_lt1_imp⟩ := rational_quartic_active_shell_fallback
    hE_tot_pos hs_nn hC hq hs_sq hρ_maj hE_out_le hη_sq hC_sq
  have hmono_adm : ∀ {η : ℝ}, rationalConeAdmissible a b η c_eff lam_ub →
      rationalConeAdmissible a b η c_eff lam_coh := fun hadm =>
    ⟨lt_trans ha_lt hlam_lt, lt_trans hc_lt hlam_lt, hadm.2.2.trans
      (mul_le_mul (by linarith) (by linarith) (sub_pos.mpr hc_lt).le (by linarith))⟩
  refine ⟨hs_le, hη4, hη_le, hη_lt1_imp, fun hb_le hsmall => ?_, fun hpair => ?_⟩
  · have hprod : b * η_pair ≤ (lam_ub - a) * (lam_ub - c_eff) :=
      ((mul_le_mul_of_nonneg_left (hη_lt1_imp hsmall).le hb).trans_eq (mul_one b)).trans hb_le
    have hadm : rationalConeAdmissible a b η_pair c_eff lam_ub := ⟨ha_lt, hc_lt, hprod⟩
    exact ⟨hadm, hmono_adm hadm⟩
  · obtain ⟨_, hcouple, hpair4⟩ := rational_quartic_coupling_le hb hC hq hρ_maj hη4 hpair
    have hadm_pair : rationalConeAdmissible a b η_pair c_eff lam_ub := ⟨ha_lt, hc_lt, hcouple⟩
    have hadm_maj : rationalConeAdmissible a b η_maj c_eff lam_ub := ⟨ha_lt, hc_lt, hpair⟩
    refine ⟨hcouple, hpair4, hadm_pair, hadm_maj, hmono_adm hadm_pair,
      fun {L} x y hx_nn hy_nn hx_st hy_st => ?_⟩
    obtain ⟨_, _, _, hΦL, hyL, hxL, _, _, _⟩ := rational_quartic_majorant_transfer (L := L)
      (lam_ub := lam_ub) (a := c_eff) (b := b) (c_eff := a) (η_c := η_pair)
      (C_pair := C_pair) (ρ_out := ρ_out) (q_rad := q_rad) (δ_par := y) (δ_perp := x)
      hlam_nn hb hη_nn hC hq ha_lt hρ_maj hη4 (by rw [mul_comm (lam_ub - c_eff)]; exact hpair)
      hy_nn hx_nn (fun ℓ hℓ => (hy_st ℓ hℓ).trans_eq (by ring))
      (fun ℓ hℓ => (hx_st ℓ hℓ).trans_eq (by ring))
    exact ⟨hΦL, hyL, hxL⟩

/-! ## Section 5 — Concrete Non-Vacuous `η_c > 0` Witness -/

/-- **Concrete Non-Vacuous `η_c > 0` Rational-Cone Witness**:
For ANY `(M2)` mother wavelet `W` and depth `L ≥ 2`, `(a, b, η_c, c_trans_0, B_res_max, lam_coh)
= (4/5, 1/5, 1/5, 1/4, 1/(4 W.L_σ), 9/5)` gives `c_eff = 1/2`, `lam_ub = 9/10 < 9/5 = lam_coh`,
`lam_ub / lam_coh = 1/2 < 1`, and an explicit trajectory achieving exact `(1/2)^(L - 1)` decay. -/
theorem perron_transverse_nonvacuous_witness (W : OrderKJetMotherWavelet) {L : ℕ} (hL : 2 ≤ L) :
    let a : ℝ := 4 / 5
    let b : ℝ := 1 / 5
    let η_c : ℝ := 1 / 5
    let c_trans_0 : ℝ := 1 / 4
    let B_res_max : ℝ := 1 / (4 * W.L_σ)
    let c_eff : ℝ := c_trans_0 + W.L_σ * B_res_max
    let lam_coh : ℝ := 9 / 5
    let lam_ub : ℝ := 9 / 10
    0 < a ∧ 0 < b ∧ 0 < η_c ∧ 0 < c_trans_0 ∧ 0 < B_res_max ∧ 1 < lam_coh ∧
    c_eff = 1 / 2 ∧ lam_ub = 9 / 10 ∧ lam_ub < lam_coh ∧ lam_ub / lam_coh = 1 / 2 ∧
    rationalConeAdmissible a b η_c c_eff lam_ub ∧
    (∃ x y z : ℕ → ℝ,
      (∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → 0 < x ℓ ∧ 0 < y ℓ ∧ 0 < z ℓ) ∧
      (∀ ℓ, 1 ≤ ℓ → ℓ < L → x (ℓ + 1) ≤ a * x ℓ + b * y ℓ ∧
        y (ℓ + 1) ≤ η_c * x ℓ + c_eff * y ℓ ∧ lam_coh * z ℓ ≤ z (ℓ + 1)) ∧
      let Φ : ℕ → ℝ := fun ℓ => rationalLyapunovCone lam_ub c_eff b (x ℓ) (y ℓ)
      let V : ℕ → ℝ := fun ℓ => η_c * x ℓ + (lam_ub - a) * y ℓ
      Φ L ≤ lam_ub ^ (L - 1) * Φ 1 ∧ Φ L / z L = (1 / 2 : ℝ) ^ (L - 1) * (Φ 1 / z 1) ∧
      V L ≤ lam_ub ^ (L - 1) * V 1 ∧ V L / z L ≤ (lam_ub / lam_coh) ^ (L - 1) * (V 1 / z 1) ∧
      V L / z L = (1 / 2 : ℝ) ^ (L - 1) * (V 1 / z 1)) := by
  intro a b η_c c_trans_0 B_res_max c_eff lam_coh lam_ub
  have hB_pos : 0 < B_res_max := div_pos zero_lt_one (mul_pos (by norm_num) W.hL_pos)
  have hceff : c_eff = 1 / 2 := by
    dsimp [c_eff, c_trans_0, B_res_max]; field_simp [W.hL_pos.ne']; ring
  have hlam_lt : lam_ub < lam_coh := by dsimp [lam_ub, lam_coh]; norm_num
  have hadm : rationalConeAdmissible a b η_c c_eff lam_ub := by
    unfold rationalConeAdmissible; rw [hceff]; dsimp [a, b, η_c, lam_ub]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hB_pos, by norm_num,
    hceff, rfl, hlam_lt, by dsimp [lam_ub, lam_coh]; norm_num, hadm, ?_⟩
  obtain ⟨hΦ_eq, _, _, δ_par, δ_perp, z₀, hpos₀, hstep₀, hΦ_le₀, hΦ_rat₀⟩ :=
    rationalLyapunovCone_nine_tenths_witness (L - 1)
  let x : ℕ → ℝ := fun ℓ => δ_par (ℓ - 1)
  let y : ℕ → ℝ := fun ℓ => δ_perp (ℓ - 1)
  let z : ℕ → ℝ := fun ℓ => z₀ (ℓ - 1)
  have hpos : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ L → 0 < x ℓ ∧ 0 < y ℓ ∧ 0 < z ℓ :=
    fun ℓ h1 hle => hpos₀ (ℓ - 1) (by omega)
  have hstep : ∀ ℓ, 1 ≤ ℓ → ℓ < L → x (ℓ + 1) ≤ a * x ℓ + b * y ℓ ∧
      y (ℓ + 1) ≤ η_c * x ℓ + c_eff * y ℓ ∧ lam_coh * z ℓ ≤ z (ℓ + 1) := fun ℓ h1 hlt => by
    have hs := hstep₀ (ℓ - 1) (by omega)
    have hidx : (ℓ + 1) - 1 = (ℓ - 1) + 1 := by omega
    dsimp only [x, y, z, a, b, η_c, lam_coh]; rw [hceff, hidx]; exact hs
  have hΦ_shift : ∀ ℓ : ℕ, rationalLyapunovCone lam_ub c_eff b (x ℓ) (y ℓ) =
      rationalLyapunovCone (9 / 10) (1 / 2) (1 / 5) (δ_par (ℓ - 1)) (δ_perp (ℓ - 1)) :=
    fun ℓ => by rw [hceff]
  have hΦL : rationalLyapunovCone lam_ub c_eff b (x L) (y L) ≤
      lam_ub ^ (L - 1) * rationalLyapunovCone lam_ub c_eff b (x 1) (y 1) := by
    rw [hΦ_shift L, hΦ_shift 1, Nat.sub_self]; exact hΦ_le₀
  have hΦrat : rationalLyapunovCone lam_ub c_eff b (x L) (y L) / z L =
      (1 / 2 : ℝ) ^ (L - 1) * (rationalLyapunovCone lam_ub c_eff b (x 1) (y 1) / z 1) := by
    dsimp only [z]; rw [hΦ_shift L, hΦ_shift 1, Nat.sub_self]; exact hΦ_rat₀
  have hV_eq : ∀ ℓ : ℕ, η_c * x ℓ + (lam_ub - a) * y ℓ =
      (1 / 5 : ℝ) * rationalLyapunovCone lam_ub c_eff b (x ℓ) (y ℓ) := fun ℓ => by
    rw [hΦ_shift ℓ]
    dsimp only [rationalLyapunovCone, η_c, lam_ub, a, x, y]
    ring
  refine ⟨x, y, z, hpos, hstep, hΦL, hΦrat, ?_, ?_, ?_⟩
  · dsimp only
    rw [hV_eq L, hV_eq 1, show lam_ub ^ (L - 1) * ((1 / 5 : ℝ) *
      rationalLyapunovCone lam_ub c_eff b (x 1) (y 1)) =
      (1 / 5 : ℝ) * (lam_ub ^ (L - 1) * rationalLyapunovCone lam_ub c_eff b (x 1) (y 1)) by ring]
    exact mul_le_mul_of_nonneg_left hΦL (by norm_num)
  · dsimp only
    rw [hV_eq L, hV_eq 1, show lam_ub / lam_coh = 1 / 2 by dsimp [lam_ub, lam_coh]; norm_num,
      mul_div_assoc, mul_div_assoc, hΦrat]
    exact le_of_eq (by ring)
  · dsimp only
    rw [hV_eq L, hV_eq 1, mul_div_assoc, mul_div_assoc, hΦrat]; ring

end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
