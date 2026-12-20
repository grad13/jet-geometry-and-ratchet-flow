module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerRatioLaw
import Mathlib.Tactic

/-!
# Paper.Library.CoherentFitting.SpectralAndHinges.RatioDischarge — Complete Discharge of the Three Trajectory Premises

Discharges `hdisp`, `halign`, and `hdraw` of `Theorem 15.7` on an arbitrary-depth `L`-hidden-layer
vanilla `(M2)` `OrderKJetMotherWavelet` MLP under binary CE and Random Reshuffling (RR) mini-batch SGD (`0 sorry`):
`valley_relative_dispersion_le`, `rr_epoch_draw_ratio_le`, `discharged_rr_ratio_core`, and
`norm_firstLayerTrunkVec_eq` (assembled into Theorems 15.8 / 15.8b in
`Paper.Chapters.Ch13_CoherentFittingDynamics.PermeabilityAndRatio.MultilayerSensitivityRatio`).
-/

namespace Paper.Library.CoherentFitting.SpectralAndHinges.RatioDischarge

open scoped BigOperators
open Paper.Definition.VanillaModels.VanillaModel
open Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerRatioLaw

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Binary softmax cross-entropy residual `ω(f, y) = 1 - p_y(f)`. -/
def binResid {C : ℕ} (f : Fin C → ℝ) (y : Fin C) : ℝ :=
  1 - Real.exp (f y) / (∑ o : Fin C, Real.exp (f o))

/-- Binary label contrast vector `e_y - e_o` (`+1` at `y`, `-1` at `o ≠ y`). -/
def binContrastDir {C : ℕ} (y : Fin C) (c : Fin C) : ℝ :=
  if c = y then 1 else -1

/-- Shared backward trunk vector `P_{>0}(e_y - e_o)` evaluated using a fixed gate mask
`gateMask k r = symSecant arch.act.σ arch.act.h (preAct arch θ x_ref k.castSucc r)`. -/
def maskedTrunkBackprop (arch : MLPArch) (θ : MLPParams arch)
    (gateMask : (k : Fin arch.depth) → Fin (arch.widths k.castSucc.succ) → ℝ)
    (y : Fin (arch.widths (Fin.last (arch.depth + 1)))) :
    (k : Fin (arch.depth + 1)) → Fin (arch.widths k.succ) → ℝ :=
  Fin.reverseInduction
    (binContrastDir y)
    (fun k v_next r =>
      gateMask k r * ∑ o : Fin (arch.widths k.succ.succ), (θ k.succ).W o r * v_next o)

/-- First-layer shared backward trunk vector in `EuclideanSpace ℝ (Fin (arch.widths 1))`. -/
def firstLayerTrunkVec (arch : MLPArch) (θ : MLPParams arch)
    (gateMask : (k : Fin arch.depth) → Fin (arch.widths k.castSucc.succ) → ℝ)
    (y : Fin (arch.widths (Fin.last (arch.depth + 1)))) :
    EuclideanSpace ℝ (Fin (arch.widths 1)) :=
  WithLp.equiv 2 (Fin (arch.widths 1) → ℝ) |>.symm (maskedTrunkBackprop arch θ gateMask y 0)

/-- Binary CE logit residual factors as `-ω(f, y) * binContrastDir y` whenever `C = 2`. -/
lemma ceLogitResidual_eq_neg_binResid_mul {C : ℕ} (hC : C = 2) (f : Fin C → ℝ) (y c : Fin C) :
    ceLogitResidual f y c = -binResid f y * binContrastDir y c := by
  subst hC; dsimp [ceLogitResidual, binResid, binContrastDir]
  have hden : ∑ o : Fin 2, Real.exp (f o) = Real.exp (f 0) + Real.exp (f 1) := Fin.sum_univ_two _
  have hden0 : Real.exp (f 0) + Real.exp (f 1) ≠ 0 := ne_of_gt (by positivity)
  fin_cases y <;> fin_cases c <;> simp [hden] <;> field_simp <;> ring

/-- Exact collinearity of arbitrary-depth backprop sensitivities on a valley-constant gate cone. -/
lemma backpropSens_eq_neg_binResid_mul_trunk (arch : MLPArch)
    (hC : arch.widths (Fin.last (arch.depth + 1)) = 2) (θ : MLPParams arch)
    (gateMask : (k : Fin arch.depth) → Fin (arch.widths k.castSucc.succ) → ℝ)
    (x : Fin (arch.widths 0) → ℝ) (y : Fin (arch.widths (Fin.last (arch.depth + 1))))
    (hmask : ∀ (k : Fin arch.depth) (r : Fin (arch.widths k.castSucc.succ)),
      Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.symSecant arch.act.σ arch.act.h (preAct arch θ x k.castSucc r) = gateMask k r) :
    ∀ (k : Fin (arch.depth + 1)) (r : Fin (arch.widths k.succ)),
      backpropSens arch θ x y k r =
        -binResid (forwardActs arch θ x (Fin.last (arch.depth + 1))) y *
          maskedTrunkBackprop arch θ gateMask y k r := by
  intro k; refine Fin.reverseInduction (fun r => ?_) (fun j ih r => ?_) k
  · dsimp [backpropSens, maskedTrunkBackprop]
    rw [Fin.reverseInduction_last, Fin.reverseInduction_last]
    exact ceLogitResidual_eq_neg_binResid_mul hC _ y r
  · dsimp [backpropSens, maskedTrunkBackprop]
    rw [Fin.reverseInduction_castSucc, Fin.reverseInduction_castSucc, hmask j r]
    have hsum_eq : ∑ o : Fin (arch.widths j.succ.succ), (θ j.succ).W o r * backpropSens arch θ x y j.succ o =
        -binResid (forwardActs arch θ x (Fin.last (arch.depth + 1))) y *
          ∑ o : Fin (arch.widths j.succ.succ), (θ j.succ).W o r * maskedTrunkBackprop arch θ gateMask y j.succ o := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => by rw [ih o]; ring
    change gateMask j r * ∑ o, (θ j.succ).W o r * backpropSens arch θ x y j.succ o =
      -binResid (forwardActs arch θ x (Fin.last (arch.depth + 1))) y *
        (gateMask j r * ∑ o, (θ j.succ).W o r * maskedTrunkBackprop arch θ gateMask y j.succ o)
    rw [hsum_eq]; ring

/-- Vector form at layer 0: `firstLayerSens arch θ x y = (-ω) • firstLayerTrunkVec arch θ gateMask y`. -/
lemma firstLayerSens_eq_neg_binResid_smul_trunk (arch : MLPArch)
    (hC : arch.widths (Fin.last (arch.depth + 1)) = 2) (θ : MLPParams arch)
    (gateMask : (k : Fin arch.depth) → Fin (arch.widths k.castSucc.succ) → ℝ)
    (x : Fin (arch.widths 0) → ℝ) (y : Fin (arch.widths (Fin.last (arch.depth + 1))))
    (hmask : ∀ (k : Fin arch.depth) (r : Fin (arch.widths k.castSucc.succ)),
      Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.symSecant arch.act.σ arch.act.h (preAct arch θ x k.castSucc r) = gateMask k r) :
    firstLayerSens arch θ x y =
      (-binResid (forwardActs arch θ x (Fin.last (arch.depth + 1))) y) •
        firstLayerTrunkVec arch θ gateMask y := by
  ext r
  simp only [firstLayerSens, firstLayerTrunkVec, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul]
  exact backpropSens_eq_neg_binResid_mul_trunk arch hC θ gateMask x y hmask 0 r

/-- Binary CE residual equals `(1 + exp(f y - f o))⁻¹` for `o ≠ y`. -/
lemma binResid_eq_inv_one_add_exp {C : ℕ} (hC : C = 2) (f : Fin C → ℝ) (y o : Fin C) (hyo : o ≠ y) :
    binResid f y = (1 + Real.exp (f y - f o))⁻¹ := by
  subst hC; dsimp [binResid]; rw [Fin.sum_univ_two _, Real.exp_sub]
  have h0 : Real.exp (f 0) ≠ 0 := (Real.exp_pos _).ne'
  have h1 : Real.exp (f 1) ≠ 0 := (Real.exp_pos _).ne'
  have hs : Real.exp (f 0) + Real.exp (f 1) ≠ 0 := by positivity
  fin_cases y <;> fin_cases o <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hyo ⊢
  · exact absurd rfl hyo
  · have : 1 + Real.exp (f 0) / Real.exp (f 1) ≠ 0 := by positivity
    field_simp; ring
  · have : 1 + Real.exp (f 1) / Real.exp (f 0) ≠ 0 := by positivity
    field_simp; ring
  · exact absurd rfl hyo

/-- Positivity of binary CE residual `0 < binResid f y`. -/
lemma binResid_pos {C : ℕ} (hC : C = 2) (f : Fin C → ℝ) (y : Fin C) :
    0 < binResid f y := by
  subst hC; dsimp [binResid]
  rw [Fin.sum_univ_two _]
  have h0 : 0 < Real.exp (f 0) := Real.exp_pos _
  have h1 : 0 < Real.exp (f 1) := Real.exp_pos _
  fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    · rw [sub_pos, div_lt_one (by linarith)]; linarith

/-- Upper bound `binResid f y ≤ 1` for binary CE residuals (`C = 2`). -/
lemma binResid_le_one {C : ℕ} (hC : C = 2) (f : Fin C → ℝ) (y : Fin C) :
    binResid f y ≤ 1 := by
  have _ := hC; unfold binResid
  have hnn : 0 ≤ Real.exp (f y) / ∑ o : Fin C, Real.exp (f o) :=
    div_nonneg (Real.exp_nonneg (f y)) (Finset.sum_nonneg fun o _ => Real.exp_nonneg (f o))
  linarith

/-- Softmax residual ratio bound: `|(f₁ y - f₁ o) - (f₂ y - f₂ o)| ≤ Δ` implies
`ω(f₁, y) ≤ exp(Δ) * ω(f₂, y)`. -/
lemma binResid_le_exp_mul {C : ℕ} (hC : C = 2) (f₁ f₂ : Fin C → ℝ) (y o : Fin C) (hyo : o ≠ y)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hspread : |(f₁ y - f₁ o) - (f₂ y - f₂ o)| ≤ Δ) :
    binResid f₁ y ≤ Real.exp Δ * binResid f₂ y := by
  rw [binResid_eq_inv_one_add_exp hC f₁ y o hyo, binResid_eq_inv_one_add_exp hC f₂ y o hyo]
  have hm1 : 0 < 1 + Real.exp (f₁ y - f₁ o) := by positivity
  have hm2 : 0 < 1 + Real.exp (f₂ y - f₂ o) := by positivity
  have hle_exp : Real.exp (f₂ y - f₂ o) ≤ Real.exp Δ * Real.exp (f₁ y - f₁ o) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [abs_le.mp hspread])
  have h1_le : (1 : ℝ) ≤ Real.exp Δ := Real.one_le_exp hΔ
  rw [← div_eq_mul_inv, le_div_iff₀ hm2, inv_mul_le_iff₀ hm1]; nlinarith

/-- **Discharge of Premise (1) (`hdisp`)**: On any nonempty valley `U` with binary CE, constant `(M2)`
`symSecant` gates, and margin spread `≤ Δ`, `0 < ω_bar` and `‖δ_0(s) - δ̄_0‖ ≤ (exp Δ - 1) * ‖δ̄_0‖` on `U`. -/
lemma valley_relative_dispersion_le (arch : MLPArch)
    (hC : arch.widths (Fin.last (arch.depth + 1)) = 2)
    {n : ℕ} (X : Fin n → Fin (arch.widths 0) → ℝ)
    (y o : Fin (arch.widths (Fin.last (arch.depth + 1)))) (hyo : o ≠ y)
    (θ : MLPParams arch) (gateMask : (k : Fin arch.depth) → Fin (arch.widths k.castSucc.succ) → ℝ)
    (U : Finset (Fin n)) (hU_ne : U.Nonempty)
    (hmask : ∀ s ∈ U, ∀ (k : Fin arch.depth) (r : Fin (arch.widths k.castSucc.succ)),
      Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.symSecant arch.act.σ arch.act.h (preAct arch θ (X s) k.castSucc r) = gateMask k r)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hspread : ∀ s ∈ U, ∀ s' ∈ U,
      |(forwardActs arch θ (X s) (Fin.last (arch.depth + 1)) y -
          forwardActs arch θ (X s) (Fin.last (arch.depth + 1)) o) -
       (forwardActs arch θ (X s') (Fin.last (arch.depth + 1)) y -
          forwardActs arch θ (X s') (Fin.last (arch.depth + 1)) o)| ≤ Δ) :
    let ω : Fin n → ℝ := fun s => binResid (forwardActs arch θ (X s) (Fin.last (arch.depth + 1))) y
    let ω_bar : ℝ := (U.card : ℝ)⁻¹ * ∑ s ∈ U, ω s
    let δ_bar := (-ω_bar) • firstLayerTrunkVec arch θ gateMask y
    0 < ω_bar ∧
    ∀ s ∈ U, ‖firstLayerSens arch θ (X s) y - δ_bar‖ ≤ (Real.exp Δ - 1) * ‖δ_bar‖ := by
  intro ω ω_bar δ_bar
  have hcard_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
  have hcard0 : (U.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hω_pos : ∀ s ∈ U, 0 < ω s := fun s _ => binResid_pos hC _ y
  have hωbar_pos : 0 < ω_bar := mul_pos (inv_pos.mpr hcard_pos) (Finset.sum_pos hω_pos hU_ne)
  refine ⟨hωbar_pos, fun s hsU => ?_⟩
  rw [firstLayerSens_eq_neg_binResid_smul_trunk arch hC θ gateMask (X s) y (hmask s hsU)]
  have hsub : (-ω s) • firstLayerTrunkVec arch θ gateMask y - δ_bar =
      (-(ω s - ω_bar)) • firstLayerTrunkVec arch θ gateMask y := by
    dsimp [δ_bar]; rw [← sub_smul]; congr 1; ring
  have hδnorm : ‖δ_bar‖ = ω_bar * ‖firstLayerTrunkVec arch θ gateMask y‖ := by
    dsimp [δ_bar]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hωbar_pos]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, hδnorm]
  have h_upper : ω s ≤ Real.exp Δ * ω_bar := by
    have hsum : (U.card : ℝ) * ω s ≤ Real.exp Δ * ∑ s' ∈ U, ω s' := by
      calc (U.card : ℝ) * ω s = ∑ _s' ∈ U, ω s := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s' ∈ U, Real.exp Δ * ω s' :=
            Finset.sum_le_sum fun s' hs' => binResid_le_exp_mul hC _ _ y o hyo hΔ (hspread s hsU s' hs')
        _ = Real.exp Δ * ∑ s' ∈ U, ω s' := by rw [Finset.mul_sum]
    dsimp [ω_bar]
    calc ω s = (U.card : ℝ)⁻¹ * ((U.card : ℝ) * ω s) := by field_simp
      _ ≤ (U.card : ℝ)⁻¹ * (Real.exp Δ * ∑ s' ∈ U, ω s') :=
          mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hcard_pos).le
      _ = Real.exp Δ * ((U.card : ℝ)⁻¹ * ∑ s' ∈ U, ω s') := by ring
  have h_lower : ω_bar ≤ Real.exp Δ * ω s := by
    have hsum : ∑ s' ∈ U, ω s' ≤ (U.card : ℝ) * (Real.exp Δ * ω s) := by
      calc ∑ s' ∈ U, ω s' ≤ ∑ _s' ∈ U, (Real.exp Δ * ω s) :=
            Finset.sum_le_sum fun s' hs' => binResid_le_exp_mul hC _ _ y o hyo hΔ (hspread s' hs' s hsU)
        _ = (U.card : ℝ) * (Real.exp Δ * ω s) := by rw [Finset.sum_const, nsmul_eq_mul]
    dsimp [ω_bar]
    calc (U.card : ℝ)⁻¹ * ∑ s' ∈ U, ω s'
        ≤ (U.card : ℝ)⁻¹ * ((U.card : ℝ) * (Real.exp Δ * ω s)) :=
          mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hcard_pos).le
      _ = Real.exp Δ * ω s := by field_simp
  have habs_le : |ω s - ω_bar| ≤ (Real.exp Δ - 1) * ω_bar := by
    rw [abs_le]; refine ⟨?_, by linarith⟩
    by_cases hle : ω s ≤ ω_bar <;> [nlinarith [Real.one_le_exp hΔ, hω_pos s hsU]; linarith]
  calc |ω s - ω_bar| * ‖firstLayerTrunkVec arch θ gateMask y‖
      ≤ ((Real.exp Δ - 1) * ω_bar) * ‖firstLayerTrunkVec arch θ gateMask y‖ :=
        mul_le_mul_of_nonneg_right habs_le (norm_nonneg _)
    _ = (Real.exp Δ - 1) * (ω_bar * ‖firstLayerTrunkVec arch θ gateMask y‖) := by ring

/-- **Discharge of Premise (3) (`hdraw`) under Random Reshuffling (RR)**:
Once-per-epoch hits (`∑ b, hits_star b ≤ 1`) and epoch trunk variation `κ_ep` deterministically yield
`∑ b, hits_star b * a b ≤ (κ_ep / (K * m_b)) * ∑ b, m_b * a b`. -/
lemma rr_epoch_draw_ratio_le {K m_b : ℕ} (hK : 0 < K) (hm_b : 0 < m_b)
    (hits_star : Fin K → ℕ) (a : Fin K → ℝ) {κ_ep : ℝ}
    (ha_nn : ∀ b, 0 ≤ a b) (honce : ∑ b : Fin K, hits_star b ≤ 1)
    (hvar : ∀ b₁ b₂ : Fin K, a b₁ ≤ κ_ep * a b₂) :
    ∑ b : Fin K, (hits_star b : ℝ) * a b ≤
      (κ_ep / ((K : ℝ) * (m_b : ℝ))) * ∑ b : Fin K, (m_b : ℝ) * a b := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hm_pos : (0 : ℝ) < (m_b : ℝ) := Nat.cast_pos.mpr hm_b
  have hK0 : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hm0 : (m_b : ℝ) ≠ 0 := hm_pos.ne'
  have h_avg : ∀ b₀ : Fin K, a b₀ ≤ (κ_ep / (K : ℝ)) * ∑ b : Fin K, a b := fun b₀ => by
    have hsum : (K : ℝ) * a b₀ ≤ κ_ep * ∑ b : Fin K, a b := by
      calc (K : ℝ) * a b₀ = ∑ _b : Fin K, a b₀ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ b : Fin K, κ_ep * a b := Finset.sum_le_sum fun b _ => hvar b₀ b
        _ = κ_ep * ∑ b : Fin K, a b := by rw [Finset.mul_sum]
    calc a b₀ = (K : ℝ)⁻¹ * ((K : ℝ) * a b₀) := by field_simp
      _ ≤ (K : ℝ)⁻¹ * (κ_ep * ∑ b : Fin K, a b) := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hK_pos).le
      _ = (κ_ep / (K : ℝ)) * ∑ b : Fin K, a b := by ring
  have hsum_cast : (∑ b : Fin K, (hits_star b : ℝ)) ≤ 1 := by rw [← Nat.cast_sum]; exact_mod_cast honce
  have hsum_a_nn : 0 ≤ ∑ b : Fin K, a b := Finset.sum_nonneg fun b _ => ha_nn b
  by_cases hzero : ∀ b : Fin K, a b = 0
  · simp [hzero]
  have hκ_nn : 0 ≤ κ_ep := by
    push Not at hzero; rcases hzero with ⟨b₀, hb₀⟩
    nlinarith [lt_of_le_of_ne (ha_nn b₀) (Ne.symm hb₀), hvar b₀ b₀]
  have hbound : ∑ b : Fin K, (hits_star b : ℝ) * a b ≤ (κ_ep / (K : ℝ)) * ∑ b : Fin K, a b := by
    calc ∑ b : Fin K, (hits_star b : ℝ) * a b
        ≤ ∑ b : Fin K, (hits_star b : ℝ) * ((κ_ep / (K : ℝ)) * ∑ b' : Fin K, a b') :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h_avg b) (Nat.cast_nonneg _)
      _ = (∑ b : Fin K, (hits_star b : ℝ)) * ((κ_ep / (K : ℝ)) * ∑ b' : Fin K, a b') := by rw [← Finset.sum_mul]
      _ ≤ 1 * ((κ_ep / (K : ℝ)) * ∑ b' : Fin K, a b') := mul_le_mul_of_nonneg_right hsum_cast (by positivity)
      _ = (κ_ep / (K : ℝ)) * ∑ b' : Fin K, a b' := one_mul _
  refine le_trans hbound (le_of_eq ?_); rw [← Finset.mul_sum]; field_simp

lemma discharged_rr_ratio_core
    (arch : MLPArch) (hC : arch.widths (Fin.last (arch.depth + 1)) = 2)
    {n m_b m_clean K E : ℕ} (hm_b : 0 < m_b) (hm_clean : 0 < m_clean) (hK : 0 < K) (hE : 0 < E)
    (X : Fin n → Fin (arch.widths 0) → ℝ) (y o : Fin (arch.widths (Fin.last (arch.depth + 1))))
    (hyo : o ≠ y) (Y : Fin n → Fin (arch.widths (Fin.last (arch.depth + 1))))
    (U : Finset (Fin n)) (hY_pure : ∀ s ∈ U, Y s = y)
    {η r_star β_c Δ c_priv κ_ep : ℝ} (hη : 0 < η) (hr : 0 < r_star) (hβ : 0 < β_c)
    (hΔ_nn : 0 ≤ Δ) (hΔ_lt : Real.exp Δ < 2) (hc_priv_nn : 0 ≤ c_priv)
    (B : Fin E → Fin K → Fin m_b → Fin n) (θ : Fin E → Fin K → MLPParams arch)
    (hU_ne : U.Nonempty) (hB_clean : ∀ e b, m_clean ≤ batchHits (B e b) U)
    (s_star : Fin n) (hRR_once : ∀ e : Fin E, ∑ b : Fin K, batchHits (B e b) {s_star} ≤ 1)
    (e_star e_coh : Fin (arch.widths 0) → ℝ)
    (hpriv : ∀ s : Fin n, inputDot (X s) e_star = if s = s_star then r_star else 0)
    (hcoh : ∀ s ∈ U, β_c ≤ inputDot (X s) e_coh)
    (hcoh_out : ∀ e b slot, B e b slot ∉ U → inputDot (X (B e b slot)) e_coh = 0)
    (gateMask : Fin E → Fin K → (k : Fin arch.depth) → Fin (arch.widths k.castSucc.succ) → ℝ)
    (hmask_U : ∀ e b, ∀ s ∈ U, ∀ (k : Fin arch.depth) (r : Fin (arch.widths k.castSucc.succ)),
      Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.symSecant arch.act.σ arch.act.h (preAct arch (θ e b) (X s) k.castSucc r) = gateMask e b k r)
    (htrunk_ne : ∀ e b, firstLayerTrunkVec arch (θ e b) (gateMask e b) y ≠ 0)
    (hspread : ∀ e b, ∀ s ∈ U, ∀ s' ∈ U,
      |(forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1)) y -
          forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1)) o) -
       (forwardActs arch (θ e b) (X s') (Fin.last (arch.depth + 1)) y -
          forwardActs arch (θ e b) (X s') (Fin.last (arch.depth + 1)) o)| ≤ Δ)
    (hsens_star : ∀ e b,
      let ω_bar := (U.card : ℝ)⁻¹ * ∑ s ∈ U,
        binResid (forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1))) y
      ‖firstLayerSens arch (θ e b) (X s_star) (Y s_star)‖ ≤
        c_priv * ‖(-ω_bar) • firstLayerTrunkVec arch (θ e b) (gateMask e b) y‖)
    (hκ_ep : ∀ e b₁ b₂,
      let ω := fun b s => binResid (forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1))) y
      let ω_bar := fun b => (U.card : ℝ)⁻¹ * ∑ s ∈ U, ω b s
      ‖(-ω_bar b₁) • firstLayerTrunkVec arch (θ e b₁) (gateMask e b₁) y‖ ≤
        κ_ep * ‖(-ω_bar b₂) • firstLayerTrunkVec arch (θ e b₂) (gateMask e b₂) y‖) :
    let ω := fun e b s => binResid (forwardActs arch (θ e b) (X s) (Fin.last (arch.depth + 1))) y
    let ω_bar := fun e b => (U.card : ℝ)⁻¹ * ∑ s ∈ U, ω e b s
    let δ_bar := fun e b => (-ω_bar e b) • firstLayerTrunkVec arch (θ e b) (gateMask e b) y
    let u_hat := fun e b => (‖δ_bar e b‖⁻¹) • (-δ_bar e b)
    let Δ_priv := ∑ e : Fin E, ∑ b : Fin K, firstLayerStepAction arch X Y η (B e b) (θ e b) e_star
    let W_coh  := ∑ e : Fin E, ∑ b : Fin K,
      inner ℝ (u_hat e b) (firstLayerStepAction arch X Y η (B e b) (θ e b) e_coh)
    0 < W_coh ∧
    ‖Δ_priv‖ / W_coh ≤
      (κ_ep / ((K : ℝ) * (m_clean : ℝ))) * (r_star / β_c) * (c_priv / (2 - Real.exp Δ)) := by
  intro ω ω_bar δ_bar u_hat Δ_priv W_coh
  have hm_pos : (0 : ℝ) < (m_b : ℝ) := Nat.cast_pos.mpr hm_b
  have hmc_pos : (0 : ℝ) < (m_clean : ℝ) := Nat.cast_pos.mpr hm_clean
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hstep_disp : ∀ e b, 0 < ω_bar e b ∧ 0 < ‖δ_bar e b‖ ∧
      ∀ s ∈ U, ‖firstLayerSens arch (θ e b) (X s) (Y s) - δ_bar e b‖ ≤
        (Real.exp Δ - 1) * ‖δ_bar e b‖ := fun e b => by
    have hD := valley_relative_dispersion_le arch hC X y o hyo (θ e b) (gateMask e b) U hU_ne
      (hmask_U e b) hΔ_nn (hspread e b)
    have hδp : 0 < ‖δ_bar e b‖ := by
      dsimp [δ_bar]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hD.1]
      exact mul_pos hD.1 (norm_pos_iff.mpr (htrunk_ne e b))
    exact ⟨hD.1, hδp, fun s hs => by rw [hY_pure s hs]; exact hD.2 s hs⟩
  set C_U := ∑ e : Fin E, ∑ b : Fin K, (η / (m_b : ℝ)) * ((m_clean : ℝ) * ‖δ_bar e b‖)
  set C_p := ∑ e : Fin E, ∑ b : Fin K,
    (η / (m_b : ℝ)) * ((batchHits (B e b) {s_star} : ℝ) * ‖δ_bar e b‖)
  have hCU_pos : 0 < C_U := Finset.sum_pos (fun e _ => Finset.sum_pos (fun b _ => by
    have := (hstep_disp e b).2.1; positivity) ⟨⟨0, hK⟩, Finset.mem_univ _⟩) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
  have hdraw_all : C_p ≤ (κ_ep / ((K : ℝ) * (m_clean : ℝ))) * C_U := by
    dsimp [C_p, C_U]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e _ => ?_
    have hep := rr_epoch_draw_ratio_le hK hm_clean (fun b => batchHits (B e b) {s_star})
      (fun b => ‖δ_bar e b‖) (fun _ => norm_nonneg _) (hRR_once e) (fun b₁ b₂ => hκ_ep e b₁ b₂)
    calc ∑ b : Fin K, (η / (m_b : ℝ)) * ((batchHits (B e b) {s_star} : ℝ) * ‖δ_bar e b‖)
        = (η / (m_b : ℝ)) * ∑ b : Fin K, (batchHits (B e b) {s_star} : ℝ) * ‖δ_bar e b‖ := by rw [← Finset.mul_sum]
      _ ≤ (η / (m_b : ℝ)) * ((κ_ep / ((K : ℝ) * (m_clean : ℝ))) * ∑ b : Fin K, (m_clean : ℝ) * ‖δ_bar e b‖) :=
          mul_le_mul_of_nonneg_left hep (div_nonneg hη.le hm_pos.le)
      _ = _ := by rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hpriv_le : ‖Δ_priv‖ ≤ (κ_ep / ((K : ℝ) * (m_clean : ℝ))) * r_star * c_priv * C_U := by
    have hp1 : ‖Δ_priv‖ ≤ r_star * c_priv * C_p := by
      calc ‖Δ_priv‖ ≤ ∑ e : Fin E, ∑ b : Fin K, ‖firstLayerStepAction arch X Y η (B e b) (θ e b) e_star‖ :=
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ e : Fin E, ∑ b : Fin K,
              (η / (m_b : ℝ)) * (batchHits (B e b) {s_star} : ℝ) * r_star * (c_priv * ‖δ_bar e b‖) :=
            Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun b _ => by
              have h0 := private_step_norm_le (ε := 0) arch X Y hη hm_b hr (B e b) (θ e b) s_star e_star hpriv
                (firstLayerSens arch (θ e b) (X s_star) (Y s_star)) (by simp)
              have hfac : 0 ≤ (η / (m_b : ℝ)) * (batchHits (B e b) {s_star} : ℝ) * r_star := by positivity
              linarith [mul_le_mul_of_nonneg_left (hsens_star e b) hfac]
        _ = r_star * c_priv * C_p := by
            dsimp [C_p]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    calc ‖Δ_priv‖ ≤ r_star * c_priv * C_p := hp1
      _ ≤ r_star * c_priv * ((κ_ep / ((K : ℝ) * (m_clean : ℝ))) * C_U) :=
          mul_le_mul_of_nonneg_left hdraw_all (mul_nonneg hr.le hc_priv_nn)
      _ = _ := by ring
  have hcoh_ge : β_c * (2 - Real.exp Δ) * C_U ≤ W_coh := by
    dsimp [W_coh, C_U]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_
    have hδp : 0 < ‖δ_bar e b‖ := (hstep_disp e b).2.1
    have hu_norm : ‖u_hat e b‖ = 1 := by
      dsimp [u_hat]; rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδp), inv_mul_cancel₀ hδp.ne']
    have halign : inner ℝ (u_hat e b) (-δ_bar e b) = ‖δ_bar e b‖ := by
      dsimp [u_hat]; rw [inner_smul_left, real_inner_self_eq_norm_sq, norm_neg]; simp only [conj_trivial]; field_simp [hδp.ne']
    rw [firstLayerStepAction_eq_neg_smul_sum, inner_smul_right, inner_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun slot : Fin m_b => B e b slot ∈ U),
      Finset.sum_eq_zero (s := Finset.univ.filter (fun slot : Fin m_b => ¬ B e b slot ∈ U))
        (fun slot hslot => by rw [hcoh_out e b slot (Finset.mem_filter.mp hslot).2, zero_smul, inner_zero_right]),
      add_zero]
    have hin : (m_clean : ℝ) * (β_c * (2 - Real.exp Δ) * ‖δ_bar e b‖) ≤
        ∑ slot ∈ Finset.univ.filter (fun slot : Fin m_b => B e b slot ∈ U),
          -(inner ℝ (u_hat e b) (inputDot (X (B e b slot)) e_coh •
            firstLayerSens arch (θ e b) (X (B e b slot)) (Y (B e b slot)))) := by
      have hslot : ∀ slot ∈ Finset.univ.filter (fun slot : Fin m_b => B e b slot ∈ U),
          β_c * (2 - Real.exp Δ) * ‖δ_bar e b‖ ≤
            -(inner ℝ (u_hat e b) (inputDot (X (B e b slot)) e_coh •
              firstLayerSens arch (θ e b) (X (B e b slot)) (Y (B e b slot)))) := fun slot hslot => by
        have hsU : B e b slot ∈ U := (Finset.mem_filter.mp hslot).2
        rw [inner_smul_right]
        set d := firstLayerSens arch (θ e b) (X (B e b slot)) (Y (B e b slot)) - δ_bar e b
        have hcs : inner ℝ (u_hat e b) d ≤ (Real.exp Δ - 1) * ‖δ_bar e b‖ := by
          have h1 := abs_real_inner_le_norm (u_hat e b) d; rw [hu_norm, one_mul] at h1
          exact le_trans (le_abs_self _) (le_trans h1 ((hstep_disp e b).2.2 _ hsU))
        have hlb : (2 - Real.exp Δ) * ‖δ_bar e b‖ ≤
            -(inner ℝ (u_hat e b) (firstLayerSens arch (θ e b) (X (B e b slot)) (Y (B e b slot)))) := by
          rw [show firstLayerSens arch (θ e b) (X (B e b slot)) (Y (B e b slot)) = δ_bar e b + d from
            (add_sub_cancel _ _).symm, inner_add_right]
          linarith [inner_neg_right (𝕜 := ℝ) (u_hat e b) (δ_bar e b)]
        have h1 : β_c * ((2 - Real.exp Δ) * ‖δ_bar e b‖) ≤
            inputDot (X (B e b slot)) e_coh * ((2 - Real.exp Δ) * ‖δ_bar e b‖) :=
          mul_le_mul_of_nonneg_right (hcoh _ hsU) (mul_nonneg (by linarith) hδp.le)
        have h2 : inputDot (X (B e b slot)) e_coh * ((2 - Real.exp Δ) * ‖δ_bar e b‖) ≤
            inputDot (X (B e b slot)) e_coh *
              (-(inner ℝ (u_hat e b) (firstLayerSens arch (θ e b) (X (B e b slot)) (Y (B e b slot))))) :=
          mul_le_mul_of_nonneg_left hlb (le_trans hβ.le (hcoh _ hsU))
        linarith
      calc (m_clean : ℝ) * (β_c * (2 - Real.exp Δ) * ‖δ_bar e b‖)
          ≤ (batchHits (B e b) U : ℝ) * (β_c * (2 - Real.exp Δ) * ‖δ_bar e b‖) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hB_clean e b))
              (mul_nonneg (mul_nonneg hβ.le (by linarith)) hδp.le)
        _ = ∑ _slot ∈ Finset.univ.filter (fun slot : Fin m_b => B e b slot ∈ U),
              (β_c * (2 - Real.exp Δ) * ‖δ_bar e b‖) := by
            dsimp [batchHits]; rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hslot
    rw [Finset.sum_neg_distrib] at hin
    linarith [mul_le_mul_of_nonneg_left hin (div_nonneg hη.le hm_pos.le)]
  have hden_lb_pos : 0 < β_c * (2 - Real.exp Δ) * C_U := mul_pos (mul_pos hβ (sub_pos.mpr hΔ_lt)) hCU_pos
  have hden_pos : 0 < W_coh := lt_of_lt_of_le hden_lb_pos hcoh_ge
  refine ⟨hden_pos, le_trans (le_trans (div_le_div_of_nonneg_right hpriv_le hden_pos.le)
    (div_le_div_of_nonneg_left (le_trans (norm_nonneg _) hpriv_le) hden_lb_pos hcoh_ge)) (le_of_eq ?_)⟩
  have hCU0 : C_U ≠ 0 := hCU_pos.ne'; have hβ0 : β_c ≠ 0 := hβ.ne'
  have h20 : 2 - Real.exp Δ ≠ 0 := (sub_pos.mpr hΔ_lt).ne'; field_simp

lemma binContrastDir_eq_neg_of_ne {C : ℕ} (hC : C = 2) {y₁ y₂ : Fin C} (hne : y₁ ≠ y₂) (c : Fin C) :
    binContrastDir y₁ c = -binContrastDir y₂ c := by
  subst hC; fin_cases y₁ <;> fin_cases y₂ <;> fin_cases c <;> simp_all [binContrastDir]

/-- Opposite binary labels negate the shared trunk vector, preserving `‖firstLayerTrunkVec‖`. -/
lemma norm_firstLayerTrunkVec_eq (arch : MLPArch)
    (hC : arch.widths (Fin.last (arch.depth + 1)) = 2) (θ : MLPParams arch)
    (gateMask : (k : Fin arch.depth) → Fin (arch.widths k.castSucc.succ) → ℝ)
    (y₁ y₂ : Fin (arch.widths (Fin.last (arch.depth + 1)))) :
    ‖firstLayerTrunkVec arch θ gateMask y₁‖ = ‖firstLayerTrunkVec arch θ gateMask y₂‖ := by
  by_cases heq : y₁ = y₂
  · rw [heq]
  · have hneg : ∀ (k : Fin (arch.depth + 1)) (r : Fin (arch.widths k.succ)),
        maskedTrunkBackprop arch θ gateMask y₁ k r = -maskedTrunkBackprop arch θ gateMask y₂ k r := by
      intro k; refine Fin.reverseInduction (fun r => ?_) (fun j ih r => ?_) k
      · dsimp [maskedTrunkBackprop]; rw [Fin.reverseInduction_last, Fin.reverseInduction_last]
        exact binContrastDir_eq_neg_of_ne hC heq r
      · dsimp [maskedTrunkBackprop]; rw [Fin.reverseInduction_castSucc, Fin.reverseInduction_castSucc]
        have hs : ∑ o : Fin (arch.widths j.succ.succ), (θ j.succ).W o r * maskedTrunkBackprop arch θ gateMask y₁ j.succ o =
            -∑ o : Fin (arch.widths j.succ.succ), (θ j.succ).W o r * maskedTrunkBackprop arch θ gateMask y₂ j.succ o := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun o _ => by rw [ih o]; ring
        change gateMask j r * ∑ o, (θ j.succ).W o r * maskedTrunkBackprop arch θ gateMask y₁ j.succ o =
          -(gateMask j r * ∑ o, (θ j.succ).W o r * maskedTrunkBackprop arch θ gateMask y₂ j.succ o)
        rw [hs]; ring
    have hv : firstLayerTrunkVec arch θ gateMask y₁ = -firstLayerTrunkVec arch θ gateMask y₂ := by
      ext r; simp only [firstLayerTrunkVec, WithLp.equiv_symm_apply, PiLp.neg_apply]; exact hneg 0 r
    rw [hv, norm_neg]

end
end
end Paper.Library.CoherentFitting.SpectralAndHinges.RatioDischarge
