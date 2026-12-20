module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration
public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition
public import Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
public import Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BalancedScaleRegime`

Design Law 1 (`BalancedRatchetScaleRegime`), Lock 2 (`m_star`), and single-class
Design Law 2 pure `L^2(π)` second-moment Markov bound (`emp_l2_moment_markov_prob`).
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix Classical RealInnerProductSpace
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration (multihopCriticalWidth)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition
  (multihopMultiClassCriticalWidth)
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
  (prodWeight)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Design Law 1 (`BalancedRatchetScaleRegime`) & Lock 2 (`m_star`) -/

/-- **Design Law 1 (`BalancedRatchetScaleRegime`)**: Dimensionless scale-ratio contract isolating
the three balanced ratchet scales for any `(M2)` mother wavelet `W : OrderKJetMotherWavelet`:
1. Active-window input scale `σ_1 > 0` satisfying `σ_1 * R_X ≤ r_act / 2` where
   `r_act := W.κ_wave / (2 ^ W.k_star * W.L_σ)`.
2. Hidden spatial propagation gain `σ_hid > 0` satisfying `W.L_σ * (4 * σ_hid) ≤ 1 / 2`
   (realized at `σ_hid = 1 / (8 * W.L_σ)` with exact transverse contraction `c_trans = 1/2 < 1`).
3. Dimensionless step sizes `(η_1, η_hid, η_out)` with `0 < η_1`, `0 ≤ η_hid`, `0 < η_out ≤ 1`,
   and `η_hid ≤ η_out`. -/
structure BalancedRatchetScaleRegime (W : OrderKJetMotherWavelet) where
  R_X : ℝ
  σ_1 : ℝ
  σ_hid : ℝ
  η_1 : ℝ
  η_hid : ℝ
  η_out : ℝ
  hRX_pos : 0 < R_X
  hσ1_pos : 0 < σ_1
  hσhid_pos : 0 < σ_hid
  hη1_pos : 0 < η_1
  hηhid_nn : 0 ≤ η_hid
  hηout_pos : 0 < η_out
  hηout_le1 : η_out ≤ 1
  hη_ratio : η_hid ≤ η_out
  h_active_window : σ_1 * R_X ≤ (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) / 2
  h_hidden_gain : W.L_σ * (4 * σ_hid) ≤ 1 / 2

/-- Parametric non-vacuous witness of `BalancedRatchetScaleRegime W` for ANY
`W : OrderKJetMotherWavelet` and ANY `R_X > 0`, realizing `σ_hid = 1 / (8 * W.L_σ)`
(`c_trans = 1/2 < 1`) and strictly positive `0 < σ_1`. -/
def witnessBalancedRatchetScaleRegime (W : OrderKJetMotherWavelet) {R_X : ℝ} (hRX : 0 < R_X) :
    BalancedRatchetScaleRegime W :=
  { R_X := R_X
    σ_1 := (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) / (2 * R_X)
    σ_hid := 1 / (8 * W.L_σ), η_1 := 1 / 4, η_hid := 1 / 16, η_out := 1 / 4
    hRX_pos := hRX
    hσ1_pos := by have := W.hκ_pos; have := W.hL_pos; positivity
    hσhid_pos := by have := W.hL_pos; positivity
    hη1_pos := by norm_num, hηhid_nn := by norm_num, hηout_pos := by norm_num
    hηout_le1 := by norm_num, hη_ratio := by norm_num
    h_active_window := by
      field_simp [hRX.ne', W.hL_pos.ne', pow_ne_zero W.k_star two_ne_zero]; exact le_rfl
    h_hidden_gain := by
      have heq : W.L_σ * (4 * (1 / (8 * W.L_σ))) = 1 / 2 := by field_simp [W.hL_pos.ne']; ring
      linarith [heq] }

/-- Witness verification theorem: for every `W : OrderKJetMotherWavelet` and `R_X > 0`,
`witnessBalancedRatchetScaleRegime W hRX` satisfies `0 < σ_1`, exact active-window ratio
`σ_1 * R_X / r_act = 1 / 2`, exact spatial contraction `W.L_σ * (4 * σ_hid) = 1 / 2 < 1`,
and well-ordered step ratios `0 < η_1`, `0 ≤ η_hid ≤ η_out ≤ 1`. -/
theorem witnessBalancedRatchetScaleRegime_spec (W : OrderKJetMotherWavelet) {R_X : ℝ} (hRX : 0 < R_X) :
    let reg := witnessBalancedRatchetScaleRegime W hRX
    let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    0 < reg.σ_1 ∧ 0 < reg.σ_hid ∧ (reg.σ_1 * reg.R_X) / r_act = 1 / 2 ∧
    W.L_σ * (4 * reg.σ_hid) = 1 / 2 ∧ 0 < reg.η_1 ∧ reg.η_hid ≤ reg.η_out ∧ reg.η_out ≤ 1 := by
  intro reg r_act
  refine ⟨reg.hσ1_pos, reg.hσhid_pos, ?_, ?_, reg.hη1_pos, reg.hη_ratio, reg.hηout_le1⟩
  · dsimp [reg, witnessBalancedRatchetScaleRegime, r_act]
    field_simp [hRX.ne', W.hL_pos.ne', W.hκ_pos.ne', pow_ne_zero W.k_star two_ne_zero]
  · dsimp [reg, witnessBalancedRatchetScaleRegime]; field_simp [W.hL_pos.ne']; ring

/-- Soundness projection lemma touching every field of `BalancedRatchetScaleRegime`. -/
theorem balancedRatchetScaleRegime_projections_sound (W : OrderKJetMotherWavelet)
    (reg : BalancedRatchetScaleRegime W) :
    0 < reg.R_X ∧ 0 < reg.σ_1 ∧ 0 < reg.σ_hid ∧ 0 < reg.η_1 ∧ 0 ≤ reg.η_hid ∧
    0 < reg.η_out ∧ reg.η_out ≤ 1 ∧ reg.η_hid ≤ reg.η_out ∧
    reg.σ_1 * reg.R_X ≤ (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) / 2 ∧
    W.L_σ * (4 * reg.σ_hid) ≤ 1 / 2 :=
  ⟨reg.hRX_pos, reg.hσ1_pos, reg.hσhid_pos, reg.hη1_pos, reg.hηhid_nn,
   reg.hηout_pos, reg.hηout_le1, reg.hη_ratio, reg.h_active_window, reg.h_hidden_gain⟩

/-- Effective multi-class Gershgorin amplification factor `333 * (ε_floor / (ε_floor - ε_dip))`
under active-window secant floor `ε_floor > 0` and quasi-monotone dip budget
`0 ≤ ε_dip ≤ ε_floor / 4`. Equals `333` in the monotone regime (`ε_dip = 0`) and
`333 * (4 / 3) = 444` at the worst-case quasi-monotone dip `ε_dip = ε_floor / 4`. -/
def quasiMonotoneGershgorinConst (ε_floor ε_dip : ℝ) : ℝ :=
  333 * (ε_floor / (ε_floor - ε_dip))

theorem quasiMonotoneGershgorinConst_monotone {ε_floor : ℝ} (hfl : 0 < ε_floor) :
    quasiMonotoneGershgorinConst ε_floor 0 = 333 := by
  unfold quasiMonotoneGershgorinConst; rw [sub_zero, div_self hfl.ne', mul_one]

theorem quasiMonotoneGershgorinConst_quarter_dip {ε_floor : ℝ} (hfl : 0 < ε_floor) :
    quasiMonotoneGershgorinConst ε_floor (ε_floor / 4) = 444 := by
  unfold quasiMonotoneGershgorinConst; field_simp [hfl.ne']; ring

theorem quasiMonotoneGershgorinConst_bounds {ε_floor ε_dip : ℝ}
    (hfl : 0 < ε_floor) (hdip_nn : 0 ≤ ε_dip) (hdip_le : ε_dip ≤ ε_floor / 4) :
    (3 / 4) * ε_floor ≤ ε_floor - ε_dip ∧
    333 ≤ quasiMonotoneGershgorinConst ε_floor ε_dip ∧
    quasiMonotoneGershgorinConst ε_floor ε_dip ≤ 444 := by
  have hdiff_pos : 0 < ε_floor - ε_dip := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · unfold quasiMonotoneGershgorinConst
    have h1 : (1 : ℝ) ≤ ε_floor / (ε_floor - ε_dip) := (one_le_div hdiff_pos).mpr (by linarith)
    linarith
  · unfold quasiMonotoneGershgorinConst
    have h2 : ε_floor / (ε_floor - ε_dip) ≤ 4 / 3 := (div_le_iff₀ hdiff_pos).mpr (by linarith)
    linarith

theorem quasiMonotone_gershgorin_threshold_of_444 {r_task : ℕ} {ρ_out ε_floor ε_dip : ℝ}
    (hfl : 0 < ε_floor) (hdip_nn : 0 ≤ ε_dip) (hdip_le : ε_dip ≤ ε_floor / 4)
    (h444 : (r_task : ℝ) ^ 2 * ρ_out < 1 / (444 : ℝ) ^ 2) :
    (r_task : ℝ) ^ 2 * ρ_out < 1 / (quasiMonotoneGershgorinConst ε_floor ε_dip) ^ 2 := by
  have ⟨_, hge, hle⟩ := quasiMonotoneGershgorinConst_bounds hfl hdip_nn hdip_le
  have hpos : 0 < quasiMonotoneGershgorinConst ε_floor ε_dip := by linarith
  exact lt_of_lt_of_le h444 (one_div_le_one_div_of_le (sq_pos_of_pos hpos) (by nlinarith))

/-- **Readout-Scaled & Quasi-Monotone Companion Regime (`ReadoutScaledRatchetRegime`)**:
Extends `BalancedRatchetScaleRegime W` with:
1. Width-compensated readout initialization `σ_out * √m_L ≤ c_out_max` (eliminating `√m_L`
   blowup at unscaled `σ_out = 1`).
2. Tightened active-window scale `σ_1 * R_X ≤ r_act * √ρ_out / 2` (strictly strengthening
   `σ_1 * R_X ≤ r_act / 2` whenever `ρ_out < 1` and eliminating the active-window scale
   mismatch when `σ_out = 1 / √m_L`).
3. Active-window secant floor `ε_floor > 0` and quasi-monotone dip budget `0 ≤ ε_dip ≤ ε_floor / 4`
   with effective Gershgorin coherence threshold
   `r_task^2 * ρ_out < (333 * ε_floor / (ε_floor - ε_dip))^{-2}`, specializing to
   `(333 * r_task)^{-2}` in the monotone case (`ε_dip = 0`) and `(444 * r_task)^{-2}` at the
   worst-case quasi-monotone dip (`ε_dip = ε_floor / 4`, reducing effective secant weight by `3/4`). -/
structure ReadoutScaledRatchetRegime (W : OrderKJetMotherWavelet) (m_L r_task : ℕ)
    extends BalancedRatchetScaleRegime W where
  σ_out : ℝ
  c_out_max : ℝ
  ρ_out : ℝ
  ε_floor : ℝ
  ε_dip : ℝ
  hσout_pos : 0 < σ_out
  hcout_max_pos : 0 < c_out_max
  h_readout_scale : σ_out * Real.sqrt (m_L : ℝ) ≤ c_out_max
  hρout_pos : 0 < ρ_out
  hρout_le1 : ρ_out ≤ 1
  h_active_window_tight :
    σ_1 * R_X ≤ (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) * Real.sqrt ρ_out / 2
  hε_floor_pos : 0 < ε_floor
  hε_dip_nn : 0 ≤ ε_dip
  hε_dip_le : ε_dip ≤ ε_floor / 4
  hρout_gershgorin :
    (r_task : ℝ) ^ 2 * ρ_out < 1 / (quasiMonotoneGershgorinConst ε_floor ε_dip) ^ 2

/-- Soundness projection lemma touching every field of `ReadoutScaledRatchetRegime`. -/
theorem readoutScaledRatchetRegime_projections_sound
    (W : OrderKJetMotherWavelet) {m_L r_task : ℕ}
    (reg : ReadoutScaledRatchetRegime W m_L r_task) :
    0 < reg.toBalancedRatchetScaleRegime.R_X ∧ 0 < reg.σ_out ∧ 0 < reg.c_out_max ∧
    reg.σ_out * Real.sqrt (m_L : ℝ) ≤ reg.c_out_max ∧ 0 < reg.ρ_out ∧ reg.ρ_out ≤ 1 ∧
    reg.σ_1 * reg.R_X ≤ (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) * Real.sqrt reg.ρ_out / 2 ∧
    0 < reg.ε_floor ∧ 0 ≤ reg.ε_dip ∧ reg.ε_dip ≤ reg.ε_floor / 4 ∧
    (r_task : ℝ) ^ 2 * reg.ρ_out <
      1 / (quasiMonotoneGershgorinConst reg.ε_floor reg.ε_dip) ^ 2 :=
  ⟨reg.toBalancedRatchetScaleRegime.hRX_pos, reg.hσout_pos, reg.hcout_max_pos,
   reg.h_readout_scale, reg.hρout_pos, reg.hρout_le1, reg.h_active_window_tight,
   reg.hε_floor_pos, reg.hε_dip_nn, reg.hε_dip_le, reg.hρout_gershgorin⟩

/-- Every `ReadoutScaledRatchetRegime` satisfies the monotone `(333 * r_task)^{-2}` bound. -/
theorem readoutScaledRatchetRegime_gershgorin_333
    (W : OrderKJetMotherWavelet) {m_L r_task : ℕ}
    (reg : ReadoutScaledRatchetRegime W m_L r_task) :
    (r_task : ℝ) ^ 2 * reg.ρ_out < 1 / (333 : ℝ) ^ 2 := by
  have ⟨_, hge, _⟩ :=
    quasiMonotoneGershgorinConst_bounds reg.hε_floor_pos reg.hε_dip_nn reg.hε_dip_le
  exact lt_of_lt_of_le reg.hρout_gershgorin
    (one_div_le_one_div_of_le (by positivity) (by nlinarith))

/-- At `ε_dip = ε_floor / 4`, `ReadoutScaledRatchetRegime` enforces `(444 * r_task)^{-2}`. -/
theorem readoutScaledRatchetRegime_gershgorin_444_of_quarter_dip
    (W : OrderKJetMotherWavelet) {m_L r_task : ℕ}
    (reg : ReadoutScaledRatchetRegime W m_L r_task) (hquarter : reg.ε_dip = reg.ε_floor / 4) :
    (r_task : ℝ) ^ 2 * reg.ρ_out < 1 / (444 : ℝ) ^ 2 := by
  have h := reg.hρout_gershgorin
  rw [hquarter, quasiMonotoneGershgorinConst_quarter_dip reg.hε_floor_pos] at h; exact h

/-- Parametric constructor for `ReadoutScaledRatchetRegime W m_L r_task` realizing
`σ_out = 1 / √m_L`, `ρ_out = 1 / (2 * (C_g * r_task)^2)`, and tightened active window
`σ_1 * R_X = r_act * √ρ_out / 2 < r_act / 2`. -/
def mkReadoutScaledRatchetRegime (W : OrderKJetMotherWavelet)
    {R_X C_g ε_floor ε_dip : ℝ} (hRX : 0 < R_X)
    (hfl : 0 < ε_floor) (hdip_nn : 0 ≤ ε_dip) (hdip_le : ε_dip ≤ ε_floor / 4)
    (hCg_ge : quasiMonotoneGershgorinConst ε_floor ε_dip ≤ C_g)
    {m_L r_task : ℕ} (hmL : 1 ≤ m_L) (hr : 1 ≤ r_task) :
    ReadoutScaledRatchetRegime W m_L r_task :=
  let ρ_0 : ℝ := 1 / (2 * (C_g * (r_task : ℝ)) ^ 2)
  have hconst_ge : 333 ≤ quasiMonotoneGershgorinConst ε_floor ε_dip :=
    (quasiMonotoneGershgorinConst_bounds hfl hdip_nn hdip_le).2.1
  have hCg_pos : 0 < C_g := by linarith
  have hr_ge1 : (1 : ℝ) ≤ (r_task : ℝ) := Nat.one_le_cast.mpr hr
  have hprod : 1 ≤ C_g * (r_task : ℝ) := by nlinarith
  have hmL_pos : (0 : ℝ) < (m_L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ0 : 0 < ρ_0 := by dsimp [ρ_0]; positivity
  have hρ1 : ρ_0 ≤ 1 := by dsimp [ρ_0]; rw [div_le_one (by positivity)]; nlinarith
  have hsq_le : Real.sqrt ρ_0 ≤ 1 := (Real.sqrt_le_sqrt hρ1).trans_eq Real.sqrt_one
  have hact_eq : (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) * Real.sqrt ρ_0 / (2 * R_X) * R_X =
      (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) * Real.sqrt ρ_0 / 2 := by
    field_simp [hRX.ne', W.hL_pos.ne', pow_ne_zero W.k_star two_ne_zero]
  { R_X := R_X
    σ_1 := (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) * Real.sqrt ρ_0 / (2 * R_X)
    σ_hid := 1 / (8 * W.L_σ), η_1 := 1 / 4, η_hid := 1 / 16, η_out := 1 / 4
    hRX_pos := hRX
    hσ1_pos := by have := W.hκ_pos; have := W.hL_pos; have := Real.sqrt_pos.mpr hρ0; positivity
    hσhid_pos := by have := W.hL_pos; positivity
    hη1_pos := by norm_num, hηhid_nn := by norm_num, hηout_pos := by norm_num
    hηout_le1 := by norm_num, hη_ratio := by norm_num
    h_active_window := by
      have hract_nn : 0 ≤ W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ) := by
        have := W.hκ_pos; have := W.hL_pos; positivity
      rw [hact_eq]; nlinarith
    h_hidden_gain := by
      have heq : W.L_σ * (4 * (1 / (8 * W.L_σ))) = 1 / 2 := by field_simp [W.hL_pos.ne']; ring
      linarith
    σ_out := 1 / Real.sqrt (m_L : ℝ), c_out_max := 1, ρ_out := ρ_0
    ε_floor := ε_floor, ε_dip := ε_dip
    hσout_pos := by positivity, hcout_max_pos := by norm_num
    h_readout_scale := (one_div_mul_cancel (Real.sqrt_pos.mpr hmL_pos).ne').le
    hρout_pos := hρ0, hρout_le1 := hρ1, h_active_window_tight := hact_eq.le
    hε_floor_pos := hfl, hε_dip_nn := hdip_nn, hε_dip_le := hdip_le
    hρout_gershgorin := by
      have hconst_pos : 0 < quasiMonotoneGershgorinConst ε_floor ε_dip := by linarith
      have hinv := one_div_le_one_div_of_le (sq_pos_of_pos hconst_pos) (by nlinarith :
        (quasiMonotoneGershgorinConst ε_floor ε_dip) ^ 2 ≤ C_g ^ 2)
      have hlt : (r_task : ℝ) ^ 2 * ρ_0 < 1 / C_g ^ 2 := by
        have heq : (r_task : ℝ) ^ 2 * ρ_0 = 1 / (2 * C_g ^ 2) := by
          dsimp [ρ_0]; field_simp [show (r_task : ℝ) ≠ 0 by linarith, hCg_pos.ne']
        rw [heq, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      exact lt_of_lt_of_le hlt hinv }

theorem mkReadoutScaledRatchetRegime_core_spec (W : OrderKJetMotherWavelet)
    {R_X C_g ε_floor ε_dip : ℝ} (hRX : 0 < R_X)
    (hfl : 0 < ε_floor) (hdip_nn : 0 ≤ ε_dip) (hdip_le : ε_dip ≤ ε_floor / 4)
    (hCg_ge : quasiMonotoneGershgorinConst ε_floor ε_dip ≤ C_g)
    {m_L r_task : ℕ} (hmL : 1 ≤ m_L) (hr : 1 ≤ r_task) :
    let reg := mkReadoutScaledRatchetRegime W hRX hfl hdip_nn hdip_le hCg_ge hmL hr
    let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    0 < reg.toBalancedRatchetScaleRegime.σ_1 ∧
    reg.σ_1 * reg.R_X = r_act * Real.sqrt reg.ρ_out / 2 ∧
    reg.σ_1 * reg.R_X < r_act / 2 ∧ reg.σ_out * Real.sqrt (m_L : ℝ) = 1 := by
  intro reg r_act
  have hconst_ge := (quasiMonotoneGershgorinConst_bounds hfl hdip_nn hdip_le).2.1
  have hCg_pos : 0 < C_g := by linarith
  have hmL_pos : (0 : ℝ) < (m_L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge1 : (1 : ℝ) ≤ (r_task : ℝ) := Nat.one_le_cast.mpr hr
  have hprod : 1 ≤ C_g * (r_task : ℝ) := by nlinarith
  have hract_pos : 0 < r_act := by have := W.hκ_pos; have := W.hL_pos; dsimp [r_act]; positivity
  have hact_eq : reg.σ_1 * reg.R_X = r_act * Real.sqrt reg.ρ_out / 2 := by
    dsimp [reg, mkReadoutScaledRatchetRegime, r_act]
    field_simp [hRX.ne', W.hL_pos.ne', pow_ne_zero W.k_star two_ne_zero]
  have hρ_lt1 : reg.ρ_out < 1 := by
    dsimp [reg, mkReadoutScaledRatchetRegime]; rw [div_lt_one (by positivity)]; nlinarith
  have hsq_lt1 : Real.sqrt reg.ρ_out < 1 :=
    (Real.sqrt_lt_sqrt reg.hρout_pos.le hρ_lt1).trans_eq Real.sqrt_one
  exact ⟨reg.toBalancedRatchetScaleRegime.hσ1_pos, hact_eq, by nlinarith,
    one_div_mul_cancel (Real.sqrt_pos.mpr hmL_pos).ne'⟩

/-- Parametric non-vacuous witness of the tightened **monotone** regime
(`ε_dip = 0`, `ε_floor = 1`, `σ_out = 1 / √m_L`, `ρ_out = 1 / (2 * (333 * r_task)^2)`). -/
def witnessReadoutScaledRatchetRegime (W : OrderKJetMotherWavelet)
    {R_X : ℝ} (hRX : 0 < R_X) {m_L r_task : ℕ} (hmL : 1 ≤ m_L) (hr : 1 ≤ r_task) :
    ReadoutScaledRatchetRegime W m_L r_task :=
  mkReadoutScaledRatchetRegime W hRX (C_g := 333) (ε_floor := 1) (ε_dip := 0)
    (by norm_num) le_rfl (by norm_num)
    (le_of_eq (quasiMonotoneGershgorinConst_monotone (by norm_num))) hmL hr

/-- Witness verification theorem for the tightened **monotone** regime (`ε_dip = 0`):
proves `σ_out * √m_L = 1`, exact tightened active window `σ_1 * R_X = r_act * √ρ_out / 2 < r_act / 2`,
`quasiMonotoneGershgorinConst = 333`, and `(r_task : ℝ)^2 * ρ_out < 1 / 333^2`. -/
theorem witnessReadoutScaledRatchetRegime_spec (W : OrderKJetMotherWavelet)
    {R_X : ℝ} (hRX : 0 < R_X) {m_L r_task : ℕ} (hmL : 1 ≤ m_L) (hr : 1 ≤ r_task) :
    let reg := witnessReadoutScaledRatchetRegime W hRX hmL hr
    let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    0 < reg.toBalancedRatchetScaleRegime.σ_1 ∧
    reg.σ_1 * reg.R_X = r_act * Real.sqrt reg.ρ_out / 2 ∧
    reg.σ_1 * reg.R_X < r_act / 2 ∧
    reg.σ_out * Real.sqrt (m_L : ℝ) = 1 ∧
    reg.ε_dip = 0 ∧
    quasiMonotoneGershgorinConst reg.ε_floor reg.ε_dip = 333 ∧
    (r_task : ℝ) ^ 2 * reg.ρ_out < 1 / (333 : ℝ) ^ 2 := by
  intro reg r_act
  have hc := mkReadoutScaledRatchetRegime_core_spec W hRX (C_g := 333) (ε_floor := 1) (ε_dip := 0)
    (by norm_num) le_rfl (by norm_num)
    (le_of_eq (quasiMonotoneGershgorinConst_monotone (by norm_num))) hmL hr
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, rfl,
    quasiMonotoneGershgorinConst_monotone reg.hε_floor_pos,
    readoutScaledRatchetRegime_gershgorin_333 W reg⟩

/-- Parametric non-vacuous witness of the tightened **strictly quasi-monotone** regime
(SiLU/GELU dip `ε_dip = 1 / 8`, active-window secant floor `ε_floor = 1 / 2`,
`σ_out = 1 / √m_L`, `ρ_out = 1 / (2 * (444 * r_task)^2)`). -/
def witnessQuasiMonotoneRatchetRegime (W : OrderKJetMotherWavelet)
    {R_X : ℝ} (hRX : 0 < R_X) {m_L r_task : ℕ} (hmL : 1 ≤ m_L) (hr : 1 ≤ r_task) :
    ReadoutScaledRatchetRegime W m_L r_task :=
  mkReadoutScaledRatchetRegime W hRX (C_g := 444) (ε_floor := 1 / 2) (ε_dip := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num)
    (quasiMonotoneGershgorinConst_bounds (by norm_num) (by norm_num) (by norm_num)).2.2 hmL hr

/-- Witness verification theorem for the strictly **quasi-monotone** regime
(`ε_dip = 1 / 8 > 0`, `ε_floor = 1 / 2`, `σ_out = 1 / √m_L`): proves exact `3/4` effective
secant weight, exact Gershgorin constant `444`, exact tightened active window
`σ_1 * R_X = r_act * √ρ_out / 2 < r_act / 2`, and `(r_task : ℝ)^2 * ρ_out < 1 / 444^2`. -/
theorem witnessQuasiMonotoneRatchetRegime_spec (W : OrderKJetMotherWavelet)
    {R_X : ℝ} (hRX : 0 < R_X) {m_L r_task : ℕ} (hmL : 1 ≤ m_L) (hr : 1 ≤ r_task) :
    let reg := witnessQuasiMonotoneRatchetRegime W hRX hmL hr
    let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    0 < reg.toBalancedRatchetScaleRegime.σ_1 ∧
    reg.σ_1 * reg.R_X = r_act * Real.sqrt reg.ρ_out / 2 ∧
    reg.σ_1 * reg.R_X < r_act / 2 ∧
    reg.σ_out * Real.sqrt (m_L : ℝ) = 1 ∧
    0 < reg.ε_dip ∧
    reg.ε_floor - reg.ε_dip = (3 / 4) * reg.ε_floor ∧
    quasiMonotoneGershgorinConst reg.ε_floor reg.ε_dip = 444 ∧
    (r_task : ℝ) ^ 2 * reg.ρ_out < 1 / (444 : ℝ) ^ 2 := by
  intro reg r_act
  have hc := mkReadoutScaledRatchetRegime_core_spec W hRX (C_g := 444) (ε_floor := 1 / 2)
    (ε_dip := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
    (quasiMonotoneGershgorinConst_bounds (by norm_num) (by norm_num) (by norm_num)).2.2 hmL hr
  have hq : reg.ε_dip = reg.ε_floor / 4 := by
    dsimp [reg, witnessQuasiMonotoneRatchetRegime, mkReadoutScaledRatchetRegime]; norm_num
  have hconst : quasiMonotoneGershgorinConst reg.ε_floor reg.ε_dip = 444 := by
    rw [hq]; exact quasiMonotoneGershgorinConst_quarter_dip reg.hε_floor_pos
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
    by dsimp [reg, witnessQuasiMonotoneRatchetRegime, mkReadoutScaledRatchetRegime]; norm_num,
    by dsimp [reg, witnessQuasiMonotoneRatchetRegime, mkReadoutScaledRatchetRegime]; norm_num,
    hconst, readoutScaledRatchetRegime_gershgorin_444_of_quarter_dip W reg hq⟩

/-- **Lock 2 (`m_star`)**: Critical width strictly independent of `(N, d, ε_goal)`, aligned
directly with `multihopMultiClassCriticalWidth k r_task ρ_out δ`. -/
def m_star (k r_task : ℕ) (ρ_out δ : ℝ) : ℕ :=
  multihopMultiClassCriticalWidth k r_task ρ_out δ

/-- `m_star` dominates `multihopMultiClassCriticalWidth` identically. -/
theorem multihopMultiClassCriticalWidth_le_m_star (k r_task : ℕ) (ρ_out δ : ℝ) :
    multihopMultiClassCriticalWidth k r_task ρ_out δ ≤ m_star k r_task ρ_out δ :=
  le_rfl

/-- For `r_task ≤ 1`, `m_star` reduces to `multihopCriticalWidth k ρ_out δ` with no off-diagonal
penalty. -/
theorem multihopCriticalWidth_le_m_star_of_le_one (k r_task : ℕ) (hr : r_task ≤ 1)
    (ρ_out δ : ℝ) :
    multihopCriticalWidth k ρ_out δ ≤ m_star k r_task ρ_out δ := by
  simp only [m_star, multihopMultiClassCriticalWidth, hr, ↓reduceIte]
  exact le_rfl

/-- `m_star` dominates the per-class single-direction width `multihopCriticalWidth` at
`if r_task ≤ 1 then δ else δ / (2 * r_task)` (reducing to `δ` when `r_task ≤ 1` and to
`δ / (2 * r_task)` when `2 ≤ r_task`). -/
theorem multihopCriticalWidth_le_m_star (k r_task : ℕ) (ρ_out δ : ℝ) :
    multihopCriticalWidth k ρ_out (if r_task ≤ 1 then δ else δ / (2 * (r_task : ℝ))) ≤
      m_star k r_task ρ_out δ := by
  unfold m_star multihopMultiClassCriticalWidth
  by_cases hr : r_task ≤ 1
  · simp only [hr, ↓reduceIte]
    exact le_rfl
  · simp only [hr, ↓reduceIte]
    exact le_max_left _ _

/-! ## Section 2 — Design Law 2 (`L^2(π)` Markov) & Design Law 5 (Outer Product Probability) -/

lemma prodWeight_nonneg {X : Type*} {N : ℕ} (π_X : X → ℝ)
    (hπ_nn : ∀ x : X, 0 ≤ π_X x) (ω : Fin N → X) :
    0 ≤ prodWeight π_X ω :=
  Finset.prod_nonneg fun s _ => hπ_nn (ω s)

lemma prodWeight_sum_one {X : Type*} [Fintype X] {N : ℕ} (π_X : X → ℝ)
    (hπ_sum : ∑ x : X, π_X x = 1) :
    ∑ ω : Fin N → X, prodWeight π_X ω = 1 := by
  have h1 : (∑ ω : Fin N → X, ∏ s : Fin N, π_X (ω s)) = ∏ _s : Fin N, ∑ x : X, π_X x :=
    (Fintype.prod_sum (fun (_ : Fin N) (x : X) => π_X x)).symm
  change (∑ ω : Fin N → X, ∏ s : Fin N, π_X (ω s)) = 1
  rw [h1]
  simp [hπ_sum]

lemma sum_prodWeight_coord_eval {X : Type*} [Fintype X] {N : ℕ} (π_X : X → ℝ)
    (hπ_sum : ∑ x : X, π_X x = 1) (g : X → ℝ) (s₀ : Fin N) :
    ∑ ω : Fin N → X, prodWeight π_X ω * g (ω s₀) = ∑ x : X, π_X x * g x := by
  let F : Fin N → X → ℝ := fun s x => if s = s₀ then π_X x * g x else π_X x
  have hterm : ∀ ω : Fin N → X, prodWeight π_X ω * g (ω s₀) = ∏ s : Fin N, F s (ω s) := fun ω => by
    unfold prodWeight
    rw [← Finset.mul_prod_erase Finset.univ (fun s => π_X (ω s)) (Finset.mem_univ s₀),
      ← Finset.mul_prod_erase Finset.univ (fun s => F s (ω s)) (Finset.mem_univ s₀)]
    have hrest : ∏ s ∈ Finset.univ.erase s₀, F s (ω s) = ∏ s ∈ Finset.univ.erase s₀, π_X (ω s) :=
      Finset.prod_congr rfl fun s hs => by
        dsimp [F]; exact ite_eq_right_iff.mpr fun heq => absurd heq (Finset.mem_erase.mp hs).1
    have hself : F s₀ (ω s₀) = π_X (ω s₀) * g (ω s₀) := by
      dsimp [F]; exact ite_eq_left_iff.mpr fun hne => absurd rfl hne
    rw [hrest, hself]; ring
  simp_rw [hterm]
  rw [(Fintype.prod_sum F).symm,
    ← Finset.mul_prod_erase Finset.univ (fun s => ∑ x : X, F s x) (Finset.mem_univ s₀)]
  have hones : ∏ s ∈ Finset.univ.erase s₀, ∑ x : X, F s x = 1 :=
    Finset.prod_eq_one fun s hs => by
      have hpt : ∀ x : X, F s x = π_X x := fun x => by
        dsimp [F]; exact ite_eq_right_iff.mpr fun heq => absurd heq (Finset.mem_erase.mp hs).1
      simp_rw [hpt]; exact hπ_sum
  have hlead : ∑ x : X, F s₀ x = ∑ x : X, π_X x * g x :=
    Finset.sum_congr rfl fun x _ => by dsimp [F]; exact ite_eq_left_iff.mpr fun hne => absurd rfl hne
  rw [hones, mul_one, hlead]

/-- **Design Law 2 (`emp_l2_moment_markov_prob`)**: Pure `L^2(π)` second-moment Markov bound
(ZERO 4th-moment assumption!) on any finite population `(X, π_X)`. -/
theorem emp_l2_moment_markov_prob {X : Type*} [Fintype X] {d N : ℕ} (hN : 1 ≤ N)
    (π_X : X → ℝ) (embed : X → Fin d → ℝ) {R_X_pi δ_data : ℝ}
    (hπ_nn : ∀ x : X, 0 ≤ π_X x) (hπ_sum : ∑ x : X, π_X x = 1)
    (hδ : 0 < δ_data) (hMom2 : ∑ x : X, π_X x * vecNormSq (embed x) ≤ R_X_pi ^ 2) :
    1 - δ_data / 6 ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → X =>
          (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (embed (ω s)) ≤ (6 / δ_data) * R_X_pi ^ 2),
        prodWeight π_X ω := by
  let Z : (Fin N → X) → ℝ := fun ω => (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (embed (ω s))
  let T : ℝ := (6 / δ_data) * R_X_pi ^ 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ_nn : ∀ ω : Fin N → X, 0 ≤ Z ω := fun ω =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => vecNormSq_nonneg _)
  have hEZ : ∑ ω : Fin N → X, prodWeight π_X ω * Z ω = ∑ x : X, π_X x * vecNormSq (embed x) := by
    have hrew : ∀ ω : Fin N → X,
        prodWeight π_X ω * Z ω =
          (1 / (N : ℝ)) * ∑ s : Fin N, prodWeight π_X ω * vecNormSq (embed (ω s)) := fun ω => by
      dsimp [Z]
      rw [← mul_assoc, mul_comm (prodWeight π_X ω), mul_assoc, Finset.mul_sum]
    simp_rw [hrew]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [sum_prodWeight_coord_eval π_X hπ_sum (fun x => vecNormSq (embed x))]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hR2_nn : 0 ≤ R_X_pi ^ 2 := sq_nonneg R_X_pi
  by_cases hR0 : R_X_pi ^ 2 = 0
  · have hEZ0 : ∑ ω : Fin N → X, prodWeight π_X ω * Z ω = 0 :=
      le_antisymm (hEZ.le.trans (hMom2.trans_eq hR0))
        (Finset.sum_nonneg fun ω _ => mul_nonneg (prodWeight_nonneg π_X hπ_nn ω) (hZ_nn ω))
    have hbad0 : ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → X => ¬ Z ω ≤ T), prodWeight π_X ω = 0 := by
      refine Finset.sum_eq_zero fun ω hω => ?_
      have hgt : 0 < Z ω := by
        have hnot : ¬ Z ω ≤ T := (Finset.mem_filter.mp hω).2
        have hT0 : T = 0 := by dsimp [T]; rw [hR0, mul_zero]
        linarith
      have hterm0 : prodWeight π_X ω * Z ω = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ =>
          mul_nonneg (prodWeight_nonneg π_X hπ_nn ω') (hZ_nn ω')).mp hEZ0 ω (Finset.mem_univ ω)
      exact (mul_eq_zero.mp hterm0).resolve_right hgt.ne'
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N → X)))
      (p := fun ω => Z ω ≤ T) (f := fun ω => prodWeight π_X ω)
    rw [prodWeight_sum_one π_X hπ_sum, hbad0, add_zero] at hpart
    rw [hpart]
    linarith [show (0 : ℝ) < δ_data / 6 by positivity]
  · have hR2_pos : 0 < R_X_pi ^ 2 := lt_of_le_of_ne hR2_nn (Ne.symm hR0)
    have hT_pos : 0 < T := by dsimp [T]; positivity
    have hMarkov : T * ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → X => ¬ Z ω ≤ T), prodWeight π_X ω ≤
        ∑ ω : Fin N → X, prodWeight π_X ω * Z ω := by
      rw [Finset.mul_sum]
      calc ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → X => ¬ Z ω ≤ T), T * prodWeight π_X ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → X => ¬ Z ω ≤ T), prodWeight π_X ω * Z ω := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hlt : T < Z ω := not_le.mp (Finset.mem_filter.mp hω).2
            nlinarith [prodWeight_nonneg π_X hπ_nn ω]
        _ ≤ ∑ ω : Fin N → X, prodWeight π_X ω * Z ω :=
            Finset.sum_le_univ_sum_of_nonneg fun ω =>
              mul_nonneg (prodWeight_nonneg π_X hπ_nn ω) (hZ_nn ω)
    have hbad : ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → X => ¬ Z ω ≤ T), prodWeight π_X ω ≤
        δ_data / 6 := by
      have h1 : T * ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → X => ¬ Z ω ≤ T), prodWeight π_X ω ≤
          R_X_pi ^ 2 := hMarkov.trans (hEZ.le.trans hMom2)
      have h2 : ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → X => ¬ Z ω ≤ T), prodWeight π_X ω ≤
          R_X_pi ^ 2 / T := (le_div_iff₀' hT_pos).mpr h1
      have hR_ne : R_X_pi ≠ 0 := fun h => hR0 (by rw [h, zero_pow two_ne_zero])
      exact h2.trans_eq (by dsimp [T]; field_simp [hδ.ne', hR_ne])
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N → X)))
      (p := fun ω => Z ω ≤ T) (f := fun ω => prodWeight π_X ω)
    rw [prodWeight_sum_one π_X hπ_sum] at hpart
    linarith


end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
