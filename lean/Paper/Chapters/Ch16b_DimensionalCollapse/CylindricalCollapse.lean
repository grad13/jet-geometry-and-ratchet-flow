module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.RationalLyapunovCone
public import Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.SpatialFilteringAnisotropic
public import Paper.Chapters.Ch16b_DimensionalCollapse.MacroValleySeparation

/-!
# `Paper.Chapters.Ch16b_DimensionalCollapse.CylindricalCollapse`
Stage-1 Ambient Dimensional Collapse onto uncut macro-valleys (`M_val = C`, `d → r_low`), parameterized by
any `r_low`-dim Data-Laplacian subspace `U_low`: cylindrical cell packing, `O(log d)` rational-cone depth
contraction, pushforward Chernoff coverage, and Cylindrical Ratchet Enclosure. Macro-valley separation and
the `X_val(μ) = M_0 + Ẽ` reverse-triangle bound live in `MacroValleySeparation` and are re-exported here. -/
@[expose] public section
namespace Paper.Chapters.Ch16b_DimensionalCollapse.CylindricalCollapse
open Matrix
open scoped BigOperators Matrix Classical
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.RationalLyapunovCone
  (rationalLyapunovCone rationalLyapunovCone_zero_coupling
   rationalLyapunovCone_depth_le rationalLyapunovCone_sq_ratio_depth_le)
open Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg)
open Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain (spatialChainEval)

export Paper.Chapters.Ch16b_DimensionalCollapse.MacroValleySeparation
  (pythagorean_projection_split xval_reverse_triangle_lower_bound
   macro_valley_uncut_and_reverse_triangle_sep)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Cylindrical Cell Packing Comparison (`d`-Free) -/

/-- **`r_low`-Dim Cylindrical Packing Comparison (`M_core ≤ (1 + 2 R_∥ / δ_∥)^{r_low}`, `d`-Free)**:
quantization packing ceiling on `Qᵀ x` and strict exponential collapse vs ambient `(R_amb / δ_amb)^d`. -/
theorem cylindrical_cell_packing_and_ambient_collapse
    {d r_low : ℕ} (Q : Matrix (Fin d) (Fin r_low) ℝ)
    {R_par δ_par : ℝ} (hR : 0 ≤ R_par) (hδ : 0 < δ_par) :
    let K := Nat.floor (2 * R_par / δ_par) + 1
    let M_core := Fintype.card (Fin r_low → Fin K)
    let cellOf : (Fin d → ℝ) → Fin r_low → Fin K := fun x i =>
      ⟨min (Nat.floor (2 * R_par / δ_par)) (Nat.floor (((Qᵀ *ᵥ x) i + R_par) / δ_par)),
        Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
    ((M_core : ℝ) ≤ (1 + 2 * R_par / δ_par) ^ r_low) ∧
    (∀ x x' : Fin d → ℝ, vecNorm (Qᵀ *ᵥ x) ≤ R_par → vecNorm (Qᵀ *ᵥ x') ≤ R_par → cellOf x = cellOf x' →
      (∀ i : Fin r_low, |(Qᵀ *ᵥ (x - x')) i| ≤ δ_par) ∧ vecNormSq (Qᵀ *ᵥ (x - x')) ≤ (r_low : ℝ) * δ_par ^ 2) ∧
    (∀ S : Finset (Fin r_low → ℝ), (∀ z ∈ S, vecNorm z ≤ R_par) →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∃ i : Fin r_low, δ_par < |u i - v i|) →
      (S.card : ℝ) ≤ (1 + 2 * R_par / δ_par) ^ r_low) ∧
    (∀ R_amb δ_amb : ℝ, 1 < R_amb / δ_amb → 1 + 2 * R_par / δ_par ≤ R_amb / δ_amb → r_low < d →
      (M_core : ℝ) * (R_amb / δ_amb) ^ (d - r_low) ≤ (R_amb / δ_amb) ^ d ∧
        (M_core : ℝ) < (R_amb / δ_amb) ^ d) := by
  intro K M_core cellOf
  have hK_le : (K : ℝ) ≤ 1 + 2 * R_par / δ_par := by
    have hfl := Nat.floor_le (div_nonneg (by linarith : 0 ≤ 2 * R_par) hδ.le)
    dsimp [K]; push_cast; linarith
  have hM_le : (M_core : ℝ) ≤ (1 + 2 * R_par / δ_par) ^ r_low := by
    rw [show (M_core : ℝ) = (K : ℝ) ^ r_low by
      dsimp [M_core]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl]
    exact pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le r_low
  have hcoord_le : ∀ (z : Fin r_low → ℝ) (i : Fin r_low), |z i| ≤ vecNorm z := fun z i => by
    simpa only [Real.sqrt_sq_eq_abs, vecNorm, vecNormSq] using
      Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin r_low => (z j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hquant_close : ∀ u v : Fin r_low → ℝ, vecNorm u ≤ R_par → vecNorm v ≤ R_par →
      (∀ i : Fin r_low, min (Nat.floor (2 * R_par / δ_par)) (Nat.floor ((u i + R_par) / δ_par)) =
        min (Nat.floor (2 * R_par / δ_par)) (Nat.floor ((v i + R_par) / δ_par))) →
      ∀ i : Fin r_low, |u i - v i| ≤ δ_par := fun u v hu hv hmin i => by
    have hui := (hcoord_le u i).trans hu
    have hvi := (hcoord_le v i).trans hv
    have hu_nn : 0 ≤ (u i + R_par) / δ_par := div_nonneg (by linarith [(abs_le.mp hui).1]) hδ.le
    have hv_nn : 0 ≤ (v i + R_par) / δ_par := div_nonneg (by linarith [(abs_le.mp hvi).1]) hδ.le
    have hfl_eq : Nat.floor ((u i + R_par) / δ_par) = Nat.floor ((v i + R_par) / δ_par) := by
      have hm := hmin i
      rwa [min_eq_right (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hui).2]) hδ.le)),
        min_eq_right (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hvi).2]) hδ.le))] at hm
    have h1 : |(u i + R_par) / δ_par - (v i + R_par) / δ_par| ≤ 1 := by
      have ha1 := Nat.floor_le hu_nn
      have ha2 := Nat.lt_floor_add_one ((u i + R_par) / δ_par)
      have hb1 := Nat.floor_le hv_nn
      have hb2 := Nat.lt_floor_add_one ((v i + R_par) / δ_par)
      rw [hfl_eq] at ha1 ha2; exact abs_le.mpr ⟨by linarith, by linarith⟩
    rwa [show (u i + R_par) / δ_par - (v i + R_par) / δ_par = (u i - v i) / δ_par by ring,
      abs_div, abs_of_pos hδ, div_le_one hδ] at h1
  refine ⟨hM_le, fun x x' hx hx' hcell => ?_, fun S hS_ball hS_sep => ?_,
    fun R_amb δ_amb hB_gt1 hB_ge hlt => ?_⟩
  · have hcoord : ∀ i : Fin r_low, |(Qᵀ *ᵥ (x - x')) i| ≤ δ_par := fun i => by
      simpa only [Matrix.mulVec_sub, Pi.sub_apply] using
        hquant_close (Qᵀ *ᵥ x) (Qᵀ *ᵥ x') hx hx' (fun j => congrArg Fin.val (congrFun hcell j)) i
    exact ⟨hcoord, (Finset.sum_le_sum (g := fun _ => δ_par ^ 2) fun i _ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2).trans_eq (by simp)⟩
  · let q : (Fin r_low → ℝ) → (Fin r_low → Fin K) := fun z i =>
      ⟨min (Nat.floor (2 * R_par / δ_par)) (Nat.floor ((z i + R_par) / δ_par)),
        Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
    have hinj : Set.InjOn q (S : Set (Fin r_low → ℝ)) := fun u hu v hv hq => by
      by_contra hne; obtain ⟨i, hi⟩ := hS_sep u hu v hv hne
      linarith [hquant_close u v (hS_ball u hu) (hS_ball v hv) (fun j => congrArg Fin.val (congrFun hq j)) i]
    exact (Nat.cast_le.mpr ((Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_univ _))).trans hM_le
  · set B : ℝ := R_amb / δ_amb
    have hB_pos : 0 < B := lt_trans zero_lt_one hB_gt1
    have hM_le_B : (M_core : ℝ) ≤ B ^ r_low := hM_le.trans (pow_le_pow_left₀ (by positivity) hB_ge r_low)
    have hpow_add : B ^ r_low * B ^ (d - r_low) = B ^ d := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
    have hgap_gt1 : 1 < B ^ (d - r_low) := one_lt_pow₀ hB_gt1 (by omega)
    exact ⟨by rw [← hpow_add]; exact mul_le_mul_of_nonneg_right hM_le_B (pow_nonneg hB_pos.le _),
      lt_of_le_of_lt hM_le_B (by rw [← hpow_add]; nlinarith [pow_pos hB_pos r_low])⟩

/-! ## Section 2 — `O(log d)` Depth Contraction, Pushforward Chernoff & Cylindrical Ratchet Enclosure -/

/-- **`O(log d)` Depth Contraction Formula**: `c_0 ^ (2 * L) * D_0 ≤ ε_perp` whenever
`0 < c_0 < 1`, `0 < D_0`, `0 < ε_perp`, and `log(D_0 / ε_perp) / (2 log(1 / c_0)) ≤ L`. -/
theorem log_dim_depth_contraction {c_0 D_0 ε_perp : ℝ} {L : ℕ}
    (hc0_pos : 0 < c_0) (hc0_lt1 : c_0 < 1) (hD_pos : 0 < D_0) (hε_pos : 0 < ε_perp)
    (hL : Real.log (D_0 / ε_perp) / (2 * Real.log (1 / c_0)) ≤ (L : ℝ)) :
    c_0 ^ (2 * L) * D_0 ≤ ε_perp := by
  have h1 := (div_le_iff₀ (by linarith [Real.log_pos ((one_lt_div hc0_pos).mpr hc0_lt1)])).mp hL
  rw [Real.log_div hD_pos.ne' hε_pos.ne', one_div, Real.log_inv] at h1
  have hexp := Real.exp_le_exp.mpr
    (show ((2 * L : ℕ) : ℝ) * Real.log c_0 + Real.log D_0 ≤ Real.log ε_perp by push_cast; linarith)
  rwa [Real.exp_add, Real.exp_nat_mul, Real.exp_log hc0_pos,
    Real.exp_log hD_pos, Real.exp_log hε_pos] at hexp

/-- **Coupled `2 × 2` Rational-Cone `O(log d)` Depth Contraction (`η_c ≥ 0`)**:
Under `lam_ub < lam_coh`, `a < lam_ub`, `c_trans ≤ lam_ub`, and
`b * η_c ≤ (lam_ub - a) * (lam_ub - c_trans)`, the rational cone contracts at `lam_ub / lam_coh`. -/
theorem log_dim_perron_depth_contraction
    {a b η_c c_trans lam_ub lam_coh D_0 ε_perp : ℝ} {L : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η_c) (hc : 0 ≤ c_trans)
    (ha_lt : a < lam_ub) (hc_le : c_trans ≤ lam_ub) (hlam_lt : lam_ub < lam_coh)
    (hcouple : b * η_c ≤ (lam_ub - a) * (lam_ub - c_trans)) (hD_pos : 0 < D_0) (hε_pos : 0 < ε_perp)
    (hL : Real.log (D_0 / ε_perp) / (2 * Real.log (lam_coh / lam_ub)) ≤ (L : ℝ)) :
    let c_0 := lam_ub / lam_coh
    (0 < lam_ub ∧ lam_ub < lam_coh ∧ 0 < c_0 ∧ c_0 < 1) ∧
    (0 ≤ a / lam_coh ∧ a / lam_coh ≤ c_0 ∧ 0 ≤ c_trans / lam_coh ∧ c_trans / lam_coh ≤ c_0) ∧
    c_0 ^ (2 * L) * D_0 ≤ ε_perp ∧
    (∀ u v : ℕ → ℝ, (∀ ℓ, ℓ ≤ L → 0 ≤ u ℓ) → (∀ ℓ, ℓ ≤ L → 0 ≤ v ℓ) →
      (∀ ℓ, ℓ < L → u (ℓ + 1) ≤ a * u ℓ + b * v ℓ ∧ v (ℓ + 1) ≤ η_c * u ℓ + c_trans * v ℓ) →
      let Φ : ℕ → ℝ := fun ℓ => rationalLyapunovCone lam_ub a η_c (v ℓ) (u ℓ)
      Φ L ≤ lam_ub ^ L * Φ 0 ∧ v L ≤ lam_ub ^ L * Φ 0 ∧
      (0 < η_c → u L ≤ ((lam_ub - a) / η_c) * lam_ub ^ L * Φ 0) ∧
      (Φ 0 ^ 2 ≤ D_0 → (Φ L / lam_coh ^ L) ^ 2 ≤ c_0 ^ (2 * L) * D_0 ∧
        (Φ L / lam_coh ^ L) ^ 2 ≤ ε_perp)) ∧
    (η_c = 0 → ∀ u v : ℝ, rationalLyapunovCone lam_ub a η_c v u = v) ∧
    (∀ v : ℕ → ℝ, (∀ ℓ, ℓ ≤ L → 0 ≤ v ℓ) → (∀ ℓ, ℓ < L → v (ℓ + 1) ≤ c_trans * v ℓ) →
      v 0 ^ 2 ≤ D_0 → (v L / lam_coh ^ L) ^ 2 ≤ (c_trans / lam_coh) ^ (2 * L) * D_0 ∧
        (v L / lam_coh ^ L) ^ 2 ≤ ε_perp) := by
  intro c_0
  have _ := hb
  have hlam_ub_pos : 0 < lam_ub := lt_of_le_of_lt ha ha_lt
  have hlam_pos : 0 < lam_coh := lt_trans hlam_ub_pos hlam_lt
  have hc0_pos : 0 < c_0 := div_pos hlam_ub_pos hlam_pos
  have hc0_lt1 : c_0 < 1 := (div_lt_one hlam_pos).mpr hlam_lt
  have hcontr : c_0 ^ (2 * L) * D_0 ≤ ε_perp :=
    log_dim_depth_contraction hc0_pos hc0_lt1 hD_pos hε_pos (by
      rw [show 1 / c_0 = lam_coh / lam_ub by dsimp [c_0]; field_simp [hlam_ub_pos.ne', hlam_pos.ne']]
      exact hL)
  have hsw : b * η_c ≤ (lam_ub - c_trans) * (lam_ub - a) := by
    rw [mul_comm (lam_ub - c_trans)]; exact hcouple
  refine ⟨⟨hlam_ub_pos, hlam_lt, hc0_pos, hc0_lt1⟩,
    ⟨div_nonneg ha hlam_pos.le, div_le_div_of_nonneg_right ha_lt.le hlam_pos.le,
      div_nonneg hc hlam_pos.le, div_le_div_of_nonneg_right hc_le hlam_pos.le⟩,
    hcontr, fun u v hu_nn hv_nn hrec => ?_, fun hη0 u v => ?_, fun v hv_nn hv hv0 => ?_⟩
  · intro Φ
    have hdep := rationalLyapunovCone_depth_le (L := L) (a := c_trans) (b := b) (c_eff := a)
      hlam_ub_pos.le hη ha_lt hsw hv_nn hu_nn (fun k hk => (hrec k hk).2.trans_eq (by ring))
      (fun k hk => (hrec k hk).1.trans_eq (by ring))
    refine ⟨hdep.1, hdep.2.1, hdep.2.2, fun hΦ0 => ?_⟩
    have hsq := rationalLyapunovCone_sq_ratio_depth_le (L := L) (a := c_trans) (b := b) (c_eff := a)
      hlam_ub_pos.le hlam_pos hη ha_lt hsw hv_nn hu_nn
      (fun k hk => (hrec k hk).2.trans_eq (by ring)) (fun k hk => (hrec k hk).1.trans_eq (by ring)) hΦ0
    exact ⟨hsq, hsq.trans hcontr⟩
  · rw [hη0]; exact rationalLyapunovCone_zero_coupling lam_ub a v u
  · have hΦ0_v : (rationalLyapunovCone c_trans (c_trans - 1) 0 (v 0) 0) ^ 2 ≤ D_0 := by
      rwa [rationalLyapunovCone_zero_coupling]
    have hv_sq := rationalLyapunovCone_sq_ratio_depth_le (L := L) (lam_ub := c_trans)
      (a := c_trans) (b := 0) (c_eff := c_trans - 1) (η_c := 0) (δ_perp := fun _ => 0)
      hc hlam_pos le_rfl (by linarith) (by simp) hv_nn (fun _ _ => le_rfl)
      (fun k hk => by linarith [hv k hk]) (fun _ _ => by simp) hΦ0_v
    dsimp only at hv_sq; rw [rationalLyapunovCone_zero_coupling] at hv_sq
    have hmono : (c_trans / lam_coh) ^ (2 * L) * D_0 ≤ c_0 ^ (2 * L) * D_0 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hc hlam_pos.le)
        (div_le_div_of_nonneg_right hc_le hlam_pos.le) _) hD_pos.le
    exact ⟨hv_sq, (hv_sq.trans hmono).trans hcontr⟩

/-- Pushforward Chernoff good-coverage probability bound on `ω : Fin N → X` for any `M`-cell partition. -/
theorem chernoff_balanced_cell_coverage
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell] {N : ℕ} (hN : 0 < N)
    (cellOf : X → A_cell) (π_X : X → ℝ) (hπX_sum : ∑ x : X, π_X x = 1)
    {p_min M_ub δ_cov : ℝ} (hp_pos : 0 < p_min)
    (hp_floor : ∀ a : A_cell, p_min ≤ pushCellDist cellOf π_X a)
    (hM_card : (Fintype.card A_cell : ℝ) ≤ M_ub) (hδcov_pos : 0 < δ_cov)
    (hN_cov : (12 / p_min) * Real.log (2 * M_ub / δ_cov) ≤ (N : ℝ)) :
    (1 - 2 * M_ub * Real.exp (-((N : ℝ) * p_min) / 12) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → X =>
        InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω))), prodWeight π_X ω) ∧
    (1 - δ_cov ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → X =>
        InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω))), prodWeight π_X ω) := by
  have hM_pos : 0 < M_ub := by
    rcases Nat.eq_zero_or_pos (Fintype.card A_cell) with h0 | hpos
    · have h1 := (pushCellDist_sum cellOf π_X).trans hπX_sum
      rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at h1; norm_num at h1
    · exact lt_of_lt_of_le (Nat.cast_pos.mpr hpos) hM_card
  have hπ_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a := fun a => lt_of_lt_of_le hp_pos (hp_floor a)
  have hch := (pre_training_cell_chebyshev_and_operator_transfer (C := Fin 1)
    (pushCellDist cellOf π_X) hπ_pos ((pushCellDist_sum cellOf π_X).trans hπX_sum) hN).2.1.2
  have hpush :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → X =>
          InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω))), prodWeight π_X ω =
        ∑ u ∈ Finset.univ.filter (fun u : Fin N → A_cell =>
          InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure u)),
          prodWeight (pushCellDist cellOf π_X) u := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun ω : Fin N → X => cellOf ∘ ω) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hP : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure u)
    · have hEq :
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → X => cellOf ∘ ω = u),
            (if InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω))
              then prodWeight π_X ω else 0) =
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → X => cellOf ∘ ω = u), prodWeight π_X ω :=
        Finset.sum_congr rfl fun ω hω => by simp only [(Finset.mem_filter.mp hω).2, hP, ↓reduceIte]
      rw [hEq]; simp only [hP, ↓reduceIte]; unfold prodWeight pushCellDist
      have hrhs :
          ∏ s : Fin N, ∑ x ∈ Finset.univ.filter (fun x : X => cellOf x = u s), π_X x =
          ∏ s : Fin N, ∑ x : { x : X // cellOf x = u s }, π_X x.1 :=
        Finset.prod_congr rfl fun s _ => by
          rw [← Finset.sum_coe_sort]
          let e_s : { x : X // x ∈ Finset.univ.filter (fun x : X => cellOf x = u s) } ≃
              { x : X // cellOf x = u s } :=
            ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
              fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
              fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
          exact Equiv.sum_comp e_s (fun x => π_X x.1)
      rw [hrhs, Fintype.prod_sum (fun s (x : { x : X // cellOf x = u s }) => π_X x.1), ← Finset.sum_coe_sort]
      let e_fib : (∀ s : Fin N, { x : X // cellOf x = u s }) ≃
          { ω : Fin N → X // ω ∈ Finset.univ.filter (fun ω : Fin N → X => cellOf ∘ ω = u) } :=
        ⟨fun f => ⟨fun s => (f s).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun s => (f s).2⟩⟩,
          fun g s => ⟨g.1 s, congrFun (Finset.mem_filter.mp g.2).2 s⟩,
          fun _ => funext fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
      exact (Equiv.sum_comp e_fib (fun g => ∏ s : Fin N, π_X (g.1 s))).symm
    · simp only [hP, ↓reduceIte]
      exact Finset.sum_eq_zero fun ω hω => by simp only [(Finset.mem_filter.mp hω).2, hP, ↓reduceIte]
  have hsum_exp : ∑ a : A_cell, Real.exp (-((N : ℝ) * pushCellDist cellOf π_X a) / 12) ≤
      M_ub * Real.exp (-((N : ℝ) * p_min) / 12) :=
    ((Finset.sum_le_sum (g := fun _ => Real.exp (-((N : ℝ) * p_min) / 12)) fun a _ =>
      Real.exp_le_exp.mpr (by nlinarith [hp_floor a, Nat.cast_nonneg (α := ℝ) N])).trans_eq
        (by simp)).trans (mul_le_mul_of_nonneg_right hM_card (Real.exp_pos _).le)
  have hcov_M : 1 - 2 * M_ub * Real.exp (-((N : ℝ) * p_min) / 12) ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → X =>
        InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω))), prodWeight π_X ω := by
    rw [hpush]; linarith
  have hexp_le : 2 * M_ub * Real.exp (-((N : ℝ) * p_min) / 12) ≤ δ_cov := by
    have h1 : Real.log (2 * M_ub / δ_cov) ≤ (N : ℝ) * p_min / 12 := by
      have hm := mul_le_mul_of_nonneg_left hN_cov (div_pos hp_pos (by norm_num : (0 : ℝ) < 12)).le
      rw [← mul_assoc, show (p_min / 12) * (12 / p_min) = 1 by field_simp [hp_pos.ne'], one_mul] at hm
      linarith
    have h2M_ne : (2 * M_ub : ℝ) ≠ 0 := by positivity
    have h2 : -((N : ℝ) * p_min) / 12 ≤ Real.log (δ_cov / (2 * M_ub)) := by
      rw [Real.log_div h2M_ne hδcov_pos.ne'] at h1; rw [Real.log_div hδcov_pos.ne' h2M_ne]; linarith
    have h3 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity : 0 ≤ 2 * M_ub)
    rwa [Real.exp_log (div_pos hδcov_pos (by positivity)), mul_div_cancel₀ δ_cov h2M_ne] at h3
  exact ⟨hcov_M, by linarith⟩

/-- **Cylindrical Ratchet Enclosure (Stage 1 `d → r_low`, `d`-Free Sample Complexity & `O(log d)` Depth Closure)**. -/
theorem cylindrical_ratchet_enclosure
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell] {r_low C L N N' : ℕ} {m : ℕ → ℕ}
    (W : OrderKJetMotherWavelet) (cellOf : X → A_cell) (π_X : X → ℝ) (feat : X → Fin (m 0) → ℝ)
    (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1) (hN : 0 < N) (hN' : 0 < N')
    (A : (Fin N → X) → (X → Fin C → ℝ)) (ω : Fin N → X)
    (W_0 Δ_res : ∀ ℓ : Fin L, Matrix (Fin (m (ℓ.val + 1))) (Fin (m ℓ.val)) ℝ)
    (U_coh : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin r_low) ℝ)
    (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin r_low) ℝ)
    (b_t : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (W_out : Matrix (Fin C) (Fin (m L)) ℝ) (b_out : Fin C → ℝ)
    (hA_lin : ∀ x : X, ∀ c : Fin C,
      A ω x c =
        (W_out *ᵥ spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_t (feat x) L) c +
          b_out c)
    (x_rep : A_cell → X) {σ_hid B_res B_coh : ℕ → ℝ}
    {δ_perp_sq c_0 D_perp ε_perp p_min M_core δ_cov : ℝ}
    (hσ : ∀ ℓ, ℓ < L → 0 ≤ σ_hid ℓ) (hBres : ∀ ℓ, ℓ < L → 0 ≤ B_res ℓ)
    (hBcoh : ∀ ℓ, ℓ < L → 0 ≤ B_coh ℓ) (hQ0 : (Q 0)ᵀ * Q 0 = 1)
    (hop : ∀ ℓ : Fin L, ∀ u : Fin (m ℓ.val) → ℝ, vecNorm (W_0 ℓ *ᵥ u) ≤ 4 * σ_hid ℓ.val * vecNorm u)
    (hres : ∀ ℓ : Fin L, frobSq (Δ_res ℓ) ≤ (B_res ℓ.val) ^ 2)
    (hU : ∀ ℓ, ℓ < L → ∀ v : Fin r_low → ℝ, vecNorm (U_coh ℓ *ᵥ v) ≤ B_coh ℓ * vecNorm v)
    (hδ_perp_l2 : ∑ x : X, π_X x * vecNormSq ((feat x - feat (x_rep (cellOf x))) -
      (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x))))) ≤ δ_perp_sq)
    (hδ_le_D : δ_perp_sq ≤ D_perp) (hD_pos : 0 < D_perp) (hε_pos : 0 < ε_perp)
    (hc0_pos : 0 < c_0) (hc0_lt1 : c_0 < 1)
    (hc_unif : ∀ ℓ, ℓ < L → W.L_σ * (4 * σ_hid ℓ + B_res ℓ) ≤ c_0)
    (hL_log : Real.log (D_perp / ε_perp) / (2 * Real.log (1 / c_0)) ≤ (L : ℝ))
    (hp_pos : 0 < p_min) (hp_floor : ∀ a : A_cell, p_min ≤ pushCellDist cellOf π_X a)
    (hM_card : (Fintype.card A_cell : ℝ) ≤ M_core) (hδcov_pos : 0 < δ_cov)
    (hN_cov : (12 / p_min) * Real.log (2 * M_core / δ_cov) ≤ (N : ℝ))
    (K : A_cell → A_cell → ℝ) (y_val : Fin C)
    {κ_pop K_max lam_pop G_coh ρ_align θ_split γ_tr γ_test : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hfrob_pos : 0 < frobSq W_out) (hGcoh : 0 < G_coh)
    (hρ : 0 < ρ_align) (hθ0 : 0 < θ_split) (hθ1 : θ_split < 1) (hγ : γ_test < γ_tr)
    (halign : ρ_align * frobSq W_out * G_coh ≤ (γ_tr - γ_test) ^ 2)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellDist cellOf π_X a * K a b)
    (hPoinc_pop :
      let f_bar : A_cell → Fin C → ℝ := fun a c =>
        (W_out *ᵥ spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_t
          (feat (x_rep a)) L) c + b_out c
      lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a *
        vecSq (fun c => f_bar a c - ∑ a' : A_cell, pushCellDist cellOf π_X a' * f_bar a' c)) ≤
        kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar)
    (hMargin :
      let f_bar : A_cell → Fin C → ℝ := fun a c =>
        (W_out *ᵥ spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_t
          (feat (x_rep a)) L) c + b_out c
      HasClassMargin (fun c => ∑ a : A_cell, empMeasure (cellOf ∘ ω) a * f_bar a c) y_val γ_tr) :
    let c_trans : ℕ → ℝ := fun ℓ => W.L_σ * (4 * σ_hid ℓ + B_res ℓ)
    let eval := spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_t
    let h_bar : A_cell → Fin (m L) → ℝ := fun a => eval (feat (x_rep a)) L
    let μ_cell := empMeasure (cellOf ∘ ω)
    let Δ_par_x : X → ℝ := fun x =>
      (∏ ℓ ∈ Finset.range L, c_trans ℓ) * vecNorm ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x)))) +
      ∑ ℓ ∈ Finset.range L, (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j) * (W.L_σ * B_coh ℓ) *
        vecNorm ((Q ℓ)ᵀ *ᵥ (eval (feat x) ℓ - eval (feat (x_rep (cellOf x))) ℓ))
    let E_cyl : ℝ := 2 * ε_perp + 2 * ∑ x : X, π_X x * (Δ_par_x x) ^ 2
    let R_cyl :=
      (8 / (κ_pop * (1 - θ_split) ^ 2 * ρ_align)) *
        ((4 + 6 * K_max / lam_pop) * (kernelSelfDirichlet K μ_cell h_bar / G_coh)) +
      (2 / (θ_split ^ 2 * ρ_align)) * (E_cyl / G_coh)
    (1 - 2 * M_core * Real.exp (-((N : ℝ) * p_min) / 12) ≤
      ∑ ω' ∈ Finset.univ.filter
        (fun ω' : Fin N → X => InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω'))),
        prodWeight π_X ω') ∧
    (1 - δ_cov ≤
      ∑ ω' ∈ Finset.univ.filter
        (fun ω' : Fin N → X => InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω'))),
        prodWeight π_X ω') ∧
    (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * δ_perp_sq ≤ ε_perp ∧
    ∑ x : X, π_X x * marginErrInd (A ω x) y_val γ_test ≤ R_cyl ∧
    ∑ ω' : Fin N' → X,
      prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (A ω x') y_val γ_test) ≤ R_cyl := by
  intro c_trans eval h_bar μ_cell Δ_par_x E_cyl R_cyl
  have hA_ne : Nonempty A_cell := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero fun h0 => by
    have h1 := (pushCellDist_sum cellOf π_X).trans hπX_sum
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at h1
    norm_num at h1)
  have hKmax_nn : 0 ≤ K_max := hA_ne.elim fun a₀ => (hK_nn a₀ a₀).trans (hK_max a₀ a₀)
  have hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a :=
    fun a => lt_of_lt_of_le hp_pos (hp_floor a)
  obtain ⟨hcov_M, hcov_δ⟩ :=
    chernoff_balanced_cell_coverage hN cellOf π_X hπX_sum hp_pos hp_floor hM_card hδcov_pos hN_cov
  have hWall2b := ratchet_flow_spatial_filtering_anisotropic_enclosure_l2_cell W cellOf π_X feat
    hπX_nn hπX_sum hπ_cell_pos hN hN' A ω W_0 Δ_res U_coh Q b_t W_out b_out hA_lin x_rep
    hσ hBres hBcoh hQ0 hop hres hU hδ_perp_l2 K y_val hK_nn hKmax_nn hK_max hκ hlam hfrob_pos
    hGcoh hρ hθ0 hθ1 hγ halign hgood hcov_pop hPoinc_pop hMargin
  have hδ_nn : 0 ≤ δ_perp_sq :=
    (Finset.sum_nonneg fun x _ => mul_nonneg (hπX_nn x) (vecNormSq_nonneg _)).trans hδ_perp_l2
  have hperp_col : (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * δ_perp_sq ≤ ε_perp :=
    (mul_le_mul (hWall2b.2.2.2.2.2 c_0 hc0_pos.le hc_unif) hδ_le_D hδ_nn
      (pow_nonneg hc0_pos.le _)).trans
      (log_dim_depth_contraction hc0_pos hc0_lt1 hD_pos hε_pos hL_log)
  have hR_le :
      (8 / (κ_pop * (1 - θ_split) ^ 2 * ρ_align)) *
        ((4 + 6 * K_max / lam_pop) * (kernelSelfDirichlet K μ_cell h_bar / G_coh)) +
      (2 / (θ_split ^ 2 * ρ_align)) *
        ((2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * δ_perp_sq +
          2 * ∑ x : X, π_X x * (Δ_par_x x) ^ 2) / G_coh) ≤ R_cyl :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by dsimp [E_cyl]; linarith) hGcoh.le) (by positivity))
  exact ⟨hcov_M, hcov_δ, hperp_col, hWall2b.2.2.2.1.trans hR_le, hWall2b.2.2.2.2.1.trans hR_le⟩

end
end Paper.Chapters.Ch16b_DimensionalCollapse.CylindricalCollapse
