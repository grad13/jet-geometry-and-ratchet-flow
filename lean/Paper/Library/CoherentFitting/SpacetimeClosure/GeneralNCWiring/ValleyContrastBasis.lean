module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.MiniBatchLaplacianVariance
public import Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
public import Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration


/-!
# `GeneralNCWiring.ValleyContrastBasis`

Valley partition primitives (`valleyFinset`, `valleyCard`, `valleyAvg`, `valleyAvgProj`,
`globalAvg`) and constructive existence of the `L^2(μ)`-orthonormal Helmert
valley-contrast basis (`exists_valley_contrast_basis`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_zero vecNorm_smul
    vecNorm_add_le vecNorm_sub_le dotProduct_le_vecNorm_mul)
open Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
  (weightedLSE lse_bregman_nonneg_0p10 lse_quad_upper_0p10)
open Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
  (HasClassMargin)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
  (m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.MiniBatchLaplacianVariance
  (powersetCard_linear_avg powersetCard_centered_sq_avg)
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel

noncomputable section
set_option autoImplicit false

/-! ## Section 0 — Shared Valley Partition Primitives & General `(M1)+(M2)` Multi-Stage Operator -/

/-- Sample index finset `V_c = {s : Fin N | y s = c}` for class valley `c : Fin C`. -/
def valleyFinset {N C : ℕ} (y : Fin N → Fin C) (c : Fin C) : Finset (Fin N) :=
  Finset.univ.filter (fun s : Fin N => y s = c)

/-- Valley sample count `N_c = |V_c|`. -/
def valleyCard {N C : ℕ} (y : Fin N → Fin C) (c : Fin C) : ℕ :=
  (valleyFinset y c).card

/-- Valley average `(1 / N_c) ∑_{s ∈ V_c} v s` on class `c : Fin C`. -/
def valleyAvg {N C : ℕ} (y : Fin N → Fin C) (v : Fin N → ℝ) (c : Fin C) : ℝ :=
  (1 / (valleyCard y c : ℝ)) * ∑ s ∈ valleyFinset y c, v s

/-- Samplewise valley-average projection `v_val s = valleyAvg y v (y s)`. -/
def valleyAvgProj {N C : ℕ} (y : Fin N → Fin C) (v : Fin N → ℝ) (s : Fin N) : ℝ :=
  valleyAvg y v (y s)

/-- Empirical sample average `(1 / N) ∑_{s : Fin N} v s`. -/
def globalAvg {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ s : Fin N, v s

lemma valleyCard_sum_eq {N C : ℕ} (y : Fin N → Fin C) :
    ∑ c : Fin C, valleyCard y c = N := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
    (t := (Finset.univ : Finset (Fin C))) (fun s _ => Finset.mem_univ (y s)) (fun _ => (1 : ℕ))
  simpa [valleyCard, valleyFinset] using hfib

lemma sum_comp_valley_eq {N C : ℕ} (y : Fin N → Fin C) (f : Fin C → ℝ) :
    ∑ s : Fin N, f (y s) = ∑ c : Fin C, (valleyCard y c : ℝ) * f c := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
    (t := (Finset.univ : Finset (Fin C))) (fun s _ => Finset.mem_univ (y s)) (fun s => f (y s))
  rw [← hfib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcon : ∑ s ∈ valleyFinset y c, f (y s) = ∑ _s ∈ valleyFinset y c, f c :=
    Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
  change ∑ s ∈ valleyFinset y c, f (y s) = _
  rw [hcon, Finset.sum_const, nsmul_eq_mul]; rfl

lemma sum_valley_sub_valleyAvg_eq_zero {N C : ℕ} (y : Fin N → Fin C) (v : Fin N → ℝ)
    (c : Fin C) (hc : 1 ≤ valleyCard y c) :
    ∑ s ∈ valleyFinset y c, (v s - valleyAvg y v c) = 0 := by
  have hNc : (valleyCard y c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  change ∑ s ∈ valleyFinset y c, v s - (valleyCard y c : ℝ) * ((1 / (valleyCard y c : ℝ)) *
    ∑ s ∈ valleyFinset y c, v s) = 0
  field_simp [hNc]; ring

lemma valleyAvgProj_selfAdjoint {N C : ℕ} (y : Fin N → Fin C) (u v : Fin N → ℝ) :
    ∑ s : Fin N, valleyAvgProj y u s * v s = ∑ s : Fin N, u s * valleyAvgProj y v s := by
  have hfibL := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
    (t := (Finset.univ : Finset (Fin C))) (fun s _ => Finset.mem_univ (y s))
    (fun s => valleyAvgProj y u s * v s)
  have hfibR := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
    (t := (Finset.univ : Finset (Fin C))) (fun s _ => Finset.mem_univ (y s))
    (fun s => u s * valleyAvgProj y v s)
  rw [← hfibL, ← hfibR]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hL : ∑ s ∈ valleyFinset y c, valleyAvgProj y u s * v s =
      valleyAvg y u c * ∑ s ∈ valleyFinset y c, v s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs => ?_
    simp [valleyAvgProj, (Finset.mem_filter.mp hs).2]
  have hR : ∑ s ∈ valleyFinset y c, u s * valleyAvgProj y v s =
      (∑ s ∈ valleyFinset y c, u s) * valleyAvg y v c := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs => ?_
    simp [valleyAvgProj, (Finset.mem_filter.mp hs).2]
  change ∑ s ∈ valleyFinset y c, valleyAvgProj y u s * v s =
    ∑ s ∈ valleyFinset y c, u s * valleyAvgProj y v s
  rw [hL, hR]; unfold valleyAvg; ring

lemma valleyAvgProj_idem {N C : ℕ} (y : Fin N → Fin C) (v : Fin N → ℝ)
    (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c) (s : Fin N) :
    valleyAvgProj y (valleyAvgProj y v) s = valleyAvgProj y v s := by
  have hNc_ge := hNc (y s)
  have hNc_ne : (valleyCard y (y s) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcon : ∑ s' ∈ valleyFinset y (y s), valleyAvgProj y v s' =
      (valleyCard y (y s) : ℝ) * ((1 / (valleyCard y (y s) : ℝ)) *
        ∑ s' ∈ valleyFinset y (y s), v s') := by
    dsimp [valleyCard]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun s' hs' => by
      simp [valleyAvgProj, valleyAvg, valleyCard, (Finset.mem_filter.mp hs').2]
  change (1 / (valleyCard y (y s) : ℝ)) * ∑ s' ∈ valleyFinset y (y s), valleyAvgProj y v s' =
    (1 / (valleyCard y (y s) : ℝ)) * ∑ s' ∈ valleyFinset y (y s), v s'
  rw [hcon]; field_simp [hNc_ne]


/-! ## Section 1 — Step 1: `L^2(μ)` Orthogonal 3-Split & Within-Valley Poincaré Absorption -/

private lemma sum_weighted_helmert_split {N C : ℕ} (y : Fin N → Fin C) (hC : 2 ≤ C)
    (a : Fin (C - 1)) (f : Fin C → ℝ) :
    let M_a : ℝ := ∑ c : Fin C, if c.val ≤ a.val then (valleyCard y c : ℝ) else 0
    let n_next : ℝ := (valleyCard y ⟨a.val + 1, by omega⟩ : ℝ)
    let ψ : Fin C → ℝ := fun c => if c.val ≤ a.val then n_next else if c.val = a.val + 1 then -M_a else 0
    ∑ c : Fin C, (valleyCard y c : ℝ) * ψ c * f c =
      n_next * (∑ c : Fin C, if c.val ≤ a.val then (valleyCard y c : ℝ) * f c else 0) -
        M_a * (n_next * f ⟨a.val + 1, by omega⟩) := by
  intro M_a n_next ψ
  have hpt : ∀ c : Fin C, (valleyCard y c : ℝ) * ψ c * f c =
      n_next * (if c.val ≤ a.val then (valleyCard y c : ℝ) * f c else 0) -
        if c = ⟨a.val + 1, by omega⟩ then M_a * (n_next * f ⟨a.val + 1, by omega⟩) else 0 := fun c => by
    dsimp [ψ]
    by_cases hc1 : c.val ≤ a.val
    · have hne : c ≠ ⟨a.val + 1, by omega⟩ := fun h => by
        have hv : c.val = a.val + 1 := congrArg Fin.val h; omega
      simp [hc1, hne]; ring
    · by_cases hc2 : c.val = a.val + 1
      · have heq : c = ⟨a.val + 1, by omega⟩ := Fin.ext hc2
        rw [heq]; simp [n_next]; ring
      · have hne : c ≠ ⟨a.val + 1, by omega⟩ := fun h => hc2 (congrArg Fin.val h)
        simp [hc1, hc2, hne]
  simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Constructive Existence of `L^2(μ)`-Orthonormal Valley-Contrast Basis (`r = C - 1`)**
for any `N ≥ 2`, `C ≥ 2`, and non-empty class valleys `y : Fin N → Fin C` (`0` spectral theorem). -/
theorem exists_valley_contrast_basis {N C : ℕ} (hN : 2 ≤ N) (hC : 2 ≤ C)
    (y : Fin N → Fin C) (hNc : ∀ c : Fin C, 1 ≤ valleyCard y c) :
    ∃ U_μ : Matrix (Fin N) (Fin (C - 1)) ℝ,
      (1 / (N : ℝ)) • (U_μᵀ * U_μ) = 1 ∧
      (∀ a : Fin (C - 1), ∑ s : Fin N, U_μ s a = 0) ∧
      (∀ (v : Fin N → ℝ) (s : Fin N),
        valleyAvgProj y v s =
          globalAvg v + (1 / (N : ℝ)) * ∑ a : Fin (C - 1), (∑ s' : Fin N, U_μ s' a * v s') * U_μ s a) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNc_pos : ∀ c : Fin C, (0 : ℝ) < (valleyCard y c : ℝ) := fun c => by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hNc c)
  let M_a : Fin (C - 1) → ℝ := fun a =>
    ∑ c : Fin C, if c.val ≤ a.val then (valleyCard y c : ℝ) else 0
  let n_next : Fin (C - 1) → ℝ := fun a => (valleyCard y ⟨a.val + 1, by omega⟩ : ℝ)
  let ψ : Fin (C - 1) → Fin C → ℝ := fun a c =>
    if c.val ≤ a.val then n_next a else if c.val = a.val + 1 then -M_a a else 0
  let helmertNorm : Fin (C - 1) → ℝ := fun a =>
    Real.sqrt (M_a a * n_next a * (M_a a + n_next a) / (N : ℝ))
  let φ : Fin (C - 1) → Fin C → ℝ := fun a c => ψ a c / helmertNorm a
  have hMa_pos : ∀ a : Fin (C - 1), 0 < M_a a := fun a => by
    have h0 : (valleyCard y ⟨0, by omega⟩ : ℝ) ≤ M_a a := by
      have hterm := Finset.single_le_sum (f := fun c : Fin C =>
          if c.val ≤ a.val then (valleyCard y c : ℝ) else 0)
        (fun c _ => by split_ifs <;> positivity) (Finset.mem_univ (⟨0, by omega⟩ : Fin C))
      simpa using hterm
    exact lt_of_lt_of_le (hNc_pos ⟨0, by omega⟩) h0
  have hn_pos : ∀ a : Fin (C - 1), 0 < n_next a := fun a => hNc_pos ⟨a.val + 1, by omega⟩
  have hnorm_pos : ∀ a : Fin (C - 1), 0 < helmertNorm a := fun a =>
    Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos (hMa_pos a) (hn_pos a))
      (add_pos (hMa_pos a) (hn_pos a))) hN_pos)
  have hnorm_sq : ∀ a : Fin (C - 1), helmertNorm a ^ 2 =
      M_a a * n_next a * (M_a a + n_next a) / (N : ℝ) := fun a =>
    Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (hMa_pos a).le (hn_pos a).le)
      (add_pos (hMa_pos a) (hn_pos a)).le) hN_pos.le)
  have hψ_sum : ∀ a : Fin (C - 1), ∑ c : Fin C, (valleyCard y c : ℝ) * ψ a c = 0 := fun a => by
    have hs := sum_weighted_helmert_split y hC a (fun _ => 1)
    simp only [mul_one] at hs; rw [hs]; change n_next a * M_a a - M_a a * n_next a = 0; ring
  have hφ_sum : ∀ a : Fin (C - 1), ∑ c : Fin C, (valleyCard y c : ℝ) * φ a c = 0 := fun a => by
    simp_rw [φ, mul_div_assoc', ← Finset.sum_div, hψ_sum a, zero_div]
  have hφ_diag : ∀ a : Fin (C - 1), ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * (φ a c * φ a c) = 1 := fun a => by
    have hs := sum_weighted_helmert_split y hC a (ψ a)
    have hsub : ∑ c : Fin C, (if c.val ≤ a.val then (valleyCard y c : ℝ) * ψ a c else 0) =
        M_a a * n_next a := by
      have hcon : ∑ c : Fin C, (if c.val ≤ a.val then (valleyCard y c : ℝ) * ψ a c else 0) =
          n_next a * M_a a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : c.val ≤ a.val <;> simp [hc, ψ]; ring
      linarith
    have hpsi_at : ψ a ⟨a.val + 1, by omega⟩ = -M_a a := by dsimp [ψ]; simp
    rw [hsub, hpsi_at] at hs
    have hnum : ∑ c : Fin C, (valleyCard y c : ℝ) * ψ a c * ψ a c =
        M_a a * n_next a * (M_a a + n_next a) := by linarith
    have hrew : ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * (φ a c * φ a c) =
        (∑ c : Fin C, (valleyCard y c : ℝ) * ψ a c * ψ a c) / ((N : ℝ) * helmertNorm a ^ 2) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => ?_
      dsimp [φ]; ring
    rw [hrew, hnum, hnorm_sq a]
    field_simp [hN_pos.ne', (hMa_pos a).ne', (hn_pos a).ne', (add_pos (hMa_pos a) (hn_pos a)).ne']
  have hφ_off_lt : ∀ {a b : Fin (C - 1)}, a.val < b.val →
      ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * (φ a c * φ b c) = 0 := by
    intro a b hab
    have hs := sum_weighted_helmert_split y hC a (ψ b)
    have hle1 : ∀ c : Fin C, c.val ≤ a.val → ψ b c = n_next b := fun c hc => by
      dsimp [ψ]; simp [show c.val ≤ b.val by omega]
    have hle2 : ψ b ⟨a.val + 1, by omega⟩ = n_next b := by
      dsimp [ψ]; simp [show a.val + 1 ≤ b.val by omega]
    have hsub : ∑ c : Fin C, (if c.val ≤ a.val then (valleyCard y c : ℝ) * ψ b c else 0) =
        M_a a * n_next b := by
      dsimp [M_a]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c.val ≤ a.val <;> simp [hc, hle1 c]
    rw [hsub, hle2] at hs
    have hψ_orth : ∑ c : Fin C, (valleyCard y c : ℝ) * ψ a c * ψ b c = 0 := by linarith
    have hrew : ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * (φ a c * φ b c) =
        (∑ c : Fin C, (valleyCard y c : ℝ) * ψ a c * ψ b c) /
          ((N : ℝ) * helmertNorm a * helmertNorm b) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => ?_; dsimp [φ]; ring
    rw [hrew, hψ_orth, zero_div]
  let U_μ : Matrix (Fin N) (Fin (C - 1)) ℝ := Matrix.of fun s a => φ a (y s)
  refine ⟨U_μ, ?_, ?_, ?_⟩
  · ext a b
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      smul_eq_mul, Matrix.one_apply, U_μ]
    have hsum : ∑ s : Fin N, φ a (y s) * φ b (y s) =
        ∑ c : Fin C, (valleyCard y c : ℝ) * (φ a c * φ b c) := sum_comp_valley_eq y (fun c => φ a c * φ b c)
    rw [Finset.mul_sum]
    have hrewrite : (∑ s : Fin N, (1 / (N : ℝ)) * (φ a (y s) * φ b (y s))) =
        ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * (φ a c * φ b c) := by
      rw [← Finset.mul_sum, hsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hrewrite]
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · have hne : a ≠ b := fun h => by subst h; omega
      simp [hne, hφ_off_lt hlt]
    · have hab : a = b := Fin.ext heq; subst hab; simp [hφ_diag a]
    · have hne : a ≠ b := fun h => by subst h; omega
      have hcomm : ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * (φ a c * φ b c) =
          ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * (φ b c * φ a c) :=
        Finset.sum_congr rfl fun c _ => by ring
      rw [hcomm, hφ_off_lt hgt]; simp [hne]
  · intro a
    simp only [U_μ, Matrix.of_apply]
    rw [sum_comp_valley_eq y (φ a), hφ_sum a]
  · intro v s
    let v_bar : Fin C → ℝ := valleyAvg y v
    have hglob : globalAvg v = ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * v_bar c := by
      unfold globalAvg
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
        (t := (Finset.univ : Finset (Fin C))) (fun s' _ => Finset.mem_univ (y s')) v
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hNc_ne : (valleyCard y c : ℝ) ≠ 0 := (hNc_pos c).ne'
      change (1 / (N : ℝ)) * ∑ s' ∈ valleyFinset y c, v s' = ((valleyCard y c : ℝ) / (N : ℝ)) * v_bar c
      dsimp [v_bar, valleyAvg]; field_simp [hN_pos.ne', hNc_ne]
    have hcoeff : ∀ a : Fin (C - 1), (1 / (N : ℝ)) * ∑ s' : Fin N, U_μ s' a * v s' =
        ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * (φ a c * v_bar c) := fun a => by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin N)))
        (t := (Finset.univ : Finset (Fin C))) (fun s' _ => Finset.mem_univ (y s'))
        (fun s' => U_μ s' a * v s')
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hcon : ∑ s' ∈ valleyFinset y c, U_μ s' a * v s' = φ a c * ∑ s' ∈ valleyFinset y c, v s' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' hs' => by
          simp [U_μ, (Finset.mem_filter.mp hs').2]
      have hNc_ne : (valleyCard y c : ℝ) ≠ 0 := (hNc_pos c).ne'
      change (1 / (N : ℝ)) * ∑ s' ∈ valleyFinset y c, U_μ s' a * v s' = _
      rw [hcon]; dsimp [v_bar, valleyAvg]; field_simp [hN_pos.ne', hNc_ne]
    let c_coef : Fin (C - 1) → ℝ := fun a => (1 / (N : ℝ)) * ∑ s' : Fin N, U_μ s' a * v s'
    let r_vec : Fin C → ℝ := fun c => v_bar c - (globalAvg v + ∑ a : Fin (C - 1), c_coef a * φ a c)
    have hr_sum : ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * r_vec c = 0 := by
      have hw_sum : ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) = 1 := by
        rw [← Finset.sum_div, show (∑ c : Fin C, (valleyCard y c : ℝ)) = (N : ℝ) by
          exact_mod_cast valleyCard_sum_eq y, div_self hN_pos.ne']
      have hφ_w : ∀ a : Fin (C - 1), ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * φ a c = 0 := fun a => by
        have h1 := hφ_sum a
        rw [show (∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * φ a c) =
          (∑ c : Fin C, (valleyCard y c : ℝ) * φ a c) / (N : ℝ) by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring, h1, zero_div]
      have hpt : ∀ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * r_vec c =
          ((valleyCard y c : ℝ) / (N : ℝ)) * v_bar c - ((valleyCard y c : ℝ) / (N : ℝ)) * globalAvg v -
            ∑ a : Fin (C - 1), c_coef a * (((valleyCard y c : ℝ) / (N : ℝ)) * φ a c) := fun c => by
        dsimp [r_vec]; rw [mul_sub, mul_add, ← sub_sub, Finset.mul_sum]
        congr 1; congr 1
        ext a; ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← hglob, ← Finset.sum_mul, hw_sum, one_mul, sub_self, zero_sub]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hφ_w, mul_zero, Finset.sum_const_zero, neg_zero]
    have hr_orth : ∀ a : Fin (C - 1),
        ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * ψ a c * r_vec c = 0 := by
      intro a
      have hφr : ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * φ a c * r_vec c = 0 := by
        have hpt : ∀ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * φ a c * r_vec c =
            ((valleyCard y c : ℝ) / (N : ℝ)) * (φ a c * v_bar c) -
              globalAvg v * (((valleyCard y c : ℝ) / (N : ℝ)) * φ a c) -
              ∑ b : Fin (C - 1), c_coef b * (((valleyCard y c : ℝ) / (N : ℝ)) * (φ a c * φ b c)) := fun c => by
          dsimp [r_vec]; rw [mul_sub, mul_add, ← sub_sub, Finset.mul_sum]
          refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (by ring) (by ring)) ?_
          exact Finset.sum_congr rfl fun b _ => by ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← hcoeff a, ← Finset.mul_sum]
        have hφ_w : ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * φ a c = 0 := by
          have h1 := hφ_sum a
          rw [show (∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * φ a c) =
            (∑ c : Fin C, (valleyCard y c : ℝ) * φ a c) / (N : ℝ) by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring, h1, zero_div]
        rw [hφ_w, mul_zero, sub_zero, Finset.sum_comm]
        have hsum_b : ∑ b : Fin (C - 1), c_coef b *
            ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * (φ a c * φ b c) = c_coef a := by
          rw [Finset.sum_eq_single a]
          · rw [hφ_diag a, mul_one]
          · intro b _ hba
            rcases lt_or_gt_of_ne hba with hlt | hgt
            · have hcomm : ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * (φ a c * φ b c) =
                  ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * (φ b c * φ a c) :=
                Finset.sum_congr rfl fun c _ => by ring
              rw [hcomm, hφ_off_lt (by exact Fin.lt_def.mp hlt), mul_zero]
            · rw [hφ_off_lt (by exact Fin.lt_def.mp hgt), mul_zero]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        have hpull : ∑ b : Fin (C - 1), ∑ c : Fin C, c_coef b * (((valleyCard y c : ℝ) / (N : ℝ)) * (φ a c * φ b c)) =
            ∑ b : Fin (C - 1), c_coef b * ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * (φ a c * φ b c) :=
          Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
        rw [hpull, hsum_b, sub_self]
      have hmul : ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * ψ a c * r_vec c =
          helmertNorm a * ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * φ a c * r_vec c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        dsimp [φ]; field_simp [(hnorm_pos a).ne']
      rw [hmul, hφr, mul_zero]
    let S : ℕ → ℝ := fun k => ∑ c : Fin C, if c.val ≤ k then ((valleyCard y c : ℝ) / (N : ℝ)) * r_vec c else 0
    have hS_top : S (C - 1) = 0 := by
      have hcon : S (C - 1) = ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * r_vec c :=
        Finset.sum_congr rfl fun c _ => by simp [show c.val ≤ C - 1 by omega]
      rw [hcon, hr_sum]
    have hS_step : ∀ a : Fin (C - 1),
        S (a.val + 1) = S a.val + ((valleyCard y ⟨a.val + 1, by omega⟩ : ℝ) / (N : ℝ)) * r_vec ⟨a.val + 1, by omega⟩ := by
      intro a; dsimp [S]
      have hpt : ∀ c : Fin C,
          (if c.val ≤ a.val + 1 then ((valleyCard y c : ℝ) / (N : ℝ)) * r_vec c else 0) =
          (if c.val ≤ a.val then ((valleyCard y c : ℝ) / (N : ℝ)) * r_vec c else 0) +
          (if c = ⟨a.val + 1, by omega⟩ then ((valleyCard y c : ℝ) / (N : ℝ)) * r_vec c else 0) := fun c => by
        by_cases h1 : c.val ≤ a.val
        · have hne : c ≠ ⟨a.val + 1, by omega⟩ := fun h => by
            have hv : c.val = a.val + 1 := congrArg Fin.val h
            omega
          simp [h1, show c.val ≤ a.val + 1 by omega, hne]
        · by_cases h2 : c.val = a.val + 1
          · have heq : c = ⟨a.val + 1, by omega⟩ := Fin.ext h2
            rw [heq]; simp
          · have hne : c ≠ ⟨a.val + 1, by omega⟩ := fun h => h2 (congrArg Fin.val h)
            simp [h1, show ¬ c.val ≤ a.val + 1 by omega, hne]
      simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hS_rel : ∀ a : Fin (C - 1), (M_a a + n_next a) * S a.val = M_a a * S (a.val + 1) := by
      intro a
      have hs := sum_weighted_helmert_split y hC a (fun c => r_vec c / (N : ℝ))
      change ∑ c : Fin C, (valleyCard y c : ℝ) * ψ a c * (r_vec c / (N : ℝ)) =
          n_next a * (∑ c : Fin C, if c.val ≤ a.val then (valleyCard y c : ℝ) * (r_vec c / (N : ℝ)) else 0) -
            M_a a * (n_next a * (r_vec ⟨a.val + 1, by omega⟩ / (N : ℝ))) at hs
      have hlhs : ∑ c : Fin C, ((valleyCard y c : ℝ) / (N : ℝ)) * ψ a c * r_vec c =
          ∑ c : Fin C, (valleyCard y c : ℝ) * ψ a c * (r_vec c / (N : ℝ)) :=
        Finset.sum_congr rfl fun c _ => by ring
      have hs1 : (∑ c : Fin C, if c.val ≤ a.val then (valleyCard y c : ℝ) * (r_vec c / (N : ℝ)) else 0) =
          S a.val := Finset.sum_congr rfl fun c _ => by by_cases h : c.val ≤ a.val <;> simp [h]; ring
      rw [← hlhs, hr_orth a] at hs; rw [hs1] at hs
      have hs2 : n_next a * (r_vec ⟨a.val + 1, by omega⟩ / (N : ℝ)) = S (a.val + 1) - S a.val := by
        rw [hS_step a]; dsimp [n_next]; ring
      rw [hs2] at hs; linarith
    have hS_zero : ∀ j : ℕ, j ≤ C - 1 → S (C - 1 - j) = 0 := by
      intro j; induction j with
      | zero => intro _; simpa using hS_top
      | succ j ih =>
        intro hj
        let a : Fin (C - 1) := ⟨C - 2 - j, by omega⟩
        have ha1 : a.val + 1 = C - 1 - j := by dsimp [a]; omega
        have hrel := hS_rel a
        rw [ha1, ih (by omega), mul_zero] at hrel
        have hsum_pos : 0 < M_a a + n_next a := add_pos (hMa_pos a) (hn_pos a)
        have ha0 : S a.val = 0 := (mul_eq_zero.mp hrel).resolve_left hsum_pos.ne'
        simpa [a, show C - 1 - (j + 1) = C - 2 - j by omega] using ha0
    have hS_all : ∀ k : ℕ, k ≤ C - 1 → S k = 0 := fun k hk => by
      have heq : C - 1 - (C - 1 - k) = k := by omega
      rw [← heq]; exact hS_zero (C - 1 - k) (by omega)
    have hr_zero : ∀ c : Fin C, r_vec c = 0 := fun c => by
      have hwc : 0 < (valleyCard y c : ℝ) / (N : ℝ) := div_pos (hNc_pos c) hN_pos
      by_cases hc0 : c.val = 0
      · have heq : c = ⟨0, by omega⟩ := Fin.ext hc0
        have hS0 : S 0 = ((valleyCard y ⟨0, by omega⟩ : ℝ) / (N : ℝ)) * r_vec ⟨0, by omega⟩ := by
          dsimp [S]
          rw [show (∑ c' : Fin C, if c'.val ≤ 0 then ((valleyCard y c' : ℝ) / (N : ℝ)) * r_vec c' else 0) =
            ∑ c' : Fin C, if c' = ⟨0, by omega⟩ then ((valleyCard y c' : ℝ) / (N : ℝ)) * r_vec c' else 0 from
            Finset.sum_congr rfl fun c' _ => by
              by_cases h : c'.val ≤ 0
              · have hc' : c' = ⟨0, by omega⟩ := Fin.ext (by omega); simp [hc']
              · have hc' : c' ≠ ⟨0, by omega⟩ := fun hx => h (by simp [hx]); simp [h, hc']]
          simp
        rw [hS_all 0 (by omega)] at hS0
        have hS0' : 0 = ((valleyCard y c : ℝ) / (N : ℝ)) * r_vec c := by simpa [← heq] using hS0
        exact (mul_eq_zero.mp hS0'.symm).resolve_left hwc.ne'
      · let a : Fin (C - 1) := ⟨c.val - 1, by omega⟩
        have ha1 : a.val + 1 = c.val := by dsimp [a]; omega
        have hc_eq : (⟨a.val + 1, by omega⟩ : Fin C) = c := Fin.ext ha1
        have hst := hS_step a
        simp only [hc_eq] at hst
        rw [ha1, hS_all c.val (by omega), hS_all a.val (by dsimp [a]; omega), zero_add] at hst
        exact (mul_eq_zero.mp hst.symm).resolve_left hwc.ne'
    have hys := hr_zero (y s)
    dsimp [r_vec] at hys
    have hsum_eq : ∑ a : Fin (C - 1), c_coef a * φ a (y s) =
        (1 / (N : ℝ)) * ∑ a : Fin (C - 1), (∑ s' : Fin N, U_μ s' a * v s') * U_μ s a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [c_coef, U_μ]; ring
    rw [hsum_eq] at hys
    change v_bar (y s) = _
    linarith


end
end Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
