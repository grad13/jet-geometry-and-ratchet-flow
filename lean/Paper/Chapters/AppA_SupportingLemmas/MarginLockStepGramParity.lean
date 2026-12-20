module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Tactic
public import Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerJetBundle
public import Paper.Library.CoherentFitting.SpectralAndHinges.MarginLockStep

/-!
# `Paper.Chapters.AppA_SupportingLemmas.MarginLockStepGramParity`

Chapter 13 monograph theorems for Euler kernel–area–gain, margin-forced lock-step, and two-class
Gram permeability / parity-jet dichotomy (`0 sorry`, `0 admit`, `0` Taylor, `0` `η → 0`, `0` calculus/limits):
1. `margin_forced_gain_floor_and_lockstep`: Euler `K_k = (F² + A_{k+1}²) / G_k`,
   chain identity, root-free margin-forced gain floor, and `T`-independent loss-budget leak bound.
2. `two_class_gram_ceiling_and_parity_jet_dichotomy`: activation-independent Gram
   ceiling `p_V ≤ 1 - cos² α` (`cot² α ≤ tan² θ_V`) and `ReLU` rectification vs. `tanh` saturation.
3. `two_class_gram_three_term_split_and_dilution`: exact 3-term split
   `tan² θ = cot² α + E_λ + E_⊥`, shared-gate `cot²(α/2)`, in-plane `E_⊥` dilution, and depth scaling.
-/

namespace Paper.Chapters.AppA_SupportingLemmas.MarginLockStepGramParity

open scoped BigOperators
open Paper.Library.CoherentFitting.SpectralAndHinges.MultilayerJetBundle
open Paper.Library.CoherentFitting.SpectralAndHinges.MarginLockStep

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## 1. Theorem 15.11 — Euler Kernel–Area–Gain, Margin-Forced Gain Floor & Lock-Step -/

/-- **Theorem 15.11 (Euler Kernel–Area–Gain, Root-Free Margin-Forced Gain Floor & Loss-Budget Lock-Step)**:
1. `K_k = (F² + A_{k+1}²) / G_k` and chain identity `F² + A_V² = 2 R² (∏_{k<V} G_k)(∏_{k≥V} Γ_k)`.
2. Unconditional root-free margin-forced floor: for any threshold `m ≥ 0` obeying
   `2 * R2 * ∏ k, (G₀ k + m) ≤ F_mar²`, contraposition against `F_mar² ≤ 2 * R2 * ∏ k, G k` yields
   `m ≤ twoM + leak_pos` and `G₀ k + m - leak_pos - leak_neg k ≤ G k`.
3. `T`-independent loss-budget lock-step leak `|∑_{t<T} η² (g_sq₂ t - g_sq₁ t)| ≤ η * B_loss`. -/
theorem margin_forced_gain_floor_and_lockstep
    {m₀ m₁ L T : ℕ} (h₀ : Fin m₀ → ℝ) (h₁ p₀ : Fin m₁ → ℝ)
    (hh₀ : 0 < vecSqNorm h₀) (hh₁ : 0 < vecSqNorm h₁)
    {R2 prodG prodΓ : ℝ}
    (hhV : vecSqNorm h₁ = R2 * prodG) (hpV : vecSqNorm p₀ = 2 * prodΓ)
    (G₀ G C_err leak leak_neg : Fin (L + 1) → ℝ)
    {twoM leak_pos m F_mar : ℝ}
    (hG₀_pos : ∀ k, 0 < G₀ k)
    (hG_nn : ∀ k, 0 ≤ G k)
    (hG_eq : ∀ k, G k = G₀ k + twoM + C_err k + leak k)
    (hC_nn : ∀ k, 0 ≤ C_err k)
    (hlp : ∀ k, C_err k + leak k ≤ leak_pos)
    (hln : ∀ k, -leak k ≤ leak_neg k)
    (hm_nn : 0 ≤ m)
    (hR2_pos : 0 < R2)
    (hcs : F_mar ^ 2 ≤ 2 * R2 * ∏ k : Fin (L + 1), G k)
    (hm_thresh : 2 * R2 * ∏ k : Fin (L + 1), (G₀ k + m) ≤ F_mar ^ 2)
    {η B_loss : ℝ} (hη : 0 ≤ η)
    (g_sq₁ g_sq₂ : Fin T → ℝ)
    (hg₁_nn : ∀ t, 0 ≤ g_sq₁ t) (hg₂_nn : ∀ t, 0 ≤ g_sq₂ t)
    (hB₁ : ∑ t : Fin T, η * g_sq₁ t ≤ B_loss)
    (hB₂ : ∑ t : Fin T, η * g_sq₂ t ≤ B_loss) :
    -- (1) Euler kernel-area-gain identity
    (vecSqNorm h₀ * vecSqNorm p₀ =
      ((vecDot h₁ p₀) ^ 2 + interfaceAreaSq h₁ p₀) / (vecSqNorm h₁ / vecSqNorm h₀)) ∧
    -- (2) Multilayer chain identity
    ((vecDot h₁ p₀) ^ 2 + interfaceAreaSq h₁ p₀ = 2 * R2 * prodG * prodΓ) ∧
    -- (3) Path-independent root-free margin-forced gain floor
    (m ≤ twoM + leak_pos ∧
      ∀ k : Fin (L + 1), G₀ k + m - leak_pos - leak_neg k ≤ G k) ∧
    -- (4) T-independent loss-budget lock-step leak bound
    (|∑ t : Fin T, η ^ 2 * (g_sq₂ t - g_sq₁ t)| ≤ η * B_loss) := by
  -- (1) Euler kernel-area-gain identity
  have hE : vecSqNorm h₀ * vecSqNorm p₀ =
      ((vecDot h₁ p₀) ^ 2 + interfaceAreaSq h₁ p₀) / (vecSqNorm h₁ / vecSqNorm h₀) := by
    unfold interfaceAreaSq
    field_simp [hh₀.ne', hh₁.ne']
    ring
  -- (2) Multilayer chain identity
  have hC : (vecDot h₁ p₀) ^ 2 + interfaceAreaSq h₁ p₀ = 2 * R2 * prodG * prodΓ := by
    unfold interfaceAreaSq; rw [hhV, hpV]; ring
  -- (3) Path-independent root-free margin-forced gain floor by contraposition
  have hm_le : m ≤ twoM + leak_pos := by
    by_contra hnot
    have hlt_m : twoM + leak_pos < m := not_le.mp hnot
    have hG_lt : ∀ k : Fin (L + 1), G k < G₀ k + m := fun k => by
      linarith [hG_eq k, hlp k]
    have hGm_pos : ∀ k : Fin (L + 1), 0 < G₀ k + m := fun k =>
      add_pos_of_pos_of_nonneg (hG₀_pos k) hm_nn
    have hprod_lt := prod_lt_prod_of_nonneg_of_lt G (fun k => G₀ k + m) hG_nn hGm_pos hG_lt
    have hmul_lt : 2 * R2 * ∏ k : Fin (L + 1), G k <
        2 * R2 * ∏ k : Fin (L + 1), (G₀ k + m) :=
      mul_lt_mul_of_pos_left hprod_lt (mul_pos zero_lt_two hR2_pos)
    linarith
  -- (4) T-independent loss-budget lock-step leak bound
  have hleak : |∑ t : Fin T, η ^ 2 * (g_sq₂ t - g_sq₁ t)| ≤ η * B_loss := by
    have hsplit : ∑ t : Fin T, η ^ 2 * (g_sq₂ t - g_sq₁ t) =
        η * (∑ t : Fin T, η * g_sq₂ t) - η * (∑ t : Fin T, η * g_sq₁ t) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsplit, abs_le]
    have hS₁_nn : 0 ≤ ∑ t : Fin T, η * g_sq₁ t :=
      Finset.sum_nonneg fun t _ => mul_nonneg hη (hg₁_nn t)
    have hS₂_nn : 0 ≤ ∑ t : Fin T, η * g_sq₂ t :=
      Finset.sum_nonneg fun t _ => mul_nonneg hη (hg₂_nn t)
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hB₁ hη, mul_nonneg hη hS₂_nn],
      by linarith [mul_le_mul_of_nonneg_left hB₂ hη, mul_nonneg hη hS₁_nn]⟩
  have hfloor : ∀ k : Fin (L + 1), G₀ k + m - leak_pos - leak_neg k ≤ G k := fun k => by
    linarith [hG_eq k, hC_nn k, hln k]
  exact ⟨hE, hC, ⟨hm_le, hfloor⟩, hleak⟩

/-! ## 2. Theorem 15.14 — Two-Class Gram Permeability Ceiling & Parity-Jet Dichotomy (ReLU vs. tanh) -/

/-- **Theorem 15.14 (Two-Class Gram Permeability Ceiling & Parity-Jet Dichotomy `ReLU` vs. `tanh`)**:
1. Activation-independent Gram ceiling `p_V ≤ 1 - cos² α` and functional contrast floor `cot² α ≤ tan² θ_V`.
2. Parity-jet identity on `(+d, -d)` for `σ = σ_odd + σ_even`.
3. `ReLU` even-jet rectification (`|d|/2` common mode, `⟨ReLU(d), ReLU(-d)⟩ = 0`) vs. `tanh`
   odd-jet preservation (`cos α = -1` at `c = 0`) and saturation wall (`c_j > |d_j|`). -/
theorem two_class_gram_ceiling_and_parity_jet_dichotomy
    {m : ℕ} (hm : 0 < m) (h_p h_m p d c : Fin m → ℝ)
    (hhp : 0 < vecSqNorm h_p) (hhm : 0 < vecSqNorm h_m) (hp : 0 < vecSqNorm p)
    (hcorr : 0 < vecDot h_p h_m)
    (hpos_p : 0 < vecDot p h_p) (hneg_m : vecDot p h_m ≤ 0)
    (hnoncol : (vecDot h_p h_m) ^ 2 / (vecSqNorm h_p * vecSqNorm h_m) < 1)
    (σ_odd σ_even : ℝ → ℝ)
    (hodd : ∀ x, σ_odd (-x) = -σ_odd x) (heven : ∀ x, σ_even (-x) = σ_even x)
    (hc_dom : ∀ j : Fin m, 0 < c j + d j ∧ 0 < c j - d j) :
    let cosSq : ℝ := (vecDot h_p h_m) ^ 2 / (vecSqNorm h_p * vecSqNorm h_m)
    let σ : ℝ → ℝ := fun x => σ_odd x + σ_even x
    -- (1) Activation-independent two-class Gram permeability ceiling & functional tension floor
    (interfacePermeability h_p p ≤ 1 - cosSq ∧
      cosSq / (1 - cosSq) ≤ interfaceTanSq h_p p) ∧
    -- (2) General parity-jet identity on antipodal inputs (+d, -d)
    ((∀ j : Fin m, (σ (d j) + σ (-d j)) / 2 = σ_even (d j)) ∧
      (∀ j : Fin m, (σ (d j) - σ (-d j)) / 2 = σ_odd (d j)) ∧
      vecDot (fun j => σ (d j)) (fun j => σ (-d j)) =
        vecSqNorm (fun j => σ_even (d j)) - vecSqNorm (fun j => σ_odd (d j))) ∧
    -- (3) ReLU even-jet rectification vs tanh odd-jet preservation & saturation
    ((∀ j : Fin m, (max (d j) 0 + max (-d j) 0) / 2 = |d j| / 2) ∧
      vecSqNorm (fun j => |d j| / 2) = vecSqNorm d / 4 ∧
      vecDot (fun j => max (d j) 0) (fun j => max (-d j) 0) = 0 ∧
      (∀ j : Fin m, (Real.tanh (d j) + Real.tanh (-d j)) / 2 = 0) ∧
      vecDot (fun j => Real.tanh (d j)) (fun j => Real.tanh (-d j)) =
        -vecSqNorm (fun j => Real.tanh (d j)) ∧
      0 < vecDot (fun j => Real.tanh (c j + d j)) (fun j => Real.tanh (c j - d j))) := by
  intro cosSq σ
  -- (1) Two-class Gram permeability ceiling
  set α : ℝ := vecDot h_p h_m / vecSqNorm h_m
  set e_perp : Fin m → ℝ := fun j => h_p j - α * h_m j
  have hα_pos : 0 < α := div_pos hcorr hhm
  have he_norm : vecSqNorm e_perp = vecSqNorm h_p - (vecDot h_p h_m) ^ 2 / vecSqNorm h_m := by
    have hsplit := (interface_mean_variance_split h_m h_p hhm).1
    have he_eq : vecSqNorm e_perp = interfaceDispersion h_m h_p := by
      unfold interfaceDispersion
      have hcomm : vecDot h_m h_p = vecDot h_p h_m := vecDot_comm h_m h_p
      dsimp [e_perp, α]
      rw [hcomm]
    rw [vecDot_comm h_m h_p] at hsplit
    rw [he_eq]
    linarith
  have hdot_split : vecDot p h_p = vecDot p e_perp + α * vecDot p h_m := by
    unfold vecDot
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp [e_perp]; ring
  have hdot_le : vecDot p h_p ≤ vecDot p e_perp := by
    have hneg_term : α * vecDot p h_m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_pos.le hneg_m
    linarith
  have hdot_sq_le : (vecDot h_p p) ^ 2 ≤ vecSqNorm p * vecSqNorm e_perp := by
    rw [vecDot_comm h_p p]
    have h1 : (vecDot p h_p) ^ 2 ≤ (vecDot p e_perp) ^ 2 := by nlinarith
    have hcs : (vecDot p e_perp) ^ 2 ≤ vecSqNorm p * vecSqNorm e_perp := by
      have hnn := interfaceAreaSq_nonneg p e_perp
      unfold interfaceAreaSq at hnn
      linarith
    exact le_trans h1 hcs
  have hperm_ub : interfacePermeability h_p p ≤ 1 - cosSq := by
    unfold interfacePermeability
    have hden : 0 < vecSqNorm h_p * vecSqNorm p := mul_pos hhp hp
    have hrhs : vecSqNorm p * vecSqNorm e_perp / (vecSqNorm h_p * vecSqNorm p) = 1 - cosSq := by
      rw [he_norm]
      dsimp [cosSq]
      field_simp [hhp.ne', hhm.ne', hp.ne']
    rw [← hrhs]
    exact div_le_div_of_nonneg_right hdot_sq_le hden.le
  have htan_lb : cosSq / (1 - cosSq) ≤ interfaceTanSq h_p p := by
    have h1mc_pos : 0 < 1 - cosSq := by linarith
    have hF_ne : vecDot h_p p ≠ 0 := by rw [vecDot_comm]; exact hpos_p.ne'
    have hF2_pos : 0 < (vecDot h_p p) ^ 2 := sq_pos_of_ne_zero hF_ne
    have hperm_pos : 0 < interfacePermeability h_p p :=
      div_pos hF2_pos (mul_pos hhp hp)
    have htau_eq : interfacePermeability h_p p * (1 + interfaceTanSq h_p p) = 1 := by
      unfold interfacePermeability interfaceTanSq interfaceAreaSq
      field_simp [hhp.ne', hp.ne', hF_ne]
      ring
    have h1_le : 1 / (1 - cosSq) ≤ 1 + interfaceTanSq h_p p := by
      rw [div_le_iff₀ h1mc_pos]
      have hmul : interfacePermeability h_p p * (1 + interfaceTanSq h_p p) ≤
          (1 - cosSq) * (1 + interfaceTanSq h_p p) := by
        have h1pt_nn : 0 ≤ 1 + interfaceTanSq h_p p := by
          unfold interfaceTanSq
          exact add_nonneg zero_le_one (div_nonneg (interfaceAreaSq_nonneg h_p p) hF2_pos.le)
        exact mul_le_mul_of_nonneg_right hperm_ub h1pt_nn
      linarith
    have hrewrite : 1 / (1 - cosSq) - 1 = cosSq / (1 - cosSq) := by
      field_simp [h1mc_pos.ne']
      ring
    linarith
  -- (2) General parity-jet identity
  have hcm : ∀ j : Fin m, (σ (d j) + σ (-d j)) / 2 = σ_even (d j) := fun j => by
    dsimp [σ]; rw [hodd, heven]; ring
  have hct : ∀ j : Fin m, (σ (d j) - σ (-d j)) / 2 = σ_odd (d j) := fun j => by
    dsimp [σ]; rw [hodd, heven]; ring
  have hdot_par : vecDot (fun j => σ (d j)) (fun j => σ (-d j)) =
      vecSqNorm (fun j => σ_even (d j)) - vecSqNorm (fun j => σ_odd (d j)) := by
    unfold vecDot vecSqNorm
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [σ]; rw [hodd, heven]; ring
  -- (3) ReLU even-jet rectification vs tanh odd-jet preservation & saturation
  have hrelu_cm : ∀ j : Fin m, (max (d j) 0 + max (-d j) 0) / 2 = |d j| / 2 := fun j => by
    rcases le_or_gt 0 (d j) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h.le, max_eq_left (by linarith), abs_of_neg h]; ring
  have hrelu_en : vecSqNorm (fun j => |d j| / 2) = vecSqNorm d / 4 := by
    unfold vecSqNorm
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow, sq_abs]; norm_num
  have hrelu_orth : vecDot (fun j => max (d j) 0) (fun j => max (-d j) 0) = 0 := by
    unfold vecDot
    refine Finset.sum_eq_zero fun j _ => ?_
    dsimp only
    rcases le_or_gt 0 (d j) with h | h
    · rw [max_eq_right (by linarith : -d j ≤ 0), mul_zero]
    · rw [max_eq_right h.le, zero_mul]
  have htanh_cm : ∀ j : Fin m, (Real.tanh (d j) + Real.tanh (-d j)) / 2 = 0 := fun j => by
    rw [Real.tanh_neg]; ring
  have htanh_anti : vecDot (fun j => Real.tanh (d j)) (fun j => Real.tanh (-d j)) =
      -vecSqNorm (fun j => Real.tanh (d j)) := by
    unfold vecDot vecSqNorm
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [Real.tanh_neg]; ring
  have htanh_sat : 0 < vecDot (fun j => Real.tanh (c j + d j)) (fun j => Real.tanh (c j - d j)) := by
    have htanh_pos : ∀ x : ℝ, 0 < x → 0 < Real.tanh x := by
      intro x hx
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
      have h2 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact div_pos (by linarith) (Real.cosh_pos x)
    unfold vecDot
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    refine Finset.sum_pos (fun j _ => ?_) hne
    dsimp only
    exact mul_pos (htanh_pos _ (hc_dom j).1) (htanh_pos _ (hc_dom j).2)
  exact ⟨⟨hperm_ub, htan_lb⟩, ⟨hcm, hct, hdot_par⟩,
    ⟨hrelu_cm, hrelu_en, hrelu_orth, htanh_cm, htanh_anti, htanh_sat⟩⟩

/-! ## 3. Theorem 15.15 — Exact 3-Term Gram Regression Split, Shared-Gate Floor & E_⊥ Dilution -/

/-- **Theorem 15.15 (Exact 3-Term Gram Regression Split, Shared-Gate `cot²(α/2)` Floor, `E_⊥` Dilution & Conditional Depth Scaling)**:
1. `tan² θ = cos_α² / sinSq + lam * (lam + 2 cos_α) / sinSq + E_perp` with `0 ≤ E_perp`.
2. At `lam = 1` (shared upper gates), the in-plane part equals `(1 + cos_α) / (1 - cos_α) = cot²(α/2)`.
3. Any in-plane draw `a • h_p + b • h_m` preserves `p_perp` and dilutes `E_perp⁺ = E_perp * F² / (F⁺)²`.
4. Conditional on the isotropic-Gaussian arc-cosine angle premise `hangle_depth : 1 - cos_α ≤ 9 π² / (2 V_shift²)`,
   `V_shift² / (9 π²) ≤ 1 / sinSq`. -/
theorem two_class_gram_three_term_split_and_dilution
    {m : ℕ} (h_p h_m p : Fin m → ℝ)
    (hhp : 0 < vecSqNorm h_p) (hhm : 0 < vecSqNorm h_m)
    (hnoncol : 0 < interfaceAreaSq h_p h_m)
    (hF : vecDot h_p p ≠ 0)
    {a_draw b_draw V_shift : ℝ}
    (hF_plus : vecDot h_p (fun j => p j + a_draw * h_p j + b_draw * h_m j) ≠ 0)
    (hV_pos : 0 < V_shift)
    (hangle_depth : 1 - vecDot h_p h_m / (Real.sqrt (vecSqNorm h_p) * Real.sqrt (vecSqNorm h_m)) ≤
      9 * Real.pi ^ 2 / (2 * V_shift ^ 2)) :
    let u : Fin m → ℝ := fun j => h_m j - (vecDot h_p h_m / vecSqNorm h_p) * h_p j
    let p_perp : Fin m → ℝ := fun j =>
      p j - (vecDot h_p p / vecSqNorm h_p) * h_p j - (vecDot u p / vecSqNorm u) * u j
    let p_plus : Fin m → ℝ := fun j => p j + a_draw * h_p j + b_draw * h_m j
    let p_plus_perp : Fin m → ℝ := fun j =>
      p_plus j - (vecDot h_p p_plus / vecSqNorm h_p) * h_p j - (vecDot u p_plus / vecSqNorm u) * u j
    let cos_α : ℝ := vecDot h_p h_m / (Real.sqrt (vecSqNorm h_p) * Real.sqrt (vecSqNorm h_m))
    let sinSq : ℝ := 1 - cos_α ^ 2
    let lam : ℝ := -vecDot p h_m * Real.sqrt (vecSqNorm h_p) / (vecDot h_p p * Real.sqrt (vecSqNorm h_m))
    let E_perp : ℝ := vecSqNorm h_p * vecSqNorm p_perp / (vecDot h_p p) ^ 2
    let E_perp_plus : ℝ := vecSqNorm h_p * vecSqNorm p_plus_perp / (vecDot h_p p_plus) ^ 2
    -- (1) Exact 3-term orthogonal split & nonnegativity of E_⊥
    (interfaceTanSq h_p p =
        cos_α ^ 2 / sinSq + lam * (lam + 2 * cos_α) / sinSq + E_perp ∧
      0 ≤ E_perp) ∧
    -- (2) Symmetric shared-gate floor cot²(α/2) = (1 + cos_α) / (1 - cos_α)
    (cos_α ^ 2 / sinSq + 1 * (1 + 2 * cos_α) / sinSq = (1 + cos_α) / (1 - cos_α)) ∧
    -- (3) Exact invariance of p_⊥ and dilution of E_⊥ under in-plane draws
    ((∀ j : Fin m, p_plus_perp j = p_perp j) ∧
      E_perp_plus = E_perp * ((vecDot h_p p) ^ 2 / (vecDot h_p p_plus) ^ 2)) ∧
    -- (4) Depth-V floor growth csc² α_V ≥ (V + V₀)² / (9 π²)
    (V_shift ^ 2 / (9 * Real.pi ^ 2) ≤ 1 / sinSq) := by
  intro u p_perp p_plus p_plus_perp cos_α sinSq lam E_perp E_perp_plus
  have hsqp_pos : 0 < Real.sqrt (vecSqNorm h_p) := Real.sqrt_pos.mpr hhp
  have hsqm_pos : 0 < Real.sqrt (vecSqNorm h_m) := Real.sqrt_pos.mpr hhm
  have hsqp2 : Real.sqrt (vecSqNorm h_p) ^ 2 = vecSqNorm h_p := Real.sq_sqrt hhp.le
  have hsqm2 : Real.sqrt (vecSqNorm h_m) ^ 2 = vecSqNorm h_m := Real.sq_sqrt hhm.le
  have hhu : vecDot h_p u = 0 := by
    unfold vecDot
    rw [Finset.sum_congr rfl fun j _ => show h_p j * u j =
        h_p j * h_m j - (vecDot h_p h_m / vecSqNorm h_p) * (h_p j) ^ 2 by dsimp [u]; ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    change vecDot h_p h_m - (vecDot h_p h_m / vecSqNorm h_p) * vecSqNorm h_p = 0
    field_simp [hhp.ne']; ring
  have hu_norm : vecSqNorm u = interfaceAreaSq h_p h_m / vecSqNorm h_p := by
    have hmv := (interface_mean_variance_split h_p h_m hhp).2
    change interfaceDispersion h_p h_m = _; rw [eq_div_iff hhp.ne', mul_comm]; exact hmv.symm
  have hu_pos : 0 < vecSqNorm u := by rw [hu_norm]; exact div_pos hnoncol hhp
  have hsinSq_eq : sinSq = interfaceAreaSq h_p h_m / (vecSqNorm h_p * vecSqNorm h_m) := by
    dsimp [sinSq, cos_α]; unfold interfaceAreaSq; rw [div_pow, mul_pow, hsqp2, hsqm2]; field_simp [hhp.ne', hhm.ne']
  have hsinSq_pos : 0 < sinSq := by rw [hsinSq_eq]; exact div_pos hnoncol (mul_pos hhp hhm)
  have hp_orth_h : vecDot h_p p_perp = 0 := by
    unfold vecDot
    rw [Finset.sum_congr rfl fun j _ => show h_p j * p_perp j =
        h_p j * p j - (vecDot h_p p / vecSqNorm h_p) * (h_p j) ^ 2 -
        (vecDot u p / vecSqNorm u) * (h_p j * u j) by dsimp [p_perp]; ring,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change vecDot h_p p - (vecDot h_p p / vecSqNorm h_p) * vecSqNorm h_p -
      (vecDot u p / vecSqNorm u) * vecDot h_p u = 0
    rw [hhu, mul_zero, sub_zero]; field_simp [hhp.ne']; ring
  have hp_orth_u : vecDot u p_perp = 0 := by
    unfold vecDot
    rw [Finset.sum_congr rfl fun j _ => show u j * p_perp j =
        u j * p j - (vecDot h_p p / vecSqNorm h_p) * (h_p j * u j) -
        (vecDot u p / vecSqNorm u) * (u j) ^ 2 by dsimp [p_perp]; ring,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change vecDot u p - (vecDot h_p p / vecSqNorm h_p) * vecDot h_p u -
      (vecDot u p / vecSqNorm u) * vecSqNorm u = 0
    rw [hhu, mul_zero, sub_zero]; field_simp [hu_pos.ne']; ring
  have hp_sq_split : vecSqNorm p =
      (vecDot h_p p) ^ 2 / vecSqNorm h_p + (vecDot u p) ^ 2 / vecSqNorm u + vecSqNorm p_perp := by
    have hrec : ∀ j : Fin m, p j =
        ((vecDot h_p p / vecSqNorm h_p) * h_p j + (vecDot u p / vecSqNorm u) * u j) + p_perp j :=
      fun j => by dsimp [p_perp]; ring
    have hpeq : vecSqNorm p = vecSqNorm (fun j =>
        ((vecDot h_p p / vecSqNorm h_p) * h_p j + (vecDot u p / vecSqNorm u) * u j) + p_perp j) :=
      Finset.sum_congr rfl fun j _ => by rw [hrec j]
    have horth1 : vecDot (fun j => (vecDot h_p p / vecSqNorm h_p) * h_p j +
        (vecDot u p / vecSqNorm u) * u j) p_perp = 0 := by
      rw [vecDot_add_left, vecDot_smul_left, vecDot_smul_left, hp_orth_h, hp_orth_u]; ring
    have horth2 : vecDot (fun j => (vecDot h_p p / vecSqNorm h_p) * h_p j)
        (fun j => (vecDot u p / vecSqNorm u) * u j) = 0 := by
      rw [vecDot_smul_left, vecDot_smul_right, hhu]; ring
    rw [hpeq, vecSqNorm_add_of_orth horth1, vecSqNorm_add_of_orth horth2,
      vecSqNorm_smul, vecSqNorm_smul]
    field_simp [hhp.ne', hu_pos.ne']
  have hup_eq : vecDot u p =
      -vecDot h_p p * (lam + cos_α) * (Real.sqrt (vecSqNorm h_m) / Real.sqrt (vecSqNorm h_p)) := by
    have hup1 : vecDot u p = vecDot h_m p - (vecDot h_p h_m / vecSqNorm h_p) * vecDot h_p p := by
      unfold vecDot
      have hpt : ∀ j : Fin m, u j * p j =
          h_m j * p j - (vecDot h_p h_m / vecSqNorm h_p) * (h_p j * p j) := fun j => by
        dsimp [u]; ring
      rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hup1, vecDot_comm h_m p]
    dsimp [lam, cos_α]
    field_simp [hF, hhp.ne', hsqp_pos.ne', hsqm_pos.ne']
    rw [hsqp2]
    ring
  -- (1) Exact 3-term split
  have hsplit3 : interfaceTanSq h_p p =
      cos_α ^ 2 / sinSq + lam * (lam + 2 * cos_α) / sinSq + E_perp := by
    unfold interfaceTanSq interfaceAreaSq
    rw [hp_sq_split, hup_eq, hu_norm]
    have hnum : vecSqNorm h_p * ((vecDot h_p p) ^ 2 / vecSqNorm h_p +
        (-vecDot h_p p * (lam + cos_α) * (Real.sqrt (vecSqNorm h_m) / Real.sqrt (vecSqNorm h_p))) ^ 2 /
          (interfaceAreaSq h_p h_m / vecSqNorm h_p) + vecSqNorm p_perp) - (vecDot h_p p) ^ 2 =
        (vecDot h_p p) ^ 2 * (lam + cos_α) ^ 2 * (vecSqNorm h_p * vecSqNorm h_m) / interfaceAreaSq h_p h_m +
        vecSqNorm h_p * vecSqNorm p_perp := by
      have hsq : (-vecDot h_p p * (lam + cos_α) * (Real.sqrt (vecSqNorm h_m) / Real.sqrt (vecSqNorm h_p))) ^ 2 =
          (vecDot h_p p) ^ 2 * (lam + cos_α) ^ 2 * (vecSqNorm h_m / vecSqNorm h_p) := by
        rw [mul_pow, div_pow, hsqm2, hsqp2]; ring
      rw [hsq]
      field_simp [hhp.ne', hnoncol.ne']
      ring
    rw [hnum, add_div, hsinSq_eq]
    dsimp [E_perp]
    field_simp [hF, hhp.ne', hhm.ne', hnoncol.ne']
    ring
  have hEperp_nn : 0 ≤ E_perp :=
    div_nonneg (mul_nonneg hhp.le (vecSqNorm_nonneg p_perp)) (sq_nonneg _)
  -- (2) Shared-gate cot²(α/2)
  have hcot_half : cos_α ^ 2 / sinSq + 1 * (1 + 2 * cos_α) / sinSq = (1 + cos_α) / (1 - cos_α) := by
    have h1mc : 1 - cos_α ≠ 0 := fun h0 => by
      have : sinSq = 0 := by dsimp [sinSq]; rw [show cos_α = 1 by linarith]; ring
      linarith
    have h1pc : 1 + cos_α ≠ 0 := fun h0 => by
      have : sinSq = 0 := by dsimp [sinSq]; rw [show cos_α = -1 by linarith]; ring
      linarith
    have hfac : sinSq = (1 - cos_α) * (1 + cos_α) := by dsimp [sinSq]; ring
    rw [hfac]; field_simp [h1mc, h1pc]; ring
  -- (3) In-plane draw invariance of p_perp and exact E_perp dilution
  have hinv_perp : ∀ j : Fin m, p_plus_perp j = p_perp j := by
    have hdh : vecDot h_p p_plus =
        vecDot h_p p + a_draw * vecSqNorm h_p + b_draw * vecDot h_p h_m := by
      unfold vecDot vecSqNorm
      rw [Finset.sum_congr rfl fun j _ => show h_p j * p_plus j =
          h_p j * p j + a_draw * (h_p j) ^ 2 + b_draw * (h_p j * h_m j) by dsimp [p_plus]; ring,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hdu : vecDot u p_plus = vecDot u p + b_draw * vecSqNorm u := by
      have hdu1 : vecDot u h_m = vecSqNorm u := by
        unfold vecDot vecSqNorm
        rw [Finset.sum_congr rfl fun j _ => show u j * h_m j =
            (u j) ^ 2 + (vecDot h_p h_m / vecSqNorm h_p) * (h_p j * u j) by dsimp [u]; ring,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        change vecSqNorm u + (vecDot h_p h_m / vecSqNorm h_p) * vecDot h_p u = vecSqNorm u
        rw [hhu, mul_zero, add_zero]
      unfold vecDot
      rw [Finset.sum_congr rfl fun j _ => show u j * p_plus j =
          u j * p j + a_draw * (h_p j * u j) + b_draw * (u j * h_m j) by dsimp [p_plus]; ring,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change vecDot u p + a_draw * vecDot h_p u + b_draw * vecDot u h_m = vecDot u p + b_draw * vecSqNorm u
      rw [hhu, mul_zero, add_zero, hdu1]
    intro j; dsimp [p_plus_perp, p_perp]; rw [hdh, hdu]
    rw [show p_plus j = p j + a_draw * h_p j + b_draw * (u j + (vecDot h_p h_m / vecSqNorm h_p) * h_p j) by
      dsimp [p_plus, u]; ring]
    field_simp [hhp.ne', hu_pos.ne']; ring
  have hEperp_dil : E_perp_plus = E_perp * ((vecDot h_p p) ^ 2 / (vecDot h_p p_plus) ^ 2) := by
    have hsq_eq : vecSqNorm p_plus_perp = vecSqNorm p_perp :=
      Finset.sum_congr rfl fun j _ => by rw [hinv_perp j]
    dsimp [E_perp_plus, E_perp]
    rw [hsq_eq]
    have hF2 : (vecDot h_p p) ^ 2 ≠ 0 := pow_ne_zero 2 hF
    have hFp2 : (vecDot h_p p_plus) ^ 2 ≠ 0 := pow_ne_zero 2 hF_plus
    field_simp [hF2, hFp2]
  -- (4) Depth-V floor growth
  have hdepth_lb : V_shift ^ 2 / (9 * Real.pi ^ 2) ≤ 1 / sinSq := by
    have hcos_le1 : cos_α ≤ 1 := by
      have : cos_α ^ 2 < 1 := by dsimp [sinSq] at hsinSq_pos; linarith
      nlinarith
    have hsin_le : sinSq ≤ 2 * (1 - cos_α) := by
      dsimp [sinSq]; nlinarith
    have hsin_ub : sinSq ≤ 9 * Real.pi ^ 2 / V_shift ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hangle_depth (by norm_num : (0 : ℝ) ≤ 2)
      have hsimp : 2 * (9 * Real.pi ^ 2 / (2 * V_shift ^ 2)) = 9 * Real.pi ^ 2 / V_shift ^ 2 := by
        field_simp [hV_pos.ne']
      linarith
    have hpi2 : 0 < 9 * Real.pi ^ 2 := by positivity
    rw [div_le_div_iff₀ hpi2 hsinSq_pos, one_mul]
    have h1 := mul_le_mul_of_nonneg_left hsin_ub (sq_nonneg V_shift)
    have h2 : V_shift ^ 2 * (9 * Real.pi ^ 2 / V_shift ^ 2) = 9 * Real.pi ^ 2 := by
      field_simp [hV_pos.ne']
    linarith
  exact ⟨⟨hsplit3, hEperp_nn⟩, hcot_half, ⟨hinv_perp, hEperp_dil⟩, hdepth_lb⟩

end
end
end Paper.Chapters.AppA_SupportingLemmas.MarginLockStepGramParity
