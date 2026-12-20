module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
public import Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure

/-!
# JetWaveletClosure.Core: Valley Means & Gate-Mismatch RR Ratio
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.Core.TrunkDispersionRatio
open Paper.Library.Common.LinearAlgebra

open scoped BigOperators
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure

noncomputable section
set_option autoImplicit false

/-- Valley scalar average `(1 / k) ∑ i, q i`. -/
def valleyScalarMean {k : ℕ} (q : Fin k → ℝ) : ℝ := (1 / (k : ℝ)) * ∑ i : Fin k, q i

/-- Valley trunk feature/slope vector average `(1 / k) ∑ i, τ i`. -/
def valleyVecMean {k d : ℕ} (τ : Fin k → (Fin d → ℝ)) : Fin d → ℝ :=
  fun j => (1 / (k : ℝ)) * ∑ i : Fin k, τ i j

/-- Net coherent parameter displacement across `T` finite-step updates. -/
def rrNetDisp {T k d : ℕ} (η : ℝ) (g : Fin k → (Fin d → ℝ))
    (idx : Fin T → Fin k) (r : Fin T → (Fin d → ℝ)) : Fin d → ℝ :=
  ∑ t : Fin T, (-η) • (g (idx t) + r t)

/-- Cumulative step path length `∑ t, η ‖g(idx t) + r t‖₂` across `T` finite-step updates. -/
def rrPathLen {T k d : ℕ} (η : ℝ) (g : Fin k → (Fin d → ℝ))
    (idx : Fin T → Fin k) (r : Fin T → (Fin d → ℝ)) : ℝ :=
  ∑ t : Fin T, η * vecNorm (g (idx t) + r t)

/-- **Lemma 2A (limit-purged Per-Sample Trunk Gradient Mismatch Bound)**:
Within-valley `(M2)` jet-wavelet trunk dispersion `‖τ i - τ_bar‖₂ ≤ η_gate ‖τ_bar‖₂` and margin
spread `q_min ≤ q i ≤ exp Δ * q_min` bound per-sample trunk gradient deviation by
`(exp Δ * (1 + η_gate) - 1) * vecNorm g_bar`. -/
lemma per_sample_trunk_gradient_mismatch_bound {k d : ℕ} (hk : 0 < k)
    (q : Fin k → ℝ) (τ : Fin k → (Fin d → ℝ))
    {q_min Δ η_gate : ℝ} (hq_min : 0 < q_min) (hΔ : 0 ≤ Δ) (hη_gate : 0 ≤ η_gate)
    (hq : ∀ i : Fin k, q_min ≤ q i ∧ q i ≤ Real.exp Δ * q_min)
    (hτ : ∀ i : Fin k, vecNorm (τ i - valleyVecMean τ) ≤ η_gate * vecNorm (valleyVecMean τ)) :
    let q_bar := valleyScalarMean q
    let τ_bar := valleyVecMean τ
    let g : Fin k → (Fin d → ℝ) := fun i => q i • τ i
    let g_bar : Fin d → ℝ := q_bar • τ_bar
    q_min ≤ q_bar ∧
    (∀ i : Fin k, |q i - q_bar| ≤ (Real.exp Δ - 1) * q_bar) ∧
    (∀ i : Fin k, 0 < q i ∧ q i ≤ Real.exp Δ * q_bar) ∧
    (∀ i : Fin k, vecNorm (g i - g_bar) ≤ (Real.exp Δ * (1 + η_gate) - 1) * vecNorm g_bar) := by
  have _ := hη_gate
  intro q_bar τ_bar g g_bar
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hq_bar_lo : q_min ≤ q_bar := by
    dsimp [q_bar, valleyScalarMean]; rw [one_div]
    refine (le_inv_mul_iff₀ hk_pos).mpr ?_
    calc (k : ℝ) * q_min = ∑ _i : Fin k, q_min := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin k, q i := Finset.sum_le_sum fun i _ => (hq i).1
  have hq_bar_hi : q_bar ≤ Real.exp Δ * q_min := by
    dsimp [q_bar, valleyScalarMean]; rw [one_div]
    refine (inv_mul_le_iff₀ hk_pos).mpr ?_
    calc ∑ i : Fin k, q i ≤ ∑ _i : Fin k, (Real.exp Δ * q_min) := Finset.sum_le_sum fun i _ => (hq i).2
      _ = (k : ℝ) * (Real.exp Δ * q_min) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp Δ := Real.one_le_exp hΔ
  have hqi_bounds : ∀ i : Fin k, 0 < q i ∧ q i ≤ Real.exp Δ * q_bar := fun i =>
    ⟨lt_of_lt_of_le hq_min (hq i).1,
      ((hq i).2).trans (mul_le_mul_of_nonneg_left hq_bar_lo (Real.exp_pos Δ).le)⟩
  have hqi_abs : ∀ i : Fin k, |q i - q_bar| ≤ (Real.exp Δ - 1) * q_bar := fun i => by
    rw [abs_sub_le_iff]
    refine ⟨by linarith [(hqi_bounds i).2], ?_⟩
    have h1 : q_bar - q i ≤ (Real.exp Δ - 1) * q_min := by linarith [(hq i).1, hq_bar_hi]
    exact h1.trans (mul_le_mul_of_nonneg_left hq_bar_lo (by linarith))
  have hgbar_norm : vecNorm g_bar = q_bar * vecNorm τ_bar := by
    dsimp [g_bar]; rw [vecNorm_smul, abs_of_pos (lt_of_lt_of_le hq_min hq_bar_lo)]
  refine ⟨hq_bar_lo, hqi_abs, hqi_bounds, fun i => ?_⟩
  have hdecomp : g i - g_bar = q i • (τ i - τ_bar) + (q i - q_bar) • τ_bar := by
    ext j; simp only [g, g_bar, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hdecomp]
  have htri := vecNorm_add_le (q i • (τ i - τ_bar)) ((q i - q_bar) • τ_bar)
  rw [vecNorm_smul, vecNorm_smul, abs_of_pos (hqi_bounds i).1] at htri
  have ht1 : q i * vecNorm (τ i - τ_bar) ≤ (Real.exp Δ * q_bar) * (η_gate * vecNorm τ_bar) :=
    mul_le_mul (hqi_bounds i).2 (hτ i) (vecNorm_nonneg _)
      (mul_nonneg (Real.exp_pos Δ).le (lt_of_lt_of_le hq_min hq_bar_lo).le)
  have ht2 : |q i - q_bar| * vecNorm τ_bar ≤ ((Real.exp Δ - 1) * q_bar) * vecNorm τ_bar :=
    mul_le_mul_of_nonneg_right (hqi_abs i) (vecNorm_nonneg _)
  rw [hgbar_norm]; nlinarith

/-- **Theorem 2B (limit-purged Multilayer Random-Reshuffling Trunk Ratio Law under Trunk Dispersion)**. -/
theorem multilayer_rr_ratio_under_gate_mismatch {T k d : ℕ}
    (hk : 0 < k) (hT : 0 < T) (q : Fin k → ℝ) (τ : Fin k → (Fin d → ℝ))
    (idx : Fin T → Fin k) (r : Fin T → (Fin d → ℝ))
    {η q_min Δ η_gate ε_drift : ℝ}
    (hη : 0 < η) (hq_min : 0 < q_min) (hΔ : 0 ≤ Δ)
    (hη_gate : 0 ≤ η_gate) (hε_drift : 0 ≤ ε_drift)
    (hq : ∀ i : Fin k, q_min ≤ q i ∧ q i ≤ Real.exp Δ * q_min)
    (hτ_pos : 0 < vecNorm (valleyVecMean τ))
    (hτ : ∀ i : Fin k, vecNorm (τ i - valleyVecMean τ) ≤ η_gate * vecNorm (valleyVecMean τ))
    (hr : ∀ t : Fin T, vecNorm (r t) ≤ ε_drift * vecNorm (valleyScalarMean q • valleyVecMean τ))
    (hbudget : Real.exp Δ * (1 + η_gate) + ε_drift < 2) :
    let q_bar := valleyScalarMean q
    let τ_bar := valleyVecMean τ
    let g : Fin k → (Fin d → ℝ) := fun i => q i • τ i
    let g_bar : Fin d → ℝ := q_bar • τ_bar
    let netDisp := rrNetDisp η g idx r
    let pathLen := rrPathLen η g idx r
    (T : ℝ) * η * (2 - Real.exp Δ * (1 + η_gate) - ε_drift) * vecNorm g_bar ≤
        vecNorm netDisp ∧
    (0 < pathLen ∧
      pathLen ≤ (T : ℝ) * η * (Real.exp Δ * (1 + η_gate) + ε_drift) * vecNorm g_bar) ∧
    (2 - Real.exp Δ * (1 + η_gate) - ε_drift) /
        (Real.exp Δ * (1 + η_gate) + ε_drift) ≤
      vecNorm netDisp / pathLen := by
  intro q_bar τ_bar g g_bar netDisp pathLen
  obtain ⟨hq_bar_lo, _, _, hg_err⟩ :=
    per_sample_trunk_gradient_mismatch_bound hk q τ hq_min hΔ hη_gate hq hτ
  have hgbar_pos : 0 < vecNorm g_bar := by
    dsimp [g_bar]; rw [vecNorm_smul, abs_of_pos (lt_of_lt_of_le hq_min hq_bar_lo)]
    exact mul_pos (lt_of_lt_of_le hq_min hq_bar_lo) hτ_pos
  set δ : Fin T → (Fin d → ℝ) := fun t => (g (idx t) - g_bar) + r t
  set ρ : ℝ := Real.exp Δ * (1 + η_gate) - 1 + ε_drift
  have hδ_ub : ∀ t : Fin T, vecNorm (δ t) ≤ ρ * vecNorm g_bar := fun t => by
    have htri := vecNorm_add_le (g (idx t) - g_bar) (r t)
    have h1 := hg_err (idx t); have h2 := hr t
    dsimp [ρ, g_bar, q_bar, τ_bar] at h1 h2 ⊢; linarith
  have hsplit : ∀ t : Fin T, g (idx t) + r t = g_bar + δ t := fun t => by ext j; simp [δ]; ring
  have hstep_ub : ∀ t : Fin T,
      vecNorm (g (idx t) + r t) ≤ (Real.exp Δ * (1 + η_gate) + ε_drift) * vecNorm g_bar := fun t => by
    rw [hsplit t]; have htri := vecNorm_add_le g_bar (δ t); have hd := hδ_ub t
    dsimp [ρ] at hd; linarith
  have hstep_lb : ∀ t : Fin T,
      (2 - Real.exp Δ * (1 + η_gate) - ε_drift) * vecNorm g_bar ≤ vecNorm (g (idx t) + r t) := fun t => by
    have hrev : vecNorm g_bar ≤ vecNorm (g (idx t) + r t) + vecNorm (δ t) := by
      simpa [← show g_bar = (g (idx t) + r t) - δ t by rw [hsplit t, add_sub_cancel_right]] using
        vecNorm_sub_le (g (idx t) + r t) (δ t)
    have hd := hδ_ub t; dsimp [ρ] at hd; linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hnum_pos : 0 < 2 - Real.exp Δ * (1 + η_gate) - ε_drift := by linarith
  have hden_pos : 0 < Real.exp Δ * (1 + η_gate) + ε_drift := by nlinarith [Real.one_le_exp hΔ]
  set A : Fin d → ℝ := ∑ _t : Fin T, (-η) • g_bar
  set B : Fin d → ℝ := ∑ t : Fin T, (-η) • δ t
  have hnet_eq : netDisp = A + B := by
    ext j
    simp only [netDisp, rrNetDisp, A, B, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hs := congr_fun (hsplit t) j; simp only [Pi.add_apply] at hs; rw [hs]; ring
  have hA_norm : vecNorm A = (T : ℝ) * η * vecNorm g_bar := by
    have hA_eq : A = (-(T : ℝ) * η) • g_bar := by ext j; simp [A, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hA_eq, vecNorm_smul, show -(T : ℝ) * η = -((T : ℝ) * η) by ring, abs_neg,
      abs_of_pos (mul_pos hT_pos hη)]
  have hB_norm : vecNorm B ≤ (T : ℝ) * η * ρ * vecNorm g_bar := by
    refine (vecNorm_sum_le Finset.univ (fun t : Fin T => (-η) • δ t)).trans ?_
    calc ∑ t : Fin T, vecNorm ((-η) • δ t)
        ≤ ∑ _t : Fin T, (η * (ρ * vecNorm g_bar)) := Finset.sum_le_sum fun t _ => by
            rw [vecNorm_smul, abs_neg, abs_of_pos hη]; exact mul_le_mul_of_nonneg_left (hδ_ub t) hη.le
      _ = (T : ℝ) * η * ρ * vecNorm g_bar := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hnet_lb :
      (T : ℝ) * η * (2 - Real.exp Δ * (1 + η_gate) - ε_drift) * vecNorm g_bar ≤ vecNorm netDisp := by
    have hrev : vecNorm A ≤ vecNorm netDisp + vecNorm B := by
      simpa [← show A = netDisp - B by rw [hnet_eq, add_sub_cancel_right]] using vecNorm_sub_le netDisp B
    rw [hA_norm] at hrev; dsimp [ρ] at hB_norm; linarith
  have hpath_pos : 0 < pathLen := by
    let t0 : Fin T := ⟨0, hT⟩
    dsimp [pathLen, rrPathLen]
    exact lt_of_lt_of_le (mul_pos hη (lt_of_lt_of_le (mul_pos hnum_pos hgbar_pos) (hstep_lb t0)))
      (Finset.single_le_sum (f := fun t : Fin T => η * vecNorm (g (idx t) + r t))
        (fun _ _ => mul_nonneg hη.le (vecNorm_nonneg _)) (Finset.mem_univ t0))
  have hpath_ub :
      pathLen ≤ (T : ℝ) * η * (Real.exp Δ * (1 + η_gate) + ε_drift) * vecNorm g_bar := by
    dsimp [pathLen, rrPathLen]
    calc ∑ t : Fin T, η * vecNorm (g (idx t) + r t)
        ≤ ∑ _t : Fin T, (η * ((Real.exp Δ * (1 + η_gate) + ε_drift) * vecNorm g_bar)) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hstep_ub t) hη.le
      _ = (T : ℝ) * η * (Real.exp Δ * (1 + η_gate) + ε_drift) * vecNorm g_bar := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  refine ⟨hnet_lb, ⟨hpath_pos, hpath_ub⟩, ?_⟩
  rw [div_le_div_iff₀ hden_pos hpath_pos]
  linarith [mul_le_mul_of_nonneg_left hpath_ub hnum_pos.le,
    mul_le_mul_of_nonneg_right hnet_lb hden_pos.le]

/-- **Corollary 2C (limit-purged Zero-Dispersion Recovery at `η_gate = 0`)**. -/
theorem multilayer_rr_ratio_gate_constant_special_case {T k d : ℕ}
    (hk : 0 < k) (hT : 0 < T) (q : Fin k → ℝ) (τ : Fin k → (Fin d → ℝ))
    (idx : Fin T → Fin k) (r : Fin T → (Fin d → ℝ))
    {η q_min Δ ε_drift : ℝ}
    (hη : 0 < η) (hq_min : 0 < q_min) (hΔ : 0 ≤ Δ) (hε_drift : 0 ≤ ε_drift)
    (hq : ∀ i : Fin k, q_min ≤ q i ∧ q i ≤ Real.exp Δ * q_min)
    (hτ_pos : 0 < vecNorm (valleyVecMean τ))
    (hτ_const : ∀ i : Fin k, τ i = valleyVecMean τ)
    (hr : ∀ t : Fin T, vecNorm (r t) ≤ ε_drift * vecNorm (valleyScalarMean q • valleyVecMean τ))
    (hbudget : Real.exp Δ + ε_drift < 2) :
    let g : Fin k → (Fin d → ℝ) := fun i => q i • τ i
    (2 - Real.exp Δ - ε_drift) / (Real.exp Δ + ε_drift) ≤
      vecNorm (rrNetDisp η g idx r) / rrPathLen η g idx r := by
  intro g
  have hτ0 : ∀ i : Fin k, vecNorm (τ i - valleyVecMean τ) ≤ 0 * vecNorm (valleyVecMean τ) := by
    intro i; rw [hτ_const i, sub_self, vecNorm_zero, zero_mul]
  simpa using (multilayer_rr_ratio_under_gate_mismatch hk hT q τ idx r hη hq_min hΔ
    le_rfl hε_drift hq hτ_pos hτ0 hr (by linarith)).2.2

end
end Paper.Library.CoherentFitting.SpacetimeClosure.Core.TrunkDispersionRatio
