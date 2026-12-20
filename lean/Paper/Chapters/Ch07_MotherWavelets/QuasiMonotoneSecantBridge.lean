module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Chapters.Ch07_MotherWavelets.QuasiMonotoneWavelet
import Mathlib.Tactic

/-!
# `Paper.Chapters.Ch07_MotherWavelets.QuasiMonotoneSecantBridge` —
Secant-Floor, `HasSlopeDip`, and Tail-Silencing Bridges for `QuasiMonotoneJetMotherWavelet`

Proves dip-absorbed `symSecant`/`secantDiv` bounds, active-ball and active-window secant floors
without global monotonicity, scale-invariant `HasSlopeDip` lower bounds, and affine exclusion /
two-sided tail silencing for `QuasiMonotoneJetMotherWavelet`.
-/

@[expose] public section
namespace Paper.Chapters.Ch07_MotherWavelets.QuasiMonotoneSecantBridge

open scoped BigOperators
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
open Paper.Chapters.Ch07_MotherWavelets.QuasiMonotoneWavelet

noncomputable section
set_option autoImplicit false

/-! ## Section 1: Active-Ball Secant Floor, `HasSlopeDip` & Tail Silencing -/

private lemma symSecant_lip_of_lip {σ : ℝ → ℝ} {L_σ h : ℝ}
    (hLip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|) (hh : 0 < h) (z z' : ℝ) :
    |symSecant σ h z' - symSecant σ h z| ≤ (L_σ / h) * |z' - z| := by
  have h2h : 0 < 2 * h := by linarith
  rw [show symSecant σ h z' - symSecant σ h z =
      ((σ (z' + h) - σ (z + h)) - (σ (z' - h) - σ (z - h))) / (2 * h) by unfold symSecant; ring,
    abs_div, abs_of_pos h2h, div_le_iff₀ h2h]
  have h1 : |σ (z' + h) - σ (z + h)| ≤ L_σ * |z' - z| := by
    simpa [add_sub_add_right_eq_sub] using hLip (z' + h) (z + h)
  have h2 : |σ (z' - h) - σ (z - h)| ≤ L_σ * |z' - z| := by
    simpa [sub_sub_sub_cancel_right] using hLip (z' - h) (z - h)
  have htri := abs_sub (σ (z' + h) - σ (z + h)) (σ (z' - h) - σ (z - h))
  have hmul : (L_σ / h) * |z' - z| * (2 * h) = 2 * (L_σ * |z' - z|) := by field_simp [hh.ne']
  linarith

/-- Quantitative negative-dip absorption into pointwise increments, `symSecant` regularity,
and the dual secant divergence `(1/2) Δ (W.σ (z + Δ) - W.σ z)`. -/
theorem quasiMonotone_dip_and_secantDiv_bounds (W : QuasiMonotoneJetMotherWavelet) :
    0 ≤ W.ε_dip ∧
      (∀ a b : ℝ, a ≤ b → -W.ε_dip ≤ W.σ b - W.σ a) ∧
      (∀ z z' : ℝ,
        (-W.ε_dip / (2 * W.h) ≤ symSecant W.σ W.h z ∧ symSecant W.σ W.h z ≤ W.L_σ) ∧
          |symSecant W.σ W.h z' - symSecant W.σ W.h z| ≤ (W.L_σ / W.h) * |z' - z|) ∧
      (∀ z Δ : ℝ,
        -(W.ε_dip / 2) * |Δ| ≤ (1 / 2) * Δ * (W.σ (z + Δ) - W.σ z) ∧
          (1 / 2) * Δ * (W.σ (z + Δ) - W.σ z) ≤ (W.L_σ / 2) * Δ ^ 2) := by
  have h2h : 0 < 2 * W.h := by linarith [W.hh_pos]
  refine ⟨W.hε_dip_nonneg, fun a b hab => by linarith [W.hσ_quasi_mono a b hab],
    fun z z' => ⟨⟨?_, ?_⟩, symSecant_lip_of_lip W.hσ_lip W.hh_pos z z'⟩, fun z Δ => ⟨?_, ?_⟩⟩
  · unfold symSecant
    exact div_le_div_of_nonneg_right (by linarith [W.hσ_quasi_mono (z - W.h) (z + W.h) (by linarith [W.hh_pos])]) h2h.le
  · unfold symSecant; rw [div_le_iff₀ h2h]
    have habs := W.hσ_lip (z + W.h) (z - W.h)
    rw [show (z + W.h) - (z - W.h) = 2 * W.h by ring, abs_of_pos h2h] at habs
    exact (le_abs_self _).trans habs
  · rcases le_or_gt 0 Δ with hΔ | hΔ
    · rw [abs_of_nonneg hΔ]
      have := W.hσ_quasi_mono z (z + Δ) (by linarith)
      nlinarith
    · rw [abs_of_neg hΔ]
      have := W.hσ_quasi_mono (z + Δ) z (by linarith)
      nlinarith
  · have hprod : Δ * (W.σ (z + Δ) - W.σ z) ≤ |Δ| * |W.σ (z + Δ) - W.σ z| := by
      rw [← abs_mul]; exact le_abs_self _
    have hlip := W.hσ_lip (z + Δ) z
    rw [add_sub_cancel_left] at hlip
    have hmul := mul_le_mul_of_nonneg_left hlip (abs_nonneg Δ)
    rw [show |Δ| * (W.L_σ * |Δ|) = W.L_σ * |Δ| ^ 2 by ring, sq_abs] at hmul; linarith

/-- **Active-Ball Secant Floor Without Global Monotonicity (`quasiMonotone_active_ball_secant_floor`)**:
For any `W : QuasiMonotoneJetMotherWavelet` and `z_star ∈ W.S_active`, let
`w_min := W.κ_wave / (2^k_* * h)` and `r_act := W.κ_wave / (2^k_* * L_σ)`. Then there exists
`r ≤ W.k_star - 2` (`z_2 = z_star + (r + 1) h`) such that:
1. **(Unperturbed magnitude floor, zero monotonicity)**: some `z_half ∈ {z_2 - h/2, z_2 + h/2}`
   satisfies `2 w_min ≤ |symSecant W.σ (h/2) z_half|` and `w_min ≤ |symSecant W.σ (h/2) z|` on
   `|z - z_half| ≤ r_act / 2`.
2. **(`ε_dip`-perturbed signed active span & full-scale secant floor)**:
   `κ_wave / 2^(k_* - 2) - 2 ε_dip ≤ W.σ (z_2 + h) - W.σ (z_2 - h)`,
   `2 w_min - ε_dip / h ≤ symSecant W.σ h z_2`, and `w_min - ε_dip / h ≤ symSecant W.σ h z`
   for every `|z - z_2| ≤ r_act`. -/
theorem quasiMonotone_active_ball_secant_floor
    (W : QuasiMonotoneJetMotherWavelet) {z_star : ℝ} (hz : z_star ∈ W.S_active) :
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    0 < w_min ∧ 0 < r_act ∧
      ∃ r ≤ W.k_star - 2,
        let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
        (∃ z_half ∈ ({z_2 - W.h / 2, z_2 + W.h / 2} : Set ℝ),
          2 * w_min ≤ |symSecant W.σ (W.h / 2) z_half| ∧
            (∀ z : ℝ, |z - z_half| ≤ r_act / 2 → w_min ≤ |symSecant W.σ (W.h / 2) z|)) ∧
        W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) - 2 * W.ε_dip ≤ W.σ (z_2 + W.h) - W.σ (z_2 - W.h) ∧
        2 * w_min - W.ε_dip / W.h ≤ symSecant W.σ W.h z_2 ∧
        (∀ z : ℝ, |z - z_2| ≤ r_act → w_min - W.ε_dip / W.h ≤ symSecant W.σ W.h z) := by
  intro w_min r_act
  have hκ := W.hκ_pos
  have hh := W.hh_pos
  have hL := W.hL_pos
  have hk_eq : W.k_star - 2 + 2 = W.k_star := Nat.sub_add_cancel W.hk_ge_two
  obtain ⟨r, hr_mem, hr_bound⟩ := jetK_le_pow_two_mul_exists_jet2 W.σ W.h (W.k_star - 2) z_star
  rw [hk_eq] at hr_bound
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (W.k_star - 2) := by positivity
  have hjet2 : W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) ≤
      |jet2 W.σ W.h (z_star + ((r : ℝ) + 1) * W.h)| := by
    rw [div_le_iff₀ hpow_pos, mul_comm]; exact (W.hactive_floor z_star hz).trans hr_bound
  refine ⟨by dsimp [w_min]; positivity, by dsimp [r_act]; positivity,
    r, Nat.le_of_lt_succ (Finset.mem_range.mp hr_mem), ?_⟩
  intro z_2
  have hpow : (2 : ℝ) ^ W.k_star = 4 * (2 : ℝ) ^ (W.k_star - 2) := by
    nth_rw 1 [← hk_eq]; rw [pow_add]; ring
  have hsum_abs : 4 * w_min ≤
      |symSecant W.σ (W.h / 2) (z_2 + W.h / 2)| + |symSecant W.σ (W.h / 2) (z_2 - W.h / 2)| := by
    rw [show 4 * w_min = W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) / W.h by
      dsimp [w_min]; rw [hpow]; field_simp [hh.ne']]
    calc W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) / W.h
        ≤ |jet2 W.σ W.h z_2| / W.h := div_le_div_of_nonneg_right hjet2 hh.le
      _ = |jet2 W.σ W.h z_2 / W.h| := by rw [abs_div, abs_of_pos hh]
      _ = |symSecant W.σ (W.h / 2) (z_2 + W.h / 2) - symSecant W.σ (W.h / 2) (z_2 - W.h / 2)| := by
            rw [symSecant_diff_eq_jet2_div W.σ hh.ne' z_2]
      _ ≤ _ := abs_sub _ _
  have hhalf_ball : ∀ z_half : ℝ, 2 * w_min ≤ |symSecant W.σ (W.h / 2) z_half| →
      ∀ z : ℝ, |z - z_half| ≤ r_act / 2 → w_min ≤ |symSecant W.σ (W.h / 2) z| := fun z_half hf z hzb => by
    have hdrop : |symSecant W.σ (W.h / 2) z - symSecant W.σ (W.h / 2) z_half| ≤ w_min :=
      (symSecant_lip_of_lip W.hσ_lip (half_pos hh) z_half z).trans
        ((mul_le_mul_of_nonneg_left hzb (by positivity)).trans_eq
          (by dsimp [r_act, w_min]; field_simp [hh.ne', hL.ne']))
    have hrev := abs_sub_abs_le_abs_sub (symSecant W.σ (W.h / 2) z_half) (symSecant W.σ (W.h / 2) z)
    rw [abs_sub_comm] at hrev; linarith
  have hhalf : ∃ z_half ∈ ({z_2 - W.h / 2, z_2 + W.h / 2} : Set ℝ),
      2 * w_min ≤ |symSecant W.σ (W.h / 2) z_half| ∧
        (∀ z : ℝ, |z - z_half| ≤ r_act / 2 → w_min ≤ |symSecant W.σ (W.h / 2) z|) := by
    rcases le_total |symSecant W.σ (W.h / 2) (z_2 - W.h / 2)|
        |symSecant W.σ (W.h / 2) (z_2 + W.h / 2)| with hle | hle
    · exact ⟨z_2 + W.h / 2, Set.mem_insert_of_mem _ (Set.mem_singleton _), by linarith, hhalf_ball _ (by linarith)⟩
    · exact ⟨z_2 - W.h / 2, Set.mem_insert _ _, by linarith, hhalf_ball _ (by linarith)⟩
  have ha : -W.ε_dip ≤ W.σ (z_2 + W.h) - W.σ z_2 := by linarith [W.hσ_quasi_mono z_2 (z_2 + W.h) (by linarith)]
  have hb : -W.ε_dip ≤ W.σ z_2 - W.σ (z_2 - W.h) := by linarith [W.hσ_quasi_mono (z_2 - W.h) z_2 (by linarith)]
  have hab : |jet2 W.σ W.h z_2| ≤ (W.σ (z_2 + W.h) - W.σ (z_2 - W.h)) + 2 * W.ε_dip := by
    rw [show jet2 W.σ W.h z_2 = (W.σ (z_2 + W.h) - W.σ z_2) - (W.σ z_2 - W.σ (z_2 - W.h)) by unfold jet2; ring, abs_le]
    constructor <;> linarith
  have hgap : W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) - 2 * W.ε_dip ≤ W.σ (z_2 + W.h) - W.σ (z_2 - W.h) := by linarith
  have hcenter : 2 * w_min - W.ε_dip / W.h ≤ symSecant W.σ W.h z_2 := by
    unfold symSecant; rw [le_div_iff₀ (by linarith : 0 < 2 * W.h)]
    rwa [show (2 * w_min - W.ε_dip / W.h) * (2 * W.h) = W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) - 2 * W.ε_dip by
      dsimp [w_min]; rw [hpow]; field_simp [hh.ne']; ring]
  refine ⟨hhalf, hgap, hcenter, fun z hz_ball => ?_⟩
  have hdrop : |symSecant W.σ W.h z - symSecant W.σ W.h z_2| ≤ w_min :=
    (symSecant_lip_of_lip W.hσ_lip hh z_2 z).trans
      ((mul_le_mul_of_nonneg_left hz_ball (div_nonneg hL.le hh.le)).trans_eq
        (by dsimp [r_act, w_min]; field_simp [hh.ne', hL.ne']))
  linarith [(abs_le.mp hdrop).1]

/-- Direct active-window secant floor `w_min = Q.κ_wave / (2 ^ Q.k_star * Q.h)` without `hσ_mono`. -/
theorem quasiMonotone_active_window_secant_bridge (Q : QuasiMonotoneJetMotherWavelet)
    {z_star : ℝ} (hz : z_star ∈ Q.S_active) :
    let w_min : ℝ := Q.κ_wave / ((2 : ℝ) ^ Q.k_star * Q.h)
    let r_act : ℝ := Q.κ_wave / ((2 : ℝ) ^ Q.k_star * Q.L_σ)
    0 < w_min ∧ 0 < r_act ∧
      ∃ z_half : ℝ, ∀ z : ℝ, |z - z_half| ≤ r_act / 2 → w_min ≤ |symSecant Q.σ (Q.h / 2) z| := by
  obtain ⟨hw, hr, _, _, ⟨z_half, _, _, hball⟩, _, _, _⟩ :=
    quasiMonotone_active_ball_secant_floor Q hz
  exact ⟨hw, hr, z_half, hball⟩

/-- Finite-scale slope-dip lower bound `Δ_h^{(1)} σ(z) = σ(z + h) - σ(z) ≥ -ε_dip * h`. -/
def HasSlopeDip (σ : ℝ → ℝ) (h ε_dip : ℝ) : Prop :=
  ∀ z : ℝ, -ε_dip * h ≤ σ (z + h) - σ z

/-- `HasSlopeDip σ h ε_dip` implies `-ε_dip ≤ symSecant σ h z` without `1 / (2 h)` blowup. -/
theorem hasSlopeDip_imp_symSecant_ge {σ : ℝ → ℝ} {h ε_dip : ℝ} (hh : 0 < h)
    (hdip : HasSlopeDip σ h ε_dip) (z : ℝ) : -ε_dip ≤ symSecant σ h z := by
  have h1 := hdip z
  have h2 := hdip (z - h)
  rw [sub_add_cancel] at h2
  unfold symSecant
  rw [le_div_iff₀ (by linarith : 0 < 2 * h)]
  linarith

/-- Scale-invariant active-center signed secant floor under `HasSlopeDip σ h ε_dip`. -/
theorem hasSlopeDip_jet2_secant_floor {σ : ℝ → ℝ} {h ε_dip : ℝ} (hh : 0 < h)
    (hdip : HasSlopeDip σ h ε_dip) (z : ℝ) :
    |jet2 σ h z| / (2 * h) - ε_dip ≤ symSecant σ h z := by
  have h2h : 0 < 2 * h := by linarith
  have h1 := hdip z
  have h2 := hdip (z - h)
  rw [sub_add_cancel] at h2
  have hab : |jet2 σ h z| ≤ (σ (z + h) - σ (z - h)) + 2 * ε_dip * h := by
    rw [show jet2 σ h z = (σ (z + h) - σ z) - (σ z - σ (z - h)) by unfold jet2; ring, abs_le]
    constructor <;> linarith
  unfold symSecant
  have hdiv := div_le_div_of_nonneg_right
    (show |jet2 σ h z| - 2 * ε_dip * h ≤ σ (z + h) - σ (z - h) by linarith) h2h.le
  rwa [show (|jet2 σ h z| - 2 * ε_dip * h) / (2 * h) = |jet2 σ h z| / (2 * h) - ε_dip by
    field_simp [h2h.ne']] at hdiv

/-- **Non-Vacuity, Affine Exclusion & Two-Sided Tail Silencing (`quasiMonotone_tail_silencing`)**:
Every `W : QuasiMonotoneJetMotherWavelet` has nonempty active locus, excludes all affine maps,
bounds `|jetK W.σ W.h W.k_star z| ≤ W.φ_tail R_tail` on both tails `|z| ≥ R_tail`, and satisfies
the finite-ensemble active quantile floor and outlier tail bound. -/
theorem quasiMonotone_tail_silencing (W : QuasiMonotoneJetMotherWavelet) :
    W.S_active.Nonempty ∧
      (∀ α β : ℝ, W.σ ≠ affineAct α β) ∧
      (∀ {m : ℕ} (z : Fin m → ℝ) (A B : Finset (Fin m)) {c_act R_tail : ℝ},
        W.Z_tail ≤ R_tail → (∀ i ∈ A, z i ∈ W.S_active) → c_act * (m : ℝ) ≤ (A.card : ℝ) →
        (∀ i ∈ B, R_tail ≤ |z i|) →
        0 ≤ R_tail ∧ 0 ≤ W.φ_tail R_tail ∧
          (∀ u : ℝ, R_tail ≤ |u| → |jetK W.σ W.h W.k_star u| ≤ W.φ_tail R_tail) ∧
          c_act * W.κ_wave * (m : ℝ) ≤ ∑ i : Fin m, |jetK W.σ W.h W.k_star (z i)| ∧
          ∑ i ∈ B, |jetK W.σ W.h W.k_star (z i)| ≤ (B.card : ℝ) * W.φ_tail R_tail) := by
  refine ⟨W.hS_active_nonempty, fun α β hEq => ?_,
    fun {m} z A B {c_act R_tail} hR hA hcardA hB => ?_⟩
  · obtain ⟨z₀, hz₀⟩ := W.hS_active_nonempty
    have hfl := W.hactive_floor z₀ hz₀
    have hzero : jetK (affineAct α β) W.h W.k_star z₀ = 0 :=
      jetK_affine_eq_zero W.h W.hk_ge_two α β z₀
    rw [hEq, hzero, abs_zero] at hfl; linarith [W.hκ_pos]
  · refine ⟨W.hZ_tail_nonneg.trans hR, W.hφ_nonneg R_tail,
      fun u hu => (W.htail_localized u (hR.trans hu)).trans (W.hφ_anti hR hu),
      ?_, by simpa using Finset.sum_le_sum fun i hi =>
        (W.htail_localized (z i) (hR.trans (hB i hi))).trans (W.hφ_anti hR (hB i hi))⟩
    calc c_act * W.κ_wave * (m : ℝ) = (c_act * (m : ℝ)) * W.κ_wave := by ring
      _ ≤ (A.card : ℝ) * W.κ_wave := mul_le_mul_of_nonneg_right hcardA W.hκ_pos.le
      _ ≤ ∑ i ∈ A, |jetK W.σ W.h W.k_star (z i)| := by
            simpa using Finset.sum_le_sum fun i hi => W.hactive_floor (z i) (hA i hi)
      _ ≤ ∑ i : Fin m, |jetK W.σ W.h W.k_star (z i)| :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _

end
end Paper.Chapters.Ch07_MotherWavelets.QuasiMonotoneSecantBridge
