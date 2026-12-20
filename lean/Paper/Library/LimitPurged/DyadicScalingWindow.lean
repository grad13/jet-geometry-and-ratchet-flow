module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.LimitPurged.PolarityCycleRigidity
import Mathlib.Tactic

/-!
# Paper.Library.LimitPurged.DyadicScalingWindow — Dyadic Synthesis, Kernel Cone & Operating Window

1-bit dyadic power-of-two realizability, general-dimensional `ker A` ray scaling cone
characterization, and the compact Operating Window Triangle with noise-driven phase transition.
-/

namespace Paper.Library.LimitPurged.DyadicScalingWindow

open Paper.Library.LimitPurged.PolarityCycleRigidity

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Law 3b: 1-Bit Dyadic Synthesis Theorem — every positive open interval `(lo, hi)` of width
exceeding 1 bit (`2 * lo < hi`) strictly contains an integer power of two `2 ^ p` (`p : ℤ`). -/
lemma one_bit_window_contains_zpow_two {lo hi : ℝ} (hlo : 0 < lo) (hhi : 2 * lo < hi) :
    ∃ p : ℤ, lo < (2 : ℝ) ^ p ∧ (2 : ℝ) ^ p < hi := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let x : ℝ := Real.log lo / Real.log 2
  let p : ℤ := ⌊x⌋ + 1
  have hx_lt : x < (p : ℝ) := by
    dsimp [p]
    exact_mod_cast Int.lt_floor_add_one x
  have hx_ge : (p : ℝ) - 1 ≤ x := by
    dsimp [p]
    have hfl : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    push_cast
    linarith
  have hlog_lt : Real.log lo < Real.log 2 * (p : ℝ) := by
    have h1 := (div_lt_iff₀ hlog2).mp hx_lt
    linarith [show (p : ℝ) * Real.log 2 = Real.log 2 * (p : ℝ) by ring]
  have hlog_ge : Real.log 2 * ((p : ℝ) - 1) ≤ Real.log lo := by
    have h1 := (le_div_iff₀ hlog2).mp hx_ge
    linarith [show ((p : ℝ) - 1) * Real.log 2 = Real.log 2 * ((p : ℝ) - 1) by ring]
  have hpow_eq : (2 : ℝ) ^ p = Real.exp (Real.log 2 * (p : ℝ)) := by
    rw [← Real.rpow_intCast (2 : ℝ) p, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlo_lt : lo < (2 : ℝ) ^ p := by
    rw [hpow_eq, ← Real.exp_log hlo]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hpm1_le : Real.exp (Real.log 2 * ((p : ℝ) - 1)) ≤ lo := by
    rw [← Real.exp_log hlo]
    exact Real.exp_le_exp.mpr hlog_ge
  have hpow_twice : (2 : ℝ) ^ p = 2 * Real.exp (Real.log 2 * ((p : ℝ) - 1)) := by
    rw [hpow_eq, show Real.log 2 * (p : ℝ) = Real.log 2 + Real.log 2 * ((p : ℝ) - 1) by ring,
      Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  refine ⟨p, hlo_lt, ?_⟩
  linarith

open scoped Matrix

/-- General-dim `ker A` scaling cone characterization: from any feasible base point `u_0`
with `|(A *ᵥ u_0) i| ≤ B i` and `(C *ᵥ u_0) j ≤ D j`, the ray `u_0 + t • d` remains feasible
for all finite `t ≥ 0` iff `A *ᵥ d = 0` and `(C *ᵥ d) j ≤ 0` for all `j`. -/
theorem general_dim_kernel_ray_scaling_cone_iff
    {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (B : Fin m → ℝ) (D : Fin p → ℝ) (u_0 d : Fin n → ℝ)
    (hu0_eq : ∀ i : Fin m, |(A *ᵥ u_0) i| ≤ B i)
    (hu0_le : ∀ j : Fin p, (C *ᵥ u_0) j ≤ D j) :
    (∀ t : ℝ, 0 ≤ t →
      (∀ i : Fin m, |(A *ᵥ (u_0 + t • d)) i| ≤ B i) ∧
      (∀ j : Fin p, (C *ᵥ (u_0 + t • d)) j ≤ D j)) ↔
    (A *ᵥ d = 0 ∧ ∀ j : Fin p, (C *ᵥ d) j ≤ 0) := by
  constructor
  · intro hray
    refine ⟨?_, ?_⟩
    · ext i
      by_contra hne
      have had_pos : 0 < |(A *ᵥ d) i| := abs_pos.mpr hne
      have hB_nn : 0 ≤ B i := (abs_nonneg _).trans (hu0_eq i)
      let t : ℝ := (B i + |(A *ᵥ u_0) i| + 1) / |(A *ᵥ d) i|
      have ht_nn : 0 ≤ t := div_nonneg (by linarith [abs_nonneg ((A *ᵥ u_0) i)]) had_pos.le
      have hbound := (hray t ht_nn).1 i
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hbound
      have ht_mul : t * |(A *ᵥ d) i| = B i + |(A *ᵥ u_0) i| + 1 :=
        div_mul_cancel₀ _ had_pos.ne'
      have htri : t * |(A *ᵥ d) i| ≤ |(A *ᵥ u_0) i + t * (A *ᵥ d) i| + |(A *ᵥ u_0) i| := by
        calc t * |(A *ᵥ d) i|
            = |t * (A *ᵥ d) i| := by rw [abs_mul, abs_of_nonneg ht_nn]
          _ = |((A *ᵥ u_0) i + t * (A *ᵥ d) i) - (A *ᵥ u_0) i| := by ring_nf
          _ ≤ |(A *ᵥ u_0) i + t * (A *ᵥ d) i| + |(A *ᵥ u_0) i| := abs_sub _ _
      linarith
    · intro j
      by_contra hpos_not
      have hcd_pos : 0 < (C *ᵥ d) j := lt_of_not_ge hpos_not
      have hgap_nn : 0 ≤ D j - (C *ᵥ u_0) j := sub_nonneg.mpr (hu0_le j)
      let t : ℝ := (D j - (C *ᵥ u_0) j + 1) / (C *ᵥ d) j
      have ht_nn : 0 ≤ t := div_nonneg (by linarith) hcd_pos.le
      have hbound := (hray t ht_nn).2 j
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hbound
      have ht_mul : t * (C *ᵥ d) j = D j - (C *ᵥ u_0) j + 1 :=
        div_mul_cancel₀ _ hcd_pos.ne'
      linarith
  · rintro ⟨hAd, hCd⟩ t ht
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAd, smul_zero, add_zero]
      exact hu0_eq i
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hmul : t * (C *ᵥ d) j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (hCd j)
      linarith [hu0_le j]

/-- **Operating-Window Triangle & Empty-Window Phase Transition**:
For arbitrary positive parameters `c_birth, ε_priv, M_mem, lam_max > 0` (no unit-scale
assumptions), the three one-sided physical walls
- Birth wall (`g₁ = 2`): `c_birth ≤ η ^ 2 * T`,
- Privacy/memory wall (`g₂ = 1`): `ε_priv * η * T ≤ M_mem`,
- Nyquist stability wall: `η ≤ 2 / lam_max`,
form a super-unit polarity cycle (`G_γ = 2 > 1`) in `(-Real.log η, Real.log T)` and yield:
1. Two-sided box bounds on `η` and `T` via `three_polarity_cycle_obstructions`,
   including `(η, T)`-independent positive bounds on `T`.
2. Nonempty compact operating window iff `ε_priv ≤ 2 * M_mem / (lam_max * c_birth)`.
3. Empty-window phase transition when `2 * M_mem / (lam_max * c_birth) < ε_priv`.
4. 1-bit dyadic witness `η = 2 ^ p` via `one_bit_window_contains_zpow_two`: strict
   `lo < 2 ^ p < hi` when `2 * lo < hi` (`ε_priv < M_mem / (lam_max * c_birth)`), and
   `lo ≤ 2 ^ p < hi` when `2 * lo ≤ hi` (`ε_priv ≤ M_mem / (lam_max * c_birth)`). -/
theorem operating_window_triangle_and_phase_transition
    {c_birth ε_priv M_mem lam_max : ℝ}
    (hc : 0 < c_birth) (hε : 0 < ε_priv) (hM : 0 < M_mem) (hlam : 0 < lam_max) :
    (∀ η T : ℝ, 0 < η → 0 < T →
      c_birth ≤ η ^ 2 * T → ε_priv * η * T ≤ M_mem → η ≤ 2 / lam_max →
      (PolarityEdge 2 (-Real.log c_birth) (-Real.log η) (Real.log T) ∧
       PolarityEdge 1 (Real.log (M_mem / ε_priv)) (Real.log T) (-Real.log η) ∧
       PolarityEdge 2 (Real.log (M_mem / (c_birth * ε_priv)))
         (-Real.log η) (-Real.log η)) ∧
      (c_birth * ε_priv / M_mem ≤ η ∧ η ≤ 2 / lam_max) ∧
      (c_birth / η ^ 2 ≤ T ∧ T ≤ M_mem / (ε_priv * η)) ∧
      (c_birth * lam_max ^ 2 / 4 ≤ T ∧ T ≤ M_mem ^ 2 / (c_birth * ε_priv ^ 2))) ∧
    ((∃ η T : ℝ, 0 < η ∧ 0 < T ∧
      c_birth ≤ η ^ 2 * T ∧ ε_priv * η * T ≤ M_mem ∧ η ≤ 2 / lam_max) ↔
      ε_priv ≤ 2 * M_mem / (lam_max * c_birth)) ∧
    (2 * M_mem / (lam_max * c_birth) < ε_priv →
      ¬ ∃ η T : ℝ, 0 < η ∧ 0 < T ∧
        c_birth ≤ η ^ 2 * T ∧ ε_priv * η * T ≤ M_mem ∧ η ≤ 2 / lam_max) ∧
    ((2 * (c_birth * ε_priv / M_mem) < 2 / lam_max ↔
        ε_priv < M_mem / (lam_max * c_birth)) ∧
     (ε_priv < M_mem / (lam_max * c_birth) →
       ∃ p : ℤ, c_birth * ε_priv / M_mem < (2 : ℝ) ^ p ∧ (2 : ℝ) ^ p < 2 / lam_max ∧
         ∃ T : ℝ, 0 < T ∧ c_birth ≤ ((2 : ℝ) ^ p) ^ 2 * T ∧
           ε_priv * (2 : ℝ) ^ p * T ≤ M_mem ∧ (2 : ℝ) ^ p ≤ 2 / lam_max)) ∧
    ((2 * (c_birth * ε_priv / M_mem) ≤ 2 / lam_max ↔
        ε_priv ≤ M_mem / (lam_max * c_birth)) ∧
     (ε_priv ≤ M_mem / (lam_max * c_birth) →
       ∃ p : ℤ, c_birth * ε_priv / M_mem ≤ (2 : ℝ) ^ p ∧ (2 : ℝ) ^ p < 2 / lam_max ∧
         ∃ T : ℝ, 0 < T ∧ c_birth ≤ ((2 : ℝ) ^ p) ^ 2 * T ∧
           ε_priv * (2 : ℝ) ^ p * T ≤ M_mem ∧ (2 : ℝ) ^ p ≤ 2 / lam_max)) := by
  have hwin : ∀ η T : ℝ, 0 < η → 0 < T →
      c_birth ≤ η ^ 2 * T → ε_priv * η * T ≤ M_mem → η ≤ 2 / lam_max →
      (PolarityEdge 2 (-Real.log c_birth) (-Real.log η) (Real.log T) ∧
       PolarityEdge 1 (Real.log (M_mem / ε_priv)) (Real.log T) (-Real.log η) ∧
       PolarityEdge 2 (Real.log (M_mem / (c_birth * ε_priv)))
         (-Real.log η) (-Real.log η)) ∧
      (c_birth * ε_priv / M_mem ≤ η ∧ η ≤ 2 / lam_max) ∧
      (c_birth / η ^ 2 ≤ T ∧ T ≤ M_mem / (ε_priv * η)) ∧
      (c_birth * lam_max ^ 2 / 4 ≤ T ∧ T ≤ M_mem ^ 2 / (c_birth * ε_priv ^ 2)) := by
    intro η T hη hT hbirth hpriv hnyq
    have h1 : Real.log c_birth ≤ Real.log (η ^ 2 * T) := Real.log_le_log hc hbirth
    rw [Real.log_mul (pow_pos hη 2).ne' hT.ne', Real.log_pow] at h1
    push_cast at h1
    have hE1 : PolarityEdge 2 (-Real.log c_birth) (-Real.log η) (Real.log T) := by
      unfold PolarityEdge
      linarith
    have h2 : Real.log (ε_priv * η * T) ≤ Real.log M_mem :=
      Real.log_le_log (mul_pos (mul_pos hε hη) hT) hpriv
    rw [Real.log_mul (mul_pos hε hη).ne' hT.ne', Real.log_mul hε.ne' hη.ne'] at h2
    have hlog_Me : Real.log (M_mem / ε_priv) = Real.log M_mem - Real.log ε_priv :=
      Real.log_div hM.ne' hε.ne'
    have hE2 : PolarityEdge 1 (Real.log (M_mem / ε_priv)) (Real.log T) (-Real.log η) := by
      unfold PolarityEdge
      linarith
    have hlog_cyc : Real.log (M_mem / (c_birth * ε_priv)) =
        Real.log M_mem - Real.log c_birth - Real.log ε_priv := by
      rw [Real.log_div hM.ne' (mul_pos hc hε).ne', Real.log_mul hc.ne' hε.ne']
      ring
    have hcyc : PolarityEdge 2 (Real.log (M_mem / (c_birth * ε_priv)))
        (-Real.log η) (-Real.log η) := by
      unfold PolarityEdge at hE1 hE2 ⊢
      linarith
    have hcap : -Real.log η ≤ Real.log (M_mem / (c_birth * ε_priv)) / (2 - 1) :=
      three_polarity_cycle_obstructions.2.1 2 _ (-Real.log η) (by norm_num) hcyc
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hcap
    have hlog_lo : Real.log (c_birth * ε_priv / M_mem) ≤ Real.log η := by
      rw [Real.log_div (mul_pos hc hε).ne' hM.ne', Real.log_mul hc.ne' hε.ne']
      linarith
    have hη_lo : c_birth * ε_priv / M_mem ≤ η := by
      have hexp := Real.exp_le_exp.mpr hlog_lo
      rwa [Real.exp_log (div_pos (mul_pos hc hε) hM), Real.exp_log hη] at hexp
    have hT_lo : c_birth / η ^ 2 ≤ T :=
      (div_le_iff₀ (sq_pos_of_pos hη)).mpr (by rw [mul_comm]; exact hbirth)
    have hT_hi : T ≤ M_mem / (ε_priv * η) :=
      (le_div_iff₀ (mul_pos hε hη)).mpr (by rw [mul_comm]; exact hpriv)
    have hηl : η * lam_max ≤ 2 := (le_div_iff₀ hlam).mp hnyq
    have hsq : (η * lam_max) ^ 2 ≤ 4 := by
      have hmul := mul_le_mul hηl hηl (mul_pos hη hlam).le (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show (η * lam_max) ^ 2 = (η * lam_max) * (η * lam_max) by ring]
    have hT_c_lo : c_birth * lam_max ^ 2 / 4 ≤ T := by
      refine le_trans ?_ hT_lo
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hη)]
      calc c_birth * lam_max ^ 2 * η ^ 2
          = c_birth * (η * lam_max) ^ 2 := by ring
        _ ≤ c_birth * 4 := mul_le_mul_of_nonneg_left hsq hc.le
    have hηM : c_birth * ε_priv ≤ η * M_mem := (div_le_iff₀ hM).mp hη_lo
    have hT_c_hi : T ≤ M_mem ^ 2 / (c_birth * ε_priv ^ 2) := by
      refine hT_hi.trans ?_
      rw [div_le_div_iff₀ (mul_pos hε hη) (mul_pos hc (sq_pos_of_pos hε))]
      calc M_mem * (c_birth * ε_priv ^ 2)
          = (M_mem * ε_priv) * (c_birth * ε_priv) := by ring
        _ ≤ (M_mem * ε_priv) * (η * M_mem) :=
            mul_le_mul_of_nonneg_left hηM (mul_pos hM hε).le
        _ = M_mem ^ 2 * (ε_priv * η) := by ring
    exact ⟨⟨hE1, hE2, hcyc⟩, ⟨hη_lo, hnyq⟩, ⟨hT_lo, hT_hi⟩, ⟨hT_c_lo, hT_c_hi⟩⟩
  have hiff :
      (∃ η T : ℝ, 0 < η ∧ 0 < T ∧
        c_birth ≤ η ^ 2 * T ∧ ε_priv * η * T ≤ M_mem ∧ η ≤ 2 / lam_max) ↔
      ε_priv ≤ 2 * M_mem / (lam_max * c_birth) := by
    constructor
    · rintro ⟨η, T, hη, hT, hbirth, hpriv, hnyq⟩
      have hle : c_birth * ε_priv / M_mem ≤ 2 / lam_max :=
        (hwin η T hη hT hbirth hpriv hnyq).2.1.1.trans hnyq
      rw [div_le_div_iff₀ hM hlam] at hle
      rw [le_div_iff₀ (mul_pos hlam hc)]
      linarith [show ε_priv * (lam_max * c_birth) = c_birth * ε_priv * lam_max by ring]
    · intro hle
      let η : ℝ := 2 / lam_max
      let T : ℝ := c_birth / η ^ 2
      have hη : 0 < η := div_pos (by norm_num) hlam
      have hT : 0 < T := div_pos hc (sq_pos_of_pos hη)
      have hmul : ε_priv * (lam_max * c_birth) ≤ 2 * M_mem :=
        (le_div_iff₀ (mul_pos hlam hc)).mp hle
      have hsq_eq : (2 / lam_max) ^ 2 * (c_birth / (2 / lam_max) ^ 2) = c_birth :=
        mul_div_cancel₀ c_birth (sq_pos_of_pos hη).ne'
      refine ⟨η, T, hη, hT, ?_, ?_, le_rfl⟩
      · have heq : η ^ 2 * T = c_birth := mul_div_cancel₀ c_birth (sq_pos_of_pos hη).ne'
        exact heq.ge
      · have heq : ε_priv * η * T = ε_priv * lam_max * c_birth / 2 := by
          dsimp [η, T]
          rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
          calc ε_priv * (2 / lam_max) * (c_birth / (2 / lam_max) ^ 2) * 2
              = ε_priv * (2 / lam_max) * (c_birth / (2 / lam_max) ^ 2) *
                  ((2 / lam_max) * lam_max) := by rw [div_mul_cancel₀ 2 hlam.ne']
            _ = ε_priv * lam_max *
                  ((2 / lam_max) ^ 2 * (c_birth / (2 / lam_max) ^ 2)) := by ring
            _ = ε_priv * lam_max * c_birth := by rw [hsq_eq]
        rw [heq, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        linarith [show ε_priv * lam_max * c_birth = ε_priv * (lam_max * c_birth) by ring]
  have hdyad_strict_iff :
      2 * (c_birth * ε_priv / M_mem) < 2 / lam_max ↔
        ε_priv < M_mem / (lam_max * c_birth) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ hM hlam, lt_div_iff₀ (mul_pos hlam hc)]
    constructor <;> intro h <;>
      linarith [show 2 * (ε_priv * (lam_max * c_birth)) =
        2 * (c_birth * ε_priv) * lam_max by ring]
  have hdyad_iff :
      2 * (c_birth * ε_priv / M_mem) ≤ 2 / lam_max ↔
        ε_priv ≤ M_mem / (lam_max * c_birth) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hM hlam, le_div_iff₀ (mul_pos hlam hc)]
    constructor <;> intro h <;>
      linarith [show 2 * (ε_priv * (lam_max * c_birth)) =
        2 * (c_birth * ε_priv) * lam_max by ring]
  let lo : ℝ := c_birth * ε_priv / M_mem
  let hi : ℝ := 2 / lam_max
  have hlo_pos : 0 < lo := div_pos (mul_pos hc hε) hM
  have hT_wit : ∀ p : ℤ, lo ≤ (2 : ℝ) ^ p → (2 : ℝ) ^ p < hi →
      ∃ T : ℝ, 0 < T ∧ c_birth ≤ ((2 : ℝ) ^ p) ^ 2 * T ∧
        ε_priv * (2 : ℝ) ^ p * T ≤ M_mem ∧ (2 : ℝ) ^ p ≤ hi := by
    intro p hp_lo hp_hi
    let ηp : ℝ := (2 : ℝ) ^ p
    let Tp : ℝ := c_birth / ηp ^ 2
    have hηp_pos : 0 < ηp := lt_of_lt_of_le hlo_pos hp_lo
    refine ⟨Tp, div_pos hc (sq_pos_of_pos hηp_pos),
      (mul_div_cancel₀ c_birth (sq_pos_of_pos hηp_pos).ne').ge, ?_, hp_hi.le⟩
    have hmul_lo : c_birth * ε_priv ≤ ηp * M_mem := (div_le_iff₀ hM).mp hp_lo
    have hpriv_eq : ε_priv * ηp * Tp = c_birth * ε_priv / ηp := by
      dsimp [Tp]
      rw [eq_div_iff hηp_pos.ne']
      calc ε_priv * ηp * (c_birth / ηp ^ 2) * ηp
          = ε_priv * (ηp ^ 2 * (c_birth / ηp ^ 2)) := by ring
        _ = ε_priv * c_birth := by rw [mul_div_cancel₀ c_birth (sq_pos_of_pos hηp_pos).ne']
        _ = c_birth * ε_priv := by ring
    rw [hpriv_eq, div_le_iff₀ hηp_pos]
    linarith [show M_mem * ηp = ηp * M_mem by ring]
  refine ⟨hwin, hiff, fun hgt hex => not_le_of_gt hgt (hiff.mp hex),
    ⟨hdyad_strict_iff, fun hdy => ?_⟩, ⟨hdyad_iff, fun hdy => ?_⟩⟩
  · obtain ⟨p, hp_lo, hp_hi⟩ :=
      one_bit_window_contains_zpow_two hlo_pos (hdyad_strict_iff.mpr hdy)
    exact ⟨p, hp_lo, hp_hi, hT_wit p hp_lo.le hp_hi⟩
  · have h2lo_le : 2 * lo ≤ hi := hdyad_iff.mpr hdy
    obtain ⟨q, hq_lo, hq_hi⟩ :=
      one_bit_window_contains_zpow_two (show 0 < lo / 2 by linarith)
        (show 2 * (lo / 2) < 2 * lo by linarith)
    rcases le_or_gt lo ((2 : ℝ) ^ q) with hge | hlt
    · exact ⟨q, hge, lt_of_lt_of_le hq_hi h2lo_le, hT_wit q hge (lt_of_lt_of_le hq_hi h2lo_le)⟩
    · have hpow_succ : (2 : ℝ) ^ (q + 1) = 2 * (2 : ℝ) ^ q := by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
      exact ⟨q + 1, by linarith, by linarith, hT_wit (q + 1) (by linarith) (by linarith)⟩

end
end
end Paper.Library.LimitPurged.DyadicScalingWindow
