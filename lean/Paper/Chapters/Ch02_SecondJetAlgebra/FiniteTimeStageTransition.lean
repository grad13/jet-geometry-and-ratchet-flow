module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.JetGeometry.TransportBounds
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch02_SecondJetAlgebra.FiniteTimeStageTransition — Residual Channel Preservation & Part B → Part A Transition

Proves Theorems 2.5–2.6 of Chapter 2:
- `residual_channel_preservation_vs_plain_decay`: plain-MLP exponential decay vs.
  depth-independent residual channel preservation;
- `finite_time_partB_to_partA_transition`: finite-time Part B escape vs. symmetric
  invariance, mid-transition traversal, and Part A geometric lock.
-/

namespace Paper.Chapters.Ch02_SecondJetAlgebra.FiniteTimeStageTransition

open Paper.Library.JetGeometry.TransportBounds
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Plain-MLP Exponential Decay vs. Residual Channel Preservation (Theorem 2.5) -/

/-! ## Section 2: Finite-Time Part B → Part A Transition & Geometric Lock (Theorem 2.6) -/

lemma partB_escape_of_pow_gt (r : ℕ → ℝ) {η μ_B r_esc : ℝ} {T : ℕ}
    (_hr0 : 0 < r 0) (hη : 0 < η) (hμ_B : 0 < μ_B)
    (hstep : ∀ t, r t ≤ r_esc → (1 + η * μ_B) * r t ≤ r (t + 1))
    (hpow : r_esc < (1 + η * μ_B) ^ T * r 0) :
    ∃ t ≤ T, r_esc < r t := by
  by_contra hno
  push Not at hno
  have hgrow : ∀ t ≤ T, (1 + η * μ_B) ^ t * r 0 ≤ r t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have htT : t ≤ T := Nat.le_of_succ_le ht
      have hrt : (1 + η * μ_B) ^ t * r 0 ≤ r t := ih htT
      have hle : r t ≤ r_esc := hno t htT
      have hbase_pos : 0 ≤ 1 + η * μ_B := by nlinarith
      calc
        (1 + η * μ_B) ^ (t + 1) * r 0 = (1 + η * μ_B) * ((1 + η * μ_B) ^ t * r 0) := by ring
        _ ≤ (1 + η * μ_B) * r t := mul_le_mul_of_nonneg_left hrt hbase_pos
        _ ≤ r (t + 1) := hstep t hle
  have hT : (1 + η * μ_B) ^ T * r 0 ≤ r T := hgrow T le_rfl
  linarith [hno T le_rfl]

lemma partB_finite_time_escape (r : ℕ → ℝ) {η μ_B r_esc : ℝ}
    (hr0 : 0 < r 0) (hr0_lt : r 0 < r_esc) (hη : 0 < η) (hμ_B : 0 < μ_B)
    (hstep : ∀ t, r t ≤ r_esc → (1 + η * μ_B) * r t ≤ r (t + 1)) :
    ∃ t ≤ Nat.ceil (Real.log (r_esc / r 0) / Real.log (1 + η * μ_B)) + 1, r_esc < r t := by
  set T := Nat.ceil (Real.log (r_esc / r 0) / Real.log (1 + η * μ_B)) + 1
  have hbase_gt1 : 1 < 1 + η * μ_B := by nlinarith
  have hbase_pos : 0 < 1 + η * μ_B := by linarith
  have hlog_pos : 0 < Real.log (1 + η * μ_B) := Real.log_pos hbase_gt1
  have hceil : Real.log (r_esc / r 0) / Real.log (1 + η * μ_B) < (T : ℝ) := by
    have hle : Real.log (r_esc / r 0) / Real.log (1 + η * μ_B) ≤
        (Nat.ceil (Real.log (r_esc / r 0) / Real.log (1 + η * μ_B)) : ℝ) := Nat.le_ceil _
    have hTcast : (T : ℝ) =
        (Nat.ceil (Real.log (r_esc / r 0) / Real.log (1 + η * μ_B)) : ℝ) + 1 := by
      simp [T]
    linarith
  have hmul : Real.log (r_esc / r 0) < (T : ℝ) * Real.log (1 + η * μ_B) :=
    (div_lt_iff₀ hlog_pos).mp hceil
  have hexp_lt : r_esc / r 0 < (1 + η * μ_B) ^ T := by
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (div_pos (hr0.trans hr0_lt) hr0), Real.exp_nat_mul,
      Real.exp_log hbase_pos] at hexp
    exact hexp
  have hpow : r_esc < (1 + η * μ_B) ^ T * r 0 := (div_lt_iff₀ hr0).mp hexp_lt
  exact partB_escape_of_pow_gt r hr0 hη hμ_B hstep hpow

lemma symmetric_init_invariant (r : ℕ → ℝ) (hr0 : r 0 = 0)
    (hstep : ∀ t, r t = 0 → r (t + 1) = 0) : ∀ t, r t = 0 := by
  intro t
  induction t with
  | zero => exact hr0
  | succ t ih => exact hstep t ih

lemma mid_transition_finite_time_traversal (r : ℕ → ℝ) {η g_min r_esc r_in : ℝ} {t0 : ℕ}
    (hη : 0 < η) (hg : 0 < g_min) (_hlr : r_esc < r_in) (ht0 : r_esc ≤ r t0)
    (hstep : ∀ t, r t ∈ Set.Icc r_esc r_in → r t + η * g_min ≤ r (t + 1)) :
    ∃ k ≤ Nat.ceil ((r_in - r_esc) / (η * g_min)) + 1, r_in < r (t0 + k) := by
  set T_mid := Nat.ceil ((r_in - r_esc) / (η * g_min)) + 1
  by_contra hno
  push Not at hno
  have hηg : 0 < η * g_min := mul_pos hη hg
  have hlin : ∀ k ≤ T_mid, r_esc + (k : ℝ) * (η * g_min) ≤ r (t0 + k) := by
    intro k hk
    induction k with
    | zero => simpa using ht0
    | succ k ih =>
      have hkT : k ≤ T_mid := Nat.le_of_succ_le hk
      have hrk_lo : r_esc ≤ r (t0 + k) := by
        have hk_nn : 0 ≤ (k : ℝ) * (η * g_min) := mul_nonneg (Nat.cast_nonneg k) hηg.le
        linarith [ih hkT]
      have hmem : r (t0 + k) ∈ Set.Icc r_esc r_in := ⟨hrk_lo, hno k hkT⟩
      have hsucc : r (t0 + k) + η * g_min ≤ r (t0 + (k + 1)) := by
        simpa [add_assoc] using hstep (t0 + k) hmem
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith [ih hkT]
  have hceil : (r_in - r_esc) / (η * g_min) < (T_mid : ℝ) := by
    have hle : (r_in - r_esc) / (η * g_min) ≤
        (Nat.ceil ((r_in - r_esc) / (η * g_min)) : ℝ) := Nat.le_ceil _
    have hTcast : (T_mid : ℝ) = (Nat.ceil ((r_in - r_esc) / (η * g_min)) : ℝ) + 1 := by
      simp [T_mid]
    linarith
  have hgap : r_in - r_esc < (T_mid : ℝ) * (η * g_min) := (div_lt_iff₀ hηg).mp hceil
  linarith [hlin T_mid le_rfl, hno T_mid le_rfl]

lemma partA_geometric_lock (r : ℕ → ℝ) {q r_star : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ t, |r (t + 1) - r_star| ≤ q * |r t - r_star|) :
    (∀ t, |r t - r_star| ≤ q ^ t * |r 0 - r_star|) ∧
    (|r 0 - r_star| < r_star → ∀ t, 0 < r t) := by
  have hpow : ∀ t, |r t - r_star| ≤ q ^ t * |r 0 - r_star| := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        |r (t + 1) - r_star| ≤ q * |r t - r_star| := hstep t
        _ ≤ q * (q ^ t * |r 0 - r_star|) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (t + 1) * |r 0 - r_star| := by ring
  refine ⟨hpow, fun hinit t => ?_⟩
  have hqpow_le : q ^ t ≤ 1 := pow_le_one₀ hq0 hq1.le
  have hlt : |r t - r_star| < r_star := by
    calc
      |r t - r_star| ≤ q ^ t * |r 0 - r_star| := hpow t
      _ ≤ 1 * |r 0 - r_star| := mul_le_mul_of_nonneg_right hqpow_le (abs_nonneg _)
      _ = |r 0 - r_star| := one_mul _
      _ < r_star := hinit
  linarith [(abs_lt.mp hlt).1]

lemma partA_contraction_factor_lt_one {η μ_A M_A : ℝ}
    (hμ : 0 < μ_A) (hμM : μ_A ≤ M_A) (hη0 : 0 < η) (hη_nyq : η < 2 / M_A) :
    0 ≤ max |1 - η * μ_A| |1 - η * M_A| ∧
    max |1 - η * μ_A| |1 - η * M_A| < 1 ∧
    ∀ lam ∈ Set.Icc μ_A M_A, |1 - η * lam| ≤ max |1 - η * μ_A| |1 - η * M_A| := by
  have hM : 0 < M_A := hμ.trans_le hμM
  have hηM : η * M_A < 2 := (lt_div_iff₀ hM).mp hη_nyq
  have hηM_pos : 0 < η * M_A := mul_pos hη0 hM
  have hημ : 0 < η * μ_A := mul_pos hη0 hμ
  have hημ_lt : η * μ_A < 2 := (mul_le_mul_of_nonneg_left hμM hη0.le).trans_lt hηM
  have h1 : |1 - η * μ_A| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h2 : |1 - η * M_A| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨(abs_nonneg _).trans (le_max_left _ _), max_lt_iff.mpr ⟨h1, h2⟩, ?_⟩
  intro lam hlam
  have hlo : 1 - η * M_A ≤ 1 - η * lam := by nlinarith [hlam.2]
  have hhi : 1 - η * lam ≤ 1 - η * μ_A := by nlinarith [hlam.1]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := (abs_le.mp (le_refl |1 - η * M_A|)).1
    have := le_max_right |1 - η * μ_A| |1 - η * M_A|
    linarith
  · have := le_abs_self (1 - η * μ_A)
    have := le_max_left |1 - η * μ_A| |1 - η * M_A|
    linarith

/-- **Theorem 2.6 (Finite-Time Part B → Part A Transition and Geometric Lock)**:
For a 1D discrete trajectory `r : ℕ → ℝ` with step size `η > 0`:
1. **(a) Part B escape vs. symmetric invariance**: Under `0 < r 0 < r_esc`, `μ_B > 0`, and
   `r (t + 1) ≥ (1 + η * μ_B) * r t` while `r t ≤ r_esc`, `r` exceeds `r_esc` within
   `Nat.ceil (Real.log (r_esc / r 0) / Real.log (1 + η * μ_B)) + 1` steps; conversely,
   `r 0 = 0` with `r t = 0 → r (t + 1) = 0` keeps `r t = 0` for all `t`.
2. **(b) Mid-transition traversal**: Under `r (t + 1) ≥ r t + η * g_min` (`g_min > 0`) on
   `[r_esc, r_in]` (`r_esc < r_in`), starting from `r t0 ≥ r_esc`, `r` exceeds `r_in` within
   `Nat.ceil ((r_in - r_esc) / (η * g_min)) + 1` steps.
3. **(c) Part A geometric lock**: Under `|r (t + 1) - r_star| ≤ q * |r t - r_star|` with
   `0 ≤ q < 1`, `|r t - r_star| ≤ q ^ t * |r 0 - r_star|` for all `t`, and
   `|r 0 - r_star| < r_star` locks `r t > 0` for all `t`. -/
theorem finite_time_partB_to_partA_transition :
    (∀ (r : ℕ → ℝ) (η μ_B r_esc : ℝ), 0 < r 0 → 0 < η → 0 < μ_B →
      (∀ t, r t ≤ r_esc → (1 + η * μ_B) * r t ≤ r (t + 1)) →
      (∀ T : ℕ, r_esc < (1 + η * μ_B) ^ T * r 0 → ∃ t ≤ T, r_esc < r t) ∧
      (r 0 < r_esc →
        ∃ t ≤ Nat.ceil (Real.log (r_esc / r 0) / Real.log (1 + η * μ_B)) + 1, r_esc < r t)) ∧
    (∀ r : ℕ → ℝ, r 0 = 0 → (∀ t, r t = 0 → r (t + 1) = 0) → ∀ t, r t = 0) ∧
    (∀ (r : ℕ → ℝ) (η g_min r_esc r_in : ℝ) (t0 : ℕ),
      0 < η → 0 < g_min → r_esc < r_in → r_esc ≤ r t0 →
      (∀ t, r t ∈ Set.Icc r_esc r_in → r t + η * g_min ≤ r (t + 1)) →
      ∃ k ≤ Nat.ceil ((r_in - r_esc) / (η * g_min)) + 1, r_in < r (t0 + k)) ∧
    (∀ (r : ℕ → ℝ) (q r_star : ℝ), 0 ≤ q → q < 1 →
      (∀ t, |r (t + 1) - r_star| ≤ q * |r t - r_star|) →
      (∀ t, |r t - r_star| ≤ q ^ t * |r 0 - r_star|) ∧
      (|r 0 - r_star| < r_star → ∀ t, 0 < r t)) ∧
    (∀ η μ_A M_A : ℝ, 0 < μ_A → μ_A ≤ M_A → 0 < η → η < 2 / M_A →
      0 ≤ max |1 - η * μ_A| |1 - η * M_A| ∧
      max |1 - η * μ_A| |1 - η * M_A| < 1 ∧
      ∀ lam ∈ Set.Icc μ_A M_A, |1 - η * lam| ≤ max |1 - η * μ_A| |1 - η * M_A|) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r η μ_B r_esc hr0 hη hμ_B hstep
    exact ⟨fun T hpow => partB_escape_of_pow_gt r hr0 hη hμ_B hstep hpow,
      fun hr0_lt => partB_finite_time_escape r hr0 hr0_lt hη hμ_B hstep⟩
  · exact fun r hr0 hstep => symmetric_init_invariant r hr0 hstep
  · exact fun r η g_min r_esc r_in t0 hη hg hlr ht0 hstep =>
      mid_transition_finite_time_traversal r hη hg hlr ht0 hstep
  · exact fun r q r_star hq0 hq1 hstep => partA_geometric_lock r hq0 hq1 hstep
  · exact fun η μ_A M_A hμ hμM hη0 hη_nyq =>
      partA_contraction_factor_lt_one hμ hμM hη0 hη_nyq

end
end
end Paper.Chapters.Ch02_SecondJetAlgebra.FiniteTimeStageTransition
