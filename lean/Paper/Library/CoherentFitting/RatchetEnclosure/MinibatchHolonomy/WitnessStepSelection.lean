module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.OneStepExpectedDescent
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.MinibatchRatchetEnclosure

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.WitnessStepSelection`

Universal `(M2)` strict sub-batch witness primitives: pigeonhole active step selection,
`2`-class softmax Lipschitz bound, and the `N = 4, C = 2` four-sample algebraic verifier.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobSq_nonneg)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure (logitProb_sum_one)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (valleyCard valleyFinset valleyAvg valleyAvgProj)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge (frobSq_mul_le)
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure (stageHiddenEval)

noncomputable section
set_option autoImplicit false


/-! ### Section 2c — Universal Non-Trivial `(M2)` Strict Sub-Batch Witnesses (`L = 1, m = ![1, 2]`) -/

/-- Monotone finite-difference bound `|Δ_h^(n+1) σ(z_star + j h)| ≤ 2^n (σ(z_star + k_* h) - σ(z_star))`. -/
private lemma jetK_abs_le_two_pow_mul_span (W : OrderKJetMotherWavelet) (z_star : ℝ) :
    ∀ n : ℕ, ∀ j : ℕ, j + (n + 1) ≤ W.k_star →
      |jetK W.σ W.h (n + 1) (z_star + (j : ℝ) * W.h)| ≤
        (2 : ℝ) ^ n * (W.σ (z_star + (W.k_star : ℝ) * W.h) - W.σ z_star) := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (W.k_star : ℝ) := by exact_mod_cast hj
    have h1 : z_star ≤ z_star + (j : ℝ) * W.h := by nlinarith [W.hh_pos]
    have h2 : z_star + (j : ℝ) * W.h ≤ z_star + (j : ℝ) * W.h + W.h := by linarith [W.hh_pos]
    have h3 : z_star + (j : ℝ) * W.h + W.h ≤ z_star + (W.k_star : ℝ) * W.h := by
      have : z_star + (j : ℝ) * W.h + W.h = z_star + ((j + 1 : ℕ) : ℝ) * W.h := by push_cast; ring
      rw [this]; nlinarith [W.hh_pos]
    have hdiff_nn : 0 ≤ W.σ (z_star + (j : ℝ) * W.h + W.h) - W.σ (z_star + (j : ℝ) * W.h) :=
      sub_nonneg.mpr (W.hσ_mono _ _ h2)
    have hlo : W.σ z_star ≤ W.σ (z_star + (j : ℝ) * W.h) := W.hσ_mono _ _ h1
    have hhi : W.σ (z_star + (j : ℝ) * W.h + W.h) ≤ W.σ (z_star + (W.k_star : ℝ) * W.h) :=
      W.hσ_mono _ _ h3
    simp only [jetK, pow_zero, one_mul, abs_of_nonneg hdiff_nn]
    linarith
  | succ n ih =>
    intro j hj
    have hrec : jetK W.σ W.h (n + 2) (z_star + (j : ℝ) * W.h) =
        jetK W.σ W.h (n + 1) (z_star + ((j + 1 : ℕ) : ℝ) * W.h) -
        jetK W.σ W.h (n + 1) (z_star + (j : ℝ) * W.h) := by
      simp only [jetK]
      rw [show z_star + (j : ℝ) * W.h + W.h = z_star + ((j + 1 : ℕ) : ℝ) * W.h by push_cast; ring]
    rw [hrec]
    have h1 := ih (j + 1) (by omega)
    have h2 := ih j (by omega)
    calc |jetK W.σ W.h (n + 1) (z_star + ((j + 1 : ℕ) : ℝ) * W.h) -
            jetK W.σ W.h (n + 1) (z_star + (j : ℝ) * W.h)|
        ≤ |jetK W.σ W.h (n + 1) (z_star + ((j + 1 : ℕ) : ℝ) * W.h)| +
          |jetK W.σ W.h (n + 1) (z_star + (j : ℝ) * W.h)| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ n * (W.σ (z_star + (W.k_star : ℝ) * W.h) - W.σ z_star) +
          (2 : ℝ) ^ n * (W.σ (z_star + (W.k_star : ℝ) * W.h) - W.σ z_star) := add_le_add h1 h2
      _ = (2 : ℝ) ^ (n + 1) * (W.σ (z_star + (W.k_star : ℝ) * W.h) - W.σ z_star) := by
          rw [pow_succ]; ring

/-- Every `W : OrderKJetMotherWavelet` with `z_star ∈ W.S_active` has strictly positive span
`0 < W.σ (z_star + k_* h) - W.σ z_star` (purely from `W.hactive_floor` and `W.hσ_mono`). -/
lemma active_span_pos (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) :
    0 < W.σ (z_star + (W.k_star : ℝ) * W.h) - W.σ z_star := by
  have hk2 := W.hk_ge_two
  have hbd := jetK_abs_le_two_pow_mul_span W z_star (W.k_star - 1) 0 (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ W.k_star), Nat.cast_zero, zero_mul, add_zero] at hbd
  have hfl := W.hactive_floor z_star hz_star
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (W.k_star - 1) := by positivity
  nlinarith [W.hκ_pos]

lemma active_span_ge_kappa (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) :
    W.κ_wave / (2 : ℝ) ^ (W.k_star - 1) ≤ W.σ (z_star + (W.k_star : ℝ) * W.h) - W.σ z_star := by
  have hk2 := W.hk_ge_two
  have hbd := jetK_abs_le_two_pow_mul_span W z_star (W.k_star - 1) 0 (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ W.k_star), Nat.cast_zero, zero_mul, add_zero] at hbd
  have hfl := W.hactive_floor z_star hz_star
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (W.k_star - 1) := by positivity
  rw [div_le_iff₀ hpow_pos]
  nlinarith

/-- Finite pigeonhole step selection: for any `K ≥ 1`, subdividing `[z_star, z_star + D]` into `K`
equal intervals yields a subinterval `[z_a, z_a + D / K]` on which `W.σ` has a strictly positive,
`W.L_σ * (D / K)`-bounded jump (100% finite, limit-free, zero IVT). -/
lemma exists_small_positive_step (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) {K : ℕ} (hK1 : 1 ≤ K) :
    let D : ℝ := (W.k_star : ℝ) * W.h
    let step_z : ℝ := D / (K : ℝ)
    ∃ z_a : ℝ, z_star ≤ z_a ∧ z_a + step_z ≤ z_star + D ∧
      0 < W.σ (z_a + step_z) - W.σ z_a ∧
      W.σ (z_a + step_z) - W.σ z_a ≤ W.L_σ * step_z := by
  intro D step_z
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hD_pos : 0 < D := mul_pos (by exact_mod_cast (by have := W.hk_ge_two; omega : 0 < W.k_star)) W.hh_pos
  have hstep_pos : 0 < step_z := div_pos hD_pos hK_pos
  have hspan_pos : 0 < W.σ (z_star + D) - W.σ z_star := active_span_pos W hz_star
  let pt : ℕ → ℝ := fun i => z_star + (i : ℝ) * step_z
  have htele : ∀ n : ℕ, ∑ i ∈ Finset.range n, (W.σ (pt (i + 1)) - W.σ (pt i)) = W.σ (pt n) - W.σ (pt 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_pos : 0 < ∑ i ∈ Finset.range K, (W.σ (pt (i + 1)) - W.σ (pt i)) := by
    rw [htele K]
    have hpt0 : pt 0 = z_star := by simp [pt]
    have hptK : pt K = z_star + D := by
      dsimp [pt, step_z]; field_simp [hK_pos.ne']
    rw [hpt0, hptK]; exact hspan_pos
  have hex : ∃ i ∈ Finset.range K, 0 < W.σ (pt (i + 1)) - W.σ (pt i) := by
    by_contra hall; push Not at hall
    have hle : ∑ i ∈ Finset.range K, (W.σ (pt (i + 1)) - W.σ (pt i)) ≤ 0 :=
      Finset.sum_nonpos hall
    linarith
  obtain ⟨i, hi_mem, hi_pos⟩ := hex
  have hi_lt : i < K := Finset.mem_range.mp hi_mem
  refine ⟨pt i, ?_, ?_, ?_, ?_⟩
  · dsimp [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) i]
  · have hi1_le : ((i + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ K)
    have h1 : pt i + step_z = z_star + ((i + 1 : ℕ) : ℝ) * step_z := by dsimp [pt]; push_cast; ring
    have h2 : (K : ℝ) * step_z = D := by dsimp [step_z]; field_simp [hK_pos.ne']
    rw [h1]; nlinarith
  · have h1 : pt i + step_z = pt (i + 1) := by dsimp [pt]; push_cast; ring
    rwa [h1]
  · have hlip := W.hσ_lip (pt i + step_z) (pt i)
    rw [show (pt i + step_z) - pt i = step_z by ring, abs_of_pos hstep_pos] at hlip
    exact (le_abs_self _).trans hlip

/-- Exact sum-of-squares coercivity floor for a `2 × 2` valley-mean matrix `[[μ_0, γ], [μ_1, γ]]`. -/
lemma two_by_two_coercivity_lower {α β γ v_max β_min : ℝ}
    (hα : |α| ≤ v_max) (hβ_pos : 0 < β_min) (hβ : β_min ≤ β) (hγ_ne : γ ≠ 0)
    (v : Fin 2 → ℝ) :
    (β_min ^ 2 * γ ^ 2 / (v_max ^ 2 + β_min ^ 2 + γ ^ 2)) * (v ⬝ᵥ v) ≤
      (1 / 2 : ℝ) * (((α + β) * v 0 + (α - β) * v 1) ^ 2 + (γ * (v 0 + v 1)) ^ 2) := by
  let s : ℝ := v 0 + v 1
  let d : ℝ := v 0 - v 1
  have hsd_v : s ^ 2 + d ^ 2 = 2 * (v ⬝ᵥ v) := by
    simp only [s, d, dotProduct, Fin.sum_univ_two]; ring
  have hlin : (α + β) * v 0 + (α - β) * v 1 = α * s + β * d := by dsimp [s, d]; ring
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ_ne
  have hα2_le : α ^ 2 ≤ v_max ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg α) hα 2
    rwa [sq_abs] at h1
  have hβ2_le : β_min ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hβ_pos.le hβ 2
  have hden_pos : 0 < α ^ 2 + β ^ 2 + γ ^ 2 := by positivity
  have hden_max_pos : 0 < v_max ^ 2 + β_min ^ 2 + γ ^ 2 := by positivity
  have hsos : β ^ 2 * γ ^ 2 * (s ^ 2 + d ^ 2) ≤
      (α ^ 2 + β ^ 2 + γ ^ 2) * ((α * s + β * d) ^ 2 + γ ^ 2 * s ^ 2) := by
    have h1 : β ^ 2 * γ ^ 2 * d ^ 2 ≤ (α ^ 2 + γ ^ 2) * ((α * s + β * d) ^ 2 + γ ^ 2 * s ^ 2) := by
      nlinarith [sq_nonneg ((α ^ 2 + γ ^ 2) * s + α * β * d)]
    have h2 : γ ^ 2 * s ^ 2 ≤ (α * s + β * d) ^ 2 + γ ^ 2 * s ^ 2 := by
      nlinarith [sq_nonneg (α * s + β * d)]
    have h3 : β ^ 2 * γ ^ 2 * s ^ 2 ≤ β ^ 2 * ((α * s + β * d) ^ 2 + γ ^ 2 * s ^ 2) := by
      nlinarith [sq_nonneg β]
    linarith
  have hratio : β_min ^ 2 * γ ^ 2 / (v_max ^ 2 + β_min ^ 2 + γ ^ 2) ≤
      β ^ 2 * γ ^ 2 / (α ^ 2 + β ^ 2 + γ ^ 2) := by
    rw [div_le_div_iff₀ hden_max_pos hden_pos]
    have hstep1 : β_min ^ 2 * (α ^ 2 + γ ^ 2) ≤ β ^ 2 * (v_max ^ 2 + γ ^ 2) := by
      nlinarith [sq_nonneg α, hα2_le, hβ2_le, hγ2_pos]
    nlinarith [hγ2_pos]
  have hv_nn : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct, Fin.sum_univ_two]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hcore : (β ^ 2 * γ ^ 2 / (α ^ 2 + β ^ 2 + γ ^ 2)) * (v ⬝ᵥ v) ≤
      (1 / 2 : ℝ) * ((α * s + β * d) ^ 2 + γ ^ 2 * s ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have h1 : β ^ 2 * γ ^ 2 * (v ⬝ᵥ v) = (1 / 2 : ℝ) * (β ^ 2 * γ ^ 2 * (s ^ 2 + d ^ 2)) := by
      rw [hsd_v]; ring
    linarith only [h1, hsos]
  calc (β_min ^ 2 * γ ^ 2 / (v_max ^ 2 + β_min ^ 2 + γ ^ 2)) * (v ⬝ᵥ v)
      ≤ (β ^ 2 * γ ^ 2 / (α ^ 2 + β ^ 2 + γ ^ 2)) * (v ⬝ᵥ v) :=
        mul_le_mul_of_nonneg_right hratio hv_nn
    _ ≤ (1 / 2 : ℝ) * ((α * s + β * d) ^ 2 + γ ^ 2 * s ^ 2) := hcore
    _ = (1 / 2 : ℝ) * (((α + β) * v 0 + (α - β) * v 1) ^ 2 + (γ * (v 0 + v 1)) ^ 2) := by
        rw [hlin]; dsimp [s]; ring

/-- Purely algebraic, limit-free 1-Lipschitz bound for 2-class softmax `logitProb`. -/
lemma logitProb_two_class_sub_le {N : ℕ} (F : LogitSpace N 2) (s₁ s₂ : Fin N) (c : Fin 2) :
    |logitProb F s₁ c - logitProb F s₂ c| ≤
      |(F s₁ 0 - F s₁ 1) - (F s₂ 0 - F s₂ 1)| := by
  have hsig : ∀ u v : ℝ,
      |1 / (1 + Real.exp (-u)) - 1 / (1 + Real.exp (-v))| ≤ |u - v| := by
    have hle : ∀ a b : ℝ, a ≤ b →
        1 / (1 + Real.exp (-b)) - 1 / (1 + Real.exp (-a)) ≤ b - a := fun a b hab => by
      have hea : 0 < Real.exp (-a) := Real.exp_pos _
      have heb : 0 < Real.exp (-b) := Real.exp_pos _
      have hda : 0 < 1 + Real.exp (-a) := by linarith
      have hdb : 0 < 1 + Real.exp (-b) := by linarith
      have hexp_diff : Real.exp (-a) - Real.exp (-b) ≤ (b - a) * Real.exp (-a) := by
        have h1 := Real.add_one_le_exp (-(b - a))
        have h2 : Real.exp (-(b - a)) * Real.exp (-a) = Real.exp (-b) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [mul_le_mul_of_nonneg_right h1 hea.le]
      have hnum : 1 / (1 + Real.exp (-b)) - 1 / (1 + Real.exp (-a)) =
          (Real.exp (-a) - Real.exp (-b)) / ((1 + Real.exp (-b)) * (1 + Real.exp (-a))) := by
        field_simp [hda.ne', hdb.ne']; ring
      rw [hnum, div_le_iff₀ (mul_pos hdb hda)]
      have hden_ge : Real.exp (-a) ≤ (1 + Real.exp (-b)) * (1 + Real.exp (-a)) := by nlinarith
      exact hexp_diff.trans (mul_le_mul_of_nonneg_left hden_ge (sub_nonneg.mpr hab))
    intro u v
    rcases le_total u v with huv | hvu
    · have hmono : 1 / (1 + Real.exp (-u)) ≤ 1 / (1 + Real.exp (-v)) := by
        have h1 : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
        have h2 : 0 < 1 + Real.exp (-v) := by positivity
        exact one_div_le_one_div_of_le h2 (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub]
      exact hle u v huv
    · have hmono : 1 / (1 + Real.exp (-v)) ≤ 1 / (1 + Real.exp (-u)) := by
        have h1 : Real.exp (-u) ≤ Real.exp (-v) := Real.exp_le_exp.mpr (by linarith)
        have h2 : 0 < 1 + Real.exp (-u) := by positivity
        exact one_div_le_one_div_of_le h2 (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hle v u hvu
  have hp0 : ∀ s : Fin N, logitProb F s 0 = 1 / (1 + Real.exp (-(F s 0 - F s 1))) := fun s => by
    unfold logitProb
    simp only [Fin.sum_univ_two]
    have he0 : 0 < Real.exp (F s 0) := Real.exp_pos _
    have hsum : 0 < Real.exp (F s 0) + Real.exp (F s 1) := by positivity
    have hden : 0 < 1 + Real.exp (-(F s 0 - F s 1)) := by positivity
    rw [div_eq_div_iff hsum.ne' hden.ne']
    have hmul : Real.exp (F s 0) * Real.exp (-(F s 0 - F s 1)) = Real.exp (F s 1) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hp1 : ∀ s : Fin N, logitProb F s 1 = 1 - logitProb F s 0 := fun s => by
    have h := logitProb_sum_one (by omega : 1 ≤ 2) F s
    simp only [Fin.sum_univ_two] at h
    linarith
  fin_cases c
  · change |logitProb F s₁ 0 - logitProb F s₂ 0| ≤ _
    rw [hp0 s₁, hp0 s₂]
    exact hsig (F s₁ 0 - F s₁ 1) (F s₂ 0 - F s₂ 1)
  · change |logitProb F s₁ 1 - logitProb F s₂ 1| ≤ _
    rw [hp1 s₁, hp1 s₂, show (1 - logitProb F s₁ 0) - (1 - logitProb F s₂ 0) =
      -(logitProb F s₁ 0 - logitProb F s₂ 0) by ring, abs_neg, hp0 s₁, hp0 s₂]
    exact hsig (F s₁ 0 - F s₁ 1) (F s₂ 0 - F s₂ 1)

abbrev witnessM : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 2

def witnessY : Fin 4 → Fin 2 := fun s => if s.val < 2 then 0 else 1

def witnessS (n : ℕ) : Finset (Fin 4) :=
  if n % 2 = 1 then {(0 : Fin 4), (2 : Fin 4)} else {(1 : Fin 4), (3 : Fin 4)}

def witnessU : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun s r =>
  if r = 0 then (if s.val < 2 then 1 / Real.sqrt 2 else 0)
  else (if s.val < 2 then 0 else 1 / Real.sqrt 2)

lemma witnessY_filter_0 :
    (Finset.univ.filter fun s : Fin 4 => witnessY s = witnessY 0) = {(0 : Fin 4), (1 : Fin 4)} := by
  decide

lemma witnessY_filter_1 :
    (Finset.univ.filter fun s : Fin 4 => witnessY s = witnessY 1) = {(0 : Fin 4), (1 : Fin 4)} := by
  decide

lemma witnessY_filter_2 :
    (Finset.univ.filter fun s : Fin 4 => witnessY s = witnessY 2) = {(2 : Fin 4), (3 : Fin 4)} := by
  decide

lemma witnessY_filter_3 :
    (Finset.univ.filter fun s : Fin 4 => witnessY s = witnessY 3) = {(2 : Fin 4), (3 : Fin 4)} := by
  decide

lemma witnessY_valleyCard (c : Fin 2) : valleyCard witnessY c = 2 := by
  fin_cases c <;> decide

lemma witnessS_mem (n : ℕ) :
    witnessS n ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 := by
  unfold witnessS
  split_ifs <;> decide

lemma witnessS_strat (n : ℕ) (c : Fin 2) :
    (((witnessS n).filter fun s => witnessY s = c).card : ℝ) / (2 : ℝ) =
      (valleyCard witnessY c : ℝ) / (4 : ℝ) := by
  rw [witnessY_valleyCard c]
  unfold witnessS
  split_ifs
  · fin_cases c
    · change ((({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)).filter fun s => witnessY s = 0).card : ℝ) / 2 = (2 : ℝ) / 4
      rw [show (({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)).filter fun s => witnessY s = 0).card = 1 by decide]
      norm_num
    · change ((({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)).filter fun s => witnessY s = 1).card : ℝ) / 2 = (2 : ℝ) / 4
      rw [show (({(0 : Fin 4), (2 : Fin 4)} : Finset (Fin 4)).filter fun s => witnessY s = 1).card = 1 by decide]
      norm_num
  · fin_cases c
    · change ((({(1 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)).filter fun s => witnessY s = 0).card : ℝ) / 2 = (2 : ℝ) / 4
      rw [show (({(1 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)).filter fun s => witnessY s = 0).card = 1 by decide]
      norm_num
    · change ((({(1 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)).filter fun s => witnessY s = 1).card : ℝ) / 2 = (2 : ℝ) / 4
      rw [show (({(1 : Fin 4), (3 : Fin 4)} : Finset (Fin 4)).filter fun s => witnessY s = 1).card = 1 by decide]
      norm_num

lemma witnessU_ortho : witnessUᵀ * witnessU = 1 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hU2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
    rw [← sq, inv_pow, hsq2]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessU, Matrix.mul_apply, Fin.sum_univ_four]
  · exact hU2
  · exact hU2


end
end Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
