module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# SpacetimeClosure.Core: Context Dirichlet Energy & Polysemous CE Equilibrium
-/

@[expose] public section

namespace Paper.Library.CoherentFitting.SpacetimeClosure.Core.FrequencyLaplacianSelfRegulation

set_option autoImplicit false

open scoped BigOperators

/-! ### Section 1: Data-Laplacian Context Cancellation & Two-Sided Spectral Bracket -/

/-- Context-weighted mean gradient `E_π[g]` over a finite context set `V`. -/
def ctxMean {V : Type*} [Fintype V] {d : ℕ} (π : V → ℝ) (g : V → Fin d → ℝ) : Fin d → ℝ :=
  fun j => ∑ c : V, π c * g c j

/-- Context-weighted second moment `E_π[‖g‖₂²]` over `V`. -/
def ctxSecondMoment {V : Type*} [Fintype V] {d : ℕ} (π : V → ℝ) (g : V → Fin d → ℝ) : ℝ :=
  ∑ c : V, π c * ∑ j : Fin d, (g c j) ^ 2

/-- Context-weighted gradient variance `E_π[‖g - E_π[g]‖₂²]` over `V`. -/
def ctxVariance {V : Type*} [Fintype V] {d : ℕ} (π : V → ℝ) (g : V → Fin d → ℝ) : ℝ :=
  ∑ c : V, π c * ∑ j : Fin d, (g c j - ctxMean π g j) ^ 2

/-- Graph Dirichlet energy `(1 / 2) ∑_{c, c'} W(c, c') ‖g(c) - g(c')‖₂²`. -/
noncomputable def dirichletEnergy {V : Type*} [Fintype V] {d : ℕ}
    (W : V → V → ℝ) (g : V → Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ c : V, ∑ c' : V, W c c' * ∑ j : Fin d, (g c j - g c' j) ^ 2

/-- Exact Pythagorean variance decomposition `E_π[‖g‖₂²] = ‖E_π[g]‖₂² + Var_π(g)`. -/
theorem ctx_pythagorean_variance_identity {V : Type*} [Fintype V] {d : ℕ}
    (π : V → ℝ) (hπ_sum : ∑ c : V, π c = 1) (g : V → Fin d → ℝ) :
    ctxSecondMoment π g = (∑ j : Fin d, (ctxMean π g j) ^ 2) + ctxVariance π g := by
  have hSecond : ctxSecondMoment π g = ∑ j : Fin d, ∑ c : V, π c * (g c j) ^ 2 := by
    unfold ctxSecondMoment
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hVar : ctxVariance π g =
      ∑ j : Fin d, ((∑ c : V, π c * (g c j) ^ 2) - (ctxMean π g j) ^ 2) := by
    unfold ctxVariance
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexpand : ∀ c : V, π c * (g c j - ctxMean π g j) ^ 2 =
        (π c * (g c j) ^ 2 - 2 * ctxMean π g j * (π c * g c j)) +
          π c * (ctxMean π g j) ^ 2 := fun _ => by ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [hπ_sum]
    unfold ctxMean
    ring
  rw [hSecond, hVar, Finset.sum_sub_distrib]
  ring

/-- Translation invariance of the graph Dirichlet energy (`L 1 = 0`). -/
theorem dirichletEnergy_shift_invariant {V : Type*} [Fintype V] {d : ℕ}
    (W : V → V → ℝ) (g : V → Fin d → ℝ) (v : Fin d → ℝ) :
    dirichletEnergy W (fun c j => g c j - v j) = dirichletEnergy W g := by
  simp only [dirichletEnergy, sub_sub_sub_cancel_right]

lemma ctxAlignmentSq_eq_one_sub {V : Type*} [Fintype V] {d : ℕ} (π : V → ℝ) (g : V → Fin d → ℝ)
    (hπ_sum : ∑ c : V, π c = 1) (hE : 0 < ctxSecondMoment π g) :
    (∑ j : Fin d, (ctxMean π g j) ^ 2) / ctxSecondMoment π g =
      1 - ctxVariance π g / ctxSecondMoment π g := by
  have hnum : (∑ j : Fin d, (ctxMean π g j) ^ 2) = ctxSecondMoment π g - ctxVariance π g := by
    linarith [ctx_pythagorean_variance_identity π hπ_sum g]
  rw [hnum, sub_div, div_self (ne_of_gt hE)]

/-- **Theorem E1 (Exact Two-Sided Data-Laplacian Spectral Bracket for Context Cancellation)**. -/
theorem two_sided_laplacian_cancellation_bracket {V : Type*} [Fintype V] {d : ℕ}
    (π : V → ℝ) (W : V → V → ℝ) (g : V → Fin d → ℝ) (lam1 lamMax : ℝ)
    (hπ_sum : ∑ c : V, π c = 1) (hE : 0 < ctxSecondMoment π g)
    (hlam1 : 0 < lam1) (hlam_le : lam1 ≤ lamMax)
    (hRayleigh : lam1 * ctxVariance π g ≤ dirichletEnergy W g ∧
      dirichletEnergy W g ≤ lamMax * ctxVariance π g) :
    1 - dirichletEnergy W g / (lam1 * ctxSecondMoment π g) ≤
        (∑ j : Fin d, (ctxMean π g j) ^ 2) / ctxSecondMoment π g ∧
      (∑ j : Fin d, (ctxMean π g j) ^ 2) / ctxSecondMoment π g ≤
        1 - dirichletEnergy W g / (lamMax * ctxSecondMoment π g) := by
  have hlamMax : 0 < lamMax := lt_of_lt_of_le hlam1 hlam_le
  rw [ctxAlignmentSq_eq_one_sub π g hπ_sum hE]
  constructor
  · have hdiv := div_le_div_of_nonneg_right hRayleigh.1 (le_of_lt (mul_pos hlam1 hE))
    rw [mul_div_mul_left _ _ (ne_of_gt hlam1)] at hdiv
    linarith
  · have hdiv := div_le_div_of_nonneg_right hRayleigh.2 (le_of_lt (mul_pos hlamMax hE))
    rw [mul_div_mul_left _ _ (ne_of_gt hlamMax)] at hdiv
    linarith

lemma dirichletEnergy_le_of_edge_lipschitz {V : Type*} [Fintype V] {d k : ℕ}
    (W : V → V → ℝ) (g : V → Fin d → ℝ) (coord : V → Fin k → ℝ) (M : ℝ)
    (hW : ∀ c c' : V, 0 ≤ W c c')
    (hLip : ∀ c c' : V, 0 < W c c' →
      (∑ j : Fin d, (g c j - g c' j) ^ 2) ≤ M ^ 2 * ∑ a : Fin k, (coord c a - coord c' a) ^ 2) :
    dirichletEnergy W g ≤ M ^ 2 * dirichletEnergy W coord := by
  unfold dirichletEnergy
  have hsum : ∑ c : V, ∑ c' : V, W c c' * ∑ j : Fin d, (g c j - g c' j) ^ 2 ≤
      M ^ 2 * ∑ c : V, ∑ c' : V, W c c' * ∑ a : Fin k, (coord c a - coord c' a) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ => ?_
    rcases eq_or_lt_of_le (hW c c') with hzero | hpos
    · simp [← hzero]
    · linarith [mul_le_mul_of_nonneg_left (hLip c c' hpos) (le_of_lt hpos)]
  linarith

/-- **Corollary E1(a) (Monosemous Poincaré–Cross-Hessian Coherence)**: narrow valley `⟹ ρ² ≈ 1`. -/
theorem monosemous_poincare_coherence {V : Type*} [Fintype V] {d k : ℕ}
    (π : V → ℝ) (W : V → V → ℝ) (g : V → Fin d → ℝ) (coord : V → Fin k → ℝ) (lam1 M : ℝ)
    (hπ_sum : ∑ c : V, π c = 1) (hW : ∀ c c' : V, 0 ≤ W c c')
    (hE : 0 < ctxSecondMoment π g) (hlam1 : 0 < lam1)
    (hPoincare : lam1 * ctxVariance π g ≤ dirichletEnergy W g)
    (hLip : ∀ c c' : V, 0 < W c c' →
      (∑ j : Fin d, (g c j - g c' j) ^ 2) ≤ M ^ 2 * ∑ a : Fin k, (coord c a - coord c' a) ^ 2) :
    1 - (M ^ 2 * dirichletEnergy W coord) / (lam1 * ctxSecondMoment π g) ≤
      (∑ j : Fin d, (ctxMean π g j) ^ 2) / ctxSecondMoment π g := by
  have hChain := le_trans hPoincare (dirichletEnergy_le_of_edge_lipschitz W g coord M hW hLip)
  have hdiv := div_le_div_of_nonneg_right hChain (le_of_lt (mul_pos hlam1 hE))
  rw [mul_div_mul_left _ _ (ne_of_gt hlam1), ctxAlignmentSq_eq_one_sub π g hπ_sum hE] at *
  linarith

/-- **Corollary E1(b) (Polysemous Reverse-Poincaré Cancellation)**: conflicting contexts `⟹ ρ² ≤ ε`. -/
theorem polysemous_reverse_poincare_cancellation {V : Type*} [Fintype V] {d : ℕ}
    (π : V → ℝ) (W : V → V → ℝ) (g : V → Fin d → ℝ) (lamMax ε : ℝ)
    (hπ_sum : ∑ c : V, π c = 1) (hE : 0 < ctxSecondMoment π g) (hlamMax : 0 < lamMax)
    (hUpper : dirichletEnergy W g ≤ lamMax * ctxVariance π g)
    (hConflict : (1 - ε) * lamMax * ctxSecondMoment π g ≤ dirichletEnergy W g) :
    (∑ j : Fin d, (ctxMean π g j) ^ 2) / ctxSecondMoment π g ≤ ε := by
  have hChain : (1 - ε) * (lamMax * ctxSecondMoment π g) ≤ lamMax * ctxVariance π g := by linarith
  have hDenom : 0 < lamMax * ctxSecondMoment π g := mul_pos hlamMax hE
  have hdiv := div_le_div_of_nonneg_right hChain (le_of_lt hDenom)
  rw [mul_div_cancel_right₀ _ (ne_of_gt hDenom), mul_div_mul_left _ _ (ne_of_gt hlamMax)] at hdiv
  rw [ctxAlignmentSq_eq_one_sub π g hπ_sum hE]
  linarith

/-! ### Section 2: Polysemous Softmax Cross-Entropy Finite Log-Odds Equilibrium (`λ_w = 0`) -/

/-- Centered log-odds equilibrium `z*_y = log q_y - (1 / C) ∑_c log q_c` on `1^⊥`. -/
noncomputable def polysemousEqLogit {C : ℕ} (q : Fin C → ℝ) (y : Fin C) : ℝ :=
  Real.log (q y) - (∑ c : Fin C, Real.log (q c)) / (C : ℝ)

/-- Softmax predictive distribution `softmax(z)_y = exp(z_y) / ∑_c exp(z_c)`. -/
noncomputable def softmax {C : ℕ} (z : Fin C → ℝ) (y : Fin C) : ℝ :=
  Real.exp (z y) / ∑ c : Fin C, Real.exp (z c)

/-- **Theorem E2A(a)**: `polysemousEqLogit q` lies in the zero-sum subspace `1^⊥`. -/
theorem polysemousEqLogit_sum_zero {C : ℕ} (hC : 0 < C) (q : Fin C → ℝ) :
    ∑ y : Fin C, polysemousEqLogit q y = 0 := by
  unfold polysemousEqLogit
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hC_ne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hC)
  field_simp [hC_ne]
  ring

/-- **Theorem E2A(b)**: `softmax (polysemousEqLogit q) = q` identically at finite norm. -/
theorem softmax_polysemousEqLogit_eq {C : ℕ} (q : Fin C → ℝ)
    (hq_pos : ∀ y : Fin C, 0 < q y) (hq_sum : ∑ y : Fin C, q y = 1) (y : Fin C) :
    softmax (polysemousEqLogit q) y = q y := by
  unfold softmax polysemousEqLogit
  set μ : ℝ := (∑ c : Fin C, Real.log (q c)) / (C : ℝ)
  have hexp : ∀ c : Fin C, Real.exp (Real.log (q c) - μ) = q c / Real.exp μ := fun c => by
    rw [Real.exp_sub, Real.exp_log (hq_pos c)]
  simp_rw [hexp, ← Finset.sum_div, hq_sum]
  have hμ_ne : Real.exp μ ≠ 0 := Real.exp_ne_zero μ
  field_simp [hμ_ne]

/-- **Theorem E2A(c)**: Pure algebraic Gibbs/KL global optimality of `q` for polysemous softmax CE. -/
theorem polysemous_ce_global_minimizer {C : ℕ} (q : Fin C → ℝ)
    (hq_pos : ∀ y : Fin C, 0 < q y) (hq_sum : ∑ y : Fin C, q y = 1) (z : Fin C → ℝ) :
    -(∑ y : Fin C, q y * Real.log (q y)) ≤ -(∑ y : Fin C, q y * Real.log (softmax z y)) := by
  have hUniv : (Finset.univ : Finset (Fin C)).Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hzero : ∑ y : Fin C, q y = 0 := by simp [hEmpty]
    linarith
  have hZ_pos : 0 < ∑ c : Fin C, Real.exp (z c) :=
    Finset.sum_pos (fun c _ => Real.exp_pos (z c)) hUniv
  have hsoft_pos : ∀ y : Fin C, 0 < softmax z y := fun y => div_pos (Real.exp_pos (z y)) hZ_pos
  have hsoft_sum : ∑ y : Fin C, softmax z y = 1 := by
    unfold softmax
    rw [← Finset.sum_div, div_self (ne_of_gt hZ_pos)]
  have hpt : ∀ y : Fin C,
      q y * Real.log (softmax z y) - q y * Real.log (q y) ≤ softmax z y - q y := by
    intro y
    have hq_ne : q y ≠ 0 := ne_of_gt (hq_pos y)
    have hexp := Real.add_one_le_exp (Real.log (softmax z y / q y))
    rw [Real.exp_log (div_pos (hsoft_pos y) (hq_pos y))] at hexp
    have hlog_le : Real.log (softmax z y / q y) ≤ softmax z y / q y - 1 := by linarith
    have hdiff : q y * Real.log (softmax z y) - q y * Real.log (q y) =
        q y * Real.log (softmax z y / q y) := by
      rw [Real.log_div (ne_of_gt (hsoft_pos y)) hq_ne]
      ring
    rw [hdiff]
    have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt (hq_pos y))
    have hcancel : q y * (softmax z y / q y - 1) = softmax z y - q y := by field_simp [hq_ne]
    linarith
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt y
  simp_rw [Finset.sum_sub_distrib] at hsum
  linarith [hsum, hsoft_sum, hq_sum]

/-- **Theorem E2A(d)**: Finite norm bound `∑_y (polysemousEqLogit q y)² ≤ C (log(q_max / q_min))²`. -/
theorem polysemousEqLogit_norm_sq_le {C : ℕ} (q : Fin C → ℝ) (qMin qMax : ℝ)
    (hqMin_pos : 0 < qMin) (hq_ge : ∀ y : Fin C, qMin ≤ q y) (hq_le : ∀ y : Fin C, q y ≤ qMax) :
    ∑ y : Fin C, (polysemousEqLogit q y) ^ 2 ≤ (C : ℝ) * (Real.log (qMax / qMin)) ^ 2 := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simp
  · have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
    have hqMax_pos : 0 < qMax := lt_of_lt_of_le hqMin_pos (le_trans (hq_ge ⟨0, hC⟩) (hq_le ⟨0, hC⟩))
    have hlog_lo : ∀ c : Fin C, Real.log qMin ≤ Real.log (q c) := fun c =>
      Real.log_le_log hqMin_pos (hq_ge c)
    have hlog_hi : ∀ c : Fin C, Real.log (q c) ≤ Real.log qMax := fun c =>
      Real.log_le_log (lt_of_lt_of_le hqMin_pos (hq_ge c)) (hq_le c)
    have hconst : ∀ r : ℝ, (∑ _c : Fin C, r) = (C : ℝ) * r := fun r => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmean_lo : Real.log qMin ≤ (∑ c : Fin C, Real.log (q c)) / (C : ℝ) := by
      rw [le_div_iff₀ hC_pos, mul_comm, ← hconst]
      exact Finset.sum_le_sum fun c _ => hlog_lo c
    have hmean_hi : (∑ c : Fin C, Real.log (q c)) / (C : ℝ) ≤ Real.log qMax := by
      rw [div_le_iff₀ hC_pos, mul_comm, ← hconst]
      exact Finset.sum_le_sum fun c _ => hlog_hi c
    rw [← hconst]
    refine Finset.sum_le_sum fun y _ => sq_le_sq.mpr (le_trans ?_ (le_abs_self _))
    rw [abs_le, Real.log_div (ne_of_gt hqMax_pos) (ne_of_gt hqMin_pos)]
    unfold polysemousEqLogit
    exact ⟨by linarith [hlog_lo y, hmean_hi], by linarith [hlog_hi y, hmean_lo]⟩

/-- Uniform conflicting contexts (`q_max = q_min`) collapse `polysemousEqLogit q` to `0`. -/
theorem polysemousEqLogit_eq_zero_of_uniform {C : ℕ} (q : Fin C → ℝ) (qMin qMax : ℝ)
    (hqMin_pos : 0 < qMin) (hq_ge : ∀ y : Fin C, qMin ≤ q y) (hq_le : ∀ y : Fin C, q y ≤ qMax)
    (hUnif : qMax = qMin) (y : Fin C) :
    polysemousEqLogit q y = 0 := by
  have hsum := polysemousEqLogit_norm_sq_le q qMin qMax hqMin_pos hq_ge hq_le
  rw [hUnif, div_self (ne_of_gt hqMin_pos), Real.log_one] at hsum
  have hle : (polysemousEqLogit q y) ^ 2 ≤ ∑ c : Fin C, (polysemousEqLogit q c) ^ 2 :=
    Finset.single_le_sum (fun c _ => sq_nonneg _) (Finset.mem_univ y)
  have hrhs : (C : ℝ) * (0 : ℝ) ^ 2 = 0 := by ring
  exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))

/-! ### Section 3: Finite-Horizon Frequency Cancellation & Inverted-U Self-Regulation -/

/-- Exact geometric-series envelope for mini-batch CE-SGD restoring directions (`λ_w = 0`). -/
theorem minibatch_frequency_cancelled_exact_envelope
    (eSq : ℕ → ℝ) (η p μ B σSq : ℝ) (hμ : 0 < μ) (hB : 0 < B) (hstep : η * p * μ ≤ 1)
    (hrec : ∀ t : ℕ, eSq (t + 1) ≤ (1 - η * p * μ) ^ 2 * eSq t + (η ^ 2 * p / B) * σSq)
    (T : ℕ) :
    eSq T ≤ (1 - η * p * μ) ^ (2 * T) * eSq 0 +
      (η * σSq) / (B * μ * (2 - η * p * μ)) * (1 - (1 - η * p * μ) ^ (2 * T)) := by
  set a : ℝ := η * p * μ
  set C : ℝ := (η * σSq) / (B * μ * (2 - a))
  have h2a_ne : 2 - η * p * μ ≠ 0 := ne_of_gt (by linarith)
  have hCancel : (η ^ 2 * p / B) * σSq = (1 - (1 - a) ^ 2) * C := by
    dsimp [C, a]
    field_simp [ne_of_gt hB, ne_of_gt hμ, h2a_ne]
    ring
  induction T with
  | zero => simp
  | succ t ih =>
    calc
      eSq (t + 1) ≤ (1 - a) ^ 2 * eSq t + (η ^ 2 * p / B) * σSq := hrec t
      _ ≤ (1 - a) ^ 2 * ((1 - a) ^ (2 * t) * eSq 0 + C * (1 - (1 - a) ^ (2 * t))) +
            (1 - (1 - a) ^ 2) * C := by
        rw [hCancel]
        linarith [mul_le_mul_of_nonneg_left ih (sq_nonneg (1 - a))]
      _ = (1 - a) ^ (2 * (t + 1)) * eSq 0 + C * (1 - (1 - a) ^ (2 * (t + 1))) := by
        rw [Nat.mul_succ, pow_add]
        ring

end Paper.Library.CoherentFitting.SpacetimeClosure.Core.FrequencyLaplacianSelfRegulation

end
