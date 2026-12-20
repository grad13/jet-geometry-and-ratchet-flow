module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
public import Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic

/-!
# `Paper.Library.RatchetFlow.ConesAndBregman.MarginQuenchingClass`

Explicit **Bregman–Margin Self-Regulating Loss** axiom (`BregmanMarginSelfRegulatingLoss`)
parameterized by an explicit margin functional `margin : (I → ℝ) → ℝ` and extending
`BregmanMarginLoss` with an explicit non-increasing quenching profile (`ψ_quench`), finite-window
target (`ε_cap`, `M_cap`), and single-cutoff margin attainability (`hmargin_attains_cap`). This
separates margin-quenching classification losses (binary logistic / DPO and `K`-way InfoNCE /
softmax CE) from quadratic MSE (`mseLoss`), which satisfies `BregmanMarginLoss` yet fails
`BregmanMarginSelfRegulatingLoss`.
-/

@[expose] public section
namespace Paper.Library.RatchetFlow.ConesAndBregman.MarginQuenchingClass

open Matrix
open scoped BigOperators
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss

noncomputable section
set_option autoImplicit false

/-! ### Section 1: Explicit Margin-Quenching Axiom (`BregmanMarginSelfRegulatingLoss`) -/

/-- Coordinate-free limit-purged **Bregman–Margin Self-Regulating Loss** parameterized by a
fixed margin functional `margin : (I → ℝ) → ℝ` and extending `BregmanMarginLoss I` with:
- `ψ_quench`, `hψ_nonneg`, `hψ_anti`, `hgrad_le_ψ`: explicit nonnegative non-increasing
  quenching profile dominating the squared gradient norm at every logit vector `z`;
- `ε_cap`, `M_cap`, `hε_cap_pos`, `hψ_at_cap`: explicit finite-window target `(ε_cap, M_cap)`
  with `0 < ε_cap` and `ψ_quench M_cap ≤ ε_cap`;
- `hmargin_attains_cap`: single-cutoff margin attainability `∃ z, M_cap ≤ margin z`
  (ruling out vacuous caps above the margin range). -/
structure BregmanMarginSelfRegulatingLoss (I : Type*) [Fintype I]
    (margin : (I → ℝ) → ℝ) extends BregmanMarginLoss I where
  ψ_quench : ℝ → ℝ
  hψ_nonneg : ∀ r : ℝ, 0 ≤ ψ_quench r
  hψ_anti : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ → ψ_quench r₂ ≤ ψ_quench r₁
  hgrad_le_ψ : ∀ z : I → ℝ, (∑ i : I, (grad z i) ^ 2) ≤ ψ_quench (margin z)
  ε_cap : ℝ
  M_cap : ℝ
  hε_cap_pos : 0 < ε_cap
  hψ_at_cap : ψ_quench M_cap ≤ ε_cap
  hmargin_attains_cap : ∃ z : I → ℝ, M_cap ≤ margin z

/-! ### Section 2: Stopping Dichotomy & Trajectory Margin-Quenching Bridge -/

/-- Pure-loss explicit-profile and attainable finite-window gradient quenching for any
`BregmanMarginSelfRegulatingLoss`. -/
theorem bregmanMarginSelfRegulating_grad_quenching {I : Type*} [Fintype I]
    {margin : (I → ℝ) → ℝ} (B : BregmanMarginSelfRegulatingLoss I margin) :
    (∀ M : ℝ, ∀ z : I → ℝ, M ≤ margin z →
      0 ≤ B.ψ_quench M ∧ (∑ i : I, (B.grad z i) ^ 2) ≤ B.ψ_quench M) ∧
    (0 < B.ε_cap ∧ (∃ z : I → ℝ, B.M_cap ≤ margin z) ∧
      ∀ z : I → ℝ, B.M_cap ≤ margin z → (∑ i : I, (B.grad z i) ^ 2) ≤ B.ε_cap) :=
  ⟨fun M z hz => ⟨B.hψ_nonneg M, (B.hgrad_le_ψ z).trans (B.hψ_anti hz)⟩,
    B.hε_cap_pos, B.hmargin_attains_cap, fun z hz =>
      ((B.hgrad_le_ψ z).trans (B.hψ_anti hz)).trans B.hψ_at_cap⟩

/-- Adjoint Cauchy–Schwarz pullback bound: if `‖J(ϑ) g‖² ≤ L ‖g‖²` for `g = J^*(ϑ) w` with
`0 ≤ L`, then `‖J^*(ϑ) w‖² ≤ L ‖w‖²`. -/
private lemma adjoint_pullback_sq_le {P I : Type*} [Fintype P] [Fintype I]
    {J : (P → ℝ) → (P → ℝ) → (I → ℝ)} {Jstar : (P → ℝ) → (I → ℝ) → (P → ℝ)}
    (hadj : ∀ (ϑ v : P → ℝ) (w : I → ℝ), dotProduct (J ϑ v) w = dotProduct v (Jstar ϑ w))
    {ϑ : P → ℝ} {w : I → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hop : dotProduct (J ϑ (Jstar ϑ w)) (J ϑ (Jstar ϑ w)) ≤
      L * dotProduct (Jstar ϑ w) (Jstar ϑ w)) :
    (∑ p : P, (Jstar ϑ w p) ^ 2) ≤ L * (∑ i : I, (w i) ^ 2) := by
  set g := Jstar ϑ w
  have hgg_eq : (∑ p : P, (g p) ^ 2) = dotProduct g g :=
    Finset.sum_congr rfl fun p _ => sq (g p)
  have hgg_nn : 0 ≤ dotProduct g g := Finset.sum_nonneg fun p _ => mul_self_nonneg (g p)
  have hww_nn : 0 ≤ ∑ i : I, (w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  rw [hgg_eq]
  rcases hgg_nn.eq_or_lt with hzero | hpos
  · rw [← hzero]; positivity
  · have hadj_gg : dotProduct g g = ∑ i : I, (J ϑ g i) * (w i) := (hadj ϑ g w).symm
    have hcs : (dotProduct g g) ^ 2 ≤
        (∑ i : I, (J ϑ g i) ^ 2) * (∑ i : I, (w i) ^ 2) := by
      rw [hadj_gg]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => J ϑ g i) w
    have hJg_eq : (∑ i : I, (J ϑ g i) ^ 2) = dotProduct (J ϑ g) (J ϑ g) :=
      Finset.sum_congr rfl fun i _ => sq (J ϑ g i)
    rw [hJg_eq] at hcs
    have hmul : (dotProduct g g) ^ 2 ≤ (L * dotProduct g g) * (∑ i : I, (w i) ^ 2) :=
      hcs.trans (mul_le_mul_of_nonneg_right hop hww_nn)
    nlinarith

/-- Core coordinate-free simplicity stopping dichotomy for any `BregmanMarginLoss`. -/
theorem bregman_simplicity_stopping_core {P I : Type*} [Fintype P] [Fintype I]
    (B : BregmanMarginLoss I) (Φ : (P → ℝ) → (I → ℝ)) (J : (P → ℝ) → (P → ℝ) → (I → ℝ))
    (Jstar : (P → ℝ) → (I → ℝ) → (P → ℝ)) (θ : ℕ → P → ℝ) (T : ℕ) {η Λ_1 c_act ε_goal : ℝ}
    (hη : 0 < η) (hc : 0 < c_act) (hstep : η * (B.L_smooth * Λ_1) ≤ 1)
    (hadj : ∀ (ϑ v : P → ℝ) (w : I → ℝ), dotProduct (J ϑ v) w = dotProduct v (Jstar ϑ w))
    (htraj : ∀ t < T, ε_goal < B.loss (Φ (θ t)) →
      let g_t := Jstar (θ t) (B.grad (Φ (θ t)))
      let r_t := Φ (θ (t + 1)) - Φ (θ t) + η • J (θ t) g_t
      θ (t + 1) = θ t - η • g_t ∧
      dotProduct (J (θ t) g_t) (J (θ t) g_t) ≤ Λ_1 * dotProduct g_t g_t ∧
      |dotProduct (B.grad (Φ (θ t))) r_t| ≤ (η / 16) * dotProduct g_t g_t ∧
      B.L_smooth * dotProduct r_t r_t ≤ (η / 24) * dotProduct g_t g_t ∧
      c_act ≤ dotProduct g_t g_t) :
    let Δ_drop := (η / 8) * c_act
    0 < Δ_drop ∧ ((∃ t ≤ T, B.loss (Φ (θ t)) ≤ ε_goal) ∨
      B.loss (Φ (θ T)) ≤ B.loss (Φ (θ 0)) - (T : ℝ) * Δ_drop) ∧
    (B.loss (Φ (θ 0)) - ε_goal ≤ (T : ℝ) * Δ_drop → ∃ t ≤ T, B.loss (Φ (θ t)) ≤ ε_goal) ∧
    (∀ (t_star : ℕ), (∀ t ≥ t_star, θ (t + 1) = θ t) → ∀ t ≥ t_star, θ t = θ t_star) ∧
    (∀ (v : P → ℝ) (t : ℕ), t < T → ε_goal < B.loss (Φ (θ t)) → J (θ t) v = 0 →
      dotProduct v (θ (t + 1)) = dotProduct v (θ t)) := by
  intro Δ_drop
  have hΔ_pos : 0 < Δ_drop := by
    dsimp [Δ_drop]
    positivity
  have hdich : (∃ t ≤ T, B.loss (Φ (θ t)) ≤ ε_goal) ∨
      B.loss (Φ (θ T)) ≤ B.loss (Φ (θ 0)) - (T : ℝ) * Δ_drop := by
    by_cases hex : ∃ t ≤ T, B.loss (Φ (θ t)) ≤ ε_goal
    · exact Or.inl hex
    · right; push Not at hex
      have hone : ∀ t ∈ Finset.range T, B.loss (Φ (θ (t + 1))) - B.loss (Φ (θ t)) ≤ -Δ_drop :=
        fun t ht => by
          have ht_lt : t < T := Finset.mem_range.mp ht
          obtain ⟨_, hop, hrem_lin, hrem_quad, hcoerc⟩ := htraj t ht_lt (hex t ht_lt.le)
          set g := Jstar (θ t) (B.grad (Φ (θ t)))
          set r := Φ (θ (t + 1)) - Φ (θ t) + η • J (θ t) g
          set u := Φ (θ (t + 1)) - Φ (θ t)
          have hu_eq : u = -(η • J (θ t) g) + r := by
            dsimp [u, r]
            abel
          have hgg_nn : 0 ≤ dotProduct g g := Finset.sum_nonneg fun p _ => mul_self_nonneg (g p)
          have hbreg := B.bregman_quad_upper (Φ (θ t)) u
          rw [add_sub_cancel (Φ (θ t)) (Φ (θ (t + 1)))] at hbreg
          have hgrad_u : dotProduct (B.grad (Φ (θ t))) u =
              -η * dotProduct g g + dotProduct (B.grad (Φ (θ t))) r := by
            rw [hu_eq, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul,
              dotProduct_comm (B.grad (Φ (θ t))) (J (θ t) g),
              hadj (θ t) g (B.grad (Φ (θ t)))]; ring
          have hu_sq : dotProduct u u ≤
              (3 / 2 : ℝ) * η ^ 2 * dotProduct (J (θ t) g) (J (θ t) g) + 3 * dotProduct r r := by
            rw [hu_eq]; unfold dotProduct
            refine (Finset.sum_le_sum fun i _ =>
              show ((-(η • J (θ t) g) + r) i) * ((-(η • J (θ t) g) + r) i) ≤
                (3 / 2 : ℝ) * η ^ 2 * (J (θ t) g i * J (θ t) g i) + 3 * (r i * r i) by
              simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
              nlinarith [sq_nonneg ((1 / 2 : ℝ) * (η * J (θ t) g i) + r i)]).trans_eq ?_
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hq1 : (B.L_smooth / 2) *
              ((3 / 2 : ℝ) * η ^ 2 * dotProduct (J (θ t) g) (J (θ t) g)) ≤
              (3 / 4 : ℝ) * η * dotProduct g g := by
            calc (B.L_smooth / 2) * ((3 / 2 : ℝ) * η ^ 2 * dotProduct (J (θ t) g) (J (θ t) g))
                ≤ (B.L_smooth / 2) * ((3 / 2 : ℝ) * η ^ 2 * (Λ_1 * dotProduct g g)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hop (by positivity))
                    (by linarith [B.hL_pos])
              _ = (η * (B.L_smooth * Λ_1)) * ((3 / 4 : ℝ) * η * dotProduct g g) := by ring
              _ ≤ 1 * ((3 / 4 : ℝ) * η * dotProduct g g) :=
                  mul_le_mul_of_nonneg_right hstep (by positivity)
              _ = (3 / 4 : ℝ) * η * dotProduct g g := one_mul _
          have hq2 := mul_le_mul_of_nonneg_left hrem_quad (by norm_num : (0 : ℝ) ≤ 3 / 2)
          have hlin_ub := (le_abs_self (dotProduct (B.grad (Φ (θ t))) r)).trans hrem_lin
          have hquad_tot := mul_le_mul_of_nonneg_left hu_sq (by linarith [B.hL_pos] : 0 ≤ B.L_smooth / 2)
          have hcoerc_η := mul_le_mul_of_nonneg_left hcoerc (show (0 : ℝ) ≤ η / 8 by positivity)
          dsimp [Δ_drop]; linarith
      have htele := Finset.sum_le_sum hone
      rw [Finset.sum_range_sub (fun t => B.loss (Φ (θ t))) T, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at htele
      linarith
  refine ⟨hΔ_pos, hdich, fun hT => hdich.elim id fun hb => ⟨T, le_rfl, by linarith⟩,
    fun t_star hfreeze t ht => ?_, fun v t ht hloss hker => ?_⟩
  · have hstep_k : ∀ k : ℕ, θ (t_star + k) = θ t_star := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [← Nat.add_assoc, hfreeze (t_star + k) (Nat.le_add_right _ _), ih]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; exact hstep_k k
  · obtain ⟨hθ_next, _, _, _, _⟩ := htraj t ht hloss
    rw [hθ_next, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      ← hadj (θ t) v (B.grad (Φ (θ t))), hker, zero_dotProduct, mul_zero, sub_zero]

/-- **Main Trajectory Bridge (`bregmanMarginSelfRegulating_implies_margin_quenching`)**:
Every `B : BregmanMarginSelfRegulatingLoss I margin` satisfies:
1. The Ch. 13 coordinate-free simplicity stopping dichotomy along `θ`.
2. **Margin-driven trajectory quenching & attainable finite-window cap**: for every finite
   threshold `M_star`, at any iterate `t` where `M_star ≤ margin (Φ (θ t))`, writing
   `g_t := Jstar (θ t) (B.grad (Φ (θ t)))`:
   - the residual gradient obeys `∑ i, (B.grad (Φ (θ t)) i)² ≤ B.ψ_quench M_star`;
   - whenever `‖J(θ_t) g_t‖² ≤ B_J² ‖g_t‖²`, the parameter gradient obeys
     `∑ p, (g_t p)² ≤ B_J² B.ψ_quench M_star`, and any step `θ (t + 1) = θ t - η • g_t` obeys
     `∑ p, (θ (t + 1) p - θ t p)² ≤ η² B_J² B.ψ_quench M_star`;
   - along the active trajectory (`t < T`), `Λ_1 * B.ψ_quench M_star < c_act` forces
     `B.loss (Φ (θ t)) ≤ ε_goal`, and whenever `ε_goal < B.loss (Φ (θ t))` the trajectory's own
     `Λ_1` bound gives `∑ p, (g_t p)² ≤ Λ_1 * B.ψ_quench M_star` and
     `∑ p, (θ (t + 1) p - θ t p)² ≤ η² * Λ_1 * B.ψ_quench M_star`;
   - in particular at `M_star = B.M_cap`, `0 < B.ε_cap`, `∃ z, B.M_cap ≤ margin z`, and
     `B.ψ_quench B.M_cap ≤ B.ε_cap`. -/
theorem bregmanMarginSelfRegulating_implies_margin_quenching {P I : Type*} [Fintype P] [Fintype I]
    {margin : (I → ℝ) → ℝ} (B : BregmanMarginSelfRegulatingLoss I margin)
    (Φ : (P → ℝ) → (I → ℝ)) (J : (P → ℝ) → (P → ℝ) → (I → ℝ))
    (Jstar : (P → ℝ) → (I → ℝ) → (P → ℝ)) (θ : ℕ → P → ℝ) (T : ℕ) {η Λ_1 c_act ε_goal : ℝ}
    (hη : 0 < η) (hc : 0 < c_act) (hstep : η * (B.L_smooth * Λ_1) ≤ 1)
    (hadj : ∀ (ϑ v : P → ℝ) (w : I → ℝ), dotProduct (J ϑ v) w = dotProduct v (Jstar ϑ w))
    (htraj : ∀ t < T, ε_goal < B.loss (Φ (θ t)) →
      let g_t := Jstar (θ t) (B.grad (Φ (θ t)))
      let r_t := Φ (θ (t + 1)) - Φ (θ t) + η • J (θ t) g_t
      θ (t + 1) = θ t - η • g_t ∧
      dotProduct (J (θ t) g_t) (J (θ t) g_t) ≤ Λ_1 * dotProduct g_t g_t ∧
      |dotProduct (B.grad (Φ (θ t))) r_t| ≤ (η / 16) * dotProduct g_t g_t ∧
      B.L_smooth * dotProduct r_t r_t ≤ (η / 24) * dotProduct g_t g_t ∧
      c_act ≤ dotProduct g_t g_t) :
    let Δ_drop := (η / 8) * c_act
    (0 < Δ_drop ∧ ((∃ t ≤ T, B.loss (Φ (θ t)) ≤ ε_goal) ∨
      B.loss (Φ (θ T)) ≤ B.loss (Φ (θ 0)) - (T : ℝ) * Δ_drop) ∧
    (B.loss (Φ (θ 0)) - ε_goal ≤ (T : ℝ) * Δ_drop → ∃ t ≤ T, B.loss (Φ (θ t)) ≤ ε_goal) ∧
    (∀ (t_star : ℕ), (∀ t ≥ t_star, θ (t + 1) = θ t) → ∀ t ≥ t_star, θ t = θ t_star) ∧
    (∀ (v : P → ℝ) (t : ℕ), t < T → ε_goal < B.loss (Φ (θ t)) → J (θ t) v = 0 →
      dotProduct v (θ (t + 1)) = dotProduct v (θ t))) ∧
    (∀ M_star : ℝ, ∀ t : ℕ, M_star ≤ margin (Φ (θ t)) →
      let g_t := Jstar (θ t) (B.grad (Φ (θ t)))
      (∑ i : I, (B.grad (Φ (θ t)) i) ^ 2) ≤ B.ψ_quench M_star ∧
      (∀ B_J : ℝ, dotProduct (J (θ t) g_t) (J (θ t) g_t) ≤ B_J ^ 2 * dotProduct g_t g_t →
        (∑ p : P, (g_t p) ^ 2) ≤ B_J ^ 2 * B.ψ_quench M_star ∧
        (θ (t + 1) = θ t - η • g_t →
          (∑ p : P, (θ (t + 1) p - θ t p) ^ 2) ≤ η ^ 2 * B_J ^ 2 * B.ψ_quench M_star)) ∧
      (t < T → Λ_1 * B.ψ_quench M_star < c_act → B.loss (Φ (θ t)) ≤ ε_goal) ∧
      (t < T → ε_goal < B.loss (Φ (θ t)) →
        (∑ p : P, (g_t p) ^ 2) ≤ Λ_1 * B.ψ_quench M_star ∧
        (∑ p : P, (θ (t + 1) p - θ t p) ^ 2) ≤ η ^ 2 * Λ_1 * B.ψ_quench M_star)) ∧
    0 < B.ε_cap ∧ (∃ z : I → ℝ, B.M_cap ≤ margin z) ∧ B.ψ_quench B.M_cap ≤ B.ε_cap := by
  refine ⟨bregman_simplicity_stopping_core B.toBregmanMarginLoss Φ J Jstar θ T hη hc hstep hadj htraj,
    fun M_star t ht_m => ?_, B.hε_cap_pos, B.hmargin_attains_cap, B.hψ_at_cap⟩
  intro g_t
  have hres : (∑ i : I, (B.grad (Φ (θ t)) i) ^ 2) ≤ B.ψ_quench M_star :=
    (B.hgrad_le_ψ (Φ (θ t))).trans (B.hψ_anti ht_m)
  have hstep_id : θ (t + 1) = θ t - η • g_t →
      (∑ p : P, (θ (t + 1) p - θ t p) ^ 2) = η ^ 2 * (∑ p : P, (g_t p) ^ 2) := fun hθ_next => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hθ_next]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hact_quench : t < T → ε_goal < B.loss (Φ (θ t)) →
      (∑ p : P, (g_t p) ^ 2) ≤ Λ_1 * B.ψ_quench M_star ∧
      (∑ p : P, (θ (t + 1) p - θ t p) ^ 2) ≤ η ^ 2 * Λ_1 * B.ψ_quench M_star := fun ht_lt hloss => by
    obtain ⟨hθ_next, hop, _, _, hcoerc⟩ := htraj t ht_lt hloss
    have hJg_nn : 0 ≤ dotProduct (J (θ t) g_t) (J (θ t) g_t) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hΛ_nn : 0 ≤ Λ_1 := by nlinarith
    have hg_sq : (∑ p : P, (g_t p) ^ 2) ≤ Λ_1 * B.ψ_quench M_star :=
      (adjoint_pullback_sq_le hadj hΛ_nn hop).trans (mul_le_mul_of_nonneg_left hres hΛ_nn)
    refine ⟨hg_sq, ?_⟩
    rw [hstep_id hθ_next]
    calc η ^ 2 * (∑ p : P, (g_t p) ^ 2)
        ≤ η ^ 2 * (Λ_1 * B.ψ_quench M_star) := mul_le_mul_of_nonneg_left hg_sq (sq_nonneg η)
      _ = η ^ 2 * Λ_1 * B.ψ_quench M_star := by ring
  refine ⟨hres, fun B_J hop_BJ => ?_, fun ht_lt hsmall => ?_, hact_quench⟩
  · have hg_sq : (∑ p : P, (g_t p) ^ 2) ≤ B_J ^ 2 * B.ψ_quench M_star :=
      (adjoint_pullback_sq_le hadj (sq_nonneg B_J) hop_BJ).trans
        (mul_le_mul_of_nonneg_left hres (sq_nonneg B_J))
    refine ⟨hg_sq, fun hθ_next => ?_⟩
    rw [hstep_id hθ_next]
    calc η ^ 2 * (∑ p : P, (g_t p) ^ 2)
        ≤ η ^ 2 * (B_J ^ 2 * B.ψ_quench M_star) := mul_le_mul_of_nonneg_left hg_sq (sq_nonneg η)
      _ = η ^ 2 * B_J ^ 2 * B.ψ_quench M_star := by ring
  · by_contra hnot
    have hloss : ε_goal < B.loss (Φ (θ t)) := lt_of_not_ge hnot
    obtain ⟨_, _, _, _, hcoerc⟩ := htraj t ht_lt hloss
    have hg_sq : (∑ p : P, (g_t p) ^ 2) ≤ Λ_1 * B.ψ_quench M_star := (hact_quench ht_lt hloss).1
    have hgg_eq : (∑ p : P, (g_t p) ^ 2) = dotProduct g_t g_t :=
      Finset.sum_congr rfl fun p _ => sq (g_t p)
    linarith

/-! ### Section 3: Concrete Witnesses — Binary Logistic / DPO & `K`-Way InfoNCE -/

private lemma mul_exp_neg_le_one {x : ℝ} : x * Real.exp (-x) ≤ 1 := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc x * Real.exp (-x)
      ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (x + -x) := (Real.exp_add x (-x)).symm
    _ = 1 := by simp

lemma binaryLogistic_grad_sq_le_exp {β : ℝ} (hβ : 0 < β) (z : Fin 1 → ℝ) :
    (∑ i : Fin 1, ((dpoBregmanMarginLoss β hβ).grad z i) ^ 2) ≤
      β ^ 2 * Real.exp (-2 * β * z 0) := by
  have hgrad := (logistic_dpo_is_bregman_margin_loss_and_self_attenuates hβ).2.1 (z 0)
  simp only [dpoBregmanMarginLoss, Fin.sum_univ_one]
  have hsq : (dpoGrad β (z 0)) ^ 2 ≤ (β * Real.exp (-β * z 0)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hgrad.2.1 2
  refine hsq.trans_eq ?_
  rw [mul_pow, sq (Real.exp (-β * z 0)), ← Real.exp_add]
  congr 2; ring

/-- Concrete `BregmanMarginSelfRegulatingLoss (Fin 1) (fun z => z 0)` witness for binary logistic /
DPO loss with inverse temperature `β > 0`, exponential quenching profile
`ψ_quench m = β² exp(-2 β m)`, and finite-window cap `(ε_cap, M_cap) = (1, β / 2)`. -/
def binaryLogisticSelfRegulatingLoss (β : ℝ) (hβ : 0 < β) :
    BregmanMarginSelfRegulatingLoss (Fin 1) (fun z => z 0) where
  toBregmanMarginLoss := dpoBregmanMarginLoss β hβ
  ψ_quench := fun m => β ^ 2 * Real.exp (-2 * β * m)
  hψ_nonneg := fun _ => by positivity
  hψ_anti := fun hr =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg β)
  hgrad_le_ψ := binaryLogistic_grad_sq_le_exp hβ
  ε_cap := 1
  M_cap := β / 2
  hε_cap_pos := zero_lt_one
  hψ_at_cap := by
    have harg : -2 * β * (β / 2) = -(β ^ 2) := by ring
    simpa only [harg] using mul_exp_neg_le_one (x := β ^ 2)
  hmargin_attains_cap := ⟨fun _ => β / 2, le_rfl⟩

/-- **Positive Witness 1 (`binaryLogistic_is_bregmanMarginSelfRegulating`)**:
Binary logistic / DPO cross-entropy (`dpoLoss` / `dpoGrad`, `β > 0`) satisfies every axiom of
`BregmanMarginSelfRegulatingLoss (Fin 1) (fun z => z 0)` with explicit exponential quenching
profile `β² exp(-2 β m)`, finite-window cap `(1, β / 2)`, and margin attainability at `M_cap`. -/
theorem binaryLogistic_is_bregmanMarginSelfRegulating {β : ℝ} (hβ : 0 < β) :
    let S := binaryLogisticSelfRegulatingLoss β hβ
    S.loss = (fun z : Fin 1 → ℝ => dpoLoss β (z 0)) ∧
    S.grad = (fun z _ => dpoGrad β (z 0)) ∧
    S.L_smooth = β ^ 2 ∧
    S.ψ_quench = (fun m => β ^ 2 * Real.exp (-2 * β * m)) ∧
    (∃ z : Fin 1 → ℝ, S.M_cap ≤ z 0) ∧
    (∀ z : Fin 1 → ℝ, (∑ i : Fin 1, (S.grad z i) ^ 2) ≤ β ^ 2 * Real.exp (-2 * β * z 0)) ∧
    (0 < S.ε_cap ∧ S.ψ_quench S.M_cap ≤ S.ε_cap ∧
      ∀ z : Fin 1 → ℝ, S.M_cap ≤ z 0 → (∑ i : Fin 1, (S.grad z i) ^ 2) ≤ S.ε_cap) := by
  let S := binaryLogisticSelfRegulatingLoss β hβ
  exact ⟨rfl, rfl, rfl, rfl, S.hmargin_attains_cap, binaryLogistic_grad_sq_le_exp hβ,
    S.hε_cap_pos, S.hψ_at_cap, fun z hz =>
      ((S.hgrad_le_ψ z).trans (S.hψ_anti hz)).trans S.hψ_at_cap⟩

/-- Minimum signed logit margin `min_{k ≠ k₀} (s k₀ - s k)` for `K`-way softmax / InfoNCE. -/
def infoNCEMargin {K : Type*} [Fintype K] [DecidableEq K]
    (k₀ : K) (hK : 2 ≤ Fintype.card K) (s : K → ℝ) : ℝ :=
  ((Finset.univ.erase k₀).image (fun k => s k₀ - s k)).min' (by
    have hpos : 0 < (Finset.univ.erase k₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ]; omega
    exact (Finset.card_pos.mp hpos).image _)

lemma infoNCE_grad_sq_le_exp {K : Type*} [Fintype K] [DecidableEq K]
    {τ : ℝ} (hτ : 0 < τ) (k₀ : K) (hK : 2 ≤ Fintype.card K) (s : K → ℝ) :
    (∑ k : K, (infoNCEGrad τ k₀ s k) ^ 2) ≤
      (2 / τ ^ 2) * ((Fintype.card K : ℝ) - 1) ^ 2 *
        Real.exp (-2 * infoNCEMargin k₀ hK s / τ) := by
  have hmargin : ∀ k : K, k ≠ k₀ → infoNCEMargin k₀ hK s ≤ s k₀ - s k := fun k hk =>
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, rfl⟩)
  have hdot := ((infoNCE_contrastive_is_bregman_margin_loss hτ k₀).2 s hmargin).2
  refine (Finset.sum_congr rfl fun k _ => sq _).trans_le ?_
  simpa only [dotProduct] using hdot

/-- Concrete `BregmanMarginSelfRegulatingLoss K (infoNCEMargin k₀ hK)` witness for `K`-way InfoNCE /
softmax CE with temperature `τ > 0` (`|K| ≥ 2`), exponential quenching profile
`(2 / τ²) (|K| - 1)² exp(-2 m / τ)`, and finite-window cap `(1, (|K| - 1)² / τ)`. -/
def infoNCESelfRegulatingLoss {K : Type*} [Fintype K] [DecidableEq K]
    (τ : ℝ) (hτ : 0 < τ) (k₀ : K) (hK : 2 ≤ Fintype.card K) :
    BregmanMarginSelfRegulatingLoss K (infoNCEMargin k₀ hK) where
  toBregmanMarginLoss := infoNCEBregmanMarginLoss τ hτ k₀
  ψ_quench := fun m =>
    (2 / τ ^ 2) * ((Fintype.card K : ℝ) - 1) ^ 2 * Real.exp (-2 * m / τ)
  hψ_nonneg := fun _ => by positivity
  hψ_anti := fun {r₁ r₂} hr => by
    have hdiv : -2 * r₂ / τ ≤ -2 * r₁ / τ := div_le_div_of_nonneg_right (by linarith) hτ.le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) (by positivity)
  hgrad_le_ψ := infoNCE_grad_sq_le_exp hτ k₀ hK
  ε_cap := 1
  M_cap := ((Fintype.card K : ℝ) - 1) ^ 2 / τ
  hε_cap_pos := zero_lt_one
  hψ_at_cap := by
    have harg : -2 * (((Fintype.card K : ℝ) - 1) ^ 2 / τ) / τ =
        -((2 / τ ^ 2) * ((Fintype.card K : ℝ) - 1) ^ 2) := by
      simp only [div_eq_mul_inv]
      ring
    simpa only [harg] using
      mul_exp_neg_le_one (x := (2 / τ ^ 2) * ((Fintype.card K : ℝ) - 1) ^ 2)
  hmargin_attains_cap := by
    refine ⟨fun k => if k = k₀ then ((Fintype.card K : ℝ) - 1) ^ 2 / τ else 0, ?_⟩
    dsimp only [infoNCEMargin]
    exact Finset.le_min' _ _ _ fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
      simp [hne]

/-- **Positive Witness 2 (`infoNCE_is_bregmanMarginSelfRegulating`)**:
`K`-way softmax cross-entropy / InfoNCE (`infoNCELoss` / `infoNCEGrad`, `τ > 0`, `|K| ≥ 2`)
satisfies every axiom of `BregmanMarginSelfRegulatingLoss K (infoNCEMargin k₀ hK)` with explicit
exponential quenching profile `(2 / τ²) (|K| - 1)² exp(-2 m / τ)`, finite-window cap
`(1, (|K| - 1)² / τ)`, and margin attainability at `M_cap`. -/
theorem infoNCE_is_bregmanMarginSelfRegulating {K : Type*} [Fintype K] [DecidableEq K]
    {τ : ℝ} (hτ : 0 < τ) (k₀ : K) (hK : 2 ≤ Fintype.card K) :
    let S := infoNCESelfRegulatingLoss τ hτ k₀ hK
    S.loss = infoNCELoss τ k₀ ∧
    S.grad = infoNCEGrad τ k₀ ∧
    S.L_smooth = 2 / τ ^ 2 ∧
    S.ψ_quench = (fun m =>
      (2 / τ ^ 2) * ((Fintype.card K : ℝ) - 1) ^ 2 * Real.exp (-2 * m / τ)) ∧
    (∃ s : K → ℝ, S.M_cap ≤ infoNCEMargin k₀ hK s) ∧
    (∀ s : K → ℝ, (∑ k : K, (S.grad s k) ^ 2) ≤
      (2 / τ ^ 2) * ((Fintype.card K : ℝ) - 1) ^ 2 * Real.exp (-2 * infoNCEMargin k₀ hK s / τ)) ∧
    (0 < S.ε_cap ∧ S.ψ_quench S.M_cap ≤ S.ε_cap ∧
      ∀ s : K → ℝ, (∀ k : K, k ≠ k₀ → S.M_cap ≤ s k₀ - s k) →
        (∑ k : K, (S.grad s k) ^ 2) ≤ S.ε_cap) := by
  let S := infoNCESelfRegulatingLoss τ hτ k₀ hK
  refine ⟨rfl, rfl, rfl, rfl, S.hmargin_attains_cap, infoNCE_grad_sq_le_exp hτ k₀ hK,
    S.hε_cap_pos, S.hψ_at_cap, fun s hs => ?_⟩
  have hmargin : S.M_cap ≤ infoNCEMargin k₀ hK s := by
    dsimp only [infoNCEMargin]
    exact Finset.le_min' _ _ _ fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
      exact hs k (Finset.ne_of_mem_erase hk)
  exact ((S.hgrad_le_ψ s).trans (S.hψ_anti hmargin)).trans S.hψ_at_cap

/-! ### Section 4: Concrete Refutation — Quadratic MSE Fails `BregmanMarginSelfRegulatingLoss` -/

/-- Quadratic MSE `(1/2) (z 0 - 1)²` satisfies every field of the weaker `BregmanMarginLoss (Fin 1)`
with smoothness `L_smooth = 1` (exact quadratic Bregman divergence). -/
def mseBregmanMarginLoss : BregmanMarginLoss (Fin 1) where
  loss := fun z => mseLoss (z 0)
  grad := fun z _ => mseGrad (z 0)
  L_smooth := 1
  hL_pos := zero_lt_one
  loss_nonneg := fun z => by unfold mseLoss; positivity
  bregman_nonneg := fun z u => by
    simp only [mseLoss, mseGrad, dotProduct, Fin.sum_univ_one, Pi.add_apply]
    nlinarith [sq_nonneg (u 0)]
  bregman_quad_upper := fun z u => by
    simp only [mseLoss, mseGrad, dotProduct, Fin.sum_univ_one, Pi.add_apply]
    linarith [show (1 / 2 : ℝ) * (z 0 + u 0 - 1) ^ 2 - (1 / 2 : ℝ) * (z 0 - 1) ^ 2 -
      (z 0 - 1) * u 0 = (1 / 2 : ℝ) * (u 0 * u 0) by ring]

/-- **Strict Separation (`mse_not_bregmanMarginSelfRegulating`)**:
Quadratic MSE `(1/2) (z 0 - 1)²` satisfies every axiom of `BregmanMarginLoss (Fin 1)` with exact
quadratic Bregman identity, yet **fails** `BregmanMarginSelfRegulatingLoss (Fin 1) (fun z => z 0)`:
for every `ε > 0` and threshold `M_ε`, there exists `z` with `M_ε ≤ z 0` and
`ε < ∑ i, (grad z i)²`, directly refuting every finite-window cap `(ε_cap, M_cap)`. -/
theorem mse_not_bregmanMarginSelfRegulating :
    (∀ z u : Fin 1 → ℝ,
      mseBregmanMarginLoss.loss (z + u) - mseBregmanMarginLoss.loss z -
        dotProduct (mseBregmanMarginLoss.grad z) u = (1 / 2 : ℝ) * dotProduct u u) ∧
    (∀ (ε M_ε : ℝ), 0 < ε → ∃ z : Fin 1 → ℝ,
      M_ε ≤ z 0 ∧ ε < ∑ i : Fin 1, (mseBregmanMarginLoss.grad z i) ^ 2) ∧
    (¬ ∃ S : BregmanMarginSelfRegulatingLoss (Fin 1) (fun z => z 0),
      S.grad = mseBregmanMarginLoss.grad) := by
  have hdiv : ∀ (ε M_ε : ℝ), 0 < ε → ∃ z : Fin 1 → ℝ,
      M_ε ≤ z 0 ∧ ε < ∑ i : Fin 1, (mseBregmanMarginLoss.grad z i) ^ 2 := by
    intro ε M_ε hε
    refine ⟨fun _ => max M_ε (ε + 2), le_max_left _ _, ?_⟩
    have hge : ε + 2 ≤ max M_ε (ε + 2) := le_max_right _ _
    simp only [mseBregmanMarginLoss, mseGrad, Fin.sum_univ_one]
    nlinarith
  refine ⟨fun z u => ?_, hdiv, ?_⟩
  · simp only [mseBregmanMarginLoss, mseLoss, mseGrad, dotProduct, Fin.sum_univ_one, Pi.add_apply]
    ring
  · rintro ⟨S, hgrad⟩
    obtain ⟨z, hMz, hgt⟩ := hdiv S.ε_cap S.M_cap S.hε_cap_pos
    have hq : (∑ i : Fin 1, (S.grad z i) ^ 2) ≤ S.ε_cap :=
      ((S.hgrad_le_ψ z).trans (S.hψ_anti hMz)).trans S.hψ_at_cap
    have hq' : (∑ i : Fin 1, (mseBregmanMarginLoss.grad z i) ^ 2) ≤ S.ε_cap := by
      simpa only [hgrad] using hq
    linarith

end
end Paper.Library.RatchetFlow.ConesAndBregman.MarginQuenchingClass
end
