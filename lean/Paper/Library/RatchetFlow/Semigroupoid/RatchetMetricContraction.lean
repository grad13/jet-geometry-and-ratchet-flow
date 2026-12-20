module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric
public import Mathlib.Tactic

/-!
# Paper.Library.RatchetFlow.Semigroupoid.RatchetMetricContraction — Relative Loewner Ordering & Private-Channel Contraction

Matrix-square-root-free relative Loewner ordering `RelLowerBound`, congruence + additive leak
stability, finite-horizon multiplicative ratchet induction (`ratchet_metric_induction`), and
relative private-to-clean ratchet contraction laws (`relative_private_clean_contraction`,
`ratchet_schurFine_private_contraction`).
-/

namespace Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric

open scoped BigOperators
open Sym2Metric

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 3 — Relative Loewner Ordering & Time-Dependent Ratchet Induction -/

/-- Matrix-square-root-free relative Loewner lower bound (`G₁⁻¹/² G₂ G₁⁻¹/² ⪰ ρ I`):
`ρ * G₁.quad u v ≤ G₂.quad u v` for all `(u, v) ∈ ℝ²`. -/
def RelLowerBound (G₁ G₂ : Sym2Metric) (ρ : ℝ) : Prop :=
  ∀ u v : ℝ, ρ * G₁.quad u v ≤ G₂.quad u v

lemma relLowerBound_refl (G : Sym2Metric) : RelLowerBound G G 1 := fun u v => by simp

lemma relLowerBound_trans {G₁ G₂ G₃ : Sym2Metric} {ρ₁ ρ₂ : ℝ}
    (h12 : RelLowerBound G₁ G₂ ρ₁) (h23 : RelLowerBound G₂ G₃ ρ₂) (hρ₂ : 0 ≤ ρ₂) :
    RelLowerBound G₁ G₃ (ρ₁ * ρ₂) := fun u v => by
  calc (ρ₁ * ρ₂) * G₁.quad u v = ρ₂ * (ρ₁ * G₁.quad u v) := by ring
    _ ≤ ρ₂ * G₂.quad u v := mul_le_mul_of_nonneg_left (h12 u v) hρ₂
    _ ≤ G₃.quad u v := h23 u v

/-- Any congruence preserves `RelLowerBound` unconditionally. -/
lemma relLowerBound_congruence {G₁ G₂ : Sym2Metric} {ρ : ℝ}
    (h : RelLowerBound G₁ G₂ ρ) (a b c d : ℝ) :
    RelLowerBound (G₁.congruence a b c d) (G₂.congruence a b c d) ρ := fun u v => by
  simpa only [quad_congruence] using h (a * u + c * v) (b * u + d * v)

/-- Isotropic conformal scaling `r I` multiplies the quadratic form by `r²`. -/
lemma relLowerBound_congruence_scaled_id (G : Sym2Metric) (r : ℝ) :
    RelLowerBound G (G.congruence r 0 0 r) (r ^ 2) := fun u v => by
  unfold quad congruence; linarith

/-- **Relative Loewner Lower Bound Implies PD, `gCC`, `schurFine`, and `det` Lower Bounds**
via the variational identity `G₂.schurFine = G₂.quad (-G₂.gCF / G₂.gCC) 1`. -/
theorem relLowerBound_implies_det_and_schur {G₁ G₂ : Sym2Metric} {ρ : ℝ}
    (hG₁ : G₁.IsPD) (hρ : 0 < ρ) (hrel : RelLowerBound G₁ G₂ ρ) :
    G₂.IsPD ∧ ρ * G₁.gCC ≤ G₂.gCC ∧ ρ * G₁.schurFine ≤ G₂.schurFine ∧ ρ ^ 2 * G₁.det ≤ G₂.det := by
  have hgCC : ρ * G₁.gCC ≤ G₂.gCC := by simpa only [quad_one_zero] using hrel 1 0
  have hgCC_pos : 0 < G₂.gCC := lt_of_lt_of_le (mul_pos hρ hG₁.1) hgCC
  have hgCC_ne : G₂.gCC ≠ 0 := ne_of_gt hgCC_pos
  have hschur : ρ * G₁.schurFine ≤ G₂.schurFine := by
    calc ρ * G₁.schurFine
        ≤ ρ * G₁.quad (-(G₂.gCF / G₂.gCC)) 1 :=
          mul_le_mul_of_nonneg_left (schurFine_le_quad_one hG₁.1 _) (le_of_lt hρ)
      _ ≤ G₂.quad (-(G₂.gCF / G₂.gCC)) 1 := hrel _ 1
      _ = G₂.schurFine := quad_schurMinimizer hgCC_ne
  have hschur_pos : 0 < G₂.schurFine := lt_of_lt_of_le (mul_pos hρ hG₁.schurFine_pos) hschur
  have hdet_pos : 0 < G₂.det := by rw [det_eq_gCC_mul_schurFine hgCC_ne]; exact mul_pos hgCC_pos hschur_pos
  have hdet : ρ ^ 2 * G₁.det ≤ G₂.det := by
    rw [det_eq_gCC_mul_schurFine (ne_of_gt hG₁.1), det_eq_gCC_mul_schurFine hgCC_ne]
    nlinarith [mul_le_mul hgCC hschur (mul_nonneg (le_of_lt hρ) (le_of_lt hG₁.schurFine_pos))
      (le_of_lt hgCC_pos)]
  exact ⟨⟨hgCC_pos, hdet_pos⟩, hgCC, hschur, hdet⟩

/-- General additive relative-leak perturbation of a `RelLowerBound`. -/
lemma relLowerBound_add_relLeak {G G_cong E : Sym2Metric} {α ε : ℝ}
    (hcong : RelLowerBound G G_cong (1 + α))
    (hleak : ∀ u v : ℝ, |E.quad u v| ≤ ε * G.quad u v) :
    RelLowerBound G (G_cong + E) (1 + α - ε) := by
  intro u v
  have hE : -(ε * G.quad u v) ≤ E.quad u v := (abs_le.mp (hleak u v)).1
  have hc := hcong u v
  rw [quad_add]; linarith

/-- **Congruence + Relative Additive Leak Theorem**:
if `G_next = G.congruence a b c d + E`, `RelLowerBound G (G.congruence a b c d) (1 + α)`,
and `|E.quad u v| ≤ ε * G.quad u v`, then `RelLowerBound G G_next (1 + α - ε)`. -/
theorem congruence_add_relLeak_lower
    (G G_next E : Sym2Metric) (a b c d α ε : ℝ)
    (hnext : G_next = G.congruence a b c d + E)
    (hcong : RelLowerBound G (G.congruence a b c d) (1 + α))
    (hleak : ∀ u v : ℝ, |E.quad u v| ≤ ε * G.quad u v) :
    RelLowerBound G G_next (1 + α - ε) := by
  rw [hnext]; exact relLowerBound_add_relLeak hcong hleak

/-- Corollary when `ε < 1 + α` and `G.IsPD`: `G_next` stays `IsPD` with explicit `schurFine`
and `det` factor `1 + α - ε > 0`. -/
theorem congruence_add_relLeak_isPD
    {G G_next E : Sym2Metric} {a b c d α ε : ℝ}
    (hG : G.IsPD) (hε : ε < 1 + α)
    (hnext : G_next = G.congruence a b c d + E)
    (hcong : RelLowerBound G (G.congruence a b c d) (1 + α))
    (hleak : ∀ u v : ℝ, |E.quad u v| ≤ ε * G.quad u v) :
    G_next.IsPD ∧ (1 + α - ε) * G.schurFine ≤ G_next.schurFine ∧
      (1 + α - ε) ^ 2 * G.det ≤ G_next.det := by
  have h := relLowerBound_implies_det_and_schur hG (sub_pos.mpr hε)
    (congruence_add_relLeak_lower G G_next E a b c d α ε hnext hcong hleak)
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Core inductive bridge: multi-step relative lower bound across `t = 0 → N`. -/
lemma ratchet_relLowerBound (G : ℕ → Sym2Metric) (ρ : ℕ → ℝ) (N : ℕ)
    (hG0 : (G 0).IsPD) (hρ : ∀ t < N, 0 < ρ t)
    (hstep : ∀ t < N, RelLowerBound (G t) (G (t + 1)) (ρ t)) :
    (G N).IsPD ∧ RelLowerBound (G 0) (G N) (∏ t ∈ Finset.range N, ρ t) := by
  induction N with
  | zero => simpa using ⟨hG0, relLowerBound_refl (G 0)⟩
  | succ N ih =>
    have hprev := ih (fun t ht => hρ t (Nat.lt_succ_of_lt ht))
      (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
    have hρN := hρ N (Nat.lt_succ_self N)
    have hstepN := hstep N (Nat.lt_succ_self N)
    refine ⟨(relLowerBound_implies_det_and_schur hprev.1 hρN hstepN).1, ?_⟩
    rw [Finset.prod_range_succ]
    exact relLowerBound_trans hprev.2 hstepN (le_of_lt hρN)

/-- **Finite-Horizon Multiplicative Ratchet Induction**:
From `(G 0).IsPD` and `RelLowerBound (G t) (G (t+1)) (ρ t)` (`0 < ρ t`, `t < N`), yields
`(G N).IsPD` and multiplicative lower bounds on `gCC`, `schurFine`, and `det`. -/
theorem ratchet_metric_induction (G : ℕ → Sym2Metric) (ρ : ℕ → ℝ) (N : ℕ)
    (hG0 : (G 0).IsPD) (hρ : ∀ t < N, 0 < ρ t)
    (hstep : ∀ t < N, RelLowerBound (G t) (G (t + 1)) (ρ t)) :
    (G N).IsPD ∧
    (∏ t ∈ Finset.range N, ρ t) * (G 0).gCC ≤ (G N).gCC ∧
    (∏ t ∈ Finset.range N, ρ t) * (G 0).schurFine ≤ (G N).schurFine ∧
    (∏ t ∈ Finset.range N, ρ t) ^ 2 * (G 0).det ≤ (G N).det := by
  have hbridge := ratchet_relLowerBound G ρ N hG0 hρ hstep
  have hprod_pos : 0 < ∏ t ∈ Finset.range N, ρ t :=
    Finset.prod_pos fun t ht => hρ t (Finset.mem_range.mp ht)
  exact relLowerBound_implies_det_and_schur hG0 hprod_pos hbridge.2

/-! ## Section 4 — Relative Private-to-Clean Ratchet Contraction Law -/

private lemma step_ratio_le_sub_div {a b δ : ℝ} (ha : 0 < 1 + a) (hgap : b ≤ a - δ) :
    (1 + b) / (1 + a) ≤ 1 - δ / (1 + a) := by
  have hnum : 1 + b ≤ (1 + a) - δ := by linarith
  calc (1 + b) / (1 + a) ≤ ((1 + a) - δ) / (1 + a) :=
        div_le_div_of_nonneg_right hnum (le_of_lt ha)
    _ = 1 - δ / (1 + a) := by rw [sub_div, div_self (ne_of_gt ha)]

/-- **Relative Private-to-Clean Contraction**:
`P N / C N ≤ (∏_{t < N} (1 + β t) / (1 + α t)) * (P 0 / C 0)`. -/
theorem relative_private_clean_contraction (C P α β : ℕ → ℝ) (N : ℕ)
    (hC0 : 0 < C 0) (hP0 : 0 ≤ P 0)
    (hα : ∀ t < N, 0 < 1 + α t) (hβ : ∀ t < N, 0 ≤ 1 + β t)
    (hCstep : ∀ t < N, (1 + α t) * C t ≤ C (t + 1))
    (hPstep : ∀ t < N, P (t + 1) ≤ (1 + β t) * P t) :
    P N / C N ≤ (∏ t ∈ Finset.range N, (1 + β t) / (1 + α t)) * (P 0 / C 0) := by
  have hCbound : ∀ k ≤ N, 0 < C k ∧ (∏ t ∈ Finset.range k, (1 + α t)) * C 0 ≤ C k := by
    intro k hk
    induction k with
    | zero => simpa using hC0
    | succ k ih =>
      have hprev := ih (Nat.le_of_lt hk)
      refine ⟨lt_of_lt_of_le (mul_pos (hα k hk) hprev.1) (hCstep k hk), ?_⟩
      rw [Finset.prod_range_succ,
        show ((∏ t ∈ Finset.range k, (1 + α t)) * (1 + α k)) * C 0 =
          (1 + α k) * ((∏ t ∈ Finset.range k, (1 + α t)) * C 0) by ring]
      exact le_trans (mul_le_mul_of_nonneg_left hprev.2 (le_of_lt (hα k hk))) (hCstep k hk)
  have hPbound : ∀ k ≤ N, P k ≤ (∏ t ∈ Finset.range k, (1 + β t)) * P 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ,
        show ((∏ t ∈ Finset.range k, (1 + β t)) * (1 + β k)) * P 0 =
          (1 + β k) * ((∏ t ∈ Finset.range k, (1 + β t)) * P 0) by ring]
      exact le_trans (hPstep k hk)
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hk)) (hβ k hk))
  obtain ⟨hCN_pos, hCN_low⟩ := hCbound N le_rfl
  have hprod_α : 0 < ∏ t ∈ Finset.range N, (1 + α t) :=
    Finset.prod_pos fun t ht => hα t (Finset.mem_range.mp ht)
  have hprod_β : 0 ≤ ∏ t ∈ Finset.range N, (1 + β t) :=
    Finset.prod_nonneg fun t ht => hβ t (Finset.mem_range.mp ht)
  have hdiv1 := div_le_div_of_nonneg_right (hPbound N le_rfl) (le_of_lt hCN_pos)
  have hdiv2 := div_le_div_of_nonneg_left (mul_nonneg hprod_β hP0) (mul_pos hprod_α hC0) hCN_low
  rw [Finset.prod_div_distrib]
  linarith [show ((∏ t ∈ Finset.range N, (1 + β t)) * P 0) /
      ((∏ t ∈ Finset.range N, (1 + α t)) * C 0) =
      ((∏ t ∈ Finset.range N, (1 + β t)) / (∏ t ∈ Finset.range N, (1 + α t))) * (P 0 / C 0)
    by ring]

/-- **Exponential Ratchet Gap Contraction**: if `β t ≤ α t - δ` for all `t < N`, then
`P N / C N ≤ exp(-δ * ∑_{t < N} 1 / (1 + α t)) * (P 0 / C 0)`. -/
theorem relative_private_clean_contraction_exp (C P α β : ℕ → ℝ) (δ : ℝ) (N : ℕ)
    (hC0 : 0 < C 0) (hP0 : 0 ≤ P 0)
    (hα : ∀ t < N, 0 < 1 + α t) (hβ : ∀ t < N, 0 ≤ 1 + β t)
    (hCstep : ∀ t < N, (1 + α t) * C t ≤ C (t + 1))
    (hPstep : ∀ t < N, P (t + 1) ≤ (1 + β t) * P t)
    (hgap : ∀ t < N, β t ≤ α t - δ) :
    P N / C N ≤ Real.exp (-δ * ∑ t ∈ Finset.range N, 1 / (1 + α t)) * (P 0 / C 0) := by
  have hrat := relative_private_clean_contraction C P α β N hC0 hP0 hα hβ hCstep hPstep
  have hprod_le : ∏ t ∈ Finset.range N, (1 + β t) / (1 + α t) ≤
      ∏ t ∈ Finset.range N, Real.exp (-δ / (1 + α t)) := by
    refine Finset.prod_le_prod₀
      (fun t ht => div_nonneg (hβ t (Finset.mem_range.mp ht))
        (le_of_lt (hα t (Finset.mem_range.mp ht)))) fun t ht => ?_
    have htN := Finset.mem_range.mp ht
    exact le_trans (step_ratio_le_sub_div (hα t htN) (hgap t htN))
      (by linarith [Real.add_one_le_exp (-δ / (1 + α t)),
        show -δ / (1 + α t) = -(δ / (1 + α t)) by ring])
  have hexp_eq : ∏ t ∈ Finset.range N, Real.exp (-δ / (1 + α t)) =
      Real.exp (-δ * ∑ t ∈ Finset.range N, 1 / (1 + α t)) := by
    rw [← Real.exp_sum, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun t _ => by ring
  rw [hexp_eq] at hprod_le
  exact le_trans hrat (mul_le_mul_of_nonneg_right hprod_le (div_nonneg hP0 (le_of_lt hC0)))

/-- **Uniform Exponential & Geometric Contraction** under capped growth `α t ≤ αMax` (`δ ≥ 0`). -/
theorem relative_private_clean_contraction_uniform
    (C P α β : ℕ → ℝ) (δ αMax : ℝ) (N : ℕ)
    (hC0 : 0 < C 0) (hP0 : 0 ≤ P 0) (hδ : 0 ≤ δ)
    (hα : ∀ t < N, 0 < 1 + α t) (hαMax : ∀ t < N, α t ≤ αMax)
    (hβ : ∀ t < N, 0 ≤ 1 + β t)
    (hCstep : ∀ t < N, (1 + α t) * C t ≤ C (t + 1))
    (hPstep : ∀ t < N, P (t + 1) ≤ (1 + β t) * P t)
    (hgap : ∀ t < N, β t ≤ α t - δ) :
    P N / C N ≤ (1 - δ / (1 + αMax)) ^ N * (P 0 / C 0) ∧
    P N / C N ≤ Real.exp (-(N : ℝ) * δ / (1 + αMax)) * (P 0 / C 0) := by
  have hrat := relative_private_clean_contraction C P α β N hC0 hP0 hα hβ hCstep hPstep
  have hP0C0 : 0 ≤ P 0 / C 0 := div_nonneg hP0 (le_of_lt hC0)
  have hgeom_prod : ∏ t ∈ Finset.range N, (1 + β t) / (1 + α t) ≤ (1 - δ / (1 + αMax)) ^ N := by
    calc ∏ t ∈ Finset.range N, (1 + β t) / (1 + α t)
        ≤ ∏ _t ∈ Finset.range N, (1 - δ / (1 + αMax)) :=
          Finset.prod_le_prod₀
            (fun t ht => div_nonneg (hβ t (Finset.mem_range.mp ht))
              (le_of_lt (hα t (Finset.mem_range.mp ht))))
            fun t ht => by
              have htN := Finset.mem_range.mp ht
              have h1 := step_ratio_le_sub_div (hα t htN) (hgap t htN)
              have h2 : δ / (1 + αMax) ≤ δ / (1 + α t) :=
                div_le_div_of_nonneg_left hδ (hα t htN) (by linarith [hαMax t htN])
              linarith
      _ = (1 - δ / (1 + αMax)) ^ N := by simp
  have hexp_raw := relative_private_clean_contraction_exp C P α β δ N hC0 hP0 hα hβ hCstep hPstep hgap
  have hsum_ge : (N : ℝ) / (1 + αMax) ≤ ∑ t ∈ Finset.range N, 1 / (1 + α t) := by
    calc (N : ℝ) / (1 + αMax) = ∑ _t ∈ Finset.range N, 1 / (1 + αMax) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ t ∈ Finset.range N, 1 / (1 + α t) :=
          Finset.sum_le_sum fun t ht => one_div_le_one_div_of_le (hα t (Finset.mem_range.mp ht))
            (by linarith [hαMax t (Finset.mem_range.mp ht)])
  have hexp_arg : -δ * ∑ t ∈ Finset.range N, 1 / (1 + α t) ≤ -(N : ℝ) * δ / (1 + αMax) := by
    nlinarith [show -δ * ((N : ℝ) / (1 + αMax)) = -(N : ℝ) * δ / (1 + αMax) by ring]
  exact ⟨le_trans hrat (mul_le_mul_of_nonneg_right hgeom_prod hP0C0),
    le_trans hexp_raw (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_arg) hP0C0)⟩

/-- Metric-Ratchet specialization for `schurFine` along a `Sym2Metric` Ratchet trajectory. -/
theorem ratchet_schurFine_private_contraction (G : ℕ → Sym2Metric) (P α β : ℕ → ℝ) (N : ℕ)
    (hG0 : (G 0).IsPD) (hP0 : 0 ≤ P 0)
    (hα : ∀ t < N, 0 < 1 + α t) (hβ : ∀ t < N, 0 ≤ 1 + β t)
    (hGstep : ∀ t < N, RelLowerBound (G t) (G (t + 1)) (1 + α t))
    (hPstep : ∀ t < N, P (t + 1) ≤ (1 + β t) * P t) :
    P N / (G N).schurFine ≤
      (∏ t ∈ Finset.range N, (1 + β t) / (1 + α t)) * (P 0 / (G 0).schurFine) := by
  have hPD : ∀ t ≤ N, (G t).IsPD := fun t ht =>
    (ratchet_relLowerBound G (fun k => 1 + α k) t hG0
      (fun k hk => hα k (lt_of_lt_of_le hk ht))
      (fun k hk => hGstep k (lt_of_lt_of_le hk ht))).1
  refine relative_private_clean_contraction (fun t => (G t).schurFine) P α β N
    hG0.schurFine_pos hP0 hα hβ ?_ hPstep
  intro t ht
  exact (relLowerBound_implies_det_and_schur (hPD t (Nat.le_of_lt ht))
    (hα t ht) (hGstep t ht)).2.2.1

end
end
end Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric
