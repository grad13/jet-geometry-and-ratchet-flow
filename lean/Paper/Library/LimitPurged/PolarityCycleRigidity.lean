module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
import Mathlib.Tactic

/-!
# Paper.Library.LimitPurged.PolarityCycleRigidity — Signed-Polarity Propagation & Cycle Holonomy

Reusable primitives and helper lemmas for multi-invariant scaling rigidity, signed-polarity
propagation, three-species cycle obstructions, two-path scaling holonomy pinning, and
existential/universal dimensionless cut quarantine.
-/

namespace Paper.Library.LimitPurged.PolarityCycleRigidity

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- One-sided directed edge on the signed polarity graph: `g * su_src - β ≤ su_dst`
(where `su = σ * log x` with polarity `σ ∈ {+1, -1}` and log-gain `g > 0`). -/
def PolarityEdge (g β su_src su_dst : ℝ) : Prop :=
  g * su_src - β ≤ su_dst

/-- Two-sided logarithmic observable balance coupling `|a * u + b * v| ≤ B`, expressing
`e^{-B} ≤ x^a * y^b ≤ e^B` in log-scale coordinates `u = log x`, `v = log y`. -/
def BalancedCoupling (a b B u v : ℝ) : Prop :=
  |a * u + b * v| ≤ B

/-- Directed signed-polarity path propagation and unary-capped contradiction:
across `k` directed polarity edges (`g s > 0`, `β s ∈ ℝ`), `su (Fin.last k) ≥ G * su 0 - C`
with `G > 0`; if the destination also carries an opposing cap `su (Fin.last k) ≤ U`, then
`su 0 > (U + C) / G` is strictly infeasible. -/
lemma polarity_path_propagation :
    ∀ (k : ℕ) (g β : Fin k → ℝ) (su : Fin (k + 1) → ℝ),
      (∀ s, 0 < g s) →
      (∀ s : Fin k, PolarityEdge (g s) (β s) (su s.castSucc) (su s.succ)) →
      ∃ G C : ℝ, 0 < G ∧ PolarityEdge G C (su 0) (su (Fin.last k)) ∧
        (∀ U : ℝ, su (Fin.last k) ≤ U → (U + C) / G < su 0 → False)
  | 0, _, _, su, _, _ => by
      refine ⟨1, 0, zero_lt_one, ?_, ?_⟩
      · unfold PolarityEdge
        change 1 * su 0 - 0 ≤ su 0
        linarith
      · intro U hU hlt
        change su 0 ≤ U at hU
        linarith
  | k + 1, g, β, su, hg, hedge => by
      obtain ⟨G0, C0, hG0, hpath0, _⟩ :=
        polarity_path_propagation k (fun s => g s.castSucc) (fun s => β s.castSucc)
          (fun i => su i.castSucc) (fun s => hg s.castSucc)
          (fun s => hedge s.castSucc)
      let sl : Fin (k + 1) := Fin.last k
      have hlast : PolarityEdge (g sl) (β sl) (su sl.castSucc) (su sl.succ) := hedge sl
      have hsl_pos : 0 < g sl := hg sl
      have hG_pos : 0 < g sl * G0 := mul_pos hsl_pos hG0
      have hmul : g sl * (G0 * su 0 - C0) ≤ g sl * su sl.castSucc :=
        mul_le_mul_of_nonneg_left hpath0 hsl_pos.le
      have hcomb : PolarityEdge (g sl * G0) (g sl * C0 + β sl) (su 0) (su (Fin.last (k + 1))) := by
        unfold PolarityEdge at hlast ⊢
        rw [← Fin.succ_last k]
        linarith [hmul, hlast, show g sl * (G0 * su 0 - C0) - β sl =
          (g sl * G0) * su 0 - (g sl * C0 + β sl) by ring]
      refine ⟨g sl * G0, g sl * C0 + β sl, hG_pos, hcomb, ?_⟩
      intro U hU hlt
      unfold PolarityEdge at hcomb
      have h1 := (div_lt_iff₀ hG_pos).mp hlt
      linarith [show su 0 * (g sl * G0) = (g sl * G0) * su 0 by ring]

/-- Single-edge two-sided polarity propagation lower bound. -/
lemma edge_polarity_lower_bound {a b B u v : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : BalancedCoupling a b B u v) :
    (|a| / |b|) * |u| - B / |b| ≤ |v| := by
  have _ := ha
  have habs : |a| * |u| ≤ B + |b| * |v| := by
    calc
      |a| * |u| = |a * u| := (abs_mul a u).symm
      _ = |(a * u + b * v) - b * v| := by ring_nf
      _ ≤ |a * u + b * v| + |b * v| := abs_sub _ _
      _ ≤ B + |b| * |v| := by
        rw [abs_mul b v]
        linarith [show |a * u + b * v| ≤ B from h]
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hb_pos]
  linarith

/-- Arbitrary finite-path two-sided polarity swallowing across a connected component. -/
lemma path_polarity_swallowing :
    ∀ (k : ℕ) (a b B : Fin k → ℝ) (u : Fin (k + 1) → ℝ),
      (∀ s, a s ≠ 0) → (∀ s, b s ≠ 0) → (∀ s, 0 ≤ B s) →
      (∀ s : Fin k, BalancedCoupling (a s) (b s) (B s) (u s.castSucc) (u s.succ)) →
      ∃ A C : ℝ, 0 < A ∧ 0 ≤ C ∧ A * |u 0| - C ≤ |u (Fin.last k)| ∧
        (∀ M : ℝ, (M + C) / A < |u 0| → M < |u (Fin.last k)|)
  | 0, _, _, _, u, _, _, _, _ => by
      refine ⟨1, 0, zero_lt_one, le_rfl, ?_, ?_⟩
      · change 1 * |u 0| - 0 ≤ |u 0|
        linarith
      · intro M hM
        change M < |u 0|
        linarith
  | k + 1, a, b, B, u, ha, hb, hB, hcoupl => by
      obtain ⟨A0, C0, hA0, hC0, hbound0, _⟩ :=
        path_polarity_swallowing k (fun s => a s.castSucc) (fun s => b s.castSucc)
          (fun s => B s.castSucc) (fun i => u i.castSucc)
          (fun s => ha s.castSucc) (fun s => hb s.castSucc) (fun s => hB s.castSucc)
          (fun s => hcoupl s.castSucc)
      let sl : Fin (k + 1) := Fin.last k
      have hedge := edge_polarity_lower_bound (ha sl) (hb sl) (hcoupl sl)
      let r : ℝ := |a sl| / |b sl|
      let d : ℝ := B sl / |b sl|
      have hr_pos : 0 < r := div_pos (abs_pos.mpr (ha sl)) (abs_pos.mpr (hb sl))
      have hd_nn : 0 ≤ d := div_nonneg (hB sl) (abs_nonneg (b sl))
      have hA_pos : 0 < r * A0 := mul_pos hr_pos hA0
      have hC_nn : 0 ≤ r * C0 + d := add_nonneg (mul_nonneg hr_pos.le hC0) hd_nn
      have hmul : r * (A0 * |u 0| - C0) ≤ r * |u sl.castSucc| :=
        mul_le_mul_of_nonneg_left hbound0 hr_pos.le
      have hstep : (r * A0) * |u 0| - (r * C0 + d) ≤ |u (Fin.last (k + 1))| := by
        rw [← Fin.succ_last k]
        linarith [hmul, hedge, show r * (A0 * |u 0| - C0) - d =
          (r * A0) * |u 0| - (r * C0 + d) by ring]
      refine ⟨r * A0, r * C0 + d, hA_pos, hC_nn, hstep, ?_⟩
      intro M hM
      have h1 := (div_lt_iff₀ hA_pos).mp hM
      linarith [show |u 0| * (r * A0) = (r * A0) * |u 0| by ring]

/-- Complete Three-Species Polarity-Cycle Obstruction Classification:
1. **Scale-Invariant Same-Polarity Pinch (`G = 1, β < 0`)**: infeasible at ALL scales.
2. **Super-Unit Same-Polarity Cycle (`G > 1`)**: caps `su ≤ β / (G - 1)`.
3. **Sign-Flip Conflict Cycle (`su → -su`, `G > 0`)**: caps `su ≤ β / (1 + G)` unconditionally. -/
lemma three_polarity_cycle_obstructions :
    (∀ β : ℝ, β < 0 → ¬ ∃ su : ℝ, PolarityEdge 1 β su su) ∧
    (∀ G β su : ℝ, 1 < G → PolarityEdge G β su su → su ≤ β / (G - 1)) ∧
    (∀ G β su : ℝ, 0 < G → PolarityEdge G β su (-su) → su ≤ β / (1 + G)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ ⟨su, h⟩
    unfold PolarityEdge at h
    linarith
  · intro G β su hG h
    unfold PolarityEdge at h
    have hpos : 0 < G - 1 := sub_pos.mpr hG
    rw [le_div_iff₀ hpos]
    linarith [show su * (G - 1) = G * su - su by ring]
  · intro G β su hG h
    unfold PolarityEdge at h
    have hpos : 0 < 1 + G := by linarith
    rw [le_div_iff₀ hpos]
    linarith [show su * (1 + G) = su + G * su by ring]

/-- Two non-collinear couplings (`a₁ * b₂ - a₂ * b₁ ≠ 0`, non-unit scaling holonomy)
strictly pin both `|u|` and `|v|` inside an explicit finite box. -/
lemma cycle_two_path_holonomy_pinning {a1 b1 B1 a2 b2 B2 u v : ℝ}
    (hdet : a1 * b2 - a2 * b1 ≠ 0)
    (h1 : BalancedCoupling a1 b1 B1 u v) (h2 : BalancedCoupling a2 b2 B2 u v) :
    |u| ≤ (|b2| * B1 + |b1| * B2) / |a1 * b2 - a2 * b1| ∧
      |v| ≤ (|a2| * B1 + |a1| * B2) / |a1 * b2 - a2 * b1| := by
  have hdet_pos : 0 < |a1 * b2 - a2 * b1| := abs_pos.mpr hdet
  have hu_prod : |a1 * b2 - a2 * b1| * |u| ≤ |b2| * B1 + |b1| * B2 := by
    calc
      |a1 * b2 - a2 * b1| * |u| = |(a1 * b2 - a2 * b1) * u| := (abs_mul _ _).symm
      _ = |b2 * (a1 * u + b1 * v) - b1 * (a2 * u + b2 * v)| := by ring_nf
      _ ≤ |b2 * (a1 * u + b1 * v)| + |b1 * (a2 * u + b2 * v)| := abs_sub _ _
      _ = |b2| * |a1 * u + b1 * v| + |b1| * |a2 * u + b2 * v| := by rw [abs_mul, abs_mul]
      _ ≤ |b2| * B1 + |b1| * B2 :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg b2))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg b1))
  have hv_prod : |a1 * b2 - a2 * b1| * |v| ≤ |a2| * B1 + |a1| * B2 := by
    calc
      |a1 * b2 - a2 * b1| * |v| = |(a1 * b2 - a2 * b1) * v| := (abs_mul _ _).symm
      _ = |a1 * (a2 * u + b2 * v) - a2 * (a1 * u + b1 * v)| := by ring_nf
      _ ≤ |a1 * (a2 * u + b2 * v)| + |a2 * (a1 * u + b1 * v)| := abs_sub _ _
      _ = |a1| * |a2 * u + b2 * v| + |a2| * |a1 * u + b1 * v| := by rw [abs_mul, abs_mul]
      _ ≤ |a2| * B1 + |a1| * B2 := by
        have hA1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg a1)
        have hA2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg a2)
        linarith
  exact ⟨(le_div_iff₀ hdet_pos).mpr (by rw [mul_comm]; exact hu_prod),
    (le_div_iff₀ hdet_pos).mpr (by rw [mul_comm]; exact hv_prod)⟩

/-- Law 3a: Necessary and sufficient quarantine condition (Dimensionless Cut `a = 0`). -/
lemma dimensionless_cut_quarantine_iff (a b B : ℝ) (hB : 0 ≤ B) :
    a = 0 ↔
      (∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℝ, ∃ u_inf u_core : ℝ,
        M < |u_inf| ∧ |u_core| ≤ K ∧ BalancedCoupling a b B u_inf u_core) := by
  constructor
  · intro ha
    refine ⟨0, le_rfl, fun M => ⟨max M 0 + 1, 0, ?_, ?_, ?_⟩⟩
    · have hpos : 0 < max M 0 + 1 := by positivity
      rw [abs_of_pos hpos]
      linarith [le_max_left M 0]
    · simp
    · unfold BalancedCoupling
      rw [ha]
      simpa using hB
  · rintro ⟨K, _, hforall⟩
    by_contra ha
    have ha_pos : 0 < |a| := abs_pos.mpr ha
    let M : ℝ := (B + |b| * K) / |a|
    obtain ⟨u_inf, u_core, hM_lt, hcore_le, hcoupl⟩ := hforall M
    have hprod_le : |a| * |u_inf| ≤ B + |b| * K := by
      calc
        |a| * |u_inf| = |a * u_inf| := (abs_mul a u_inf).symm
        _ = |(a * u_inf + b * u_core) - b * u_core| := by ring_nf
        _ ≤ |a * u_inf + b * u_core| + |b * u_core| := abs_sub _ _
        _ = |a * u_inf + b * u_core| + |b| * |u_core| := by rw [abs_mul b u_core]
        _ ≤ B + |b| * K :=
          add_le_add hcoupl (mul_le_mul_of_nonneg_left hcore_le (abs_nonneg b))
    have hprod_gt : B + |b| * K < |a| * |u_inf| := by
      have h1 := (div_lt_iff₀ ha_pos).mp hM_lt
      linarith [show |u_inf| * |a| = |a| * |u_inf| by ring]
    linarith

/-- Law 3a (universal variant): `BalancedCoupling a b B u_inf u_core` holds for all
`u_inf : ℝ` and all `|u_core| ≤ K` (`0 ≤ K`) iff `a = 0 ∧ |b| * K ≤ B`. -/
lemma dimensionless_cut_quarantine_forall_iff (a b B K : ℝ) (hK : 0 ≤ K) :
    (a = 0 ∧ |b| * K ≤ B) ↔
      (∀ u_inf u_core : ℝ, |u_core| ≤ K → BalancedCoupling a b B u_inf u_core) := by
  constructor
  · rintro ⟨ha, hbK⟩ u_inf u_core hcore
    unfold BalancedCoupling
    rw [ha, zero_mul, zero_add, abs_mul]
    exact (mul_le_mul_of_nonneg_left hcore (abs_nonneg b)).trans hbK
  · intro hall
    have hB : 0 ≤ B := (abs_nonneg _).trans (hall 0 0 (by simpa using hK))
    have ha : a = 0 := by
      by_contra hne
      have ha_pos : 0 < |a| := abs_pos.mpr hne
      have h := hall ((B + 1) / |a|) 0 (by simpa using hK)
      unfold BalancedCoupling at h
      rw [mul_zero, add_zero, abs_mul, abs_of_pos (div_pos (by linarith) ha_pos),
        mul_div_cancel₀ _ ha_pos.ne'] at h
      linarith
    have hbK : |b| * K ≤ B := by
      have h := hall 0 K (by rw [abs_of_nonneg hK])
      unfold BalancedCoupling at h
      rw [mul_zero, zero_add, abs_mul, abs_of_nonneg hK] at h
      exact h
    exact ⟨ha, hbK⟩

/-- Law 3a (unbounded universal variant): for `0 ≤ K`, arbitrarily large `|u_inf|` coexists
with all `|u_core| ≤ K` under `BalancedCoupling a b B` iff `a = 0 ∧ |b| * K ≤ B`. -/
lemma dimensionless_cut_quarantine_unbounded_forall_iff (a b B K : ℝ) (hK : 0 ≤ K) :
    (a = 0 ∧ |b| * K ≤ B) ↔
      (∀ M : ℝ, ∃ u_inf : ℝ, M < |u_inf| ∧
        ∀ u_core : ℝ, |u_core| ≤ K → BalancedCoupling a b B u_inf u_core) := by
  constructor
  · intro h M
    refine ⟨max M 0 + 1, ?_, (dimensionless_cut_quarantine_forall_iff a b B K hK).mp h _⟩
    have hpos : 0 < max M 0 + 1 := by positivity
    rw [abs_of_pos hpos]
    linarith [le_max_left M 0]
  · intro hforall
    obtain ⟨_, _, h0⟩ := hforall 0
    have hB : 0 ≤ B := (abs_nonneg _).trans (h0 0 (by simpa using hK))
    have ha : a = 0 := (dimensionless_cut_quarantine_iff a b B hB).mpr ⟨K, hK, fun M => by
      obtain ⟨u_inf, hM, hcore⟩ := hforall M
      exact ⟨u_inf, 0, hM, by simpa using hK, hcore 0 (by simpa using hK)⟩⟩
    have hK_bd := h0 K (by rw [abs_of_nonneg hK])
    unfold BalancedCoupling at hK_bd
    rw [ha, zero_mul, zero_add, abs_mul, abs_of_nonneg hK] at hK_bd
    exact ⟨ha, hK_bd⟩

end
end
end Paper.Library.LimitPurged.PolarityCycleRigidity
