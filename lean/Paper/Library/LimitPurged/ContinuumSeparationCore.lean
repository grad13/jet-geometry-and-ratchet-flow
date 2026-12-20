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
# Paper.Library.LimitPurged.ContinuumSeparationCore — Kink Collapse & Compositional Remainder

Reusable lemmas for single-link continuum contamination, ReLU kink zero-radius collapse,
exponential cascade across `d` continuum links, depth-`L` compositional Taylor remainder
recursion (`cor:part5-compositional-taylor-collapse`), and `M = 0` discrete-core scale
invariance.
-/

namespace Paper.Library.LimitPurged.ContinuumSeparationCore

open scoped BigOperators
open Paper.Definition.ModelAxioms.M1_RedundantJetFiber

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Part (1): For `relu z = max z 0`, no finite quadratic smoothness bound `M * z ^ 2`
around `0` can hold across `[-δ, δ]` for any candidate slope `a : ℝ` and radius `δ > 0`. -/
lemma relu_kink_zero_radius_collapse (a M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ z : ℝ, |z| ≤ δ ∧ |relu z - a * z| > M * z ^ 2 := by
  let r : ℝ := min δ (1 / (4 * (M + 1)))
  have hM1_pos : (0 : ℝ) < 4 * (M + 1) := by linarith
  have hr_pos : 0 < r := lt_min hδ (div_pos zero_lt_one hM1_pos)
  have hr_le_δ : r ≤ δ := min_le_left _ _
  have hr_le_frac : r ≤ 1 / (4 * (M + 1)) := min_le_right _ _
  have hr_mul : r * (4 * (M + 1)) ≤ 1 := (le_div_iff₀ hM1_pos).mp hr_le_frac
  have hMr : M * r < 1 / 2 := by
    linarith [hr_pos, hr_mul, show 4 * (M * r) + 4 * r = r * (4 * (M + 1)) by ring]
  have hMr2 : M * r ^ 2 < (1 / 2) * r := by
    have hmul : (M * r) * r < (1 / 2) * r := mul_lt_mul_of_pos_right hMr hr_pos
    linarith [show (M * r) * r = M * r ^ 2 by ring]
  by_cases ha : a ≤ 1 / 2
  · refine ⟨r, by rw [abs_of_pos hr_pos]; exact hr_le_δ, ?_⟩
    unfold relu
    rw [max_eq_left hr_pos.le]
    have hmul : (1 / 2 : ℝ) * r ≤ (1 - a) * r :=
      mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
    have hge : (1 / 2) * r ≤ r - a * r := by
      linarith [hmul, show (1 - a) * r = r - a * r by ring]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have ha' : 1 / 2 < a := lt_of_not_ge ha
    refine ⟨-r, by rw [abs_neg, abs_of_pos hr_pos]; exact hr_le_δ, ?_⟩
    unfold relu
    rw [max_eq_right (by linarith)]
    have hmul : (1 / 2) * r < a * r := mul_lt_mul_of_pos_right ha' hr_pos
    have hgt : (1 / 2) * r < 0 - a * (-r) := by
      linarith [hmul, show a * r = 0 - a * (-r) by ring]
    rw [abs_of_nonneg (by linarith), show (-r) ^ 2 = r ^ 2 by ring]
    linarith

/-- Part (2a): A single continuous cubic remainder `M * r ^ 3` against quadratic gain
`α * r ^ 2` strictly caps `r < α / M` and forces cubic step-count blowup. -/
lemma single_link_cubic_blowup (α M Δ r T : ℝ)
    (hα : 0 < α) (hM : 0 < M) (hΔ : 0 < Δ) (hr : 0 < r)
    (hnet : α * r ^ 2 - M * r ^ 3 > 0) (hT : Δ / (α * r ^ 2) ≤ T) :
    r < α / M ∧ Δ * M ^ 2 / α ^ 3 < T := by
  have hfact : α * r ^ 2 - M * r ^ 3 = r ^ 2 * (α - M * r) := by ring
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  rw [hfact] at hnet
  have hsub_pos : 0 < α - M * r := (mul_pos_iff_of_pos_left hr2_pos).mp hnet
  have hr_lt : r < α / M := (lt_div_iff₀ hM).mpr (by linarith)
  have hMr_pos : 0 < M * r := mul_pos hM hr
  have hsq_lt : M ^ 2 * r ^ 2 < α ^ 2 := by
    have hpos : 0 < (α - M * r) * (α + M * r) := mul_pos hsub_pos (by linarith)
    linarith [show (α - M * r) * (α + M * r) = α ^ 2 - M ^ 2 * r ^ 2 by ring]
  have hprod_lt : Δ * M ^ 2 * (α * r ^ 2) < Δ * α ^ 3 := by
    have hpos : 0 < (Δ * α) * (α ^ 2 - M ^ 2 * r ^ 2) :=
      mul_pos (mul_pos hΔ hα) (by linarith)
    linarith [show Δ * α ^ 3 - Δ * M ^ 2 * (α * r ^ 2) =
      (Δ * α) * (α ^ 2 - M ^ 2 * r ^ 2) by ring]
  have hlt_T : Δ * M ^ 2 / α ^ 3 < Δ / (α * r ^ 2) :=
    (div_lt_div_iff₀ (pow_pos hα 3) (mul_pos hα hr2_pos)).mpr hprod_lt
  exact ⟨hr_lt, lt_of_lt_of_le hlt_T hT⟩

/-- Part (2b): Across `d` sequential links inheriting `rd ≤ (α / M) ^ d * r0`, any
downstream step bound `Td ≥ Δ / (α * rd ^ 2)` incurs exponential blowup. -/
lemma d_link_exponential_cascade (α M Δ r0 rd Td : ℝ) (d : ℕ)
    (hα : 0 < α) (hM : 0 < M) (hΔ : 0 < Δ) (hr0 : 0 < r0) (hrd : 0 < rd)
    (hred : rd ≤ (α / M) ^ d * r0) (hTd : Δ / (α * rd ^ 2) ≤ Td) :
    Δ / (α * r0 ^ 2) * (M / α) ^ (2 * d) ≤ Td := by
  have hpow_αM_pos : 0 < (α / M) ^ (2 * d) := pow_pos (div_pos hα hM) (2 * d)
  have hsq_bound : rd ^ 2 ≤ (α / M) ^ (2 * d) * r0 ^ 2 := by
    have h0 : 0 ≤ ((α / M) ^ d * r0 - rd) * ((α / M) ^ d * r0 + rd) :=
      mul_nonneg (by linarith) (by linarith)
    have h1 : rd ^ 2 ≤ ((α / M) ^ d * r0) ^ 2 := by
      linarith [show ((α / M) ^ d * r0 - rd) * ((α / M) ^ d * r0 + rd) =
        ((α / M) ^ d * r0) ^ 2 - rd ^ 2 by ring]
    have h2 : ((α / M) ^ d * r0) ^ 2 = (α / M) ^ (2 * d) * r0 ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm d 2]
    linarith
  have hdiv_le : Δ / (α * ((α / M) ^ (2 * d) * r0 ^ 2)) ≤ Δ / (α * rd ^ 2) :=
    div_le_div_of_nonneg_left hΔ.le (mul_pos hα (sq_pos_of_pos hrd))
      (mul_le_mul_of_nonneg_left hsq_bound hα.le)
  have hinv : (M / α) ^ (2 * d) * (α / M) ^ (2 * d) = 1 := by
    rw [← mul_pow, show (M / α) * (α / M) = 1 by field_simp, one_pow]
  have hr02_pos : 0 < r0 ^ 2 := sq_pos_of_pos hr0
  have heq : Δ / (α * r0 ^ 2) * (M / α) ^ (2 * d) =
      Δ / (α * ((α / M) ^ (2 * d) * r0 ^ 2)) := by
    have hdenA : α * r0 ^ 2 ≠ 0 := (mul_pos hα hr02_pos).ne'
    have hdenB : α * ((α / M) ^ (2 * d) * r0 ^ 2) ≠ 0 :=
      (mul_pos hα (mul_pos hpow_αM_pos hr02_pos)).ne'
    rw [eq_div_iff hdenB]
    calc
      Δ / (α * r0 ^ 2) * (M / α) ^ (2 * d) * (α * ((α / M) ^ (2 * d) * r0 ^ 2))
          = (Δ / (α * r0 ^ 2) * (α * r0 ^ 2)) *
              ((M / α) ^ (2 * d) * (α / M) ^ (2 * d)) := by ring
      _ = Δ * 1 := by rw [div_mul_cancel₀ _ hdenA, hinv]
      _ = Δ := mul_one Δ
  rw [heq]
  exact le_trans hdiv_le hTd

/-- Part (3): Closed discrete algebraic core (`M = 0`) preserves `O(1)` scale invariance. -/
lemma closed_discrete_core_scale_invariance (α Δ r0 : ℝ)
    (hα : 0 < α) (hΔ : 0 < Δ) (hr0 : 0 < r0) :
    (∀ r > 0, 0 < α * r ^ 2 - 0 * r ^ 3) ∧
      (∃ T : ℝ, T = Δ / (α * r0 ^ 2) ∧ 0 < T) := by
  refine ⟨fun r hr => ?_, Δ / (α * r0 ^ 2), rfl, div_pos hΔ (mul_pos hα (sq_pos_of_pos hr0))⟩
  rw [zero_mul, sub_zero]
  exact mul_pos hα (sq_pos_of_pos hr)

/-! ## Depth-`L` Compositional Lipschitz & Taylor Remainder Recursion -/

/-- Cumulative Lipschitz product `Λ_ℓ = ∏_{s < ℓ} G_s` (`Λ_0 = 1`). -/
def cumLip (G : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | ℓ + 1 => G ℓ * cumLip G ℓ

/-- Compositional Taylor remainder recursion `K̃_0 = 0`,
`K̃_{ℓ+1} = G_ℓ * K̃_ℓ + K_ℓ * Λ_ℓ ^ 2`. -/
def compRem (G K : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | ℓ + 1 => G ℓ * compRem G K ℓ + K ℓ * (cumLip G ℓ) ^ 2

/-- Depth-`ℓ` composed layer map `f_{ℓ-1} ∘ ⋯ ∘ f_0`. -/
def compMap (E : ℕ → Type) (f : ∀ ℓ, E ℓ → E (ℓ + 1)) : ∀ ℓ, E 0 → E ℓ
  | 0, x => x
  | ℓ + 1, x => f ℓ (compMap E f ℓ x)

/-- Depth-`ℓ` composed chain-rule differential `Df_{ℓ-1} ∘ ⋯ ∘ Df_0`. -/
def compLin (E : ℕ → Type)
    [∀ ℓ, AddCommGroup (E ℓ)] [∀ ℓ, Module ℝ (E ℓ)]
    (f : ∀ ℓ, E ℓ → E (ℓ + 1)) (Df : ∀ ℓ, E ℓ → E ℓ →ₗ[ℝ] E (ℓ + 1)) :
    ∀ ℓ, E 0 → E 0 →ₗ[ℝ] E ℓ
  | 0, _ => LinearMap.id
  | ℓ + 1, x => (Df ℓ (compMap E f ℓ x)).comp (compLin E f Df ℓ x)

lemma cumLip_eq_prod_range (G : ℕ → ℝ) (ℓ : ℕ) :
    cumLip G ℓ = ∏ s ∈ Finset.range ℓ, G s := by
  induction ℓ with
  | zero => simp only [cumLip, Finset.prod_range_zero]
  | succ ℓ ih =>
    rw [cumLip, ih, Finset.prod_range_succ, mul_comm]

lemma cumLip_pos (G : ℕ → ℝ) (ℓ : ℕ) (hG : ∀ s < ℓ, 0 < G s) : 0 < cumLip G ℓ := by
  induction ℓ with
  | zero => exact zero_lt_one
  | succ ℓ ih =>
    exact mul_pos (hG ℓ (Nat.lt_succ_self ℓ)) (ih fun s hs => hG s (Nat.lt_succ_of_lt hs))

lemma cumLip_ge_pow (G : ℕ → ℝ) (G₀ : ℝ) (ℓ : ℕ)
    (hG0 : 0 ≤ G₀) (hG : ∀ s < ℓ, G₀ ≤ G s) : G₀ ^ ℓ ≤ cumLip G ℓ := by
  induction ℓ with
  | zero => simp only [cumLip, pow_zero, le_rfl]
  | succ ℓ ih =>
    have hs := hG ℓ (Nat.lt_succ_self ℓ)
    have ih' := ih fun s h => hG s (Nat.lt_succ_of_lt h)
    rw [cumLip, pow_succ, mul_comm (G₀ ^ ℓ) G₀]
    exact mul_le_mul hs ih' (pow_nonneg hG0 ℓ) (le_trans hG0 hs)

lemma compRem_eq_zero_of_forall_zero (G K : ℕ → ℝ) (L : ℕ)
    (hK : ∀ s < L, K s = 0) : compRem G K L = 0 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [compRem, ih fun s hs => hK s (Nat.lt_succ_of_lt hs), hK L (Nat.lt_succ_self L)]
    ring

/-- Exact closed sum over `Finset.range L`. -/
lemma compRem_eq_sum_range (G K : ℕ → ℝ) (L : ℕ) :
    compRem G K L =
      ∑ j ∈ Finset.range L,
        (∏ s ∈ Finset.Ico (j + 1) L, G s) * K j * (cumLip G j) ^ 2 := by
  induction L with
  | zero => simp only [compRem, Finset.sum_range_zero]
  | succ L ih =>
    simp only [compRem, ih, Finset.sum_range_succ, Finset.Ico_self,
      Finset.prod_empty, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hj))]
    ring

/-- Exact closed sum over `Fin L`:
`K̃_L = ∑ j : Fin L, (∏ s ∈ Finset.univ.filter (j < ·), G s) * K j * Λ_j ^ 2`. -/
lemma compRem_eq_sum_fin (G K : ℕ → ℝ) (L : ℕ) :
    compRem G K L =
      ∑ j : Fin L,
        (∏ s ∈ Finset.univ.filter (fun s : Fin L => j < s), G s.val) *
          K j.val * (cumLip G j.val) ^ 2 := by
  have hinner : ∀ j : Fin L,
      ∏ s ∈ Finset.univ.filter (fun s : Fin L => j < s), G s.val =
        ∏ s ∈ Finset.Ico (j.val + 1) L, G s := by
    intro j
    refine Finset.prod_bij (fun (s : Fin L) _ => s.val) ?_ ?_ ?_ ?_
    · intro s hs
      exact Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt (Finset.mem_filter.mp hs).2, s.isLt⟩
    · intro s₁ _ s₂ _ h
      exact Fin.ext h
    · intro n hn
      have hn' := Finset.mem_Ico.mp hn
      exact ⟨⟨n, hn'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_succ_le hn'.1⟩, rfl⟩
    · intro _ _
      rfl
  rw [compRem_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range
      (fun j => (∏ s ∈ Finset.Ico (j + 1) L, G s) * K j * (cumLip G j) ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hinner j]

/-- Inductive depth-`L` Lipschitz and quadratic Taylor remainder bounds for composed maps. -/
lemma compMap_lipschitz_and_taylor
    (E : ℕ → Type) [∀ ℓ, SeminormedAddCommGroup (E ℓ)] [∀ ℓ, NormedSpace ℝ (E ℓ)]
    (f : ∀ ℓ, E ℓ → E (ℓ + 1)) (Df : ∀ ℓ, E ℓ → E ℓ →ₗ[ℝ] E (ℓ + 1))
    (G K : ℕ → ℝ) (L : ℕ)
    (hG : ∀ ℓ < L, 0 < G ℓ) (hK : ∀ ℓ < L, 0 ≤ K ℓ)
    (hLip : ∀ ℓ < L, ∀ x y : E ℓ, ‖f ℓ y - f ℓ x‖ ≤ G ℓ * ‖y - x‖)
    (hDf : ∀ ℓ < L, ∀ x v : E ℓ, ‖Df ℓ x v‖ ≤ G ℓ * ‖v‖)
    (hTay : ∀ ℓ < L, ∀ x y : E ℓ,
      ‖f ℓ y - f ℓ x - Df ℓ x (y - x)‖ ≤ K ℓ * ‖y - x‖ ^ 2) :
    (∀ x u : E 0,
      ‖compMap E f L (x + u) - compMap E f L x‖ ≤ cumLip G L * ‖u‖) ∧
    (∀ x u : E 0,
      ‖compMap E f L (x + u) - compMap E f L x - compLin E f Df L x u‖ ≤
        compRem G K L * ‖u‖ ^ 2) := by
  induction L with
  | zero =>
    refine ⟨fun x u => ?_, fun x u => ?_⟩
    · change ‖(x + u) - x‖ ≤ 1 * ‖u‖
      rw [add_sub_cancel_left, one_mul]
    · change ‖(x + u) - x - u‖ ≤ 0 * ‖u‖ ^ 2
      rw [add_sub_cancel_left, sub_self, norm_zero, zero_mul]
  | succ ℓ ih =>
    have hlt : ℓ < ℓ + 1 := Nat.lt_succ_self ℓ
    obtain ⟨ihL, ihT⟩ := ih
      (fun s hs => hG s (Nat.lt_succ_of_lt hs))
      (fun s hs => hK s (Nat.lt_succ_of_lt hs))
      (fun s hs => hLip s (Nat.lt_succ_of_lt hs))
      (fun s hs => hDf s (Nat.lt_succ_of_lt hs))
      (fun s hs => hTay s (Nat.lt_succ_of_lt hs))
    refine ⟨fun x u => ?_, fun x u => ?_⟩
    · let y := compMap E f ℓ x
      let y' := compMap E f ℓ (x + u)
      calc
        ‖f ℓ y' - f ℓ y‖ ≤ G ℓ * ‖y' - y‖ := hLip ℓ hlt y y'
        _ ≤ G ℓ * (cumLip G ℓ * ‖u‖) := mul_le_mul_of_nonneg_left (ihL x u) (hG ℓ hlt).le
        _ = cumLip G (ℓ + 1) * ‖u‖ := by dsimp only [cumLip]; ring
    · let y := compMap E f ℓ x
      let y' := compMap E f ℓ (x + u)
      let dy := compLin E f Df ℓ x u
      have hsplit : f ℓ y' - f ℓ y - Df ℓ y dy =
          (f ℓ y' - f ℓ y - Df ℓ y (y' - y)) + Df ℓ y ((y' - y) - dy) := by
        simp only [map_sub]
        abel
      have hsq : ‖y' - y‖ ^ 2 ≤ (cumLip G ℓ * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ihL x u) 2
      have h1 : ‖f ℓ y' - f ℓ y - Df ℓ y (y' - y)‖ ≤ K ℓ * (cumLip G ℓ * ‖u‖) ^ 2 :=
        le_trans (hTay ℓ hlt y y') (mul_le_mul_of_nonneg_left hsq (hK ℓ hlt))
      have h2 : ‖Df ℓ y ((y' - y) - dy)‖ ≤ G ℓ * (compRem G K ℓ * ‖u‖ ^ 2) :=
        le_trans (hDf ℓ hlt y ((y' - y) - dy))
          (mul_le_mul_of_nonneg_left (ihT x u) (hG ℓ hlt).le)
      have htri := norm_add_le (f ℓ y' - f ℓ y - Df ℓ y (y' - y)) (Df ℓ y ((y' - y) - dy))
      change ‖f ℓ y' - f ℓ y - Df ℓ y dy‖ ≤
        (G ℓ * compRem G K ℓ + K ℓ * (cumLip G ℓ) ^ 2) * ‖u‖ ^ 2
      rw [hsplit]
      linarith [htri, h1, h2, show K ℓ * (cumLip G ℓ * ‖u‖) ^ 2 +
        G ℓ * (compRem G K ℓ * ‖u‖ ^ 2) =
        (G ℓ * compRem G K ℓ + K ℓ * (cumLip G ℓ) ^ 2) * ‖u‖ ^ 2 by ring]

/-- Geometric-sum lower bound `K₀ * G₀ ^ (L - 1) * ∑_{j < L} G₀ ^ j ≤ K̃_L`. -/
lemma compRem_geom_sum_lower (G K : ℕ → ℝ) (G₀ K₀ : ℝ) (L : ℕ)
    (hG0 : 1 ≤ G₀) (hK0 : 0 ≤ K₀)
    (hG : ∀ ℓ < L, G₀ ≤ G ℓ) (hK : ∀ ℓ < L, K₀ ≤ K ℓ) :
    K₀ * G₀ ^ (L - 1) * (∑ j ∈ Finset.range L, G₀ ^ j) ≤ compRem G K L := by
  rw [compRem_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjL : j < L := Finset.mem_range.mp hj
  have htail : G₀ ^ (L - (j + 1)) ≤ ∏ s ∈ Finset.Ico (j + 1) L, G s := by
    calc
      G₀ ^ (L - (j + 1)) = ∏ _s ∈ Finset.Ico (j + 1) L, G₀ := by
        rw [Finset.prod_const, Nat.card_Ico]
      _ ≤ ∏ s ∈ Finset.Ico (j + 1) L, G s :=
        Finset.prod_le_prod₀ (fun _ _ => by linarith) fun s hs => hG s (Finset.mem_Ico.mp hs).2
  have hcum : G₀ ^ (2 * j) ≤ (cumLip G j) ^ 2 := by
    have hc := cumLip_ge_pow G G₀ j (by linarith) fun s hs => hG s (lt_trans hs hjL)
    have hsq := pow_le_pow_left₀ (pow_nonneg (by linarith) j) hc 2
    rwa [← pow_mul, mul_comm j 2] at hsq
  have h1 : G₀ ^ (L - (j + 1)) * K₀ ≤ (∏ s ∈ Finset.Ico (j + 1) L, G s) * K j :=
    mul_le_mul htail (hK j hjL) hK0 (le_trans (pow_nonneg (by linarith) _) htail)
  have h2 : G₀ ^ (L - (j + 1)) * K₀ * G₀ ^ (2 * j) ≤
      (∏ s ∈ Finset.Ico (j + 1) L, G s) * K j * (cumLip G j) ^ 2 :=
    mul_le_mul h1 hcum (pow_nonneg (by linarith) _)
      (mul_nonneg (le_trans (pow_nonneg (by linarith) _) htail) (le_trans hK0 (hK j hjL)))
  have hexp : L - (j + 1) + 2 * j = L - 1 + j := by omega
  have heq : K₀ * G₀ ^ (L - 1) * G₀ ^ j = G₀ ^ (L - (j + 1)) * K₀ * G₀ ^ (2 * j) := by
    calc
      K₀ * G₀ ^ (L - 1) * G₀ ^ j = K₀ * (G₀ ^ (L - 1) * G₀ ^ j) := by ring
      _ = K₀ * G₀ ^ (L - 1 + j) := by rw [← pow_add]
      _ = K₀ * G₀ ^ (L - (j + 1) + 2 * j) := by rw [hexp]
      _ = K₀ * (G₀ ^ (L - (j + 1)) * G₀ ^ (2 * j)) := by rw [pow_add]
      _ = G₀ ^ (L - (j + 1)) * K₀ * G₀ ^ (2 * j) := by ring
  rwa [heq]

/-- Uniform lower bound `K₀ * G₀ ^ (2 * (L - 1)) ≤ K̃_L` for `1 ≤ L`, `1 ≤ G₀`, `0 ≤ K₀`. -/
lemma compRem_uniform_lower (G K : ℕ → ℝ) (G₀ K₀ : ℝ) (L : ℕ)
    (hL : 1 ≤ L) (hG0 : 1 ≤ G₀) (hK0 : 0 ≤ K₀)
    (hG : ∀ ℓ < L, G₀ ≤ G ℓ) (hK : ∀ ℓ < L, K₀ ≤ K ℓ) :
    K₀ * G₀ ^ (2 * (L - 1)) ≤ compRem G K L := by
  have hG0_nn : 0 ≤ G₀ := by linarith
  have hsum : G₀ ^ (L - 1) ≤ ∑ j ∈ Finset.range L, G₀ ^ j :=
    Finset.single_le_sum (fun j _ => pow_nonneg hG0_nn j)
      (Finset.mem_range.mpr (Nat.sub_lt hL zero_lt_one))
  have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg hK0 (pow_nonneg hG0_nn (L - 1)))
  have hpow : K₀ * G₀ ^ (2 * (L - 1)) = K₀ * G₀ ^ (L - 1) * G₀ ^ (L - 1) := by
    rw [mul_assoc, ← pow_add, show L - 1 + (L - 1) = 2 * (L - 1) by omega]
  exact le_trans (hpow ▸ hmul) (compRem_geom_sum_lower G K G₀ K₀ L hG0 hK0 hG hK)

/-- Unit-gain lower bound `(L : ℝ) * K₀ ≤ K̃_L` when `1 ≤ G ℓ` and `K₀ ≤ K ℓ`. -/
lemma compRem_unit_lower (G K : ℕ → ℝ) (K₀ : ℝ) (L : ℕ)
    (hK0 : 0 ≤ K₀) (hG : ∀ ℓ < L, 1 ≤ G ℓ) (hK : ∀ ℓ < L, K₀ ≤ K ℓ) :
    (L : ℝ) * K₀ ≤ compRem G K L := by
  have h := compRem_geom_sum_lower G K 1 K₀ L le_rfl hK0 hG hK
  simp only [one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith

/-- **Composed-Layer Cubic Remainder Cascade** (`cor:part5-compositional-taylor-collapse`):
1. Exact closed sum `K̃_L = ∑ j : Fin L, (∏_{s > j} G_s) * K_j * Λ_j ^ 2`.
2. Inductive `L`-layer Lipschitz and quadratic Taylor remainder bounds for `compMap` / `compLin`.
3. Under uniform bounds `1 ≤ G₀ ≤ G_ℓ` and `0 < K₀ ≤ K_ℓ` (`1 ≤ L`):
   `K₀ * G₀ ^ (2 * (L - 1)) ≤ K̃_L`, `(L : ℝ) * K₀ ≤ K̃_L` (at `G₀ = 1`),
   geometric-sum lower bound `K₀ * G₀ ^ (L - 1) * ((G₀ ^ L - 1) / (G₀ - 1)) ≤ K̃_L` (for `1 < G₀`),
   trust-radius collapse `r_L < α / K̃_L ≤ α / (K₀ * G₀ ^ (2 * (L - 1)))`,
   and step explosion `(Δ * K₀ ^ 2 / α ^ 3) * G₀ ^ (4 * (L - 1)) < T_L`.
4. Zero-remainder contrast (`∀ s < L, K s = 0 ⇒ K̃_L = 0`) paired with
   `closed_discrete_core_scale_invariance`. -/
theorem composed_layer_cubic_remainder_cascade
    (G K : ℕ → ℝ) (G₀ K₀ α Δ r0 : ℝ) (L : ℕ)
    (hL : 1 ≤ L) (hG0 : 1 ≤ G₀) (hK0 : 0 < K₀)
    (hα : 0 < α) (hΔ : 0 < Δ) (hr0 : 0 < r0)
    (hG : ∀ ℓ < L, G₀ ≤ G ℓ) (hK : ∀ ℓ < L, K₀ ≤ K ℓ) :
    (compRem G K L = ∑ j : Fin L,
      (∏ s ∈ Finset.univ.filter (fun s : Fin L => j < s), G s.val) *
        K j.val * (cumLip G j.val) ^ 2) ∧
    (K₀ * G₀ ^ (2 * (L - 1)) ≤ compRem G K L ∧
      (L : ℝ) * K₀ ≤ compRem G K L ∧
      (1 < G₀ → K₀ * G₀ ^ (L - 1) * ((G₀ ^ L - 1) / (G₀ - 1)) ≤ compRem G K L)) ∧
    (∀ (rL TL : ℝ), 0 < rL →
      α * rL ^ 2 - compRem G K L * rL ^ 3 > 0 → Δ / (α * rL ^ 2) ≤ TL →
      rL < α / compRem G K L ∧
      α / compRem G K L ≤ α / (K₀ * G₀ ^ (2 * (L - 1))) ∧
      (Δ * K₀ ^ 2 / α ^ 3) * G₀ ^ (4 * (L - 1)) < TL) ∧
    (∀ (E : ℕ → Type) [∀ ℓ, SeminormedAddCommGroup (E ℓ)] [∀ ℓ, NormedSpace ℝ (E ℓ)]
        (f : ∀ ℓ, E ℓ → E (ℓ + 1)) (Df : ∀ ℓ, E ℓ → E ℓ →ₗ[ℝ] E (ℓ + 1)),
      (∀ ℓ < L, ∀ x y : E ℓ, ‖f ℓ y - f ℓ x‖ ≤ G ℓ * ‖y - x‖) →
      (∀ ℓ < L, ∀ x v : E ℓ, ‖Df ℓ x v‖ ≤ G ℓ * ‖v‖) →
      (∀ ℓ < L, ∀ x y : E ℓ, ‖f ℓ y - f ℓ x - Df ℓ x (y - x)‖ ≤ K ℓ * ‖y - x‖ ^ 2) →
      (∀ x u : E 0, ‖compMap E f L (x + u) - compMap E f L x‖ ≤ cumLip G L * ‖u‖) ∧
      (∀ x u : E 0,
        ‖compMap E f L (x + u) - compMap E f L x - compLin E f Df L x u‖ ≤
          compRem G K L * ‖u‖ ^ 2)) ∧
    ((∀ Kz : ℕ → ℝ, (∀ s < L, Kz s = 0) → compRem G Kz L = 0) ∧
      ((∀ r > 0, 0 < α * r ^ 2 - 0 * r ^ 3) ∧
        (∃ T : ℝ, T = Δ / (α * r0 ^ 2) ∧ 0 < T))) := by
  have hlow : K₀ * G₀ ^ (2 * (L - 1)) ≤ compRem G K L :=
    compRem_uniform_lower G K G₀ K₀ L hL hG0 hK0.le hG hK
  have hunit : (L : ℝ) * K₀ ≤ compRem G K L :=
    compRem_unit_lower G K K₀ L hK0.le (fun ℓ hℓ => le_trans hG0 (hG ℓ hℓ)) hK
  have hlow_pos : 0 < K₀ * G₀ ^ (2 * (L - 1)) :=
    mul_pos hK0 (pow_pos (by linarith) _)
  have hrem_pos : 0 < compRem G K L := lt_of_lt_of_le hlow_pos hlow
  refine ⟨compRem_eq_sum_fin G K L, ⟨hlow, hunit, ?_⟩, ?_, ?_,
    ⟨fun Kz hKz => compRem_eq_zero_of_forall_zero G Kz L hKz,
      closed_discrete_core_scale_invariance α Δ r0 hα hΔ hr0⟩⟩
  · intro hG1
    have hgeom : ∑ j ∈ Finset.range L, G₀ ^ j = (G₀ ^ L - 1) / (G₀ - 1) :=
      (eq_div_iff (by linarith : G₀ - 1 ≠ 0)).mpr (geom_sum_mul G₀ L)
    rw [← hgeom]
    exact compRem_geom_sum_lower G K G₀ K₀ L hG0 hK0.le hG hK
  · intro rL TL hrL hnet hT
    obtain ⟨hr_lt, hT_lt⟩ := single_link_cubic_blowup α (compRem G K L) Δ rL TL
      hα hrem_pos hΔ hrL hnet hT
    have hrad_le : α / compRem G K L ≤ α / (K₀ * G₀ ^ (2 * (L - 1))) :=
      div_le_div_of_nonneg_left hα.le hlow_pos hlow
    have hsq : (K₀ * G₀ ^ (2 * (L - 1))) ^ 2 ≤ (compRem G K L) ^ 2 :=
      pow_le_pow_left₀ hlow_pos.le hlow 2
    have hpow_eq : (Δ * K₀ ^ 2 / α ^ 3) * G₀ ^ (4 * (L - 1)) =
        Δ * (K₀ * G₀ ^ (2 * (L - 1))) ^ 2 / α ^ 3 := by
      rw [mul_pow, ← pow_mul, show 2 * (L - 1) * 2 = 4 * (L - 1) by omega]
      ring
    have hT_low : (Δ * K₀ ^ 2 / α ^ 3) * G₀ ^ (4 * (L - 1)) ≤
        Δ * (compRem G K L) ^ 2 / α ^ 3 := by
      rw [hpow_eq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hΔ.le)
        (pow_pos hα 3).le
    exact ⟨hr_lt, hrad_le, lt_of_le_of_lt hT_low hT_lt⟩
  · intro E _ _ f Df hLip hDf hTay
    exact compMap_lipschitz_and_taylor E f Df G K L
      (fun ℓ hℓ => lt_of_lt_of_le (by linarith) (hG ℓ hℓ))
      (fun ℓ hℓ => le_trans hK0.le (hK ℓ hℓ)) hLip hDf hTay

end
end
end Paper.Library.LimitPurged.ContinuumSeparationCore
