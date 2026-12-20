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
# Paper.Library.CoherentFitting.SpectralAndHinges.SpectrogramGrid — 2D `(s, r)` Spectrogram Partition & Staircase

Reusable library primitives extracted from Pillar 4 (`Ch4SpectralFilter`):
1. Cumulative discrete-time stage-hitting staircase `stageHittingTime` and its monotonicity lemmas.
2. 2D `(s, r)` spectrogram cell and quadrant sums (`offDiagEnergySum`, `quadILowSum`,
   `quadIIIHighDataSum`, `quadIVHighParamSum`) with exact disjoint-partition identities.
3. Coarse-stage saturation counter `completedCoarseStages`.
-/

namespace Paper.Library.CoherentFitting.SpectralAndHinges.SpectrogramGrid

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Cumulative discrete-time stage-hitting staircase `T : ℕ → ℕ`:
`T 0 = 0` and `T (s + 1) = T s + ⌈γ₀ / (η * (β_s s / 2))⌉₊` for `s < K` (stabilizing at `T K`
for indices above `K`). -/
def stageHittingTime {K : ℕ} (γ₀ η : ℝ) (β_s : Fin K → ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if h : n < K then
      stageHittingTime γ₀ η β_s n + Nat.ceil (γ₀ / (η * (β_s ⟨n, h⟩ / 2)))
    else
      stageHittingTime γ₀ η β_s n

/-- Step recurrence of `stageHittingTime` at stage `s : Fin K`. -/
lemma stageHittingTime_succ {K : ℕ} (γ₀ η : ℝ) (β_s : Fin K → ℝ) (s : Fin K) :
    stageHittingTime γ₀ η β_s (s.val + 1) =
      stageHittingTime γ₀ η β_s s.val + Nat.ceil (γ₀ / (η * (β_s s / 2))) := by
  rw [stageHittingTime]
  simp only [s.isLt, ↓reduceDIte]

/-- Strict 1-stage monotonicity `T s < T (s + 1)` whenever `0 < γ₀`, `0 < η`, and `0 < β_s s`. -/
lemma stageHittingTime_strict_step {K : ℕ} {γ₀ η : ℝ} {β_s : Fin K → ℝ}
    (hγ₀ : 0 < γ₀) (hη : 0 < η) (hβ : ∀ s : Fin K, 0 < β_s s) (s : Fin K) :
    stageHittingTime γ₀ η β_s s.val < stageHittingTime γ₀ η β_s (s.val + 1) := by
  rw [stageHittingTime_succ]
  have hden : 0 < η * (β_s s / 2) := mul_pos hη (half_pos (hβ s))
  have hpos : 0 < Nat.ceil (γ₀ / (η * (β_s s / 2))) :=
    Nat.ceil_pos.mpr (div_pos hγ₀ hden)
  omega

/-- Strict pairwise staircase monotonicity `T i < T j` across `0 ≤ i < j ≤ K`. -/
lemma stageHittingTime_strictMono_le {K : ℕ} {γ₀ η : ℝ} {β_s : Fin K → ℝ}
    (hγ₀ : 0 < γ₀) (hη : 0 < η) (hβ : ∀ s : Fin K, 0 < β_s s)
    {i j : ℕ} (hij : i < j) (hj : j ≤ K) :
    stageHittingTime γ₀ η β_s i < stageHittingTime γ₀ η β_s j := by
  induction j with
  | zero => omega
  | succ m ih =>
    have hm_lt : m < K := Nat.lt_of_succ_le hj
    have hstep := stageHittingTime_strict_step hγ₀ hη hβ ⟨m, hm_lt⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · exact lt_trans (ih hlt (Nat.le_of_lt hm_lt)) hstep
    · exact hstep

/-- Weak monotonicity `T i ≤ T j` for `i ≤ j ≤ K`. -/
lemma stageHittingTime_mono_le {K : ℕ} {γ₀ η : ℝ} {β_s : Fin K → ℝ}
    (hγ₀ : 0 < γ₀) (hη : 0 < η) (hβ : ∀ s : Fin K, 0 < β_s s)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) :
    stageHittingTime γ₀ η β_s i ≤ stageHittingTime γ₀ η β_s j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (stageHittingTime_strictMono_le hγ₀ hη hβ hlt hj).le

/-- Sum of spectrogram energy across all cells `(s', r') ≠ (s_act, r_act)`. -/
def offDiagEnergySum {K : ℕ} (E_mat : Fin (K + 1) → Fin (K + 1) → ℝ)
    (s_act r_act : Fin (K + 1)) : ℝ :=
  ∑ s' : Fin (K + 1), ∑ r' : Fin (K + 1),
    if (s', r') = (s_act, r_act) then 0 else E_mat s' r'

/-- Saturated coarse off-diagonal quadrant energy sum at active stage `s : Fin K`:
`s' ≤ s ∧ r' ≤ s ∧ (s', r') ≠ (s, s)`. -/
def quadILowSum {K : ℕ} (E_mat : Fin (K + 1) → Fin (K + 1) → ℝ) (s : Fin K) : ℝ :=
  ∑ s' : Fin (K + 1), ∑ r' : Fin (K + 1),
    if s'.val ≤ s.val ∧ r'.val ≤ s.val ∧ (s', r') ≠ (s.castSucc, s.castSucc) then
      E_mat s' r'
    else 0

/-- Data high-frequency stopband quadrant energy sum at active stage `s : Fin K`:
`s' ≤ s ∧ s < r'`. -/
def quadIIIHighDataSum {K : ℕ} (E_mat : Fin (K + 1) → Fin (K + 1) → ℝ) (s : Fin K) : ℝ :=
  ∑ s' : Fin (K + 1), ∑ r' : Fin (K + 1),
    if s'.val ≤ s.val ∧ s.val < r'.val then E_mat s' r' else 0

/-- Parameter high-frequency stopband quadrant energy sum at active stage `s : Fin K`:
`s < s'`. -/
def quadIVHighParamSum {K : ℕ} (E_mat : Fin (K + 1) → Fin (K + 1) → ℝ) (s : Fin K) : ℝ :=
  ∑ s' : Fin (K + 1), ∑ r' : Fin (K + 1),
    if s.val < s'.val then E_mat s' r' else 0

/-- Exact total-energy split of the 2D `(s, r)` spectrogram into one target cell plus
`offDiagEnergySum`. -/
lemma totalEnergy_eq_cell_add_offDiag {K : ℕ}
    (E_mat : Fin (K + 1) → Fin (K + 1) → ℝ) (s_act r_act : Fin (K + 1)) :
    (∑ s' : Fin (K + 1), ∑ r' : Fin (K + 1), E_mat s' r') =
      E_mat s_act r_act + offDiagEnergySum E_mat s_act r_act := by
  unfold offDiagEnergySum
  have hsplit : ∀ s' r' : Fin (K + 1),
      E_mat s' r' =
        (if s' = s_act ∧ r' = r_act then E_mat s_act r_act else 0) +
          (if (s', r') = (s_act, r_act) then 0 else E_mat s' r') := by
    intro s' r'
    by_cases hs : s' = s_act <;> by_cases hr : r' = r_act <;> simp [hs, hr]
  have hsum :
      (∑ s' : Fin (K + 1), ∑ r' : Fin (K + 1), E_mat s' r') =
        ∑ s' : Fin (K + 1), ∑ r' : Fin (K + 1),
          ((if s' = s_act ∧ r' = r_act then E_mat s_act r_act else 0) +
            (if (s', r') = (s_act, r_act) then 0 else E_mat s' r')) :=
    Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun r' _ => hsplit s' r'
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single s_act]
  · rw [Finset.sum_eq_single r_act]
    · simp
    · intro r' _ hne
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ r_act) h
  · intro s' _ hne
    exact Finset.sum_eq_zero fun r' _ => by simp [hne]
  · intro h
    exact absurd (Finset.mem_univ s_act) h

/-- Exact 3-quadrant disjoint partition of `offDiagEnergySum E_mat s.castSucc s.castSucc`. -/
lemma offDiagEnergySum_eq_three_quadrants {K : ℕ}
    (E_mat : Fin (K + 1) → Fin (K + 1) → ℝ) (s : Fin K) :
    offDiagEnergySum E_mat s.castSucc s.castSucc =
      quadILowSum E_mat s + quadIIIHighDataSum E_mat s + quadIVHighParamSum E_mat s := by
  unfold offDiagEnergySum quadILowSum quadIIIHighDataSum quadIVHighParamSum
  have hpt : ∀ s' r' : Fin (K + 1),
      (if (s', r') = (s.castSucc, s.castSucc) then 0 else E_mat s' r') =
        ((if s'.val ≤ s.val ∧ r'.val ≤ s.val ∧ (s', r') ≠ (s.castSucc, s.castSucc) then
            E_mat s' r' else 0) +
          (if s'.val ≤ s.val ∧ s.val < r'.val then E_mat s' r' else 0)) +
          (if s.val < s'.val then E_mat s' r' else 0) := by
    intro s' r'
    by_cases hs_gt : s.val < s'.val
    · have hs_not_le : ¬ (s'.val ≤ s.val) := by omega
      have hne : (s', r') ≠ (s.castSucc, s.castSucc) := by
        intro heq
        have hs_eq : s' = s.castSucc := congrArg Prod.fst heq
        have hval : s'.val = s.val := by simpa using congrArg Fin.val hs_eq
        omega
      simp [hs_gt, hs_not_le, hne]
    · have hs_le : s'.val ≤ s.val := by omega
      by_cases hr_gt : s.val < r'.val
      · have hr_not_le : ¬ (r'.val ≤ s.val) := by omega
        have hne : (s', r') ≠ (s.castSucc, s.castSucc) := by
          intro heq
          have hr_eq : r' = s.castSucc := congrArg Prod.snd heq
          have hval : r'.val = s.val := by simpa using congrArg Fin.val hr_eq
          omega
        simp [hs_gt, hs_le, hr_gt, hr_not_le, hne]
      · have hr_le : r'.val ≤ s.val := by omega
        by_cases heq : (s', r') = (s.castSucc, s.castSucc) <;>
          simp [hs_gt, hs_le, hr_gt, hr_le, heq]
  simp_rw [hpt, Finset.sum_add_distrib]

/-- Every individual off-diagonal cell of a nonnegative spectrogram is bounded by
`offDiagEnergySum`. -/
lemma cell_le_offDiagEnergySum {K : ℕ}
    {E_mat : Fin (K + 1) → Fin (K + 1) → ℝ}
    (hnn : ∀ s' r' : Fin (K + 1), 0 ≤ E_mat s' r')
    {s_act r_act s' r' : Fin (K + 1)} (hne : (s', r') ≠ (s_act, r_act)) :
    E_mat s' r' ≤ offDiagEnergySum E_mat s_act r_act := by
  unfold offDiagEnergySum
  have hterm : E_mat s' r' = (if (s', r') = (s_act, r_act) then 0 else E_mat s' r') := by
    simp [hne]
  rw [hterm]
  have hrow :
      (if (s', r') = (s_act, r_act) then 0 else E_mat s' r') ≤
        ∑ v : Fin (K + 1), (if (s', v) = (s_act, r_act) then 0 else E_mat s' v) :=
    Finset.single_le_sum
      (f := fun v : Fin (K + 1) => if (s', v) = (s_act, r_act) then 0 else E_mat s' v)
      (fun v _ => by
        by_cases h : (s', v) = (s_act, r_act)
        · simp only [h, ↓reduceIte]; exact le_rfl
        · simp only [h, ↓reduceIte]; exact hnn s' v)
      (Finset.mem_univ r')
  have hcol :
      (∑ v : Fin (K + 1), (if (s', v) = (s_act, r_act) then 0 else E_mat s' v)) ≤
        ∑ u : Fin (K + 1), ∑ v : Fin (K + 1),
          (if (u, v) = (s_act, r_act) then 0 else E_mat u v) :=
    Finset.single_le_sum
      (f := fun u : Fin (K + 1) =>
        ∑ v : Fin (K + 1), if (u, v) = (s_act, r_act) then 0 else E_mat u v)
      (fun u _ => Finset.sum_nonneg fun v _ => by
        by_cases h : (u, v) = (s_act, r_act)
        · simp only [h, ↓reduceIte]; exact le_rfl
        · simp only [h, ↓reduceIte]; exact hnn u v)
      (Finset.mem_univ s')
  exact le_trans hrow hcol

/-- Count of coarse stages `s : Fin K` that have reached saturation margin `γ₀` at step `t`. -/
def completedCoarseStages {K : ℕ} (γ₀ : ℝ) (m_stage : Fin K → ℕ → ℝ) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Fin K => γ₀ ≤ m_stage s t)).card

end
end
end Paper.Library.CoherentFitting.SpectralAndHinges.SpectrogramGrid
