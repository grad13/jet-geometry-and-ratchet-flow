module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.CoherentFitting.SpectralAndHinges.SpectrogramGrid
public import Paper.Library.CoherentFitting.PillarNecessity.RandomLabelDichotomy
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch14_CrossHessianSpectralDepth.SpectrogramStaircaseDichotomy

Monograph Chapter 11 theorem on the 2D `(s, r)` spectrogram dichotomy:
- `spectrogram_staircase_vs_corner_dichotomy`: Exact discrete-time 2D `(s, r)`
  spectrogram dichotomy between the diagonal staircase wave `(0, 0) → (1, 1) → ⋯ → (K - 1, K - 1)`
  prior to memorization on structured hierarchical tasks (`0 < β_s s`) and direct `(K, K)` corner
  excitation with `0` completed coarse stages under 100% randomized labels (`β_rand s = 0`).
  Pairs with the first-principles finite-ensemble random-label combinatorics in
  `Paper.Library.CoherentFitting.PillarNecessity.RandomLabelDichotomy`.
-/

namespace Paper.Chapters.Ch14_CrossHessianSpectralDepth.SpectrogramStaircaseDichotomy

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.CoherentFitting.SpectralAndHinges.SpectrogramGrid
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 4.2 (2D `(s, r)` Spectrogram Dichotomy: Diagonal Staircase Wave vs. Direct `(K, K)`
Memorization Corner)**:
Under the 4-quadrant dynamic filter on the discrete-time 2D `(s, r)` spectrogram:
1. **Structured Hierarchical Task (`0 < β_s s` for all `s : Fin K`)**:
   - The cumulative stage-hitting staircase `T := stageHittingTime γ₀ η β_s` satisfies
     `0 = T 0 < T 1 < ⋯ < T K < T_mem`;
   - Sequential resonant margin growth drives every coarse stage `s : Fin K` to saturation
     `γ₀ ≤ m_stage_struct s (T (s + 1))` (`completedCoarseStages γ₀ m_stage_struct (T K) = K`)
     while noisy memorization margin stays strictly unmemorized (`m_noisy_struct t < γ_mem`)
     across the entire coarse staircase `0 ≤ t ≤ T K`;
   - **Diagonal Staircase Dominance**: during every active window `t ∈ [T s, T (s + 1))`,
     whenever `exp(-2 γ₀) * E_low_tot + D_high_tot / (lam_high * m_batch) + L_g² δ_tube² < β_s s²`,
     the diagonal resonant cell `(s.castSucc, s.castSucc)` strictly dominates both the sum of all
     off-diagonal quadrants and every individual off-diagonal cell `(s', r') ≠ (s.castSucc, s.castSucc)`.
2. **100% Randomized Labels (`β_rand s = 0` for all `s : Fin K`)**:
   - **Zero Coarse Saturation at All Times**: coarse coherent energy `(β_rand s)² = 0`,
     `∀ t s, m_stage_rand s t < γ₀`, and `∀ t, completedCoarseStages γ₀ m_stage_rand t = 0`;
   - **Direct `(K, K)` Corner Excitation**: non-vanishing memorization gradient energy `E_tot > 0`
     concentrated in `(Fin.last K, Fin.last K)` excites `E_rand t (Fin.last K) (Fin.last K) = E_tot > 0`
     immediately from `t = 0` onward (and remains strictly corner-dominant under any off-corner
     leakage `≤ ε_leak` with `2 * ε_leak < E_tot`), driving `m_noisy_rand` to `γ_mem` at
     `T_mem_rand := ⌈γ_mem / Δ_mem⌉₊` with `0` completed coarse stages. -/
theorem spectrogram_staircase_vs_corner_dichotomy
    {K m_batch T_mem : ℕ}
    {γ₀ η E_low_tot D_high_tot lam_high L_g δ_tube γ_mem δ_mem_leak E_tot Δ_mem ε_leak : ℝ}
    (β_s β_rand : Fin K → ℝ)
    (E_spec E_rand E_rand_leaky : ℕ → Fin (K + 1) → Fin (K + 1) → ℝ)
    (m_stage_struct m_stage_rand : Fin K → ℕ → ℝ)
    (m_noisy_struct m_noisy_rand : ℕ → ℝ)
    (hγ₀ : 0 < γ₀)
    (hη : 0 < η)
    (hγ_mem : 0 < γ_mem)
    -- Structured hierarchical task hypotheses
    (hβ_pos : ∀ s : Fin K, 0 < β_s s)
    (hT_mem_sep : stageHittingTime γ₀ η β_s K < T_mem)
    (hE_spec_nn : ∀ t : ℕ, ∀ s' r' : Fin (K + 1), 0 ≤ E_spec t s' r')
    (hQII_res : ∀ s : Fin K, ∀ t : ℕ,
      stageHittingTime γ₀ η β_s s.val ≤ t → t < stageHittingTime γ₀ η β_s (s.val + 1) →
      β_s s ^ 2 ≤ E_spec t s.castSucc s.castSucc)
    (hQI_bound : ∀ s : Fin K, ∀ t : ℕ,
      stageHittingTime γ₀ η β_s s.val ≤ t → t < stageHittingTime γ₀ η β_s (s.val + 1) →
      quadILowSum (E_spec t) s ≤ Real.exp (-2 * γ₀) * E_low_tot)
    (hQIII_bound : ∀ s : Fin K, ∀ t : ℕ,
      stageHittingTime γ₀ η β_s s.val ≤ t → t < stageHittingTime γ₀ η β_s (s.val + 1) →
      quadIIIHighDataSum (E_spec t) s ≤ D_high_tot / (lam_high * (m_batch : ℝ)))
    (hQIV_bound : ∀ s : Fin K, ∀ t : ℕ,
      stageHittingTime γ₀ η β_s s.val ≤ t → t < stageHittingTime γ₀ η β_s (s.val + 1) →
      quadIVHighParamSum (E_spec t) s ≤ L_g ^ 2 * δ_tube ^ 2)
    (hdom_gap : ∀ s : Fin K,
      Real.exp (-2 * γ₀) * E_low_tot + D_high_tot / (lam_high * (m_batch : ℝ)) +
        L_g ^ 2 * δ_tube ^ 2 < β_s s ^ 2)
    (hm_struct_entry : ∀ s : Fin K, 0 ≤ m_stage_struct s (stageHittingTime γ₀ η β_s s.val))
    (hm_struct_gain : ∀ s : Fin K, ∀ t : ℕ,
      stageHittingTime γ₀ η β_s s.val ≤ t → t < stageHittingTime γ₀ η β_s (s.val + 1) →
      m_stage_struct s t + η * (β_s s / 2) ≤ m_stage_struct s (t + 1))
    (hm_struct_freeze : ∀ s : Fin K, ∀ t : ℕ,
      stageHittingTime γ₀ η β_s (s.val + 1) ≤ t →
      m_stage_struct s t ≤ m_stage_struct s (t + 1))
    (hδ_mem_nn : 0 ≤ δ_mem_leak)
    (hnoisy_struct_init : m_noisy_struct 0 = 0)
    (hnoisy_struct_step : ∀ t : ℕ, t < stageHittingTime γ₀ η β_s K →
      m_noisy_struct (t + 1) ≤ m_noisy_struct t + δ_mem_leak)
    (hnoisy_struct_cap : (stageHittingTime γ₀ η β_s K : ℝ) * δ_mem_leak < γ_mem)
    -- 100% randomized labels hypotheses
    (hβ_rand_zero : ∀ s : Fin K, β_rand s = 0)
    (hm_rand_init : ∀ s : Fin K, m_stage_rand s 0 = 0)
    (hm_rand_noninc : ∀ t : ℕ, ∀ s : Fin K, m_stage_rand s (t + 1) ≤ m_stage_rand s t)
    (hE_tot_pos : 0 < E_tot)
    (hE_rand_tot : ∀ t : ℕ, ∑ s : Fin (K + 1), ∑ r : Fin (K + 1), E_rand t s r = E_tot)
    (hE_rand_supp : ∀ t : ℕ, ∀ s r : Fin (K + 1),
      (s, r) ≠ (Fin.last K, Fin.last K) → E_rand t s r = 0)
    (hE_leaky_tot : ∀ t : ℕ, ∑ s : Fin (K + 1), ∑ r : Fin (K + 1), E_rand_leaky t s r = E_tot)
    (hE_leaky_off : ∀ t : ℕ,
      offDiagEnergySum (E_rand_leaky t) (Fin.last K) (Fin.last K) ≤ ε_leak)
    (hε_leak_gap : 2 * ε_leak < E_tot)
    (hΔ_mem_pos : 0 < Δ_mem)
    (hnoisy_rand_init : 0 ≤ m_noisy_rand 0)
    (hnoisy_rand_step : ∀ t : ℕ, m_noisy_rand t + Δ_mem ≤ m_noisy_rand (t + 1)) :
    let T := stageHittingTime γ₀ η β_s
    let T_mem_rand := Nat.ceil (γ_mem / Δ_mem)
    -- Branch 1: Structured Hierarchical Diagonal Staircase Wave
    ((T 0 = 0 ∧
        (∀ s : Fin K, T (s.val + 1) = T s.val + Nat.ceil (γ₀ / (η * (β_s s / 2)))) ∧
        (∀ s : Fin K, T s.val < T (s.val + 1)) ∧
        (∀ {i j : ℕ}, i < j → j ≤ K → T i < T j) ∧
        T K < T_mem) ∧
      ((∀ s : Fin K, γ₀ ≤ m_stage_struct s (T (s.val + 1))) ∧
        completedCoarseStages γ₀ m_stage_struct (T K) = K ∧
        (∀ t : ℕ, t ≤ T K → m_noisy_struct t < γ_mem)) ∧
      (∀ s : Fin K, ∀ t : ℕ, T s.val ≤ t → t < T (s.val + 1) →
        offDiagEnergySum (E_spec t) s.castSucc s.castSucc < E_spec t s.castSucc s.castSucc ∧
        (∀ s' r' : Fin (K + 1), (s', r') ≠ (s.castSucc, s.castSucc) →
          E_spec t s' r' < E_spec t s.castSucc s.castSucc))) ∧
    -- Branch 2: 100% Randomized Labels Direct (K, K) Corner Excitation
    (((∀ s : Fin K, (β_rand s) ^ 2 = 0) ∧
        (∀ t : ℕ, ∀ s : Fin K, m_stage_rand s t < γ₀) ∧
        (∀ t : ℕ, completedCoarseStages γ₀ m_stage_rand t = 0)) ∧
      ((∀ t : ℕ,
          E_rand t (Fin.last K) (Fin.last K) = E_tot ∧
          0 < E_rand t (Fin.last K) (Fin.last K) ∧
          offDiagEnergySum (E_rand t) (Fin.last K) (Fin.last K) <
            E_rand t (Fin.last K) (Fin.last K)) ∧
        (∀ t : ℕ,
          E_tot - ε_leak ≤ E_rand_leaky t (Fin.last K) (Fin.last K) ∧
          offDiagEnergySum (E_rand_leaky t) (Fin.last K) (Fin.last K) <
            E_rand_leaky t (Fin.last K) (Fin.last K))) ∧
      (0 < T_mem_rand ∧
        γ_mem ≤ m_noisy_rand T_mem_rand ∧
        completedCoarseStages γ₀ m_stage_rand T_mem_rand = 0)) := by
  dsimp only
  -- Branch 1a: Staircase hitting times
  have hT_stair :
      stageHittingTime γ₀ η β_s 0 = 0 ∧
      (∀ s : Fin K,
        stageHittingTime γ₀ η β_s (s.val + 1) =
          stageHittingTime γ₀ η β_s s.val + Nat.ceil (γ₀ / (η * (β_s s / 2)))) ∧
      (∀ s : Fin K,
        stageHittingTime γ₀ η β_s s.val < stageHittingTime γ₀ η β_s (s.val + 1)) ∧
      (∀ {i j : ℕ}, i < j → j ≤ K →
        stageHittingTime γ₀ η β_s i < stageHittingTime γ₀ η β_s j) ∧
      stageHittingTime γ₀ η β_s K < T_mem :=
    ⟨rfl, stageHittingTime_succ γ₀ η β_s,
      stageHittingTime_strict_step hγ₀ hη hβ_pos,
      fun hij hj => stageHittingTime_strictMono_le hγ₀ hη hβ_pos hij hj,
      hT_mem_sep⟩
  -- Branch 1b: Sequential stage saturation & pre-memorization separation
  have hsat_each : ∀ s : Fin K,
      γ₀ ≤ m_stage_struct s (stageHittingTime γ₀ η β_s (s.val + 1)) := by
    intro s
    set T_s := stageHittingTime γ₀ η β_s s.val
    set Δ_s := Nat.ceil (γ₀ / (η * (β_s s / 2)))
    have hsucc : stageHittingTime γ₀ η β_s (s.val + 1) = T_s + Δ_s :=
      stageHittingTime_succ γ₀ η β_s s
    have hgain_d : ∀ d : ℕ, d ≤ Δ_s →
        m_stage_struct s T_s + (d : ℝ) * (η * (β_s s / 2)) ≤ m_stage_struct s (T_s + d) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have hd_le : d ≤ Δ_s := Nat.le_of_succ_le hd
        have hd_lt : T_s + d < stageHittingTime γ₀ η β_s (s.val + 1) := by
          rw [hsucc]; omega
        have hstep := hm_struct_gain s (T_s + d) (Nat.le_add_right T_s d) hd_lt
        have hprev := ih hd_le
        push_cast
        have hadd : T_s + (d + 1) = (T_s + d) + 1 := by omega
        rw [hadd]
        linarith
    have hfull := hgain_d Δ_s le_rfl
    rw [← hsucc] at hfull
    have hrate_pos : 0 < η * (β_s s / 2) := mul_pos hη (half_pos (hβ_pos s))
    have hceil : γ₀ / (η * (β_s s / 2)) ≤ (Δ_s : ℝ) := Nat.le_ceil _
    have hγ_le_prod : γ₀ ≤ (Δ_s : ℝ) * (η * (β_s s / 2)) := by
      have hmul := mul_le_mul_of_nonneg_right hceil hrate_pos.le
      rwa [div_mul_cancel₀ γ₀ hrate_pos.ne'] at hmul
    linarith [hm_struct_entry s]
  have hsat_persist : ∀ s : Fin K, ∀ t : ℕ,
      stageHittingTime γ₀ η β_s (s.val + 1) ≤ t → γ₀ ≤ m_stage_struct s t := by
    intro s t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction k with
    | zero => simpa using hsat_each s
    | succ k ih =>
      have hle : stageHittingTime γ₀ η β_s (s.val + 1) ≤
          stageHittingTime γ₀ η β_s (s.val + 1) + k := Nat.le_add_right _ _
      have hfr := hm_struct_freeze s (stageHittingTime γ₀ η β_s (s.val + 1) + k) hle
      have hadd : stageHittingTime γ₀ η β_s (s.val + 1) + (k + 1) =
          (stageHittingTime γ₀ η β_s (s.val + 1) + k) + 1 := by omega
      rw [hadd]
      exact le_trans ih hfr
  have hcomp_K :
      completedCoarseStages γ₀ m_stage_struct (stageHittingTime γ₀ η β_s K) = K := by
    unfold completedCoarseStages
    have hall : ∀ s : Fin K, γ₀ ≤ m_stage_struct s (stageHittingTime γ₀ η β_s K) := by
      intro s
      have hle_T : stageHittingTime γ₀ η β_s (s.val + 1) ≤ stageHittingTime γ₀ η β_s K :=
        stageHittingTime_mono_le hγ₀ hη hβ_pos (Nat.succ_le_of_lt s.isLt) le_rfl
      exact hsat_persist s _ hle_T
    rw [Finset.filter_eq_self.mpr (fun s _ => hall s), Finset.card_univ, Fintype.card_fin]
  have hnoisy_unmem :
      ∀ t : ℕ, t ≤ stageHittingTime γ₀ η β_s K → m_noisy_struct t < γ_mem := by
    have hdrift : ∀ t : ℕ, t ≤ stageHittingTime γ₀ η β_s K →
        m_noisy_struct t ≤ (t : ℝ) * δ_mem_leak := by
      intro t ht
      induction t with
      | zero => simp [hnoisy_struct_init]
      | succ t ih =>
        have ht_lt : t < stageHittingTime γ₀ η β_s K := Nat.lt_of_succ_le ht
        have hprev := ih (Nat.le_of_lt ht_lt)
        have hst := hnoisy_struct_step t ht_lt
        push_cast
        linarith
    intro t ht
    have ht_cast : (t : ℝ) ≤ (stageHittingTime γ₀ η β_s K : ℝ) := Nat.cast_le.mpr ht
    have hle_cap : (t : ℝ) * δ_mem_leak ≤ (stageHittingTime γ₀ η β_s K : ℝ) * δ_mem_leak :=
      mul_le_mul_of_nonneg_right ht_cast hδ_mem_nn
    exact lt_of_le_of_lt (le_trans (hdrift t ht) hle_cap) hnoisy_struct_cap
  -- Branch 1c: Diagonal Staircase Dominance across every stage window [T s, T (s + 1))
  have hdiag_dom :
      ∀ s : Fin K, ∀ t : ℕ,
        stageHittingTime γ₀ η β_s s.val ≤ t →
        t < stageHittingTime γ₀ η β_s (s.val + 1) →
        offDiagEnergySum (E_spec t) s.castSucc s.castSucc < E_spec t s.castSucc s.castSucc ∧
        (∀ s' r' : Fin (K + 1), (s', r') ≠ (s.castSucc, s.castSucc) →
          E_spec t s' r' < E_spec t s.castSucc s.castSucc) := by
    intro s t ht_lo ht_hi
    have hoff_le :
        offDiagEnergySum (E_spec t) s.castSucc s.castSucc ≤
          Real.exp (-2 * γ₀) * E_low_tot + D_high_tot / (lam_high * (m_batch : ℝ)) +
            L_g ^ 2 * δ_tube ^ 2 := by
      rw [offDiagEnergySum_eq_three_quadrants (E_spec t) s]
      linarith [hQI_bound s t ht_lo ht_hi, hQIII_bound s t ht_lo ht_hi,
        hQIV_bound s t ht_lo ht_hi]
    have hoff_lt :
        offDiagEnergySum (E_spec t) s.castSucc s.castSucc < E_spec t s.castSucc s.castSucc :=
      lt_of_le_of_lt hoff_le (lt_of_lt_of_le (hdom_gap s) (hQII_res s t ht_lo ht_hi))
    refine ⟨hoff_lt, fun s' r' hne => ?_⟩
    exact lt_of_le_of_lt (cell_le_offDiagEnergySum (hE_spec_nn t) hne) hoff_lt
  -- Branch 2a: Zero coarse saturation at all times under 100% randomized labels
  have hcoh_zero : ∀ s : Fin K, (β_rand s) ^ 2 = 0 := fun s => by simp [hβ_rand_zero s]
  have hm_rand_le_zero : ∀ t : ℕ, ∀ s : Fin K, m_stage_rand s t ≤ 0 := by
    intro t
    induction t with
    | zero => intro s; simp [hm_rand_init s]
    | succ t ih => intro s; exact le_trans (hm_rand_noninc t s) (ih s)
  have hm_rand_lt_γ₀ : ∀ t : ℕ, ∀ s : Fin K, m_stage_rand s t < γ₀ :=
    fun t s => lt_of_le_of_lt (hm_rand_le_zero t s) hγ₀
  have hcomp_rand_zero : ∀ t : ℕ, completedCoarseStages γ₀ m_stage_rand t = 0 := by
    intro t
    unfold completedCoarseStages
    rw [Finset.filter_eq_empty_iff.mpr (fun s _ => not_le_of_gt (hm_rand_lt_γ₀ t s)),
      Finset.card_empty]
  -- Branch 2b: Direct (Fin.last K, Fin.last K) corner excitation from t = 0 onward
  have hcorner_exact :
      ∀ t : ℕ,
        E_rand t (Fin.last K) (Fin.last K) = E_tot ∧
        0 < E_rand t (Fin.last K) (Fin.last K) ∧
        offDiagEnergySum (E_rand t) (Fin.last K) (Fin.last K) <
          E_rand t (Fin.last K) (Fin.last K) := by
    intro t
    have hoff_zero : offDiagEnergySum (E_rand t) (Fin.last K) (Fin.last K) = 0 := by
      unfold offDiagEnergySum
      refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun r' _ => ?_
      by_cases heq : (s', r') = (Fin.last K, Fin.last K)
      · simp [heq]
      · simp [heq, hE_rand_supp t s' r' heq]
    have hsplit := totalEnergy_eq_cell_add_offDiag (E_rand t) (Fin.last K) (Fin.last K)
    rw [hE_rand_tot t, hoff_zero, add_zero] at hsplit
    have hcell_eq : E_rand t (Fin.last K) (Fin.last K) = E_tot := hsplit.symm
    refine ⟨hcell_eq, hcell_eq ▸ hE_tot_pos, ?_⟩
    rw [hoff_zero, hcell_eq]
    exact hE_tot_pos
  have hcorner_leaky :
      ∀ t : ℕ,
        E_tot - ε_leak ≤ E_rand_leaky t (Fin.last K) (Fin.last K) ∧
        offDiagEnergySum (E_rand_leaky t) (Fin.last K) (Fin.last K) <
          E_rand_leaky t (Fin.last K) (Fin.last K) := by
    intro t
    have hsplit := totalEnergy_eq_cell_add_offDiag (E_rand_leaky t) (Fin.last K) (Fin.last K)
    rw [hE_leaky_tot t] at hsplit
    have hoff := hE_leaky_off t
    refine ⟨by linarith, by linarith⟩
  -- Branch 2c: Direct memorization at T_mem_rand with 0 completed coarse stages
  have hmem_rand_hit : γ_mem ≤ m_noisy_rand (Nat.ceil (γ_mem / Δ_mem)) := by
    have hacc : ∀ n : ℕ, (n : ℝ) * Δ_mem ≤ m_noisy_rand n := by
      intro n
      induction n with
      | zero => simpa using hnoisy_rand_init
      | succ n ih =>
        have hst := hnoisy_rand_step n
        push_cast
        linarith
    have hceil : γ_mem / Δ_mem ≤ (Nat.ceil (γ_mem / Δ_mem) : ℝ) := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_right hceil hΔ_mem_pos.le
    rw [div_mul_cancel₀ γ_mem hΔ_mem_pos.ne'] at hmul
    exact le_trans hmul (hacc (Nat.ceil (γ_mem / Δ_mem)))
  have hT_mem_rand_pos : 0 < Nat.ceil (γ_mem / Δ_mem) :=
    Nat.ceil_pos.mpr (div_pos hγ_mem hΔ_mem_pos)
  exact ⟨⟨hT_stair, ⟨hsat_each, hcomp_K, hnoisy_unmem⟩, hdiag_dom⟩,
    ⟨⟨hcoh_zero, hm_rand_lt_γ₀, hcomp_rand_zero⟩, ⟨hcorner_exact, hcorner_leaky⟩,
      ⟨hT_mem_rand_pos, hmem_rand_hit, hcomp_rand_zero (Nat.ceil (γ_mem / Δ_mem))⟩⟩⟩

end
end
end Paper.Chapters.Ch14_CrossHessianSpectralDepth.SpectrogramStaircaseDichotomy
