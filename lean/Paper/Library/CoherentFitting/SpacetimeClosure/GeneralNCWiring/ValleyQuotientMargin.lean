module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCWiring.ActiveBulkMarkov

/-!
# `GeneralNCWiring.ValleyQuotientMargin`

Step 3: Exact LSE valley quotient identity and Ch. 16 margin discharge
(`lse_valley_quotient_identity_and_margin_discharge`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_zero vecNorm_smul
    vecNorm_add_le vecNorm_sub_le dotProduct_le_vecNorm_mul)
open Paper.Library.RatchetFlow.ConesAndBregman.BregmanMarginSelfRegulatingLoss
  (weightedLSE lse_bregman_nonneg_0p10 lse_quad_upper_0p10)
open Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
  (HasClassMargin)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
  (m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.MiniBatchLaplacianVariance
  (powersetCard_linear_avg powersetCard_centered_sq_avg)
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel

noncomputable section
set_option autoImplicit false

/-! ## Section 3 — Step 3: Exact LSE Valley Quotient Identity & Ch. 16 Margin Discharge -/

/-- **Step 3 (`lse_valley_quotient_identity_and_margin_discharge`)**:
Architecture-agnostic `(N, C)` Log-Sum-Exp valley quotient identity and Ch. 16 margin discharge
(valid for any `(M1)+(M2)` multi-stage predictor `f : Fin N → Fin C → ℝ`, including `generalStageLogit`
and `bareMLPLogit`):
1. Exact Bregman valley quotient identity and two-sided bracket around valley-averaged logits `f_bar c`,
   with within-valley Poincaré Dirichlet bound `infoNCELoss 1 c (f_bar c) + E_Vc / λ_tr`,
2. Automatic Ch. 16 margin discharge from empirical CE loss `≤ ε_goal` (`N_c ≥ π_min * N`):
   unconditional `HasClassMargin (f_bar c) c (-Real.log (Real.exp (ε_goal / π_min) - 1))`, and
   `HasClassMargin (f_bar c) c (Real.log (π_min / (2 * ε_goal)))` when `ε_goal / π_min ≤ 1 / 2`. -/
theorem lse_valley_quotient_identity_and_margin_discharge
    {N C : ℕ} (hN : 1 ≤ N) (hC : 2 ≤ C)
    (y : Fin N → Fin C) (f : Fin N → Fin C → ℝ) :
    let V : Fin C → Finset (Fin N) := valleyFinset y
    let N_c : Fin C → ℕ := valleyCard y
    let f_bar : Fin C → Fin C → ℝ := fun c c' => valleyAvg y (fun s => f s c') c
    (∀ c : Fin C, 1 ≤ N_c c →
      let p_bar := infoNCEProb 1 (f_bar c)
      (1 / (N_c c : ℝ)) * ∑ s ∈ V c, infoNCELoss 1 c (f s) - infoNCELoss 1 c (f_bar c) =
        (1 / (N_c c : ℝ)) * ∑ s ∈ V c,
          (weightedLSE p_bar (fun c' => f s c' - f_bar c c') -
            ∑ c' : Fin C, p_bar c' * (f s c' - f_bar c c')) ∧
      infoNCELoss 1 c (f_bar c) ≤ (1 / (N_c c : ℝ)) * ∑ s ∈ V c, infoNCELoss 1 c (f s) ∧
      (1 / (N_c c : ℝ)) * ∑ s ∈ V c, infoNCELoss 1 c (f s) ≤
        infoNCELoss 1 c (f_bar c) +
          (1 / (N_c c : ℝ)) * ∑ s ∈ V c, ∑ c' : Fin C, (f s c' - f_bar c c') ^ 2 ∧
      (∀ {lam_tr E_Vc : ℝ}, 0 < lam_tr →
        lam_tr * ((1 / (N_c c : ℝ)) * ∑ s ∈ V c, ∑ c' : Fin C, (f s c' - f_bar c c') ^ 2) ≤ E_Vc →
        (1 / (N_c c : ℝ)) * ∑ s ∈ V c, infoNCELoss 1 c (f s) ≤
          infoNCELoss 1 c (f_bar c) + E_Vc / lam_tr)) ∧
    (∀ {ε_goal π_min : ℝ}, 0 < ε_goal → 0 < π_min →
      (∀ c : Fin C, π_min * (N : ℝ) ≤ (N_c c : ℝ)) →
      (1 / (N : ℝ)) * ∑ s : Fin N, infoNCELoss 1 (y s) (f s) ≤ ε_goal →
      ∀ c : Fin C,
        infoNCELoss 1 c (f_bar c) ≤ ε_goal / π_min ∧
        HasClassMargin (f_bar c) c (-Real.log (Real.exp (ε_goal / π_min) - 1)) ∧
        (ε_goal / π_min ≤ 1 / 2 →
          HasClassMargin (f_bar c) c (Real.log (π_min / (2 * ε_goal))))) := by
  intro V N_c f_bar
  have hC_pos : 0 < C := by omega
  have hNonemptyC : Nonempty (Fin C) := ⟨⟨0, hC_pos⟩⟩
  have hbracket : ∀ c : Fin C, 1 ≤ N_c c →
      let p_bar := infoNCEProb 1 (f_bar c)
      (1 / (N_c c : ℝ)) * ∑ s ∈ V c, infoNCELoss 1 c (f s) - infoNCELoss 1 c (f_bar c) =
        (1 / (N_c c : ℝ)) * ∑ s ∈ V c,
          (weightedLSE p_bar (fun c' => f s c' - f_bar c c') -
            ∑ c' : Fin C, p_bar c' * (f s c' - f_bar c c')) ∧
      infoNCELoss 1 c (f_bar c) ≤ (1 / (N_c c : ℝ)) * ∑ s ∈ V c, infoNCELoss 1 c (f s) ∧
      (1 / (N_c c : ℝ)) * ∑ s ∈ V c, infoNCELoss 1 c (f s) ≤
        infoNCELoss 1 c (f_bar c) +
          (1 / (N_c c : ℝ)) * ∑ s ∈ V c, ∑ c' : Fin C, (f s c' - f_bar c c') ^ 2 ∧
      (∀ {lam_tr E_Vc : ℝ}, 0 < lam_tr →
        lam_tr * ((1 / (N_c c : ℝ)) * ∑ s ∈ V c, ∑ c' : Fin C, (f s c' - f_bar c c') ^ 2) ≤ E_Vc →
        (1 / (N_c c : ℝ)) * ∑ s ∈ V c, infoNCELoss 1 c (f s) ≤
          infoNCELoss 1 c (f_bar c) + E_Vc / lam_tr) := by
    intro c hNc p_bar
    have hNc_pos : (0 : ℝ) < (N_c c : ℝ) := by exact_mod_cast (by omega : 0 < N_c c)
    obtain ⟨hp_pos, hp_sum, _⟩ := infoNCEProb_bounds_unit (f_bar c) c
    have hS0 : 0 < ∑ k : Fin C, Real.exp (f_bar c k / 1) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨c, Finset.mem_univ c⟩
    have hsample_id : ∀ s ∈ V c,
        infoNCELoss 1 c (f s) - infoNCELoss 1 c (f_bar c) =
          (weightedLSE p_bar (fun c' => f s c' - f_bar c c') -
            ∑ c' : Fin C, p_bar c' * (f s c' - f_bar c c')) +
          ∑ c' : Fin C, (p_bar c' - if c' = c then (1 : ℝ) else 0) * (f s c' - f_bar c c') := fun s _ => by
      have hSs : 0 < ∑ k : Fin C, Real.exp (f s k / 1) :=
        Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨c, Finset.mem_univ c⟩
      have hrat : ∑ c' : Fin C, p_bar c' * Real.exp (f s c' - f_bar c c') =
          (∑ k : Fin C, Real.exp (f s k / 1)) / (∑ k : Fin C, Real.exp (f_bar c k / 1)) := by
        unfold p_bar infoNCEProb; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
      have hlin : ∑ c' : Fin C, (p_bar c' - if c' = c then (1 : ℝ) else 0) * (f s c' - f_bar c c') =
          (∑ c' : Fin C, p_bar c' * (f s c' - f_bar c c')) - (f s c - f_bar c c) := by
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      unfold infoNCELoss weightedLSE
      rw [hrat, Real.log_div hSs.ne' hS0.ne', hlin]; ring
    have hmean_zero : ∑ s ∈ V c, ∑ c' : Fin C,
        (p_bar c' - if c' = c then (1 : ℝ) else 0) * (f s c' - f_bar c c') = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c' _ => ?_
      rw [← Finset.mul_sum, show ∑ s ∈ V c, (f s c' - f_bar c c') = 0 from
        sum_valley_sub_valleyAvg_eq_zero y (fun s => f s c') c hNc, mul_zero]
    have hid : (1 / (N_c c : ℝ)) * ∑ s ∈ V c, infoNCELoss 1 c (f s) - infoNCELoss 1 c (f_bar c) =
        (1 / (N_c c : ℝ)) * ∑ s ∈ V c,
          (weightedLSE p_bar (fun c' => f s c' - f_bar c c') -
            ∑ c' : Fin C, p_bar c' * (f s c' - f_bar c c')) := by
      have hsub_const : (1 / (N_c c : ℝ)) * ∑ s ∈ V c, infoNCELoss 1 c (f s) - infoNCELoss 1 c (f_bar c) =
          (1 / (N_c c : ℝ)) * ∑ s ∈ V c, (infoNCELoss 1 c (f s) - infoNCELoss 1 c (f_bar c)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
        change _ - infoNCELoss 1 c (f_bar c) = _ - (1 / (N_c c : ℝ)) * ((N_c c : ℝ) * infoNCELoss 1 c (f_bar c))
        field_simp [hNc_pos.ne']
      rw [hsub_const, Finset.sum_congr rfl hsample_id, Finset.sum_add_distrib, hmean_zero, add_zero]
    have hlb : infoNCELoss 1 c (f_bar c) ≤ (1 / (N_c c : ℝ)) * ∑ s ∈ V c, infoNCELoss 1 c (f s) := by
      have hnn : 0 ≤ (1 / (N_c c : ℝ)) * ∑ s ∈ V c,
          (weightedLSE p_bar (fun c' => f s c' - f_bar c c') -
            ∑ c' : Fin C, p_bar c' * (f s c' - f_bar c c')) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ =>
          lse_bregman_nonneg_0p10 (fun c' => (hp_pos c').le) hp_sum _)
      linarith
    have hub : (1 / (N_c c : ℝ)) * ∑ s ∈ V c, infoNCELoss 1 c (f s) ≤
        infoNCELoss 1 c (f_bar c) +
          (1 / (N_c c : ℝ)) * ∑ s ∈ V c, ∑ c' : Fin C, (f s c' - f_bar c c') ^ 2 := by
      have hq : (1 / (N_c c : ℝ)) * ∑ s ∈ V c,
            (weightedLSE p_bar (fun c' => f s c' - f_bar c c') -
              ∑ c' : Fin C, p_bar c' * (f s c' - f_bar c c')) ≤
          (1 / (N_c c : ℝ)) * ∑ s ∈ V c, ∑ c' : Fin C, (f s c' - f_bar c c') ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
          lse_quad_upper_0p10 (fun c' => (hp_pos c').le) hp_sum _) (by positivity)
      linarith
    refine ⟨hid, hlb, hub, fun {lam_tr E_Vc} hlam hpoinc => ?_⟩
    exact hub.trans (add_le_add le_rfl ((le_div_iff₀ hlam).mpr (by linarith)))
  refine ⟨hbracket, fun {ε_goal π_min} hε hπ hNc hloss c => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNc_pos : (0 : ℝ) < (N_c c : ℝ) := lt_of_lt_of_le (mul_pos hπ hN_pos) (hNc c)
  have hNc_ge1 : 1 ≤ N_c c := by
    by_contra hlt; push Not at hlt
    have h0 : N_c c = 0 := by omega
    rw [h0, Nat.cast_zero] at hNc_pos; exact lt_irrefl 0 hNc_pos
  have hval_sum : ∑ s ∈ V c, infoNCELoss 1 c (f s) ≤ (N : ℝ) * ε_goal := by
    have hcon : ∑ s ∈ V c, infoNCELoss 1 c (f s) = ∑ s ∈ V c, infoNCELoss 1 (y s) (f s) :=
      Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := V c)
      (f := fun s => infoNCELoss 1 (y s) (f s)) (fun s => infoNCELoss_nonneg_unit (f s) (y s))
    have htot : ∑ s : Fin N, infoNCELoss 1 (y s) (f s) ≤ (N : ℝ) * ε_goal := by
      have hm := mul_le_mul_of_nonneg_left hloss hN_pos.le
      rwa [← mul_assoc, one_div, mul_inv_cancel₀ hN_pos.ne', one_mul] at hm
    exact hcon.le.trans (hsub.trans htot)
  have hval_avg : (1 / (N_c c : ℝ)) * ∑ s ∈ V c, infoNCELoss 1 c (f s) ≤ ε_goal / π_min := by
    calc (1 / (N_c c : ℝ)) * ∑ s ∈ V c, infoNCELoss 1 c (f s)
        ≤ (1 / (N_c c : ℝ)) * ((N : ℝ) * ε_goal) := mul_le_mul_of_nonneg_left hval_sum (by positivity)
      _ = ((N : ℝ) / (N_c c : ℝ)) * ε_goal := by ring
      _ ≤ (1 / π_min) * ε_goal :=
          mul_le_mul_of_nonneg_right ((div_le_div_iff₀ hNc_pos hπ).mpr (by linarith [hNc c])) hε.le
      _ = ε_goal / π_min := by ring
  have hbar_loss : infoNCELoss 1 c (f_bar c) ≤ ε_goal / π_min :=
    (hbracket c hNc_ge1).2.1.trans hval_avg
  have hεπ_pos : 0 < ε_goal / π_min := div_pos hε hπ
  have hexp_sub_pos : 0 < Real.exp (ε_goal / π_min) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hεπ_pos)
  have hmar1 : HasClassMargin (f_bar c) c (-Real.log (Real.exp (ε_goal / π_min) - 1)) := by
    intro c' hc_ne
    have hS_pos : 0 < ∑ k : Fin C, Real.exp (f_bar c k / 1) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨c, Finset.mem_univ c⟩
    have hlog_le : Real.log (∑ k : Fin C, Real.exp (f_bar c k)) ≤ f_bar c c + ε_goal / π_min := by
      unfold infoNCELoss at hbar_loss
      simp only [div_one] at hbar_loss
      linarith
    have hexp_sum : ∑ k : Fin C, Real.exp (f_bar c k) ≤ Real.exp (f_bar c c) * Real.exp (ε_goal / π_min) := by
      have h1 := (Real.exp_log (by simpa using hS_pos)).symm.trans_le (Real.exp_le_exp.mpr hlog_le)
      rwa [Real.exp_add] at h1
    have hpair : Real.exp (f_bar c c) + Real.exp (f_bar c c') ≤ ∑ k : Fin C, Real.exp (f_bar c k) := by
      rw [← Finset.sum_pair hc_ne.symm (f := fun k => Real.exp (f_bar c k))]
      exact Finset.sum_le_univ_sum_of_nonneg fun k => (Real.exp_pos _).le
    have hexp_c' : Real.exp (f_bar c c' - f_bar c c) ≤ Real.exp (ε_goal / π_min) - 1 := by
      rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hlog_diff := Real.log_le_log (Real.exp_pos _) hexp_c'
    rw [Real.log_exp] at hlog_diff
    linarith
  refine ⟨hbar_loss, hmar1, fun hhalf c' hc_ne => ?_⟩
  have hle_2 : Real.exp (ε_goal / π_min) - 1 ≤ 2 * (ε_goal / π_min) := by
    have hquad := exp_sub_one_sub_le_sq (δ := ε_goal / π_min) (abs_le.mpr ⟨by linarith, by linarith⟩)
    nlinarith
  have hlog_le : Real.log (Real.exp (ε_goal / π_min) - 1) ≤ Real.log (2 * (ε_goal / π_min)) :=
    Real.log_le_log hexp_sub_pos hle_2
  have hinv_eq : -Real.log (2 * (ε_goal / π_min)) = Real.log (π_min / (2 * ε_goal)) := by
    rw [← Real.log_inv]; congr 1; field_simp [hε.ne', hπ.ne']
  linarith [hmar1 c' hc_ne]

end
end Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
