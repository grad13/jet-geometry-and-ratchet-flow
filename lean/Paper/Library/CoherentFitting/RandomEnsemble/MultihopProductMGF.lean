module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopMGFPrimitives
/-! # `MultihopProductMGF` — Multi-Hop Rademacher Product MGF & Arbitrary-Depth Concentration -/
@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.MultihopProductMGF

open Matrix Paper.Library.Common.LinearAlgebra Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
  Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration Paper.Library.CoherentFitting.RandomEnsemble.MultihopMGFPrimitives
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg sq_vecNorm)
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! ## Section 3 — Single-Vector `n`-Hop Chain & Arbitrary-Depth Norm-Squared Concentration -/
abbrev SingleChainEnsemble (n m : ℕ) : Type := (Fin n → Fin m → RadVec m) × RadVec m
def singleSplitBottom {n m : ℕ} : SingleChainEnsemble (n + 1) m ≃ (Fin m → RadVec m) × SingleChainEnsemble n m where
  toFun ω := (ω.1 0, (fun l => ω.1 l.succ, ω.2)); invFun p := (Fin.cases p.1 p.2.1, p.2.2)
  left_inv ω := Prod.ext (funext fun l => Fin.cases rfl (fun _ => rfl) l) rfl
  right_inv _ := Prod.ext (by simp) (Prod.ext (funext fun _ => by simp) rfl)
def singlePullbackChain {m : ℕ} (σ_hid σ_out : ℝ) : {n : ℕ} → SingleChainEnsemble n m → Fin (n + 1) → (Fin m → ℝ)
  | 0, ω => fun _ => meanZeroProj (radRow σ_out ω.2)
  | _ + 1, ω => let tail := singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2
      Fin.cases (meanZeroProj ((radMatrix m m σ_hid (ω.1 0))ᵀ *ᵥ tail 0)) tail
private lemma singlePullbackChain_succ {n m : ℕ} (σ_hid σ_out : ℝ) (ω : SingleChainEnsemble (n + 1) m) (j : Fin (n + 1)) :
    singlePullbackChain σ_hid σ_out ω j.succ = singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 j := by simp [singlePullbackChain]
private lemma vecNormSq_eq_zero_vec {m : ℕ} {v : Fin m → ℝ} (hv : vecNormSq v = 0) : v = 0 := by
  ext i; exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hv i (Finset.mem_univ i))
private lemma stepNormRatio_mul_vecNormSq_eq {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (w : Fin m → RadVec m) (u : Fin m → ℝ) :
    vecNormSq ((radMatrix m m σ w)ᵀ *ᵥ u) = σ ^ 2 * stepNormRatio m σ w u * vecNormSq u := by
  by_cases hu : vecNormSq u = 0
  · simp [vecNormSq_eq_zero_vec hu, vecNormSq]
  · unfold stepNormRatio; simp only [hu, ↓reduceIte]; field_simp [hσ.ne', hu]
private lemma singleChain_prod_succ {n m : ℕ} (σ_hid σ_out : ℝ) (F : (Fin m → RadVec m) → (Fin m → ℝ) → ℝ) (ω : SingleChainEnsemble (n + 1) m) :
    (∏ l : Fin (n + 1), F (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ)) = F (ω.1 0) (singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 0) *
      ∏ j : Fin n, F ((singleSplitBottom ω).2.1 j) (singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 j.succ) := by rw [Fin.prod_univ_succ]; rfl
private lemma singleChain_prod_mgf_le {m : ℕ} (σ_hid σ_out : ℝ) (F : (Fin m → RadVec m) → (Fin m → ℝ) → ℝ)
    (hF_nn : ∀ w u, 0 ≤ F w u) {B : ℝ} (hB_nn : 0 ≤ B) (hF_bd : ∀ u : Fin m → ℝ, unifExpect (fun w => F w u) ≤ B) :
    ∀ {n : ℕ}, unifExpect (fun ω : SingleChainEnsemble n m => ∏ l : Fin n, F (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ)) ≤ B ^ n
  | 0 => by simp [unifExpect_const]
  | n + 1 => by
      simp_rw [singleChain_prod_succ]
      exact ((unifExpect_equiv_prod_cond_mul_le singleSplitBottom (fun w b => F w (singlePullbackChain σ_hid σ_out b 0))
        (fun b => ∏ j : Fin n, F (b.1 j) (singlePullbackChain σ_hid σ_out b j.succ)) (fun _ => Finset.prod_nonneg fun _ _ => hF_nn _ _) (fun _ => hF_bd _)).trans
        (mul_le_mul_of_nonneg_left (singleChain_prod_mgf_le σ_hid σ_out F hF_nn hB_nn hF_bd) hB_nn)).trans_eq (pow_succ' B n).symm
private lemma singleChain_sum_chernoff_le {n m L_tot : ℕ} (hn : n ≤ L_tot) {σ_hid σ_out a c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (g : (Fin m → RadVec m) → (Fin m → ℝ) → ℝ) (hmgf : ∀ u : Fin m → ℝ, unifExpect (fun w => Real.exp (c * g w u)) ≤ Real.exp B) :
    unifProb (fun ω : SingleChainEnsemble n m => a ≤ ∑ l : Fin n, g (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ)) ≤ Real.exp (-(c * a) + (L_tot : ℝ) * B) := by
  have hexp : unifExpect (fun ω : SingleChainEnsemble n m => Real.exp (c * ∑ l : Fin n, g (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ))) ≤ Real.exp ((L_tot : ℝ) * B) := by
    simp_rw [Finset.mul_sum, Real.exp_sum]
    exact ((singleChain_prod_mgf_le σ_hid σ_out (fun w u => Real.exp (c * g w u)) (fun _ _ => (Real.exp_pos _).le) (Real.exp_pos _).le hmgf
      (n := n)).trans_eq (Real.exp_nat_mul B n).symm).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hB))
  exact (unifProb_chernoff_exp_le _ hc).trans ((mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]))
private lemma singleChain_exists_step_le {m : ℕ} (σ_hid σ_out : ℝ) (Q : (Fin m → RadVec m) → (Fin m → ℝ) → Prop) {c : ℝ} (hc_nn : 0 ≤ c)
    (hQ : ∀ u : Fin m → ℝ, unifProb (fun w : Fin m → RadVec m => Q w u) ≤ c) :
    ∀ {n : ℕ}, unifProb (fun ω : SingleChainEnsemble n m => ∃ l : Fin n, Q (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ)) ≤ (n : ℝ) * c
  | 0 => by rw [unifProb_eq_zero_of_false fun ω ⟨l, _⟩ => l.elim0]; simp
  | n + 1 => by
      have hcov : ∀ ω : SingleChainEnsemble (n + 1) m, (∃ l : Fin (n + 1), Q (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ)) →
          (True ∧ Q (singleSplitBottom ω).1 (singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 0)) ∨
          (∃ j : Fin n, Q ((singleSplitBottom ω).2.1 j) (singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 j.succ)) := fun ω ⟨l, hl⟩ =>
        Fin.cases (fun h0 => Or.inl ⟨trivial, h0⟩) (fun j hj => Or.inr ⟨j, by simpa [singlePullbackChain_succ, singleSplitBottom] using hj⟩) l hl
      have hhead := unifProb_equiv_prod_cond_le (singleSplitBottom (n := n) (m := m)) (fun _ => True)
        (fun w b => Q w (singlePullbackChain σ_hid σ_out b 0)) hc_nn fun _ _ => hQ _
      have htail : unifProb (fun ω : SingleChainEnsemble (n + 1) m => ∃ j : Fin n, Q ((singleSplitBottom ω).2.1 j) (singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 j.succ)) ≤ (n : ℝ) * c :=
        (unifProb_equiv_snd_eq singleSplitBottom (fun b => ∃ j : Fin n, Q (b.1 j) (singlePullbackChain σ_hid σ_out b j.succ))).trans_le
          (singleChain_exists_step_le σ_hid σ_out Q hc_nn hQ)
      exact (unifProb_mono hcov).trans ((unifProb_or_le _ _).trans (by push_cast; linarith))
private lemma singlePullbackChain_normSq_upper_det {m : ℕ} (hm : 0 < m) {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) :
    ∀ {n : ℕ} (ω : SingleChainEnsemble n m), vecNormSq (singlePullbackChain σ_hid σ_out ω 0) ≤
      σ_hid ^ (2 * n) * σ_out ^ 2 * ∏ l : Fin n, stepNormRatio m σ_hid (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ)
  | 0, ω => by simpa [singlePullbackChain] using (vecNormSq_meanZeroProj_le _).trans_eq (radRow_normSq hm σ_out ω.2)
  | n + 1, ω => by
      have ih := singlePullbackChain_normSq_upper_det hm hσ_hid (σ_out := σ_out) (singleSplitBottom ω).2
      have hv0 := (vecNormSq_meanZeroProj_le _).trans_eq (stepNormRatio_mul_vecNormSq_eq hσ_hid (ω.1 0) (singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 0))
      rw [singleChain_prod_succ, show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]
      exact (hv0.trans (mul_le_mul_of_nonneg_left ih (mul_nonneg (sq_nonneg _) (stepNormRatio_nonneg _ _ _ _)))).trans_eq (by ring)
theorem singleChain_normSq_upper_prob {n m L_tot : ℕ} (hm : 0 < m) (hn : n ≤ L_tot) (hL : 1 ≤ L_tot) {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) :
    unifProb (fun ω : SingleChainEnsemble n m => (3 / 2 : ℝ) * σ_hid ^ (2 * n) * σ_out ^ 2 ≤ vecNormSq (singlePullbackChain σ_hid σ_out ω 0)) ≤
      Real.exp (-((m : ℝ) / (108 * (L_tot : ℝ)))) := by
  have hL_pos : (0 : ℝ) < L_tot := Nat.cast_pos.mpr hL; have hL_ge1 : (1 : ℝ) ≤ L_tot := by exact_mod_cast hL
  set lam : ℝ := 1 / (18 * L_tot)
  have hlam1 : lam ≤ 1 / 4 := by dsimp [lam]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hcov : ∀ ω : SingleChainEnsemble n m, (3 / 2 : ℝ) * σ_hid ^ (2 * n) * σ_out ^ 2 ≤ vecNormSq (singlePullbackChain σ_hid σ_out ω 0) →
      (1 / 3 : ℝ) ≤ ∑ l : Fin n, (stepNormRatio m σ_hid (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ) - 1) := fun ω hnrm => by
    have hdet := singlePullbackChain_normSq_upper_det hm hσ_hid (σ_out := σ_out) ω
    have hprod : (3 / 2 : ℝ) ≤ ∏ l : Fin n, stepNormRatio m σ_hid (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ) :=
      le_of_mul_le_mul_left (show (σ_hid ^ (2 * n) * σ_out ^ 2) * (3 / 2 : ℝ) ≤ (σ_hid ^ (2 * n) * σ_out ^ 2) * _ by linarith) (by positivity)
    have hexp : ∏ l : Fin n, stepNormRatio m σ_hid (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ) ≤
        Real.exp (∑ l : Fin n, (stepNormRatio m σ_hid (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ) - 1)) := by
      rw [Real.exp_sum]; exact Finset.prod_le_prod₀ (fun _ _ => stepNormRatio_nonneg _ _ _ _)
        fun l _ => by linarith [Real.add_one_le_exp (stepNormRatio m σ_hid (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ) - 1)]
    exact one_div_three_le_log_three_half.trans ((Real.log_le_log (by norm_num) (hprod.trans hexp)).trans_eq (Real.log_exp _))
  have hmgf : ∀ u : Fin m → ℝ, unifExpect (fun w => Real.exp (lam * m * (stepNormRatio m σ_hid w u - 1))) ≤ Real.exp (3 * m * lam ^ 2) := fun u => by
    simp_rw [show ∀ w, Real.exp (lam * m * (stepNormRatio m σ_hid w u - 1)) = Real.exp (-(lam * m)) * Real.exp (lam * m * stepNormRatio m σ_hid w u) from
      fun _ => by rw [← Real.exp_add]; exact congrArg Real.exp (by ring), unifExpect_const_mul]
    exact (mul_le_mul_of_nonneg_left ((radMatrix_normRatio_upper_mgf_le hσ_hid (by dsimp [lam]; positivity) hlam1 u).trans_eq (Real.exp_nat_mul _ m).symm)
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; exact congrArg Real.exp (by ring))
  exact (unifProb_mono hcov).trans ((singleChain_sum_chernoff_le hn (by dsimp [lam]; positivity) (by positivity) _ hmgf).trans_eq
    (congrArg Real.exp (by dsimp [lam]; field_simp [hL_pos.ne']; ring)))
private lemma singlePullbackChain_normSq_lower_det {m L_tot : ℕ} (hm : 0 < m) (hL : 1 ≤ L_tot) {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) : ∀ {n : ℕ} (ω : SingleChainEnsemble n m),
    (∀ l : Fin n, 1 / 2 < stepNormRatio m σ_hid (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ)) →
    (∀ l : Fin n, (∑ j : Fin m, ((radMatrix m m σ_hid (ω.1 l))ᵀ *ᵥ singlePullbackChain σ_hid σ_out ω l.succ) j) ^ 2 / (m : ℝ) ≤
      (1 / (12 * (L_tot : ℝ))) * σ_hid ^ 2 * vecNormSq (singlePullbackChain σ_hid σ_out ω l.succ)) →
    (1 - 1 / (6 * (L_tot : ℝ))) ^ n * (∏ l : Fin n, stepNormRatio m σ_hid (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ)) *
      σ_hid ^ (2 * n) * vecNormSq (meanZeroProj (radRow σ_out ω.2)) ≤ vecNormSq (singlePullbackChain σ_hid σ_out ω 0)
  | 0, ω, _, _ => by simp [singlePullbackChain]
  | n + 1, ω, hstep, hmean => by
      have h1_nn : 0 ≤ 1 - 1 / (6 * (L_tot : ℝ)) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ L_tot by exact_mod_cast hL]
      have ih := singlePullbackChain_normSq_lower_det hm hL hσ_hid (singleSplitBottom ω).2
        (fun j => by simpa [singlePullbackChain_succ, singleSplitBottom] using hstep j.succ)
        (fun j => by simpa [singlePullbackChain_succ, singleSplitBottom] using hmean j.succ)
      let v1 := singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 0; let R0 := stepNormRatio m σ_hid (ω.1 0) v1
      have ih' : (1 - 1 / (6 * (L_tot : ℝ))) ^ n * (∏ l : Fin n, stepNormRatio m σ_hid ((singleSplitBottom ω).2.1 l)
          (singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 l.succ)) * σ_hid ^ (2 * n) * vecNormSq (meanZeroProj (radRow σ_out ω.2)) ≤ vecNormSq v1 := ih
      have hs0 := hstep 0; have hm0 := hmean 0; rw [singlePullbackChain_succ] at hs0 hm0
      have hv0_lb : (1 - 1 / (6 * (L_tot : ℝ))) * R0 * σ_hid ^ 2 * vecNormSq v1 ≤ vecNormSq (singlePullbackChain σ_hid σ_out ω 0) := by
        change _ ≤ vecNormSq (meanZeroProj ((radMatrix m m σ_hid (ω.1 0))ᵀ *ᵥ v1)); rw [vecNormSq_meanZeroProj_eq, stepNormRatio_mul_vecNormSq_eq hσ_hid]
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hs0.le (by positivity : 0 ≤ 6 * (L_tot : ℝ))).trans_eq'
          (by ring) : (1 / (12 * (L_tot : ℝ))) ≤ R0 / (6 * (L_tot : ℝ))) (sq_nonneg σ_hid)) (vecNormSq_nonneg v1)
        dsimp [R0] at hmul ⊢; linarith [hm0, show (1 - 1 / (6 * (L_tot : ℝ))) * stepNormRatio m σ_hid (ω.1 0) v1 * σ_hid ^ 2 * vecNormSq v1 =
          σ_hid ^ 2 * stepNormRatio m σ_hid (ω.1 0) v1 * vecNormSq v1 - (stepNormRatio m σ_hid (ω.1 0) v1 / (6 * (L_tot : ℝ))) * σ_hid ^ 2 * vecNormSq v1 by ring]
      rw [singleChain_prod_succ, pow_succ', show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]
      have hnn_ih : 0 ≤ (1 - 1 / (6 * (L_tot : ℝ))) * R0 * σ_hid ^ 2 := mul_nonneg (mul_nonneg h1_nn (by dsimp [R0]; linarith [hs0])) (sq_nonneg _)
      exact le_of_eq_of_le (by dsimp [R0, v1]; ring) ((mul_le_mul_of_nonneg_left ih' hnn_ih).trans hv0_lb)
private lemma radMatrix_colSum_tail_le {m L_tot : ℕ} (hm : 0 < m) (hL : 1 ≤ L_tot) {σ : ℝ} (hσ : 0 < σ) (u : Fin m → ℝ) :
    unifProb (fun w : Fin m → RadVec m => (1 / (12 * (L_tot : ℝ))) * σ ^ 2 * vecNormSq u <
        (∑ j : Fin m, ((radMatrix m m σ w)ᵀ *ᵥ u) j) ^ 2 / (m : ℝ)) ≤ 2 * Real.exp (-((m : ℝ) / (24 * (L_tot : ℝ)))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hL_pos : (0 : ℝ) < L_tot := Nat.cast_pos.mpr hL
  by_cases hu : vecNormSq u = 0
  · rw [unifProb_eq_zero_of_false fun w => by simp [vecNormSq_eq_zero_vec hu, vecNormSq]]; positivity
  · have hu_pos : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu)
    let τ := Real.sqrt ((m : ℝ) / (12 * (L_tot : ℝ))) * σ * vecNorm u; have hτ_nn : 0 ≤ τ := by dsimp [τ, vecNorm]; positivity
    have hdot : ∀ w : Fin m → RadVec m, ∑ j : Fin m, ((radMatrix m m σ w)ᵀ *ᵥ u) j = u ⬝ᵥ (radMatrix m m σ w *ᵥ fun _ => 1) := fun w => by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, mul_one, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    refine (unifProb_mono fun w hw => by
      rw [← hdot]
      have hsq : τ ^ 2 ≤ |∑ j : Fin m, ((radMatrix m m σ w)ᵀ *ᵥ u) j| ^ 2 := by
        rw [sq_abs]; simp only [τ, mul_pow, sq_vecNorm]; rw [Real.sq_sqrt (by positivity)]; rw [lt_div_iff₀ hm_pos] at hw
        linarith [show (1 / (12 * (L_tot : ℝ))) * σ ^ 2 * vecNormSq u * (m : ℝ) = (m : ℝ) / (12 * (L_tot : ℝ)) * σ ^ 2 * vecNormSq u by ring]
      exact (Real.sqrt_sq hτ_nn).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (abs_nonneg _)))).trans
      ((radMatrix_bilinear_tail_le hm hσ (mul_pos hu_pos hm_pos) hτ_nn u _ (by unfold vecNormSq; simp)).trans_eq ?_)
    congr 2; simp only [τ, mul_pow, sq_vecNorm]
    rw [Real.sq_sqrt (by positivity)]; field_simp [hm_pos.ne', hL_pos.ne', hσ.ne', hu_pos.ne']; ring
theorem singleChain_normSq_lower_prob {n m L_tot : ℕ} (hm : 0 < m) (hn : n ≤ L_tot) (hL : 1 ≤ L_tot) {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) :
    unifProb (fun ω : SingleChainEnsemble n m => vecNormSq (singlePullbackChain σ_hid σ_out ω 0) ≤ (1 / 2 : ℝ) * σ_hid ^ (2 * n) * σ_out ^ 2) ≤
      (3 * (L_tot : ℝ) + 3) * Real.exp (-((m : ℝ) / (2880 * (L_tot : ℝ)))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hL_pos : (0 : ℝ) < L_tot := Nat.cast_pos.mpr hL; have hL_ge1 : (1 : ℝ) ≤ L_tot := by exact_mod_cast hL
  by_cases hm_big : 2880 * (L_tot : ℝ) ≤ (m : ℝ)
  · let Bad_bot : SingleChainEnsemble n m → Prop := fun ω => Real.sqrt ((m : ℝ) / 5) * σ_out ≤ |∑ j : Fin m, radRow σ_out ω.2 j|
    let Bad_mean : SingleChainEnsemble n m → Prop := fun ω => ∃ l : Fin n, (1 / (12 * (L_tot : ℝ))) * σ_hid ^ 2 * vecNormSq (singlePullbackChain σ_hid σ_out ω l.succ) <
        (∑ j : Fin m, ((radMatrix m m σ_hid (ω.1 l))ᵀ *ᵥ singlePullbackChain σ_hid σ_out ω l.succ) j) ^ 2 / m
    let Bad_step : SingleChainEnsemble n m → Prop := fun ω => ∃ l : Fin n, stepNormRatio m σ_hid (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ) ≤ 1 / 2
    let Bad_prod : SingleChainEnsemble n m → Prop := fun ω => ∏ l : Fin n, clampRatio (stepNormRatio m σ_hid (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ)) ≤ 3 / 4
    have hcov : ∀ ω, vecNormSq (singlePullbackChain σ_hid σ_out ω 0) ≤ (1 / 2 : ℝ) * σ_hid ^ (2 * n) * σ_out ^ 2 → Bad_bot ω ∨ Bad_mean ω ∨ Bad_step ω ∨ Bad_prod ω := by
      intro ω hnorm; by_contra hgood; push Not at hgood; obtain ⟨hnbot, hnmean, hnstep, hnprod⟩ := hgood
      have hstep' : ∀ l : Fin n, 1 / 2 < stepNormRatio m σ_hid (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ) := fun l => not_le.mp fun hle => hnstep ⟨l, hle⟩
      have hvn_gt : (4 / 5 : ℝ) * σ_out ^ 2 < vecNormSq (meanZeroProj (radRow σ_out ω.2)) := by
        have h1 := pow_lt_pow_left₀ (not_le.mp hnbot) (abs_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)
        rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h1; rw [vecNormSq_meanZeroProj_eq, radRow_normSq hm σ_out ω.2, lt_sub_comm, div_lt_iff₀ hm_pos]; linarith
      have hprod_gt : (3 / 4 : ℝ) < ∏ l : Fin n, stepNormRatio m σ_hid (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ) := lt_of_lt_of_le (not_le.mp hnprod)
        (Finset.prod_le_prod₀ (fun _ _ => (clampRatio_mem _).1.trans' (by norm_num)) fun l _ => by
          dsimp [clampRatio]; rw [max_eq_right (le_min (hstep' l).le (by norm_num))]; exact min_le_left _ _)
      have hbern : (5 / 6 : ℝ) ≤ (1 - 1 / (6 * (L_tot : ℝ))) ^ n := by
        have h1 := one_add_mul_le_pow (by rw [neg_le, neg_neg, div_le_iff₀ (by positivity)]; linarith : (-2 : ℝ) ≤ -(1 / (6 * (L_tot : ℝ)))) n
        rw [sub_eq_add_neg]; linarith [show (n : ℝ) * (1 / (6 * (L_tot : ℝ))) ≤ 1 / 6 by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith [show (n : ℝ) ≤ L_tot by exact_mod_cast hn]]
      have hdet := singlePullbackChain_normSq_lower_det hm hL hσ_hid ω hstep' fun l => le_of_not_gt fun hlt => hnmean ⟨l, hlt⟩
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hbern hprod_gt.le (by norm_num) (by positivity)) (by positivity : 0 ≤ σ_hid ^ (2 * n))
      linarith [mul_lt_mul_of_pos_left hvn_gt (by positivity : 0 < (5 / 6 : ℝ) * (3 / 4) * σ_hid ^ (2 * n)),
        mul_le_mul_of_nonneg_right h1 (vecNormSq_nonneg (meanZeroProj (radRow σ_out ω.2)))]
    have hexp_mon : ∀ {d : ℝ}, 0 < d → d ≤ 2880 * (L_tot : ℝ) → Real.exp (-((m : ℝ) / d)) ≤ Real.exp (-((m : ℝ) / (2880 * (L_tot : ℝ)))) :=
      fun hd0 hd => Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left hm_pos.le hd0 hd))
    have hbot : unifProb Bad_bot ≤ 2 * Real.exp (-((m : ℝ) / (2880 * (L_tot : ℝ)))) := by
      have hbot_eq : unifProb Bad_bot = unifProb (fun w : RadVec m => Real.sqrt ((m : ℝ) / 5) * σ_out ≤ |∑ j : Fin m, radRow σ_out w j|) :=
        unifProb_equiv_snd_eq (Equiv.refl (SingleChainEnsemble n m)) (fun w : RadVec m => Real.sqrt ((m : ℝ) / 5) * σ_out ≤ |∑ j : Fin m, radRow σ_out w j|)
      rw [hbot_eq]; refine (radRow_sum_tail_le hm hσ_out (by positivity)).trans ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), show ((m : ℝ) / 5 * σ_out ^ 2) / (2 * σ_out ^ 2) = (m : ℝ) / 10 by field_simp [hσ_out.ne']; ring]
      exact mul_le_mul_of_nonneg_left (hexp_mon (by norm_num) (by linarith)) zero_le_two
    have hmean : unifProb Bad_mean ≤ 2 * (L_tot : ℝ) * Real.exp (-((m : ℝ) / (2880 * (L_tot : ℝ)))) := by
      dsimp only [Bad_mean]
      refine ((singleChain_exists_step_le σ_hid σ_out (fun w u => (1 / (12 * (L_tot : ℝ))) * σ_hid ^ 2 * vecNormSq u <
        (∑ j : Fin m, ((radMatrix m m σ_hid w)ᵀ *ᵥ u) j) ^ 2 / m) (by positivity) (fun u => radMatrix_colSum_tail_le hm hL hσ_hid u)).trans_eq (by ring)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by norm_num : (0 : ℝ) ≤ 2)) (hexp_mon (by positivity) (by linarith)) (Real.exp_pos _).le (by positivity))
    have hstep : unifProb Bad_step ≤ (L_tot : ℝ) * Real.exp (-((m : ℝ) / (2880 * (L_tot : ℝ)))) := by
      dsimp only [Bad_step]
      have hst : ∀ u : Fin m → ℝ, unifProb (fun w : Fin m → RadVec m => stepNormRatio m σ_hid w u ≤ 1 / 2) ≤ Real.exp (-((m : ℝ) / 24)) := fun u => by
        have hs := (radMatrix_normRatio_twoSided_tail_le hσ_hid (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) u).2
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hs
        exact hs.trans_eq (congrArg Real.exp (by ring))
      exact (singleChain_exists_step_le σ_hid σ_out (fun w u => stepNormRatio m σ_hid w u ≤ 1 / 2) (Real.exp_pos _).le hst).trans
        (mul_le_mul (by exact_mod_cast hn) (hexp_mon (by norm_num) (by linarith)) (Real.exp_pos _).le (by positivity))
    have hprod : unifProb Bad_prod ≤ Real.exp (-((m : ℝ) / (2880 * (L_tot : ℝ)))) := by
      set α := 1 / (192 * (L_tot : ℝ)); have hα0 : 0 ≤ α := by dsimp [α]; positivity
      have hα1 : α ≤ 1 / 192 := by dsimp [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hcov_p : ∀ ω, Bad_prod ω → (1 / 4 : ℝ) ≤ ∑ l : Fin n, (-Real.log (clampRatio (stepNormRatio m σ_hid (ω.1 l) (singlePullbackChain σ_hid σ_out ω l.succ)))) := by
        intro ω hbp; have hlog := Real.log_le_log (Finset.prod_pos fun _ _ => (clampRatio_mem _).1.trans_lt' (by norm_num)) hbp
        rw [Real.log_prod fun l _ => ((clampRatio_mem _).1.trans_lt' (by norm_num)).ne', show Real.log (3 / 4 : ℝ) = -Real.log (4 / 3) by
          rw [← Real.log_inv]; congr 1; norm_num] at hlog
        rw [Finset.sum_neg_distrib]; linarith [one_div_four_le_log_four_third]
      have hexp_bd : -(α * (m : ℝ) * (1 / 4 : ℝ)) + (L_tot : ℝ) * (3 * (m : ℝ) * α ^ 2 + (1 / 2 : ℝ) * Real.exp (-((m : ℝ) / 12)) + 288 * α) ≤ -((m : ℝ) / (2880 * (L_tot : ℝ))) := by
        have htail_e : (L_tot : ℝ) / 2 * Real.exp (-((m : ℝ) / 12)) ≤ 1 / 480 := by
          have hexp_ge : 240 * (L_tot : ℝ) ≤ Real.exp ((m : ℝ) / 12) :=
            (by linarith : 240 * (L_tot : ℝ) ≤ (m : ℝ) / 12 + 1).trans (Real.add_one_le_exp ((m : ℝ) / 12))
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have hsub : -(α * (m : ℝ) * (1 / 4 : ℝ)) + (L_tot : ℝ) * (3 * (m : ℝ) * α ^ 2 + 288 * α) ≤ -((m : ℝ) / (2880 * (L_tot : ℝ))) - 1 / 480 := by
          dsimp [α]; rw [le_sub_iff_add_le]; field_simp [hL_pos.ne']; linarith
        linarith
      exact (unifProb_mono hcov_p).trans ((singleChain_sum_chernoff_le hn (by positivity) (by positivity) _
        (fun u => (radMatrix_clampedLog_mgf_le hσ_hid hα0 hα1 u).trans (by
          have hadd := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((1 / 2 : ℝ) * Real.exp (-((m : ℝ) / 12))))
            (by positivity : 0 ≤ (Real.exp (3 * α ^ 2)) ^ m * Real.exp (288 * α))
          rw [add_comm ((1 / 2 : ℝ) * Real.exp (-((m : ℝ) / 12))) 1] at hadd
          exact hadd.trans_eq (by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; exact congrArg Real.exp (by ring))))).trans
        (Real.exp_le_exp.mpr hexp_bd))
    exact (unifProb_mono hcov).trans (by
      linarith [unifProb_or_le Bad_bot (fun ω => Bad_mean ω ∨ Bad_step ω ∨ Bad_prod ω),
        unifProb_or_le Bad_mean (fun ω => Bad_step ω ∨ Bad_prod ω), unifProb_or_le Bad_step Bad_prod])
  · have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hq : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
        _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    have htail : (1 / 4 : ℝ) ≤ Real.exp (-((m : ℝ) / (2880 * (L_tot : ℝ)))) :=
      hq.trans (Real.exp_le_exp.mpr (neg_le_neg ((div_le_one (by positivity)).mpr (not_le.mp hm_big).le)))
    exact (unifProb_le_one _).trans (by nlinarith)
private abbrev badNorm (m : ℕ) (σ_hid σ_out : ℝ) {n : ℕ} (ℓ : Fin (n + 1)) (ω : SingleChainEnsemble n m) : Prop :=
  ¬ ((1 / 2 : ℝ) * σ_hid ^ (2 * (n - ℓ.val)) * σ_out ^ 2 ≤ vecNormSq (singlePullbackChain σ_hid σ_out ω ℓ) ∧
    vecNormSq (singlePullbackChain σ_hid σ_out ω ℓ) ≤ (3 / 2 : ℝ) * σ_hid ^ (2 * (n - ℓ.val)) * σ_out ^ 2)
private lemma singleChain_normSq_zero_prob {n m L_tot : ℕ} (hm : 0 < m) (hn : n ≤ L_tot) (hL : 1 ≤ L_tot) {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) :
    unifProb (badNorm m σ_hid σ_out (0 : Fin (n + 1))) ≤ (3 * (L_tot : ℝ) + 4) * Real.exp (-((m : ℝ) / (2880 * (L_tot : ℝ)))) := by
  have hexp : Real.exp (-((m : ℝ) / (108 * L_tot))) ≤ Real.exp (-((m : ℝ) / (2880 * L_tot))) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) (by linarith [show (0 : ℝ) < L_tot by positivity])))
  have hcov : unifProb (badNorm m σ_hid σ_out (0 : Fin (n + 1))) ≤ unifProb (fun ω : SingleChainEnsemble n m =>
      vecNormSq (singlePullbackChain σ_hid σ_out ω 0) ≤ (1 / 2 : ℝ) * σ_hid ^ (2 * n) * σ_out ^ 2 ∨
        (3 / 2 : ℝ) * σ_hid ^ (2 * n) * σ_out ^ 2 ≤ vecNormSq (singlePullbackChain σ_hid σ_out ω 0)) :=
    unifProb_mono fun ω h => by simp only [badNorm, Fin.val_zero, Nat.sub_zero] at h; rcases not_and_or.mp h with h1 | h2; exacts [Or.inl (by linarith), Or.inr (by linarith)]
  linarith [hcov, unifProb_or_le (fun ω : SingleChainEnsemble n m => vecNormSq (singlePullbackChain σ_hid σ_out ω 0) ≤ (1 / 2 : ℝ) * σ_hid ^ (2 * n) * σ_out ^ 2)
      (fun ω : SingleChainEnsemble n m => (3 / 2 : ℝ) * σ_hid ^ (2 * n) * σ_out ^ 2 ≤ vecNormSq (singlePullbackChain σ_hid σ_out ω 0)),
    singleChain_normSq_lower_prob (n := n) hm hn hL hσ_hid hσ_out, singleChain_normSq_upper_prob (n := n) hm hn hL hσ_hid hσ_out]
private lemma singleChain_normSq_hop_prob {m L_tot : ℕ} (hm : 0 < m) (hL : 1 ≤ L_tot) {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) :
    ∀ {n : ℕ} (_hn : n ≤ L_tot) (ℓ : Fin (n + 1)), unifProb (badNorm m σ_hid σ_out ℓ) ≤ (3 * (L_tot : ℝ) + 4) * Real.exp (-((m : ℝ) / (2880 * (L_tot : ℝ))))
  | 0, hn, ℓ => by fin_cases ℓ; exact singleChain_normSq_zero_prob hm hn hL hσ_hid hσ_out
  | n + 1, hn, ℓ => by
      induction ℓ using Fin.cases with
      | zero => exact singleChain_normSq_zero_prob hm hn hL hσ_hid hσ_out
      | succ j =>
          rw [show badNorm m σ_hid σ_out j.succ = (fun ω => badNorm m σ_hid σ_out j (singleSplitBottom ω).2) by
            ext ω; simp [badNorm, Fin.val_succ, singlePullbackChain_succ], unifProb_equiv_snd_eq singleSplitBottom (badNorm m σ_hid σ_out j)]
          exact singleChain_normSq_hop_prob hm hL hσ_hid hσ_out (Nat.le_of_succ_le hn) j
theorem singleChain_normSq_all_hops_prob {n m L_tot : ℕ} (hm : 0 < m) (hn : n ≤ L_tot) (hL : 1 ≤ L_tot) {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) :
    unifProb (fun ω : SingleChainEnsemble n m => ¬ ∀ ℓ : Fin (n + 1), (1 / 2 : ℝ) * σ_hid ^ (2 * (n - ℓ.val)) * σ_out ^ 2 ≤ vecNormSq (singlePullbackChain σ_hid σ_out ω ℓ) ∧
      vecNormSq (singlePullbackChain σ_hid σ_out ω ℓ) ≤ (3 / 2 : ℝ) * σ_hid ^ (2 * (n - ℓ.val)) * σ_out ^ 2) ≤
      ((n : ℝ) + 1) * (3 * (L_tot : ℝ) + 4) * Real.exp (-((m : ℝ) / (2880 * (L_tot : ℝ)))) := by
  exact (unifProb_mono fun _ h => not_forall.mp h).trans ((unifProb_exists_fin_le _).trans
    ((Finset.sum_le_sum fun ℓ _ => singleChain_normSq_hop_prob hm hL hσ_hid hσ_out hn ℓ).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])))
end
end Paper.Library.CoherentFitting.RandomEnsemble.MultihopProductMGF
