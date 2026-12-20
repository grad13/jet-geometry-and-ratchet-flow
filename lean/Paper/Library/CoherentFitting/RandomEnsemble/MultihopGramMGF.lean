module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopProductMGF
/-! # `MultihopGramMGF` — Multi-Class Arbitrary-Depth Off-Diagonal Multi-Hop Gram MGF Concentration -/
@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.MultihopGramMGF
open Matrix Paper.Library.Common.LinearAlgebra Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
  Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration Paper.Library.CoherentFitting.RandomEnsemble.MultihopMGFPrimitives Paper.Library.CoherentFitting.RandomEnsemble.MultihopProductMGF
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg)
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Two-Vector Polarization Increment MGF -/
abbrev PairChainEnsemble (n m : ℕ) : Type := (Fin n → Fin m → RadVec m) × RadVec m × RadVec m
def pairSplitBottom {n m : ℕ} : PairChainEnsemble (n + 1) m ≃ (Fin m → RadVec m) × PairChainEnsemble n m where
  toFun ω := (ω.1 0, (fun l => ω.1 l.succ, ω.2)); invFun p := (Fin.cases p.1 p.2.1, p.2.2)
  left_inv ω := Prod.ext (funext fun l => Fin.cases rfl (fun _ => rfl) l) rfl
  right_inv _ := Prod.ext (by simp) (Prod.ext (funext fun _ => by simp) rfl)
lemma pairPolarization_diff_eq {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ) (u_a u_b : Fin m → ℝ) :
    4 * ((Wᵀ *ᵥ u_a) ⬝ᵥ (Wᵀ *ᵥ u_b) - σ ^ 2 * (u_a ⬝ᵥ u_b)) =
      (vecNormSq (Wᵀ *ᵥ (u_a + u_b)) - σ ^ 2 * vecNormSq (u_a + u_b)) -
        (vecNormSq (Wᵀ *ᵥ (u_a - u_b)) - σ ^ 2 * vecNormSq (u_a - u_b)) := by
  have hpol : ∀ x y : Fin m → ℝ, 4 * (x ⬝ᵥ y) = vecNormSq (x + y) - vecNormSq (x - y) := fun x y => by
    simp only [dotProduct, vecNormSq, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.add_apply, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Matrix.mulVec_add, Matrix.mulVec_sub]; linear_combination hpol (Wᵀ *ᵥ u_a) (Wᵀ *ᵥ u_b) - σ ^ 2 * hpol u_a u_b
private lemma stepNormRatio_mul_vecNormSq_eq {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (w : Fin m → RadVec m) (u : Fin m → ℝ) :
    vecNormSq ((radMatrix m m σ w)ᵀ *ᵥ u) = σ ^ 2 * stepNormRatio m σ w u * vecNormSq u := by
  by_cases hu : vecNormSq u = 0
  · have hz : u = 0 := by ext i; exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hu i (Finset.mem_univ i))
    simp [hz, vecNormSq]
  · unfold stepNormRatio; simp only [hu, ↓reduceIte]; field_simp [hσ.ne', hu]
private lemma vecNormSq_add_sub_le {m : ℕ} (u v : Fin m → ℝ) :
    vecNormSq (u + v) ≤ 2 * (vecNormSq u + vecNormSq v) ∧ vecNormSq (u - v) ≤ 2 * (vecNormSq u + vecNormSq v) := by
  unfold vecNormSq; rw [← Finset.sum_add_distrib, Finset.mul_sum]; constructor <;>
    exact Finset.sum_le_sum fun i _ => by simp only [Pi.add_apply, Pi.sub_apply]; nlinarith [sq_nonneg (u i - v i), sq_nonneg (u i + v i)]
theorem radMatrix_crossDot_clipped_mgf_le {m : ℕ} {σ S lam : ℝ} (hσ : 0 < σ) (hS : 0 < S) (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1 / 16) {u_a u_b : Fin m → ℝ} (ha : vecNormSq u_a ≤ 2 * S) (hb : vecNormSq u_b ≤ 2 * S) :
    unifExpect (fun w : Fin m → RadVec m => Real.exp (lam * (m : ℝ) *
      ((((radMatrix m m σ w)ᵀ *ᵥ u_a) ⬝ᵥ ((radMatrix m m σ w)ᵀ *ᵥ u_b) - σ ^ 2 * (u_a ⬝ᵥ u_b)) / (σ ^ 2 * S)))) ≤
      (Real.exp (36 * lam ^ 2)) ^ m := by
  let u_p := u_a + u_b; let u_m := u_a - u_b
  have hup : vecNormSq u_p ≤ 8 * S := (vecNormSq_add_sub_le u_a u_b).1.trans (by linarith)
  have hum : vecNormSq u_m ≤ 8 * S := (vecNormSq_add_sub_le u_a u_b).2.trans (by linarith)
  let lam_p := lam * vecNormSq u_p / (2 * S); let lam_m := lam * vecNormSq u_m / (2 * S)
  have hlp0 : 0 ≤ lam_p := div_nonneg (mul_nonneg hlam0 (vecNormSq_nonneg _)) (by linarith)
  have hlm0 : 0 ≤ lam_m := div_nonneg (mul_nonneg hlam0 (vecNormSq_nonneg _)) (by linarith)
  have hlp4 : lam_p ≤ 4 * lam := by dsimp [lam_p]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hlm4 : lam_m ≤ 4 * lam := by dsimp [lam_m]; rw [div_le_iff₀ (by positivity)]; nlinarith
  let X : (Fin m → RadVec m) → ℝ := fun w => Real.exp (lam_p * (m : ℝ) * (stepNormRatio m σ w u_p - 1) / 2)
  let Y : (Fin m → RadVec m) → ℝ := fun w => Real.exp (-(lam_m * (m : ℝ) * (stepNormRatio m σ w u_m - 1)) / 2)
  have hpt : ∀ w, Real.exp (lam * (m : ℝ) * ((((radMatrix m m σ w)ᵀ *ᵥ u_a) ⬝ᵥ ((radMatrix m m σ w)ᵀ *ᵥ u_b) -
      σ ^ 2 * (u_a ⬝ᵥ u_b)) / (σ ^ 2 * S))) = X w * Y w := fun w => by
    dsimp [X, Y]; rw [← Real.exp_add]; congr 1
    have h4 := pairPolarization_diff_eq (radMatrix m m σ w) σ u_a u_b
    have hp := stepNormRatio_mul_vecNormSq_eq hσ w u_p; have hm := stepNormRatio_mul_vecNormSq_eq hσ w u_m
    have hdiff : ((radMatrix m m σ w)ᵀ *ᵥ u_a) ⬝ᵥ ((radMatrix m m σ w)ᵀ *ᵥ u_b) - σ ^ 2 * (u_a ⬝ᵥ u_b) =
        (σ ^ 2 * vecNormSq u_p * (stepNormRatio m σ w u_p - 1) - σ ^ 2 * vecNormSq u_m * (stepNormRatio m σ w u_m - 1)) / 4 := by linarith
    rw [hdiff]; dsimp [lam_p, lam_m]; field_simp [hσ.ne', hS.ne']; ring
  have hX2 : unifExpect (fun w => (X w) ^ 2) ≤ (Real.exp (48 * lam ^ 2)) ^ m := by
    simp_rw [show ∀ w, (X w) ^ 2 = Real.exp (-(lam_p * (m : ℝ))) * Real.exp (lam_p * (m : ℝ) * stepNormRatio m σ w u_p)
      by intro w; dsimp [X]; rw [← Real.exp_nat_mul, ← Real.exp_add]; exact congrArg Real.exp (by push_cast; ring), unifExpect_const_mul]
    have h1 := (mul_le_mul_of_nonneg_left ((radMatrix_normRatio_upper_mgf_le hσ hlp0 (by linarith) u_p).trans_eq (Real.exp_nat_mul _ m).symm)
      (Real.exp_pos (-(lam_p * (m : ℝ)))).le).trans_eq (by rw [← Real.exp_add]; exact congrArg Real.exp (by ring) :
        Real.exp (-(lam_p * (m : ℝ))) * Real.exp ((m : ℝ) * (lam_p + 3 * lam_p ^ 2)) = Real.exp ((m : ℝ) * (3 * lam_p ^ 2)))
    exact h1.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg lam_p]) (Nat.cast_nonneg m))).trans_eq (Real.exp_nat_mul _ m))
  have hY2 : unifExpect (fun w => (Y w) ^ 2) ≤ (Real.exp (24 * lam ^ 2)) ^ m := by
    simp_rw [show ∀ w, (Y w) ^ 2 = Real.exp (lam_m * (m : ℝ)) * Real.exp (-(lam_m * (m : ℝ) * stepNormRatio m σ w u_m))
      by intro w; dsimp [Y]; rw [← Real.exp_nat_mul, ← Real.exp_add]; exact congrArg Real.exp (by push_cast; ring), unifExpect_const_mul]
    have h1 := (mul_le_mul_of_nonneg_left ((radMatrix_normRatio_neg_mgf_le hσ hlm0 u_m).trans_eq (Real.exp_nat_mul _ m).symm)
      (Real.exp_pos (lam_m * (m : ℝ))).le).trans_eq (by rw [← Real.exp_add]; exact congrArg Real.exp (by ring) :
        Real.exp (lam_m * (m : ℝ)) * Real.exp ((m : ℝ) * (-lam_m + (3 / 2 : ℝ) * lam_m ^ 2)) = Real.exp ((m : ℝ) * ((3 / 2 : ℝ) * lam_m ^ 2)))
    exact h1.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg lam_m]) (Nat.cast_nonneg m))).trans_eq (Real.exp_nat_mul _ m))
  simp_rw [hpt]; refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  calc (unifExpect (fun w => X w * Y w)) ^ 2 ≤ unifExpect (fun w => (X w) ^ 2) * unifExpect (fun w => (Y w) ^ 2) := unifExpect_cauchy_schwarz X Y
    _ ≤ (Real.exp (48 * lam ^ 2)) ^ m * (Real.exp (24 * lam ^ 2)) ^ m :=
        mul_le_mul hX2 hY2 (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    _ = ((Real.exp (36 * lam ^ 2)) ^ m) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; exact congrArg Real.exp (by push_cast; ring)

/-! ## Section 2 — Clipped Martingale Tower & Arbitrary-Depth Off-Diagonal Gram Concentration -/
def pairPullbackLeft {m : ℕ} (σ_hid σ_out : ℝ) {n : ℕ} (ω : PairChainEnsemble n m) : Fin (n + 1) → (Fin m → ℝ) := singlePullbackChain σ_hid σ_out (ω.1, ω.2.1)
def pairPullbackRight {m : ℕ} (σ_hid σ_out : ℝ) {n : ℕ} (ω : PairChainEnsemble n m) : Fin (n + 1) → (Fin m → ℝ) := singlePullbackChain σ_hid σ_out (ω.1, ω.2.2)
def hopScale (σ_hid σ_out : ℝ) (n k : ℕ) : ℝ := σ_hid ^ (2 * (n - k)) * σ_out ^ 2
def pairStepClippedInc {m : ℕ} (σ_hid S : ℝ) (w : Fin m → RadVec m) (u_a u_b : Fin m → ℝ) : ℝ :=
  if vecNormSq u_a ≤ 2 * S ∧ vecNormSq u_b ≤ 2 * S then
    (((radMatrix m m σ_hid w)ᵀ *ᵥ u_a) ⬝ᵥ ((radMatrix m m σ_hid w)ᵀ *ᵥ u_b) - σ_hid ^ 2 * (u_a ⬝ᵥ u_b)) / (σ_hid ^ 2 * S)
  else 0
def pairOffDiagClippedSum {n m : ℕ} (σ_hid σ_out : ℝ) (ω : PairChainEnsemble n m) : ℝ :=
  ∑ l : Fin n, pairStepClippedInc σ_hid (hopScale σ_hid σ_out n l.succ.val) (ω.1 l)
    (pairPullbackLeft σ_hid σ_out ω l.succ) (pairPullbackRight σ_hid σ_out ω l.succ)
private lemma singlePullbackChain_succ {n m : ℕ} (σ_hid σ_out : ℝ) (ω : SingleChainEnsemble (n + 1) m) (j : Fin (n + 1)) :
    singlePullbackChain σ_hid σ_out ω j.succ = singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 j := by simp [singlePullbackChain]
private lemma pairPullbackLeft_succ {n m : ℕ} (σ_hid σ_out : ℝ) (ω : PairChainEnsemble (n + 1) m) (j : Fin (n + 1)) :
    pairPullbackLeft σ_hid σ_out ω j.succ = pairPullbackLeft σ_hid σ_out (pairSplitBottom ω).2 j := by simp [pairPullbackLeft, singlePullbackChain, pairSplitBottom, singleSplitBottom]
private lemma pairPullbackRight_succ {n m : ℕ} (σ_hid σ_out : ℝ) (ω : PairChainEnsemble (n + 1) m) (j : Fin (n + 1)) :
    pairPullbackRight σ_hid σ_out ω j.succ = pairPullbackRight σ_hid σ_out (pairSplitBottom ω).2 j := by simp [pairPullbackRight, singlePullbackChain, pairSplitBottom, singleSplitBottom]
private lemma pairOffDiagClippedSum_succ {n m : ℕ} (σ_hid σ_out : ℝ) (ω : PairChainEnsemble (n + 1) m) :
    pairOffDiagClippedSum σ_hid σ_out ω = pairStepClippedInc σ_hid (hopScale σ_hid σ_out n 0) (ω.1 0)
      (pairPullbackLeft σ_hid σ_out (pairSplitBottom ω).2 0) (pairPullbackRight σ_hid σ_out (pairSplitBottom ω).2 0) +
      pairOffDiagClippedSum σ_hid σ_out (pairSplitBottom ω).2 := by
  unfold pairOffDiagClippedSum; rw [Fin.sum_univ_succ]; refine congrArg₂ (· + ·)
    (by rw [pairPullbackLeft_succ, pairPullbackRight_succ]; simp [hopScale, pairSplitBottom])
    (Finset.sum_congr rfl fun j _ => by rw [pairPullbackLeft_succ, pairPullbackRight_succ]; simp [hopScale, pairSplitBottom, Nat.succ_sub_succ])
private lemma pairStepClippedInc_signed_mgf_le {m : ℕ} {σ_hid S lam s : ℝ} (hσ : 0 < σ_hid) (hS : 0 < S)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 16) (hs : s = 1 ∨ s = -1) (u_a u_b : Fin m → ℝ) :
    unifExpect (fun w : Fin m → RadVec m => Real.exp (s * lam * (m : ℝ) * pairStepClippedInc σ_hid S w u_a u_b)) ≤
      (Real.exp (36 * lam ^ 2)) ^ m := by
  by_cases hgate : vecNormSq u_a ≤ 2 * S ∧ vecNormSq u_b ≤ 2 * S
  · simp only [pairStepClippedInc, hgate, and_self, ↓reduceIte]; rcases hs with rfl | rfl
    · simpa [one_mul] using radMatrix_crossDot_clipped_mgf_le hσ hS hlam0 hlam1 hgate.1 hgate.2
    · have hnb : vecNormSq (-u_b) ≤ 2 * S := by simpa [vecNormSq] using hgate.2
      simp_rw [show ∀ w : Fin m → RadVec m, -1 * lam * (m : ℝ) * ((((radMatrix m m σ_hid w)ᵀ *ᵥ u_a) ⬝ᵥ
          ((radMatrix m m σ_hid w)ᵀ *ᵥ u_b) - σ_hid ^ 2 * (u_a ⬝ᵥ u_b)) / (σ_hid ^ 2 * S)) = lam * (m : ℝ) *
          ((((radMatrix m m σ_hid w)ᵀ *ᵥ u_a) ⬝ᵥ ((radMatrix m m σ_hid w)ᵀ *ᵥ (-u_b)) - σ_hid ^ 2 * (u_a ⬝ᵥ (-u_b))) / (σ_hid ^ 2 * S))
        from fun w => by rw [Matrix.mulVec_neg, dotProduct_neg, dotProduct_neg]; ring]
      exact radMatrix_crossDot_clipped_mgf_le hσ hS hlam0 hlam1 hgate.1 hnb
  · simp only [pairStepClippedInc, hgate, ↓reduceIte, mul_zero, Real.exp_zero, unifExpect_const]; exact one_le_pow₀ (Real.one_le_exp (by positivity))
private lemma pairOffDiagClippedSum_signed_mgf_le {m : ℕ} {σ_hid σ_out lam s : ℝ} (hσ_hid : 0 < σ_hid)
    (hσ_out : 0 < σ_out) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 16) (hs : s = 1 ∨ s = -1) :
    ∀ {n : ℕ}, unifExpect (fun ω : PairChainEnsemble n m =>
      Real.exp (s * lam * (m : ℝ) * pairOffDiagClippedSum σ_hid σ_out ω)) ≤ ((Real.exp (36 * lam ^ 2)) ^ m) ^ n
  | 0 => by simp [pairOffDiagClippedSum, unifExpect_const]
  | n + 1 => by
      have hS_pos : 0 < hopScale σ_hid σ_out n 0 := by dsimp [hopScale]; positivity
      simp_rw [show ∀ ω : PairChainEnsemble (n + 1) m, Real.exp (s * lam * (m : ℝ) * pairOffDiagClippedSum σ_hid σ_out ω) =
          Real.exp (s * lam * (m : ℝ) * pairStepClippedInc σ_hid (hopScale σ_hid σ_out n 0) (pairSplitBottom ω).1
            (pairPullbackLeft σ_hid σ_out (pairSplitBottom ω).2 0) (pairPullbackRight σ_hid σ_out (pairSplitBottom ω).2 0)) *
          Real.exp (s * lam * (m : ℝ) * pairOffDiagClippedSum σ_hid σ_out (pairSplitBottom ω).2) from fun ω => by
        rw [pairOffDiagClippedSum_succ, mul_add, Real.exp_add]; rfl]
      exact ((unifExpect_equiv_prod_cond_mul_le pairSplitBottom (fun w b => Real.exp (s * lam * (m : ℝ) *
        pairStepClippedInc σ_hid (hopScale σ_hid σ_out n 0) w (pairPullbackLeft σ_hid σ_out b 0) (pairPullbackRight σ_hid σ_out b 0)))
        (fun b => Real.exp (s * lam * (m : ℝ) * pairOffDiagClippedSum σ_hid σ_out b)) (fun _ => (Real.exp_pos _).le)
        (fun b => pairStepClippedInc_signed_mgf_le hσ_hid hS_pos hlam0 hlam1 hs _ _)).trans
        (mul_le_mul_of_nonneg_left (pairOffDiagClippedSum_signed_mgf_le hσ_hid hσ_out hlam0 hlam1 hs) (by positivity))).trans_eq (pow_succ' _ n).symm
theorem pairOffDiagClippedSum_mgf_le {n m : ℕ} {σ_hid σ_out lam : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 16) :
    unifExpect (fun ω : PairChainEnsemble n m => Real.exp (lam * (m : ℝ) * pairOffDiagClippedSum σ_hid σ_out ω)) ≤ ((Real.exp (36 * lam ^ 2)) ^ m) ^ n := by
  simpa using pairOffDiagClippedSum_signed_mgf_le hσ_hid hσ_out hlam0 hlam1 (Or.inl rfl) (m := m) (n := n)
theorem pairChain_offdiag_clipped_tail_prob {n m L_tot r_task : ℕ} (hn : n ≤ L_tot) (hL : 1 ≤ L_tot)
    (hr : 1 ≤ r_task) {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) :
    unifProb (fun ω : PairChainEnsemble n m => 1 / (10 * (r_task : ℝ)) ≤ |pairOffDiagClippedSum σ_hid σ_out ω|) ≤
      2 * Real.exp (-((m : ℝ) / (14400 * (L_tot : ℝ) * (r_task : ℝ) ^ 2))) := by
  have hL_ge1 : (1 : ℝ) ≤ L_tot := Nat.one_le_cast.mpr hL; have hr_ge1 : (1 : ℝ) ≤ r_task := Nat.one_le_cast.mpr hr
  set lam : ℝ := 1 / (720 * (L_tot : ℝ) * (r_task : ℝ))
  have hlam0 : 0 ≤ lam := by dsimp [lam]; positivity
  have hlam1 : lam ≤ 1 / 16 := by dsimp [lam]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hone : ∀ s : ℝ, s = 1 ∨ s = -1 → unifProb (fun ω : PairChainEnsemble n m => 1 / (10 * (r_task : ℝ)) ≤
      s * pairOffDiagClippedSum σ_hid σ_out ω) ≤ Real.exp (-((m : ℝ) / (14400 * (L_tot : ℝ) * (r_task : ℝ) ^ 2))) := fun s hs => by
    refine (unifProb_chernoff_exp_le (fun ω => s * pairOffDiagClippedSum σ_hid σ_out ω) (mul_nonneg hlam0 (Nat.cast_nonneg m))).trans ?_
    have h1 := pairOffDiagClippedSum_signed_mgf_le (m := m) hσ_hid hσ_out hlam0 hlam1 hs (n := n)
    rw [show (fun ω : PairChainEnsemble n m => Real.exp (s * lam * (m : ℝ) * pairOffDiagClippedSum σ_hid σ_out ω)) =
      (fun ω => Real.exp (lam * (m : ℝ) * (s * pairOffDiagClippedSum σ_hid σ_out ω))) from funext fun _ => congrArg Real.exp (by ring)] at h1
    have h2 : ((Real.exp (36 * lam ^ 2)) ^ m) ^ n ≤ Real.exp ((L_tot : ℝ) * (m : ℝ) * (36 * lam ^ 2)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← mul_assoc]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg m)) (by positivity))
    refine (mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (le_of_eq (by dsimp [lam]; field_simp [(by linarith : (0 : ℝ) < L_tot).ne', (by linarith : (0 : ℝ) < r_task).ne']; ring))
  exact (unifProb_mono fun ω h => le_abs.mp h).trans ((unifProb_or_le _ _).trans ((add_le_add
    (by simpa only [one_mul] using hone 1 (Or.inl rfl)) (by simpa only [neg_one_mul] using hone (-1) (Or.inr rfl))).trans_eq (by ring)))
private lemma fin_sum_sub_telescope {n : ℕ} (f : Fin (n + 1) → ℝ) : f 0 - f (Fin.last n) = ∑ l : Fin n, (f l.castSucc - f l.succ) := by
  induction n with | zero => simp | succ n ih =>
    have h1 := ih (fun j => f j.succ); rw [Fin.succ_last] at h1; rw [Fin.sum_univ_succ, Fin.castSucc_zero]; simp_rw [Fin.castSucc_succ]; linarith
private lemma singlePullbackChain_last {m : ℕ} (σ_hid σ_out : ℝ) :
    ∀ {n : ℕ} (ω : SingleChainEnsemble n m), singlePullbackChain σ_hid σ_out ω (Fin.last n) = meanZeroProj (radRow σ_out ω.2)
  | 0, _ => rfl | _ + 1, ω => by rw [← Fin.succ_last, singlePullbackChain_succ]; exact singlePullbackChain_last σ_hid σ_out _
private lemma singlePullbackChain_castSucc {m : ℕ} (σ_hid σ_out : ℝ) :
    ∀ {n : ℕ} (ω : SingleChainEnsemble n m) (l : Fin n), singlePullbackChain σ_hid σ_out ω l.castSucc =
      meanZeroProj ((radMatrix m m σ_hid (ω.1 l))ᵀ *ᵥ singlePullbackChain σ_hid σ_out ω l.succ)
  | 0, _, l => Fin.elim0 l
  | _ + 1, ω, l => Fin.cases rfl (fun j => by rw [Fin.castSucc_succ, singlePullbackChain_succ, singlePullbackChain_succ]; exact singlePullbackChain_castSucc σ_hid σ_out _ j) l
private abbrev colTau (m L_tot r_task : ℕ) (σ_hid S : ℝ) : ℝ := Real.sqrt ((m : ℝ) * σ_hid ^ 2 * S / (50 * (L_tot : ℝ) * (r_task : ℝ)))
private abbrev singleStepGood (m L_tot r_task : ℕ) (σ_hid σ_out : ℝ) (n : ℕ) (ω : SingleChainEnsemble n m) (l : Fin n) : Prop :=
  vecNormSq (singlePullbackChain σ_hid σ_out ω l.succ) ≤ 2 * hopScale σ_hid σ_out n l.succ.val ∧
  |∑ j : Fin m, ((radMatrix m m σ_hid (ω.1 l))ᵀ *ᵥ singlePullbackChain σ_hid σ_out ω l.succ) j| ≤ colTau m L_tot r_task σ_hid (hopScale σ_hid σ_out n l.succ.val)
private lemma radMatrix_colSum_clipped_prob {m L_tot r_task : ℕ} (hm : 0 < m) (hL : 1 ≤ L_tot) (hr : 1 ≤ r_task)
    {σ_hid S : ℝ} (hσ : 0 < σ_hid) (hS : 0 < S) {v : Fin m → ℝ} (hv : vecNormSq v ≤ 2 * S) :
    unifProb (fun w : Fin m → RadVec m => colTau m L_tot r_task σ_hid S ≤ |∑ j : Fin m, ((radMatrix m m σ_hid w)ᵀ *ᵥ v) j|) ≤
      2 * Real.exp (-((m : ℝ) / (14400 * (L_tot : ℝ) * (r_task : ℝ) ^ 2))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hL_ge1 : (1 : ℝ) ≤ L_tot := Nat.one_le_cast.mpr hL; have hr_ge1 : (1 : ℝ) ≤ r_task := Nat.one_le_cast.mpr hr
  simp_rw [show ∀ w : Fin m → RadVec m, ∑ j : Fin m, ((radMatrix m m σ_hid w)ᵀ *ᵥ v) j = v ⬝ᵥ (radMatrix m m σ_hid w *ᵥ fun _ => 1) from fun w => by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, mul_one, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _]
  refine (radMatrix_bilinear_tail_le hm hσ (by positivity : 0 < 2 * (m : ℝ) * S) (Real.sqrt_nonneg _) v (fun _ => 1)
    (by simpa [vecNormSq] using (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg m)).trans_eq (by ring))).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) zero_le_two
  rw [show (m : ℝ) * (colTau m L_tot r_task σ_hid S) ^ 2 / (2 * σ_hid ^ 2 * (2 * (m : ℝ) * S)) = (m : ℝ) / (200 * (L_tot : ℝ) * (r_task : ℝ)) by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hm_pos.ne', hσ.ne', hS.ne', hL_ge1, hr_ge1]; ring]
  exact div_le_div_of_nonneg_left hm_pos.le (by positivity) (by nlinarith [show (r_task : ℝ) ≤ (r_task : ℝ) ^ 2 by nlinarith, show 0 ≤ (L_tot : ℝ) * (r_task : ℝ) by positivity])
private lemma singleChain_norm_colSum_prob {m L_tot r_task : ℕ} (hm : 0 < m) (hL : 1 ≤ L_tot) (hr : 1 ≤ r_task)
    {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) :
    ∀ {n : ℕ} (_hn : n ≤ L_tot), unifProb (fun ω : SingleChainEnsemble n m => ¬ ∀ l : Fin n, singleStepGood m L_tot r_task σ_hid σ_out n ω l) ≤
      3 * (n : ℝ) * Real.exp (-((m : ℝ) / (14400 * (L_tot : ℝ) * (r_task : ℝ) ^ 2)))
  | 0, _ => by rw [unifProb_eq_zero_of_false fun ω h => h fun l => Fin.elim0 l]; simp
  | n + 1, hn => by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hr_ge1 : (1 : ℝ) ≤ r_task := Nat.one_le_cast.mpr hr
      have hS_pos : 0 < hopScale σ_hid σ_out n 0 := by dsimp [hopScale]; positivity
      let E_max := Real.exp (-((m : ℝ) / (14400 * (L_tot : ℝ) * (r_task : ℝ) ^ 2)))
      have hcov : ∀ ω : SingleChainEnsemble (n + 1) m, (¬ ∀ l : Fin (n + 1), singleStepGood m L_tot r_task σ_hid σ_out (n + 1) ω l) →
          (2 * hopScale σ_hid σ_out n 0 < vecNormSq (singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 0)) ∨
          (vecNormSq (singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 0) ≤ 2 * hopScale σ_hid σ_out n 0 ∧
            colTau m L_tot r_task σ_hid (hopScale σ_hid σ_out n 0) <
              |∑ j : Fin m, ((radMatrix m m σ_hid (singleSplitBottom ω).1)ᵀ *ᵥ singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 0) j|) ∨
          (¬ ∀ j : Fin n, singleStepGood m L_tot r_task σ_hid σ_out n (singleSplitBottom ω).2 j) := by
        intro ω hnot; by_contra! h; obtain ⟨hN, hS, hT⟩ := h; apply hnot; refine Fin.cases ?_ ?_
        · have hS0 : hopScale σ_hid σ_out (n + 1) (0 : Fin (n + 1)).succ.val = hopScale σ_hid σ_out n 0 := by simp [hopScale]
          dsimp only [singleStepGood]; rw [singlePullbackChain_succ, hS0]; exact ⟨hN, hS hN⟩
        · intro j; have hSj : hopScale σ_hid σ_out (n + 1) j.succ.succ.val = hopScale σ_hid σ_out n j.succ.val := by simp [hopScale, Nat.succ_sub_succ]
          dsimp only [singleStepGood]; rw [singlePullbackChain_succ, hSj]; exact hT j
      have hn' : n ≤ L_tot := Nat.le_of_succ_le hn
      have hpN := (unifProb_equiv_snd_eq singleSplitBottom (fun b => 2 * hopScale σ_hid σ_out n 0 < vecNormSq (singlePullbackChain σ_hid σ_out b 0))).trans_le
        ((unifProb_mono fun b hb => by dsimp [hopScale] at hb; nlinarith [show 0 < σ_hid ^ (2 * n) * σ_out ^ 2 by positivity]).trans
          ((singleChain_normSq_upper_prob hm hn' hL hσ_hid hσ_out).trans (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left hm_pos.le
            (by positivity) (show (108 : ℝ) * L_tot ≤ 14400 * L_tot * r_task ^ 2 by nlinarith [show (1 : ℝ) ≤ r_task ^ 2 by nlinarith, show 0 ≤ (L_tot : ℝ) by positivity]))))))
      have hpS := (unifProb_mono fun (ω : SingleChainEnsemble (n + 1) m)
          (h : vecNormSq (singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 0) ≤ 2 * hopScale σ_hid σ_out n 0 ∧ colTau m L_tot r_task σ_hid
            (hopScale σ_hid σ_out n 0) < |∑ j : Fin m, ((radMatrix m m σ_hid (singleSplitBottom ω).1)ᵀ *ᵥ singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 0) j|) =>
          ⟨h.1, h.2.le⟩).trans (unifProb_equiv_prod_cond_le singleSplitBottom (fun b => vecNormSq (singlePullbackChain σ_hid σ_out b 0) ≤
            2 * hopScale σ_hid σ_out n 0) (fun w b => colTau m L_tot r_task σ_hid (hopScale σ_hid σ_out n 0) ≤
              |∑ j : Fin m, ((radMatrix m m σ_hid w)ᵀ *ᵥ singlePullbackChain σ_hid σ_out b 0) j|) (by positivity) fun _ hb => radMatrix_colSum_clipped_prob hm hL hr hσ_hid hS_pos hb)
      have hpT := (unifProb_equiv_snd_eq singleSplitBottom
          (fun b => ¬ ∀ j : Fin n, singleStepGood m L_tot r_task σ_hid σ_out n b j)).trans_le
        (singleChain_norm_colSum_prob hm hL hr hσ_hid hσ_out hn')
      calc unifProb _ ≤ unifProb _ := unifProb_mono hcov
        _ ≤ _ := (unifProb_or_le _ _).trans (add_le_add le_rfl (unifProb_or_le _ _))
        _ ≤ E_max + (2 * E_max + 3 * (n : ℝ) * E_max) := add_le_add hpN (add_le_add hpS hpT)
        _ = 3 * ((n + 1 : ℕ) : ℝ) * Real.exp (-((m : ℝ) / (14400 * (L_tot : ℝ) * (r_task : ℝ) ^ 2))) := by dsimp [E_max]; push_cast; ring
private lemma pairChain_offdiag_zero_det {n m L_tot r_task : ℕ} (hm : 0 < m) (hn : n ≤ L_tot) (hL : 1 ≤ L_tot) (hr : 1 ≤ r_task)
    {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) (ω : PairChainEnsemble n m)
    (hC : |pairOffDiagClippedSum σ_hid σ_out ω| ≤ 1 / (10 * (r_task : ℝ)))
    (hSL : ∀ l : Fin n, singleStepGood m L_tot r_task σ_hid σ_out n (ω.1, ω.2.1) l)
    (hSR : ∀ l : Fin n, singleStepGood m L_tot r_task σ_hid σ_out n (ω.1, ω.2.2) l)
    (hOD : |radRow σ_out ω.2.1 ⬝ᵥ radRow σ_out ω.2.2| ≤ σ_out ^ 2 / (30 * (r_task : ℝ)))
    (hOL : |∑ i : Fin m, radRow σ_out ω.2.1 i| ≤ (1 / (50 * (r_task : ℝ))) * σ_out * Real.sqrt m)
    (hOR : |∑ i : Fin m, radRow σ_out ω.2.2 i| ≤ (1 / (50 * (r_task : ℝ))) * σ_out * Real.sqrt m) :
    |pairPullbackLeft σ_hid σ_out ω 0 ⬝ᵥ pairPullbackRight σ_hid σ_out ω 0| ≤ (1 / (6 * (r_task : ℝ))) * hopScale σ_hid σ_out n 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hL_pos : (0 : ℝ) < L_tot := Nat.cast_pos.mpr hL; have hr_ge1 : (1 : ℝ) ≤ r_task := Nat.one_le_cast.mpr hr
  let D : Fin (n + 1) → ℝ := fun k => (pairPullbackLeft σ_hid σ_out ω k ⬝ᵥ pairPullbackRight σ_hid σ_out ω k) / hopScale σ_hid σ_out n k.val
  let inc : Fin n → ℝ := fun l => pairStepClippedInc σ_hid (hopScale σ_hid σ_out n l.succ.val) (ω.1 l)
    (pairPullbackLeft σ_hid σ_out ω l.succ) (pairPullbackRight σ_hid σ_out ω l.succ)
  have hDn : |D (Fin.last n)| ≤ 1 / (30 * (r_task : ℝ)) + 1 / (2500 * (r_task : ℝ)) := by
    dsimp [D, pairPullbackLeft, pairPullbackRight, hopScale]
    rw [Nat.sub_self, pow_zero, one_mul, singlePullbackChain_last, singlePullbackChain_last, meanZeroProj_dot_meanZeroProj_eq, abs_div, abs_of_pos (sq_pos_of_pos hσ_out)]
    have hprod : |(∑ i : Fin m, radRow σ_out ω.2.1 i) * (∑ j : Fin m, radRow σ_out ω.2.2 j) / (m : ℝ)| ≤ σ_out ^ 2 / (2500 * (r_task : ℝ)) := by
      rw [abs_div, abs_mul, abs_of_pos hm_pos]
      refine (div_le_div_of_nonneg_right (mul_le_mul hOL hOR (abs_nonneg _) (by positivity)) hm_pos.le).trans ?_
      rw [show (1 / (50 * (r_task : ℝ)) * σ_out * Real.sqrt m) * (1 / (50 * (r_task : ℝ)) * σ_out * Real.sqrt m) / m = σ_out ^ 2 / (2500 * (r_task : ℝ) ^ 2) by
        rw [mul_assoc, mul_left_comm (Real.sqrt m), ← sq, Real.sq_sqrt hm_pos.le]; field_simp [hm_pos.ne']; ring]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hOD hprod)) (sq_nonneg _)).trans_eq (by field_simp [hσ_out.ne'])
  have hstep : ∀ l : Fin n, |D l.castSucc - D l.succ - inc l| ≤ 1 / (50 * (L_tot : ℝ) * (r_task : ℝ)) := fun l => by
    have hLg := hSL l; have hRg := hSR l
    have hS_pos : 0 < hopScale σ_hid σ_out n (l.val + 1) := by dsimp [hopScale]; positivity
    have hSc_eq : hopScale σ_hid σ_out n l.val = σ_hid ^ 2 * hopScale σ_hid σ_out n (l.val + 1) := by
      dsimp [hopScale]; rw [show 2 * (n - l.val) = 2 + 2 * (n - (l.val + 1)) by omega, pow_add]; ring
    have hdot_eq : D l.castSucc - D l.succ - inc l = -((∑ i : Fin m, ((radMatrix m m σ_hid (ω.1 l))ᵀ *ᵥ pairPullbackLeft σ_hid σ_out ω l.succ) i) *
        (∑ j : Fin m, ((radMatrix m m σ_hid (ω.1 l))ᵀ *ᵥ pairPullbackRight σ_hid σ_out ω l.succ) j) / (m : ℝ)) / (σ_hid ^ 2 * hopScale σ_hid σ_out n (l.val + 1)) := by
      dsimp [D, inc, pairStepClippedInc]; split_ifs with hg
      · rw [hSc_eq]; dsimp [pairPullbackLeft, pairPullbackRight]
        rw [singlePullbackChain_castSucc, singlePullbackChain_castSucc, meanZeroProj_dot_meanZeroProj_eq]; field_simp [hσ_hid.ne', hS_pos.ne']; ring
      · exact absurd ⟨hLg.1, hRg.1⟩ hg
    rw [hdot_eq, abs_div, abs_neg, abs_div, abs_mul, abs_of_pos hm_pos, abs_of_pos (mul_pos (sq_pos_of_pos hσ_hid) hS_pos)]
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul hLg.2 hRg.2 (abs_nonneg _) (by positivity)) hm_pos.le) (by positivity)).trans_eq ?_
    rw [Fin.val_succ, ← sq, Real.sq_sqrt (by positivity)]; field_simp [hm_pos.ne', hσ_hid.ne', hS_pos.ne']
  have hsum_step : ∑ l : Fin n, |D l.castSucc - D l.succ - inc l| ≤ 1 / (50 * (r_task : ℝ)) :=
    (Finset.sum_le_sum fun l _ => hstep l).trans (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [show (n : ℝ) ≤ L_tot by exact_mod_cast hn])
  have hD0 : |D 0| ≤ 1 / (6 * (r_task : ℝ)) := by
    have htri : |D 0| ≤ |pairOffDiagClippedSum σ_hid σ_out ω| + ∑ l : Fin n, |D l.castSucc - D l.succ - inc l| + |D (Fin.last n)| := by
      rw [show D 0 = pairOffDiagClippedSum σ_hid σ_out ω + ∑ l : Fin n, (D l.castSucc - D l.succ - inc l) + D (Fin.last n) from by
        change D 0 = (∑ l : Fin n, inc l) + ∑ l : Fin n, (D l.castSucc - D l.succ - inc l) + D (Fin.last n)
        rw [Finset.sum_sub_distrib (f := fun l => D l.castSucc - D l.succ) (g := inc), ← fin_sum_sub_telescope D]; ring]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))) le_rfl)
    have hnum : 1 / (10 * (r_task : ℝ)) + 1 / (50 * (r_task : ℝ)) + (1 / (30 * (r_task : ℝ)) + 1 / (2500 * (r_task : ℝ))) ≤ 1 / (6 * (r_task : ℝ)) := by
      rw [show 1 / (10 * (r_task : ℝ)) + 1 / (50 * (r_task : ℝ)) + (1 / (30 * (r_task : ℝ)) + 1 / (2500 * (r_task : ℝ))) =
        (1153 / 7500 : ℝ) / (r_task : ℝ) by field_simp; ring, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hS0 : 0 < hopScale σ_hid σ_out n 0 := mul_pos (pow_pos hσ_hid _) (pow_pos hσ_out _); dsimp [D] at hD0; rwa [abs_div, abs_of_pos hS0, div_le_iff₀ hS0] at hD0
private def pairToSingle {n m : ℕ} (right : Bool) : PairChainEnsemble n m ≃ SingleChainEnsemble n m × RadVec m :=
  ⟨fun ω => if right then ((ω.1, ω.2.2), ω.2.1) else ((ω.1, ω.2.1), ω.2.2),
   fun p => if right then (p.1.1, (p.2, p.1.2)) else (p.1.1, (p.1.2, p.2)), fun _ => by cases right <;> rfl, fun _ => by cases right <;> rfl⟩
private def pairToOut {n m : ℕ} (right : Bool) : PairChainEnsemble n m ≃ RadVec m × ((Fin n → Fin m → RadVec m) × RadVec m) :=
  ⟨fun ω => if right then (ω.2.2, (ω.1, ω.2.1)) else (ω.2.1, (ω.1, ω.2.2)),
   fun p => if right then (p.2.1, (p.2.2, p.1)) else (p.2.1, (p.1, p.2.2)), fun _ => by cases right <;> rfl, fun _ => by cases right <;> rfl⟩
private lemma pairChain_offdiag_zero_prob {n m L_tot r_task : ℕ} (hm : 0 < m) (hn : n ≤ L_tot) (hL : 1 ≤ L_tot)
    (hr : 1 ≤ r_task) {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) :
    unifProb (fun ω : PairChainEnsemble n m => ¬ (|pairPullbackLeft σ_hid σ_out ω 0 ⬝ᵥ pairPullbackRight σ_hid σ_out ω 0| ≤
      (1 / (6 * (r_task : ℝ))) * σ_hid ^ (2 * n) * σ_out ^ 2)) ≤ (6 * (L_tot : ℝ) + 8) * Real.exp (-((m : ℝ) / (14400 * (L_tot : ℝ) * (r_task : ℝ) ^ 2))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let E_max := Real.exp (-((m : ℝ) / (14400 * (L_tot : ℝ) * (r_task : ℝ) ^ 2)))
  have hcov : ∀ ω : PairChainEnsemble n m, (¬ (|pairPullbackLeft σ_hid σ_out ω 0 ⬝ᵥ pairPullbackRight σ_hid σ_out ω 0| ≤
      (1 / (6 * (r_task : ℝ))) * σ_hid ^ (2 * n) * σ_out ^ 2)) →
      (1 / (10 * (r_task : ℝ)) ≤ |pairOffDiagClippedSum σ_hid σ_out ω|) ∨ (¬ ∀ l : Fin n, singleStepGood m L_tot r_task σ_hid σ_out n (ω.1, ω.2.1) l) ∨
      (¬ ∀ l : Fin n, singleStepGood m L_tot r_task σ_hid σ_out n (ω.1, ω.2.2) l) ∨ (σ_out ^ 2 / (30 * (r_task : ℝ)) ≤ |radRow σ_out ω.2.1 ⬝ᵥ radRow σ_out ω.2.2|) ∨
      ((1 / (50 * (r_task : ℝ))) * σ_out * Real.sqrt m ≤ |∑ i : Fin m, radRow σ_out ω.2.1 i|) ∨ ((1 / (50 * (r_task : ℝ))) * σ_out * Real.sqrt m ≤ |∑ i : Fin m, radRow σ_out ω.2.2 i|) := by
    intro ω hnot; by_contra! h; obtain ⟨hC, hSL, hSR, hOD, hOL, hOR⟩ := h
    have hz := pairChain_offdiag_zero_det hm hn hL hr hσ_hid hσ_out ω hC.le hSL hSR hOD.le hOL.le hOR.le
    dsimp [hopScale] at hz; exact hnot (by simpa [mul_assoc] using hz)
  have hexp_mon : ∀ {d : ℝ}, 0 < d → d ≤ 14400 * (L_tot : ℝ) * (r_task : ℝ) ^ 2 → Real.exp (-((m : ℝ) / d)) ≤ E_max :=
    fun hd0 hd => Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left hm_pos.le hd0 hd))
  have hpClip := pairChain_offdiag_clipped_tail_prob (m := m) hn hL hr hσ_hid hσ_out
  have hpS : ∀ b : Bool, unifProb (fun ω : PairChainEnsemble n m => ¬ ∀ l : Fin n, singleStepGood m L_tot r_task σ_hid σ_out n ((pairToSingle b ω).1) l) ≤
      3 * (L_tot : ℝ) * E_max := fun b =>
    (unifProb_equiv_fst_eq (pairToSingle b) (fun ω' => ¬ ∀ l : Fin n, singleStepGood m L_tot r_task σ_hid σ_out n ω' l)).trans_le
      ((singleChain_norm_colSum_prob hm hL hr hσ_hid hσ_out hn).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by norm_num)) (Real.exp_pos _).le))
  have hpOD : unifProb (fun ω : PairChainEnsemble n m => σ_out ^ 2 / (30 * (r_task : ℝ)) ≤ |radRow σ_out ω.2.1 ⬝ᵥ radRow σ_out ω.2.2|) ≤ 2 * E_max :=
    (unifProb_mono fun ω h => ⟨trivial, h⟩).trans (unifProb_equiv_prod_cond_le (pairToOut false) (fun _ => True)
      (fun r p => σ_out ^ 2 / (30 * (r_task : ℝ)) ≤ |radRow σ_out r ⬝ᵥ radRow σ_out p.2|) (by positivity) fun p _ =>
        (radRow_dot_tail_le hm hσ_out (sq_pos_of_pos hσ_out) (by positivity) (radRow σ_out p.2) (radRow_normSq hm σ_out p.2).le).trans (mul_le_mul_of_nonneg_left (by
          rw [show (m : ℝ) * (σ_out ^ 2 / (30 * (r_task : ℝ))) ^ 2 / (2 * σ_out ^ 2 * σ_out ^ 2) = (m : ℝ) / (1800 * (r_task : ℝ) ^ 2) by field_simp [hσ_out.ne']; ring]
          exact hexp_mon (d := 1800 * (r_task : ℝ) ^ 2) (by positivity) (by nlinarith [show (1 : ℝ) ≤ L_tot by exact_mod_cast hL, sq_nonneg (r_task : ℝ)])) zero_le_two))
  have hpOut : ∀ b : Bool, unifProb (fun ω : PairChainEnsemble n m =>
      (1 / (50 * (r_task : ℝ))) * σ_out * Real.sqrt m ≤ |∑ i : Fin m, radRow σ_out (pairToOut b ω).1 i|) ≤ 2 * E_max := fun b =>
    (unifProb_equiv_fst_eq (pairToOut b) (fun r => (1 / (50 * (r_task : ℝ))) * σ_out * Real.sqrt m ≤ |∑ i : Fin m, radRow σ_out r i|)).trans_le
      ((radRow_sum_tail_le hm hσ_out (by positivity)).trans (mul_le_mul_of_nonneg_left (by
        rw [show ((1 / (50 * (r_task : ℝ))) * σ_out * Real.sqrt m) ^ 2 / (2 * σ_out ^ 2) = (m : ℝ) / (5000 * (r_task : ℝ) ^ 2) by
          rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; field_simp [hσ_out.ne']; ring]
        exact hexp_mon (d := 5000 * (r_task : ℝ) ^ 2) (by positivity) (by nlinarith [show (1 : ℝ) ≤ L_tot by exact_mod_cast hL, sq_nonneg (r_task : ℝ)])) zero_le_two))
  exact (unifProb_mono hcov).trans ((unifProb_or6_le _ _ _ _ _ _).trans
    ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hpClip (hpS false)) (hpS true)) hpOD) (hpOut false)) (hpOut true)).trans_eq (by ring)))
private abbrev badOffDiagHop (m : ℕ) (σ_hid σ_out : ℝ) (r_task : ℕ) {n : ℕ} (ℓ : Fin (n + 1)) (ω : PairChainEnsemble n m) : Prop :=
  ¬ (|pairPullbackLeft σ_hid σ_out ω ℓ ⬝ᵥ pairPullbackRight σ_hid σ_out ω ℓ| ≤ (1 / (6 * (r_task : ℝ))) * σ_hid ^ (2 * (n - ℓ.val)) * σ_out ^ 2)
private lemma pairChain_offdiag_hop_prob {m L_tot r_task : ℕ} (hm : 0 < m) (hL : 1 ≤ L_tot) (hr : 1 ≤ r_task)
    {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) :
    ∀ {n : ℕ} (_hn : n ≤ L_tot) (ℓ : Fin (n + 1)), unifProb (badOffDiagHop m σ_hid σ_out r_task ℓ) ≤
      (6 * (L_tot : ℝ) + 8) * Real.exp (-((m : ℝ) / (14400 * (L_tot : ℝ) * (r_task : ℝ) ^ 2)))
  | 0, hn, ℓ => by fin_cases ℓ; exact pairChain_offdiag_zero_prob hm hn hL hr hσ_hid hσ_out
  | n + 1, hn, ℓ => Fin.cases (pairChain_offdiag_zero_prob hm hn hL hr hσ_hid hσ_out) (fun j => by
      rw [show badOffDiagHop m σ_hid σ_out r_task j.succ = (fun ω => badOffDiagHop m σ_hid σ_out r_task j (pairSplitBottom ω).2) by
        ext ω; simp [badOffDiagHop, Fin.val_succ, pairPullbackLeft_succ, pairPullbackRight_succ],
        unifProb_equiv_snd_eq pairSplitBottom (badOffDiagHop m σ_hid σ_out r_task j)]
      exact pairChain_offdiag_hop_prob hm hL hr hσ_hid hσ_out (Nat.le_of_succ_le hn) j) ℓ
theorem pairChain_offdiag_all_hops_prob {n m L_tot r_task : ℕ} (hm : 0 < m) (hn : n ≤ L_tot) (hL : 1 ≤ L_tot)
    (hr : 1 ≤ r_task) {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) :
    unifProb (fun ω : PairChainEnsemble n m => ¬ ∀ ℓ : Fin (n + 1), |pairPullbackLeft σ_hid σ_out ω ℓ ⬝ᵥ pairPullbackRight σ_hid σ_out ω ℓ| ≤
      (1 / (6 * (r_task : ℝ))) * σ_hid ^ (2 * (n - ℓ.val)) * σ_out ^ 2) ≤
      ((n : ℝ) + 1) * (6 * (L_tot : ℝ) + 8) * Real.exp (-((m : ℝ) / (14400 * (L_tot : ℝ) * (r_task : ℝ) ^ 2))) :=
  (unifProb_mono fun _ h => not_forall.mp h).trans ((unifProb_exists_fin_le _).trans
    ((Finset.sum_le_sum fun ℓ _ => pairChain_offdiag_hop_prob hm hL hr hσ_hid hσ_out hn ℓ).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])))

/-- `r_task ≤ 1` split for off-diagonal multi-hop Gram concentration: distinct pairs `a ≠ b` on
`Fin r_task` are vacuous when `r_task ≤ 1`, dropping the `14400` Hoeffding penalty to `0`, while
preserving the `2 ≤ r_task` bound unchanged. -/
theorem pairChain_offdiag_all_hops_prob_split {n m L_tot r_task : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (hn : n ≤ L_tot) (hL : 1 ≤ L_tot)
    {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    (a b : Fin r_task) (proj : a ≠ b → Ω → PairChainEnsemble n m)
    (hproj : ∀ hab : a ≠ b,
      unifProb (fun ω : Ω => ¬ ∀ ℓ : Fin (n + 1),
        |pairPullbackLeft σ_hid σ_out (proj hab ω) ℓ ⬝ᵥ
          pairPullbackRight σ_hid σ_out (proj hab ω) ℓ| ≤
          (1 / (6 * (r_task : ℝ))) * σ_hid ^ (2 * (n - ℓ.val)) * σ_out ^ 2) ≤
      unifProb (fun c : PairChainEnsemble n m => ¬ ∀ ℓ : Fin (n + 1),
        |pairPullbackLeft σ_hid σ_out c ℓ ⬝ᵥ pairPullbackRight σ_hid σ_out c ℓ| ≤
          (1 / (6 * (r_task : ℝ))) * σ_hid ^ (2 * (n - ℓ.val)) * σ_out ^ 2)) :
    unifProb (fun ω : Ω => ∃ hab : a ≠ b, ¬ ∀ ℓ : Fin (n + 1),
      |pairPullbackLeft σ_hid σ_out (proj hab ω) ℓ ⬝ᵥ
        pairPullbackRight σ_hid σ_out (proj hab ω) ℓ| ≤
        (1 / (6 * (r_task : ℝ))) * σ_hid ^ (2 * (n - ℓ.val)) * σ_out ^ 2) ≤
      if r_task ≤ 1 then 0
      else ((n : ℝ) + 1) * (6 * (L_tot : ℝ) + 8) *
        Real.exp (-((m : ℝ) / (14400 * (L_tot : ℝ) * (r_task : ℝ) ^ 2))) := by
  by_cases hr1 : r_task ≤ 1
  · simp only [hr1, ↓reduceIte]
    exact le_of_eq (unifProb_eq_zero_of_false fun _ ⟨hab, _⟩ => by
      have ha := a.isLt
      have hb := b.isLt
      exact hab (Fin.ext (by omega)))
  · simp only [hr1, ↓reduceIte]
    by_cases hab : a = b
    · rw [unifProb_eq_zero_of_false fun _ ⟨h, _⟩ => h hab]
      positivity
    · exact (unifProb_mono fun _ ⟨_, h⟩ => h).trans
        ((hproj hab).trans
          (pairChain_offdiag_all_hops_prob hm hn hL (by omega : 1 ≤ r_task) hσ_hid hσ_out))
end
end Paper.Library.CoherentFitting.RandomEnsemble.MultihopGramMGF