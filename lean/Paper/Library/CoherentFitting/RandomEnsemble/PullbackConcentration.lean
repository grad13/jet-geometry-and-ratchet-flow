module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.PullbackTails
public import Paper.Library.CoherentFitting.RandomEnsemble.SubsetEnergyTails
public import Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
public import Paper.Library.CoherentFitting.RandomEnsemble.SquareOperatorNorm
public import Paper.Library.CoherentFitting.RandomEnsemble.SharpOpNormFour

/-!
# `Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration` — `$t = 0$` Pullback Concentration

Pure-Mathlib (`v4.35.0`), limit-free `$t = 0$` concentration on `BareRandomEnsemble 0 m d r_task`:
1. `L = 2` matrices (`simW1`, `simW2`, `simW3`), pullback columns & Grams (`pullbackCol`,
   `centeredPullbackCol`, `pullbackGram`, `centeredPullbackGram`), deterministic `simW1_mulVec_normSq_le`.
2. Critical width `simCriticalWidth` and `simGoodEvent_prob` / `simGoodEvent_prob_of_criticalWidth`.
3. Gram coercivity, `.IsHermitian`, `.PosDef`, `.det` floors, `W₃` sign/bounds & 1-hop self-echo pairing.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg
  sq_vecNorm vecNorm_smul vecNorm_add_le vecNorm_sub_le)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
open Paper.Library.CoherentFitting.RandomEnsemble.SquareOperatorNorm
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (BareRandomEnsemble)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — `L = 2` Pullback Matrices, Deterministic `W₁` Norm Bound & `simGoodEvent` -/

def simW1 {m d r_task : ℕ} (σ_1 : ℝ) (ω : BareRandomEnsemble 0 m d r_task) :
    Matrix (Fin m) (Fin d) ℝ := radMatrix m d σ_1 ω.1

def simW2 {m d r_task : ℕ} (σ_hid : ℝ) (ω : BareRandomEnsemble 0 m d r_task) :
    Matrix (Fin m) (Fin m) ℝ := radMatrix m m σ_hid (ω.2.1 0)

def simW3 {m d r_task : ℕ} (σ_out : ℝ) (ω : BareRandomEnsemble 0 m d r_task) :
    Matrix (Fin r_task) (Fin m) ℝ := radMatrix r_task m σ_out ω.2.2

def pullbackCol {m d r_task : ℕ} (σ_hid σ_out : ℝ) (ω : BareRandomEnsemble 0 m d r_task)
    (a : Fin r_task) : Fin m → ℝ := (simW2 σ_hid ω)ᵀ *ᵥ (simW3 σ_out ω a)

def centeredPullbackCol {m d r_task : ℕ} (σ_hid σ_out : ℝ) (ω : BareRandomEnsemble 0 m d r_task)
    (a : Fin r_task) : Fin m → ℝ :=
  meanZeroProj ((simW2 σ_hid ω)ᵀ *ᵥ meanZeroProj (simW3 σ_out ω a))

def pullbackGram {m d r_task : ℕ} (σ_hid σ_out : ℝ) (ω : BareRandomEnsemble 0 m d r_task) :
    Matrix (Fin r_task) (Fin r_task) ℝ :=
  Matrix.of fun a b => pullbackCol σ_hid σ_out ω a ⬝ᵥ pullbackCol σ_hid σ_out ω b

def centeredPullbackGram {m d r_task : ℕ} (σ_hid σ_out : ℝ) (ω : BareRandomEnsemble 0 m d r_task) :
    Matrix (Fin r_task) (Fin r_task) ℝ :=
  Matrix.of fun a b => centeredPullbackCol σ_hid σ_out ω a ⬝ᵥ centeredPullbackCol σ_hid σ_out ω b

def rawCenteredPullbackGram {m d r_task : ℕ} (σ_hid σ_out : ℝ) (ω : BareRandomEnsemble 0 m d r_task) :
    Matrix (Fin r_task) (Fin r_task) ℝ :=
  Matrix.of fun a b => meanZeroProj (pullbackCol σ_hid σ_out ω a) ⬝ᵥ
    meanZeroProj (pullbackCol σ_hid σ_out ω b)

/-- Deterministic norm-squared bound `vecNormSq (W₁ *ᵥ μ_a) ≤ m σ_1² R_mu²` for every `ω`. -/
theorem simW1_mulVec_normSq_le {m d r_task : ℕ} (hd : 0 < d) (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 : ℝ} (hR_mu : 0 ≤ R_mu) (hσ_1 : 0 ≤ σ_1)
    (hμ : ∀ a : Fin r_task, vecNormSq (μ a) ≤ R_mu ^ 2)
    (ω : BareRandomEnsemble 0 m d r_task) (a : Fin r_task) :
    vecNormSq (simW1 σ_1 ω *ᵥ μ a) ≤ (m : ℝ) * σ_1 ^ 2 * R_mu ^ 2 := by
  have hμn : vecNorm (μ a) ≤ R_mu := (Real.sqrt_le_sqrt (hμ a)).trans_eq (Real.sqrt_sq hR_mu)
  unfold vecNormSq
  refine (Finset.sum_le_sum fun i _ => show (simW1 σ_1 ω *ᵥ μ a) i ^ 2 ≤ (σ_1 * R_mu) ^ 2 by
    have hrn : vecNorm (simW1 σ_1 ω i) = σ_1 := by
      change Real.sqrt (vecNormSq (radRow σ_1 (ω.1 i))) = _; rw [radRow_normSq hd, Real.sqrt_sq hσ_1]
    have hentry : |(simW1 σ_1 ω *ᵥ μ a) i| ≤ σ_1 * R_mu := (abs_dot_le_vecNorm_mul
      (simW1 σ_1 ω i) (μ a)).trans (by rw [hrn]; exact mul_le_mul_of_nonneg_left hμn hσ_1)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hentry 2).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

/-- Task-independent `(W₂, W₃)` good random-init event at `t = 0`. -/
def simMatrixGoodEvent {m d r_task : ℕ} (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble 0 m d r_task) : Prop :=
  isOpNormLeFour σ_hid (simW2 σ_hid ω) ∧ (∀ a : Fin r_task, |∑ i : Fin m, simW3 σ_out ω a i| ≤
    (1 / (96 * (r_task : ℝ))) * σ_out * Real.sqrt (m : ℝ)) ∧
  (∀ a b : Fin r_task, a ≠ b → |simW3 σ_out ω a ⬝ᵥ simW3 σ_out ω b| ≤
    σ_out ^ 2 / (6 * (r_task : ℝ))) ∧
  (∀ a : Fin r_task, (1 / 2 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 ≤ pullbackGram σ_hid σ_out ω a a) ∧
  (∀ a b : Fin r_task, a ≠ b → |pullbackGram σ_hid σ_out ω a b| ≤
    σ_hid ^ 2 * σ_out ^ 2 / (6 * (r_task : ℝ))) ∧
  (∀ a : Fin r_task, |∑ j : Fin m, pullbackCol σ_hid σ_out ω a j| ≤
    (1 / (24 * (r_task : ℝ))) * σ_hid * σ_out * Real.sqrt (m : ℝ)) ∧
  (∀ a : Fin r_task, |pullbackCol σ_hid σ_out ω a ⬝ᵥ ((simW2 σ_hid ω)ᵀ *ᵥ (fun _ => 1))| ≤
    5 * σ_hid ^ 2 * σ_out * Real.sqrt (m : ℝ))

/-- Combined `$t = 0$` good event on `BareRandomEnsemble 0 m d r_task`. -/
def simGoodEvent {m d r_task : ℕ} (μ : Fin r_task → Fin d → ℝ) (R_mu σ_1 σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble 0 m d r_task) : Prop :=
  simMatrixGoodEvent σ_hid σ_out ω ∧
  (∀ a : Fin r_task, vecNormSq (simW1 σ_1 ω *ᵥ μ a) ≤ (m : ℝ) * σ_1 ^ 2 * R_mu ^ 2)

/-- Logarithmic-in-`1/δ` critical width `O(r_task² log(r_task / δ))`. -/
def simCriticalWidth (r_task : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (18432 * (r_task : ℝ) ^ 2 * Real.log (13 * (r_task : ℝ) ^ 2 / δ)) + 1

/-! ## Section 2 — Exponential Concentration & Critical Width `simGoodEvent_prob` -/

private def bareSplitW2 {m d r_task : ℕ} : BareRandomEnsemble 0 m d r_task ≃
    (Fin m → RadVec m) × ((Fin m → RadVec d) × (Fin r_task → RadVec m)) where
  toFun ω := (ω.2.1 0, (ω.1, ω.2.2)); invFun p := (p.2.1, (fun _ => p.1, p.2.2))
  left_inv ω := by refine Prod.ext rfl (Prod.ext (funext fun l => ?_) rfl); fin_cases l; rfl
  right_inv _ := rfl

private abbrev BareW3Rest (m d r_task : ℕ) (a : Fin r_task) : Type :=
  (Fin m → RadVec d) × (Fin 1 → Fin m → RadVec m) × ({ j : Fin r_task // j ≠ a } → RadVec m)

private def bareSplitW3 {m d r_task : ℕ} (a : Fin r_task) :
    BareRandomEnsemble 0 m d r_task ≃ RadVec m × BareW3Rest m d r_task a where
  toFun ω := (ω.2.2 a, (ω.1, ω.2.1, fun j => ω.2.2 j.1))
  invFun p := (p.2.1, (p.2.2.1, fun j => if h : j = a then p.1 else p.2.2.2 ⟨j, h⟩))
  left_inv ω := by refine Prod.ext rfl (Prod.ext rfl (funext fun j => by by_cases h : j = a <;> simp [h]))
  right_inv p := by refine Prod.ext (by simp) (Prod.ext rfl (Prod.ext rfl (funext fun j => by simp [j.2])))

private lemma unifProb_not_opNorm_le {m d r_task : ℕ} (hm : 0 < m) {σ_hid : ℝ} (hσ_hid : 0 < σ_hid) :
    unifProb (fun ω : BareRandomEnsemble 0 m d r_task => ¬ isOpNormLeFour σ_hid (simW2 σ_hid ω)) ≤
      Real.exp (-(m : ℝ) / 2) :=
  (unifProb_mono fun _ h => ⟨trivial, h⟩).trans (unifProb_equiv_prod_cond_le bareSplitW2
    (fun _ => True) (fun w _ => ¬ isOpNormLeFour σ_hid (radMatrix m m σ_hid w)) (Real.exp_pos _).le
    fun _ _ => radMatrix_opNorm_le_four_prob hm hσ_hid.le)

private lemma unifProb_pullbackCol_sum_tail_le {m d r_task : ℕ} (hm : 0 < m)
    {σ_hid σ_out τ C_exp : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) (hτ : 0 ≤ τ)
    (hC : C_exp ≤ τ ^ 2 / (32 * σ_hid ^ 2 * σ_out ^ 2)) (a : Fin r_task) :
    unifProb (fun ω : BareRandomEnsemble 0 m d r_task =>
      isOpNormLeFour σ_hid (simW2 σ_hid ω) ∧ τ ≤ |∑ j : Fin m, pullbackCol σ_hid σ_out ω a j|) ≤
      2 * Real.exp (-C_exp) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let oneV : Fin m → ℝ := fun _ => 1
  refine (unifProb_mono fun ω (h : isOpNormLeFour σ_hid (simW2 σ_hid ω) ∧
      τ ≤ |∑ j : Fin m, pullbackCol σ_hid σ_out ω a j|) => ⟨h.1, ?_⟩).trans
    (radRow_equiv_prod_tail_le hm (bareSplitW3 a) (16 * σ_hid ^ 2 * (m : ℝ)) τ C_exp hσ_out
      (by positivity) hτ (fun p => isOpNormLeFour σ_hid (radMatrix m m σ_hid (p.2.1 0)))
      (fun p => radMatrix m m σ_hid (p.2.1 0) *ᵥ oneV) (fun p hpW2 => by
        simpa [vecNormSq, oneV] using (isOpNormLeFour_normSq_le hpW2 oneV).1)
      (hC.trans_eq (by field_simp [hm_pos.ne', hσ_hid.ne', hσ_out.ne']; ring)))
  rw [show radRow σ_out (bareSplitW3 a ω).1 ⬝ᵥ
      (radMatrix m m σ_hid ((bareSplitW3 a ω).2.2.1 0) *ᵥ oneV) =
      ∑ j : Fin m, pullbackCol σ_hid σ_out ω a j by
    change simW3 σ_out ω a ⬝ᵥ (simW2 σ_hid ω *ᵥ oneV) = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    simp [dotProduct, oneV, pullbackCol]]; exact h.2

/-- Exponential concentration of the task-independent `(W₂, W₃)` matrix event `simMatrixGoodEvent`. -/
theorem simMatrixGoodEvent_prob {m d r_task : ℕ} (hm : 0 < m) (hr_task : 1 ≤ r_task)
    {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) :
    unifProb (fun ω : BareRandomEnsemble 0 m d r_task => ¬ simMatrixGoodEvent σ_hid σ_out ω) ≤
      13 * (r_task : ℝ) ^ 2 * Real.exp (-((m : ℝ) / (18432 * (r_task : ℝ) ^ 2))) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < (r_task : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr_task)
  have hr_ge1 : (1 : ℝ) ≤ (r_task : ℝ) := by exact_mod_cast hr_task
  set C_max : ℝ := (m : ℝ) / (18432 * (r_task : ℝ) ^ 2); set E_max : ℝ := Real.exp (-C_max)
  let oneV : Fin m → ℝ := fun _ => 1
  have h1n : vecNorm oneV = Real.sqrt (m : ℝ) := by unfold vecNorm vecNormSq oneV; simp
  let BadW3Sum (a : Fin r_task) (ω : BareRandomEnsemble 0 m d r_task) :=
    (1 / (96 * (r_task : ℝ))) * σ_out * Real.sqrt (m : ℝ) < |∑ i : Fin m, simW3 σ_out ω a i|
  let BadW3Orth (a b : Fin r_task) (ω : BareRandomEnsemble 0 m d r_task) :=
    a ≠ b ∧ σ_out ^ 2 / (6 * (r_task : ℝ)) < |simW3 σ_out ω a ⬝ᵥ simW3 σ_out ω b|
  let BadGBDiag (a : Fin r_task) (ω : BareRandomEnsemble 0 m d r_task) :=
    pullbackGram σ_hid σ_out ω a a < (1 / 2 : ℝ) * σ_hid ^ 2 * σ_out ^ 2
  let BadGBOff (a b : Fin r_task) (ω : BareRandomEnsemble 0 m d r_task) := isOpNormLeFour σ_hid
    (simW2 σ_hid ω) ∧ a ≠ b ∧
    σ_hid ^ 2 * σ_out ^ 2 / (6 * (r_task : ℝ)) < |pullbackGram σ_hid σ_out ω a b|
  let BadPBSum (a : Fin r_task) (ω : BareRandomEnsemble 0 m d r_task) := isOpNormLeFour σ_hid
    (simW2 σ_hid ω) ∧ (1 / (24 * (r_task : ℝ))) * σ_hid * σ_out * Real.sqrt (m : ℝ) <
      |∑ j : Fin m, pullbackCol σ_hid σ_out ω a j|
  let BadV1Dot (a : Fin r_task) (ω : BareRandomEnsemble 0 m d r_task) := isOpNormLeFour σ_hid
    (simW2 σ_hid ω) ∧ 5 * σ_hid ^ 2 * σ_out * Real.sqrt (m : ℝ) <
      |pullbackCol σ_hid σ_out ω a ⬝ᵥ ((simW2 σ_hid ω)ᵀ *ᵥ oneV)|
  have hcov : ∀ ω : BareRandomEnsemble 0 m d r_task, ¬ simMatrixGoodEvent σ_hid σ_out ω →
      ¬ isOpNormLeFour σ_hid (simW2 σ_hid ω) ∨ (∃ a, BadW3Sum a ω) ∨ (∃ a b, BadW3Orth a b ω) ∨
      (∃ a, BadGBDiag a ω) ∨ (∃ a b, BadGBOff a b ω) ∨ (∃ a, BadPBSum a ω) ∨
      (∃ a, BadV1Dot a ω) := by
    intro ω hnot; by_contra! h
    exact hnot ⟨h.1, fun a => le_of_not_gt (h.2.1 a), fun a b hab => le_of_not_gt fun ht =>
      h.2.2.1 a b ⟨hab, ht⟩, fun a => le_of_not_gt (h.2.2.2.1 a), fun a b hab => le_of_not_gt fun
      ht => h.2.2.2.2.1 a b ⟨h.1, hab, ht⟩, fun a => le_of_not_gt fun ht =>
      h.2.2.2.2.2.1 a ⟨h.1, ht⟩, fun a => le_of_not_gt fun ht => h.2.2.2.2.2.2 a ⟨h.1, ht⟩⟩
  have hp1 : unifProb (fun ω : BareRandomEnsemble 0 m d r_task =>
      ¬ isOpNormLeFour σ_hid (simW2 σ_hid ω)) ≤ 2 * E_max := by
    have hexp : Real.exp (-(m : ℝ) / 2) ≤ E_max := Real.exp_le_exp.mpr (by
      dsimp [C_max]; rw [show -(m : ℝ) / 2 = -((m : ℝ) / 2) by ring]
      exact neg_le_neg (div_le_div_of_nonneg_left hm_pos.le (by positivity)
        (by nlinarith : (2 : ℝ) ≤ 18432 * (r_task : ℝ) ^ 2)))
    exact (unifProb_not_opNorm_le hm hσ_hid).trans (by linarith [show 0 < E_max from Real.exp_pos _])
  have hp2 : unifProb (fun ω => ∃ a, BadW3Sum a ω) ≤ (r_task : ℝ) * (2 * E_max) :=
    unifProb_exists_fin_mul_le BadW3Sum fun a => by
      set τ : ℝ := (1 / (96 * (r_task : ℝ))) * σ_out * Real.sqrt (m : ℝ)
      refine (unifProb_mono fun ω (h : BadW3Sum a ω) => ⟨trivial, ?_⟩).trans
        (radRow_equiv_prod_tail_le hm (bareSplitW3 a) (m : ℝ) τ C_max hσ_out hm_pos (by positivity)
          (fun _ => True) (fun _ => oneV) (fun _ _ => by unfold vecNormSq oneV; simp)
          (le_of_eq (by
            dsimp [C_max, τ]; rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]
            field_simp [hm_pos.ne', hσ_out.ne', hr_pos.ne']; ring)))
      rw [show radRow σ_out (bareSplitW3 a ω).1 ⬝ᵥ oneV = ∑ i : Fin m, simW3 σ_out ω a i
        by simp [dotProduct, oneV, bareSplitW3, simW3, radMatrix]]; exact h.le
  have hp3 : unifProb (fun ω => ∃ a b, BadW3Orth a b ω) ≤ (r_task : ℝ) ^ 2 * (2 * E_max) := by
    set τ : ℝ := σ_out ^ 2 / (6 * (r_task : ℝ))
    refine radRow_equiv_pair_tail_le (BareW3Rest m d r_task) hm bareSplitW3 (σ_out ^ 2) τ C_max
      hσ_out (sq_pos_of_pos hσ_out) (by positivity) BadW3Orth (fun _ _ => True)
      (fun _ b hab p => radRow σ_out (p.2.2 ⟨b, Ne.symm hab⟩)) (fun _ _ _ h => h.1)
      (fun _ _ _ _ h => ⟨trivial, h.2.le⟩) (fun _ _ _ _ _ => (radRow_normSq hm σ_out _).le) ?_
    rw [show (m : ℝ) * τ ^ 2 / (2 * σ_out ^ 2 * σ_out ^ 2) = (m : ℝ) / (72 * (r_task : ℝ) ^ 2) by
      dsimp [τ]; field_simp [hm_pos.ne', hσ_out.ne', hr_pos.ne']; ring]
    exact div_le_div_of_nonneg_left hm_pos.le (by positivity) (by nlinarith)
  have hp4 : unifProb (fun ω => ∃ a, BadGBDiag a ω) ≤ (r_task : ℝ) * E_max :=
    unifProb_exists_fin_mul_le BadGBDiag fun a =>
      (unifProb_mono fun ω (h : BadGBDiag a ω) => ⟨trivial, by
        change vecNormSq ((simW2 σ_hid ω)ᵀ *ᵥ simW3 σ_out ω a) ≤ _
        rw [← show pullbackGram σ_hid σ_out ω a a = vecNormSq ((simW2 σ_hid ω)ᵀ *ᵥ simW3 σ_out ω a)
          by simp [pullbackGram, pullbackCol, vecNormSq, dotProduct, sq]]; exact h.le⟩).trans
        (unifProb_equiv_prod_cond_le bareSplitW2 (fun _ => True) (fun w p =>
          vecNormSq ((radMatrix m m σ_hid w)ᵀ *ᵥ radRow σ_out (p.2 a)) ≤
            (1 / 2 : ℝ) * σ_hid ^ 2 * σ_out ^ 2) (Real.exp_pos (-C_max)).le fun p _ => by
          have hv_sq := radRow_normSq hm σ_out (p.2 a)
          have ht := radMatrix_transpose_mulVec_normSq_lower_tail_le hm hσ_hid
            (radRow σ_out (p.2 a)) (by rw [hv_sq]; exact sq_pos_of_pos hσ_out)
          rw [hv_sq] at ht; exact ht.trans (Real.exp_le_exp.mpr (neg_le_neg
            (div_le_div_of_nonneg_left hm_pos.le (by norm_num) (by nlinarith)))))
  have hp5 : unifProb (fun ω => ∃ a b, BadGBOff a b ω) ≤ (r_task : ℝ) ^ 2 * (2 * E_max) := by
    set τ : ℝ := σ_hid ^ 2 * σ_out ^ 2 / (6 * (r_task : ℝ))
    refine radRow_equiv_pair_tail_le (BareW3Rest m d r_task) hm bareSplitW3
      (256 * σ_hid ^ 4 * σ_out ^ 2) τ C_max hσ_out (by positivity) (by positivity) BadGBOff
      (fun _ p => isOpNormLeFour σ_hid (radMatrix m m σ_hid (p.2.1 0)))
      (fun _ b hab p => let W₂ := radMatrix m m σ_hid (p.2.1 0)
        W₂ *ᵥ (W₂ᵀ *ᵥ radRow σ_out (p.2.2 ⟨b, Ne.symm hab⟩))) (fun _ _ _ h => h.2.1)
      (fun a b hab ω h => ⟨h.1, by
        rw [show radRow σ_out (bareSplitW3 a ω).1 ⬝ᵥ (radMatrix m m σ_hid
            ((bareSplitW3 a ω).2.2.1 0) *ᵥ ((radMatrix m m σ_hid ((bareSplitW3 a ω).2.2.1 0))ᵀ *ᵥ
              radRow σ_out ((bareSplitW3 a ω).2.2.2 ⟨b, Ne.symm hab⟩))) =
            pullbackGram σ_hid σ_out ω a b by
          change simW3 σ_out ω a ⬝ᵥ (simW2 σ_hid ω *ᵥ ((simW2 σ_hid ω)ᵀ *ᵥ simW3 σ_out ω b)) = _
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; rfl]; exact h.2.2.le⟩)
      (fun _ b hab p hpW2 => (isOpNormLeFour_W2TW2_normSq_le hpW2 _).trans_eq (by
        rw [radRow_normSq hm σ_out])) ?_
    rw [show (m : ℝ) * τ ^ 2 / (2 * σ_out ^ 2 * (256 * σ_hid ^ 4 * σ_out ^ 2)) =
        (m : ℝ) / (18432 * (r_task : ℝ) ^ 2) by
      dsimp [τ]; field_simp [hm_pos.ne', hσ_hid.ne', hσ_out.ne', hr_pos.ne']; ring]
  have hp6 : unifProb (fun ω => ∃ a, BadPBSum a ω) ≤ (r_task : ℝ) * (2 * E_max) :=
    unifProb_exists_fin_mul_le BadPBSum fun a => (unifProb_mono fun ω h => ⟨h.1, h.2.le⟩).trans
      (unifProb_pullbackCol_sum_tail_le hm hσ_hid hσ_out (by positivity) (by
        rw [show ((1 / (24 * (r_task : ℝ))) * σ_hid * σ_out * Real.sqrt (m : ℝ)) ^ 2 /
            (32 * σ_hid ^ 2 * σ_out ^ 2) = (m : ℝ) / (18432 * (r_task : ℝ) ^ 2) by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]
          field_simp [hσ_hid.ne', hσ_out.ne', hr_pos.ne']; ring]) a)
  have hp7 : unifProb (fun ω => ∃ a, BadV1Dot a ω) ≤ (r_task : ℝ) * (2 * E_max) :=
    unifProb_exists_fin_mul_le BadV1Dot fun a => by
      set τ : ℝ := 5 * σ_hid ^ 2 * σ_out * Real.sqrt (m : ℝ)
      refine (unifProb_mono fun ω (h : BadV1Dot a ω) => ⟨h.1, ?_⟩).trans
        (radRow_equiv_prod_tail_le hm (bareSplitW3 a) (256 * σ_hid ^ 4 * (m : ℝ)) τ C_max hσ_out
          (by positivity) (by positivity)
          (fun p => isOpNormLeFour σ_hid (radMatrix m m σ_hid (p.2.1 0)))
          (fun p => let W₂ := radMatrix m m σ_hid (p.2.1 0); W₂ *ᵥ (W₂ᵀ *ᵥ oneV))
          (fun p hpW2 => by
            simpa [vecNormSq, oneV] using
              isOpNormLeFour_W2TW2_normSq_le hpW2 oneV)
          ((div_le_div_of_nonneg_left hm_pos.le (by positivity) (by nlinarith :
            (128 : ℝ) ≤ 18432 * (r_task : ℝ) ^ 2)).trans (by
              rw [show (m : ℝ) * τ ^ 2 / (2 * σ_out ^ 2 * (256 * σ_hid ^ 4 * (m : ℝ))) =
                  25 * (m : ℝ) / 512 by
                dsimp [τ]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]
                field_simp [hm_pos.ne', hσ_hid.ne', hσ_out.ne']; ring]
              linarith [hm_pos])))
      rw [show radRow σ_out (bareSplitW3 a ω).1 ⬝ᵥ
          (let W₂ := radMatrix m m σ_hid ((bareSplitW3 a ω).2.2.1 0); W₂ *ᵥ (W₂ᵀ *ᵥ oneV)) =
          pullbackCol σ_hid σ_out ω a ⬝ᵥ ((simW2 σ_hid ω)ᵀ *ᵥ oneV) by
        change simW3 σ_out ω a ⬝ᵥ (simW2 σ_hid ω *ᵥ ((simW2 σ_hid ω)ᵀ *ᵥ oneV)) = _
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; rfl]; exact h.2.le
  have hcov_p := (unifProb_mono hcov).trans (unifProb_or7_le
    (fun ω => ¬ isOpNormLeFour σ_hid (simW2 σ_hid ω)) (fun ω => ∃ a, BadW3Sum a ω)
    (fun ω => ∃ a b, BadW3Orth a b ω) (fun ω => ∃ a, BadGBDiag a ω)
    (fun ω => ∃ a b, BadGBOff a b ω) (fun ω => ∃ a, BadPBSum a ω) (fun ω => ∃ a, BadV1Dot a ω))
  exact (show unifProb (fun ω : BareRandomEnsemble 0 m d r_task =>
      ¬ simMatrixGoodEvent σ_hid σ_out ω) ≤ (2 + 7 * (r_task : ℝ) + 4 * (r_task : ℝ) ^ 2) * E_max
      by linarith).trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le)

/-- **Logarithmic-in-`1/δ` Finite-Width Exponential Concentration of `simGoodEvent`**. -/
theorem simGoodEvent_prob {m d r_task : ℕ} (hm : 0 < m) (hd : 0 < d) (hr_task : 1 ≤ r_task)
    (μ : Fin r_task → Fin d → ℝ) {R_mu σ_1 σ_hid σ_out δ : ℝ} (hR_mu : 0 ≤ R_mu) (hσ_1 : 0 ≤ σ_1)
    (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hμ : ∀ a : Fin r_task, vecNormSq (μ a) ≤ R_mu ^ 2) :
    unifProb (fun ω : BareRandomEnsemble 0 m d r_task => ¬ simGoodEvent μ R_mu σ_1 σ_hid σ_out ω) ≤
        13 * (r_task : ℝ) ^ 2 * Real.exp (-((m : ℝ) / (18432 * (r_task : ℝ) ^ 2))) ∧
    (18432 * (r_task : ℝ) ^ 2 * Real.log (13 * (r_task : ℝ) ^ 2 / δ) ≤ (m : ℝ) →
      1 - δ ≤ unifProb (fun ω : BareRandomEnsemble 0 m d r_task =>
        simGoodEvent μ R_mu σ_1 σ_hid σ_out ω)) := by
  have _ := hδ1; have hr_pos : (0 : ℝ) < (r_task : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr_task)
  have hfail := (unifProb_mono fun ω (hnot : ¬ simGoodEvent μ R_mu σ_1 σ_hid σ_out ω) hmat =>
    hnot ⟨hmat, fun a => simW1_mulVec_normSq_le hd μ hR_mu hσ_1 hμ ω a⟩).trans
    (simMatrixGoodEvent_prob hm hr_task hσ_hid hσ_out)
  refine ⟨hfail, fun hm_ge => ?_⟩
  have h13_pos : (0 : ℝ) < 13 * (r_task : ℝ) ^ 2 := by positivity
  have hnot_δ : unifProb (fun ω : BareRandomEnsemble 0 m d r_task =>
      ¬ simGoodEvent μ R_mu σ_1 σ_hid σ_out ω) ≤ δ := hfail.trans ((mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ (by positivity)).mpr (by linarith)))).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (div_pos h13_pos hδ0), inv_div])) h13_pos.le).trans_eq
    (mul_div_cancel₀ δ h13_pos.ne'))
  rw [unifProb_compl] at hnot_δ; linarith

theorem simGoodEvent_prob_of_criticalWidth {m d r_task : ℕ} (hd : 0 < d) (hr_task : 1 ≤ r_task)
    (μ : Fin r_task → Fin d → ℝ) {R_mu σ_1 σ_hid σ_out δ : ℝ} (hR_mu : 0 ≤ R_mu) (hσ_1 : 0 ≤ σ_1)
    (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hμ : ∀ a : Fin r_task, vecNormSq (μ a) ≤ R_mu ^ 2) (hm_crit : simCriticalWidth r_task δ ≤ m) :
    1 - δ ≤ unifProb (fun ω : BareRandomEnsemble 0 m d r_task =>
      simGoodEvent μ R_mu σ_1 σ_hid σ_out ω) :=
  (simGoodEvent_prob (lt_of_lt_of_le (Nat.succ_pos _) hm_crit) hd hr_task μ hR_mu hσ_1 hσ_hid
    hσ_out hδ0 hδ1 hμ).2 ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hm_crit))

/-- Sharp `O(√(log(r_task / δ)) / m)` row-mean concentration for `pullbackCol`. -/
theorem pullbackCol_mean_log_tail_prob {m d r_task : ℕ} (hr_task : 1 ≤ r_task)
    {σ_hid σ_out δ : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm_log : 2 * Real.log (2 / δ) ≤ (m : ℝ)) :
    1 - δ ≤ unifProb (fun ω : BareRandomEnsemble 0 m d r_task => ∀ a : Fin r_task,
      |(∑ j : Fin m, pullbackCol σ_hid σ_out ω a j) / (m : ℝ)| ≤
        8 * σ_hid * σ_out * Real.sqrt (Real.log (4 * (r_task : ℝ) / δ)) / (m : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r_task : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr_task)
  have hr_ge1 : (1 : ℝ) ≤ (r_task : ℝ) := by exact_mod_cast hr_task
  have hm_pos_r : (0 : ℝ) < (m : ℝ) :=
    lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.log_pos ((one_lt_div hδ0).mpr (by linarith)))) hm_log
  have hm : 0 < m := Nat.cast_pos.mp hm_pos_r
  have hlog_nn : 0 ≤ Real.log (4 * (r_task : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by nlinarith))
  set τ : ℝ := 8 * σ_hid * σ_out * Real.sqrt (Real.log (4 * (r_task : ℝ) / δ))
  have hp1 : unifProb (fun ω : BareRandomEnsemble 0 m d r_task =>
      ¬ isOpNormLeFour σ_hid (simW2 σ_hid ω)) ≤ δ / 2 :=
    (unifProb_not_opNorm_le hm hσ_hid).trans
      ((Real.exp_le_exp.mpr (by linarith : -(m : ℝ) / 2 ≤ -Real.log (2 / δ))).trans_eq (by
        rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div]))
  have hp2 : unifProb (fun ω : BareRandomEnsemble 0 m d r_task => ∃ a : Fin r_task,
      isOpNormLeFour σ_hid (simW2 σ_hid ω) ∧
        τ ≤ |∑ j : Fin m, pullbackCol σ_hid σ_out ω a j|) ≤ δ / 2 :=
    (unifProb_exists_fin_mul_le _ fun a => unifProb_pullbackCol_sum_tail_le hm hσ_hid hσ_out
      (by positivity) (C_exp := Real.log (4 * (r_task : ℝ) / δ)) (by
        rw [show τ ^ 2 / (32 * σ_hid ^ 2 * σ_out ^ 2) = 2 * Real.log (4 * (r_task : ℝ) / δ) by
          dsimp [τ]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlog_nn]
          field_simp [hσ_hid.ne', hσ_out.ne']; ring]
        linarith) a).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_eq (by
          rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ0), inv_div])) zero_le_two)
        hr_pos.le).trans_eq (by field_simp [hr_pos.ne']; ring))
  have hnot_δ : unifProb (fun ω : BareRandomEnsemble 0 m d r_task => ¬ ∀ a : Fin r_task,
      |(∑ j : Fin m, pullbackCol σ_hid σ_out ω a j) / (m : ℝ)| ≤ τ / (m : ℝ)) ≤ δ := by
    refine (unifProb_mono fun ω h => ?_).trans
      ((unifProb_or_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring)))
    by_cases hw : isOpNormLeFour σ_hid (simW2 σ_hid ω)
    · right; push Not at h; obtain ⟨a, ha⟩ := h
      rw [abs_div, abs_of_pos hm_pos_r, div_lt_div_iff_of_pos_right hm_pos_r] at ha
      exact ⟨a, hw, ha.le⟩
    · left; exact hw
  rw [unifProb_compl] at hnot_δ; linarith

/-- Tight `1 / √2` readout centering bound: `|∑ r_i| ≤ (1 / √2) σ_out √m` forces
`‖P_⊥ r‖₂² ≥ (1 / 2) σ_out²`, reducing the `1 / 50` tail constant from `5000` to `4`. -/
theorem radRow_centered_normSq_half_prob {m : ℕ} (hm : 0 < m) {σ_out : ℝ} (hσ_out : 0 < σ_out) :
    (∀ w : RadVec m,
      |∑ i : Fin m, radRow σ_out w i| ≤ (1 / Real.sqrt 2) * σ_out * Real.sqrt (m : ℝ) →
      (1 / 2 : ℝ) * σ_out ^ 2 ≤ vecNormSq (meanZeroProj (radRow σ_out w))) ∧
    unifProb (fun w : RadVec m =>
      vecNormSq (meanZeroProj (radRow σ_out w)) < (1 / 2 : ℝ) * σ_out ^ 2) ≤
      2 * Real.exp (-((m : ℝ) / 4)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdet : ∀ w : RadVec m,
      |∑ i : Fin m, radRow σ_out w i| ≤ (1 / Real.sqrt 2) * σ_out * Real.sqrt (m : ℝ) →
      (1 / 2 : ℝ) * σ_out ^ 2 ≤ vecNormSq (meanZeroProj (radRow σ_out w)) := fun w hsum => by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsum 2
    rw [sq_abs, mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hm_pos.le] at hsq
    rw [vecNormSq_meanZeroProj_eq, radRow_normSq hm σ_out w]
    have hdiv : (∑ i : Fin m, radRow σ_out w i) ^ 2 / (m : ℝ) ≤ (1 / 2 : ℝ) * σ_out ^ 2 :=
      (div_le_div_of_nonneg_right hsq hm_pos.le).trans_eq (mul_div_cancel_right₀ _ hm_pos.ne')
    linarith
  refine ⟨hdet, (unifProb_mono fun w hw => by
    by_contra h
    exact (not_le_of_gt hw) (hdet w (le_of_not_ge h))).trans
    ((radRow_sum_tail_le hm hσ_out (by positivity)).trans_eq ?_)⟩
  congr 2
  rw [mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hm_pos.le]
  field_simp [hσ_out.ne']; ring

/-- Uniform outlier-subset energy concentration for `pullbackCol`: exponential `subsetEntropy`
tail for all `0 < m`, plus the `ρ_out`-denominator-free `e^{-2} / (m * √m)` bound for `17 ≤ m`. -/
theorem pullbackCol_outlier_subset_energy_prob {m d r_task : ℕ} (hm : 0 < m)
    (hr_task : 1 ≤ r_task) {σ_hid σ_out ρ_out δ : ℝ} (hσ_hid : 0 < σ_hid)
    (hσ_out : 0 < σ_out) (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let Bad (ω : BareRandomEnsemble 0 m d r_task) : Prop :=
      ∃ a : Fin r_task, ∃ S : Finset (Fin m), (S.card : ℝ) ≤ ρ_out * (m : ℝ) ∧
        10 * subsetEntropy ρ_out * σ_hid ^ 2 * σ_out ^ 2 ≤
          ∑ j ∈ S, pullbackCol σ_hid σ_out ω a j ^ 2
    unifProb Bad ≤ (r_task : ℝ) * Real.exp (-(subsetEntropy ρ_out * (m : ℝ))) ∧
    (17 ≤ m → unifProb Bad ≤ (r_task : ℝ) * (Real.exp (-2) / ((m : ℝ) * Real.sqrt (m : ℝ)))) ∧
    (17 ≤ m → Real.exp (-2) * (r_task : ℝ) / δ ≤ (m : ℝ) * Real.sqrt (m : ℝ) →
      1 - δ ≤ unifProb (fun ω : BareRandomEnsemble 0 m d r_task =>
        ∀ a : Fin r_task, ∀ S : Finset (Fin m), (S.card : ℝ) ≤ ρ_out * (m : ℝ) →
          ∑ j ∈ S, pullbackCol σ_hid σ_out ω a j ^ 2 ≤
            10 * subsetEntropy ρ_out * σ_hid ^ 2 * σ_out ^ 2)) := by
  intro Bad
  have _ := hδ1
  have hr_pos : (0 : ℝ) < (r_task : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr_task)
  have hcond (c : ℝ) (hc : 0 ≤ c)
      (htail : ∀ v : Fin m → ℝ, vecNormSq v ≤ σ_out ^ 2 →
        unifProb (fun w : Fin m → RadVec m => ∃ S : Finset (Fin m),
          (S.card : ℝ) ≤ ρ_out * (m : ℝ) ∧
            10 * subsetEntropy ρ_out * σ_hid ^ 2 * σ_out ^ 2 ≤
              ∑ j ∈ S, ((radMatrix m m σ_hid w)ᵀ *ᵥ v) j ^ 2) ≤ c) :
      unifProb Bad ≤ (r_task : ℝ) * c :=
    unifProb_exists_fin_mul_le _ fun a => (unifProb_mono fun _ ⟨S, hSc, hge⟩ =>
      ⟨trivial, S, hSc, hge⟩).trans (unifProb_equiv_prod_cond_le bareSplitW2 (fun _ => True)
        (fun w p => ∃ S : Finset (Fin m), (S.card : ℝ) ≤ ρ_out * (m : ℝ) ∧
          10 * subsetEntropy ρ_out * σ_hid ^ 2 * σ_out ^ 2 ≤
            ∑ j ∈ S, ((radMatrix m m σ_hid w)ᵀ *ᵥ radRow σ_out (p.2 a)) j ^ 2)
        hc fun p _ => htail (radRow σ_out (p.2 a)) (radRow_normSq hm σ_out (p.2 a)).le)
  have hfail := hcond _ (Real.exp_pos _).le fun v hv =>
    radMatrix_transpose_mulVec_subset_energy_tail_le hm hσ_hid (sq_pos_of_pos hσ_out) hρ0 hρ1 v hv
  have hfail_unif : 17 ≤ m →
      unifProb Bad ≤ (r_task : ℝ) * (Real.exp (-2) / ((m : ℝ) * Real.sqrt (m : ℝ))) := fun hm17 =>
    hcond _ (by positivity) fun v hv =>
      radMatrix_transpose_mulVec_subset_energy_tail_uniform_le hm17 hσ_hid (sq_pos_of_pos hσ_out)
        hρ0 hρ1 v hv
  refine ⟨hfail, hfail_unif, fun hm17 hm_ge => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpos : 0 < (m : ℝ) * Real.sqrt (m : ℝ) := mul_pos hm_pos (Real.sqrt_pos.mpr hm_pos)
  have hmul := (div_le_iff₀ hδ0).mp hm_ge
  have hdiv : Real.exp (-2) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ δ / (r_task : ℝ) := by
    rw [div_le_div_iff₀ hpos hr_pos]
    linarith
  have hbound : (r_task : ℝ) * (Real.exp (-2) / ((m : ℝ) * Real.sqrt (m : ℝ))) ≤ δ :=
    (mul_le_mul_of_nonneg_left hdiv hr_pos.le).trans_eq (mul_div_cancel₀ δ hr_pos.ne')
  have hnot_δ : unifProb (fun ω : BareRandomEnsemble 0 m d r_task => ¬ ∀ a : Fin r_task,
      ∀ S : Finset (Fin m), (S.card : ℝ) ≤ ρ_out * (m : ℝ) →
        ∑ j ∈ S, pullbackCol σ_hid σ_out ω a j ^ 2 ≤
          10 * subsetEntropy ρ_out * σ_hid ^ 2 * σ_out ^ 2) ≤ δ :=
    (unifProb_mono fun ω h => by
      push Not at h; obtain ⟨a, S, hSc, hlt⟩ := h; exact ⟨a, S, hSc, hlt.le⟩).trans
      ((hfail_unif hm17).trans hbound)
  rw [unifProb_compl] at hnot_δ; linarith

/-! ## Section 3 — Gram Coercivity, Determinant Floors, Sign Preservation & 1-Hop Self-Echo Pairing -/

theorem simGoodEvent_pullbackGram_coercive_and_posDef {m d r_task : ℕ}
    (hr_task : 1 ≤ r_task) (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    {ω : BareRandomEnsemble 0 m d r_task} (hω : simGoodEvent μ R_mu σ_1 σ_hid σ_out ω) :
    (pullbackGram σ_hid σ_out ω).IsHermitian ∧
    (∀ z : Fin r_task → ℝ, (1 / 3 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 * (z ⬝ᵥ z) ≤
      z ⬝ᵥ (pullbackGram σ_hid σ_out ω *ᵥ z)) ∧
    (pullbackGram σ_hid σ_out ω).PosDef ∧
    ((1 / 3 : ℝ) * σ_hid ^ 2 * σ_out ^ 2) ^ r_task ≤ (pullbackGram σ_hid σ_out ω).det := by
  have hres := gershgorin_gram_coercive_and_posDef hr_task (pullbackGram σ_hid σ_out ω)
    (by ext a b; simp [pullbackGram, dotProduct_comm])
    (c_diag := (1 / 2 : ℝ) * σ_hid ^ 2 * σ_out ^ 2) (c_off := (1 / 6 : ℝ) * σ_hid ^ 2 * σ_out ^ 2)
    (by positivity) (by nlinarith [mul_pos (sq_pos_of_pos hσ_hid) (sq_pos_of_pos hσ_out)])
    hω.1.2.2.2.1 (fun a b hab => (hω.1.2.2.2.2.1 a b hab).trans_eq (by ring))
  rwa [show (1 / 2 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 - (1 / 6 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 =
    (1 / 3 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 by ring] at hres

theorem simGoodEvent_rawCenteredPullbackGram_coercive_and_posDef {m d r_task : ℕ}
    (hm : 0 < m) (hr_task : 1 ≤ r_task) (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    {ω : BareRandomEnsemble 0 m d r_task} (hω : simGoodEvent μ R_mu σ_1 σ_hid σ_out ω) :
    (rawCenteredPullbackGram σ_hid σ_out ω).IsHermitian ∧
    (∀ z : Fin r_task → ℝ, (1 / 4 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 * (z ⬝ᵥ z) ≤
      z ⬝ᵥ (rawCenteredPullbackGram σ_hid σ_out ω *ᵥ z)) ∧
    (rawCenteredPullbackGram σ_hid σ_out ω).PosDef ∧
    ((1 / 4 : ℝ) * σ_hid ^ 2 * σ_out ^ 2) ^ r_task ≤ (rawCenteredPullbackGram σ_hid σ_out ω).det :=
  rawCenteredPullbackGram_coercive_of_bounds hm hr_task hσ_hid hσ_out (pullbackCol σ_hid σ_out ω)
    hω.1.2.2.2.1 hω.1.2.2.2.2.1 hω.1.2.2.2.2.2.1

theorem simGoodEvent_centeredPullbackCol_diff_le {m d r_task : ℕ}
    (hm : 0 < m) (hr_task : 1 ≤ r_task) (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    {ω : BareRandomEnsemble 0 m d r_task} (hω : simGoodEvent μ R_mu σ_1 σ_hid σ_out ω)
    (a : Fin r_task) :
    vecNorm (centeredPullbackCol σ_hid σ_out ω a - pullbackCol σ_hid σ_out ω a) ≤
      (1 / (8 * (r_task : ℝ))) * σ_hid * σ_out :=
  centeredPullbackCol_diff_le_of_bounds hm hr_task hσ_hid hσ_out hω.1.1 (hω.1.2.1 a)
    (hω.1.2.2.2.2.2.1 a)

theorem simGoodEvent_centeredPullbackGram_coercive_and_posDef {m d r_task : ℕ}
    (hm : 0 < m) (hr_task : 1 ≤ r_task) (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    {ω : BareRandomEnsemble 0 m d r_task} (hω : simGoodEvent μ R_mu σ_1 σ_hid σ_out ω) :
    (centeredPullbackGram σ_hid σ_out ω).IsHermitian ∧
    (∀ z : Fin r_task → ℝ, (1 / 8 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 * (z ⬝ᵥ z) ≤
      z ⬝ᵥ (centeredPullbackGram σ_hid σ_out ω *ᵥ z)) ∧
    (centeredPullbackGram σ_hid σ_out ω).PosDef ∧
    ((1 / 8 : ℝ) * σ_hid ^ 2 * σ_out ^ 2) ^ r_task ≤ (centeredPullbackGram σ_hid σ_out ω).det :=
  centeredPullbackGram_coercive_of_bounds hm hr_task hσ_hid hσ_out (simW2 σ_hid ω)
    (simW3 σ_out ω) hω.1.1 hω.1.2.1 hω.1.2.2.2.1 hω.1.2.2.2.2.1 hω.1.2.2.2.2.2.1
    hω.1.2.2.2.2.2.2

theorem simGoodEvent_W3_centered_sign_and_bounds {m d r_task : ℕ}
    (hm : 0 < m) (hr_task : 1 ≤ r_task) (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out : ℝ} (hσ_out : 0 < σ_out)
    {ω : BareRandomEnsemble 0 m d r_task} (hω : simGoodEvent μ R_mu σ_1 σ_hid σ_out ω)
    (a : Fin r_task) (i : Fin m) :
    0 < meanZeroProj (simW3 σ_out ω a) i * simW3 σ_out ω a i ∧
    (95 / 96 : ℝ) * (σ_out / Real.sqrt (m : ℝ)) ≤ |meanZeroProj (simW3 σ_out ω a) i| ∧
    |meanZeroProj (simW3 σ_out ω a) i| ≤ (97 / 96 : ℝ) * (σ_out / Real.sqrt (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hr_ge1 : (1 : ℝ) ≤ (r_task : ℝ) := by exact_mod_cast hr_task
  set m3 : ℝ := (∑ j : Fin m, simW3 σ_out ω a j) / (m : ℝ)
  have hm3_abs : |m3| ≤ (1 / 96 : ℝ) * (σ_out / Real.sqrt (m : ℝ)) :=
    ((centeredPullback_m3_abs_le hm (hω.1.2.1 a)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; nlinarith :
        1 / (96 * (r_task : ℝ)) ≤ 1 / 96) hσ_out.le) (Real.sqrt_nonneg _))).trans_eq (by ring)
  have hw_abs : |simW3 σ_out ω a i| = σ_out / Real.sqrt (m : ℝ) := by
    change |radRow σ_out (ω.2.2 a) i| = _; rw [radRow, abs_mul]
    rw [show |radSign (ω.2.2 a i)| = 1 by cases ω.2.2 a i <;> norm_num [radSign],
      one_mul, abs_of_pos (div_pos hσ_out hsqrt_pos)]
  have hprod_lb : (95 / 96 : ℝ) * (σ_out / Real.sqrt (m : ℝ)) ^ 2 ≤
      meanZeroProj (simW3 σ_out ω a) i * simW3 σ_out ω a i := by
    have hmul : |m3 * simW3 σ_out ω a i| ≤ (1 / 96 : ℝ) * (σ_out / Real.sqrt (m : ℝ)) ^ 2 := by
      rw [abs_mul, hw_abs]; exact (mul_le_mul_of_nonneg_right hm3_abs (by positivity)).trans_eq (by ring)
    rw [show meanZeroProj (simW3 σ_out ω a) i * simW3 σ_out ω a i =
        (simW3 σ_out ω a i) ^ 2 - m3 * simW3 σ_out ω a i by unfold meanZeroProj; dsimp [m3]; ring,
      ← sq_abs (simW3 σ_out ω a i), hw_abs]; linarith [(abs_le.mp hmul).2]
  have h1 : |simW3 σ_out ω a i| - |m3| ≤ |meanZeroProj (simW3 σ_out ω a) i| := by
    simpa [meanZeroProj, m3] using abs_sub_abs_le_abs_sub (simW3 σ_out ω a i) m3
  have h2 : |meanZeroProj (simW3 σ_out ω a) i| ≤ |simW3 σ_out ω a i| + |m3| := abs_sub _ _
  rw [hw_abs] at h1 h2; exact ⟨lt_of_lt_of_le (by positivity) hprod_lb, by linarith, by linarith⟩

/-- Exact 1-hop self-echo pairing:
`meanZeroProj (W₃ b) ⬝ᵥ (W₂ *ᵥ centeredPullbackCol a) = centeredPullbackGram b a`. -/
theorem simGoodEvent_oneHop_selfEcho_pairing {m d r_task : ℕ}
    (σ_hid σ_out : ℝ) (ω : BareRandomEnsemble 0 m d r_task) (a b : Fin r_task) :
    meanZeroProj (simW3 σ_out ω b) ⬝ᵥ (simW2 σ_hid ω *ᵥ centeredPullbackCol σ_hid σ_out ω a) =
      centeredPullbackGram σ_hid σ_out ω b a := by
  unfold centeredPullbackCol centeredPullbackGram
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.of_apply,
    ← meanZeroProj_selfAdjoint, meanZeroProj_dot_both]; rfl

lemma simGoodEvent_W1_mulVec_normSq_le {m d r_task : ℕ} (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out : ℝ} {ω : BareRandomEnsemble 0 m d r_task}
    (hω : simGoodEvent μ R_mu σ_1 σ_hid σ_out ω) (a : Fin r_task) :
    vecNormSq (simW1 σ_1 ω *ᵥ μ a) ≤ (m : ℝ) * σ_1 ^ 2 * R_mu ^ 2 := hω.2 a

end
end Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
