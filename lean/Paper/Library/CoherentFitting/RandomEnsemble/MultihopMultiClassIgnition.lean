module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration
public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopGramMGF
public import Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble

/-!
# `Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition`

Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0` calculus / limits / `MeasureTheory`)
general multi-class (`r_task ≥ 1`, covering all `C = r_task + 1 ≥ 2`) arbitrary-depth
(`L = k + 2 ≥ 2`) `$t = 0$` multi-hop Rademacher pullback concentration and spectral ignition:
1. `multihopMultiClassCriticalWidth (k r_task : ℕ) (ρ_out δ : ℝ) : ℕ` (`N`-, `d`-, `ε_goal`-free).
2. `multihopMultiClassGoodEvent` on `BareRandomEnsemble k m d r_task` with deterministic universal
   `L^2` input energy control, operator norm control `≤ 4 σ_hid`, diagonal & off-diagonal pullback
   concentration across all `k + 2` layers, and uniform subset outlier energy bounds.
3. `multihopMultiClassGoodEvent_prob` via union bound over `a : Fin r_task` (`multihopGoodEvent_prob`)
   and off-diagonal pairs `a ≠ b` (`pairChain_offdiag_all_hops_prob`).
4. `multihopMultiClassGoodEvent_gram_coercive_and_posDef` via Gershgorin diagonal dominance
   (`1/2 - (r_task - 1) / (6 r_task) ≥ 1/3`) yielding `quadForm`, `.PosDef`, and `.det` floors
   for all `k + 2` layers.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
  (isOpNormLeFour meanZeroProj abs_dot_le_vecNorm_mul gershgorin_gram_coercive_and_posDef
    unifProb_exists_fin_mul_le subsetEntropy)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopMGFPrimitives
  (unifProb_eq_zero_of_false unifProb_equiv_fst_eq)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopProductMGF
  (SingleChainEnsemble singleSplitBottom singlePullbackChain)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration
  (multihopGoodEvent multihopCriticalWidth multihopGoodEvent_prob)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopGramMGF
  (PairChainEnsemble pairPullbackLeft pairPullbackRight pairChain_offdiag_all_hops_prob)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (BareRandomEnsemble)
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (quadForm)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Critical Width, Deterministic Input Energy & Multi-Class Good Event -/

/-- `N`-, `d`-, and `ε_goal`-free critical width for general multi-class (`r_task ≥ 1`)
arbitrary-depth (`L = k + 2 ≥ 2`) `$t = 0$` multi-hop Rademacher pullback concentration.
When `r_task ≤ 1`, no distinct pair `a ≠ b` exists and the `14400` off-diagonal penalty drops to `0`. -/
def multihopMultiClassCriticalWidth (k r_task : ℕ) (ρ_out δ : ℝ) : ℕ :=
  if r_task ≤ 1 then
    multihopCriticalWidth k ρ_out δ
  else
    max (multihopCriticalWidth k ρ_out (δ / (2 * (r_task : ℝ))))
      (Nat.ceil (14400 * ((k : ℝ) + 1) * (r_task : ℝ) ^ 2 *
        Real.log (2 * (r_task : ℝ) ^ 2 * ((k : ℝ) + 2) * (6 * ((k : ℝ) + 1) + 8) / δ)) + 1)

/-- For `r_task ≤ 1`, `multihopMultiClassCriticalWidth` reduces to `multihopCriticalWidth` with no
off-diagonal Hoeffding penalty. -/
lemma multihopMultiClassCriticalWidth_of_le_one (k r_task : ℕ) (hr : r_task ≤ 1)
    (ρ_out δ : ℝ) :
    multihopMultiClassCriticalWidth k r_task ρ_out δ = multihopCriticalWidth k ρ_out δ := by
  simp [multihopMultiClassCriticalWidth, hr]

/-- Deterministic Layer-1 input energy bound `vecNormSq (W₁ *ᵥ x) ≤ m σ_1² vecNormSq x` for
every `ω : BareRandomEnsemble k m d r_task` and every `x : Fin d → ℝ`. -/
theorem multihopW1_mulVec_normSq_le_self {k m d r_task : ℕ} (hd : 0 < d)
    {σ_1 : ℝ} (hσ_1 : 0 ≤ σ_1) (ω : BareRandomEnsemble k m d r_task) (x : Fin d → ℝ) :
    vecNormSq (multihopW1 σ_1 ω *ᵥ x) ≤ (m : ℝ) * σ_1 ^ 2 * vecNormSq x := by
  change ∑ i : Fin m, (multihopW1 σ_1 ω *ᵥ x) i ^ 2 ≤ (m : ℝ) * σ_1 ^ 2 * vecNormSq x
  refine (Finset.sum_le_sum fun i _ => show (multihopW1 σ_1 ω *ᵥ x) i ^ 2 ≤
      σ_1 ^ 2 * vecNormSq x by
    have hrn : vecNorm (multihopW1 σ_1 ω i) = σ_1 := by
      change Real.sqrt (vecNormSq (radRow σ_1 (ω.1 i))) = _
      rw [radRow_normSq hd, Real.sqrt_sq hσ_1]
    have hentry : |(multihopW1 σ_1 ω *ᵥ x) i| ≤ σ_1 * vecNorm x :=
      (abs_dot_le_vecNorm_mul (multihopW1 σ_1 ω i) x).trans (by rw [hrn])
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hentry 2).trans_eq
      (by rw [mul_pow, sq_vecNorm])).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

/-- Deterministic sample-averaged `L^2` Layer-1 input energy control for any finite dataset `X`. -/
theorem multihopW1_sample_avg_normSq_le {k m d r_task N : ℕ} (hd : 0 < d)
    {σ_1 R_X : ℝ} (hσ_1 : 0 ≤ σ_1) (ω : BareRandomEnsemble k m d r_task)
    (X : Fin N → Fin d → ℝ)
    (hX : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ R_X ^ 2) :
    (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (radMatrix m d σ_1 ω.1 *ᵥ X s) ≤
      (m : ℝ) * σ_1 ^ 2 * R_X ^ 2 ∧
    (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (radMatrix m d σ_1 ω.1 *ᵥ X s) ≤
      2 * (m : ℝ) * σ_1 ^ 2 * R_X ^ 2 := by
  have hle : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (radMatrix m d σ_1 ω.1 *ᵥ X s) ≤
      (m : ℝ) * σ_1 ^ 2 * R_X ^ 2 := by
    have hsum : ∑ s : Fin N, vecNormSq (radMatrix m d σ_1 ω.1 *ᵥ X s) ≤
        ((m : ℝ) * σ_1 ^ 2) * ∑ s : Fin N, vecNormSq (X s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => multihopW1_mulVec_normSq_le_self hd hσ_1 ω (X s)
    calc (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (radMatrix m d σ_1 ω.1 *ᵥ X s)
        ≤ (1 / (N : ℝ)) * (((m : ℝ) * σ_1 ^ 2) * ∑ s : Fin N, vecNormSq (X s)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((m : ℝ) * σ_1 ^ 2) * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s)) := by ring
      _ ≤ ((m : ℝ) * σ_1 ^ 2) * R_X ^ 2 := mul_le_mul_of_nonneg_left hX (by positivity)
      _ = (m : ℝ) * σ_1 ^ 2 * R_X ^ 2 := by ring
  refine ⟨hle, hle.trans ?_⟩
  nlinarith [show (0 : ℝ) ≤ (m : ℝ) * σ_1 ^ 2 * R_X ^ 2 by positivity]

/-- General multi-class (`r_task ≥ 1`) arbitrary-depth (`L = k + 2 ≥ 2`) `$t = 0$` multi-hop
Rademacher pullback good event on `BareRandomEnsemble k m d r_task`. -/
def multihopMultiClassGoodEvent {k m d r_task : ℕ} (μ : Fin r_task → Fin d → ℝ)
    (R_mu σ_1 σ_hid σ_out ρ_out : ℝ) (ω : BareRandomEnsemble k m d r_task) : Prop :=
  (∀ ℓ : Fin (k + 1), isOpNormLeFour σ_hid (multihopHiddenW σ_hid ω ℓ)) ∧
  (∀ a : Fin r_task, vecNormSq (multihopW1 σ_1 ω *ᵥ μ a) ≤ (m : ℝ) * σ_1 ^ 2 * R_mu ^ 2) ∧
  (∀ x : Fin d → ℝ, vecNormSq (multihopW1 σ_1 ω *ᵥ x) ≤ (m : ℝ) * σ_1 ^ 2 * vecNormSq x) ∧
  (∀ a : Fin r_task, |∑ i : Fin m, multihopWOut σ_out ω a i| ≤
    (1 / 20 : ℝ) * σ_out * Real.sqrt (m : ℝ)) ∧
  (∀ a : Fin r_task, ∀ ℓ : Fin (k + 2),
    (1 / 2 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2 ≤
      vecNormSq (multihopPullbackVec σ_hid σ_out ω a ℓ) ∧
    vecNormSq (multihopPullbackVec σ_hid σ_out ω a ℓ) ≤
      (3 / 2 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2) ∧
  (∀ a b : Fin r_task, a ≠ b → ∀ ℓ : Fin (k + 2),
    |multihopPullbackVec σ_hid σ_out ω a ℓ ⬝ᵥ multihopPullbackVec σ_hid σ_out ω b ℓ| ≤
      (1 / (6 * (r_task : ℝ))) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2) ∧
  (∀ a : Fin r_task, ∀ ℓ : Fin (k + 1),
    |∑ j : Fin m, multihopRawPullbackVec σ_hid σ_out ω a ℓ.castSucc j| ≤
      Real.sqrt ((m : ℝ) / (400 * ((k : ℝ) + 1))) * σ_hid *
        vecNorm (multihopPullbackVec σ_hid σ_out ω a ℓ.succ)) ∧
  (∀ a : Fin r_task, ∀ ℓ : Fin (k + 2), ∀ S : Finset (Fin m), (S.card : ℝ) ≤ ρ_out * (m : ℝ) →
    ∑ j ∈ S, multihopPullbackVec σ_hid σ_out ω a ℓ j ^ 2 ≤
      33 * subsetEntropy ρ_out * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2)

/-- Sample-averaged `L^2` input energy corollary extracted directly from `multihopMultiClassGoodEvent`. -/
theorem multihopMultiClassGoodEvent_sample_avg_energy_le {k m d r_task N : ℕ}
    (μ : Fin r_task → Fin d → ℝ) {R_mu σ_1 σ_hid σ_out ρ_out R_X : ℝ}
    {ω : BareRandomEnsemble k m d r_task}
    (hω : multihopMultiClassGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω)
    (X : Fin N → Fin d → ℝ)
    (hX : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ R_X ^ 2) :
    (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (radMatrix m d σ_1 ω.1 *ᵥ X s) ≤
      (m : ℝ) * σ_1 ^ 2 * R_X ^ 2 ∧
    (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (radMatrix m d σ_1 ω.1 *ᵥ X s) ≤
      2 * (m : ℝ) * σ_1 ^ 2 * R_X ^ 2 := by
  have hle : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (radMatrix m d σ_1 ω.1 *ᵥ X s) ≤
      (m : ℝ) * σ_1 ^ 2 * R_X ^ 2 := by
    have hsum : ∑ s : Fin N, vecNormSq (radMatrix m d σ_1 ω.1 *ᵥ X s) ≤
        ((m : ℝ) * σ_1 ^ 2) * ∑ s : Fin N, vecNormSq (X s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => hω.2.2.1 (X s)
    calc (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (radMatrix m d σ_1 ω.1 *ᵥ X s)
        ≤ (1 / (N : ℝ)) * (((m : ℝ) * σ_1 ^ 2) * ∑ s : Fin N, vecNormSq (X s)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((m : ℝ) * σ_1 ^ 2) * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s)) := by ring
      _ ≤ ((m : ℝ) * σ_1 ^ 2) * R_X ^ 2 := mul_le_mul_of_nonneg_left hX (by positivity)
      _ = (m : ℝ) * σ_1 ^ 2 * R_X ^ 2 := by ring
  refine ⟨hle, hle.trans ?_⟩
  nlinarith [show (0 : ℝ) ≤ (m : ℝ) * σ_1 ^ 2 * R_X ^ 2 by positivity]

/-! ## Section 2 — Class-Projection & Pair-Splitting Equivalences -/

private lemma centeredPullbackChain_succ' {m L : ℕ}
    (W_hid : Fin (L + 1) → Matrix (Fin m) (Fin m) ℝ) (v_top : Fin m → ℝ) (r : Fin (L + 1)) :
    centeredPullbackChain (fun j => W_hid j.succ) v_top r =
      centeredPullbackChain W_hid v_top r.succ := by
  have hrev : ∀ q : Fin (L + 1), centeredPullbackChain (fun j => W_hid j.succ) v_top q.rev =
      centeredPullbackChain W_hid v_top q.rev.succ := fun q => by
    induction q using Fin.induction with
    | zero =>
      rw [Fin.rev_zero, show (Fin.last L).succ = Fin.last (L + 1) from Fin.ext rfl,
        centeredPullbackChain_last, centeredPullbackChain_last]
    | succ s ih =>
      rw [Fin.rev_succ, centeredPullbackChain_step,
        show s.rev.castSucc.succ = s.rev.succ.castSucc from Fin.ext rfl,
        centeredPullbackChain_step]
      rw [Fin.rev_castSucc] at ih
      rw [ih]
  simpa using hrev r.rev

private lemma singlePullbackChain_eq_centered' {m : ℕ} (σ_hid σ_out : ℝ) :
    ∀ {n : ℕ} (ω : SingleChainEnsemble n m) (ℓ : Fin (n + 1)),
      singlePullbackChain σ_hid σ_out ω ℓ =
        centeredPullbackChain (fun j => radMatrix m m σ_hid (ω.1 j)) (radRow σ_out ω.2) ℓ
  | 0, ω, ℓ => by fin_cases ℓ; exact (centeredPullbackChain_last _ _).symm
  | n + 1, ω, ℓ => by
    induction ℓ using Fin.cases with
    | zero =>
      change meanZeroProj ((radMatrix m m σ_hid (ω.1 0))ᵀ *ᵥ
        singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 0) = _
      rw [singlePullbackChain_eq_centered' σ_hid σ_out (singleSplitBottom ω).2 0]
      dsimp [singleSplitBottom]
      rw [centeredPullbackChain_succ' (fun j => radMatrix m m σ_hid (ω.1 j)) (radRow σ_out ω.2) 0,
        show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from Fin.ext rfl,
        centeredPullbackChain_step]
    | succ r =>
      change singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 r = _
      rw [singlePullbackChain_eq_centered' σ_hid σ_out (singleSplitBottom ω).2 r]
      dsimp [singleSplitBottom]
      exact centeredPullbackChain_succ' (fun j => radMatrix m m σ_hid (ω.1 j)) (radRow σ_out ω.2) r

private def bareProjectClass {k m d r_task : ℕ} (a : Fin r_task)
    (ω : BareRandomEnsemble k m d r_task) : BareRandomEnsemble k m d 1 :=
  (ω.1, ω.2.1, fun _ => ω.2.2 a)

private def bareSplitClass {k m d r_task : ℕ} (a : Fin r_task) :
    BareRandomEnsemble k m d r_task ≃
      BareRandomEnsemble k m d 1 × ({ j : Fin r_task // j ≠ a } → RadVec m) where
  toFun ω := (bareProjectClass a ω, fun j => ω.2.2 j.1)
  invFun p := (p.1.1, p.1.2.1, fun j => if h : j = a then p.1.2.2 0 else p.2 ⟨j, h⟩)
  left_inv ω := Prod.ext rfl (Prod.ext rfl (funext fun j => by by_cases h : j = a <;> simp [h, bareProjectClass]))
  right_inv p := Prod.ext
    (Prod.ext rfl (Prod.ext rfl (funext fun z => by fin_cases z; simp [bareProjectClass])))
    (funext fun j => by simp [j.2])

private def bareSplitPair {k m d r_task : ℕ} {a b : Fin r_task} (hab : a ≠ b) :
    BareRandomEnsemble k m d r_task ≃
      PairChainEnsemble (k + 1) m ×
        ((Fin m → RadVec d) × ({ j : Fin r_task // j ≠ a ∧ j ≠ b } → RadVec m)) where
  toFun ω := ((ω.2.1, (ω.2.2 a, ω.2.2 b)), (ω.1, fun j => ω.2.2 j.1))
  invFun p := (p.2.1, p.1.1, fun j =>
    if ha : j = a then p.1.2.1 else if hb : j = b then p.1.2.2 else p.2.2 ⟨j, ha, hb⟩)
  left_inv ω := Prod.ext rfl (Prod.ext rfl (funext fun j => by
    by_cases ha : j = a
    · simp [ha]
    · by_cases hb : j = b
      · subst hb; simp [hab.symm]
      · simp [ha, hb]))
  right_inv p := by
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) (Prod.ext rfl (funext fun j => ?_))
    · simp
    · simp [hab.symm]
    · simp [j.2.1, j.2.2]

/-! ## Section 3 — Multi-Class Arbitrary-Depth Concentration & Spectral Ignition -/

/-- **General Multi-Class (`r_task ≥ 1`, `C = r_task + 1 ≥ 2`) Arbitrary-Depth (`L = k + 2 ≥ 2`)
`$t = 0$` Pullback Concentration** at `N`-, `d`-, `ε_goal`-free critical width
`multihopMultiClassCriticalWidth k r_task ρ_out δ`. -/
theorem multihopMultiClassGoodEvent_prob {k m d r_task : ℕ} (hd : 0 < d) (hr_task : 1 ≤ r_task)
    (μ : Fin r_task → Fin d → ℝ) {R_mu σ_1 σ_hid σ_out ρ_out δ : ℝ}
    (hR_mu : 0 ≤ R_mu) (hσ_1 : 0 ≤ σ_1) (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hμ : ∀ a : Fin r_task, vecNormSq (μ a) ≤ R_mu ^ 2)
    (hm_crit : multihopMultiClassCriticalWidth k r_task ρ_out δ ≤ m) :
    1 - δ ≤ unifProb (fun ω : BareRandomEnsemble k m d r_task =>
      multihopMultiClassGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω) := by
  classical
  have hr_pos_nat : 0 < r_task := lt_of_lt_of_le Nat.zero_lt_one hr_task
  by_cases hr1 : r_task ≤ 1
  · have hr_eq : r_task = 1 := Nat.le_antisymm hr1 hr_task
    have hm_single : multihopCriticalWidth k ρ_out δ ≤ m := by
      simpa [multihopMultiClassCriticalWidth, hr1] using hm_crit
    let a0 : Fin r_task := ⟨0, hr_pos_nat⟩
    have ha_eq : ∀ a : Fin r_task, a = a0 := fun a => Fin.ext (by omega)
    have hprob0 := multihopGoodEvent_prob hd (μ a0) hR_mu hσ_1 hσ_hid hσ_out
      hρ0 hρ1 hδ0 hδ1 (hμ a0) hm_single
    have hproj_eq :
        unifProb (fun ω : BareRandomEnsemble k m d r_task =>
          multihopGoodEvent (μ a0) R_mu σ_1 σ_hid σ_out ρ_out (bareProjectClass a0 ω)) =
        unifProb (fun c : BareRandomEnsemble k m d 1 =>
          multihopGoodEvent (μ a0) R_mu σ_1 σ_hid σ_out ρ_out c) :=
      unifProb_equiv_fst_eq (bareSplitClass a0)
        (fun c => multihopGoodEvent (μ a0) R_mu σ_1 σ_hid σ_out ρ_out c)
    refine hprob0.trans (hproj_eq.symm.trans_le (unifProb_mono fun ω h0 => ?_))
    have : Subsingleton (Fin r_task) := by rw [hr_eq]; infer_instance
    refine ⟨h0.1,
      fun a => by rw [ha_eq a]; exact h0.2.1,
      fun x => multihopW1_mulVec_normSq_le_self hd hσ_1 ω x,
      fun a => by rw [ha_eq a]; exact h0.2.2.1,
      fun a ℓ => by rw [ha_eq a]; exact h0.2.2.2.1 ℓ,
      fun a b hab _ => absurd (Subsingleton.elim a b) hab,
      fun a ℓ => by rw [ha_eq a]; exact h0.2.2.2.2.1 ℓ,
      fun a ℓ S hS => by rw [ha_eq a]; exact h0.2.2.2.2.2 ℓ S hS⟩
  have hr_pos : (0 : ℝ) < (r_task : ℝ) := Nat.cast_pos.mpr hr_pos_nat
  have hr_ge1 : (1 : ℝ) ≤ (r_task : ℝ) := Nat.one_le_cast.mpr hr_task
  have hm_crit' : max (multihopCriticalWidth k ρ_out (δ / (2 * (r_task : ℝ))))
      (Nat.ceil (14400 * ((k : ℝ) + 1) * (r_task : ℝ) ^ 2 *
        Real.log (2 * (r_task : ℝ) ^ 2 * ((k : ℝ) + 2) * (6 * ((k : ℝ) + 1) + 8) / δ)) + 1) ≤ m := by
    simpa [multihopMultiClassCriticalWidth, hr1] using hm_crit
  have hm_single : multihopCriticalWidth k ρ_out (δ / (2 * (r_task : ℝ))) ≤ m :=
    le_trans (le_max_left _ _) hm_crit'
  have hm_pair_nat : Nat.ceil (14400 * ((k : ℝ) + 1) * (r_task : ℝ) ^ 2 *
      Real.log (2 * (r_task : ℝ) ^ 2 * ((k : ℝ) + 2) * (6 * ((k : ℝ) + 1) + 8) / δ)) + 1 ≤ m :=
    le_trans (le_max_right _ _) hm_crit'
  have hm : 0 < m := lt_of_lt_of_le (Nat.succ_pos _) hm_pair_nat
  have hm_pair : 14400 * ((k : ℝ) + 1) * (r_task : ℝ) ^ 2 *
      Real.log (2 * (r_task : ℝ) ^ 2 * ((k : ℝ) + 2) * (6 * ((k : ℝ) + 1) + 8) / δ) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hm_pair_nat)
  let δ_s : ℝ := δ / (2 * (r_task : ℝ))
  have hδs0 : 0 < δ_s := div_pos hδ0 (by positivity)
  have hδs1 : δ_s < 1 := by
    dsimp [δ_s]; rw [div_lt_one (by positivity)]; linarith
  let BadSingle : BareRandomEnsemble k m d r_task → Prop := fun ω =>
    ∃ a : Fin r_task, ¬ multihopGoodEvent (μ a) R_mu σ_1 σ_hid σ_out ρ_out (bareProjectClass a ω)
  let BadOff : BareRandomEnsemble k m d r_task → Prop := fun ω =>
    ∃ a : Fin r_task, ∃ b : Fin r_task, a ≠ b ∧
      ¬ ∀ ℓ : Fin (k + 2),
        |multihopPullbackVec σ_hid σ_out ω a ℓ ⬝ᵥ multihopPullbackVec σ_hid σ_out ω b ℓ| ≤
          (1 / (6 * (r_task : ℝ))) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2
  have hcov : ∀ ω : BareRandomEnsemble k m d r_task,
      ¬ multihopMultiClassGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω →
      BadSingle ω ∨ BadOff ω := by
    intro ω hnot; by_contra hgood
    dsimp only [BadSingle, BadOff] at hgood; push Not at hgood
    obtain ⟨hS, hO⟩ := hgood
    let a0 : Fin r_task := ⟨0, hr_pos_nat⟩
    refine hnot ⟨(hS a0).1, fun a => (hS a).2.1,
      fun x => multihopW1_mulVec_normSq_le_self hd hσ_1 ω x,
      fun a => (hS a).2.2.1, fun a => (hS a).2.2.2.1, hO,
      fun a => (hS a).2.2.2.2.1, fun a => (hS a).2.2.2.2.2⟩
  have hpSingle : unifProb BadSingle ≤ δ / 2 := by
    have hper : ∀ a : Fin r_task,
        unifProb (fun ω : BareRandomEnsemble k m d r_task =>
          ¬ multihopGoodEvent (μ a) R_mu σ_1 σ_hid σ_out ρ_out (bareProjectClass a ω)) ≤ δ_s := fun a => by
      have h1 := multihopGoodEvent_prob hd (μ a) hR_mu hσ_1 hσ_hid hσ_out hρ0 hρ1 hδs0 hδs1
        (hμ a) hm_single
      have h2 : unifProb (fun c : BareRandomEnsemble k m d 1 =>
          ¬ multihopGoodEvent (μ a) R_mu σ_1 σ_hid σ_out ρ_out c) ≤ δ_s := by
        rw [unifProb_compl]; linarith
      simpa [bareSplitClass] using
        (unifProb_equiv_fst_eq (bareSplitClass a)
          (fun c => ¬ multihopGoodEvent (μ a) R_mu σ_1 σ_hid σ_out ρ_out c)).trans_le h2
    exact (unifProb_exists_fin_mul_le _ hper).trans_eq (by
      dsimp [δ_s]; field_simp [hr_pos.ne'])
  have hpOff : unifProb BadOff ≤ δ / 2 := by
    set A : ℝ := 2 * (r_task : ℝ) ^ 2 * ((k : ℝ) + 2) * (6 * ((k : ℝ) + 1) + 8)
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hexp : Real.exp (-((m : ℝ) / (14400 * ((k : ℝ) + 1) * (r_task : ℝ) ^ 2))) ≤ δ / A := by
      have hdiv : Real.log (A / δ) ≤ (m : ℝ) / (14400 * ((k : ℝ) + 1) * (r_task : ℝ) ^ 2) :=
        (le_div_iff₀ (by positivity : 0 < 14400 * ((k : ℝ) + 1) * (r_task : ℝ) ^ 2)).mpr
          (hm_pair.trans_eq' (by dsimp [A]; ring))
      exact (Real.exp_le_exp.mpr (neg_le_neg hdiv)).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (div_pos hA_pos hδ0), inv_div])
    have hpair : ∀ a b : Fin r_task,
        unifProb (fun ω : BareRandomEnsemble k m d r_task => a ≠ b ∧
          ¬ ∀ ℓ : Fin (k + 2),
            |multihopPullbackVec σ_hid σ_out ω a ℓ ⬝ᵥ multihopPullbackVec σ_hid σ_out ω b ℓ| ≤
              (1 / (6 * (r_task : ℝ))) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2) ≤
          δ / (2 * (r_task : ℝ) ^ 2) := fun a b => by
      by_cases hab : a = b
      · rw [unifProb_eq_zero_of_false fun _ h => h.1 hab]; positivity
      · let BadP : PairChainEnsemble (k + 1) m → Prop := fun c =>
          ¬ ∀ ℓ : Fin (k + 2),
            |pairPullbackLeft σ_hid σ_out c ℓ ⬝ᵥ pairPullbackRight σ_hid σ_out c ℓ| ≤
              (1 / (6 * (r_task : ℝ))) * σ_hid ^ (2 * ((k + 1) - ℓ.val)) * σ_out ^ 2
        have hsub : unifProb (fun ω : BareRandomEnsemble k m d r_task => a ≠ b ∧
            ¬ ∀ ℓ : Fin (k + 2),
              |multihopPullbackVec σ_hid σ_out ω a ℓ ⬝ᵥ multihopPullbackVec σ_hid σ_out ω b ℓ| ≤
                (1 / (6 * (r_task : ℝ))) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2) ≤
            unifProb (fun ω : BareRandomEnsemble k m d r_task => BadP (bareSplitPair hab ω).1) :=
          unifProb_mono fun ω h => by
            intro hall; apply h.2; intro ℓ
            have hℓ := hall ℓ
            dsimp [pairPullbackLeft, pairPullbackRight, bareSplitPair] at hℓ
            rw [singlePullbackChain_eq_centered', singlePullbackChain_eq_centered'] at hℓ
            exact hℓ
        rw [unifProb_equiv_fst_eq (bareSplitPair hab) BadP] at hsub
        have hmgf := pairChain_offdiag_all_hops_prob hm (n := k + 1) (L_tot := k + 1)
          le_rfl (Nat.succ_pos k) hr_task hσ_hid hσ_out
        have hmgf' : unifProb BadP ≤
            ((k : ℝ) + 2) * (6 * ((k : ℝ) + 1) + 8) *
              Real.exp (-((m : ℝ) / (14400 * ((k : ℝ) + 1) * (r_task : ℝ) ^ 2))) := by
          refine hmgf.trans_eq ?_
          push_cast; ring
        exact (hsub.trans hmgf').trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq
          (by dsimp [A]; field_simp [hr_pos.ne']))
    exact (unifProb_exists_fin_mul_le _ fun a =>
      unifProb_exists_fin_mul_le _ fun b => hpair a b).trans_eq (by
        field_simp [hr_pos.ne'])
  have hnot_δ : unifProb (fun ω : BareRandomEnsemble k m d r_task =>
      ¬ multihopMultiClassGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω) ≤ δ := by
    linarith [unifProb_mono hcov, unifProb_or_le BadSingle BadOff]
  rw [unifProb_compl] at hnot_δ
  linarith

/-- **Multi-Class Arbitrary-Depth Pullback Gram Coercivity, `.PosDef`, and Determinant Floor**:
Via Gershgorin diagonal dominance (`1/2 - (r_task - 1)/(6 r_task) ≥ 1/3`), every layer
`ℓ : Fin (k + 2)` of `multihopPullbackGram σ_hid σ_out ω ℓ` is Hermitian, `(1/3)`-coercive,
strictly positive definite, and has determinant at least
`((1/3) * σ_hid^{2(k+1-ℓ)} * σ_out^2) ^ r_task`. -/
theorem multihopMultiClassGoodEvent_gram_coercive_and_posDef {k m d r_task : ℕ}
    (hr_task : 1 ≤ r_task) (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    {ω : BareRandomEnsemble k m d r_task}
    (hω : multihopMultiClassGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω)
    (ℓ : Fin (k + 2)) :
    let G_ℓ : Matrix (Fin r_task) (Fin r_task) ℝ := multihopPullbackGram σ_hid σ_out ω ℓ
    G_ℓ.IsHermitian ∧
    (∀ u : Fin r_task → ℝ,
      (1 / 3 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2 * (u ⬝ᵥ u) ≤ quadForm G_ℓ u) ∧
    G_ℓ.PosDef ∧
    ((1 / 3 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2) ^ r_task ≤ G_ℓ.det := by
  intro G_ℓ
  set S_ℓ : ℝ := σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2
  have hS_pos : 0 < S_ℓ := mul_pos (pow_pos hσ_hid _) (sq_pos_of_pos hσ_out)
  have hdiag : ∀ a : Fin r_task, (1 / 2 : ℝ) * S_ℓ ≤ G_ℓ a a := fun a => by
    simpa [G_ℓ, S_ℓ, multihopPullbackGram, vecNormSq, dotProduct, sq, mul_assoc] using
      (hω.2.2.2.2.1 a ℓ).1
  have hoff : ∀ a b : Fin r_task, a ≠ b → |G_ℓ a b| ≤ ((1 / 6 : ℝ) * S_ℓ) / (r_task : ℝ) :=
    fun a b hab => by
      have h1 := hω.2.2.2.2.2.1 a b hab ℓ
      exact h1.trans_eq (by dsimp [S_ℓ]; ring)
  have hres := gershgorin_gram_coercive_and_posDef hr_task G_ℓ
    (by ext a b; simp [G_ℓ, multihopPullbackGram, dotProduct_comm])
    (c_diag := (1 / 2 : ℝ) * S_ℓ) (c_off := (1 / 6 : ℝ) * S_ℓ)
    (by positivity) (by nlinarith) hdiag hoff
  have hgap : (1 / 2 : ℝ) * S_ℓ - (1 / 6 : ℝ) * S_ℓ = (1 / 3 : ℝ) * S_ℓ := by ring
  rw [hgap] at hres
  refine ⟨hres.1, fun u => ?_, hres.2.2.1, ?_⟩
  · simpa [quadForm, S_ℓ, mul_assoc] using hres.2.1 u
  · simpa [S_ℓ, mul_assoc] using hres.2.2.2

end
end Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition
