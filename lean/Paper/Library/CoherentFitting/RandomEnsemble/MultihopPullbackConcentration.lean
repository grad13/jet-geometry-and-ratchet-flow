module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopProductMGF
public import Paper.Library.CoherentFitting.RandomEnsemble.SubsetEnergyTails
public import Paper.Library.CoherentFitting.RandomEnsemble.SquareOperatorNorm
public import Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
public import Paper.Library.CoherentFitting.RandomEnsemble.SharpOpNormFour
public import Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra

/-!
# `Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration` — Arbitrary-Depth `$t = 0$` Concentration

Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0` calculus / limits / `MeasureTheory`) `$t = 0$`
multi-hop Rademacher pullback concentration across `L = k + 2 ≥ 2` (`∀ k : ℕ`, `r_task = 1`):
`multihopGoodEvent`, `multihopCriticalWidth`, `multihopGoodEvent_prob`, and `multihopGoodEvent_consequences`.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg sq_vecNorm)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
open Paper.Library.CoherentFitting.RandomEnsemble.SquareOperatorNorm
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopProductMGF
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopMGFPrimitives
  (unifProb_eq_zero_of_false unifProb_equiv_fst_eq)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (BareRandomEnsemble)
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel (simMultiBareInit)
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (pairing)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Multihop Good Event, Deterministic `W₁` Bound & Critical Width -/

/-- Deterministic Layer-1 energy bound `vecNormSq (multihopW1 σ_1 ω *ᵥ μ) ≤ m σ_1² R_mu²`. -/
theorem multihopW1_mulVec_normSq_le {k m d : ℕ} (hd : 0 < d) (μ : Fin d → ℝ)
    {R_mu σ_1 : ℝ} (hR_mu : 0 ≤ R_mu) (hσ_1 : 0 ≤ σ_1) (hμ : vecNormSq μ ≤ R_mu ^ 2)
    (ω : BareRandomEnsemble k m d 1) :
    vecNormSq (multihopW1 σ_1 ω *ᵥ μ) ≤ (m : ℝ) * σ_1 ^ 2 * R_mu ^ 2 := by
  let ω0 : BareRandomEnsemble 0 m d 1 := (ω.1, (fun _ => ω.2.1 0, ω.2.2))
  simpa [multihopW1, simW1] using simW1_mulVec_normSq_le hd (fun _ : Fin 1 => μ) hR_mu hσ_1 (fun _ => hμ) ω0 0

/-- Arbitrary-depth (`L = k + 2 ≥ 2`) `$t = 0$` multi-hop Rademacher pullback good event. -/
def multihopGoodEvent {k m d : ℕ} (μ : Fin d → ℝ) (R_mu σ_1 σ_hid σ_out ρ_out : ℝ)
    (ω : BareRandomEnsemble k m d 1) : Prop :=
  (∀ ℓ : Fin (k + 1), isOpNormLeFour σ_hid (multihopHiddenW σ_hid ω ℓ)) ∧
  vecNormSq (multihopW1 σ_1 ω *ᵥ μ) ≤ (m : ℝ) * σ_1 ^ 2 * R_mu ^ 2 ∧
  |∑ i : Fin m, multihopWOut σ_out ω 0 i| ≤ (1 / 20 : ℝ) * σ_out * Real.sqrt (m : ℝ) ∧
  (∀ ℓ : Fin (k + 2),
    (1 / 2 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2 ≤ vecNormSq (multihopPullbackVec σ_hid σ_out ω 0 ℓ) ∧
    vecNormSq (multihopPullbackVec σ_hid σ_out ω 0 ℓ) ≤ (3 / 2 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2) ∧
  (∀ ℓ : Fin (k + 1), |∑ j : Fin m, multihopRawPullbackVec σ_hid σ_out ω 0 ℓ.castSucc j| ≤
    Real.sqrt ((m : ℝ) / (400 * ((k : ℝ) + 1))) * σ_hid * vecNorm (multihopPullbackVec σ_hid σ_out ω 0 ℓ.succ)) ∧
  (∀ ℓ : Fin (k + 2), ∀ S : Finset (Fin m), (S.card : ℝ) ≤ ρ_out * (m : ℝ) →
    ∑ j ∈ S, multihopPullbackVec σ_hid σ_out ω 0 ℓ j ^ 2 ≤
      33 * subsetEntropy ρ_out * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2)

/-- Existence of a discrete width `m ≥ 17` clearing the uniform `e^{-2} m^{-3/2}` subset-energy tail. -/
lemma exists_multihop_tail_width (k : ℕ) (δ : ℝ) :
    ∃ m : ℕ, 17 ≤ m ∧
      8 * Real.exp (-2) * ((k : ℝ) + 1) / δ ≤ (m : ℝ) * Real.sqrt (m : ℝ) := by
  let m0 : ℕ := max 17 (Nat.ceil (8 * Real.exp (-2) * ((k : ℝ) + 1) / δ))
  refine ⟨m0, le_max_left _ _, ?_⟩
  have hm_ge : 8 * Real.exp (-2) * ((k : ℝ) + 1) / δ ≤ (m0 : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [m0]; exact_mod_cast le_max_right 17 _)
  have h1 : (1 : ℝ) ≤ (m0 : ℝ) := by
    exact_mod_cast le_trans (by decide : 1 ≤ 17) (le_max_left 17 _)
  have h1_sqrt : (1 : ℝ) ≤ Real.sqrt (m0 : ℝ) := by simpa using Real.sqrt_le_sqrt h1
  exact hm_ge.trans ((mul_one (m0 : ℝ)).symm.trans_le
    (mul_le_mul_of_nonneg_left h1_sqrt (Nat.cast_nonneg m0)))

open Classical in
/-- Minimal discrete width `m ≥ 17` satisfying `8 * exp (-2) * (k + 1) / δ ≤ m * √m` (zero `rpow`). -/
def multihopTailWidth (k : ℕ) (δ : ℝ) : ℕ :=
  Nat.find (exists_multihop_tail_width k δ)

open Classical in
lemma multihopTailWidth_spec (k : ℕ) (δ : ℝ) :
    17 ≤ multihopTailWidth k δ ∧
      8 * Real.exp (-2) * ((k : ℝ) + 1) / δ ≤
        (multihopTailWidth k δ : ℝ) * Real.sqrt (multihopTailWidth k δ : ℝ) :=
  Nat.find_spec (exists_multihop_tail_width k δ)

/-- Linear-in-`(k + 1)`, `ε_goal`- and `ρ_out`-free critical width for arbitrary-depth `$t = 0$`
concentration, using the uniform `e^{-2} m^{-3/2}` discrete subset-energy threshold. -/
def multihopCriticalWidth (k : ℕ) (_ρ_out δ : ℝ) : ℕ :=
  max (Nat.ceil (max
        (2880 * ((k : ℝ) + 1) * Real.log (4 * ((k : ℝ) + 2) * (3 * ((k : ℝ) + 1) + 4) / δ))
        (800 * ((k : ℝ) + 1) * Real.log (8 * ((k : ℝ) + 1) / δ))))
      (multihopTailWidth k δ) + 1

/-! ## Section 2 — Chain-Splitting Equivalences & Per-Event Exponential Tail Lemmas -/

private lemma centeredPullbackChain_congr_above {m L : ℕ} (W₁ W₂ : Fin L → Matrix (Fin m) (Fin m) ℝ)
    (v_top : Fin m → ℝ) (r : Fin (L + 1)) (hW : ∀ j : Fin L, r.val ≤ j.val → W₁ j = W₂ j) :
    centeredPullbackChain W₁ v_top r = centeredPullbackChain W₂ v_top r := by
  have hrev : ∀ q : Fin (L + 1), (∀ j : Fin L, q.rev.val ≤ j.val → W₁ j = W₂ j) →
      centeredPullbackChain W₁ v_top q.rev = centeredPullbackChain W₂ v_top q.rev := fun q => by
    induction q using Fin.induction with
    | zero => intro _; rw [Fin.rev_zero, centeredPullbackChain_last, centeredPullbackChain_last]
    | succ s ih =>
      intro hs; rw [Fin.rev_succ, centeredPullbackChain_step, centeredPullbackChain_step]
      have h_ih := ih fun j hj => hs j (by
        rw [Fin.rev_castSucc] at hj
        rw [Fin.rev_succ, Fin.val_castSucc]
        exact (Nat.le_succ _).trans hj)
      rw [Fin.rev_castSucc] at h_ih; rw [hs s.rev (by rw [Fin.rev_succ, Fin.val_castSucc]), h_ih]
  simpa using hrev r.rev (by simpa using hW)

private lemma centeredPullbackChain_succ {m L : ℕ}
    (W_hid : Fin (L + 1) → Matrix (Fin m) (Fin m) ℝ) (v_top : Fin m → ℝ) (r : Fin (L + 1)) :
    centeredPullbackChain (fun j => W_hid j.succ) v_top r = centeredPullbackChain W_hid v_top r.succ := by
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

private lemma singlePullbackChain_eq_centered {m : ℕ} (σ_hid σ_out : ℝ) :
    ∀ {n : ℕ} (ω : SingleChainEnsemble n m) (ℓ : Fin (n + 1)), singlePullbackChain σ_hid σ_out ω ℓ =
      centeredPullbackChain (fun j => radMatrix m m σ_hid (ω.1 j)) (radRow σ_out ω.2) ℓ
  | 0, ω, ℓ => by fin_cases ℓ; exact (centeredPullbackChain_last _ _).symm
  | n + 1, ω, ℓ => by
    induction ℓ using Fin.cases with
    | zero =>
      change meanZeroProj ((radMatrix m m σ_hid (ω.1 0))ᵀ *ᵥ
        singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 0) = _
      rw [singlePullbackChain_eq_centered σ_hid σ_out (singleSplitBottom ω).2 0]; dsimp [singleSplitBottom]
      rw [centeredPullbackChain_succ (fun j => radMatrix m m σ_hid (ω.1 j)) (radRow σ_out ω.2) 0,
        show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from Fin.ext rfl, centeredPullbackChain_step]
    | succ r =>
      change singlePullbackChain σ_hid σ_out (singleSplitBottom ω).2 r = _
      rw [singlePullbackChain_eq_centered σ_hid σ_out (singleSplitBottom ω).2 r]; dsimp [singleSplitBottom]
      exact centeredPullbackChain_succ (fun j => radMatrix m m σ_hid (ω.1 j)) (radRow σ_out ω.2) r

private abbrev BareHidRest (k m d : ℕ) (ℓ : Fin (k + 1)) : Type :=
  (Fin m → RadVec d) × ({ j : Fin (k + 1) // j ≠ ℓ } → Fin m → RadVec m) × (Fin 1 → RadVec m)

private def bareSplitHid {k m d : ℕ} (ℓ : Fin (k + 1)) :
    BareRandomEnsemble k m d 1 ≃ (Fin m → RadVec m) × BareHidRest k m d ℓ :=
  ⟨fun ω => (ω.2.1 ℓ, (ω.1, (fun j => ω.2.1 j.1), ω.2.2)),
   fun p => (p.2.1, (fun j => if h : j = ℓ then p.1 else p.2.2.1 ⟨j, h⟩), p.2.2.2),
   fun _ => Prod.ext rfl (Prod.ext (funext fun j => by by_cases h : j = ℓ <;> simp [h]) rfl),
   fun _ => Prod.ext (by simp) (Prod.ext rfl (Prod.ext (funext fun j => by simp [j.2]) rfl))⟩

private def bareSplitTop {k m d : ℕ} :
    BareRandomEnsemble k m d 1 ≃ RadVec m × ((Fin m → RadVec d) × (Fin (k + 1) → Fin m → RadVec m)) :=
  ⟨fun ω => (ω.2.2 0, (ω.1, ω.2.1)), fun p => (p.2.1, p.2.2, fun _ => p.1),
   fun _ => Prod.ext rfl (Prod.ext rfl (funext fun a => by fin_cases a; rfl)), fun _ => rfl⟩

private def bareSplitChain {k m d : ℕ} :
    BareRandomEnsemble k m d 1 ≃ SingleChainEnsemble (k + 1) m × (Fin m → RadVec d) :=
  ⟨fun ω => ((ω.2.1, ω.2.2 0), ω.1), fun p => (p.2, p.1.1, fun _ => p.1.2),
   fun _ => Prod.ext rfl (Prod.ext rfl (funext fun a => by fin_cases a; rfl)), fun _ => rfl⟩

private def bareUpperPullback {k m d : ℕ} (σ_hid σ_out : ℝ) (ℓ : Fin (k + 1)) (p : BareHidRest k m d ℓ) : Fin m → ℝ :=
  multihopPullbackVec σ_hid σ_out ((bareSplitHid ℓ).symm (fun _ _ => true, p)) 0 ℓ.succ

private lemma multihopPullbackVec_succ_eq_upper {k m d : ℕ} (σ_hid σ_out : ℝ)
    (ℓ : Fin (k + 1)) (ω : BareRandomEnsemble k m d 1) :
    multihopPullbackVec σ_hid σ_out ω 0 ℓ.succ =
      bareUpperPullback σ_hid σ_out ℓ (bareSplitHid ℓ ω).2 := by
  refine centeredPullbackChain_congr_above _ _ _ ℓ.succ fun j hj => ?_
  have hne : j ≠ ℓ := fun h => by subst h; exact Nat.not_succ_le_self _ hj
  simp [multihopHiddenW, bareSplitHid, hne]

private lemma multihopRawPullbackVec_castSucc_eq {k m d : ℕ} (σ_hid σ_out : ℝ)
    (ℓ : Fin (k + 1)) (ω : BareRandomEnsemble k m d 1) :
    multihopRawPullbackVec σ_hid σ_out ω 0 ℓ.castSucc =
      (radMatrix m m σ_hid (bareSplitHid ℓ ω).1)ᵀ *ᵥ bareUpperPullback σ_hid σ_out ℓ (bareSplitHid ℓ ω).2 := by
  rw [← multihopPullbackVec_succ_eq_upper]; simp [multihopRawPullbackVec, multihopHiddenW, bareSplitHid]

private lemma meanZeroProj_subset_energy_le {m : ℕ} (hm : 0 < m) (r : Fin m → ℝ)
    {ρ_out : ℝ} (S : Finset (Fin m)) (hS : (S.card : ℝ) ≤ ρ_out * (m : ℝ)) :
    ∑ j ∈ S, meanZeroProj r j ^ 2 ≤ 2 * (∑ j ∈ S, r j ^ 2) + 2 * ρ_out * ((∑ j : Fin m, r j) ^ 2 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set m_r : ℝ := (∑ j : Fin m, r j) / (m : ℝ)
  have hpt : ∀ j ∈ S, meanZeroProj r j ^ 2 ≤ 2 * r j ^ 2 + 2 * m_r ^ 2 := fun j _ => by
    change (r j - m_r) ^ 2 ≤ 2 * r j ^ 2 + 2 * m_r ^ 2; nlinarith [sq_nonneg (r j + m_r)]
  have hsum : ∑ j ∈ S, meanZeroProj r j ^ 2 ≤ 2 * (∑ j ∈ S, r j ^ 2) + 2 * (S.card : ℝ) * m_r ^ 2 :=
    (Finset.sum_le_sum hpt).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring)
  refine hsum.trans (add_le_add le_rfl ?_)
  rw [show m_r ^ 2 = ((∑ j : Fin m, r j) ^ 2 / (m : ℝ)) / (m : ℝ) by
    dsimp [m_r]; rw [div_pow, div_div, sq (m : ℝ)]]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS zero_le_two)
    (by positivity)).trans_eq (by field_simp [hm_pos.ne'])

private lemma topLayer_subset_energy_le {m : ℕ} (hm : 0 < m) {σ_out ρ_out : ℝ}
    (hρ0 : 0 ≤ ρ_out) (w_out : RadVec m)
    (hsum : |∑ i : Fin m, radRow σ_out w_out i| ≤ (1 / 20 : ℝ) * σ_out * Real.sqrt (m : ℝ))
    (S : Finset (Fin m)) (hS : (S.card : ℝ) ≤ ρ_out * (m : ℝ)) :
    ∑ j ∈ S, meanZeroProj (radRow σ_out w_out) j ^ 2 ≤ 3 * ρ_out * σ_out ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsq_m : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  set w := radRow σ_out w_out
  have hw_S : ∑ j ∈ S, w j ^ 2 ≤ ρ_out * σ_out ^ 2 :=
    ((Finset.sum_le_sum fun j _ => show w j ^ 2 ≤ σ_out ^ 2 / (m : ℝ) by
      dsimp [w, radRow]; rw [mul_pow, radSign_sq, one_mul, div_pow, hsq_m]).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq (by field_simp [hm_pos.ne']))
  have hm_bd : (∑ i : Fin m, w i) ^ 2 / (m : ℝ) ≤ (1 / 400 : ℝ) * σ_out ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hsum 2
    rw [sq_abs, mul_pow, mul_pow, hsq_m] at h1
    exact (div_le_div_of_nonneg_right h1 hm_pos.le).trans_eq (by field_simp [hm_pos.ne']; ring)
  have hbase := (meanZeroProj_subset_energy_le hm w S hS).trans
    (add_le_add (mul_le_mul_of_nonneg_left hw_S zero_le_two)
      (mul_le_mul_of_nonneg_left hm_bd (by positivity)))
  exact hbase.trans (by
    rw [show 2 * (ρ_out * σ_out ^ 2) + 2 * ρ_out * ((1 / 400 : ℝ) * σ_out ^ 2) =
        (401 / 200 : ℝ) * (ρ_out * σ_out ^ 2) by ring, mul_assoc 3]
    exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hρ0 (sq_nonneg σ_out)))

private lemma castSucc_subset_energy_le {k m d : ℕ} (hm : 0 < m) {σ_hid σ_out ρ_out : ℝ}
    (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1) (ω : BareRandomEnsemble k m d 1) (ℓ : Fin (k + 1))
    (hnext : vecNormSq (multihopPullbackVec σ_hid σ_out ω 0 ℓ.succ) ≤
      (3 / 2 : ℝ) * σ_hid ^ (2 * (k - ℓ.val)) * σ_out ^ 2)
    (hsum : |∑ j : Fin m, multihopRawPullbackVec σ_hid σ_out ω 0 ℓ.castSucc j| ≤
      Real.sqrt ((m : ℝ) / (400 * ((k : ℝ) + 1))) * σ_hid * vecNorm (multihopPullbackVec σ_hid σ_out ω 0 ℓ.succ))
    (S : Finset (Fin m)) (hS : (S.card : ℝ) ≤ ρ_out * (m : ℝ))
    (hraw : ∑ j ∈ S, multihopRawPullbackVec σ_hid σ_out ω 0 ℓ.castSucc j ^ 2 ≤
      10 * subsetEntropy ρ_out * σ_hid ^ 2 * ((3 / 2 : ℝ) * σ_hid ^ (2 * (k - ℓ.val)) * σ_out ^ 2)) :
    ∑ j ∈ S, multihopPullbackVec σ_hid σ_out ω 0 ℓ.castSucc j ^ 2 ≤
      33 * subsetEntropy ρ_out * σ_hid ^ (2 * (k + 1 - ℓ.castSucc.val)) * σ_out ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpow : σ_hid ^ (2 * (k + 1 - ℓ.val)) = σ_hid ^ 2 * σ_hid ^ (2 * (k - ℓ.val)) := by
    rw [show 2 * (k + 1 - ℓ.val) = 2 + 2 * (k - ℓ.val) by omega, pow_add]
  set scaleSq : ℝ := σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2
  have hscale_eq : σ_hid ^ 2 * ((3 / 2 : ℝ) * σ_hid ^ (2 * (k - ℓ.val)) * σ_out ^ 2) =
      (3 / 2 : ℝ) * scaleSq := by dsimp [scaleSq]; rw [hpow]; ring
  set r := multihopRawPullbackVec σ_hid σ_out ω 0 ℓ.castSucc
  have hsum_bd : (∑ j : Fin m, r j) ^ 2 / (m : ℝ) ≤ (3 / 2 : ℝ) * scaleSq := by
    have hk1_ge : (1 : ℝ) ≤ 400 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hsum 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_vecNorm,
      mul_assoc ((m : ℝ) / (400 * ((k : ℝ) + 1)))] at h1
    have h2 : (∑ j : Fin m, r j) ^ 2 ≤ (m : ℝ) * ((3 / 2 : ℝ) * scaleSq) := by
      calc (∑ j : Fin m, r j) ^ 2
          ≤ ((m : ℝ) / (400 * ((k : ℝ) + 1))) *
              (σ_hid ^ 2 * vecNormSq (multihopPullbackVec σ_hid σ_out ω 0 ℓ.succ)) := h1
        _ ≤ (m : ℝ) * (σ_hid ^ 2 * vecNormSq (multihopPullbackVec σ_hid σ_out ω 0 ℓ.succ)) :=
            mul_le_mul_of_nonneg_right (div_le_self hm_pos.le hk1_ge)
              (mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _))
        _ ≤ (m : ℝ) * (σ_hid ^ 2 * ((3 / 2 : ℝ) * σ_hid ^ (2 * (k - ℓ.val)) * σ_out ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnext (sq_nonneg _)) hm_pos.le
        _ = (m : ℝ) * ((3 / 2 : ℝ) * scaleSq) := by rw [hscale_eq]
    exact (div_le_div_of_nonneg_right h2 hm_pos.le).trans_eq (by field_simp [hm_pos.ne'])
  have hraw' : ∑ j ∈ S, r j ^ 2 ≤ 15 * subsetEntropy ρ_out * scaleSq :=
    hraw.trans_eq (by rw [mul_assoc (10 * subsetEntropy ρ_out), hscale_eq]; ring)
  have hscale_nn : 0 ≤ scaleSq := mul_nonneg (by rw [pow_mul]; positivity) (sq_nonneg _)
  have htot := (meanZeroProj_subset_energy_le hm r S hS).trans
    (add_le_add (mul_le_mul_of_nonneg_left hraw' zero_le_two)
      (mul_le_mul_of_nonneg_left hsum_bd (by positivity)))
  rw [Fin.val_castSucc, mul_assoc (33 * subsetEntropy ρ_out), multihopPullbackVec_eq_meanZeroProj_raw]
  exact htot.trans (by
    rw [show 2 * (15 * subsetEntropy ρ_out * scaleSq) + 2 * ρ_out * ((3 / 2 : ℝ) * scaleSq) =
        (30 * subsetEntropy ρ_out + 3 * ρ_out) * scaleSq by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [le_subsetEntropy hρ0 hρ1]) hscale_nn)

private lemma radMatrix_colSum_abs_gt_tail_le {k m : ℕ} (hm : 0 < m)
    {σ_hid : ℝ} (hσ_hid : 0 < σ_hid) (u : Fin m → ℝ) :
    unifProb (fun w : Fin m → RadVec m => Real.sqrt ((m : ℝ) / (400 * ((k : ℝ) + 1))) * σ_hid *
      vecNorm u < |∑ j : Fin m, ((radMatrix m m σ_hid w)ᵀ *ᵥ u) j|) ≤
        2 * Real.exp (-((m : ℝ) / (800 * ((k : ℝ) + 1)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  by_cases hu : vecNormSq u = 0
  · have hu0 : u = 0 := funext fun i => sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hu i (Finset.mem_univ i))
    rw [unifProb_eq_zero_of_false fun w => by simp [hu0, vecNorm, vecNormSq]]; positivity
  · have hu_pos : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu)
    let τ : ℝ := Real.sqrt ((m : ℝ) / (400 * ((k : ℝ) + 1))) * σ_hid * vecNorm u
    have hdot : ∀ w : Fin m → RadVec m,
        ∑ j : Fin m, ((radMatrix m m σ_hid w)ᵀ *ᵥ u) j =
          u ⬝ᵥ (radMatrix m m σ_hid w *ᵥ fun _ => 1) := fun w => by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, mul_one, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hprob := (unifProb_mono fun w (hw : τ < _) => by rw [← hdot]; exact hw.le).trans
      (radMatrix_bilinear_tail_le hm hσ_hid (mul_pos hu_pos hm_pos)
        (by dsimp [τ, vecNorm]; positivity) u (fun _ => 1) (by unfold vecNormSq; simp))
    have hexp : -((m : ℝ) * τ ^ 2 / (2 * σ_hid ^ 2 * (vecNormSq u * (m : ℝ)))) =
        -((m : ℝ) / (800 * ((k : ℝ) + 1))) := by
      dsimp [τ]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_vecNorm]
      field_simp [hm_pos.ne', hk1_pos.ne', hσ_hid.ne', hu_pos.ne']
      ring
    exact hprob.trans_eq (congrArg (fun x => 2 * Real.exp x) hexp)

private lemma exp_neg_le_div_of_log_le {a δ m_r : ℝ} (ha : 0 < a) (hδ0 : 0 < δ)
    (hle : Real.log (a / δ) ≤ m_r) : Real.exp (-m_r) ≤ δ / a :=
  (Real.exp_le_exp.mpr (neg_le_neg hle)).trans_eq
    (by rw [Real.exp_neg, Real.exp_log (div_pos ha hδ0), inv_div])

/-! ## Section 3 — Arbitrary-Depth `multihopGoodEvent_prob` & `multihopGoodEvent_consequences` -/

/-- **Arbitrary-Depth (`L = k + 2 ≥ 2`) `$t = 0$` Pullback Concentration** at linear-in-`(k + 1)`,
`ε_goal`-free critical width `multihopCriticalWidth k ρ_out δ`. -/
theorem multihopGoodEvent_prob {k m d : ℕ} (hd : 0 < d) (μ : Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out δ : ℝ}
    (hR_mu : 0 ≤ R_mu) (hσ_1 : 0 ≤ σ_1) (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hμ : vecNormSq μ ≤ R_mu ^ 2) (hm_crit : multihopCriticalWidth k ρ_out δ ≤ m) :
    1 - δ ≤ unifProb (fun ω : BareRandomEnsemble k m d 1 =>
      multihopGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω) := by
  classical
  have hm_max : max (Nat.ceil (max
        (2880 * ((k : ℝ) + 1) * Real.log (4 * ((k : ℝ) + 2) * (3 * ((k : ℝ) + 1) + 4) / δ))
        (800 * ((k : ℝ) + 1) * Real.log (8 * ((k : ℝ) + 1) / δ))))
      (multihopTailWidth k δ) ≤ m :=
    le_trans (Nat.le_succ _) (by simpa [multihopCriticalWidth] using hm_crit)
  have hm_tw : multihopTailWidth k δ ≤ m := (le_max_right _ _).trans hm_max
  have hm17 : 17 ≤ m := (multihopTailWidth_spec k δ).1.trans hm_tw
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 17) hm17
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_poly : 8 * Real.exp (-2) * ((k : ℝ) + 1) / δ ≤ (m : ℝ) * Real.sqrt (m : ℝ) := by
    have hm_tw_r : (multihopTailWidth k δ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_tw
    exact (multihopTailWidth_spec k δ).2.trans
      (mul_le_mul hm_tw_r (Real.sqrt_le_sqrt hm_tw_r) (Real.sqrt_nonneg _) hm_pos.le)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm_ceil : max
      (2880 * ((k : ℝ) + 1) * Real.log (4 * ((k : ℝ) + 2) * (3 * ((k : ℝ) + 1) + 4) / δ))
      (800 * ((k : ℝ) + 1) * Real.log (8 * ((k : ℝ) + 1) / δ)) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hm_max))
  have hm_A := (le_max_left _ _).trans hm_ceil
  have hm_B := (le_max_right _ _).trans hm_ceil
  let Bad1 : BareRandomEnsemble k m d 1 → Prop := fun ω =>
    ∃ ℓ : Fin (k + 1), ¬ isOpNormLeFour σ_hid (multihopHiddenW σ_hid ω ℓ)
  let Bad3 : BareRandomEnsemble k m d 1 → Prop := fun ω =>
    (1 / 20 : ℝ) * σ_out * Real.sqrt (m : ℝ) < |∑ i : Fin m, multihopWOut σ_out ω 0 i|
  let Bad4 : BareRandomEnsemble k m d 1 → Prop := fun ω => ¬ ∀ ℓ : Fin (k + 2),
    (1 / 2 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2 ≤
      vecNormSq (multihopPullbackVec σ_hid σ_out ω 0 ℓ) ∧
    vecNormSq (multihopPullbackVec σ_hid σ_out ω 0 ℓ) ≤
      (3 / 2 : ℝ) * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2
  let Bad5 : BareRandomEnsemble k m d 1 → Prop := fun ω => ∃ ℓ : Fin (k + 1),
    Real.sqrt ((m : ℝ) / (400 * ((k : ℝ) + 1))) * σ_hid *
      vecNorm (multihopPullbackVec σ_hid σ_out ω 0 ℓ.succ) <
      |∑ j : Fin m, multihopRawPullbackVec σ_hid σ_out ω 0 ℓ.castSucc j|
  let Bad6 : BareRandomEnsemble k m d 1 → Prop := fun ω => ∃ ℓ : Fin (k + 1),
    vecNormSq (multihopPullbackVec σ_hid σ_out ω 0 ℓ.succ) ≤
      (3 / 2 : ℝ) * σ_hid ^ (2 * (k - ℓ.val)) * σ_out ^ 2 ∧
    ∃ S : Finset (Fin m), (S.card : ℝ) ≤ ρ_out * (m : ℝ) ∧
      10 * subsetEntropy ρ_out * σ_hid ^ 2 *
        ((3 / 2 : ℝ) * σ_hid ^ (2 * (k - ℓ.val)) * σ_out ^ 2) ≤
        ∑ j ∈ S, multihopRawPullbackVec σ_hid σ_out ω 0 ℓ.castSucc j ^ 2
  have hcov : ∀ ω, ¬ multihopGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω →
      Bad1 ω ∨ Bad3 ω ∨ Bad4 ω ∨ Bad5 ω ∨ Bad6 ω := by
    intro ω hnot; by_contra hgood; dsimp only [Bad1, Bad3, Bad4, Bad5, Bad6] at hgood; push Not at hgood
    obtain ⟨h1, h3, h4, h5, h6⟩ := hgood
    refine hnot ⟨h1, multihopW1_mulVec_normSq_le hd μ hR_mu hσ_1 hμ ω, h3, h4, h5, fun ℓ S hS => ?_⟩
    induction ℓ using Fin.lastCases with
    | last =>
      rw [multihopPullbackVec_last, Fin.val_last, Nat.sub_self, mul_zero, pow_zero, mul_one]
      calc ∑ j ∈ S, meanZeroProj (radRow σ_out (ω.2.2 0)) j ^ 2
          ≤ 3 * ρ_out * σ_out ^ 2 := topLayer_subset_energy_le hm hρ0.le (ω.2.2 0) h3 S hS
        _ ≤ 33 * subsetEntropy ρ_out * σ_out ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith [le_subsetEntropy hρ0 hρ1, hρ0]) (sq_nonneg σ_out)
    | cast j =>
      have hsucc : vecNormSq (multihopPullbackVec σ_hid σ_out ω 0 j.succ) ≤
          (3 / 2 : ℝ) * σ_hid ^ (2 * (k - j.val)) * σ_out ^ 2 := by
        simpa [Fin.val_succ, show k + 1 - (j.val + 1) = k - j.val by omega] using (h4 j.succ).2
      exact castSucc_subset_energy_le hm hρ0 hρ1 ω j hsucc (h5 j) S hS (h6 j hsucc S hS).le
  have hlog8_nn : 0 ≤ Real.log (8 * ((k : ℝ) + 1) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by nlinarith))
  have hp1 : unifProb Bad1 ≤ δ / 32 := by
    have hprob : unifProb Bad1 ≤ ((k : ℝ) + 1) * Real.exp (-(m : ℝ) / 2) :=
      (unifProb_exists_fin_mul_le _ fun ℓ =>
        (unifProb_mono fun _ (hn : ¬ isOpNormLeFour _ _) => ⟨trivial, hn⟩).trans
        (unifProb_equiv_prod_cond_le (bareSplitHid ℓ) (fun _ => True)
          (fun w _ => ¬ isOpNormLeFour σ_hid (radMatrix m m σ_hid w)) (Real.exp_pos _).le
          fun _ _ => radMatrix_opNorm_le_four_prob hm hσ_hid.le)).trans_eq (by push_cast; rfl)
    have hexp : Real.exp (-(m : ℝ) / 2) ≤ (δ / (8 * ((k : ℝ) + 1))) ^ 2 :=
      (Real.exp_le_exp.mpr (by
        have h4 : 4 * Real.log (8 * ((k : ℝ) + 1) / δ) ≤ (m : ℝ) :=
          (mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ 800 * ((k : ℝ) + 1))
            hlog8_nn).trans hm_B
        linarith : -(m : ℝ) / 2 ≤ -(2 * Real.log (8 * ((k : ℝ) + 1) / δ)))).trans_eq (by
          rw [show -(2 * Real.log (8 * ((k : ℝ) + 1) / δ)) =
              (2 : ℕ) * (-Real.log (8 * ((k : ℝ) + 1) / δ)) by push_cast; ring,
            Real.exp_nat_mul, Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ0), inv_div])
    refine (hprob.trans (mul_le_mul_of_nonneg_left hexp hk1_pos.le)).trans ?_
    rw [show ((k : ℝ) + 1) * (δ / (8 * ((k : ℝ) + 1))) ^ 2 =
        δ ^ 2 / (64 * ((k : ℝ) + 1)) by field_simp [hk1_pos.ne']; ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hδ0, hδ1, hk1_ge1]
  have hp3 : unifProb Bad3 ≤ δ / 4 := by
    have hsub : unifProb Bad3 ≤ unifProb (fun ω : BareRandomEnsemble k m d 1 =>
        (1 / 20 : ℝ) * σ_out * Real.sqrt (m : ℝ) ≤
          |∑ i : Fin m, radRow σ_out (bareSplitTop ω).1 i|) := unifProb_mono fun _ h => h.le
    rw [unifProb_equiv_fst_eq bareSplitTop
      (fun r => (1 / 20 : ℝ) * σ_out * Real.sqrt (m : ℝ) ≤
        |∑ i : Fin m, radRow σ_out r i|)] at hsub
    have hprob : unifProb Bad3 ≤ 2 * Real.exp (-((m : ℝ) / 800)) :=
      hsub.trans ((radRow_sum_tail_le hm hσ_out (by positivity)).trans_eq (by
        congr 2; rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; field_simp [hσ_out.ne']; norm_num))
    have hexp : Real.exp (-((m : ℝ) / 800)) ≤ δ / 8 := exp_neg_le_div_of_log_le (by norm_num) hδ0
      ((Real.log_le_log (div_pos (by norm_num) hδ0)
          (div_le_div_of_nonneg_right (by linarith) hδ0.le)).trans
        ((le_div_iff₀ (by norm_num : (0 : ℝ) < 800)).mpr (((mul_le_mul_of_nonneg_right
          (by linarith : (800 : ℝ) ≤ 800 * ((k : ℝ) + 1)) hlog8_nn).trans hm_B).trans_eq'
          (mul_comm _ _))))
    exact hprob.trans (by linarith)
  have hp4 : unifProb Bad4 ≤ δ / 4 := by
    let Bad4C : SingleChainEnsemble (k + 1) m → Prop := fun c => ¬ ∀ ℓ : Fin (k + 2),
      (1 / 2 : ℝ) * σ_hid ^ (2 * ((k + 1) - ℓ.val)) * σ_out ^ 2 ≤
        vecNormSq (singlePullbackChain σ_hid σ_out c ℓ) ∧
      vecNormSq (singlePullbackChain σ_hid σ_out c ℓ) ≤
        (3 / 2 : ℝ) * σ_hid ^ (2 * ((k + 1) - ℓ.val)) * σ_out ^ 2
    have heq : Bad4 = (fun ω => Bad4C (bareSplitChain ω).1) := by
      ext ω; refine not_congr (forall_congr' fun ℓ => ?_)
      rw [singlePullbackChain_eq_centered]; rfl
    have hprob : unifProb Bad4 ≤ ((k : ℝ) + 2) * (3 * ((k : ℝ) + 1) + 4) *
        Real.exp (-((m : ℝ) / (2880 * ((k : ℝ) + 1)))) := by
      rw [heq, unifProb_equiv_fst_eq bareSplitChain Bad4C]
      exact (singleChain_normSq_all_hops_prob hm (n := k + 1) (L_tot := k + 1) le_rfl
        (Nat.succ_pos k) hσ_hid hσ_out).trans_eq (by push_cast; ring)
    have hexp : Real.exp (-((m : ℝ) / (2880 * ((k : ℝ) + 1)))) ≤
        δ / (4 * ((k : ℝ) + 2) * (3 * ((k : ℝ) + 1) + 4)) :=
      exp_neg_le_div_of_log_le (by positivity) hδ0
        ((le_div_iff₀ (by positivity : 0 < 2880 * ((k : ℝ) + 1))).mpr (hm_A.trans_eq' (by ring)))
    exact hprob.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by field_simp))
  have hp5 : unifProb Bad5 ≤ δ / 4 := by
    have hprob : unifProb Bad5 ≤
        ((k : ℝ) + 1) * (2 * Real.exp (-((m : ℝ) / (800 * ((k : ℝ) + 1))))) :=
      (unifProb_exists_fin_mul_le _ fun ℓ => (unifProb_mono fun ω h => ⟨trivial, by
        rw [← multihopRawPullbackVec_castSucc_eq, ← multihopPullbackVec_succ_eq_upper]
        exact h⟩).trans
        (unifProb_equiv_prod_cond_le (bareSplitHid ℓ) (fun _ => True)
          (fun w p => Real.sqrt ((m : ℝ) / (400 * ((k : ℝ) + 1))) * σ_hid *
            vecNorm (bareUpperPullback σ_hid σ_out ℓ p) <
            |∑ j : Fin m, ((radMatrix m m σ_hid w)ᵀ *ᵥ bareUpperPullback σ_hid σ_out ℓ p) j|)
          (by positivity) fun p _ => radMatrix_colSum_abs_gt_tail_le hm hσ_hid
            (bareUpperPullback σ_hid σ_out ℓ p))).trans_eq (by push_cast; rfl)
    have hexp : Real.exp (-((m : ℝ) / (800 * ((k : ℝ) + 1)))) ≤ δ / (8 * ((k : ℝ) + 1)) :=
      exp_neg_le_div_of_log_le (by positivity) hδ0
        ((le_div_iff₀ (by positivity : 0 < 800 * ((k : ℝ) + 1))).mpr (hm_B.trans_eq' (by ring)))
    exact hprob.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp zero_le_two) hk1_pos.le).trans_eq
      (by field_simp [hk1_pos.ne']; ring))
  have hp6 : unifProb Bad6 ≤ δ / 8 := by
    have hprob : unifProb Bad6 ≤
        ((k : ℝ) + 1) * (Real.exp (-2) / ((m : ℝ) * Real.sqrt (m : ℝ))) :=
      (unifProb_exists_fin_mul_le _ fun ℓ => (unifProb_mono fun ω h => by
        rw [← multihopRawPullbackVec_castSucc_eq, ← multihopPullbackVec_succ_eq_upper]
        exact h).trans
        (unifProb_equiv_prod_cond_le (bareSplitHid ℓ)
          (fun p => vecNormSq (bareUpperPullback σ_hid σ_out ℓ p) ≤
            (3 / 2 : ℝ) * σ_hid ^ (2 * (k - ℓ.val)) * σ_out ^ 2)
          (fun w p => ∃ S : Finset (Fin m), (S.card : ℝ) ≤ ρ_out * (m : ℝ) ∧
            10 * subsetEntropy ρ_out * σ_hid ^ 2 *
              ((3 / 2 : ℝ) * σ_hid ^ (2 * (k - ℓ.val)) * σ_out ^ 2) ≤
              ∑ j ∈ S, ((radMatrix m m σ_hid w)ᵀ *ᵥ bareUpperPullback σ_hid σ_out ℓ p) j ^ 2)
          (by positivity) fun p hp => radMatrix_transpose_mulVec_subset_energy_tail_uniform_le hm17
            (B := (3 / 2 : ℝ) * σ_hid ^ (2 * (k - ℓ.val)) * σ_out ^ 2) hσ_hid (by positivity)
            hρ0 hρ1 (bareUpperPullback σ_hid σ_out ℓ p) hp)).trans_eq (by push_cast; rfl)
    have htail : Real.exp (-2) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ δ / (8 * ((k : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (mul_pos hm_pos (Real.sqrt_pos.mpr hm_pos)) (by positivity)]
      have h1 := (div_le_iff₀ hδ0).mp hm_poly
      linarith
    exact hprob.trans ((mul_le_mul_of_nonneg_left htail hk1_pos.le).trans_eq
      (by field_simp [hk1_pos.ne']))
  have hnot_δ : unifProb (fun ω : BareRandomEnsemble k m d 1 =>
      ¬ multihopGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω) ≤ δ := by
    linarith [unifProb_mono hcov, unifProb_or_le Bad1 (fun ω => Bad3 ω ∨ Bad4 ω ∨ Bad5 ω ∨ Bad6 ω),
      unifProb_or_le Bad3 (fun ω => Bad4 ω ∨ Bad5 ω ∨ Bad6 ω),
      unifProb_or_le Bad4 (fun ω => Bad5 ω ∨ Bad6 ω), unifProb_or_le Bad5 Bad6]
  rw [unifProb_compl] at hnot_δ; linarith

/-- **Deterministic Algebraic & Spectral Consequences of `multihopGoodEvent`**: dual pullback,
depth-`(k + 2)` carrier annihilation, `.PosDef` & determinant floors for all `k + 2` pullback
Gram matrices, top-layer sign/amplitude bounds, and `simMultiBareInit` exact alignment. -/
theorem multihopGoodEvent_consequences {k m d : ℕ} (hm : 0 < m)
    (μ : Fin d → ℝ) {R_mu σ_1 σ_hid σ_out ρ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    {ω : BareRandomEnsemble k m d 1} (hω : multihopGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω) :
    (∀ ℓ : Fin (k + 1), multihopDualFrame σ_hid σ_out ω ℓ.castSucc =
      (multihopCarrierMat σ_hid ω ℓ)ᵀ * multihopDualFrame σ_hid σ_out ω ℓ.succ) ∧
    (∀ H_perp_0 : Matrix (Fin m) (Fin 1) ℝ,
      pairing (multihopDualFrame σ_hid σ_out ω 0) H_perp_0 = 0 →
      pairing (multihopDualFrame σ_hid σ_out ω (Fin.last (k + 1)))
        (multihopCarrierChain σ_hid ω * H_perp_0) = 0) ∧
    (∀ ℓ : Fin (k + 2),
      let scale_ℓ : ℝ := σ_hid ^ (k + 1 - ℓ.val) * σ_out
      let G_ℓ : Matrix (Fin 1) (Fin 1) ℝ := multihopPullbackGram σ_hid σ_out ω ℓ
      G_ℓ.IsHermitian ∧
      (∀ z : Fin 1 → ℝ, (1 / 4 : ℝ) * scale_ℓ ^ 2 * (z ⬝ᵥ z) ≤ z ⬝ᵥ (G_ℓ *ᵥ z)) ∧
      G_ℓ.PosDef ∧ (1 / 4 : ℝ) * scale_ℓ ^ 2 ≤ G_ℓ.det) ∧
    (∀ i : Fin m,
      0 < multihopPullbackVec σ_hid σ_out ω 0 (Fin.last (k + 1)) i * multihopWOut σ_out ω 0 i ∧
      (19 / 20 : ℝ) * (σ_out / Real.sqrt (m : ℝ)) ≤
        |multihopPullbackVec σ_hid σ_out ω 0 (Fin.last (k + 1)) i| ∧
      |multihopPullbackVec σ_hid σ_out ω 0 (Fin.last (k + 1)) i| ≤
        (21 / 20 : ℝ) * (σ_out / Real.sqrt (m : ℝ))) ∧
    (let θ_0 := simMultiBareInit σ_1 σ_hid σ_out ω;
      θ_0.W₁ = multihopW1 σ_1 ω ∧ (∀ ℓ : Fin (k + 1), θ_0.W_hid ℓ = multihopHiddenW σ_hid ω ℓ) ∧
      θ_0.w_out = multihopWOut σ_out ω 0 ∧
      (∀ ℓ : Fin (k + 2),
        centeredPullbackChain θ_0.W_hid θ_0.w_out ℓ = multihopPullbackVec σ_hid σ_out ω 0 ℓ)) := by
  refine ⟨fun ℓ => multihopDualFrame_pullback σ_hid σ_out ω ℓ,
    fun H_perp_0 hperp => multihop_carrier_annihilation σ_hid σ_out ω H_perp_0 hperp, fun ℓ => ?_,
    fun i => multihop_top_sign_and_bounds hm le_rfl σ_hid σ_out hσ_out ω 0
      (by simpa using hω.2.2.1) i,
    simMultiBareInit_pullback_eq σ_1 σ_hid σ_out ω⟩
  let scale_ℓ : ℝ := σ_hid ^ (k + 1 - ℓ.val) * σ_out
  have hdiag : ∀ a : Fin 1,
      (1 / 2 : ℝ) * scale_ℓ ^ 2 ≤ multihopPullbackGram σ_hid σ_out ω ℓ a a := fun a => by
    fin_cases a
    have h1 := (hω.2.2.2.1 ℓ).1
    rw [mul_comm 2, pow_mul, mul_assoc (1 / 2 : ℝ), ← mul_pow] at h1
    simpa [multihopPullbackGram, scale_ℓ, vecNormSq, dotProduct, sq] using h1
  simpa [pow_one] using multihopPullbackGram_coercive_and_posDef le_rfl σ_hid σ_out ω ℓ
    (by dsimp [scale_ℓ]; positivity) hdiag fun a b hab => False.elim (hab (Subsingleton.elim a b))

end
end Paper.Library.CoherentFitting.RandomEnsemble.MultihopPullbackConcentration
