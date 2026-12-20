module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.SimultaneousTwoHiddenModel
public import Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.Core.TemporalRatchetBridge` — Temporal Ratchet & Closure Bridges

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0 admit`, `0` calculus / limits / `MeasureTheory`,
`0` concrete activation tokens) deterministic closure bridges connecting the static `P_⊥`-centered
`L = 2` simultaneous model (`SimultaneousTwoHiddenParam`) to `RatchetState` / `RatchetFlowCocycle`,
macroscopic Layer-1 Frobenius movement, active-bulk survival, and binary logistic loss arrival:
1. Rank-1 temporal `RatchetState` (`simTemporalRatchetState`, `simTemporalRatchetState_det`) and
   `RatchetFlowCocycle` bridge (`simTemporalRatchetCocycle`, `simTemporalRatchetCocycle_spec`).
2. Macroscopic non-lazy two-jet Layer-1 Frobenius movement lower bound (`simMacroscopicFrob_of_proj`).
3. Active-bulk survival at both `±μ` from `simZ2` RMS deviation (`simActiveBulk_of_z2_rms`).
4. Symmetric binary logistic loss arrival from margin and bias control (`simBinaryLoss_le_of_margin_and_avg`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.Core.TemporalRatchetBridge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm frobSq)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNorm_nonneg vecNorm_add_le dotProduct_le_vecNorm_mul)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle
  (gram pairing quadForm RelLower posDef_of_quad_pos)
open Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle
  (RatchetState RatchetFlowCocycle gram_isHermitian)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
  (meanZeroProj vecNorm_meanZeroProj_le abs_dot_le_vecNorm_mul)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.SimultaneousTwoHiddenModel
  (SimultaneousTwoHiddenParam simZ2)
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze (log_one_add_exp_neg_le_exp)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Rank-1 Temporal `RatchetState` & `RatchetFlowCocycle` Bridge -/

private lemma rank1_gram_zero_zero {m : ℕ} (c : ℝ) (u_dir : Fin m → ℝ) :
    gram (Matrix.of fun i (_ : Fin 1) => c * u_dir i) 0 0 = c ^ 2 * vecNormSq u_dir := by
  unfold gram vecNormSq
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma rank1_gram_proj_zero_zero {m : ℕ} (u_dir x : Fin m → ℝ)
    (hu : 0 < vecNormSq u_dir) :
    gram (Matrix.of fun i (_ : Fin 1) => ((u_dir ⬝ᵥ x) / vecNormSq u_dir) * u_dir i) 0 0 =
      (u_dir ⬝ᵥ x) ^ 2 / vecNormSq u_dir := by
  rw [rank1_gram_zero_zero]
  field_simp [hu.ne']

private lemma quadForm_fin1 {G : Matrix (Fin 1) (Fin 1) ℝ} (u : Fin 1 → ℝ) :
    quadForm G u = G 0 0 * (u 0) ^ 2 := by
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one]
  ring

/-- Rank-1 temporal `RatchetState m 1` splitting `x` along `u_dir` with residual energy cap `B_perp`. -/
def simTemporalRatchetState {m : ℕ} (u_dir x : Fin m → ℝ) (B_perp : ℝ)
    (hu : 0 < vecNormSq u_dir) (hdot : u_dir ⬝ᵥ x ≠ 0) (hB0 : 0 ≤ B_perp)
    (hperp : vecNormSq (x - ((u_dir ⬝ᵥ x) / vecNormSq u_dir) • u_dir) ≤ B_perp) :
    RatchetState m 1 where
  H_coh := Matrix.of fun i _ => (((u_dir ⬝ᵥ x) / vecNormSq u_dir) • u_dir) i
  H_perp := Matrix.of fun i _ => (x - ((u_dir ⬝ᵥ x) / vecNormSq u_dir) • u_dir) i
  V := Matrix.of fun i _ => u_dir i
  norm_perp := B_perp
  coh_posDef := posDef_of_quad_pos (gram_isHermitian _) fun u hne => by
    have hu0 : u 0 ≠ 0 := fun h0 => hne (funext fun i => by fin_cases i; exact h0)
    have hq : u ⬝ᵥ (gram (Matrix.of fun i (_ : Fin 1) =>
        ((u_dir ⬝ᵥ x) / vecNormSq u_dir) * u_dir i) *ᵥ u) =
        ((u_dir ⬝ᵥ x) ^ 2 / vecNormSq u_dir) * (u 0) ^ 2 := by
      change quadForm _ u = _
      rw [quadForm_fin1, rank1_gram_proj_zero_zero u_dir x hu]
    change 0 < u ⬝ᵥ (gram (Matrix.of fun i (_ : Fin 1) =>
        ((u_dir ⬝ᵥ x) / vecNormSq u_dir) * u_dir i) *ᵥ u)
    rw [hq]
    exact mul_pos (div_pos (sq_pos_of_ne_zero hdot) hu) (sq_pos_of_ne_zero hu0)
  dual_annihilates := by
    ext i j
    fin_cases i
    fin_cases j
    unfold pairing
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.zero_apply]
    have hdot_u : ∑ k : Fin m, u_dir k * (x k - (u_dir ⬝ᵥ x) / vecNormSq u_dir * u_dir k) =
        (u_dir ⬝ᵥ x) - ((u_dir ⬝ᵥ x) / vecNormSq u_dir) * vecNormSq u_dir := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      refine congrArg₂ (· - ·) rfl ?_
      unfold vecNormSq
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hdot_u, div_mul_cancel₀ _ hu.ne', sub_self]
  perp_frob_le := by
    unfold frobSq
    simpa [vecNormSq] using hperp
  norm_perp_nonneg := hB0

/-- Exact coherent Gram determinant `(u_dir ⬝ᵥ x)^2 / vecNormSq u_dir` for `simTemporalRatchetState`. -/
lemma simTemporalRatchetState_det {m : ℕ} (u_dir x : Fin m → ℝ) (B_perp : ℝ)
    (hu : 0 < vecNormSq u_dir) (hdot : u_dir ⬝ᵥ x ≠ 0) (hB0 : 0 ≤ B_perp)
    (hperp : vecNormSq (x - ((u_dir ⬝ᵥ x) / vecNormSq u_dir) • u_dir) ≤ B_perp) :
    (gram (simTemporalRatchetState u_dir x B_perp hu hdot hB0 hperp).H_coh).det =
      (u_dir ⬝ᵥ x) ^ 2 / vecNormSq u_dir := by
  dsimp [simTemporalRatchetState]
  rw [Matrix.det_fin_one, rank1_gram_proj_zero_zero u_dir x hu]

/-- Rank-1 temporal `RatchetFlowCocycle` bridging two states along fixed carrier `W_0 = 1`. -/
def simTemporalRatchetCocycle {m : ℕ} (u_dir x₁ x₂ : Fin m → ℝ)
    (B_perp₁ B_perp₂ ρ_time : ℝ)
    (hu : 0 < vecNormSq u_dir) (hdot₁ : u_dir ⬝ᵥ x₁ ≠ 0) (hdot₂ : u_dir ⬝ᵥ x₂ ≠ 0)
    (hB₁ : 0 ≤ B_perp₁) (hB₂ : 0 ≤ B_perp₂)
    (hperp₁ : vecNormSq (x₁ - ((u_dir ⬝ᵥ x₁) / vecNormSq u_dir) • u_dir) ≤ B_perp₁)
    (hperp₂ : vecNormSq (x₂ - ((u_dir ⬝ᵥ x₂) / vecNormSq u_dir) • u_dir) ≤ B_perp₂)
    (hρ : 0 < ρ_time)
    (hgrow : ρ_time * (u_dir ⬝ᵥ x₁) ^ 2 ≤ (u_dir ⬝ᵥ x₂) ^ 2)
    (hB_le : B_perp₂ ≤ B_perp₁) :
    RatchetFlowCocycle
      (simTemporalRatchetState u_dir x₁ B_perp₁ hu hdot₁ hB₁ hperp₁)
      (simTemporalRatchetState u_dir x₂ B_perp₂ hu hdot₂ hB₂ hperp₂) ρ_time 1 where
  W_0 := (1 : Matrix (Fin m) (Fin m) ℝ)
  dual_pullback := by simp [simTemporalRatchetState, Matrix.transpose_one, Matrix.one_mul]
  rho_pos := hρ
  beta_nonneg := zero_le_one
  coh_relLower := fun u => by
    dsimp [simTemporalRatchetState]
    rw [quadForm_fin1, quadForm_fin1,
      rank1_gram_proj_zero_zero u_dir x₁ hu, rank1_gram_proj_zero_zero u_dir x₂ hu]
    have hdiv : ρ_time * ((u_dir ⬝ᵥ x₁) ^ 2 / vecNormSq u_dir) ≤
        (u_dir ⬝ᵥ x₂) ^ 2 / vecNormSq u_dir := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hgrow hu.le
    calc ρ_time * ((u_dir ⬝ᵥ x₁) ^ 2 / vecNormSq u_dir * (u 0) ^ 2)
        = (ρ_time * ((u_dir ⬝ᵥ x₁) ^ 2 / vecNormSq u_dir)) * (u 0) ^ 2 := by ring
      _ ≤ ((u_dir ⬝ᵥ x₂) ^ 2 / vecNormSq u_dir) * (u 0) ^ 2 :=
          mul_le_mul_of_nonneg_right hdiv (sq_nonneg (u 0))
  perp_contraction := by
    dsimp [simTemporalRatchetState]
    linarith

/-- Specification of `simTemporalRatchetCocycle`: carrier identity `W_0 = 1`, coherent Gram
determinant growth, and dispersion-to-volume contraction via `RatchetFlowCocycle`. -/
theorem simTemporalRatchetCocycle_spec {m : ℕ} (u_dir x₁ x₂ : Fin m → ℝ)
    (B_perp₁ B_perp₂ ρ_time : ℝ)
    (hu : 0 < vecNormSq u_dir) (hdot₁ : u_dir ⬝ᵥ x₁ ≠ 0) (hdot₂ : u_dir ⬝ᵥ x₂ ≠ 0)
    (hB₁ : 0 ≤ B_perp₁) (hB₂ : 0 ≤ B_perp₂)
    (hperp₁ : vecNormSq (x₁ - ((u_dir ⬝ᵥ x₁) / vecNormSq u_dir) • u_dir) ≤ B_perp₁)
    (hperp₂ : vecNormSq (x₂ - ((u_dir ⬝ᵥ x₂) / vecNormSq u_dir) • u_dir) ≤ B_perp₂)
    (hρ : 0 < ρ_time)
    (hgrow : ρ_time * (u_dir ⬝ᵥ x₁) ^ 2 ≤ (u_dir ⬝ᵥ x₂) ^ 2)
    (hB_le : B_perp₂ ≤ B_perp₁) :
    let S₁ := simTemporalRatchetState u_dir x₁ B_perp₁ hu hdot₁ hB₁ hperp₁
    let S₂ := simTemporalRatchetState u_dir x₂ B_perp₂ hu hdot₂ hB₂ hperp₂
    let F := simTemporalRatchetCocycle u_dir x₁ x₂ B_perp₁ B_perp₂ ρ_time
      hu hdot₁ hdot₂ hB₁ hB₂ hperp₁ hperp₂ hρ hgrow hB_le
    F.W_0 = 1 ∧
    ρ_time * (gram S₁.H_coh).det ≤ (gram S₂.H_coh).det ∧
    S₂.norm_perp / (gram S₂.H_coh).det ≤ (1 / ρ_time) * (S₁.norm_perp / (gram S₁.H_coh).det) := by
  intro S₁ S₂ F
  refine ⟨rfl, ?_, ?_⟩
  · simpa [pow_one] using F.det_coh_growth
  · simpa [pow_one] using F.dispersion_contraction

/-! ## Section 2 — Macroscopic Layer-1 Frobenius Movement & Active-Bulk Survival -/

/-- Macroscopic non-lazy two-jet Layer-1 Frobenius movement lower bound from coherent `P_⊥` projection. -/
theorem simMacroscopicFrob_of_proj {m d : ℕ} (θ_0 θ : SimultaneousTwoHiddenParam 1 m d)
    (μ : Fin d → ℝ) (u_dir : Fin m → ℝ) {R_mu c_proj : ℝ}
    (hR_mu : 0 < R_mu) (hμ : vecNormSq μ ≤ R_mu ^ 2) (hu : 0 < vecNormSq u_dir)
    (hc : 0 ≤ c_proj)
    (hproj : c_proj * vecNorm u_dir * Real.sqrt (m : ℝ) ≤
      |u_dir ⬝ᵥ meanZeroProj ((θ.W₁ - θ_0.W₁) *ᵥ μ)|) :
    (c_proj ^ 2 / R_mu ^ 2) * (m : ℝ) ≤ frobSq (θ.W₁ - θ_0.W₁) := by
  set ΔW := θ.W₁ - θ_0.W₁
  set w : Fin m → ℝ := ΔW *ᵥ μ
  have hu_pos : 0 < vecNorm u_dir := Real.sqrt_pos.mpr hu
  have hdot_le : |u_dir ⬝ᵥ meanZeroProj w| ≤ vecNorm u_dir * vecNorm w :=
    (abs_dot_le_vecNorm_mul u_dir (meanZeroProj w)).trans
      (mul_le_mul_of_nonneg_left (vecNorm_meanZeroProj_le w) (vecNorm_nonneg u_dir))
  have hprod : vecNorm u_dir * (c_proj * Real.sqrt (m : ℝ)) ≤ vecNorm u_dir * vecNorm w := by
    calc vecNorm u_dir * (c_proj * Real.sqrt (m : ℝ))
        = c_proj * vecNorm u_dir * Real.sqrt (m : ℝ) := by ring
      _ ≤ |u_dir ⬝ᵥ meanZeroProj w| := hproj
      _ ≤ vecNorm u_dir * vecNorm w := hdot_le
  have hc_le_w : c_proj * Real.sqrt (m : ℝ) ≤ vecNorm w :=
    le_of_mul_le_mul_left hprod hu_pos
  have hμ_vn : vecNorm μ ≤ R_mu :=
    (Real.sqrt_le_sqrt hμ).trans_eq (Real.sqrt_sq hR_mu.le)
  have hw_le : vecNorm w ≤ Real.sqrt (frobSq ΔW) * R_mu :=
    (mat_mulVec_norm_le_frob ΔW μ).trans
      (mul_le_mul_of_nonneg_left hμ_vn (Real.sqrt_nonneg _))
  have hc_le_frob : c_proj * Real.sqrt (m : ℝ) ≤ Real.sqrt (frobSq ΔW) * R_mu :=
    hc_le_w.trans hw_le
  have hsq := pow_le_pow_left₀ (mul_nonneg hc (Real.sqrt_nonneg _)) hc_le_frob 2
  have hfrob_nn : 0 ≤ frobSq ΔW :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hfrob_nn] at hsq
  calc (c_proj ^ 2 / R_mu ^ 2) * (m : ℝ)
      = (c_proj ^ 2 * (m : ℝ)) / R_mu ^ 2 := by ring
    _ ≤ frobSq ΔW := (div_le_iff₀ (sq_pos_of_pos hR_mu)).mpr hsq

/-- Active-bulk neuron survival at both `±μ` from Layer-2 pre-activation `simZ2` RMS deviation. -/
theorem simActiveBulk_of_z2_rms (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    {m d : ℕ} (θ : SimultaneousTwoHiddenParam 1 m d) (μ : Fin d → ℝ)
    {B_z ρ_out : ℝ} (hBz : 0 ≤ B_z)
    (h_plus : vecNormSq (fun i : Fin m => simZ2 W.σ z_2 θ μ i - z_2) ≤ (m : ℝ) * B_z ^ 2)
    (h_minus : vecNormSq (fun i : Fin m => simZ2 W.σ z_2 θ (-μ) i - z_2) ≤ (m : ℝ) * B_z ^ 2)
    (hρ : 2 * (B_z / W.h) ^ 2 ≤ ρ_out) :
    (1 - ρ_out) * (m : ℝ) ≤
      ((Finset.univ.filter fun i : Fin m =>
        |simZ2 W.σ z_2 θ μ i - z_2| ≤ W.h ∧ |simZ2 W.σ z_2 θ (-μ) i - z_2| ≤ W.h).card : ℝ) := by
  classical
  have _ := hBz
  let Good : Finset (Fin m) := Finset.univ.filter fun i : Fin m =>
    |simZ2 W.σ z_2 θ μ i - z_2| ≤ W.h ∧ |simZ2 W.σ z_2 θ (-μ) i - z_2| ≤ W.h
  let Bad : Finset (Fin m) := Finset.univ.filter fun i : Fin m =>
    ¬ (|simZ2 W.σ z_2 θ μ i - z_2| ≤ W.h ∧ |simZ2 W.σ z_2 θ (-μ) i - z_2| ≤ W.h)
  have hpart : (Good.card : ℝ) + (Bad.card : ℝ) = (m : ℝ) := by
    have hdisj : Disjoint Good Bad :=
      Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp
    have hunion : Good ∪ Bad = Finset.univ := by
      ext i
      simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => em _⟩
    have hc : Good.card + Bad.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hc
  have hbad_pt : ∀ i ∈ Bad,
      W.h ^ 2 ≤ (simZ2 W.σ z_2 θ μ i - z_2) ^ 2 + (simZ2 W.σ z_2 θ (-μ) i - z_2) ^ 2 := by
    intro i hi
    rcases not_and_or.mp (Finset.mem_filter.mp hi).2 with hgt | hgt
    · have hp : W.h ^ 2 ≤ (simZ2 W.σ z_2 θ μ i - z_2) ^ 2 :=
        (pow_le_pow_left₀ W.hh_pos.le (lt_of_not_ge hgt).le 2).trans_eq (sq_abs _)
      linarith [sq_nonneg (simZ2 W.σ z_2 θ (-μ) i - z_2)]
    · have hm_sq : W.h ^ 2 ≤ (simZ2 W.σ z_2 θ (-μ) i - z_2) ^ 2 :=
        (pow_le_pow_left₀ W.hh_pos.le (lt_of_not_ge hgt).le 2).trans_eq (sq_abs _)
      linarith [sq_nonneg (simZ2 W.σ z_2 θ μ i - z_2)]
  have hbad_sum : (Bad.card : ℝ) * W.h ^ 2 ≤ 2 * (m : ℝ) * B_z ^ 2 := by
    calc (Bad.card : ℝ) * W.h ^ 2
        = ∑ _i ∈ Bad, W.h ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Bad, ((simZ2 W.σ z_2 θ μ i - z_2) ^ 2 + (simZ2 W.σ z_2 θ (-μ) i - z_2) ^ 2) :=
          Finset.sum_le_sum hbad_pt
      _ ≤ ∑ i : Fin m, ((simZ2 W.σ z_2 θ μ i - z_2) ^ 2 + (simZ2 W.σ z_2 θ (-μ) i - z_2) ^ 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = vecNormSq (fun i => simZ2 W.σ z_2 θ μ i - z_2) +
            vecNormSq (fun i => simZ2 W.σ z_2 θ (-μ) i - z_2) := by
          unfold vecNormSq; exact Finset.sum_add_distrib
      _ ≤ (m : ℝ) * B_z ^ 2 + (m : ℝ) * B_z ^ 2 := add_le_add h_plus h_minus
      _ = 2 * (m : ℝ) * B_z ^ 2 := by ring
  have hbad_card : (Bad.card : ℝ) ≤ ρ_out * (m : ℝ) := by
    have hh2 : 0 < W.h ^ 2 := sq_pos_of_pos W.hh_pos
    have h1 : (Bad.card : ℝ) * W.h ^ 2 ≤ (2 * (B_z / W.h) ^ 2 * (m : ℝ)) * W.h ^ 2 := by
      calc (Bad.card : ℝ) * W.h ^ 2 ≤ 2 * (m : ℝ) * B_z ^ 2 := hbad_sum
        _ = (2 * (B_z / W.h) ^ 2 * (m : ℝ)) * W.h ^ 2 := by field_simp [W.hh_pos.ne']
    exact (le_of_mul_le_mul_right h1 hh2).trans
      (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg m))
  change (1 - ρ_out) * (m : ℝ) ≤ (Good.card : ℝ)
  linarith

/-! ## Section 3 — Symmetric Binary Logistic Loss Arrival -/

/-- Symmetric binary logistic loss arrival from half-difference margin and half-sum bias control. -/
theorem simBinaryLoss_le_of_margin_and_avg {f_plus f_minus M_goal ε_goal : ℝ}
    (hε : 0 < ε_goal) (hM : Real.log (1 / ε_goal) ≤ M_goal)
    (hdiff : M_goal + |(f_plus + f_minus) / 2| ≤ (f_plus - f_minus) / 2) :
    binaryLogisticLoss f_plus f_minus ≤ ε_goal := by
  have h_avg_lo : -|(f_plus + f_minus) / 2| ≤ (f_plus + f_minus) / 2 := neg_abs_le _
  have h_avg_hi : (f_plus + f_minus) / 2 ≤ |(f_plus + f_minus) / 2| := le_abs_self _
  have hf_pos : M_goal ≤ f_plus := by linarith
  have hf_neg : f_minus ≤ -M_goal := by linarith
  have hexp_M : Real.exp (-M_goal) ≤ ε_goal := by
    calc Real.exp (-M_goal)
        ≤ Real.exp (-Real.log (1 / ε_goal)) := Real.exp_le_exp.mpr (neg_le_neg hM)
      _ = (Real.exp (Real.log (1 / ε_goal)))⁻¹ := Real.exp_neg _
      _ = (1 / ε_goal)⁻¹ := by rw [Real.exp_log (one_div_pos.mpr hε)]
      _ = ε_goal := by rw [one_div, inv_inv]
  have hlog_pos : Real.log (1 + Real.exp (-f_plus)) ≤ ε_goal :=
    (log_one_add_exp_neg_le_exp f_plus).trans
      ((Real.exp_le_exp.mpr (neg_le_neg hf_pos)).trans hexp_M)
  have hlog_neg : Real.log (1 + Real.exp f_minus) ≤ ε_goal := by
    have hle := log_one_add_exp_neg_le_exp (-f_minus)
    rw [neg_neg] at hle
    exact hle.trans ((Real.exp_le_exp.mpr hf_neg).trans hexp_M)
  unfold binaryLogisticLoss
  linarith

end
end Paper.Library.CoherentFitting.SpacetimeClosure.Core.TemporalRatchetBridge
