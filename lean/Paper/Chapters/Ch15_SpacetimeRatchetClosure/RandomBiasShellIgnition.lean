module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
public import Paper.Library.CoherentFitting.RandomEnsemble.UniformFiniteProb
public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition

/-!
# `Paper.Chapters.Ch15_SpacetimeRatchetClosure.RandomBiasShellIgnition`
Eliminates `b_ℓ(0) = z_2 1_m` pinning via finite-uniform probability (`0` `MeasureTheory`/limits/`∀ t`)
on `G_b : Fin M_b → ℝ` with shell `A_grid = {q | |G_b q - z_2| ≤ r_act / 2}`:
1. Chernoff bounds (`weighted_bernoulli_grid_chernoff`, `biasGrid_active_count_chernoff`,
   `m2ActiveBiasShell_count_chernoff`) and spacing (`biasGrid_spacing_active_density_lower_bound`).
2. Active-shell Gram (`(1/6) p_act S_ℓ`), secant floor (`(1/12) w_min^2 p_act S_ℓ`), tail silencing.
3. Union bound (`1 - δ_bias - δ_init`) with `multihopMultiClassGoodEvent_prob` (`randomBiasShellIgnition_prob`). -/
@[expose] public section
namespace Paper.Chapters.Ch15_SpacetimeRatchetClosure.RandomBiasShellIgnition
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq)
open Paper.Library.Common.GramLoewner (isHermitian_of_transpose_eq posDef_of_quad_pos relLower_det_transfer)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (quadForm RelLower)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (BareRandomEnsemble m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration (gershgorin_gram_coercive_and_posDef subsetEntropy subsetEntropy_pos unifProb_exists_fin_mul_le)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopMGFPrimitives (real_exp_le_one_add_sq_of_le_one unifProb_equiv_fst_eq unifProb_equiv_snd_eq)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra (multihopPullbackVec multihopPullbackGram)
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Finite Bias-Grid Ensembles & Finite-Uniform Chernoff Concentration -/
abbrev BiasGridEnsemble (k m M_b : ℕ) : Type := Fin (k + 2) → Fin m → Fin M_b
abbrev RandomBiasInitEnsemble (k m d r_task M_b : ℕ) : Type := BareRandomEnsemble k m d r_task × BiasGridEnsemble k m M_b
def activeShellNeurons {m M_b : ℕ} (A_grid : Finset (Fin M_b)) (ι : Fin m → Fin M_b) : Finset (Fin m) :=
  Finset.univ.filter (fun j : Fin m => ι j ∈ A_grid)
def m2ActiveBiasGrid (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active) {M_b : ℕ} (G_b : Fin M_b → ℝ) : Finset (Fin M_b) :=
  Finset.univ.filter (fun q : Fin M_b => |G_b q - m2ActiveCenter W hz_star| ≤ (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) / 2)

private lemma unifExpect_fin_prod {m M_b : ℕ} (f : Fin m → Fin M_b → ℝ) :
    unifExpect (fun ι : Fin m → Fin M_b => ∏ j : Fin m, f j (ι j)) = ∏ j : Fin m, unifExpect (f j) := by
  unfold unifExpect
  rw [← Fintype.prod_sum f, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; simp [Nat.cast_pow]

private lemma unifProb_prod_cond_le {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (E_A : A → Prop) (Bad : A → B → Prop) {ε : ℝ} (hε : 0 ≤ ε) (hcond : ∀ a : A, E_A a → unifProb (fun b : B => Bad a b) ≤ ε) :
    unifProb (fun p : A × B => E_A p.1 ∧ Bad p.1 p.2) ≤ ε := by
  classical
  have hA : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [unifProb_eq_card_filter, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card A : ℝ), ← div_div, Finset.sum_div]
  have hsum : ∑ a : A, (∑ b : B, ((if E_A a ∧ Bad a b then 1 else 0 : ℕ) : ℝ)) / (Fintype.card B : ℝ) ≤ ∑ _a : A, ε :=
    Finset.sum_le_sum fun a _ => by
      by_cases ha : E_A a
      · rw [show (∑ b : B, ((if E_A a ∧ Bad a b then 1 else 0 : ℕ) : ℝ)) / (Fintype.card B : ℝ) = unifProb (fun b : B => Bad a b) by
          rw [unifProb_eq_card_filter, Finset.card_filter, Nat.cast_sum]; exact congrArg (· / _) (Finset.sum_congr rfl fun b _ => by simp [ha])]; exact hcond a ha
      · rw [Finset.sum_eq_zero fun b _ => by simp [ha], zero_div]; exact hε
  exact (div_le_div_of_nonneg_right hsum hA.le).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ ε hA.ne'])

private def biasLayerSplit {k m M_b : ℕ} (ℓ : Fin (k + 2)) :
    BiasGridEnsemble k m M_b ≃ (Fin m → Fin M_b) × ({ r : Fin (k + 2) // r ≠ ℓ } → Fin m → Fin M_b) where
  toFun ι := (ι ℓ, fun r => ι r.1); invFun p r := if h : r = ℓ then p.1 else p.2 ⟨r, h⟩
  left_inv ι := funext fun r => by by_cases h : r = ℓ <;> simp [h]
  right_inv p := Prod.ext (by simp) (funext fun r => by simp [r.2])

private lemma single_bernoulli_centered_mgf_le {M_b : ℕ} (hMb : 0 < M_b) (A_grid : Finset (Fin M_b)) {u : ℝ} (hu : |u| ≤ 1) :
    let p_act : ℝ := (A_grid.card : ℝ) / (M_b : ℝ)
    unifExpect (fun q : Fin M_b => Real.exp (((if q ∈ A_grid then (1 : ℝ) else 0) - p_act) * u)) ≤ Real.exp (p_act * u ^ 2) := by
  intro p_act
  have hMb_pos : (0 : ℝ) < (M_b : ℝ) := Nat.cast_pos.mpr hMb
  have hp0 : 0 ≤ p_act := div_nonneg (Nat.cast_nonneg _) hMb_pos.le
  have hp1 : p_act ≤ 1 := (div_le_one hMb_pos).mpr (by exact_mod_cast (Finset.card_le_univ A_grid).trans_eq (Fintype.card_fin M_b))
  have hcomp : (A_gridᶜ.card : ℝ) / (M_b : ℝ) = 1 - p_act := by
    have hadd : (A_grid.card : ℝ) + (A_gridᶜ.card : ℝ) = (M_b : ℝ) := by exact_mod_cast (Finset.card_add_card_compl A_grid).trans (Fintype.card_fin M_b)
    dsimp [p_act]; field_simp [hMb_pos.ne']; linarith
  have hexp_eq : unifExpect (fun q : Fin M_b => Real.exp (((if q ∈ A_grid then (1 : ℝ) else 0) - p_act) * u)) =
      p_act * Real.exp ((1 - p_act) * u) + (1 - p_act) * Real.exp (-p_act * u) := by
    unfold unifExpect; rw [Fintype.card_fin, ← Finset.sum_add_sum_compl A_grid, add_div]
    rw [(Finset.sum_congr rfl fun q hq => by simp [hq] : (∑ q ∈ A_grid, Real.exp (((if q ∈ A_grid then (1 : ℝ) else 0) - p_act) * u)) = ∑ _q ∈ A_grid, Real.exp ((1 - p_act) * u)),
      (Finset.sum_congr rfl fun q hq => by simp [Finset.mem_compl.mp hq] : (∑ q ∈ A_gridᶜ, Real.exp (((if q ∈ A_grid then (1 : ℝ) else 0) - p_act) * u)) = ∑ _q ∈ A_gridᶜ, Real.exp (-p_act * u))]
    simp only [Finset.sum_const, nsmul_eq_mul]; rw [mul_div_right_comm, mul_div_right_comm, hcomp]
  have he1 := exp_sub_one_sub_le_sq (show |(1 - p_act) * u| ≤ 1 by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1)]; nlinarith [abs_nonneg u])
  have he2 := exp_sub_one_sub_le_sq (show |-p_act * u| ≤ 1 by rw [abs_mul, abs_neg, abs_of_nonneg hp0]; nlinarith [abs_nonneg u])
  rw [hexp_eq]
  have hle1 := mul_le_mul_of_nonneg_left (show Real.exp ((1 - p_act) * u) ≤ 1 + (1 - p_act) * u + ((1 - p_act) * u) ^ 2 by linarith) hp0
  have hle2 := mul_le_mul_of_nonneg_left (show Real.exp (-p_act * u) ≤ 1 + (-p_act * u) + (-p_act * u) ^ 2 by linarith) (sub_nonneg.mpr hp1)
  exact (show p_act * Real.exp ((1 - p_act) * u) + (1 - p_act) * Real.exp (-p_act * u) ≤ 1 + p_act * u ^ 2 by nlinarith [sq_nonneg u, mul_nonneg hp0 (sq_nonneg u)]).trans
    ((Real.add_one_le_exp (p_act * u ^ 2)).trans_eq' (by ring))

/-- **Weighted Finite-Uniform Bernoulli–Chernoff Concentration** on `Fin m → Fin M_b` via `unifProb_chernoff_exp_le`. -/
theorem weighted_bernoulli_grid_chernoff {m M_b : ℕ} (hMb : 0 < M_b) (A_grid : Finset (Fin M_b))
    (c : Fin m → ℝ) {M_inf V τ l : ℝ} (hM : ∀ j : Fin m, |c j| ≤ M_inf) (hV : ∑ j : Fin m, (c j) ^ 2 ≤ V)
    (hl0 : 0 ≤ l) (hlM : l * M_inf ≤ 1) :
    let p_act : ℝ := (A_grid.card : ℝ) / (M_b : ℝ)
    unifProb (fun ι : Fin m → Fin M_b => τ ≤ |(∑ j ∈ activeShellNeurons A_grid ι, c j) - p_act * ∑ j : Fin m, c j|) ≤
      2 * Real.exp (-(l * τ) + p_act * l ^ 2 * V) := by
  intro p_act; have : Nonempty (Fin M_b) := ⟨⟨0, hMb⟩⟩
  have hp0 : 0 ≤ p_act := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hupper : ∀ w : Fin m → ℝ, (∀ j, |w j| ≤ M_inf) → (∑ j : Fin m, (w j) ^ 2 ≤ V) →
      unifProb (fun ι : Fin m → Fin M_b => τ ≤ (∑ j ∈ activeShellNeurons A_grid ι, w j) - p_act * ∑ j : Fin m, w j) ≤
        Real.exp (-(l * τ) + p_act * l ^ 2 * V) := fun w hwM hwV => by
    let X : (Fin m → Fin M_b) → ℝ := fun ι => (∑ j ∈ activeShellNeurons A_grid ι, w j) - p_act * ∑ j : Fin m, w j
    have hX_eq : ∀ ι : Fin m → Fin M_b, l * X ι = ∑ j : Fin m, ((if ι j ∈ A_grid then (1 : ℝ) else 0) - p_act) * (l * w j) := fun ι => by
      have hfilt : ∑ j ∈ activeShellNeurons A_grid ι, w j = ∑ j : Fin m, (if ι j ∈ A_grid then (1 : ℝ) else 0) * w j := by
        unfold activeShellNeurons; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      dsimp [X]; rw [hfilt, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hmgf : unifExpect (fun ι : Fin m → Fin M_b => Real.exp (l * X ι)) ≤ Real.exp (p_act * l ^ 2 * V) := by
      rw [show (fun ι : Fin m → Fin M_b => Real.exp (l * X ι)) = fun ι => ∏ j : Fin m,
            Real.exp (((if ι j ∈ A_grid then (1 : ℝ) else 0) - p_act) * (l * w j)) from funext fun ι => by rw [hX_eq ι, Real.exp_sum],
        unifExpect_fin_prod (f := fun j q => Real.exp (((if q ∈ A_grid then (1 : ℝ) else 0) - p_act) * (l * w j)))]
      refine (Finset.prod_le_prod₀ (fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Nat.cast_nonneg _))
        (fun j _ => single_bernoulli_centered_mgf_le hMb A_grid (by rw [abs_mul, abs_of_nonneg hl0]; exact (mul_le_mul_of_nonneg_left (hwM j) hl0).trans hlM))).trans ?_
      rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
      rw [show ∑ j : Fin m, p_act * (l * w j) ^ 2 = p_act * l ^ 2 * ∑ j : Fin m, (w j) ^ 2 by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      exact mul_le_mul_of_nonneg_left hwV (mul_nonneg hp0 (sq_nonneg l))
    exact (unifProb_chernoff_exp_le X hl0).trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm)
  have hcov : ∀ ι : Fin m → Fin M_b, τ ≤ |(∑ j ∈ activeShellNeurons A_grid ι, c j) - p_act * ∑ j : Fin m, c j| →
      (τ ≤ (∑ j ∈ activeShellNeurons A_grid ι, c j) - p_act * ∑ j : Fin m, c j) ∨
      (τ ≤ (∑ j ∈ activeShellNeurons A_grid ι, (-c j)) - p_act * ∑ j : Fin m, (-c j)) := fun ι hτ =>
    (le_abs.mp hτ).elim Or.inl fun hneg => Or.inr (by simp only [Finset.sum_neg_distrib]; linarith)
  linarith [unifProb_mono hcov, unifProb_or_le
    (fun ι : Fin m → Fin M_b => τ ≤ (∑ j ∈ activeShellNeurons A_grid ι, c j) - p_act * ∑ j, c j)
    (fun ι : Fin m → Fin M_b => τ ≤ (∑ j ∈ activeShellNeurons A_grid ι, (-c j)) - p_act * ∑ j, (-c j)),
    hupper c hM hV, hupper (fun j => -c j) (fun j => by simpa using hM j) (by simpa using hV)]

/-- **Single-Layer Finite-Uniform Active-Count Chernoff Concentration** (`[1/2, 3/2] * p_act * m`). -/
theorem biasGrid_active_count_chernoff {m M_b : ℕ} (hMb : 0 < M_b) (A_grid : Finset (Fin M_b)) :
    let p_act : ℝ := (A_grid.card : ℝ) / (M_b : ℝ)
    1 - 2 * Real.exp (-(p_act * (m : ℝ)) / 16) ≤ unifProb (fun ι : Fin m → Fin M_b =>
      (1 / 2 : ℝ) * p_act * (m : ℝ) ≤ ((activeShellNeurons A_grid ι).card : ℝ) ∧
      ((activeShellNeurons A_grid ι).card : ℝ) ≤ (3 / 2 : ℝ) * p_act * (m : ℝ)) := by
  intro p_act; have : Nonempty (Fin M_b) := ⟨⟨0, hMb⟩⟩
  have hch := weighted_bernoulli_grid_chernoff hMb A_grid (fun _ : Fin m => (1 : ℝ)) (M_inf := 1) (V := (m : ℝ)) (τ := (1 / 2 : ℝ) * p_act * (m : ℝ)) (l := 1 / 4) (fun _ => by norm_num) (by simp) (by norm_num) (by norm_num)
  dsimp only at hch; rw [show -((1 / 4 : ℝ) * ((1 / 2 : ℝ) * p_act * (m : ℝ))) + p_act * (1 / 4 : ℝ) ^ 2 * (m : ℝ) = -(p_act * (m : ℝ)) / 16 by ring] at hch
  have hbad : unifProb (fun ι : Fin m → Fin M_b => ¬ ((1 / 2 : ℝ) * p_act * (m : ℝ) ≤ ((activeShellNeurons A_grid ι).card : ℝ) ∧
      ((activeShellNeurons A_grid ι).card : ℝ) ≤ (3 / 2 : ℝ) * p_act * (m : ℝ))) ≤ 2 * Real.exp (-(p_act * (m : ℝ)) / 16) := by
    refine (unifProb_mono fun ι hnot => ?_).trans hch
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
    by_contra hlt; push Not at hlt; have habs := abs_le.mp hlt.le; exact hnot ⟨by linarith, by linarith⟩
  rw [unifProb_compl] at hbad; linarith

/-- **Active `(M2)` Bias-Shell Count Concentration** for `{j | |G_b (ι j) - z_2| ≤ r_act / 2}`. -/
theorem m2ActiveBiasShell_count_chernoff (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {m M_b : ℕ} (hMb : 0 < M_b) (G_b : Fin M_b → ℝ) :
    let z_2 := m2ActiveCenter W hz_star; let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    let p_act : ℝ := ((m2ActiveBiasGrid W hz_star G_b).card : ℝ) / (M_b : ℝ)
    1 - 2 * Real.exp (-(p_act * (m : ℝ)) / 16) ≤ unifProb (fun ι : Fin m → Fin M_b =>
      let cnt : ℝ := ((Finset.univ.filter fun j : Fin m => |G_b (ι j) - z_2| ≤ r_act / 2).card : ℝ)
      (1 / 2 : ℝ) * p_act * (m : ℝ) ≤ cnt ∧ cnt ≤ (3 / 2 : ℝ) * p_act * (m : ℝ)) := by
  simpa [activeShellNeurons, m2ActiveBiasGrid] using biasGrid_active_count_chernoff (m := m) hMb (m2ActiveBiasGrid W hz_star G_b)

/-- **Deterministic Bias-Grid Spacing Density Lower Bound**: a uniform bias grid `G_b q = b_min + q * Δ_b`
covering `[z_2 - r_act / 2, z_2 + r_act / 2]` places at least `⌊r_act / Δ_b⌋₊` points in the active `(M2)` shell. -/
theorem biasGrid_spacing_active_density_lower_bound (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) {M_b : ℕ} (G_b : Fin M_b → ℝ) {b_min Δ_b : ℝ}
    (hΔ_pos : 0 < Δ_b) (hG : ∀ q : Fin M_b, G_b q = b_min + (q : ℝ) * Δ_b)
    (hcov_lo : b_min ≤ m2ActiveCenter W hz_star - (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) / 2)
    (hcov_hi : m2ActiveCenter W hz_star + (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) / 2 ≤
      b_min + ((M_b - 1 : ℕ) : ℝ) * Δ_b) :
    let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    let p_act : ℝ := ((m2ActiveBiasGrid W hz_star G_b).card : ℝ) / (M_b : ℝ)
    Nat.floor (r_act / Δ_b) ≤ (m2ActiveBiasGrid W hz_star G_b).card ∧
    ((Nat.floor (r_act / Δ_b) : ℕ) : ℝ) / (M_b : ℝ) ≤ p_act ∧
    (Δ_b ≤ r_act / 2 → 2 ≤ (m2ActiveBiasGrid W hz_star G_b).card ∧
      (2 : ℝ) / (M_b : ℝ) ≤ p_act ∧ r_act / (2 * Δ_b * (M_b : ℝ)) ≤ p_act) := by
  intro r_act p_act; obtain ⟨_, _, hr_pos, _, _, _, _⟩ := m2ActiveCenter_spec W hz_star
  set z_2 := m2ActiveCenter W hz_star; set a : ℝ := (z_2 - r_act / 2 - b_min) / Δ_b; set w : ℝ := r_act / Δ_b
  set q_lo : ℕ := Nat.ceil a; set A := m2ActiveBiasGrid W hz_star G_b
  have hMb_sub : 0 < M_b - 1 := by
    by_contra h0; push Not at h0; rw [show ((M_b - 1 : ℕ) : ℝ) = 0 by simp [Nat.le_zero.mp h0], zero_mul, add_zero] at hcov_hi; linarith
  have hMb_pos : (0 : ℝ) < (M_b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_lt : ∀ j : ℕ, j < Nat.floor w → ((q_lo + j : ℕ) : ℝ) < a + w := fun j hj => by
    have : (j : ℝ) + 1 ≤ (Nat.floor w : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    push_cast; linarith [Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ z_2 - r_act / 2 - b_min) hΔ_pos.le), Nat.floor_le (show 0 ≤ w by positivity)]
  have haw_le : a + w ≤ ((M_b - 1 : ℕ) : ℝ) := by
    rw [show a + w = (z_2 + r_act / 2 - b_min) / Δ_b by dsimp [a, w]; ring, div_le_iff₀ hΔ_pos]; linarith
  let f : Fin (Nat.floor w) → Fin M_b := fun j => ⟨q_lo + j.val, by have : q_lo + j.val < M_b - 1 := Nat.cast_lt.mp ((hj_lt j.val j.isLt).trans_le haw_le); omega⟩
  have hcard : Nat.floor w ≤ A.card := by
    have hsub : Finset.univ.image f ⊆ A := fun _ hq => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      dsimp only [A, m2ActiveBiasGrid]; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [hG (f j), abs_le]
      have h1 : a * Δ_b ≤ ((q_lo + j.val : ℕ) : ℝ) * Δ_b := mul_le_mul_of_nonneg_right (by push_cast; linarith [Nat.le_ceil a, Nat.cast_nonneg (α := ℝ) j.val]) hΔ_pos.le
      have h2 : ((q_lo + j.val : ℕ) : ℝ) * Δ_b ≤ (a + w) * Δ_b := mul_le_mul_of_nonneg_right (hj_lt j.val j.isLt).le hΔ_pos.le
      rw [div_mul_cancel₀ _ hΔ_pos.ne'] at h1
      rw [show (a + w) * Δ_b = z_2 + r_act / 2 - b_min by dsimp [a, w]; field_simp [hΔ_pos.ne']; ring] at h2
      dsimp [f]; constructor <;> linarith
    have hf_inj : Function.Injective f := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    simpa [Finset.card_image_of_injective _ hf_inj] using Finset.card_le_card hsub
  refine ⟨hcard, div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hMb_pos.le, fun hΔ2 => ?_⟩
  have hw2 : (2 : ℝ) ≤ w := (le_div_iff₀ hΔ_pos).mpr (by linarith)
  have hcard2 : 2 ≤ A.card := (Nat.le_floor (by exact_mod_cast hw2)).trans hcard
  have hw_half : w / 2 ≤ (A.card : ℝ) := by linarith [Nat.sub_one_lt_floor w, (Nat.cast_le (α := ℝ)).mpr hcard]
  exact ⟨hcard2, div_le_div_of_nonneg_right (by exact_mod_cast hcard2) hMb_pos.le,
    (div_le_div_of_nonneg_right hw_half hMb_pos.le).trans_eq' (by dsimp [w]; ring)⟩

/-! ## Section 2 — Active-Shell Gram, Secant Gram Floor & Off-Shell `(M2)` Tail Silencing -/
def activeShellPullbackGram {k m d r_task : ℕ} (σ_hid σ_out : ℝ) (ω : BareRandomEnsemble k m d r_task) (ℓ : Fin (k + 2)) (A : Finset (Fin m)) :
    Matrix (Fin r_task) (Fin r_task) ℝ :=
  Matrix.of fun a b => ∑ j ∈ A, multihopPullbackVec σ_hid σ_out ω a ℓ j * multihopPullbackVec σ_hid σ_out ω b ℓ j
def secantPullbackGram (W : OrderKJetMotherWavelet) {k m d r_task : ℕ} (σ_hid σ_out : ℝ) (ω : BareRandomEnsemble k m d r_task) (ℓ : Fin (k + 2)) (z : Fin m → ℝ) :
    Matrix (Fin r_task) (Fin r_task) ℝ :=
  Matrix.of fun a b => ∑ j : Fin m, (symSecant W.σ W.h (z j)) ^ 2 * (multihopPullbackVec σ_hid σ_out ω a ℓ j * multihopPullbackVec σ_hid σ_out ω b ℓ j)
def tailJetPullbackGram (W : OrderKJetMotherWavelet) {k m d r_task : ℕ} (σ_hid σ_out : ℝ) (ω : BareRandomEnsemble k m d r_task) (ℓ : Fin (k + 2)) (z : Fin m → ℝ) (S_off : Finset (Fin m)) :
    Matrix (Fin r_task) (Fin r_task) ℝ :=
  Matrix.of fun a b => ∑ j ∈ S_off, (jetK W.σ W.h W.k_star (z j)) ^ 2 * (multihopPullbackVec σ_hid σ_out ω a ℓ j * multihopPullbackVec σ_hid σ_out ω b ℓ j)

private lemma weighted_gram_quadForm {m r_task : ℕ} (S : Finset (Fin m)) (w : Fin m → ℝ) (v : Fin r_task → Fin m → ℝ) (u : Fin r_task → ℝ) :
    quadForm (Matrix.of fun a b => ∑ j ∈ S, w j * (v a j * v b j)) u = ∑ j ∈ S, w j * (∑ a : Fin r_task, u a * v a j) ^ 2 := by
  unfold quadForm; simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma hermitian_coercive_posDef_det {r_task : ℕ} (G : Matrix (Fin r_task) (Fin r_task) ℝ)
    (hG_sym : Gᵀ = G) {c : ℝ} (hc : 0 < c) (hcoerc : ∀ u : Fin r_task → ℝ, c * (u ⬝ᵥ u) ≤ quadForm G u) :
    G.IsHermitian ∧ (∀ u : Fin r_task → ℝ, c * (u ⬝ᵥ u) ≤ quadForm G u) ∧ G.PosDef ∧ c ^ r_task ≤ G.det := by
  have hG_herm : G.IsHermitian := isHermitian_of_transpose_eq hG_sym
  have hu_pos : ∀ u : Fin r_task → ℝ, u ≠ 0 → 0 < u ⬝ᵥ u := fun u hu => by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have h1_pd : (1 : Matrix (Fin r_task) (Fin r_task) ℝ).PosDef := posDef_of_quad_pos Matrix.isHermitian_one fun u hu => by simpa [Matrix.one_mulVec] using hu_pos u hu
  have hrel : RelLower (1 : Matrix (Fin r_task) (Fin r_task) ℝ) G c := fun u => by simpa [quadForm, Matrix.one_mulVec] using hcoerc u
  exact ⟨hG_herm, hcoerc, posDef_of_quad_pos hG_herm fun u hu => lt_of_lt_of_le (mul_pos hc (hu_pos u hu)) (hcoerc u),
    by simpa [Matrix.det_one, mul_one] using relLower_det_transfer h1_pd hG_herm hc.le hrel⟩

/-- **Active-Shell Pullback Gram Coercivity, `.PosDef`, and Determinant Floor** (`5/12 - 1/4 = 1/6`). -/
theorem activeShellPullbackGram_coercive_posDef {k m d r_task : ℕ} (hr_task : 1 ≤ r_task) (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out p_act : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) (hp_act : 0 < p_act)
    {ω : BareRandomEnsemble k m d r_task} (hω : multihopMultiClassGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω)
    (ℓ : Fin (k + 2)) (A : Finset (Fin m))
    (hdev : ∀ a b : Fin r_task, |activeShellPullbackGram σ_hid σ_out ω ℓ A a b - p_act * multihopPullbackGram σ_hid σ_out ω ℓ a b| ≤
      (1 / (12 * (r_task : ℝ))) * p_act * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2) :
    let G_act := activeShellPullbackGram σ_hid σ_out ω ℓ A; let S_ℓ := σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2
    G_act.IsHermitian ∧ (∀ u : Fin r_task → ℝ, (1 / 6 : ℝ) * p_act * S_ℓ * (u ⬝ᵥ u) ≤ quadForm G_act u) ∧
    G_act.PosDef ∧ ((1 / 6 : ℝ) * p_act * S_ℓ) ^ r_task ≤ G_act.det := by
  intro G_act S_ℓ
  have hS_pos : 0 < S_ℓ := mul_pos (pow_pos hσ_hid _) (sq_pos_of_pos hσ_out)
  have hr1 : (1 : ℝ) ≤ (r_task : ℝ) := Nat.one_le_cast.mpr hr_task
  have hdiag : ∀ a : Fin r_task, (5 / 12 : ℝ) * p_act * S_ℓ ≤ G_act a a := fun a => by
    have hfull : (1 / 2 : ℝ) * S_ℓ ≤ multihopPullbackGram σ_hid σ_out ω ℓ a a := by
      simpa [S_ℓ, multihopPullbackGram, vecNormSq, dotProduct, sq, mul_assoc] using (hω.2.2.2.2.1 a ℓ).1
    have hinv : (1 : ℝ) / (12 * (r_task : ℝ)) ≤ 1 / 12 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv hp_act.le) hS_pos.le
    have hlow := (abs_le.mp (hdev a a)).1; have hprod := mul_le_mul_of_nonneg_left hfull hp_act.le
    dsimp [G_act, S_ℓ] at hlow hmul hprod ⊢; linarith
  have hoff : ∀ a b : Fin r_task, a ≠ b → |G_act a b| ≤ ((1 / 4 : ℝ) * p_act * S_ℓ) / (r_task : ℝ) := fun a b hab => by
    have hfull : |multihopPullbackGram σ_hid σ_out ω ℓ a b| ≤ (1 / (6 * (r_task : ℝ))) * S_ℓ := by
      simpa [S_ℓ, multihopPullbackGram, mul_assoc] using hω.2.2.2.2.2.1 a b hab ℓ
    have htri := abs_add_le (G_act a b - p_act * multihopPullbackGram σ_hid σ_out ω ℓ a b) (p_act * multihopPullbackGram σ_hid σ_out ω ℓ a b)
    rw [sub_add_cancel, abs_mul, abs_of_pos hp_act] at htri
    have h1 := hdev a b; have h2 := mul_le_mul_of_nonneg_left hfull hp_act.le
    exact (by dsimp [G_act, S_ℓ] at htri h1 h2 ⊢; linarith : |G_act a b| ≤
      (1 / (12 * (r_task : ℝ))) * p_act * S_ℓ + p_act * ((1 / (6 * (r_task : ℝ))) * S_ℓ)).trans_eq (by field_simp; ring)
  have hres := gershgorin_gram_coercive_and_posDef hr_task G_act (by ext a b; simp [G_act, activeShellPullbackGram, mul_comm])
    (c_diag := (5 / 12 : ℝ) * p_act * S_ℓ) (c_off := (1 / 4 : ℝ) * p_act * S_ℓ) (by positivity) (by nlinarith [mul_pos hp_act hS_pos]) hdiag hoff
  rw [show (5 / 12 : ℝ) * p_act * S_ℓ - (1 / 4 : ℝ) * p_act * S_ℓ = (1 / 6 : ℝ) * p_act * S_ℓ by ring] at hres
  exact ⟨hres.1, fun u => by simpa [quadForm, mul_assoc] using hres.2.1 u, hres.2.2.1, hres.2.2.2⟩

/-- **Secant-Weighted Pullback Gram Floor** (`(1/12) * w_min^2 * p_act * S_ℓ`, `.PosDef`, `.det`). -/
theorem secantPullbackGram_coercive_posDef (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {k m d r_task : ℕ} (μ : Fin r_task → Fin d → ℝ) {R_mu σ_1 σ_hid σ_out ρ_out p_act B_z : ℝ}
    (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out) (hp_act : 0 < p_act)
    {ω : BareRandomEnsemble k m d r_task} (hω : multihopMultiClassGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω)
    (ℓ : Fin (k + 2)) (A : Finset (Fin m)) (b z : Fin m → ℝ)
    (hA_shell : ∀ j ∈ A, |b j - m2ActiveCenter W hz_star| ≤ (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) / 2)
    (hact_coerc : ∀ u : Fin r_task → ℝ, (1 / 6 : ℝ) * p_act * (σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2) * (u ⬝ᵥ u) ≤
      quadForm (activeShellPullbackGram σ_hid σ_out ω ℓ A) u)
    (hz_rms : vecNormSq (fun j => z j - b j) ≤ (m : ℝ) * B_z ^ 2)
    (hBz_ρ : 4 * (B_z / (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ))) ^ 2 ≤ ρ_out)
    (hρ_p : 33 * (r_task : ℝ) * subsetEntropy ρ_out ≤ (1 / 12 : ℝ) * p_act) :
    let w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h); let S_ℓ := σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2
    let G_sec := secantPullbackGram W σ_hid σ_out ω ℓ z
    G_sec.IsHermitian ∧ (∀ u : Fin r_task → ℝ, (1 / 12 : ℝ) * w_min ^ 2 * p_act * S_ℓ * (u ⬝ᵥ u) ≤ quadForm G_sec u) ∧
    G_sec.PosDef ∧ ((1 / 12 : ℝ) * w_min ^ 2 * p_act * S_ℓ) ^ r_task ≤ G_sec.det := by
  classical
  intro w_min S_ℓ G_sec
  obtain ⟨_, hw_pos, hr_pos, _, _, _, hball⟩ := m2ActiveCenter_spec W hz_star
  set z_2 := m2ActiveCenter W hz_star; set r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
  have hS_pos : 0 < S_ℓ := mul_pos (pow_pos hσ_hid _) (sq_pos_of_pos hσ_out)
  let S_pert : Finset (Fin m) := Finset.univ.filter fun j : Fin m => r_act / 2 < |z j - b j|
  have hcard_pert : (S_pert.card : ℝ) ≤ ρ_out * (m : ℝ) := le_of_mul_le_mul_right (by
    calc (S_pert.card : ℝ) * (r_act / 2) ^ 2 = ∑ _j ∈ S_pert, (r_act / 2) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S_pert, (z j - b j) ^ 2 := Finset.sum_le_sum fun j hj => (pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hj).2.le 2).trans_eq (sq_abs _)
      _ ≤ (m : ℝ) * B_z ^ 2 := (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans hz_rms
      _ = (4 * (B_z / r_act) ^ 2 * (m : ℝ)) * (r_act / 2) ^ 2 := by field_simp [hr_pos.ne']; ring
      _ ≤ (ρ_out * (m : ℝ)) * (r_act / 2) ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBz_ρ (Nat.cast_nonneg m)) (sq_nonneg _))
    (sq_pos_of_pos (half_pos hr_pos))
  refine hermitian_coercive_posDef_det G_sec (by ext a b; simp [G_sec, secantPullbackGram, mul_comm]) (by positivity) fun u => ?_
  let v := fun a => multihopPullbackVec σ_hid σ_out ω a ℓ; let F : Fin m → ℝ := fun j => (∑ a : Fin r_task, u a * v a j) ^ 2
  have hF_nn : ∀ j, 0 ≤ F j := fun _ => sq_nonneg _; have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hquad_act : quadForm (activeShellPullbackGram σ_hid σ_out ω ℓ A) u = ∑ j ∈ A, F j := by
    simpa [activeShellPullbackGram, one_mul] using weighted_gram_quadForm A (fun _ => (1 : ℝ)) v u
  have hdrop : w_min ^ 2 * ∑ j ∈ A \ S_pert, F j ≤ quadForm G_sec u := by
    dsimp only [G_sec, secantPullbackGram]
    rw [weighted_gram_quadForm Finset.univ (fun j => (symSecant W.σ W.h (z j)) ^ 2) v u, Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (sq_nonneg _) (hF_nn j))
    obtain ⟨hjA, hjnot⟩ := Finset.mem_sdiff.mp hj
    have hpert : |z j - b j| ≤ r_act / 2 := not_lt.mp fun hlt => hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
    have htri : |z j - z_2| ≤ r_act := by rw [show z j - z_2 = (z j - b j) + (b j - z_2) by ring]; linarith [abs_add_le (z j - b j) (b j - z_2), hA_shell j hjA]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw_pos.le (hball (z j) htri) 2) (hF_nn j)
  have hsplit : ∑ j ∈ A, F j ≤ (∑ j ∈ A \ S_pert, F j) + ∑ j ∈ S_pert, F j := by
    have hff := Finset.sum_filter_add_sum_filter_not A (· ∈ S_pert) F; rw [← Finset.sdiff_eq_filter] at hff
    have hsub : ∑ j ∈ A.filter (· ∈ S_pert), F j ≤ ∑ j ∈ S_pert, F j := Finset.sum_le_sum_of_subset_of_nonneg (fun _ hj => (Finset.mem_filter.mp hj).2) fun _ _ _ => hF_nn _
    linarith
  have hpert_en : ∑ j ∈ S_pert, F j ≤ 33 * (r_task : ℝ) * subsetEntropy ρ_out * S_ℓ * (u ⬝ᵥ u) := by
    calc ∑ j ∈ S_pert, F j ≤ ∑ j ∈ S_pert, (u ⬝ᵥ u) * ∑ a : Fin r_task, v a j ^ 2 :=
          Finset.sum_le_sum fun j _ => by simpa [F, dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun a => v a j)
      _ = (u ⬝ᵥ u) * ∑ a : Fin r_task, ∑ j ∈ S_pert, v a j ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (u ⬝ᵥ u) * ∑ _a : Fin r_task, (33 * subsetEntropy ρ_out * S_ℓ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => by simpa [v, S_ℓ, mul_assoc] using hω.2.2.2.2.2.2.2 a ℓ S_pert hcard_pert) huu
      _ = 33 * (r_task : ℝ) * subsetEntropy ρ_out * S_ℓ * (u ⬝ᵥ u) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hact := hact_coerc u; rw [hquad_act] at hact
  have hcap := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ_p hS_pos.le) huu
  exact ((mul_le_mul_of_nonneg_left (show (1 / 12 : ℝ) * p_act * S_ℓ * (u ⬝ᵥ u) ≤ ∑ j ∈ A \ S_pert, F j by linarith) (sq_nonneg w_min)).trans hdrop).trans_eq' (by ring)

/-- **Off-Shell `(M2)` Tail Silencing**: pointwise `W.φ_tail Z_0` cap and quadratic form ceiling. -/
theorem tailJetPullbackGram_silencing (W : OrderKJetMotherWavelet) {k m d r_task : ℕ}
    (μ : Fin r_task → Fin d → ℝ) {R_mu σ_1 σ_hid σ_out ρ_out : ℝ}
    {ω : BareRandomEnsemble k m d r_task}
    (hω : multihopMultiClassGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω) (ℓ : Fin (k + 2)) :
    let S_ℓ := σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2
    ∀ {Z_0 : ℝ}, W.Z_tail ≤ Z_0 → ∀ (z : Fin m → ℝ) (S_off : Finset (Fin m)),
      (∀ j ∈ S_off, Z_0 ≤ |z j|) →
      (∀ j ∈ S_off, |jetK W.σ W.h W.k_star (z j)| ≤ W.φ_tail Z_0) ∧
      (∀ u : Fin r_task → ℝ,
        0 ≤ quadForm (tailJetPullbackGram W σ_hid σ_out ω ℓ z S_off) u ∧
        quadForm (tailJetPullbackGram W σ_hid σ_out ω ℓ z S_off) u ≤
          (3 / 2 : ℝ) * (r_task : ℝ) * (W.φ_tail Z_0) ^ 2 * S_ℓ * (u ⬝ᵥ u)) := by
  intro S_ℓ Z_0 hZ z S_off hS
  have hpt : ∀ j ∈ S_off, |jetK W.σ W.h W.k_star (z j)| ≤ W.φ_tail Z_0 :=
    fun j hj => (W.htail_localized (z j) (hZ.trans (hS j hj))).trans (W.hφ_anti hZ (hS j hj))
  refine ⟨hpt, fun u => ?_⟩
  let v := fun a => multihopPullbackVec σ_hid σ_out ω a ℓ
  have hq : quadForm (tailJetPullbackGram W σ_hid σ_out ω ℓ z S_off) u =
      ∑ j ∈ S_off, (jetK W.σ W.h W.k_star (z j)) ^ 2 * (∑ a : Fin r_task, u a * v a j) ^ 2 :=
    weighted_gram_quadForm S_off (fun j => (jetK W.σ W.h W.k_star (z j)) ^ 2) v u
  have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine ⟨by rw [hq]; exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
  rw [hq]
  calc ∑ j ∈ S_off, (jetK W.σ W.h W.k_star (z j)) ^ 2 * (∑ a : Fin r_task, u a * v a j) ^ 2
      ≤ ∑ j ∈ S_off, (W.φ_tail Z_0) ^ 2 * ((u ⬝ᵥ u) * ∑ a : Fin r_task, v a j ^ 2) :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hpt j hj) 2))
            (by simpa [dotProduct, sq] using
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun a => v a j))
            (sq_nonneg _) (sq_nonneg _)
    _ = (W.φ_tail Z_0) ^ 2 * (u ⬝ᵥ u) * ∑ a : Fin r_task, ∑ j ∈ S_off, v a j ^ 2 := by
        simp_rw [← mul_assoc]
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (W.φ_tail Z_0) ^ 2 * (u ⬝ᵥ u) * ∑ _a : Fin r_task, ((3 / 2 : ℝ) * S_ℓ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
          (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
            (by simpa [v, S_ℓ, vecNormSq, mul_assoc] using (hω.2.2.2.2.1 a ℓ).2))
          (mul_nonneg (sq_nonneg _) huu)
    _ = (3 / 2 : ℝ) * (r_task : ℝ) * (W.φ_tail Z_0) ^ 2 * S_ℓ * (u ⬝ᵥ u) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Non-outlier neurons with far-tail random bias `|b_j| ≥ Z_0 + r_act / 2` satisfy `Z_0 ≤ |z_j|`. -/
lemma farBias_preactivation_tail_mem {b z Z_0 r_act : ℝ} (hb : Z_0 + r_act / 2 ≤ |b|) (hpert : |z - b| ≤ r_act / 2) : Z_0 ≤ |z| := by
  have h := abs_add_le z (b - z); rw [add_sub_cancel, abs_sub_comm] at h; linarith

/-! ## Section 3 — End-to-End Random-Bias-Shell Ignition (`1 - δ_bias - δ_init`) -/
/-- `N`-, `d`-, `ε_goal`-, and `M_b`-free critical width for joint random-weight & random-bias-grid ignition. -/
def randomBiasCriticalWidth (k r_task : ℕ) (p_act ρ_out δ_bias δ_init : ℝ) : ℕ :=
  max (multihopMultiClassCriticalWidth k r_task ρ_out δ_init)
    (max (Nat.ceil ((16 / p_act) * Real.log (4 * ((k : ℝ) + 2) / δ_bias)) + 1) (Nat.ceil (1 / ρ_out)))
/-- Full random-bias-shell ignition event: active-shell counts in `[1/2, 3/2] * p_act * m`, active-shell
Gram coercivity, secant Gram floor `∝ w_min^2 * p_act`, and off-shell `(M2)` tail silencing. -/
def RandomBiasShellIgnitionEvent (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {k m d r_task M_b : ℕ} (G_b : Fin M_b → ℝ) (μ : Fin r_task → Fin d → ℝ)
    (R_mu σ_1 σ_hid σ_out ρ_out : ℝ) (p : RandomBiasInitEnsemble k m d r_task M_b) : Prop :=
  let z_2 := m2ActiveCenter W hz_star; let w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
  let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ); let p_act : ℝ := ((m2ActiveBiasGrid W hz_star G_b).card : ℝ) / (M_b : ℝ)
  multihopMultiClassGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out p.1 ∧
  ∀ ℓ : Fin (k + 2),
    let A_ℓ := Finset.univ.filter fun j : Fin m => |G_b (p.2 ℓ j) - z_2| ≤ r_act / 2
    let S_ℓ := σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2; let G_act := activeShellPullbackGram σ_hid σ_out p.1 ℓ A_ℓ
    ((1 / 2 : ℝ) * p_act * (m : ℝ) ≤ (A_ℓ.card : ℝ) ∧ (A_ℓ.card : ℝ) ≤ (3 / 2 : ℝ) * p_act * (m : ℝ)) ∧
    (G_act.IsHermitian ∧ (∀ u, (1 / 6 : ℝ) * p_act * S_ℓ * (u ⬝ᵥ u) ≤ quadForm G_act u) ∧
      G_act.PosDef ∧ ((1 / 6 : ℝ) * p_act * S_ℓ) ^ r_task ≤ G_act.det) ∧
    (∀ (z : Fin m → ℝ) {B_z : ℝ}, vecNormSq (fun j => z j - G_b (p.2 ℓ j)) ≤ (m : ℝ) * B_z ^ 2 → 4 * (B_z / r_act) ^ 2 ≤ ρ_out →
      let G_sec := secantPullbackGram W σ_hid σ_out p.1 ℓ z
      G_sec.IsHermitian ∧ (∀ u, (1 / 12 : ℝ) * w_min ^ 2 * p_act * S_ℓ * (u ⬝ᵥ u) ≤ quadForm G_sec u) ∧
      G_sec.PosDef ∧ ((1 / 12 : ℝ) * w_min ^ 2 * p_act * S_ℓ) ^ r_task ≤ G_sec.det) ∧
    (∀ {Z_0 : ℝ}, W.Z_tail ≤ Z_0 → ∀ (z : Fin m → ℝ) (S_off : Finset (Fin m)),
      (∀ j ∈ S_off, Z_0 ≤ |z j|) →
      (∀ j ∈ S_off, |jetK W.σ W.h W.k_star (z j)| ≤ W.φ_tail Z_0) ∧
      (∀ u, 0 ≤ quadForm (tailJetPullbackGram W σ_hid σ_out p.1 ℓ z S_off) u ∧
        quadForm (tailJetPullbackGram W σ_hid σ_out p.1 ℓ z S_off) u ≤
          (3 / 2 : ℝ) * (r_task : ℝ) * (W.φ_tail Z_0) ^ 2 * S_ℓ * (u ⬝ᵥ u)))

/-- **End-to-End High-Probability Random-Bias-Shell Ignition Theorem (`1 - δ_bias - δ_init`)**:
eliminates deterministic `b_ℓ(0) = z_2 1_m` pinning via a single finite union bound combining
`multihopMultiClassGoodEvent_prob` with finite-uniform active-shell Chernoff concentration. -/
theorem randomBiasShellIgnition_prob (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {k m d r_task M_b : ℕ} (hd : 0 < d) (hr_task : 1 ≤ r_task) (hMb : 0 < M_b) (G_b : Fin M_b → ℝ)
    (μ : Fin r_task → Fin d → ℝ)
    {R_mu σ_1 σ_hid σ_out ρ_out δ_bias δ_init : ℝ}
    (hR_mu : 0 ≤ R_mu) (hσ_1 : 0 ≤ σ_1) (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1) (hδ_bias0 : 0 < δ_bias) (hδ_init0 : 0 < δ_init)
    (hδ_sum : δ_bias + δ_init < 1) (hμ : ∀ a : Fin r_task, vecNormSq (μ a) ≤ R_mu ^ 2)
    (hρ_bias : 28512 * (r_task : ℝ) ^ 2 * subsetEntropy ρ_out * Real.log (4 * ((k : ℝ) + 2) * (r_task : ℝ) ^ 2 / δ_bias) ≤
      ((m2ActiveBiasGrid W hz_star G_b).card : ℝ) / (M_b : ℝ))
    (hm_crit : randomBiasCriticalWidth k r_task (((m2ActiveBiasGrid W hz_star G_b).card : ℝ) / (M_b : ℝ)) ρ_out δ_bias δ_init ≤ m) :
    1 - δ_bias - δ_init ≤ unifProb (fun p : RandomBiasInitEnsemble k m d r_task M_b =>
      RandomBiasShellIgnitionEvent W hz_star G_b μ R_mu σ_1 σ_hid σ_out ρ_out p) := by
  classical
  have : Nonempty (Fin M_b) := ⟨⟨0, hMb⟩⟩
  set A_grid := m2ActiveBiasGrid W hz_star G_b; set p_act : ℝ := (A_grid.card : ℝ) / (M_b : ℝ)
  have hr_pos : (0 : ℝ) < (r_task : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr_task)
  have hr1 : (1 : ℝ) ≤ (r_task : ℝ) := Nat.one_le_cast.mpr hr_task
  have hlog1 : (1 : ℝ) ≤ Real.log (4 * ((k : ℝ) + 2) * (r_task : ℝ) ^ 2 / δ_bias) := by
    have h3 : Real.exp 1 ≤ 3 := (real_exp_le_one_add_sq_of_le_one (x := 1) le_rfl).trans (by norm_num)
    have hkr : (2 : ℝ) ≤ ((k : ℝ) + 2) * (r_task : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg ((r_task : ℝ) - 1)]
    have h8 : (8 : ℝ) ≤ 4 * ((k : ℝ) + 2) * (r_task : ℝ) ^ 2 / δ_bias := by rw [le_div_iff₀ hδ_bias0]; nlinarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hse_pos : 0 < subsetEntropy ρ_out := subsetEntropy_pos hρ0 hρ1
  have hρ_p : 33 * (r_task : ℝ) * subsetEntropy ρ_out ≤ (1 / 12 : ℝ) * p_act := by
    have h28 : 28512 * ((r_task : ℝ) ^ 2 * subsetEntropy ρ_out) ≤ p_act := by
      have h := (mul_le_mul_of_nonneg_left hlog1 (by positivity : 0 ≤ 28512 * (r_task : ℝ) ^ 2 * subsetEntropy ρ_out)).trans hρ_bias
      rw [mul_one, mul_assoc] at h; exact h
    have hr_sq : (r_task : ℝ) * subsetEntropy ρ_out ≤ (r_task : ℝ) ^ 2 * subsetEntropy ρ_out :=
      mul_le_mul_of_nonneg_right (by nlinarith) hse_pos.le
    have hsq_nn : 0 ≤ (r_task : ℝ) ^ 2 * subsetEntropy ρ_out := by positivity
    rw [mul_assoc]; linarith
  have hp_pos : 0 < p_act := by
    have : 0 < 33 * (r_task : ℝ) * subsetEntropy ρ_out := by positivity
    linarith
  have hm_init : multihopMultiClassCriticalWidth k r_task ρ_out δ_init ≤ m := le_trans (le_max_left _ _) hm_crit
  have hm_cnt : (16 / p_act) * Real.log (4 * ((k : ℝ) + 2) / δ_bias) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm_crit)))
  have hm_ρ : 1 ≤ ρ_out * (m : ℝ) :=
    ((div_le_iff₀ hρ0).mp ((Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm_crit)))).trans_eq (mul_comm _ _)
  let GoodW := fun ω : BareRandomEnsemble k m d r_task => multihopMultiClassGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out ω
  let BadW := fun p : RandomBiasInitEnsemble k m d r_task M_b => ¬ GoodW p.1
  let BadCnt := fun p : RandomBiasInitEnsemble k m d r_task M_b =>
    ∃ ℓ : Fin (k + 2), ¬ ((1 / 2 : ℝ) * p_act * (m : ℝ) ≤ ((activeShellNeurons A_grid (p.2 ℓ)).card : ℝ) ∧
      ((activeShellNeurons A_grid (p.2 ℓ)).card : ℝ) ≤ (3 / 2 : ℝ) * p_act * (m : ℝ))
  let BadGramB := fun (ω : BareRandomEnsemble k m d r_task) (ι : BiasGridEnsemble k m M_b) =>
    ∃ ℓ : Fin (k + 2), ∃ a : Fin r_task, ∃ b : Fin r_task,
      ¬ (|activeShellPullbackGram σ_hid σ_out ω ℓ (activeShellNeurons A_grid (ι ℓ)) a b - p_act * multihopPullbackGram σ_hid σ_out ω ℓ a b| ≤
        (1 / (12 * (r_task : ℝ))) * p_act * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2)
  have hpW : unifProb BadW ≤ δ_init := by
    have h1 := multihopMultiClassGoodEvent_prob hd hr_task μ hR_mu hσ_1 hσ_hid hσ_out hρ0 hρ1 hδ_init0 (by linarith) hμ hm_init
    have h2 : unifProb (fun ω : BareRandomEnsemble k m d r_task => ¬ GoodW ω) ≤ δ_init := by rw [unifProb_compl]; linarith
    simpa [BadW] using (unifProb_equiv_fst_eq (Equiv.refl (RandomBiasInitEnsemble k m d r_task M_b)) (fun ω => ¬ GoodW ω)).trans_le h2
  have hpCnt : unifProb BadCnt ≤ δ_bias / 2 := by
    have hexp : Real.exp (-(p_act * (m : ℝ)) / 16) ≤ δ_bias / (4 * ((k : ℝ) + 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hm_cnt hp_pos.le
      rw [show p_act * ((16 / p_act) * Real.log (4 * ((k : ℝ) + 2) / δ_bias)) = 16 * Real.log (4 * ((k : ℝ) + 2) / δ_bias) by field_simp [hp_pos.ne']] at hmul
      have hdiv : -(p_act * (m : ℝ)) / 16 ≤ -Real.log (4 * ((k : ℝ) + 2) / δ_bias) := by linarith
      exact (Real.exp_le_exp.mpr hdiv).trans_eq (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
    have hper : ∀ ℓ : Fin (k + 2), unifProb (fun ι : BiasGridEnsemble k m M_b =>
        ¬ ((1 / 2 : ℝ) * p_act * (m : ℝ) ≤ ((activeShellNeurons A_grid (ι ℓ)).card : ℝ) ∧
           ((activeShellNeurons A_grid (ι ℓ)).card : ℝ) ≤ (3 / 2 : ℝ) * p_act * (m : ℝ))) ≤ δ_bias / (2 * ((k : ℝ) + 2)) := fun ℓ => by
      have h1 := biasGrid_active_count_chernoff (m := m) hMb A_grid
      have h2 : unifProb (fun ι_ℓ : Fin m → Fin M_b => ¬ ((1 / 2 : ℝ) * p_act * (m : ℝ) ≤ ((activeShellNeurons A_grid ι_ℓ).card : ℝ) ∧
          ((activeShellNeurons A_grid ι_ℓ).card : ℝ) ≤ (3 / 2 : ℝ) * p_act * (m : ℝ))) ≤ 2 * Real.exp (-(p_act * (m : ℝ)) / 16) := by rw [unifProb_compl]; linarith
      exact ((unifProb_equiv_fst_eq (biasLayerSplit (k := k) (m := m) (M_b := M_b) ℓ) _).trans_le h2).trans
        ((mul_le_mul_of_nonneg_left hexp (by norm_num)).trans_eq (by field_simp; ring))
    have hbd : unifProb (fun ι : BiasGridEnsemble k m M_b => ∃ ℓ : Fin (k + 2), ¬ ((1 / 2 : ℝ) * p_act * (m : ℝ) ≤
        ((activeShellNeurons A_grid (ι ℓ)).card : ℝ) ∧ ((activeShellNeurons A_grid (ι ℓ)).card : ℝ) ≤ (3 / 2 : ℝ) * p_act * (m : ℝ))) ≤ δ_bias / 2 :=
      (unifProb_exists_fin_mul_le _ hper).trans_eq (by push_cast; field_simp)
    simpa [BadCnt] using (unifProb_equiv_snd_eq (Equiv.refl (RandomBiasInitEnsemble k m d r_task M_b)) _).trans_le hbd
  have hpGram : unifProb (fun p : RandomBiasInitEnsemble k m d r_task M_b => GoodW p.1 ∧ BadGramB p.1 p.2) ≤ δ_bias / 2 := by
    refine unifProb_prod_cond_le GoodW BadGramB (by positivity) fun ω hω => ?_
    have hdiv_g : Real.log (4 * ((k : ℝ) + 2) * (r_task : ℝ) ^ 2 / δ_bias) ≤ p_act / (28512 * (r_task : ℝ) ^ 2 * subsetEntropy ρ_out) :=
      (le_div_iff₀ (by positivity)).mpr (hρ_bias.trans_eq' (by ring))
    have hexp_g : Real.exp (-(p_act / (28512 * (r_task : ℝ) ^ 2 * subsetEntropy ρ_out))) ≤ δ_bias / (4 * ((k : ℝ) + 2) * (r_task : ℝ) ^ 2) :=
      (Real.exp_le_exp.mpr (neg_le_neg hdiv_g)).trans_eq (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
    have hentry : ∀ ℓ : Fin (k + 2), ∀ a b : Fin r_task, unifProb (fun ι : BiasGridEnsemble k m M_b =>
          ¬ (|activeShellPullbackGram σ_hid σ_out ω ℓ (activeShellNeurons A_grid (ι ℓ)) a b - p_act * multihopPullbackGram σ_hid σ_out ω ℓ a b| ≤
            (1 / (12 * (r_task : ℝ))) * p_act * σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2)) ≤
          δ_bias / (2 * ((k : ℝ) + 2) * (r_task : ℝ) ^ 2) := fun ℓ a b => by
      set S_ℓ : ℝ := σ_hid ^ (2 * (k + 1 - ℓ.val)) * σ_out ^ 2; have hS_pos : 0 < S_ℓ := mul_pos (pow_pos hσ_hid _) (sq_pos_of_pos hσ_out)
      set c : Fin m → ℝ := fun j => multihopPullbackVec σ_hid σ_out ω a ℓ j * multihopPullbackVec σ_hid σ_out ω b ℓ j
      set M_inf : ℝ := 33 * subsetEntropy ρ_out * S_ℓ; set V : ℝ := (99 / 2 : ℝ) * subsetEntropy ρ_out * S_ℓ ^ 2
      set τ : ℝ := (1 / (12 * (r_task : ℝ))) * p_act * S_ℓ; set l : ℝ := 1 / (1188 * (r_task : ℝ) * subsetEntropy ρ_out * S_ℓ)
      have hsing : ∀ x : Fin r_task, ∀ j : Fin m, multihopPullbackVec σ_hid σ_out ω x ℓ j ^ 2 ≤ M_inf :=
        fun x j => by simpa [M_inf, S_ℓ, mul_assoc] using hω.2.2.2.2.2.2.2 x ℓ {j} (by simpa using hm_ρ)
      have hcM : ∀ j : Fin m, |c j| ≤ M_inf := fun j => by
        have h1 := hsing a j; have h2 := hsing b j; rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (multihopPullbackVec σ_hid σ_out ω a ℓ j + multihopPullbackVec σ_hid σ_out ω b ℓ j),
          sq_nonneg (multihopPullbackVec σ_hid σ_out ω a ℓ j - multihopPullbackVec σ_hid σ_out ω b ℓ j)]
      have hcV : ∑ j : Fin m, (c j) ^ 2 ≤ V := by
        calc ∑ j : Fin m, (c j) ^ 2 ≤ M_inf * vecNormSq (multihopPullbackVec σ_hid σ_out ω b ℓ) :=
              (Finset.sum_le_sum fun j _ => by dsimp [c]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hsing a j) (sq_nonneg _)).trans_eq (Finset.mul_sum ..).symm
          _ ≤ M_inf * ((3 / 2 : ℝ) * S_ℓ) := mul_le_mul_of_nonneg_left (by simpa [S_ℓ, mul_assoc] using (hω.2.2.2.2.1 b ℓ).2) (by dsimp [M_inf]; positivity)
          _ = V := by dsimp [M_inf, V]; ring
      have hlM : l * M_inf ≤ 1 := by
        rw [show l * M_inf = 1 / (36 * (r_task : ℝ)) by
          dsimp only [l, M_inf]; rw [one_div_mul_eq_div, div_eq_div_iff (by positivity) (by positivity)]; ring, div_le_one (by positivity)]; linarith
      have hch := weighted_bernoulli_grid_chernoff hMb A_grid c (τ := τ) hcM hcV (by dsimp [l]; positivity) hlM; dsimp only at hch
      rw [show -(l * τ) + p_act * l ^ 2 * V = -(p_act / (28512 * (r_task : ℝ) ^ 2 * subsetEntropy ρ_out)) by
        set E := subsetEntropy ρ_out; dsimp only [l, τ, V]
        have h1 : 1 / (1188 * (r_task : ℝ) * E * S_ℓ) * (1 / (12 * (r_task : ℝ)) * p_act * S_ℓ) = 2 * (p_act / (28512 * (r_task : ℝ) ^ 2 * E)) := by field_simp [hr_pos.ne', hse_pos.ne', hS_pos.ne']; ring
        have h2 : p_act * (1 / (1188 * (r_task : ℝ) * E * S_ℓ)) ^ 2 * ((99 / 2 : ℝ) * E * S_ℓ ^ 2) = p_act / (28512 * (r_task : ℝ) ^ 2 * E) := by field_simp [hr_pos.ne', hse_pos.ne', hS_pos.ne']; ring
        rw [h1, h2]; ring] at hch
      have hproj := unifProb_equiv_fst_eq (biasLayerSplit (k := k) (m := m) (M_b := M_b) ℓ)
        (fun ι_ℓ : Fin m → Fin M_b => ¬ (|activeShellPullbackGram σ_hid σ_out ω ℓ (activeShellNeurons A_grid ι_ℓ) a b - p_act * multihopPullbackGram σ_hid σ_out ω ℓ a b| ≤ τ))
      have hmono := unifProb_mono (fun (ι_ℓ : Fin m → Fin M_b) h => le_of_not_ge (by simpa [activeShellPullbackGram, multihopPullbackGram, dotProduct, c] using h) :
        ∀ ι_ℓ, ¬ (|activeShellPullbackGram σ_hid σ_out ω ℓ (activeShellNeurons A_grid ι_ℓ) a b - p_act * multihopPullbackGram σ_hid σ_out ω ℓ a b| ≤ τ) →
          τ ≤ |(∑ j ∈ activeShellNeurons A_grid ι_ℓ, c j) - p_act * ∑ j : Fin m, c j|)
      exact (show _ ≤ 2 * Real.exp (-(p_act / (28512 * (r_task : ℝ) ^ 2 * subsetEntropy ρ_out))) by simpa [biasLayerSplit, τ, S_ℓ, mul_assoc] using hproj.trans_le (hmono.trans hch)).trans
        ((mul_le_mul_of_nonneg_left hexp_g (by norm_num)).trans_eq (by field_simp; ring))
    exact (unifProb_exists_fin_mul_le _ fun ℓ => unifProb_exists_fin_mul_le _ fun a => unifProb_exists_fin_mul_le _ fun b => hentry ℓ a b).trans_eq
      (by push_cast; field_simp [hr_pos.ne'])
  have hcov : ∀ p : RandomBiasInitEnsemble k m d r_task M_b,
      ¬ RandomBiasShellIgnitionEvent W hz_star G_b μ R_mu σ_1 σ_hid σ_out ρ_out p →
      BadW p ∨ (BadCnt p ∨ (GoodW p.1 ∧ BadGramB p.1 p.2)) := fun p hnot => by
    by_contra hok; push Not at hok; obtain ⟨hW, hC, hG⟩ := hok
    have hW' : GoodW p.1 := not_not.mp hW; dsimp [BadCnt, BadGramB] at hC hG; push Not at hC hG
    refine hnot ⟨hW', fun ℓ => ?_⟩
    have hA_eq : (Finset.univ.filter fun j : Fin m => |G_b (p.2 ℓ j) - m2ActiveCenter W hz_star| ≤
        (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) / 2) = activeShellNeurons A_grid (p.2 ℓ) := by
      ext j; simp [activeShellNeurons, A_grid, m2ActiveBiasGrid]
    have hact := activeShellPullbackGram_coercive_posDef hr_task μ hσ_hid hσ_out hp_pos hW' ℓ (activeShellNeurons A_grid (p.2 ℓ)) (hG hW' ℓ)
    exact ⟨by rw [hA_eq]; exact hC ℓ, by rw [hA_eq]; exact hact,
      fun z B_z hz_rms hBz_ρ =>
        secantPullbackGram_coercive_posDef W hz_star μ hσ_hid hσ_out hp_pos hW' ℓ
          (activeShellNeurons A_grid (p.2 ℓ)) (fun j => G_b (p.2 ℓ j)) z
          (fun j hj => by simpa [activeShellNeurons, A_grid, m2ActiveBiasGrid] using hj)
          hact.2.1 hz_rms hBz_ρ hρ_p,
      fun {Z_0} hZ0 z S_off hS => tailJetPullbackGram_silencing W μ hW' ℓ hZ0 z S_off hS⟩
  have hnot_le : unifProb (fun p : RandomBiasInitEnsemble k m d r_task M_b =>
      ¬ RandomBiasShellIgnitionEvent W hz_star G_b μ R_mu σ_1 σ_hid σ_out ρ_out p) ≤ δ_bias + δ_init := by
    linarith [unifProb_mono hcov, unifProb_or_le BadW (fun p => BadCnt p ∨ (GoodW p.1 ∧ BadGramB p.1 p.2)),
      unifProb_or_le BadCnt (fun p => GoodW p.1 ∧ BadGramB p.1 p.2)]
  rw [unifProb_compl] at hnot_le; linarith

end
end Paper.Chapters.Ch15_SpacetimeRatchetClosure.RandomBiasShellIgnition
