module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCWiring.ActiveBulkMarkov
public import Paper.Library.RatchetFlow.GrassmannAMGM.SchurComplementInvariance

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.AffineAugmentedBareReLUSchur`

Pure-`(M2)`, limit-free algebraic resolution of DC-centering (`P_⊥`) and imbalanced-mass Markov:
1. `affine_augmented_bare_relu_gradient_floor`: `2×2` block-triangular Schur complement on
   `Π_val = span{e_1, col(U_val)}` cancelling DC `h_dc` via `g_b = Rᵀ e_1` under `η_b ≥ γ_b η_W > 0`.
2. `bare_relu_dc_counterexample_resolved`: concrete `N = 4, C = 2, m = 2` bare-ReLU (`H ≥ 0`)
   witness where `g_W = 0` (`η_b = 0` freezes) and `P_⊥`-leak `3√2 > √2 = √μ_act`, yet `δ_intra = 0`
   and `G_comb > 0` satisfies the Schur floor.
3. `valley_balanced_measure_markov_active_bulk` & `dc_cancelling_bias_gauge_identity`:
   valley-balanced `μ_bar` active-bulk Markov floor (`0` `1/π_min` blow-up) and exact DC-cancelling
   bias gauge `b_ℓ(0) = z_2 • 1 - σ(z_2) • (W_ℓ(0) *ᵥ 1)`.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.AffineAugmentedBareReLUSchur

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (gram quadForm RelLower quadForm_gram_eq_sum_sq)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_add_le)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
  (BareMLPParam bareMLPZTrace bareMLPZTrace_zero bareMLPZTrace_succ)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (valleyFinset valleyCard valleyAvg generalStageZTrace)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
  (frobInner frobSq_nonneg frobInner_sq_le_mul_frobSq rev_triangle_frobSq)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Affine-Augmented `2×2` Block-Triangular Schur Complement on `Π_val` -/

/-- Unit DC vector `e_1 = (1 / √N) · 1_N` on `Fin N → ℝ`. -/
def unitDCVec (N : ℕ) : Fin N → ℝ := fun _ => 1 / Real.sqrt (N : ℝ)

/-- Rank-1 outer product `u ⊗ v` as a `p × q` real matrix. -/
def vecOuter {p q : ℕ} (u : Fin p → ℝ) (v : Fin q → ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j => u i * v j

/-- Orthogonal projector `Π_val = e_1 ⊗ e_1 + U_val U_valᵀ` onto `span{e_1, col(U_val)}`. -/
def affineValleyProj {N r : ℕ} (U_val : Matrix (Fin N) (Fin r) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  vecOuter (unitDCVec N) (unitDCVec N) + U_val * U_valᵀ

lemma unitDCVec_dot_self {N : ℕ} (hN : 1 ≤ N) : unitDCVec N ⬝ᵥ unitDCVec N = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  simp only [dotProduct, unitDCVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (N : ℝ) * (1 / Real.sqrt (N : ℝ) * (1 / Real.sqrt (N : ℝ))) =
    (N : ℝ) / Real.sqrt (N : ℝ) ^ 2 by ring, Real.sq_sqrt hN_pos.le, div_self hN_pos.ne']

lemma frobSq_vecOuter {p q : ℕ} (u : Fin p → ℝ) (v : Fin q → ℝ) :
    frobSq (vecOuter u v) = vecNormSq u * vecNormSq v := by
  unfold frobSq vecOuter vecNormSq
  simp only [Matrix.of_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]

lemma frobSq_mul_ge_of_relLower {m r C : ℕ} (H_val : Matrix (Fin r) (Fin m) ℝ)
    (R_val : Matrix (Fin r) (Fin C) ℝ) {μ_act : ℝ}
    (hRel : RelLower (1 : Matrix (Fin r) (Fin r) ℝ) (gram H_valᵀ) μ_act) :
    μ_act * frobSq R_val ≤ frobSq (H_valᵀ * R_val) := by
  have hL : μ_act * frobSq R_val =
      ∑ c : Fin C, μ_act * quadForm (1 : Matrix (Fin r) (Fin r) ℝ) (fun a => R_val a c) := by
    unfold frobSq quadForm; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp [dotProduct, sq]
  have hR : frobSq (H_valᵀ * R_val) = ∑ c : Fin C, quadForm (gram H_valᵀ) (fun a => R_val a c) := by
    unfold frobSq; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_; rw [quadForm_gram_eq_sum_sq]
    exact Finset.sum_congr rfl fun _ _ => by simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hL, hR]; exact Finset.sum_le_sum fun c _ => hRel (fun a => R_val a c)

private lemma frobSq_mul_le_of_op_bound {N m C : ℕ} (A : Matrix (Fin N) (Fin m) ℝ)
    (Z : Matrix (Fin N) (Fin C) ℝ) {δ : ℝ}
    (hOp : ∀ v : Fin N → ℝ, vecNorm (Aᵀ *ᵥ v) ≤ δ * vecNorm v) :
    frobSq (Aᵀ * Z) ≤ δ ^ 2 * frobSq Z := by
  have hL : frobSq (Aᵀ * Z) = ∑ c : Fin C, vecNorm (Aᵀ *ᵥ fun s => Z s c) ^ 2 := by
    unfold frobSq; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [sq_vecNorm]; unfold vecNormSq
    exact Finset.sum_congr rfl fun _ _ => by simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hR : δ ^ 2 * frobSq Z = ∑ c : Fin C, (δ * vecNorm (fun s => Z s c)) ^ 2 := by
    unfold frobSq; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_pow, sq_vecNorm]; rfl
  rw [hL, hR]; exact Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (vecNorm_nonneg _) (hOp _) 2

private lemma affineValleyProj_props {N r : ℕ} (hN : 1 ≤ N)
    (U_val : Matrix (Fin N) (Fin r) ℝ) (hU : U_valᵀ * U_val = 1) (hU_dc : U_valᵀ *ᵥ unitDCVec N = 0) :
    let P_val := affineValleyProj U_val; let P_intra := (1 : Matrix (Fin N) (Fin N) ℝ) - P_val
    P_valᵀ = P_val ∧ P_intraᵀ = P_intra ∧ P_val * P_val = P_val ∧ P_val * P_intra = 0 ∧ P_intra * P_val = 0 := by
  intro P_val P_intra
  have hE_symm : (vecOuter (unitDCVec N) (unitDCVec N))ᵀ = vecOuter (unitDCVec N) (unitDCVec N) := by
    ext s t; simp [vecOuter, mul_comm]
  have hPi_symm : P_valᵀ = P_val := by
    dsimp [P_val, affineValleyProj]; rw [Matrix.transpose_add, hE_symm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hEE : vecOuter (unitDCVec N) (unitDCVec N) * vecOuter (unitDCVec N) (unitDCVec N) =
      vecOuter (unitDCVec N) (unitDCVec N) := by
    ext s t; simp only [Matrix.mul_apply, vecOuter, Matrix.of_apply]
    rw [show ∑ k : Fin N, unitDCVec N s * unitDCVec N k * (unitDCVec N k * unitDCVec N t) =
      (unitDCVec N ⬝ᵥ unitDCVec N) * (unitDCVec N s * unitDCVec N t) by
        rw [dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, unitDCVec_dot_self hN, one_mul]
  have hEU : vecOuter (unitDCVec N) (unitDCVec N) * U_val = 0 := by
    ext s a; simp only [Matrix.mul_apply, vecOuter, Matrix.of_apply, Matrix.zero_apply]
    have h0 : ∑ k : Fin N, U_val k a * unitDCVec N k = 0 := by
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congrFun hU_dc a
    rw [show ∑ k : Fin N, unitDCVec N s * unitDCVec N k * U_val k a =
      unitDCVec N s * ∑ k : Fin N, U_val k a * unitDCVec N k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, h0, mul_zero]
  have hUE : U_valᵀ * vecOuter (unitDCVec N) (unitDCVec N) = 0 := by
    rw [show U_valᵀ * vecOuter (unitDCVec N) (unitDCVec N) =
      (vecOuter (unitDCVec N) (unitDCVec N) * U_val)ᵀ by rw [Matrix.transpose_mul, hE_symm], hEU, Matrix.transpose_zero]
  have hPi_idem : P_val * P_val = P_val := by
    dsimp [P_val, affineValleyProj]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hEE, ← Matrix.mul_assoc (vecOuter _ _) U_val, hEU,
      Matrix.zero_mul, Matrix.mul_assoc U_val U_valᵀ (vecOuter _ _), hUE, Matrix.mul_zero,
      Matrix.mul_assoc U_val U_valᵀ (U_val * U_valᵀ), ← Matrix.mul_assoc U_valᵀ U_val, hU, Matrix.one_mul, add_zero, zero_add]
  exact ⟨hPi_symm, by simp [P_intra, Matrix.transpose_sub, hPi_symm], hPi_idem,
    by simp [P_intra, Matrix.mul_sub, hPi_idem], by simp [P_intra, Matrix.sub_mul, hPi_idem]⟩

/-- **Affine-Augmented `2×2` Block-Triangular Schur Complement Gradient Floor**:
Cancels arbitrary uncentered DC energy `h_dc = Hᵀ e_1` via `g_b = Rᵀ e_1` under `η_b ≥ γ_b η_W > 0`,
yielding `G_comb = η_W ‖g_W‖_F² + η_b ‖g_b‖_2² ≥ (η_W μ_act / (4 (1 + ‖h_dc‖_2² / γ_b))) ‖R_val‖_F²`
strictly **even when `g_W = 0`**. -/
theorem affine_augmented_bare_relu_gradient_floor
    {N m r C : ℕ} (hN : 1 ≤ N)
    (U_val : Matrix (Fin N) (Fin r) ℝ) (H : Matrix (Fin N) (Fin m) ℝ)
    (R : Matrix (Fin N) (Fin C) ℝ) {μ_act δ_intra η_W η_b γ_b : ℝ}
    (hU : U_valᵀ * U_val = 1) (hU_dc : U_valᵀ *ᵥ unitDCVec N = 0)
    (hμ : 0 < μ_act) (hδ : 0 ≤ δ_intra) (hηW : 0 < η_W) (hγb : 0 < γ_b) (hηb : γ_b * η_W ≤ η_b)
    (hCoerc : μ_act * frobSq (U_valᵀ * R) ≤ frobSq ((U_valᵀ * H)ᵀ * (U_valᵀ * R)))
    (hIntra_op : ∀ v : Fin N → ℝ,
      vecNorm ((((1 : Matrix (Fin N) (Fin N) ℝ) - affineValleyProj U_val) * H)ᵀ *ᵥ v) ≤ δ_intra * vecNorm v)
    (hLeak : δ_intra * Real.sqrt (frobSq (((1 : Matrix (Fin N) (Fin N) ℝ) - affineValleyProj U_val) * R)) ≤
      (1 / 2 : ℝ) * Real.sqrt (μ_act * frobSq (U_valᵀ * R))) :
    let e_1 := unitDCVec N; let P_val := affineValleyProj U_val
    let P_intra := (1 : Matrix (Fin N) (Fin N) ℝ) - P_val
    let H_val := U_valᵀ * H; let h_dc := Hᵀ *ᵥ e_1; let H_intra := P_intra * H
    let R_val := U_valᵀ * R; let g_b := Rᵀ *ᵥ e_1; let R_intra := P_intra * R
    let g_W := Hᵀ * R; let G_comb := η_W * frobSq g_W + η_b * vecNormSq g_b
    g_W = H_valᵀ * R_val + vecOuter h_dc g_b + H_intraᵀ * R_intra ∧
    H_valᵀ * R_val = g_W - vecOuter h_dc g_b - H_intraᵀ * R_intra ∧
    (1 / 4 : ℝ) * μ_act * frobSq R_val ≤ (Real.sqrt (frobSq g_W) + vecNorm h_dc * vecNorm g_b) ^ 2 ∧
    (Real.sqrt (frobSq g_W) + vecNorm h_dc * vecNorm g_b) ^ 2 ≤
      (1 + vecNormSq h_dc / γ_b) * (frobSq g_W + γ_b * vecNormSq g_b) ∧
    (η_W * μ_act / (4 * (1 + vecNormSq h_dc / γ_b))) * frobSq R_val ≤ G_comb ∧
    (0 < frobSq R_val → 0 < G_comb) := by
  intro e_1 P_val P_intra H_val h_dc H_intra R_val g_b R_intra g_W G_comb
  obtain ⟨hPi_symm, hP_symm, hPi_idem, hPiP, hPPi⟩ := affineValleyProj_props hN U_val hU hU_dc
  have hSplit : g_W = H_valᵀ * R_val + vecOuter h_dc g_b + H_intraᵀ * R_intra := by
    have hHR : Hᵀ * R = (P_val * H)ᵀ * (P_val * R) + H_intraᵀ * R_intra := by
      have h1 : H = P_val * H + H_intra := by simp only [H_intra, P_intra, Matrix.sub_mul, Matrix.one_mul]; abel
      have h2 : R = P_val * R + R_intra := by simp only [R_intra, P_intra, Matrix.sub_mul, Matrix.one_mul]; abel
      nth_rw 1 [h1, h2]; rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      have hc1 : (P_val * H)ᵀ * R_intra = 0 := by
        dsimp [R_intra]; rw [Matrix.transpose_mul, hPi_symm, Matrix.mul_assoc,
          ← Matrix.mul_assoc P_val P_intra, hPiP, Matrix.zero_mul, Matrix.mul_zero]
      have hc2 : H_intraᵀ * (P_val * R) = 0 := by
        dsimp [H_intra]; rw [Matrix.transpose_mul, hP_symm, Matrix.mul_assoc,
          ← Matrix.mul_assoc P_intra P_val, hPPi, Matrix.zero_mul, Matrix.mul_zero]
      rw [hc1, hc2, add_zero, zero_add]
    have hPi_prod : (P_val * H)ᵀ * (P_val * R) = H_valᵀ * R_val + vecOuter h_dc g_b := by
      rw [Matrix.transpose_mul, hPi_symm, Matrix.mul_assoc, ← Matrix.mul_assoc P_val P_val, hPi_idem]
      dsimp [P_val, affineValleyProj, H_val, R_val]; rw [Matrix.add_mul, Matrix.mul_add, add_comm]
      congr 1
      · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc]
      · ext j c; simp only [Matrix.mul_apply, vecOuter, Matrix.of_apply, Matrix.transpose_apply,
          Matrix.mulVec, dotProduct, h_dc, g_b]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    exact hHR.trans (by rw [hPi_prod])
  have hCancel : H_valᵀ * R_val = g_W - vecOuter h_dc g_b - H_intraᵀ * R_intra := by rw [hSplit]; abel
  have hIntra_sq : frobSq (-(H_intraᵀ * R_intra)) ≤ (1 / 2 : ℝ) ^ 2 * frobSq (H_valᵀ * R_val) := by
    have hLeak_sq : δ_intra ^ 2 * frobSq R_intra ≤ (1 / 2 : ℝ) ^ 2 * (μ_act * frobSq R_val) := by
      have hsq := pow_le_pow_left₀ (mul_nonneg hδ (Real.sqrt_nonneg _)) hLeak 2
      rwa [mul_pow, mul_pow, Real.sq_sqrt (frobSq_nonneg _), Real.sq_sqrt (mul_nonneg hμ.le (frobSq_nonneg _))] at hsq
    rw [show frobSq (-(H_intraᵀ * R_intra)) = frobSq (H_intraᵀ * R_intra) by simp [frobSq]]
    exact (frobSq_mul_le_of_op_bound H_intra R_intra hIntra_op).trans
      (hLeak_sq.trans (mul_le_mul_of_nonneg_left hCoerc (by positivity)))
  have hRev : (1 / 4 : ℝ) * μ_act * frobSq R_val ≤ frobSq (g_W - vecOuter h_dc g_b) := by
    have h1 := rev_triangle_frobSq (H_valᵀ * R_val) (-(H_intraᵀ * R_intra)) (θ := 1 / 2)
      (by norm_num) (by norm_num) hIntra_sq
    rw [show H_valᵀ * R_val - -(H_intraᵀ * R_intra) = g_W - vecOuter h_dc g_b by rw [hCancel]; abel] at h1
    nlinarith [hCoerc, h1]
  have hTri : frobSq (g_W - vecOuter h_dc g_b) ≤ (Real.sqrt (frobSq g_W) + vecNorm h_dc * vecNorm g_b) ^ 2 := by
    have hexp : frobSq (g_W - vecOuter h_dc g_b) =
        frobSq g_W - 2 * frobInner g_W (vecOuter h_dc g_b) + (vecNorm h_dc * vecNorm g_b) ^ 2 := by
      rw [mul_pow, sq_vecNorm, sq_vecNorm, ← frobSq_vecOuter]
      simp only [frobSq, frobInner, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hcs : -frobInner g_W (vecOuter h_dc g_b) ≤ Real.sqrt (frobSq g_W) * (vecNorm h_dc * vecNorm g_b) := by
      have h1 : |frobInner g_W (vecOuter h_dc g_b)| ≤ Real.sqrt (frobSq g_W) * Real.sqrt (frobSq (vecOuter h_dc g_b)) := by
        rw [← Real.sqrt_mul (frobSq_nonneg g_W), ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (frobInner_sq_le_mul_frobSq _ _)
      rw [frobSq_vecOuter, Real.sqrt_mul (vecNormSq_nonneg h_dc)] at h1; exact (neg_le_abs _).trans h1
    rw [hexp]; nlinarith [hcs, Real.sq_sqrt (frobSq_nonneg g_W)]
  have hYoung : (Real.sqrt (frobSq g_W) + vecNorm h_dc * vecNorm g_b) ^ 2 ≤
      (1 + vecNormSq h_dc / γ_b) * (frobSq g_W + γ_b * vecNormSq g_b) := by
    have h1 : γ_b * (1 + vecNormSq h_dc / γ_b) = γ_b + vecNormSq h_dc := by field_simp [hγb.ne']
    have hdiff : γ_b * ((1 + vecNormSq h_dc / γ_b) * (frobSq g_W + γ_b * vecNormSq g_b) -
        (Real.sqrt (frobSq g_W) + vecNorm h_dc * vecNorm g_b) ^ 2) =
        (vecNorm h_dc * Real.sqrt (frobSq g_W) - γ_b * vecNorm g_b) ^ 2 := by
      rw [mul_sub, ← mul_assoc, h1, add_sq, sub_sq, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (frobSq_nonneg g_W), sq_vecNorm h_dc, sq_vecNorm g_b]; ring
    linarith [nonneg_of_mul_nonneg_right (hdiff.symm ▸ sq_nonneg _) hγb]
  have hDen_pos : 0 < 1 + vecNormSq h_dc / γ_b :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (vecNormSq_nonneg _) hγb.le)
  have hFloor : (η_W * μ_act / (4 * (1 + vecNormSq h_dc / γ_b))) * frobSq R_val ≤ G_comb := by
    have hdiv : (μ_act / (4 * (1 + vecNormSq h_dc / γ_b))) * frobSq R_val ≤ frobSq g_W + γ_b * vecNormSq g_b := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + vecNormSq h_dc / γ_b))]
      calc μ_act * frobSq R_val = 4 * ((1 / 4 : ℝ) * μ_act * frobSq R_val) := by ring
        _ ≤ 4 * ((1 + vecNormSq h_dc / γ_b) * (frobSq g_W + γ_b * vecNormSq g_b)) := by linarith [(hRev.trans hTri).trans hYoung]
        _ = (frobSq g_W + γ_b * vecNormSq g_b) * (4 * (1 + vecNormSq h_dc / γ_b)) := by ring
    have hGcomb_ge : η_W * (frobSq g_W + γ_b * vecNormSq g_b) ≤ G_comb := by
      dsimp [G_comb]; nlinarith [hηb, vecNormSq_nonneg g_b]
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hdiv hηW.le).trans hGcomb_ge)
  exact ⟨hSplit, hCancel, hRev.trans hTri, hYoung, hFloor, fun hRpos => lt_of_lt_of_le (by positivity) hFloor⟩

/-- **Concrete `N = 4, C = 2, m = 2` Bare-ReLU DC Counterexample Resolved**:
`H = ![![2, 2], ![2, 2], ![1, 1], ![1, 1]]` (`H ≥ 0`) with exact zero-row-sum residual `R` at
`p = (2/3, 1/3)` yields `g_W = 0` (`η_b = 0` stalls) and uncentered `P_⊥`-leak `3√2 > √2 = √μ_act`,
yet `δ_intra = 0` and for all `η_b ≥ γ_b η_W > 0`, `G_comb > 0` satisfies the Schur floor. -/
theorem bare_relu_dc_counterexample_resolved
    {η_W η_b γ_b : ℝ} (hηW : 0 < η_W) (hγb : 0 < γ_b) (hηb : γ_b * η_W ≤ η_b) :
    let U_val : Matrix (Fin 4) (Fin 1) ℝ := ![![1 / 2], ![1 / 2], ![-1 / 2], ![-1 / 2]]
    let H : Matrix (Fin 4) (Fin 2) ℝ := ![![2, 2], ![2, 2], ![1, 1], ![1, 1]]
    let R : Matrix (Fin 4) (Fin 2) ℝ := ![![-1 / 3, 1 / 3], ![-1 / 3, 1 / 3], ![2 / 3, -2 / 3], ![2 / 3, -2 / 3]]
    let e_1 := unitDCVec 4; let g_W := Hᵀ * R; let g_b := Rᵀ *ᵥ e_1
    let G_comb := η_W * frobSq g_W + η_b * vecNormSq g_b
    (∀ s : Fin 4, ∀ j : Fin 2, 0 ≤ H s j) ∧ (∀ s : Fin 4, ∑ c : Fin 2, R s c = 0) ∧
    U_valᵀ * U_val = 1 ∧ U_valᵀ *ᵥ e_1 = 0 ∧
    ((1 : Matrix (Fin 4) (Fin 4) ℝ) - affineValleyProj U_val) * H = 0 ∧
    Real.sqrt 2 < vecNorm (((1 - U_val * U_valᵀ) * H)ᵀ *ᵥ e_1) ∧
    g_W = 0 ∧ η_W * frobSq g_W + (0 : ℝ) * vecNormSq g_b = 0 ∧
    vecNormSq g_b = 2 / 9 ∧ frobSq (U_valᵀ * R) = 2 ∧
    (η_W * 2 / (4 * (1 + vecNormSq (Hᵀ *ᵥ e_1) / γ_b))) * frobSq (U_valᵀ * R) ≤ G_comb ∧ 0 < G_comb := by
  intro U_val H R e_1 g_W g_b G_comb
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have he1 : ∀ s : Fin 4, unitDCVec 4 s = 1 / 2 := fun _ => by simp only [unitDCVec, Nat.cast_ofNat, hsqrt4]
  have hU_orth : U_valᵀ * U_val = 1 := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_four]; norm_num [U_val]
  have hU_dc : U_valᵀ *ᵥ e_1 = 0 := by
    ext a; fin_cases a
    simp only [e_1, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four, he1, Pi.zero_apply]; norm_num [U_val]
  have hIntra_zero : ((1 : Matrix (Fin 4) (Fin 4) ℝ) - affineValleyProj U_val) * H = 0 := by
    ext s j; fin_cases s <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, affineValleyProj, Matrix.add_apply,
        vecOuter, Matrix.of_apply, Matrix.transpose_apply, Matrix.zero_apply, Fin.sum_univ_four,
        Finset.univ_unique, Finset.sum_singleton, he1] <;> norm_num [U_val, H]
  have hOldLeak : Real.sqrt 2 < vecNorm (((1 - U_val * U_valᵀ) * H)ᵀ *ᵥ e_1) := by
    rw [vecNorm, show vecNormSq (((1 - U_val * U_valᵀ) * H)ᵀ *ᵥ e_1) = 18 by
      unfold vecNormSq; simp only [e_1, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.sum_univ_four, Finset.univ_unique, Finset.sum_singleton, he1]
      norm_num [U_val, H]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgW_zero : g_W = 0 := by
    ext j c; fin_cases j <;> fin_cases c <;>
      simp only [g_W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fin.sum_univ_four] <;> norm_num [H, R]
  have hRval_sq : frobSq (U_valᵀ * R) = 2 := by
    unfold frobSq; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      Finset.univ_unique, Finset.sum_singleton]; norm_num [U_val, R]
  have hCoerc : (2 : ℝ) * frobSq (U_valᵀ * R) ≤ frobSq ((U_valᵀ * H)ᵀ * (U_valᵀ * R)) := by
    rw [hRval_sq, show frobSq ((U_valᵀ * H)ᵀ * (U_valᵀ * R)) = 4 by
      unfold frobSq; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_four,
        Finset.univ_unique, Finset.sum_singleton]; norm_num [U_val, H, R]]; norm_num
  have hSchur := affine_augmented_bare_relu_gradient_floor (hN := by omega)
    U_val H R (μ_act := 2) (δ_intra := 0) (η_W := η_W) (η_b := η_b) (γ_b := γ_b)
    hU_orth hU_dc (by norm_num) le_rfl hηW hγb hηb hCoerc
    (fun v => by rw [hIntra_zero, Matrix.transpose_zero, Matrix.zero_mulVec, zero_mul]; simp [vecNorm, vecNormSq])
    (by rw [zero_mul]; positivity)
  refine ⟨fun s j => by fin_cases s <;> fin_cases j <;> norm_num [H], fun s => by fin_cases s <;> norm_num [R, Fin.sum_univ_two],
    hU_orth, hU_dc, hIntra_zero, hOldLeak, hgW_zero, by simp [hgW_zero, frobSq],
    by unfold vecNormSq; simp only [g_b, e_1, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fin.sum_univ_two, Fin.sum_univ_four, he1]; norm_num [R],
    hRval_sq, hSchur.2.2.2.2.1, hSchur.2.2.2.2.2 (by rw [hRval_sq]; norm_num)⟩

/-! ## Section 2 — Valley-Balanced Measure `μ_bar` Active-Bulk Markov & DC-Cancelling Bias Gauge -/

/-- Valley-balanced expectation `μ_bar(f) = (1 / C) ∑_{c : Fin C} valleyAvg y f c`. -/
def μ_bar {N C : ℕ} (y : Fin N → Fin C) (f : Fin N → ℝ) : ℝ :=
  (1 / (C : ℝ)) * ∑ c : Fin C, valleyAvg y f c

/-- Empirical class-`c` input centroid `μ_c(k) = valleyAvg y (fun s => X s k) c`. -/
def classCentroid {N C d : ℕ} (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) (c : Fin C) : Fin d → ℝ :=
  fun k => valleyAvg y (fun s => X s k) c

/-- Constant all-ones vector `1_m : Fin m → ℝ`. -/
def onesVec (m : ℕ) : Fin m → ℝ := fun _ => 1

/-- Exact DC-cancelling bias gauge `z_2 • 1 - σ(z_2) • (W_mat *ᵥ 1)`. -/
def dcCancellingBias {m_out m_in : ℕ} (σ : ℝ → ℝ) (z_2 : ℝ)
    (W_mat : Matrix (Fin m_out) (Fin m_in) ℝ) : Fin m_out → ℝ :=
  z_2 • onesVec m_out - σ z_2 • (W_mat *ᵥ onesVec m_in)

private lemma valleyAvg_sq_ge_sq_valleyAvg {N C : ℕ} (y : Fin N → Fin C) (v : Fin N → ℝ)
    (c : Fin C) (hNc : 1 ≤ valleyCard y c) :
    valleyAvg y v c ^ 2 ≤ valleyAvg y (fun s => v s ^ 2) c := by
  have hNc_pos : (0 : ℝ) < (valleyCard y c : ℝ) := by exact_mod_cast (by omega : 0 < valleyCard y c)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (valleyFinset y c) (fun _ => (1 : ℝ)) v
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  unfold valleyAvg
  rw [mul_pow, show (1 / (valleyCard y c : ℝ)) ^ 2 * (∑ s ∈ valleyFinset y c, v s) ^ 2 =
    (∑ s ∈ valleyFinset y c, v s) ^ 2 / (valleyCard y c : ℝ) ^ 2 by ring, div_le_iff₀ (sq_pos_of_pos hNc_pos)]
  exact hcs.trans_eq (by field_simp [hNc_pos.ne']; dsimp [valleyCard]; ring)

lemma valleyAvg_affine_eq_centroid {N C d m : ℕ} (W₁ : Matrix (Fin m) (Fin d) ℝ) (b₁ : Fin m → ℝ)
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) (c : Fin C) (hNc : 1 ≤ valleyCard y c) (j : Fin m) :
    valleyAvg y (fun s => (W₁ *ᵥ X s + b₁) j) c = (W₁ *ᵥ classCentroid X y c + b₁) j := by
  have hNc_ne : (valleyCard y c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold classCentroid valleyAvg
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
  congr 1
  · rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum]; ring
  · change (1 / (valleyCard y c : ℝ)) * ((valleyCard y c : ℝ) * b₁ j) = b₁ j; field_simp [hNc_ne]

/-- **Valley-Balanced Measure `μ_bar` Active-Bulk Markov Floor**:
1. `π_min`-free per-class energy & centroid bound via `μ_bar`: `valleyAvg y ((z j · - z_2)^2) c ≤ C * B_z_bar^2`
   and `|valleyAvg y (z j) c - z_2| ≤ √C * B_z_bar`.
2. Under `π_min * N ≤ N_c` and `σ_1 * R_X ≤ r_act * √(π_min * ρ_out) / 2`, EVERY class centroid satisfies
   `‖μ_c‖_2 ≤ R_X / √π_min`, `σ_1 * ‖μ_c‖_2 ≤ r_act * √ρ_out / 2`, `|S_out(c)| ≤ ρ_out * m`, and
   `w_min ≤ symSecant W.σ W.h (z_1(μ_c)_j)` for every `j ∉ S_out(c)`. -/
theorem valley_balanced_measure_markov_active_bulk
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {d m C N : ℕ} (hN : 1 ≤ N) (hC : 1 ≤ C)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (b₁ : Fin m → ℝ) (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C)
    {R_X σ_1 π_min ρ_out B_z_bar : ℝ}
    (hRX : 0 ≤ R_X) (hσ1 : 0 ≤ σ_1) (hπ : 0 < π_min) (hρ : 0 ≤ ρ_out) (hBz : 0 ≤ B_z_bar)
    (hNc : ∀ c : Fin C, π_min * (N : ℝ) ≤ (valleyCard y c : ℝ))
    (hX : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ R_X ^ 2)
    (hW1 : ∀ v : Fin d → ℝ, vecNorm (W₁ *ᵥ v) ≤ σ_1 * Real.sqrt (m : ℝ) * vecNorm v)
    (hScale : σ_1 * R_X ≤ (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) * Real.sqrt (π_min * ρ_out) / 2)
    (hb1 : vecNorm (fun j => b₁ j - m2ActiveCenter W hz_star) ≤
      ((W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) * Real.sqrt ρ_out / 2) * Real.sqrt (m : ℝ)) :
    let z_2 := m2ActiveCenter W hz_star; let w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ); let z_1 : (Fin d → ℝ) → Fin m → ℝ := fun x => W₁ *ᵥ x + b₁
    let S_out : Fin C → Finset (Fin m) := fun c =>
      Finset.univ.filter (fun j : Fin m => r_act ≤ |z_1 (classCentroid X y c) j - z_2|)
    (∀ (z : Fin m → Fin N → ℝ) (j : Fin m),
      μ_bar y (fun s => (z j s - z_2) ^ 2) ≤ B_z_bar ^ 2 → ∀ c : Fin C,
        valleyAvg y (fun s => (z j s - z_2) ^ 2) c ≤ (C : ℝ) * B_z_bar ^ 2 ∧
        |valleyAvg y (z j) c - z_2| ≤ Real.sqrt (C : ℝ) * B_z_bar) ∧
    (∀ c : Fin C, vecNorm (classCentroid X y c) ≤ R_X / Real.sqrt π_min) ∧
    (∀ c : Fin C, σ_1 * vecNorm (classCentroid X y c) ≤ r_act * Real.sqrt ρ_out / 2) ∧
    (∀ c : Fin C, ((S_out c).card : ℝ) ≤ ρ_out * (m : ℝ) ∧
      (1 - ρ_out) * (m : ℝ) ≤ ((Finset.univ \ S_out c).card : ℝ) ∧
      (∀ j : Fin m, j ∉ S_out c → w_min ≤ symSecant W.σ W.h (z_1 (classCentroid X y c) j))) := by
  intro z_2 w_min r_act z_1 S_out
  obtain ⟨_, _, _, _, _, _, hball⟩ := m2ActiveCenter_spec W hz_star
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hNc_pos : ∀ c : Fin C, (0 : ℝ) < (valleyCard y c : ℝ) := fun c => lt_of_lt_of_le (mul_pos hπ hN_pos) (hNc c)
  have hNc_ge1 : ∀ c : Fin C, 1 ≤ valleyCard y c := fun c => Nat.succ_le_of_lt (Nat.cast_pos.mp (hNc_pos c))
  have hr_act_pos : 0 < r_act := div_pos W.hκ_pos (mul_pos (pow_pos two_pos _) W.hL_pos)
  have hMuBar : ∀ (z : Fin m → Fin N → ℝ) (j : Fin m),
      μ_bar y (fun s => (z j s - z_2) ^ 2) ≤ B_z_bar ^ 2 → ∀ c : Fin C,
        valleyAvg y (fun s => (z j s - z_2) ^ 2) c ≤ (C : ℝ) * B_z_bar ^ 2 ∧
        |valleyAvg y (z j) c - z_2| ≤ Real.sqrt (C : ℝ) * B_z_bar := fun z j hB c => by
    have hEn : valleyAvg y (fun s => (z j s - z_2) ^ 2) c ≤ (C : ℝ) * B_z_bar ^ 2 := by
      have hsingle := Finset.single_le_sum (f := fun c' => valleyAvg y (fun s => (z j s - z_2) ^ 2) c')
        (fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Finset.mem_univ c)
      rw [show ∑ c' : Fin C, valleyAvg y (fun s => (z j s - z_2) ^ 2) c' =
        (C : ℝ) * μ_bar y (fun s => (z j s - z_2) ^ 2) by unfold μ_bar; field_simp [hC_pos.ne']] at hsingle
      exact hsingle.trans (mul_le_mul_of_nonneg_left hB hC_pos.le)
    have hdiff : valleyAvg y (fun s => z j s - z_2) c = valleyAvg y (z j) c - z_2 := by
      unfold valleyAvg; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
      change (1 / (valleyCard y c : ℝ)) * _ - (1 / (valleyCard y c : ℝ)) * ((valleyCard y c : ℝ) * z_2) = _
      field_simp [(hNc_pos c).ne']
    have hsq : (valleyAvg y (z j) c - z_2) ^ 2 ≤ (Real.sqrt (C : ℝ) * B_z_bar) ^ 2 := by
      rw [← hdiff, mul_pow, Real.sq_sqrt hC_pos.le]
      exact (valleyAvg_sq_ge_sq_valleyAvg y (fun s => z j s - z_2) c (hNc_ge1 c)).trans hEn
    exact ⟨hEn, by rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hBz), ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq⟩
  have hCent : ∀ c : Fin C, vecNorm (classCentroid X y c) ≤ R_X / Real.sqrt π_min := fun c => by
    have hsq : vecNormSq (classCentroid X y c) ≤ (R_X / Real.sqrt π_min) ^ 2 := by
      have h1 : vecNormSq (classCentroid X y c) ≤ (1 / (valleyCard y c : ℝ)) * ∑ s ∈ valleyFinset y c, vecNormSq (X s) := by
        calc vecNormSq (classCentroid X y c)
            ≤ ∑ k : Fin d, valleyAvg y (fun s => X s k ^ 2) c :=
              Finset.sum_le_sum fun k _ => valleyAvg_sq_ge_sq_valleyAvg y (fun s => X s k) c (hNc_ge1 c)
          _ = (1 / (valleyCard y c : ℝ)) * ∑ s ∈ valleyFinset y c, vecNormSq (X s) := by
              unfold valleyAvg vecNormSq; rw [← Finset.mul_sum, Finset.sum_comm]
      have hrat : (N : ℝ) / (valleyCard y c : ℝ) ≤ 1 / π_min := by
        rw [div_le_div_iff₀ (hNc_pos c) hπ, one_mul]; linarith [hNc c]
      calc vecNormSq (classCentroid X y c)
          ≤ (1 / (valleyCard y c : ℝ)) * ∑ s : Fin N, vecNormSq (X s) :=
            h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun s => vecNormSq_nonneg (X s)) (by positivity))
        _ = ((N : ℝ) / (valleyCard y c : ℝ)) * ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s)) := by field_simp [hN_pos.ne', (hNc_pos c).ne']
        _ ≤ (1 / π_min) * R_X ^ 2 := mul_le_mul hrat hX (mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => vecNormSq_nonneg (X s))) (by positivity)
        _ = (R_X / Real.sqrt π_min) ^ 2 := by rw [div_pow, Real.sq_sqrt hπ.le]; ring
    rw [vecNorm, ← Real.sqrt_sq (div_nonneg hRX (Real.sqrt_nonneg _))]; exact Real.sqrt_le_sqrt hsq
  have hCent_scaled : ∀ c : Fin C, σ_1 * vecNorm (classCentroid X y c) ≤ r_act * Real.sqrt ρ_out / 2 := fun c => by
    have h1 := (mul_le_mul_of_nonneg_left (hCent c) hσ1).trans_eq (by ring : σ_1 * (R_X / Real.sqrt π_min) = (σ_1 * R_X) / Real.sqrt π_min)
    exact (h1.trans (div_le_div_of_nonneg_right hScale (Real.sqrt_nonneg π_min))).trans_eq
      (by dsimp only [r_act]; rw [Real.sqrt_mul hπ.le]; field_simp [(Real.sqrt_pos.mpr hπ).ne'])
  refine ⟨hMuBar, hCent, hCent_scaled, fun c => ?_⟩
  have hz_vn : vecNorm (fun j => z_1 (classCentroid X y c) j - z_2) ≤ r_act * Real.sqrt ρ_out * Real.sqrt (m : ℝ) := by
    rw [show (fun j => z_1 (classCentroid X y c) j - z_2) = W₁ *ᵥ classCentroid X y c + (fun j => b₁ j - z_2) by ext j; simp [z_1]; ring]
    have hW : vecNorm (W₁ *ᵥ classCentroid X y c) ≤ (r_act * Real.sqrt ρ_out / 2) * Real.sqrt (m : ℝ) :=
      (hW1 (classCentroid X y c)).trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (hCent_scaled c) (Real.sqrt_nonneg (m : ℝ))))
    exact (vecNorm_add_le _ _).trans ((add_le_add hW hb1).trans_eq (by ring))
  have hz_sq : ∑ j : Fin m, (z_1 (classCentroid X y c) j - z_2) ^ 2 ≤ r_act ^ 2 * ρ_out * (m : ℝ) := by
    have hsq := pow_le_pow_left₀ (vecNorm_nonneg _) hz_vn 2
    rwa [sq_vecNorm, mul_pow, mul_pow, Real.sq_sqrt hρ, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  have hS_le : ((S_out c).card : ℝ) ≤ ρ_out * (m : ℝ) := by
    have hmul : ((S_out c).card : ℝ) * r_act ^ 2 ≤ r_act ^ 2 * ρ_out * (m : ℝ) := by
      calc ((S_out c).card : ℝ) * r_act ^ 2 = ∑ _j ∈ S_out c, r_act ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S_out c, (z_1 (classCentroid X y c) j - z_2) ^ 2 :=
            Finset.sum_le_sum fun j hj => (pow_le_pow_left₀ hr_act_pos.le (Finset.mem_filter.mp hj).2 2).trans_eq (sq_abs _)
        _ ≤ ∑ j : Fin m, (z_1 (classCentroid X y c) j - z_2) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ ≤ r_act ^ 2 * ρ_out * (m : ℝ) := hz_sq
    nlinarith [sq_pos_of_pos hr_act_pos]
  have hcomp : ((Finset.univ \ S_out c).card : ℝ) + ((S_out c).card : ℝ) = (m : ℝ) := by
    exact_mod_cast (by simpa [Finset.compl_eq_univ_sdiff, Fintype.card_fin, add_comm] using
      Finset.card_add_card_compl (S_out c) : (Finset.univ \ S_out c).card + (S_out c).card = m)
  refine ⟨hS_le, by linarith, fun j hj =>
    hball (z_1 (classCentroid X y c) j) (not_le.mp fun hge => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩)).le⟩

/-- **Exact DC-Cancelling Bias Gauge Identity**:
Setting `b_ℓ(0) = z_2 • 1 - σ(z_2) • (W_ℓ(0) *ᵥ 1)` eliminates the `t = 0` `σ(z_2) ≠ 0` hidden-layer
shift identically across single stages, `BareMLPParam`, and heterogeneous `generalStageZTrace`. -/
theorem dc_cancelling_bias_gauge_identity (σ : ℝ → ℝ) (z_2 : ℝ) :
    (∀ {m_out m_in : ℕ} (W_mat : Matrix (Fin m_out) (Fin m_in) ℝ) (z_prev : Fin m_in → ℝ),
      W_mat *ᵥ (fun j => σ (z_prev j)) + dcCancellingBias σ z_2 W_mat - z_2 • onesVec m_out =
        W_mat *ᵥ (fun j => σ (z_prev j) - σ z_2) ∧
      vecNorm (fun i => dcCancellingBias σ z_2 W_mat i - (z_2 - (W_mat *ᵥ (fun _ => σ z_2)) i)) = 0) ∧
    (∀ {k m d C : ℕ} (θ : BareMLPParam k m d C), θ.b₁ = z_2 • onesVec m →
      (∀ ℓ : Fin (k + 1), θ.b_hid ℓ = dcCancellingBias σ z_2 (θ.W_hid ℓ)) → ∀ x : Fin d → ℝ,
        bareMLPZTrace σ θ x 0 - z_2 • onesVec m = θ.W₁ *ᵥ x ∧
        ∀ ℓ : Fin (k + 1), bareMLPZTrace σ θ x ℓ.succ - z_2 • onesVec m =
          θ.W_hid ℓ *ᵥ (fun j => σ (bareMLPZTrace σ θ x ℓ.castSucc j) - σ z_2)) ∧
    (∀ {d : ℕ} {m : ℕ → ℕ} (A_in : (Fin d → ℝ) →ₗ[ℝ] (Fin (m 0) → ℝ))
      (W_stage : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ) (x : Fin d → ℝ),
      let z_tr := generalStageZTrace σ A_in (z_2 • onesVec (m 0))
        (fun ℓ => (W_stage ℓ).mulVecLin) (fun ℓ => dcCancellingBias σ z_2 (W_stage ℓ)) x
      z_tr 0 - z_2 • onesVec (m 0) = A_in x ∧
      ∀ ℓ : ℕ, z_tr (ℓ + 1) - z_2 • onesVec (m (ℓ + 1)) = W_stage ℓ *ᵥ (fun j => σ (z_tr ℓ j) - σ z_2)) := by
  have hStage : ∀ {m_out m_in : ℕ} (W_mat : Matrix (Fin m_out) (Fin m_in) ℝ) (z_prev : Fin m_in → ℝ),
      W_mat *ᵥ (fun j => σ (z_prev j)) + dcCancellingBias σ z_2 W_mat - z_2 • onesVec m_out =
        W_mat *ᵥ (fun j => σ (z_prev j) - σ z_2) ∧
      vecNorm (fun i => dcCancellingBias σ z_2 W_mat i - (z_2 - (W_mat *ᵥ (fun _ => σ z_2)) i)) = 0 := by
    intro m_out m_in W_mat z_prev
    have hconst : σ z_2 • (W_mat *ᵥ onesVec m_in) = W_mat *ᵥ (fun _ => σ z_2) := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, onesVec, mul_one, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨?_, ?_⟩
    · calc W_mat *ᵥ (fun j => σ (z_prev j)) + dcCancellingBias σ z_2 W_mat - z_2 • onesVec m_out
          = W_mat *ᵥ (fun j => σ (z_prev j)) - σ z_2 • (W_mat *ᵥ onesVec m_in) := by unfold dcCancellingBias; abel
        _ = W_mat *ᵥ (fun j => σ (z_prev j)) - W_mat *ᵥ (fun _ => σ z_2) := by rw [hconst]
        _ = W_mat *ᵥ (fun j => σ (z_prev j) - σ z_2) := (Matrix.mulVec_sub _ _ _).symm
    · rw [show (fun i => dcCancellingBias σ z_2 W_mat i - (z_2 - (W_mat *ᵥ (fun _ => σ z_2)) i)) = 0 by
        ext i; have hi := congrFun hconst i
        simp only [dcCancellingBias, Pi.sub_apply, Pi.smul_apply, onesVec, smul_eq_mul, mul_one, Pi.zero_apply] at hi ⊢
        linarith]; simp [vecNorm, vecNormSq]
  refine ⟨hStage, fun θ hb1 hbhid x => ⟨by rw [bareMLPZTrace_zero, hb1]; abel, fun ℓ => by
      rw [bareMLPZTrace_succ, hbhid ℓ]; exact (hStage (θ.W_hid ℓ) (bareMLPZTrace σ θ x ℓ.castSucc)).1⟩,
    fun A_in W_stage x => ⟨by dsimp [generalStageZTrace]; abel, fun ℓ => by
      dsimp [generalStageZTrace]; simpa only [Matrix.mulVecLin_apply] using (hStage (W_stage ℓ) _).1⟩⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.AffineAugmentedBareReLUSchur
