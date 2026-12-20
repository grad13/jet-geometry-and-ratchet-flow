module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.ScaleInvariantSNR

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.SpatialFilteringAnisotropic`

Stage 2b Ratchet-Flow spatial filtering & anisotropic enclosure (`spatialLayerAct`, `spatialChainEval`,
depth-attenuated orthogonal noise vs. `L²` task-aligned intra-cell dispersion).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (gram pairing quadForm gram_isHermitian quadForm_gram_eq_sum_sq quadForm_gram_nonneg)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (grassmannAlign_le_one)
open Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_add_le)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
  (spatialLayerAct spatialChainEval)

noncomputable section
set_option autoImplicit false

/-! ## Section 3 — (Stage 2b) Ratchet-Flow Spatial Filtering & Anisotropic Enclosure -/

private lemma vecNorm_iso_of_orth_cols {m r : ℕ} (Q : Matrix (Fin m) (Fin r) ℝ) (hQ : Qᵀ * Q = 1) (v : Fin r → ℝ) :
    vecNorm (Q *ᵥ v) = vecNorm v := by
  have hsq : vecNormSq (Q *ᵥ v) = vecNormSq v := by
    have hdot : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
    simpa [vecNormSq, dotProduct, sq] using hdot
  unfold vecNorm; rw [hsq]

private lemma vecNorm_le_perp_add_par {m r : ℕ} (Q : Matrix (Fin m) (Fin r) ℝ) (hQ : Qᵀ * Q = 1) (u : Fin m → ℝ) :
    vecNorm u ≤ vecNorm (u - Q *ᵥ (Qᵀ *ᵥ u)) + vecNorm (Qᵀ *ᵥ u) := by
  have heq : u = (u - Q *ᵥ (Qᵀ *ᵥ u)) + Q *ᵥ (Qᵀ *ᵥ u) := (sub_add_cancel u _).symm
  calc vecNorm u = vecNorm ((u - Q *ᵥ (Qᵀ *ᵥ u)) + Q *ᵥ (Qᵀ *ᵥ u)) := by rw [← heq]
    _ ≤ vecNorm (u - Q *ᵥ (Qᵀ *ᵥ u)) + vecNorm (Q *ᵥ (Qᵀ *ᵥ u)) := vecNorm_add_le _ _
    _ = vecNorm (u - Q *ᵥ (Qᵀ *ᵥ u)) + vecNorm (Qᵀ *ᵥ u) := by rw [vecNorm_iso_of_orth_cols Q hQ]

/-- **1-Stage Anisotropic Spatial Contraction Lemma** for general `(M1)+(M2)` spatial stage operators
`A = W_0 + U_coh * Qᵀ + Δ_res` (`spatialLayerAct`), extending `data_laplacian_pair_contraction_rect`
to arbitrary displacements `h₁ - h₂`. -/
theorem spatialLayerAct_anisotropic_contraction
    (W : OrderKJetMotherWavelet) {m₁ m₂ r_task : ℕ}
    (W_0 Δ_res : Matrix (Fin m₂) (Fin m₁) ℝ) (U_coh : Matrix (Fin m₂) (Fin r_task) ℝ)
    (Q : Matrix (Fin m₁) (Fin r_task) ℝ) (b_t : Fin m₂ → ℝ)
    {σ_hid B_res B_coh : ℝ} (hσ : 0 ≤ σ_hid) (hBres : 0 ≤ B_res) (hBcoh : 0 ≤ B_coh)
    (hop : ∀ u : Fin m₁ → ℝ, vecNorm (W_0 *ᵥ u) ≤ 4 * σ_hid * vecNorm u)
    (hres : frobSq Δ_res ≤ B_res ^ 2) (hU : ∀ v : Fin r_task → ℝ, vecNorm (U_coh *ᵥ v) ≤ B_coh * vecNorm v)
    (h₁ h₂ : Fin m₁ → ℝ) :
    let f := spatialLayerAct W W_0 Δ_res U_coh Q b_t
    let c_trans : ℝ := W.L_σ * (4 * σ_hid + B_res)
    vecNorm (f h₁ - f h₂) ≤ c_trans * vecNorm (h₁ - h₂) + W.L_σ * B_coh * vecNorm (Qᵀ *ᵥ (h₁ - h₂)) := by
  intro f c_trans; have _ := hσ; have _ := hBcoh
  let W_t : Matrix (Fin m₂) (Fin m₁) ℝ := W_0 + U_coh * Qᵀ + Δ_res; let Δh : Fin m₁ → ℝ := h₁ - h₂
  have hlip_sq : vecNormSq (f h₁ - f h₂) ≤ W.L_σ ^ 2 * vecNormSq (W_t *ᵥ Δh) := by
    unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    have hl := W.hσ_lip ((W_t *ᵥ h₁) i + b_t i) ((W_t *ᵥ h₂) i + b_t i)
    rw [show ((W_t *ᵥ h₁) i + b_t i) - ((W_t *ᵥ h₂) i + b_t i) = (W_t *ᵥ Δh) i by
      dsimp [Δh]; rw [Matrix.mulVec_sub, Pi.sub_apply]; ring] at hl
    have hp := pow_le_pow_left₀ (abs_nonneg _) hl 2; rwa [sq_abs, mul_pow, sq_abs] at hp
  have hlip : vecNorm (f h₁ - f h₂) ≤ W.L_σ * vecNorm (W_t *ᵥ Δh) :=
    (Real.sqrt_le_sqrt hlip_sq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq W.hL_pos.le]; rfl)
  have hsplit : W_t *ᵥ Δh = (W_0 *ᵥ Δh + Δ_res *ᵥ Δh) + U_coh *ᵥ (Qᵀ *ᵥ Δh) := by
    dsimp [W_t]; rw [Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]; abel
  have hW_vn : vecNorm (W_t *ᵥ Δh) ≤ (4 * σ_hid + B_res) * vecNorm Δh + B_coh * vecNorm (Qᵀ *ᵥ Δh) := by
    rw [hsplit]
    linarith [vecNorm_add_le (W_0 *ᵥ Δh + Δ_res *ᵥ Δh) (U_coh *ᵥ (Qᵀ *ᵥ Δh)),
      vecNorm_add_le (W_0 *ᵥ Δh) (Δ_res *ᵥ Δh), hop Δh, opNorm_le_of_frobSq_le Δ_res hBres hres Δh, hU (Qᵀ *ᵥ Δh)]
  exact hlip.trans ((mul_le_mul_of_nonneg_left hW_vn W.hL_pos.le).trans_eq (by dsimp [c_trans, Δh]; ring))

/-- **1-Stage Sharper Orthogonal-Split Anisotropic Contraction Lemma**. -/
theorem spatialLayerAct_anisotropic_orthogonal_split
    (W : OrderKJetMotherWavelet) {m₁ m₂ r_task : ℕ}
    (W_0 Δ_res : Matrix (Fin m₂) (Fin m₁) ℝ) (U_coh : Matrix (Fin m₂) (Fin r_task) ℝ)
    (Q : Matrix (Fin m₁) (Fin r_task) ℝ) (b_t : Fin m₂ → ℝ)
    {σ_hid B_res B_coh : ℝ} (hσ : 0 ≤ σ_hid) (hBres : 0 ≤ B_res) (hBcoh : 0 ≤ B_coh) (hQ : Qᵀ * Q = 1)
    (hop : ∀ u : Fin m₁ → ℝ, vecNorm (W_0 *ᵥ u) ≤ 4 * σ_hid * vecNorm u)
    (hres : frobSq Δ_res ≤ B_res ^ 2) (hU : ∀ v : Fin r_task → ℝ, vecNorm (U_coh *ᵥ v) ≤ B_coh * vecNorm v)
    (h₁ h₂ : Fin m₁ → ℝ) :
    let f := spatialLayerAct W W_0 Δ_res U_coh Q b_t
    let c_trans : ℝ := W.L_σ * (4 * σ_hid + B_res)
    vecNorm (f h₁ - f h₂) ≤
      c_trans * vecNorm ((h₁ - h₂) - Q *ᵥ (Qᵀ *ᵥ (h₁ - h₂))) + (c_trans + W.L_σ * B_coh) * vecNorm (Qᵀ *ᵥ (h₁ - h₂)) := by
  intro f c_trans
  have hbase := spatialLayerAct_anisotropic_contraction W W_0 Δ_res U_coh Q b_t hσ hBres hBcoh hop hres hU h₁ h₂
  have hct_nn : 0 ≤ c_trans := mul_nonneg W.hL_pos.le (add_nonneg (mul_nonneg (by norm_num) hσ) hBres)
  have hsplit := mul_le_mul_of_nonneg_left (vecNorm_le_perp_add_par Q hQ (h₁ - h₂)) hct_nn
  dsimp [f, c_trans] at hbase hsplit ⊢; linarith

/-- ResNet-skip spatial stage operator `α_skip • (S_skip *ᵥ h) + spatialLayerAct ... h`. -/
def skipSpatialLayerAct (W : OrderKJetMotherWavelet) {m₁ m₂ r_task : ℕ}
    (α_skip : ℝ) (S_skip W_0 Δ_res : Matrix (Fin m₂) (Fin m₁) ℝ)
    (U_coh : Matrix (Fin m₂) (Fin r_task) ℝ) (Q : Matrix (Fin m₁) (Fin r_task) ℝ)
    (b_t : Fin m₂ → ℝ) (h : Fin m₁ → ℝ) : Fin m₂ → ℝ :=
  fun i => α_skip * (S_skip *ᵥ h) i + spatialLayerAct W W_0 Δ_res U_coh Q b_t h i

/-- 1-stage anisotropic contraction for ResNet-skip spatial operators (`c_trans_skip = |α_skip| * S_op + c_trans`). -/
lemma skipSpatialLayerAct_anisotropic_contraction
    (W : OrderKJetMotherWavelet) {m₁ m₂ r_task : ℕ}
    (α_skip : ℝ) (S_skip W_0 Δ_res : Matrix (Fin m₂) (Fin m₁) ℝ)
    (U_coh : Matrix (Fin m₂) (Fin r_task) ℝ) (Q : Matrix (Fin m₁) (Fin r_task) ℝ) (b_t : Fin m₂ → ℝ)
    {S_op σ_hid B_res B_coh : ℝ} (hσ : 0 ≤ σ_hid) (hBres : 0 ≤ B_res) (hBcoh : 0 ≤ B_coh)
    (hS : ∀ u : Fin m₁ → ℝ, vecNorm (S_skip *ᵥ u) ≤ S_op * vecNorm u)
    (hop : ∀ u : Fin m₁ → ℝ, vecNorm (W_0 *ᵥ u) ≤ 4 * σ_hid * vecNorm u)
    (hres : frobSq Δ_res ≤ B_res ^ 2) (hU : ∀ v : Fin r_task → ℝ, vecNorm (U_coh *ᵥ v) ≤ B_coh * vecNorm v)
    (h₁ h₂ : Fin m₁ → ℝ) :
    let f := skipSpatialLayerAct W α_skip S_skip W_0 Δ_res U_coh Q b_t
    let c_trans_skip : ℝ := |α_skip| * S_op + W.L_σ * (4 * σ_hid + B_res)
    vecNorm (f h₁ - f h₂) ≤ c_trans_skip * vecNorm (h₁ - h₂) + W.L_σ * B_coh * vecNorm (Qᵀ *ᵥ (h₁ - h₂)) := by
  intro f c_trans_skip
  have hsplit : f h₁ - f h₂ = α_skip • (S_skip *ᵥ (h₁ - h₂)) +
      (spatialLayerAct W W_0 Δ_res U_coh Q b_t h₁ - spatialLayerAct W W_0 Δ_res U_coh Q b_t h₂) := by
    ext i
    simp only [f, skipSpatialLayerAct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub]
    ring
  have hskip : vecNorm (α_skip • (S_skip *ᵥ (h₁ - h₂))) ≤ |α_skip| * S_op * vecNorm (h₁ - h₂) := by
    have hsq : vecNormSq (α_skip • (S_skip *ᵥ (h₁ - h₂))) = α_skip ^ 2 * vecNormSq (S_skip *ᵥ (h₁ - h₂)) := by
      unfold vecNormSq
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    have hn : vecNorm (α_skip • (S_skip *ᵥ (h₁ - h₂))) = |α_skip| * vecNorm (S_skip *ᵥ (h₁ - h₂)) := by
      unfold vecNorm; rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rw [hn]; exact (mul_le_mul_of_nonneg_left (hS (h₁ - h₂)) (abs_nonneg α_skip)).trans_eq (by ring)
  have hact := spatialLayerAct_anisotropic_contraction W W_0 Δ_res U_coh Q b_t hσ hBres hBcoh hop hres hU h₁ h₂
  rw [hsplit]; exact (vecNorm_add_le _ _).trans ((add_le_add hskip hact).trans_eq (by dsimp [c_trans_skip]; ring))

/-- **Depth-`L` Spatial Chain Anisotropic Contraction** across `spatialChainEval`. -/
theorem spatialChainEval_anisotropic_contraction
    (W : OrderKJetMotherWavelet) {m : ℕ → ℕ} {r_task : ℕ} (L : ℕ)
    (W_0 Δ_res : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (U_coh : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin r_task) ℝ)
    (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ) (b_t : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    {σ_hid B_res B_coh : ℕ → ℝ} (hσ : ∀ ℓ, ℓ < L → 0 ≤ σ_hid ℓ)
    (hBres : ∀ ℓ, ℓ < L → 0 ≤ B_res ℓ) (hBcoh : ∀ ℓ, ℓ < L → 0 ≤ B_coh ℓ) (hQ0 : (Q 0)ᵀ * Q 0 = 1)
    (hop : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (W_0 ℓ *ᵥ u) ≤ 4 * σ_hid ℓ * vecNorm u)
    (hres : ∀ ℓ, ℓ < L → frobSq (Δ_res ℓ) ≤ (B_res ℓ) ^ 2)
    (hU : ∀ ℓ, ℓ < L → ∀ v : Fin r_task → ℝ, vecNorm (U_coh ℓ *ᵥ v) ≤ B_coh ℓ * vecNorm v)
    (h₁ h₂ : Fin (m 0) → ℝ) :
    let eval := spatialChainEval W W_0 Δ_res U_coh Q b_t
    let c_trans : ℕ → ℝ := fun ℓ => W.L_σ * (4 * σ_hid ℓ + B_res ℓ)
    vecNorm (eval h₁ L - eval h₂ L) ≤
      (∏ ℓ ∈ Finset.range L, c_trans ℓ) * vecNorm ((h₁ - h₂) - (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (h₁ - h₂))) +
      ((∏ ℓ ∈ Finset.range L, c_trans ℓ) * vecNorm ((Q 0)ᵀ *ᵥ (h₁ - h₂)) +
        ∑ ℓ ∈ Finset.range L, (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j) *
          (W.L_σ * B_coh ℓ) * vecNorm ((Q ℓ)ᵀ *ᵥ (eval h₁ ℓ - eval h₂ ℓ))) := by
  intro eval c_trans
  have hct_nn : ∀ ℓ, ℓ < L → 0 ≤ c_trans ℓ := fun ℓ hℓ => mul_nonneg W.hL_pos.le (by linarith [hσ ℓ hℓ, hBres ℓ hℓ])
  have hind : ∀ K, K ≤ L →
      vecNorm (eval h₁ K - eval h₂ K) ≤
        (∏ ℓ ∈ Finset.range K, c_trans ℓ) * vecNorm ((h₁ - h₂) - (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (h₁ - h₂))) +
        ((∏ ℓ ∈ Finset.range K, c_trans ℓ) * vecNorm ((Q 0)ᵀ *ᵥ (h₁ - h₂)) +
          ∑ ℓ ∈ Finset.range K, (∏ j ∈ Finset.Ico (ℓ + 1) K, c_trans j) *
            (W.L_σ * B_coh ℓ) * vecNorm ((Q ℓ)ᵀ *ᵥ (eval h₁ ℓ - eval h₂ ℓ))) := by
    intro K; induction K with
    | zero => intro _; simpa [eval, spatialChainEval] using vecNorm_le_perp_add_par (Q 0) hQ0 (h₁ - h₂)
    | succ K ih =>
      intro hKL; have hK : K < L := Nat.lt_of_succ_le hKL
      have hstep := spatialLayerAct_anisotropic_contraction W (W_0 K) (Δ_res K) (U_coh K) (Q K)
        (b_t K) (hσ K hK) (hBres K hK) (hBcoh K hK) (hop K hK) (hres K hK) (hU K hK) (eval h₁ K) (eval h₂ K)
      have hih := mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hK)) (hct_nn K hK)
      have hsum_push :
          c_trans K * ∑ ℓ ∈ Finset.range K, (∏ j ∈ Finset.Ico (ℓ + 1) K, c_trans j) *
              (W.L_σ * B_coh ℓ) * vecNorm ((Q ℓ)ᵀ *ᵥ (eval h₁ ℓ - eval h₂ ℓ)) +
            W.L_σ * B_coh K * vecNorm ((Q K)ᵀ *ᵥ (eval h₁ K - eval h₂ K)) =
          ∑ ℓ ∈ Finset.range (K + 1), (∏ j ∈ Finset.Ico (ℓ + 1) (K + 1), c_trans j) *
              (W.L_σ * B_coh ℓ) * vecNorm ((Q ℓ)ᵀ *ᵥ (eval h₁ ℓ - eval h₂ ℓ)) := by
        rw [Finset.mul_sum, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, one_mul]; congr 1
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hℓK : ℓ + 1 ≤ K := Nat.succ_le_of_lt (Finset.mem_range.mp hℓ)
        rw [← mul_assoc, ← mul_assoc, mul_comm (c_trans K) (∏ j ∈ Finset.Ico (ℓ + 1) K, c_trans j),
          ← Finset.prod_Ico_succ_top hℓK c_trans, mul_assoc, mul_assoc]
      have hprod_push : c_trans K * (∏ ℓ ∈ Finset.range K, c_trans ℓ) = ∏ ℓ ∈ Finset.range (K + 1), c_trans ℓ := by
        rw [Finset.prod_range_succ]; ring
      change vecNorm (eval h₁ (K + 1) - eval h₂ (K + 1)) ≤ _
      calc vecNorm (eval h₁ (K + 1) - eval h₂ (K + 1))
          ≤ c_trans K * vecNorm (eval h₁ K - eval h₂ K) + W.L_σ * B_coh K * vecNorm ((Q K)ᵀ *ᵥ (eval h₁ K - eval h₂ K)) := hstep
        _ ≤ c_trans K * ((∏ ℓ ∈ Finset.range K, c_trans ℓ) * vecNorm ((h₁ - h₂) - (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (h₁ - h₂))) +
              ((∏ ℓ ∈ Finset.range K, c_trans ℓ) * vecNorm ((Q 0)ᵀ *ᵥ (h₁ - h₂)) +
                ∑ ℓ ∈ Finset.range K, (∏ j ∈ Finset.Ico (ℓ + 1) K, c_trans j) *
                  (W.L_σ * B_coh ℓ) * vecNorm ((Q ℓ)ᵀ *ᵥ (eval h₁ ℓ - eval h₂ ℓ)))) +
              W.L_σ * B_coh K * vecNorm ((Q K)ᵀ *ᵥ (eval h₁ K - eval h₂ K)) := add_le_add hih le_rfl
        _ = (c_trans K * (∏ ℓ ∈ Finset.range K, c_trans ℓ)) * vecNorm ((h₁ - h₂) - (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (h₁ - h₂))) +
              ((c_trans K * (∏ ℓ ∈ Finset.range K, c_trans ℓ)) * vecNorm ((Q 0)ᵀ *ᵥ (h₁ - h₂)) +
                (c_trans K * ∑ ℓ ∈ Finset.range K, (∏ j ∈ Finset.Ico (ℓ + 1) K, c_trans j) *
                    (W.L_σ * B_coh ℓ) * vecNorm ((Q ℓ)ᵀ *ᵥ (eval h₁ ℓ - eval h₂ ℓ)) +
                  W.L_σ * B_coh K * vecNorm ((Q K)ᵀ *ᵥ (eval h₁ K - eval h₂ K)))) := by ring
        _ = _ := by rw [hprod_push, hsum_push]
  exact hind L le_rfl

/-- Zero-extension of finite-depth `Fin L` stage matrices to `ℕ`-indexed operators for `spatialChainEval`. -/
def padFinMat {m : ℕ → ℕ} {L : ℕ}
    (M : ∀ ℓ : Fin L, Matrix (Fin (m (ℓ.val + 1))) (Fin (m ℓ.val)) ℝ)
    (ℓ : ℕ) : Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ :=
  if h : ℓ < L then M ⟨ℓ, h⟩ else 0

private lemma real_add_sum_range_sq_le (L : ℕ) (a : ℝ) (b : ℕ → ℝ) :
    (a + ∑ ℓ ∈ Finset.range L, b ℓ) ^ 2 ≤ ((L : ℝ) + 1) * (a ^ 2 + ∑ ℓ ∈ Finset.range L, (b ℓ) ^ 2) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ← add_assoc]
    set S := a + ∑ ℓ ∈ Finset.range L, b ℓ
    set Q := a ^ 2 + ∑ ℓ ∈ Finset.range L, (b ℓ) ^ 2
    have hL : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hih : ((L : ℝ) + 2) * S ^ 2 ≤ ((L : ℝ) + 2) * (((L : ℝ) + 1) * Q) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hmul : ((L : ℝ) + 1) * (S + b L) ^ 2 ≤ ((L : ℝ) + 1) * ((((L + 1 : ℕ) : ℝ) + 1) * (Q + b L ^ 2)) := by
      push_cast
      nlinarith [hih, sq_nonneg (S - ((L : ℝ) + 1) * b L)]
    exact le_of_mul_le_mul_left hmul hL

private lemma e_par_stage_bound {X A_cell : Type*} [Fintype X]
    {r_task : ℕ} {m : ℕ → ℕ} (W : OrderKJetMotherWavelet) (π_X : X → ℝ)
    (hπX_nn : ∀ x : X, 0 ≤ π_X x) (cellOf : X → A_cell) (feat : X → Fin (m 0) → ℝ)
    (x_rep : A_cell → X) (eval : (Fin (m 0) → ℝ) → ∀ ℓ : ℕ, Fin (m ℓ) → ℝ)
    (c_trans B_coh : ℕ → ℝ) (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ) (L : ℕ)
    (h0 : ∀ x : X, eval (feat x) 0 = feat x) :
    let Δ_par_x : X → ℝ := fun x =>
      (∏ ℓ ∈ Finset.range L, c_trans ℓ) * vecNorm ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x)))) +
      ∑ ℓ ∈ Finset.range L, (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j) * (W.L_σ * B_coh ℓ) *
        vecNorm ((Q ℓ)ᵀ *ᵥ (eval (feat x) ℓ - eval (feat (x_rep (cellOf x))) ℓ))
    let E_par_stage : ℕ → ℝ := fun ℓ =>
      ∑ x : X, π_X x * vecNormSq ((Q ℓ)ᵀ *ᵥ (eval (feat x) ℓ - eval (feat (x_rep (cellOf x))) ℓ))
    ∑ x : X, π_X x * (Δ_par_x x) ^ 2 ≤ ((L : ℝ) + 1) * ((∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * E_par_stage 0 +
      ∑ ℓ ∈ Finset.range L, (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j ^ 2) * (W.L_σ * B_coh ℓ) ^ 2 * E_par_stage ℓ) := by
  intro Δ_par_x E_par_stage
  have hpt_par : ∀ x : X, (Δ_par_x x) ^ 2 ≤ ((L : ℝ) + 1) *
      ((∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * vecNormSq ((Q 0)ᵀ *ᵥ (eval (feat x) 0 - eval (feat (x_rep (cellOf x))) 0)) +
       ∑ ℓ ∈ Finset.range L, (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j ^ 2) * (W.L_σ * B_coh ℓ) ^ 2 *
         vecNormSq ((Q ℓ)ᵀ *ᵥ (eval (feat x) ℓ - eval (feat (x_rep (cellOf x))) ℓ))) := fun x => by
    have hcs := real_add_sum_range_sq_le L ((∏ ℓ ∈ Finset.range L, c_trans ℓ) *
      vecNorm ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x))))) fun ℓ =>
      (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j) * (W.L_σ * B_coh ℓ) *
        vecNorm ((Q ℓ)ᵀ *ᵥ (eval (feat x) ℓ - eval (feat (x_rep (cellOf x))) ℓ))
    refine hcs.trans_eq ?_
    simp_rw [mul_pow, sq_vecNorm, Finset.prod_pow, h0]
  calc ∑ x : X, π_X x * (Δ_par_x x) ^ 2
      ≤ ∑ x : X, π_X x * (((L : ℝ) + 1) *
          ((∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) *
              vecNormSq ((Q 0)ᵀ *ᵥ (eval (feat x) 0 - eval (feat (x_rep (cellOf x))) 0)) +
           ∑ ℓ ∈ Finset.range L, (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j ^ 2) * (W.L_σ * B_coh ℓ) ^ 2 *
             vecNormSq ((Q ℓ)ᵀ *ᵥ (eval (feat x) ℓ - eval (feat (x_rep (cellOf x))) ℓ)))) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt_par x) (hπX_nn x)
    _ = ((L : ℝ) + 1) * ((∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * E_par_stage 0 +
          ∑ ℓ ∈ Finset.range L,
            (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j ^ 2) * (W.L_σ * B_coh ℓ) ^ 2 * E_par_stage ℓ) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · dsimp [E_par_stage]; simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        · dsimp [E_par_stage]; simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma prod_sq_le_pow (L : ℕ) (c_trans : ℕ → ℝ) (hct_nn : ∀ ℓ, ℓ < L → 0 ≤ c_trans ℓ)
    (c_0 : ℝ) (hc0 : 0 ≤ c_0) (hle : ∀ ℓ, ℓ < L → c_trans ℓ ≤ c_0) :
    (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) ≤ c_0 ^ (2 * L) := by
  have _ := hc0
  calc ∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2
      ≤ ∏ _ℓ ∈ Finset.range L, c_0 ^ 2 := Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
          (fun ℓ hℓ => pow_le_pow_left₀ (hct_nn ℓ (Finset.mem_range.mp hℓ)) (hle ℓ (Finset.mem_range.mp hℓ)) 2)
    _ = c_0 ^ (2 * L) := by simp [← pow_mul]

/-- **(Stage 2b — Flagship Closure) Ratchet-Flow Spatial Filtering & Anisotropic Enclosure**:
Applies to arbitrary `(M1) + (M2)` redundant multi-stage affine operators `A_ℓ = W_0 ℓ + U_coh ℓ * (Q ℓ)ᵀ + Δ_res ℓ`
(`spatialChainEval`, covering dense MLPs, CNN conv/Toeplitz operators, and attention linear projections across
heterogeneous widths `m : ℕ → ℕ`), separating depth-attenuated orthogonal noise `(∏ ℓ < L, c_trans ℓ) * δ_perp`
(`≤ c_0^(2L)` when `c_trans ≤ c_0`) from exact `L²` task-aligned intra-cell energy `E_par` (`0` lazy-box traps),
and closing Wall 2 end-to-end without weight-norm products via `(A1)` `stopped_predictor_scale_invariant_snr_risk_ceiling`. -/
theorem ratchet_flow_spatial_filtering_anisotropic_enclosure
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell]
    {r_task C L : ℕ} {m : ℕ → ℕ} (W : OrderKJetMotherWavelet)
    (cellOf : X → A_cell) (π_X : X → ℝ) (feat : X → Fin (m 0) → ℝ)
    (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1)
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a)
    {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N') (A : (Fin N → X) → (X → Fin C → ℝ)) (ω : Fin N → X)
    (W_0 Δ_res : ∀ ℓ : Fin L, Matrix (Fin (m (ℓ.val + 1))) (Fin (m ℓ.val)) ℝ)
    (U_coh : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin r_task) ℝ)
    (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ) (b_t : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (W_out : Matrix (Fin C) (Fin (m L)) ℝ) (b_out : Fin C → ℝ)
    (hA_lin : ∀ x : X, ∀ c : Fin C,
      A ω x c = (W_out *ᵥ spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_t (feat x) L) c + b_out c)
    (x_rep : A_cell → X) {σ_hid B_res B_coh : ℕ → ℝ} {δ_perp : ℝ}
    (hσ : ∀ ℓ, ℓ < L → 0 ≤ σ_hid ℓ) (hBres : ∀ ℓ, ℓ < L → 0 ≤ B_res ℓ)
    (hBcoh : ∀ ℓ, ℓ < L → 0 ≤ B_coh ℓ) (hQ0 : (Q 0)ᵀ * Q 0 = 1)
    (hop : ∀ ℓ : Fin L, ∀ u : Fin (m ℓ.val) → ℝ, vecNorm (W_0 ℓ *ᵥ u) ≤ 4 * σ_hid ℓ.val * vecNorm u)
    (hres : ∀ ℓ : Fin L, frobSq (Δ_res ℓ) ≤ (B_res ℓ.val) ^ 2)
    (hU : ∀ ℓ, ℓ < L → ∀ v : Fin r_task → ℝ, vecNorm (U_coh ℓ *ᵥ v) ≤ B_coh ℓ * vecNorm v)
    (hδ_perp : ∀ x : X,
      vecNorm ((feat x - feat (x_rep (cellOf x))) - (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x))))) ≤ δ_perp)
    (K : A_cell → A_cell → ℝ) (y_val : Fin C) {κ_pop K_max lam_pop G_coh ρ_align θ_split γ_tr γ_test : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hfrob_pos : 0 < frobSq W_out) (hGcoh : 0 < G_coh)
    (hρ : 0 < ρ_align) (hθ0 : 0 < θ_split) (hθ1 : θ_split < 1) (hγ : γ_test < γ_tr)
    (halign : ρ_align * frobSq W_out * G_coh ≤ (γ_tr - γ_test) ^ 2)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellDist cellOf π_X a * K a b)
    (hPoinc_pop :
      let h_bar : A_cell → Fin (m L) → ℝ :=
        fun a => spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_t (feat (x_rep a)) L
      let f_bar : A_cell → Fin C → ℝ := fun a c => (W_out *ᵥ h_bar a) c + b_out c
      let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
      lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
        kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar)
    (hMargin :
      let h_bar : A_cell → Fin (m L) → ℝ :=
        fun a => spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_t (feat (x_rep a)) L
      let f_bar : A_cell → Fin C → ℝ := fun a c => (W_out *ᵥ h_bar a) c + b_out c
      let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, empMeasure (cellOf ∘ ω) a * f_bar a c
      HasClassMargin f_mean_μ y_val γ_tr) :
    let c_trans : ℕ → ℝ := fun ℓ => W.L_σ * (4 * σ_hid ℓ + B_res ℓ)
    let eval := spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_t
    let h_L : X → Fin (m L) → ℝ := fun x => eval (feat x) L
    let h_bar : A_cell → Fin (m L) → ℝ := fun a => h_L (x_rep a)
    let μ_cell := empMeasure (cellOf ∘ ω)
    let E_intra_h := ∑ x : X, π_X x * vecNormSq (h_L x - h_bar (cellOf x))
    let Δ_perp : ℝ := (∏ ℓ ∈ Finset.range L, c_trans ℓ) * δ_perp
    let Δ_par_x : X → ℝ := fun x =>
      (∏ ℓ ∈ Finset.range L, c_trans ℓ) * vecNorm ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x)))) +
      ∑ ℓ ∈ Finset.range L, (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j) * (W.L_σ * B_coh ℓ) *
        vecNorm ((Q ℓ)ᵀ *ᵥ (eval (feat x) ℓ - eval (feat (x_rep (cellOf x))) ℓ))
    let E_par : ℝ := ∑ x : X, π_X x * (Δ_par_x x) ^ 2
    let E_par_stage : ℕ → ℝ := fun ℓ =>
      ∑ x : X, π_X x * vecNormSq ((Q ℓ)ᵀ *ᵥ (eval (feat x) ℓ - eval (feat (x_rep (cellOf x))) ℓ))
    let E_bound : ℝ := 2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * δ_perp ^ 2 + 2 * E_par
    let R_aniso := (8 / (κ_pop * (1 - θ_split) ^ 2 * ρ_align)) *
        ((4 + 6 * K_max / lam_pop) * (kernelSelfDirichlet K μ_cell h_bar / G_coh)) +
      (2 / (θ_split ^ 2 * ρ_align)) * (E_bound / G_coh)
    (∀ x : X, vecNorm (h_L x - h_bar (cellOf x)) ≤ Δ_perp + Δ_par_x x) ∧
    E_par ≤ ((L : ℝ) + 1) * ((∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * E_par_stage 0 +
      ∑ ℓ ∈ Finset.range L, (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j ^ 2) * (W.L_σ * B_coh ℓ) ^ 2 * E_par_stage ℓ) ∧
    E_intra_h ≤ E_bound ∧
    ∑ x : X, π_X x * marginErrInd (A ω x) y_val γ_test ≤ R_aniso ∧
    ∑ ω' : Fin N' → X,
      prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (A ω x') y_val γ_test) ≤ R_aniso ∧
    (∀ c_0 : ℝ, 0 ≤ c_0 → (∀ ℓ, ℓ < L → c_trans ℓ ≤ c_0) → (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) ≤ c_0 ^ (2 * L)) := by
  intro c_trans eval h_L h_bar μ_cell E_intra_h Δ_perp Δ_par_x E_par E_par_stage E_bound R_aniso
  have hct_nn : ∀ ℓ, ℓ < L → 0 ≤ c_trans ℓ := fun ℓ hℓ => mul_nonneg W.hL_pos.le (by linarith [hσ ℓ hℓ, hBres ℓ hℓ])
  have hprod_nn : 0 ≤ ∏ ℓ ∈ Finset.range L, c_trans ℓ := Finset.prod_nonneg fun ℓ hℓ => hct_nn ℓ (Finset.mem_range.mp hℓ)
  have hpt : ∀ x : X, vecNorm (h_L x - h_bar (cellOf x)) ≤ Δ_perp + Δ_par_x x := fun x => by
    have hch := spatialChainEval_anisotropic_contraction W L (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_t
      hσ hBres hBcoh hQ0 (fun ℓ hℓ u => by simpa [padFinMat, hℓ] using hop ⟨ℓ, hℓ⟩ u)
      (fun ℓ hℓ => by simpa [padFinMat, hℓ] using hres ⟨ℓ, hℓ⟩) hU (feat x) (feat (x_rep (cellOf x)))
    have h1 := mul_le_mul_of_nonneg_left (hδ_perp x) hprod_nn
    dsimp [eval, h_L, h_bar, Δ_perp, Δ_par_x] at hch ⊢; linarith
  have hE_par_stage := e_par_stage_bound W π_X hπX_nn cellOf feat x_rep eval c_trans B_coh Q L (fun _ => rfl)
  have hE_bound : E_intra_h ≤ E_bound := by
    have hpt_sq : ∀ x : X, vecNormSq (h_L x - h_bar (cellOf x)) ≤
        2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * δ_perp ^ 2 + 2 * (Δ_par_x x) ^ 2 := fun x => by
      rw [← sq_vecNorm (h_L x - h_bar (cellOf x))]
      have h1 : vecNorm (h_L x - h_bar (cellOf x)) ^ 2 ≤ (Δ_perp + Δ_par_x x) ^ 2 :=
        pow_le_pow_left₀ (vecNorm_nonneg _) (hpt x) 2
      have h2 : (Δ_perp + Δ_par_x x) ^ 2 ≤ 2 * Δ_perp ^ 2 + 2 * (Δ_par_x x) ^ 2 := by
        nlinarith [sq_nonneg (Δ_perp - Δ_par_x x)]
      have hdp : Δ_perp ^ 2 = (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * δ_perp ^ 2 := by
        dsimp [Δ_perp]
        rw [mul_pow, Finset.prod_pow]
      linarith
    calc E_intra_h ≤ ∑ x : X, π_X x * (2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * δ_perp ^ 2 + 2 * (Δ_par_x x) ^ 2) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt_sq x) (hπX_nn x)
      _ = 2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * δ_perp ^ 2 + 2 * E_par := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπX_sum, one_mul]
          congr 1; dsimp [E_par]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  obtain ⟨_, _, hpop_snr, htest_snr⟩ := stopped_predictor_scale_invariant_snr_risk_ceiling
    cellOf π_X hπX_nn hπX_sum hπ_cell_pos hN hN' A ω W_out b_out h_L h_bar hA_lin K y_val
    hK_nn hKmax_nn hK_max hκ hlam hfrob_pos hGcoh hρ hθ0 hθ1 hγ halign hgood hcov_pop hPoinc_pop hMargin
  have hsnr_le := add_le_add (le_refl ((8 / (κ_pop * (1 - θ_split) ^ 2 * ρ_align)) *
      ((4 + 6 * K_max / lam_pop) * (kernelSelfDirichlet K μ_cell h_bar / G_coh))))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hE_bound hGcoh.le) (by positivity : 0 ≤ 2 / (θ_split ^ 2 * ρ_align)))
  have hpow_decay := prod_sq_le_pow L c_trans hct_nn
  exact ⟨hpt, hE_par_stage, hE_bound, hpop_snr.trans hsnr_le, htest_snr.trans hsnr_le, hpow_decay⟩

/-- **`L²(π_X)` Anisotropic Stage 2b Enclosure (`ratchet_flow_spatial_filtering_anisotropic_enclosure_l2_cell`)**:
Relaxes the pointwise `L^∞` orthogonal radius bound in `ratchet_flow_spatial_filtering_anisotropic_enclosure`
to the pure `L²(π_X)` orthogonal intra-cell variance
`∑ x, π_X x * vecNormSq ((feat x - feat (x_rep (cellOf x))) - (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x))))) ≤ δ_perp_sq`
(tolerating arbitrary outlier diameter!), proving
`E_intra_h ≤ 2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * δ_perp_sq + 2 * E_par` and closing Wall 2
directly through `stopped_predictor_scale_invariant_snr_risk_ceiling`. -/
theorem ratchet_flow_spatial_filtering_anisotropic_enclosure_l2_cell
    {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell]
    {r_task C L : ℕ} {m : ℕ → ℕ} (W : OrderKJetMotherWavelet)
    (cellOf : X → A_cell) (π_X : X → ℝ) (feat : X → Fin (m 0) → ℝ)
    (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1)
    (hπ_cell_pos : ∀ a : A_cell, 0 < pushCellDist cellOf π_X a)
    {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N') (A : (Fin N → X) → (X → Fin C → ℝ)) (ω : Fin N → X)
    (W_0 Δ_res : ∀ ℓ : Fin L, Matrix (Fin (m (ℓ.val + 1))) (Fin (m ℓ.val)) ℝ)
    (U_coh : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin r_task) ℝ)
    (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ) (b_t : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ)
    (W_out : Matrix (Fin C) (Fin (m L)) ℝ) (b_out : Fin C → ℝ)
    (hA_lin : ∀ x : X, ∀ c : Fin C,
      A ω x c = (W_out *ᵥ spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_t (feat x) L) c + b_out c)
    (x_rep : A_cell → X) {σ_hid B_res B_coh : ℕ → ℝ} {δ_perp_sq : ℝ}
    (hσ : ∀ ℓ, ℓ < L → 0 ≤ σ_hid ℓ) (hBres : ∀ ℓ, ℓ < L → 0 ≤ B_res ℓ)
    (hBcoh : ∀ ℓ, ℓ < L → 0 ≤ B_coh ℓ) (hQ0 : (Q 0)ᵀ * Q 0 = 1)
    (hop : ∀ ℓ : Fin L, ∀ u : Fin (m ℓ.val) → ℝ, vecNorm (W_0 ℓ *ᵥ u) ≤ 4 * σ_hid ℓ.val * vecNorm u)
    (hres : ∀ ℓ : Fin L, frobSq (Δ_res ℓ) ≤ (B_res ℓ.val) ^ 2)
    (hU : ∀ ℓ, ℓ < L → ∀ v : Fin r_task → ℝ, vecNorm (U_coh ℓ *ᵥ v) ≤ B_coh ℓ * vecNorm v)
    (hδ_perp_l2 : ∑ x : X, π_X x *
      vecNormSq ((feat x - feat (x_rep (cellOf x))) -
        (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x))))) ≤ δ_perp_sq)
    (K : A_cell → A_cell → ℝ) (y_val : Fin C) {κ_pop K_max lam_pop G_coh ρ_align θ_split γ_tr γ_test : ℝ}
    (hK_nn : ∀ a b : A_cell, 0 ≤ K a b) (hKmax_nn : 0 ≤ K_max) (hK_max : ∀ a b : A_cell, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hfrob_pos : 0 < frobSq W_out) (hGcoh : 0 < G_coh)
    (hρ : 0 < ρ_align) (hθ0 : 0 < θ_split) (hθ1 : θ_split < 1) (hγ : γ_test < γ_tr)
    (halign : ρ_align * frobSq W_out * G_coh ≤ (γ_tr - γ_test) ^ 2)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : A_cell, κ_pop ≤ ∑ a : A_cell, pushCellDist cellOf π_X a * K a b)
    (hPoinc_pop :
      let h_bar : A_cell → Fin (m L) → ℝ :=
        fun a => spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_t (feat (x_rep a)) L
      let f_bar : A_cell → Fin C → ℝ := fun a c => (W_out *ᵥ h_bar a) c + b_out c
      let f_mean_π : Fin C → ℝ := fun c => ∑ a : A_cell, pushCellDist cellOf π_X a * f_bar a c
      lam_pop * (∑ a : A_cell, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
        kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar)
    (hMargin :
      let h_bar : A_cell → Fin (m L) → ℝ :=
        fun a => spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_t (feat (x_rep a)) L
      let f_bar : A_cell → Fin C → ℝ := fun a c => (W_out *ᵥ h_bar a) c + b_out c
      let f_mean_μ : Fin C → ℝ := fun c => ∑ a : A_cell, empMeasure (cellOf ∘ ω) a * f_bar a c
      HasClassMargin f_mean_μ y_val γ_tr) :
    let c_trans : ℕ → ℝ := fun ℓ => W.L_σ * (4 * σ_hid ℓ + B_res ℓ)
    let eval := spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_t
    let h_L : X → Fin (m L) → ℝ := fun x => eval (feat x) L
    let h_bar : A_cell → Fin (m L) → ℝ := fun a => h_L (x_rep a)
    let μ_cell := empMeasure (cellOf ∘ ω)
    let E_intra_h := ∑ x : X, π_X x * vecNormSq (h_L x - h_bar (cellOf x))
    let Δ_perp_x : X → ℝ := fun x =>
      (∏ ℓ ∈ Finset.range L, c_trans ℓ) *
        vecNorm ((feat x - feat (x_rep (cellOf x))) -
          (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x)))))
    let Δ_par_x : X → ℝ := fun x =>
      (∏ ℓ ∈ Finset.range L, c_trans ℓ) * vecNorm ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x)))) +
      ∑ ℓ ∈ Finset.range L, (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j) * (W.L_σ * B_coh ℓ) *
        vecNorm ((Q ℓ)ᵀ *ᵥ (eval (feat x) ℓ - eval (feat (x_rep (cellOf x))) ℓ))
    let E_par : ℝ := ∑ x : X, π_X x * (Δ_par_x x) ^ 2
    let E_par_stage : ℕ → ℝ := fun ℓ =>
      ∑ x : X, π_X x * vecNormSq ((Q ℓ)ᵀ *ᵥ (eval (feat x) ℓ - eval (feat (x_rep (cellOf x))) ℓ))
    let E_bound : ℝ := 2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * δ_perp_sq + 2 * E_par
    let R_aniso := (8 / (κ_pop * (1 - θ_split) ^ 2 * ρ_align)) *
        ((4 + 6 * K_max / lam_pop) * (kernelSelfDirichlet K μ_cell h_bar / G_coh)) +
      (2 / (θ_split ^ 2 * ρ_align)) * (E_bound / G_coh)
    (∀ x : X, vecNorm (h_L x - h_bar (cellOf x)) ≤ Δ_perp_x x + Δ_par_x x) ∧
    E_par ≤ ((L : ℝ) + 1) * ((∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * E_par_stage 0 +
      ∑ ℓ ∈ Finset.range L, (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j ^ 2) * (W.L_σ * B_coh ℓ) ^ 2 * E_par_stage ℓ) ∧
    E_intra_h ≤ E_bound ∧
    ∑ x : X, π_X x * marginErrInd (A ω x) y_val γ_test ≤ R_aniso ∧
    ∑ ω' : Fin N' → X,
      prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (A ω x') y_val γ_test) ≤ R_aniso ∧
    (∀ c_0 : ℝ, 0 ≤ c_0 → (∀ ℓ, ℓ < L → c_trans ℓ ≤ c_0) → (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) ≤ c_0 ^ (2 * L)) := by
  intro c_trans eval h_L h_bar μ_cell E_intra_h Δ_perp_x Δ_par_x E_par E_par_stage E_bound R_aniso
  have hct_nn : ∀ ℓ, ℓ < L → 0 ≤ c_trans ℓ := fun ℓ hℓ => mul_nonneg W.hL_pos.le (by linarith [hσ ℓ hℓ, hBres ℓ hℓ])
  have hpt : ∀ x : X, vecNorm (h_L x - h_bar (cellOf x)) ≤ Δ_perp_x x + Δ_par_x x := fun x => by
    have hch := spatialChainEval_anisotropic_contraction W L (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_t
      hσ hBres hBcoh hQ0 (fun ℓ hℓ u => by simpa [padFinMat, hℓ] using hop ⟨ℓ, hℓ⟩ u)
      (fun ℓ hℓ => by simpa [padFinMat, hℓ] using hres ⟨ℓ, hℓ⟩) hU (feat x) (feat (x_rep (cellOf x)))
    simpa [eval, h_L, h_bar, Δ_perp_x, Δ_par_x] using hch
  have hE_par_stage := e_par_stage_bound W π_X hπX_nn cellOf feat x_rep eval c_trans B_coh Q L (fun _ => rfl)
  have hE_bound : E_intra_h ≤ E_bound := by
    have hpt_sq : ∀ x : X, vecNormSq (h_L x - h_bar (cellOf x)) ≤
        2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) *
          vecNormSq ((feat x - feat (x_rep (cellOf x))) -
            (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x))))) + 2 * (Δ_par_x x) ^ 2 := fun x => by
      rw [← sq_vecNorm (h_L x - h_bar (cellOf x))]
      have h1 : vecNorm (h_L x - h_bar (cellOf x)) ^ 2 ≤ (Δ_perp_x x + Δ_par_x x) ^ 2 :=
        pow_le_pow_left₀ (vecNorm_nonneg _) (hpt x) 2
      have h2 : (Δ_perp_x x + Δ_par_x x) ^ 2 ≤ 2 * (Δ_perp_x x) ^ 2 + 2 * (Δ_par_x x) ^ 2 := by
        nlinarith [sq_nonneg (Δ_perp_x x - Δ_par_x x)]
      have hdp : (Δ_perp_x x) ^ 2 = (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) *
          vecNormSq ((feat x - feat (x_rep (cellOf x))) -
            (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x))))) := by
        dsimp [Δ_perp_x]
        rw [mul_pow, Finset.prod_pow, sq_vecNorm]
      linarith
    have hprod_sq_nn : 0 ≤ 2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) :=
      mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => sq_nonneg _)
    calc E_intra_h
        ≤ ∑ x : X, π_X x * (2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) *
            vecNormSq ((feat x - feat (x_rep (cellOf x))) -
              (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x))))) + 2 * (Δ_par_x x) ^ 2) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt_sq x) (hπX_nn x)
      _ = 2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) *
            (∑ x : X, π_X x * vecNormSq ((feat x - feat (x_rep (cellOf x))) -
              (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x)))))) + 2 * E_par := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
          · dsimp [E_par]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ 2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * δ_perp_sq + 2 * E_par :=
          add_le_add (mul_le_mul_of_nonneg_left hδ_perp_l2 hprod_sq_nn) le_rfl
  obtain ⟨_, _, hpop_snr, htest_snr⟩ := stopped_predictor_scale_invariant_snr_risk_ceiling
    cellOf π_X hπX_nn hπX_sum hπ_cell_pos hN hN' A ω W_out b_out h_L h_bar hA_lin K y_val
    hK_nn hKmax_nn hK_max hκ hlam hfrob_pos hGcoh hρ hθ0 hθ1 hγ halign hgood hcov_pop hPoinc_pop hMargin
  have hsnr_le := add_le_add (le_refl ((8 / (κ_pop * (1 - θ_split) ^ 2 * ρ_align)) *
      ((4 + 6 * K_max / lam_pop) * (kernelSelfDirichlet K μ_cell h_bar / G_coh))))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hE_bound hGcoh.le) (by positivity : 0 ≤ 2 / (θ_split ^ 2 * ρ_align)))
  have hpow_decay := prod_sq_le_pow L c_trans hct_nn
  exact ⟨hpt, hE_par_stage, hE_bound, hpop_snr.trans hsnr_le, htest_snr.trans hsnr_le, hpow_decay⟩

/-- **Depth-`L` Anisotropic Kernel Dirichlet Contraction** integrating `spatialChainEval_anisotropic_contraction` against nonnegative `K, μ, ν`. -/
theorem spatialChainEval_anisotropic_dirichlet_contraction {X_val : Type*} [Fintype X_val] {m : ℕ → ℕ} {r_task : ℕ}
    (W : OrderKJetMotherWavelet) (L : ℕ) (W_0 Δ_res : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (U_coh : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin r_task) ℝ) (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ)
    (b_t : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) (feat : X_val → Fin (m 0) → ℝ) {σ_hid B_res B_coh : ℕ → ℝ}
    (hσ : ∀ ℓ, ℓ < L → 0 ≤ σ_hid ℓ) (hBres : ∀ ℓ, ℓ < L → 0 ≤ B_res ℓ) (hBcoh : ∀ ℓ, ℓ < L → 0 ≤ B_coh ℓ) (hQ0 : (Q 0)ᵀ * Q 0 = 1)
    (hop : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (W_0 ℓ *ᵥ u) ≤ 4 * σ_hid ℓ * vecNorm u)
    (hres : ∀ ℓ, ℓ < L → frobSq (Δ_res ℓ) ≤ (B_res ℓ) ^ 2) (hU : ∀ ℓ, ℓ < L → ∀ v : Fin r_task → ℝ, vecNorm (U_coh ℓ *ᵥ v) ≤ B_coh ℓ * vecNorm v)
    (K : X_val → X_val → ℝ) (μ ν : X_val → ℝ) (hK_nn : ∀ x x', 0 ≤ K x x') (hμ_nn : ∀ x, 0 ≤ μ x) (hν_nn : ∀ x', 0 ≤ ν x') :
    let eval := spatialChainEval W W_0 Δ_res U_coh Q b_t; let c_trans : ℕ → ℝ := fun ℓ => W.L_σ * (4 * σ_hid ℓ + B_res ℓ)
    let h_L : X_val → Fin (m L) → ℝ := fun x => eval (feat x) L; let f_perp : X_val → Fin (m 0) → ℝ := fun x => feat x - (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ feat x)
    let f_par : ℕ → X_val → Fin r_task → ℝ := fun ℓ x => (Q ℓ)ᵀ *ᵥ eval (feat x) ℓ
    kernelCrossDirichlet K μ ν h_L ≤ 2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * kernelCrossDirichlet K μ ν f_perp + 2 * ((L : ℝ) + 1) * ((∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * kernelCrossDirichlet K μ ν (f_par 0) + ∑ ℓ ∈ Finset.range L, (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j ^ 2) * (W.L_σ * B_coh ℓ) ^ 2 * kernelCrossDirichlet K μ ν (f_par ℓ)) ∧
    kernelSelfDirichlet K μ h_L ≤ 2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * kernelSelfDirichlet K μ f_perp + 2 * ((L : ℝ) + 1) * ((∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * kernelSelfDirichlet K μ (f_par 0) + ∑ ℓ ∈ Finset.range L, (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j ^ 2) * (W.L_σ * B_coh ℓ) ^ 2 * kernelSelfDirichlet K μ (f_par ℓ)) := by
  intro eval c_trans h_L f_perp f_par
  let p0 : ℝ := ∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2; let cs : ℕ → ℝ := fun ℓ => (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j ^ 2) * (W.L_σ * B_coh ℓ) ^ 2
  have hcross : ∀ ν' : X_val → ℝ, (∀ x', 0 ≤ ν' x') → kernelCrossDirichlet K μ ν' h_L ≤ 2 * p0 * kernelCrossDirichlet K μ ν' f_perp + 2 * ((L : ℝ) + 1) * (p0 * kernelCrossDirichlet K μ ν' (f_par 0) + ∑ ℓ ∈ Finset.range L, cs ℓ * kernelCrossDirichlet K μ ν' (f_par ℓ)) := fun ν' hν' => by
    have hpt : ∀ x x' : X_val, vecSq (fun i => h_L x i - h_L x' i) ≤ 2 * p0 * vecSq (fun i => f_perp x i - f_perp x' i) + 2 * ((L : ℝ) + 1) * (p0 * vecSq (fun i => f_par 0 x i - f_par 0 x' i) + ∑ ℓ ∈ Finset.range L, cs ℓ * vecSq (fun i => f_par ℓ x i - f_par ℓ x' i)) := fun x x' => by
      have hfperp : (feat x - feat x') - (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (feat x - feat x')) = f_perp x - f_perp x' := by dsimp [f_perp]; simp only [Matrix.mulVec_sub]; abel
      have hfpar : ∀ ℓ, (Q ℓ)ᵀ *ᵥ (eval (feat x) ℓ - eval (feat x') ℓ) = f_par ℓ x - f_par ℓ x' := fun ℓ => by dsimp [f_par]; rw [Matrix.mulVec_sub]
      let a := (∏ ℓ ∈ Finset.range L, c_trans ℓ) * vecNorm (f_perp x - f_perp x')
      let b := (∏ ℓ ∈ Finset.range L, c_trans ℓ) * vecNorm (f_par 0 x - f_par 0 x') + ∑ ℓ ∈ Finset.range L, (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j) * (W.L_σ * B_coh ℓ) * vecNorm (f_par ℓ x - f_par ℓ x')
      have hch : vecNorm (h_L x - h_L x') ≤ a + b := by dsimp only [a, b]; rw [← hfperp, ← (show (Q 0)ᵀ *ᵥ (feat x - feat x') = f_par 0 x - f_par 0 x' from hfpar 0)]; simp_rw [← hfpar]; exact spatialChainEval_anisotropic_contraction W L W_0 Δ_res U_coh Q b_t hσ hBres hBcoh hQ0 hop hres hU (feat x) (feat x')
      have hsq1 : vecNormSq (h_L x - h_L x') ≤ 2 * a ^ 2 + 2 * b ^ 2 := by rw [← sq_vecNorm]; have := pow_le_pow_left₀ (vecNorm_nonneg _) hch 2; nlinarith [sq_nonneg (a - b)]
      have ha : a ^ 2 = p0 * vecSq (fun i => f_perp x i - f_perp x' i) := by dsimp [a, p0]; rw [mul_pow, Finset.prod_pow, sq_vecNorm]; rfl
      have hb : b ^ 2 ≤ ((L : ℝ) + 1) * (p0 * vecSq (fun i => f_par 0 x i - f_par 0 x' i) + ∑ ℓ ∈ Finset.range L, cs ℓ * vecSq (fun i => f_par ℓ x i - f_par ℓ x' i)) := by
        refine (real_add_sum_range_sq_le L ((∏ ℓ ∈ Finset.range L, c_trans ℓ) * vecNorm (f_par 0 x - f_par 0 x')) (fun ℓ => (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j) * (W.L_σ * B_coh ℓ) * vecNorm (f_par ℓ x - f_par ℓ x'))).trans_eq ?_; dsimp [p0, cs]; simp_rw [mul_pow, sq_vecNorm, Finset.prod_pow]; rfl
      have : vecSq (fun i => h_L x i - h_L x' i) = vecNormSq (h_L x - h_L x') := rfl; linarith [hsq1, ha, hb]
    have hsum_lin : ∀ F : ℕ → X_val → X_val → ℝ, (∑ x : X_val, ∑ x' : X_val, μ x * ν' x' * K x x' * ∑ ℓ ∈ Finset.range L, cs ℓ * F ℓ x x') = ∑ ℓ ∈ Finset.range L, cs ℓ * ∑ x : X_val, ∑ x' : X_val, μ x * ν' x' * K x x' * F ℓ x x' := fun F => by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    unfold kernelCrossDirichlet; refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (hpt x x') (mul_nonneg (mul_nonneg (hμ_nn x) (hν' x')) (hK_nn x x'))).trans_eq ?_
    simp_rw [show ∀ w p q s : ℝ, w * (2 * p0 * p + 2 * ((L : ℝ) + 1) * (p0 * q + s)) = 2 * p0 * (w * p) + 2 * ((L : ℝ) + 1) * (p0 * (w * q) + w * s) from fun _ _ _ _ => by ring, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hsum_lin (fun ℓ x x' => vecSq (fun i => f_par ℓ x i - f_par ℓ x' i))]
  refine ⟨hcross ν hν_nn, ?_⟩; unfold kernelSelfDirichlet
  have hsum_h : (1 / 2 : ℝ) * ∑ ℓ ∈ Finset.range L, cs ℓ * kernelCrossDirichlet K μ μ (f_par ℓ) = ∑ ℓ ∈ Finset.range L, cs ℓ * ((1 / 2 : ℝ) * kernelCrossDirichlet K μ μ (f_par ℓ)) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  exact (mul_le_mul_of_nonneg_left (hcross μ hμ_nn) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by rw [← hsum_h]; ring)
end
end Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
