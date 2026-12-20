module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
public import Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
public import Paper.Library.CoherentFitting.PillarNecessity.WaveletAbsorbedRatchetClosure
public import Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization

/-!
# `Paper.Library.CoherentFitting.PillarNecessity.WaveletNecessityBarriers` — Pure-`(M2)` Necessity Tetrad
Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0 admit`, `0` limits/`sSup`/`HasDerivAt`, `(M2)`
provenance) necessity barriers across `L = k + 2 ≥ 2`: `simMulti_frozen_layer1_risk_ge_log_two`,
`simMulti_affine_activation_parity_barrier`, `ratchet_high_dirichlet_depth_L_collapse`,
`wavelet_localized_spike_non_transfer`, `tail_outlier_signed_energy_ge`,
`tail_outlier_monopoly_exceeds_floor`, `nonwavelet_tail_monopoly_det_collapse`, and
`wavelet_ratchet_necessity_tetrad`. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.PillarNecessity.WaveletNecessityBarriers

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (binaryLogisticLoss)
open Paper.Library.Common.LinearAlgebra (frobSq vecNorm)
open Paper.Library.CoherentFitting.PillarNecessity.WaveletAbsorbedRatchetClosure
  (tailOutliers subsetProj malicious_nonwavelet_tail_monopoly_witness)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
open Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetFlow (opposite_label_bijection_collapse)
open Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain (spatialChainEval)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (gram)
open Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle (RatchetState)
open Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
  (spikeMemorizer marginErrInd m2_localized_kernel_spike_memorization_non_transfer)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Barrier 1: Frozen / Null-Signal Layer-1 Collapse on `SimMultiParam k m d` -/

private lemma binaryLogisticLoss_ge_log_two_of_le {f_pos f_neg : ℝ} (hle : f_pos ≤ f_neg) :
    Real.log 2 ≤ binaryLogisticLoss f_pos f_neg := by
  unfold binaryLogisticLoss
  set x := Real.exp (-f_pos / 2); set y := Real.exp (f_neg / 2)
  have hxy : 1 ≤ x * y := by
    dsimp [x, y]; rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hprod : (2 : ℝ) ^ 2 ≤ (1 + Real.exp (-f_pos)) * (1 + Real.exp f_neg) := by
    have hx2 : x ^ 2 = Real.exp (-f_pos) := by dsimp [x]; rw [sq, ← Real.exp_add]; ring_nf
    have hy2 : y ^ 2 = Real.exp f_neg := by dsimp [y]; rw [sq, ← Real.exp_add]; ring_nf
    have hx_pos : 0 < x := Real.exp_pos _
    have hy_pos : 0 < y := Real.exp_pos _
    rw [← hx2, ← hy2]; nlinarith [sq_nonneg (x - y)]
  have hlog := Real.log_le_log (by norm_num) hprod
  rw [Real.log_pow, Real.log_mul (by linarith [Real.exp_pos (-f_pos)])
    (by linarith [Real.exp_pos f_neg])] at hlog
  push_cast at hlog; linarith

/-- **Barrier 1 (Frozen / `P_⊥`-Null Layer-1 Risk Lock at Arbitrary Depth `L = k + 2`)**:
covers both `meanZeroProj (θ.W₁ *ᵥ μ) = 0` and raw null-space `θ.W₁ *ᵥ μ = 0`. -/
theorem simMulti_frozen_layer1_risk_ge_log_two (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    {k m d : ℕ} (μ : Fin d → ℝ) (θ : SimMultiParam k m d)
    (h_frozen : meanZeroProj (θ.W₁ *ᵥ μ) = 0) :
    (∀ ℓ : Fin (k + 2),
      simMultiZTrace W.σ z_2 θ μ ℓ = simMultiZTrace W.σ z_2 θ (-μ) ℓ ∧
      simMultiHTrace W.σ z_2 θ μ ℓ = simMultiHTrace W.σ z_2 θ (-μ) ℓ) ∧
    simMultiLogit W.σ z_2 θ μ = simMultiLogit W.σ z_2 θ (-μ) ∧
    Real.log 2 ≤ binaryLogisticLoss (simMultiLogit W.σ z_2 θ μ) (simMultiLogit W.σ z_2 θ (-μ)) := by
  have hz : ∀ ℓ, simMultiZTrace W.σ z_2 θ μ ℓ = simMultiZTrace W.σ z_2 θ (-μ) ℓ := fun ℓ => by
    induction ℓ using Fin.induction with
    | zero => rw [simMultiZTrace_zero, simMultiZTrace_zero, Matrix.mulVec_neg, meanZeroProj_neg,
        h_frozen, neg_zero]
    | succ j ih => rw [simMultiZTrace_succ, simMultiZTrace_succ, ih]
  have hh : ∀ ℓ, simMultiHTrace W.σ z_2 θ μ ℓ = simMultiHTrace W.σ z_2 θ (-μ) ℓ :=
    fun ℓ => by unfold simMultiHTrace; rw [hz ℓ]
  have hlogit : simMultiLogit W.σ z_2 θ μ = simMultiLogit W.σ z_2 θ (-μ) := by
    unfold simMultiLogit; rw [hh (Fin.last (k + 1))]
  exact ⟨fun ℓ => ⟨hz ℓ, hh ℓ⟩, hlogit, binaryLogisticLoss_ge_log_two_of_le hlogit.le⟩

/-! ## Section 2 — Barrier 2: Affine (`k_* < 2`) Collapse & Parity Lock at Arbitrary Depth -/

private def simMultiAffZLin (a : ℝ) {k m d : ℕ} (θ : SimMultiParam k m d)
    (x : Fin d → ℝ) : Fin (k + 2) → Fin m → ℝ :=
  Fin.induction (meanZeroProj (θ.W₁ *ᵥ x)) (fun ℓ z => meanZeroProj (θ.W_hid ℓ *ᵥ (a • z)))

private lemma simMultiAffZLin_linear (a : ℝ) {k m d : ℕ} (θ : SimMultiParam k m d)
    (ℓ : Fin (k + 2)) :
    (∀ x₁ x₂, simMultiAffZLin a θ (x₁ + x₂) ℓ =
      simMultiAffZLin a θ x₁ ℓ + simMultiAffZLin a θ x₂ ℓ) ∧
    (∀ (c : ℝ) (x : Fin d → ℝ),
      simMultiAffZLin a θ (c • x) ℓ = c • simMultiAffZLin a θ x ℓ) := by
  induction ℓ using Fin.induction with
  | zero =>
    exact ⟨fun _ _ => by simp [simMultiAffZLin, Matrix.mulVec_add, meanZeroProj_add],
      fun _ _ => by simp [simMultiAffZLin, Matrix.mulVec_smul, meanZeroProj_smul]⟩
  | succ j ih =>
    refine ⟨fun x₁ x₂ => ?_, fun c x => ?_⟩ <;> dsimp only [simMultiAffZLin] at ih ⊢
    · rw [Fin.induction_succ, Fin.induction_succ, Fin.induction_succ, ih.1, smul_add,
        Matrix.mulVec_add, meanZeroProj_add]
    · rw [Fin.induction_succ, Fin.induction_succ, ih.2, smul_comm a c, Matrix.mulVec_smul,
        meanZeroProj_smul]

private lemma simMultiAffZLin_idem (a : ℝ) {k m d : ℕ} (θ : SimMultiParam k m d)
    (x : Fin d → ℝ) (ℓ : Fin (k + 2)) :
    meanZeroProj (simMultiAffZLin a θ x ℓ) = simMultiAffZLin a θ x ℓ :=
  Fin.cases (meanZeroProj_idem _) (fun _ => meanZeroProj_idem _) ℓ

private lemma simMultiHTrace_affine_aux (a b z_2 : ℝ) {m : ℕ} (v : Fin m → ℝ)
    (hv : meanZeroProj v = v) : meanZeroProj (fun r => affineAct a b (v r + z_2)) = a • v := by
  have hfun : (fun r => affineAct a b (v r + z_2)) = a • v + fun _ => a * z_2 + b := by
    ext r; simp only [affineAct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hfun, meanZeroProj_add, meanZeroProj_const, add_zero, meanZeroProj_smul, hv]

private lemma simMultiZTrace_affineAct (a b z_2 : ℝ) {k m d : ℕ} (θ : SimMultiParam k m d)
    (x : Fin d → ℝ) (ℓ : Fin (k + 2)) :
    simMultiZTrace (affineAct a b) z_2 θ x ℓ = fun i => simMultiAffZLin a θ x ℓ i + z_2 := by
  induction ℓ using Fin.induction with
  | zero => rw [simMultiZTrace_zero]; rfl
  | succ j ih =>
    rw [simMultiZTrace_succ, ih, simMultiHTrace_affine_aux a b z_2 _ (simMultiAffZLin_idem a θ x _)]
    rfl

private lemma simMultiLogit_affineAct_eq_dot (a b z_2 : ℝ) {k m d : ℕ} (θ : SimMultiParam k m d) :
    ∃ w_eff : Fin d → ℝ, ∀ x : Fin d → ℝ,
      simMultiLogit (affineAct a b) z_2 θ x = w_eff ⬝ᵥ x + θ.b_out := by
  let last := Fin.last (k + 1)
  refine ⟨fun c => θ.w_out ⬝ᵥ (a • simMultiAffZLin a θ (Pi.single c 1) last), fun x => ?_⟩
  have hH : simMultiHTrace (affineAct a b) z_2 θ x last = a • simMultiAffZLin a θ x last := by
    unfold simMultiHTrace; rw [simMultiZTrace_affineAct]
    exact simMultiHTrace_affine_aux a b z_2 _ (simMultiAffZLin_idem a θ x last)
  let L : (Fin d → ℝ) →+ (Fin m → ℝ) :=
    { toFun := fun v => simMultiAffZLin a θ v last
      map_zero' := by simpa using (simMultiAffZLin_linear a θ last).2 0 0
      map_add' := (simMultiAffZLin_linear a θ last).1 }
  have hlin : simMultiAffZLin a θ x last =
      ∑ c : Fin d, x c • simMultiAffZLin a θ (Pi.single c 1) last := by
    change L x = _
    nth_rw 1 [show x = ∑ c : Fin d, x c • Pi.single c (1 : ℝ) by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; exact Finset.sum_congr rfl fun c _ => (simMultiAffZLin_linear a θ last).2 (x c) _
  unfold simMultiLogit; rw [hH, hlin, Finset.smul_sum, dotProduct_sum]
  congr 1; rw [dotProduct]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_comm, dotProduct_smul, smul_eq_mul, mul_comm (x c)]

/-- **Barrier 2 (Affine `k_* < 2` Collapse at Arbitrary Depth `L = k + 2`)**. -/
theorem simMulti_affine_activation_parity_barrier (a b z_2 : ℝ) {k m : ℕ} :
    (∀ {d : ℕ} (θ : SimMultiParam k m d),
      (∀ (ℓ : Fin (k + 2)) (x₁ x₂ : Fin d → ℝ),
        simMultiZTrace (affineAct a b) z_2 θ (x₁ + x₂) ℓ + simMultiZTrace (affineAct a b) z_2 θ 0 ℓ =
        simMultiZTrace (affineAct a b) z_2 θ x₁ ℓ + simMultiZTrace (affineAct a b) z_2 θ x₂ ℓ) ∧
      (∀ x₁ x₂ : Fin d → ℝ,
        simMultiLogit (affineAct a b) z_2 θ (x₁ + x₂) + simMultiLogit (affineAct a b) z_2 θ 0 =
        simMultiLogit (affineAct a b) z_2 θ x₁ + simMultiLogit (affineAct a b) z_2 θ x₂) ∧
      (∃ w_eff : Fin d → ℝ, ∀ x : Fin d → ℝ,
        simMultiLogit (affineAct a b) z_2 θ x = w_eff ⬝ᵥ x + θ.b_out)) ∧
    (∀ (θ : SimMultiParam k m 2),
      (∑ s : Fin 4, paritySign s * simMultiLogit (affineAct a b) z_2 θ (parityInput s) = 0) ∧
      Real.log 2 ≤ parityLogisticRisk (fun x => simMultiLogit (affineAct a b) z_2 θ x)) := by
  refine ⟨fun {d} θ => ?_, fun θ => ?_⟩
  · obtain ⟨w_eff, hw⟩ := simMultiLogit_affineAct_eq_dot a b z_2 θ
    have h0 : ∀ ℓ, simMultiAffZLin a θ 0 ℓ = 0 :=
      fun ℓ => by simpa using (simMultiAffZLin_linear a θ ℓ).2 0 0
    exact ⟨fun ℓ x₁ x₂ => by ext i; simp only [Pi.add_apply, simMultiZTrace_affineAct,
        (simMultiAffZLin_linear a θ ℓ).1, h0 ℓ, Pi.zero_apply]; ring,
      fun x₁ x₂ => by simp only [hw, dotProduct_add, dotProduct_zero]; ring, w_eff, hw⟩
  · obtain ⟨w_eff, hw⟩ := simMultiLogit_affineAct_eq_dot a b z_2 θ
    have hform : ∀ s, simMultiLogit (affineAct a b) z_2 θ (parityInput s) =
        θ.b_out + w_eff 0 * parityInput s 0 + w_eff 1 * parityInput s 1 :=
      fun s => by rw [hw, dotProduct, Fin.sum_univ_two]; ring
    exact ⟨by simp_rw [hform]; simp [Fin.sum_univ_four, paritySign, parityInput]; ring,
      affine_parity_risk_ge_log_two θ.b_out (w_eff 0) (w_eff 1) hform⟩

/-! ## Section 3 — Barrier 3: High-Dirichlet Opposite-Label Collapse at Depth `L` -/

/-- **Barrier 3 (Missing Ratchet Flow / High-Dirichlet Depth-`L` Collapse)**. -/
theorem ratchet_high_dirichlet_depth_L_collapse
    (W : OrderKJetMotherWavelet) {r_task N : ℕ} {m : ℕ → ℕ} (L : ℕ)
    (W_0 Δ_res : ∀ ℓ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (U_coh : ∀ ℓ, Matrix (Fin (m (ℓ + 1))) (Fin r_task) ℝ)
    (Q : ∀ ℓ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ) (b_t : ∀ ℓ, Fin (m (ℓ + 1)) → ℝ)
    (π : Fin N ≃ Fin N) (h_samp : Fin N → Fin (m 0) → ℝ) (y_cols : Fin r_task → Fin N → ℝ)
    (hy_opp : ∀ a s, y_cols a (π s) = -y_cols a s) (hy_bdd : ∀ a s, |y_cols a s| ≤ 1) :
    let h_L := fun s => spatialChainEval W W_0 Δ_res U_coh Q b_t (h_samp s) L
    let C_L : Matrix (Fin (m L)) (Fin r_task) ℝ := Matrix.of fun i a => (∑ s, y_cols a s • h_L s) i
    (∀ a, vecNorm (∑ s : Fin N, y_cols a s • h_L s) ≤
      (1 / 2 : ℝ) * ∑ s : Fin N, vecNorm (h_L s - h_L (π s))) ∧
    ((∀ s : Fin N, h_samp (π s) = h_samp s) → C_L = 0 ∧ (1 ≤ r_task →
      ¬ (gram C_L).PosDef ∧ ¬ ∃ S_L : RatchetState (m L) r_task, S_L.H_coh = C_L)) := by
  intro h_L C_L
  have hbij := fun a => opposite_label_bijection_collapse π h_L (y_cols a) (hy_opp a) (hy_bdd a)
  refine ⟨fun a => (hbij a).1, fun hsame => ?_⟩
  have hC0 : C_L = 0 := by
    ext i a; have ha := (hbij a).2 fun s => by dsimp [h_L]; rw [hsame s]
    dsimp only [C_L]; simp only [Matrix.of_apply]; rw [ha]; rfl
  refine ⟨hC0, fun hr => ?_⟩
  have hnot_pd : ¬ (gram C_L).PosDef := by
    rw [hC0]; intro hpd
    let e0 : Fin r_task → ℝ := fun _ => 1
    have hpos := hpd.dotProduct_mulVec_pos (show e0 ≠ 0 from fun h => one_ne_zero (congrFun h ⟨0, hr⟩))
    rw [show gram (0 : Matrix (Fin (m L)) (Fin r_task) ℝ) *ᵥ e0 = 0 by simp [gram],
      dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hnot_pd, fun ⟨S_L, hSL⟩ => hnot_pd (hSL ▸ S_L.coh_posDef)⟩

/-! ## Section 4 — Barrier 4: Wavelet Tail-Silencing Necessity & Spike Non-Transfer -/

/-- Weighted neuron dual matrix `j, a ↦ w j * V j a`. -/
def weightedDual {m r : ℕ} (w : Fin m → ℝ) (V : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ := Matrix.of fun j a => w j * V j a

/-- **Barrier 4a (Localized Wavelet Spike Memorization Non-Transfer)**. -/
theorem wavelet_localized_spike_non_transfer
    {S_tr X C : Type*} [Fintype S_tr] (Act : OrderKJetMotherWavelet) (b : C → ℝ)
    (α : S_tr → C → ℝ) (dist : S_tr → X → ℝ) (x_test_a x_test_b : X) (y_a y_b : C)
    (hy_ne : y_a ≠ y_b) {A_max R_sep : ℝ} (hA : 0 ≤ A_max) (hR : Act.Z_tail ≤ R_sep)
    (hα : ∀ (i : S_tr) (c : C), |α i c| ≤ A_max)
    (hsep_a : ∀ i : S_tr, R_sep ≤ |dist i x_test_a|) (hsep_b : ∀ i : S_tr, R_sep ≤ |dist i x_test_b|) :
    let f := spikeMemorizer (jetK Act.σ Act.h Act.k_star) b α dist
    min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤
        2 * (Fintype.card S_tr : ℝ) * A_max * Act.φ_tail R_sep ∧
      (Act.φ_tail R_sep ≤ 0 →
        min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤ 0 ∧
          (marginErrInd (f x_test_a) y_a 0 = 1 ∨ marginErrInd (f x_test_b) y_b 0 = 1)) :=
  m2_localized_kernel_spike_memorization_non_transfer Act b α dist x_test_a x_test_b y_a y_b
    hy_ne hA hR hα hsep_a hsep_b

/-- Single outlier `i_0 ∈ tailOutliers z Z0` violating decay drives pairing energy above `B_monopoly^2`. -/
lemma tail_outlier_signed_energy_ge {m r : ℕ} (w_tail : Fin m → ℝ)
    (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) {Z0 B_monopoly : ℝ}
    (hB : 0 ≤ B_monopoly) (i_0 : Fin m) (a_0 b_0 : Fin r) (hi0 : i_0 ∈ tailOutliers z Z0)
    (hmono : B_monopoly ≤ |w_tail i_0|)
    (hsign : ∀ j ∈ tailOutliers z Z0,
      0 ≤ (w_tail i_0 * V i_0 a_0 * C i_0 b_0) * (w_tail j * V j a_0 * C j b_0)) :
    B_monopoly ^ 2 * (V i_0 a_0 * C i_0 b_0) ^ 2 ≤
      frobSq ((weightedDual w_tail V)ᵀ * subsetProj (tailOutliers z Z0) * C) := by
  let S := tailOutliers z Z0; let F_out := (weightedDual w_tail V)ᵀ * subsetProj S * C
  let T : Fin m → ℝ := fun j => w_tail j * V j a_0 * C j b_0
  have hEq : F_out a_0 b_0 = ∑ j ∈ S, T j := by
    dsimp only [F_out]; rw [Matrix.mul_assoc]
    simp only [weightedDual, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      show ∀ j, (subsetProj S * C) j b_0 = if j ∈ S then C j b_0 else 0 from
        fun j => by simp [subsetProj, Matrix.mul_apply, Matrix.diagonal_apply]]
    exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hj]).symm.trans
      (Finset.sum_congr rfl fun j hj => by simp only [hj, ↓reduceIte, T])
  have hsum_sq : (T i_0) ^ 2 ≤ (F_out a_0 b_0) ^ 2 := by
    rw [hEq, ← Finset.add_sum_erase S T hi0]
    have hcross : 0 ≤ T i_0 * ∑ j ∈ S.erase i_0, T j := by
      rw [Finset.mul_sum]; exact Finset.sum_nonneg fun j hj => hsign j (Finset.mem_erase.mp hj).2
    nlinarith [sq_nonneg (∑ j ∈ S.erase i_0, T j)]
  have hT0 : B_monopoly ^ 2 * (V i_0 a_0 * C i_0 b_0) ^ 2 ≤ (T i_0) ^ 2 :=
    (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hB hmono 2).trans_eq (sq_abs _))
      (sq_nonneg _)).trans_eq (by dsimp [T]; ring)
  exact (hT0.trans hsum_sq).trans ((Finset.single_le_sum (fun b _ => sq_nonneg (F_out a_0 b))
    (Finset.mem_univ b_0)).trans (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun _ _ =>
      sq_nonneg _) (Finset.mem_univ a_0)))

/-- **Barrier 4b (Tail Outlier Monopoly Exceeds Active-Bulk Floor — Necessity of `W.htail_localized`)**. -/
theorem tail_outlier_monopoly_exceeds_floor :
    (∀ {m r : ℕ}, 1 ≤ r → ∀ (w_tail : Fin m → ℝ) (z : Fin m → ℝ) {Z0 B_monopoly : ℝ},
      0 ≤ B_monopoly → ∀ i_0 : Fin m, i_0 ∈ tailOutliers z Z0 → B_monopoly ≤ |w_tail i_0| →
      ∃ V C : Matrix (Fin m) (Fin r) ℝ, frobSq V = 1 ∧ (∀ j b, |C j b| ≤ 1) ∧
        B_monopoly ^ 2 ≤ frobSq ((weightedDual w_tail V)ᵀ * subsetProj (tailOutliers z Z0) * C) ∧
        (∀ {B_bulk : ℝ}, 0 ≤ B_bulk → B_bulk < B_monopoly →
          B_bulk ^ 2 < frobSq ((weightedDual w_tail V)ᵀ * subsetProj (tailOutliers z Z0) * C))) ∧
    (∀ (W : OrderKJetMotherWavelet) {r N_out : ℕ} {B_monopoly : ℝ}, 0 < B_monopoly →
      ∀ (R_tail : ℝ), W.Z_tail ≤ R_tail →
        W.φ_tail R_tail ≤ B_monopoly / (2 * ((r : ℝ) * (N_out : ℝ) + 1)) →
        (r : ℝ) * (N_out : ℝ) * (W.φ_tail R_tail) ^ 2 < B_monopoly ^ 2 ∧
        (∀ z_val : ℝ, R_tail ≤ |z_val| → |jetK W.σ W.h W.k_star z_val| < B_monopoly)) := by
  refine ⟨?_, ?_⟩
  · intro m r hr w_tail z Z0 B_monopoly hB i_0 hi0 hmono
    let a0 : Fin r := ⟨0, hr⟩
    let V : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun j a => if j = i_0 ∧ a = a0 then 1 else 0
    let C : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun j b => if j = i_0 ∧ b = a0 then 1 else 0
    have hV_frob : frobSq V = 1 := by
      unfold frobSq; rw [Finset.sum_eq_single i_0]
      · rw [Finset.sum_eq_single a0] <;> simp [V]
      · intro j _ hj; exact Finset.sum_eq_zero fun a _ => by simp [V, hj]
      · simp
    have hsq_le : B_monopoly ^ 2 ≤
        frobSq ((weightedDual w_tail V)ᵀ * subsetProj (tailOutliers z Z0) * C) := by
      simpa [V, C] using tail_outlier_signed_energy_ge w_tail V C z hB i_0 a0 a0 hi0 hmono
        fun j _ => by by_cases hj : j = i_0 <;> simp [V, hj, mul_self_nonneg]
    exact ⟨V, C, hV_frob, fun j b => by dsimp [C]; split_ifs <;> norm_num, hsq_le,
      fun {B_bulk} hBb hlt => lt_of_lt_of_le (pow_lt_pow_left₀ hlt hBb (by decide)) hsq_le⟩
  · intro W r N_out B_monopoly hB R_tail hZR hφR
    let c_fac : ℝ := (r : ℝ) * (N_out : ℝ) + 1
    have hc_pos : 0 < c_fac := by positivity
    change W.φ_tail R_tail ≤ B_monopoly / (2 * c_fac) at hφR
    have hφ_sq : (W.φ_tail R_tail) ^ 2 ≤ B_monopoly ^ 2 / (4 * c_fac ^ 2) :=
      (pow_le_pow_left₀ (W.hφ_nonneg R_tail) hφR 2).trans_eq (by rw [div_pow]; ring)
    have hrN_lt : (r : ℝ) * (N_out : ℝ) < 4 * c_fac ^ 2 := by
      dsimp [c_fac]; nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r),
        (Nat.cast_nonneg N_out : (0 : ℝ) ≤ N_out)]
    have hsq_lt : (r : ℝ) * (N_out : ℝ) * (W.φ_tail R_tail) ^ 2 < B_monopoly ^ 2 :=
      ((mul_le_mul_of_nonneg_left hφ_sq (by positivity)).trans_lt
        (mul_lt_mul_of_pos_right hrN_lt (by positivity))).trans_eq (by field_simp [hc_pos.ne'])
    refine ⟨hsq_lt, fun z_val hz => ?_⟩
    have ht_lt : B_monopoly / (2 * c_fac) < B_monopoly := by
      rw [div_lt_iff₀ (by positivity)]; dsimp [c_fac]
      nlinarith [show (0 : ℝ) ≤ (r : ℝ) * (N_out : ℝ) by positivity]
    exact (((W.htail_localized z_val (hZR.trans hz)).trans (W.hφ_anti hZR hz)).trans hφR).trans_lt ht_lt

lemma nonwavelet_tail_monopoly_det_collapse {r : ℕ} (hr : 1 ≤ r) {Z0 : ℝ} (hZ0 : 0 < Z0) :
    ∃ (w_tail : Fin (r + 1) → ℝ) (z : Fin (r + 1) → ℝ) (V C : Matrix (Fin (r + 1)) (Fin r) ℝ),
      (∀ j b, |C j b| ≤ 1) ∧ (0 : Fin (r + 1)) ∉ tailOutliers z Z0 ∧ (∀ a, V 0 a = 1) ∧
      let F_mal := (weightedDual w_tail V)ᵀ * C
      let F_mal_out := (weightedDual w_tail V)ᵀ * subsetProj (tailOutliers z Z0) * C
      |F_mal.det| = (2 : ℝ) ^ r ∧ |(F_mal - F_mal_out).det| = 0 ∧
        ∀ {θ_out : ℝ}, θ_out < 1 → |(F_mal - F_mal_out).det| < (1 - θ_out) ^ r * |F_mal.det| := by
  let ⟨z, V, C, hC, h0_not, hV0, hdet, hzero, hlt⟩ :=
    malicious_nonwavelet_tail_monopoly_witness.2.2 hr hZ0
  exact ⟨_, z, V, C, hC, h0_not, hV0, hdet, hzero, fun {θ_out} hθ => hlt hθ⟩

/-! ## Section 5 — Unified Pure-`(M2)` Necessity Tetrad -/

/-- **Unified Necessity Tetrad (`wavelet_ratchet_necessity_tetrad`)** across depth `L = k + 2 ≥ 2`. -/
theorem wavelet_ratchet_necessity_tetrad (W : OrderKJetMotherWavelet) :
    (∀ {k m d : ℕ} (z_2 : ℝ) (μ : Fin d → ℝ) (θ : SimMultiParam k m d),
      meanZeroProj (θ.W₁ *ᵥ μ) = 0 → simMultiLogit W.σ z_2 θ μ = simMultiLogit W.σ z_2 θ (-μ) ∧
      Real.log 2 ≤ binaryLogisticLoss (simMultiLogit W.σ z_2 θ μ) (simMultiLogit W.σ z_2 θ (-μ))) ∧
    (∀ {k m : ℕ} (a b z_2 : ℝ) (θ : SimMultiParam k m 2),
      (∀ x₁ x₂, simMultiLogit (affineAct a b) z_2 θ (x₁ + x₂) + simMultiLogit (affineAct a b) z_2 θ 0 =
        simMultiLogit (affineAct a b) z_2 θ x₁ + simMultiLogit (affineAct a b) z_2 θ x₂) ∧
      (∑ s : Fin 4, paritySign s * simMultiLogit (affineAct a b) z_2 θ (parityInput s) = 0) ∧
      Real.log 2 ≤ parityLogisticRisk (fun x => simMultiLogit (affineAct a b) z_2 θ x)) ∧
    (∀ {r_task N : ℕ} {m : ℕ → ℕ} (L : ℕ)
      (W_0 Δ_res : ∀ ℓ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
      (U_coh : ∀ ℓ, Matrix (Fin (m (ℓ + 1))) (Fin r_task) ℝ)
      (Q : ∀ ℓ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ) (b_t : ∀ ℓ, Fin (m (ℓ + 1)) → ℝ)
      (π : Fin N ≃ Fin N) (h_samp : Fin N → Fin (m 0) → ℝ) (y_cols : Fin r_task → Fin N → ℝ),
      (∀ a s, y_cols a (π s) = -y_cols a s) → (∀ a s, |y_cols a s| ≤ 1) →
      (∀ s, h_samp (π s) = h_samp s) →
      let h_L := fun s => spatialChainEval W W_0 Δ_res U_coh Q b_t (h_samp s) L
      let C_L : Matrix (Fin (m L)) (Fin r_task) ℝ := Matrix.of fun i a => (∑ s, y_cols a s • h_L s) i
      C_L = 0 ∧ (1 ≤ r_task → ¬ (gram C_L).PosDef ∧
        ¬ ∃ S_L : RatchetState (m L) r_task, S_L.H_coh = C_L)) ∧
    ((∀ {S_tr X C : Type*} [Fintype S_tr] (b : C → ℝ) (α : S_tr → C → ℝ) (dist : S_tr → X → ℝ)
        (x_a x_b : X) (y_a y_b : C), y_a ≠ y_b → ∀ {A_max R_sep : ℝ}, 0 ≤ A_max →
        W.Z_tail ≤ R_sep → (∀ i c, |α i c| ≤ A_max) → (∀ i, R_sep ≤ |dist i x_a|) →
        (∀ i, R_sep ≤ |dist i x_b|) → let f := spikeMemorizer (jetK W.σ W.h W.k_star) b α dist
        min (f x_a y_a - f x_a y_b) (f x_b y_b - f x_b y_a) ≤
          2 * (Fintype.card S_tr : ℝ) * A_max * W.φ_tail R_sep) ∧
      (∀ {m r : ℕ}, 1 ≤ r → ∀ (w_tail : Fin m → ℝ) (z : Fin m → ℝ) {Z0 B_monopoly : ℝ},
        0 ≤ B_monopoly → ∀ i_0 : Fin m, i_0 ∈ tailOutliers z Z0 → B_monopoly ≤ |w_tail i_0| →
        ∃ V C : Matrix (Fin m) (Fin r) ℝ, frobSq V = 1 ∧ (∀ j b, |C j b| ≤ 1) ∧
          B_monopoly ^ 2 ≤ frobSq ((weightedDual w_tail V)ᵀ * subsetProj (tailOutliers z Z0) * C)) ∧
      (∀ {r N_out : ℕ} {B_monopoly : ℝ}, 0 < B_monopoly → ∀ (R_tail : ℝ), W.Z_tail ≤ R_tail →
        W.φ_tail R_tail ≤ B_monopoly / (2 * ((r : ℝ) * (N_out : ℝ) + 1)) →
        (r : ℝ) * (N_out : ℝ) * (W.φ_tail R_tail) ^ 2 < B_monopoly ^ 2 ∧
        (∀ z_val : ℝ, R_tail ≤ |z_val| → |jetK W.σ W.h W.k_star z_val| < B_monopoly))) :=
  ⟨fun z_2 μ θ hf => (simMulti_frozen_layer1_risk_ge_log_two W z_2 μ θ hf).2,
   fun a b z_2 θ => ⟨(simMulti_affine_activation_parity_barrier a b z_2).1 θ |>.2.1,
      (simMulti_affine_activation_parity_barrier a b z_2).2 θ |>.1,
      (simMulti_affine_activation_parity_barrier a b z_2).2 θ |>.2⟩,
   fun L W_0 Δ_res U_coh Q b_t π h_samp y_cols hy_opp hy_bdd hsame =>
     (ratchet_high_dirichlet_depth_L_collapse W L W_0 Δ_res U_coh Q b_t π h_samp y_cols
       hy_opp hy_bdd).2 hsame,
   ⟨fun b α dist xta xtb ya yb hne _A _R hA hR hα hsa hsb =>
     (wavelet_localized_spike_non_transfer W b α dist xta xtb ya yb hne hA hR hα hsa hsb).1,
    fun {_m _r} hr w_tail z {_Z0 _B} hB i_0 hi0 hmono =>
     let ⟨V, C, hVf, hCb, hle, _⟩ := tail_outlier_monopoly_exceeds_floor.1 hr w_tail z hB i_0 hi0 hmono
     ⟨V, C, hVf, hCb, hle⟩,
    fun hB R_tail hZR hφR => tail_outlier_monopoly_exceeds_floor.2 W hB R_tail hZR hφR⟩⟩

end
end Paper.Library.CoherentFitting.PillarNecessity.WaveletNecessityBarriers
