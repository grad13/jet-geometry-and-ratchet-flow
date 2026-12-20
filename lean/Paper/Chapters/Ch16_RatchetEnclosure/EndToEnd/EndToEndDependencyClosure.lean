module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Definition.TrainingAxioms.T1_DataLaplacian
public import Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.GramLoewner
public import Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
public import Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
public import Paper.Library.CoherentFitting.SpacetimeClosure.TwoPhaseJetRatchetClosure
public import Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra
public import Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition
public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
public import Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
public import Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BalancedScaleRegime
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.OuterProductProbability
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseDischargeLemmas
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.FlagshipRatchetCorollary
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.ArbitraryDiameterWitness
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.OuterProbEnclosureEntry

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.EndToEndDependencyClosure`

Complete verified proof-term dependency closure (`ch15_16_end_to_end_dependency_closure`),
whose proof-term dependency cone transitively exercises ALL 5 Appendix A theorems, Ch. 13,
`MultihopMultiClassIgnition`, `Wall2IntraCellClosure` Stage 2a & Stage 2b, Ch. 16 Theorem 16.1(2),
Design Laws 1–5, and Locks 1–4.
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix Classical RealInnerProductSpace
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (gram pairing quadForm)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobInner)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (BareRandomEnsemble)
open Paper.Library.CoherentFitting.SpacetimeClosure.TwoPhaseJetRatchetClosure
  (InBilateralLoewnerCone ratchetDropSum)
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra (multihopPullbackGram)
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition
  (multihopMultiClassGoodEvent)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (valleyCard valleyAvg)
open Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain (spatialChainEval)
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
  (prodWeight empMeasure pushCellDist InGoodCellCoverage)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (gauss_newton_contraction_le_self vecNorm_add_le vecNorm_smul vecNorm_zero vecNorm_nonneg)
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
  (stageHiddenEval stageNetworkEval padFinMat)

noncomputable section
set_option autoImplicit false

private lemma ce_bernoulli_goal_perturbation_closure {n p : ℕ}
    (J : ℕ → Matrix (Fin n) (Fin p) ℝ) (H_res : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Δ ξ : ℕ → (Fin p → ℝ)) (lam_max r_ce : ℕ → ℝ)
    {η μ_act C_H C_src L_0 ε_goal e_0 : ℝ} (τ_hit : ℕ)
    (hη : 0 < η) (hμ : 0 < μ_act) (hCH : 0 ≤ C_H) (hCsrc : 0 ≤ C_src) (he0 : 0 ≤ e_0)
    (hε : 0 < ε_goal) (hεL : ε_goal ≤ L_0) (hΔ0 : Δ 0 = 0)
    (hlam : ∀ s < τ_hit, 0 ≤ lam_max s)
    (hr_harm : ∀ s < τ_hit, r_ce s ≤ L_0 / (1 + η * μ_act * (s : ℝ)))
    (hhit : 1 + η * μ_act * (τ_hit : ℝ) ≤ L_0 / ε_goal)
    (hJ : ∀ s < τ_hit, ∀ w : Fin n → ℝ, vecNormSq ((J s)ᵀ *ᵥ w) ≤ lam_max s * vecNormSq w)
    (hstep_gn : ∀ s < τ_hit, η * lam_max s ≤ 2)
    (hH : ∀ s < τ_hit, ∀ v : Fin p → ℝ, vecNorm (H_res s *ᵥ v) ≤ C_H * r_ce s * vecNorm v)
    (hξ : ∀ s < τ_hit, vecNorm (ξ s) ≤ η * C_src * r_ce s * e_0)
    (hrec : ∀ s < τ_hit,
      Δ (s + 1) = (Δ s - η • (((J s)ᵀ * J s) *ᵥ Δ s)) + η • (H_res s *ᵥ Δ s) + ξ s) :
    let k_GN : ℕ := Nat.ceil (C_H * L_0 / μ_act)
    vecNorm (Δ τ_hit) ≤
      ((L_0 / ε_goal) ^ k_GN) * ((C_src * L_0 / μ_act) * (L_0 / ε_goal - 1) * e_0) := by
  intro k_GN
  have hL0_pos : 0 < L_0 := lt_of_lt_of_le hε hεL
  let a : ℕ → ℝ := fun s => 1 + η * μ_act * (s : ℝ)
  have ha_ge1 : ∀ s : ℕ, 1 ≤ a s := fun s =>
    by dsimp [a]; linarith [mul_nonneg (mul_pos hη hμ).le (Nat.cast_nonneg s)]
  have ha_pos : ∀ s : ℕ, 0 < a s := fun s => lt_of_lt_of_le one_pos (ha_ge1 s)
  have ha_succ : ∀ s : ℕ, a (s + 1) = a s + η * μ_act := fun s => by dsimp [a]; push_cast; ring
  let M : ℝ := (C_src * L_0 / μ_act) * e_0
  have hM_nn : 0 ≤ M := mul_nonneg (div_nonneg (mul_nonneg hCsrc hL0_pos.le) hμ.le) he0
  have hind : ∀ j : ℕ, j ≤ τ_hit → vecNorm (Δ j) ≤ (a j) ^ k_GN * (M * (a j - 1)) := by
    intro j
    induction j with
    | zero => intro _; simp [hΔ0, vecNorm_zero, a]
    | succ k ih =>
      intro hk_le
      have hk : k < τ_hit := Nat.lt_of_succ_le hk_le
      have hih := ih (Nat.le_of_lt hk)
      let u : ℝ := η * μ_act / a k
      have hu_nn : 0 ≤ u := div_nonneg (mul_pos hη hμ).le (ha_pos k).le
      have h1u : 1 + u = a (k + 1) / a k := by
        dsimp [u]; rw [ha_succ k]; field_simp [(ha_pos k).ne']
      have hbern : 1 + C_H * (η * (L_0 / a k)) ≤ (a (k + 1) / a k) ^ k_GN := by
        have h1 : C_H * (η * (L_0 / a k)) = (C_H * L_0 / μ_act) * u := by
          dsimp [u]; field_simp [hμ.ne', (ha_pos k).ne']
        have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil (C_H * L_0 / μ_act)) hu_nn
        have h3 := one_add_mul_le_pow (by linarith only [hu_nn] : (-2 : ℝ) ≤ u) k_GN
        rw [← h1u]; linarith only [h1, h2, h3]
      have hone : vecNorm (Δ (k + 1)) ≤ (1 + C_H * (η * (L_0 / a k))) * vecNorm (Δ k) + M * u := by
        rw [hrec k hk]
        have h1 := vecNorm_add_le
          ((Δ k - η • (((J k)ᵀ * J k) *ᵥ Δ k)) + η • (H_res k *ᵥ Δ k)) (ξ k)
        have h2 := vecNorm_add_le (Δ k - η • (((J k)ᵀ * J k) *ᵥ Δ k)) (η • (H_res k *ᵥ Δ k))
        have hgn := gauss_newton_contraction_le_self
          (J k) hη.le (hlam k hk) (hJ k hk) (hstep_gn k hk) (Δ k)
        have hHk := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hr_harm k hk) hCH) (vecNorm_nonneg (Δ k))
        have hsmul : vecNorm (η • (H_res k *ᵥ Δ k)) ≤ C_H * (η * (L_0 / a k)) * vecNorm (Δ k) := by
          rw [vecNorm_smul, abs_of_nonneg hη.le]
          exact (mul_le_mul_of_nonneg_left ((hH k hk (Δ k)).trans hHk) hη.le).trans_eq (by ring)
        have hξk := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hr_harm k hk) (mul_nonneg hη.le hCsrc)) he0
        have hxi : vecNorm (ξ k) ≤ M * u :=
          (hξ k hk).trans (hξk.trans_eq (by dsimp [M, u, a]; field_simp [hμ.ne', (ha_pos k).ne']))
        have hdist : (1 + C_H * (η * (L_0 / a k))) * vecNorm (Δ k) =
            vecNorm (Δ k) + C_H * (η * (L_0 / a k)) * vecNorm (Δ k) := by ring
        linarith only [h1, h2, hgn, hsmul, hxi, hdist]
      have hterm1 : (1 + C_H * (η * (L_0 / a k))) * vecNorm (Δ k) ≤
          (a (k + 1)) ^ k_GN * (M * (a k - 1)) := by
        have ha := mul_le_mul_of_nonneg_right hbern (vecNorm_nonneg (Δ k))
        have hb := mul_le_mul_of_nonneg_left hih
          (pow_nonneg (div_nonneg (ha_pos (k + 1)).le (ha_pos k).le) k_GN)
        refine (ha.trans hb).trans_eq ?_
        rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (ha_pos k).ne']
      have hterm2 : M * u ≤ (a (k + 1)) ^ k_GN * (M * (η * μ_act)) := by
        have h1 := mul_le_mul_of_nonneg_left (div_le_self (mul_pos hη hμ).le (ha_ge1 k)) hM_nn
        have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := k_GN) (ha_ge1 (k + 1)))
          (mul_nonneg hM_nn (mul_pos hη hμ).le)
        linarith only [h1, h2]
      have hgoal_eq : (a (k + 1)) ^ k_GN * (M * (a k - 1)) + (a (k + 1)) ^ k_GN * (M * (η * μ_act)) =
          (a (k + 1)) ^ k_GN * (M * (a (k + 1) - 1)) := by rw [ha_succ k]; ring
      linarith only [hone, hterm1, hterm2, hgoal_eq]
  have hfin := (hind τ_hit le_rfl).trans
    (mul_le_mul (pow_le_pow_left₀ (ha_pos τ_hit).le hhit k_GN)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hhit 1) hM_nn)
      (mul_nonneg hM_nn (by linarith only [ha_ge1 τ_hit]))
      (pow_nonneg (div_nonneg hL0_pos.le hε.le) k_GN))
  exact hfin.trans_eq (by dsimp [M]; ring)

/-- **Complete Verified Proof-Term Dependency Closure (`ch15_16_end_to_end_dependency_closure`)**:
Single audited root certificate whose proof-term dependency cone transitively
exercises ALL 5 required Appendix A theorems (A.6(2), A.21(1), A.22(1)(a), A.23(2), A.24(2)),
Ch. 13 (`universal_bregman_simplicity_stopping_dichotomy`), `MultihopMultiClassIgnition`,
`Wall2IntraCellClosure` L2-cell + `readout_alignment_margin_floor_of_loewner_sandwich`,
Ch. 16 Theorem 16.1(2), Design Laws 1–5, and Locks 1–4. -/
theorem ch15_16_end_to_end_dependency_closure (W : OrderKJetMotherWavelet)
    {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {C K : ℕ} (hC : 2 ≤ C) (hK : 1 ≤ K) {D_perp : ℝ} (hD : 0 < D_perp) :
    -- (1) Law 1 witness (`0 < σ_1`, `c_trans = 1/2`)
    (let reg := witnessBalancedRatchetScaleRegime W (Real.sqrt_pos.mpr (by positivity : 0 < 1 + D_perp ^ 2))
     0 < reg.σ_1 ∧ W.L_σ * (4 * reg.σ_hid) = 1 / 2) ∧
    -- (2) Arbitrary `N = K * C`, `D_perp > 0` simultaneous Ch. 15 + Ch. 16 non-vacuity
    (∃ U_μ : Matrix (Fin (K * C)) (Fin (C - 1)) ℝ,
      (1 / ((K * C : ℕ) : ℝ)) • (U_μᵀ * U_μ) = 1 ∧
      (∀ a : Fin (C - 1), ∑ s : Fin (K * C), U_μ s a = 0)) ∧
    -- (3) Lock 2 + Law 2 + Law 5 multi-class outer probability union bound (`1 - δ_init - δ_data`, strict `0 < σ_1`)
    (∀ {X A_cell : Type*} [Fintype X] [Fintype A_cell] [DecidableEq A_cell]
      {k m d r_task C' N_val : ℕ}, 0 < d → 1 ≤ r_task → 1 ≤ N_val →
      ∀ (μ : Fin r_task → Fin d → ℝ) {R_mu σ_1 σ_hid σ_out ρ_out δ_init δ_data R_X_pi : ℝ},
      0 ≤ R_mu → 0 < σ_1 → 0 < σ_hid → 0 < σ_out → 0 < ρ_out → ρ_out ≤ 1 →
      0 < δ_init → 0 < δ_data → δ_init + δ_data < 1 →
      (∀ a : Fin r_task, vecNormSq (μ a) ≤ R_mu ^ 2) →
      m_star k r_task ρ_out δ_init ≤ m →
      ∀ (cellOf : X → A_cell) (π_cls : Fin C' → ℝ) (π_X : Fin C' → X → ℝ) (embed : X → Fin d → ℝ),
      (∀ c : Fin C', 0 ≤ π_cls c) →
      (∀ c : Fin C', ∀ x : X, 0 ≤ π_X c x) → (∀ c : Fin C', ∑ x : X, π_X c x = 1) →
      (∀ c : Fin C', ∀ a : A_cell, 0 < pushCellDist cellOf (π_X c) a) →
      (∑ c : Fin C', 2 * ∑ a : A_cell, Real.exp (-((N_val : ℝ) * pushCellDist cellOf (π_X c) a) / 12)) ≤
        (5 / 6 : ℝ) * δ_data →
      (∑ c : Fin C', π_cls c * (∑ x : X, π_X c x * vecNormSq (embed x))) ≤ R_X_pi ^ 2 →
      1 - δ_init - δ_data ≤
        ∑ p ∈ Finset.univ.filter (fun p : BareRandomEnsemble k m d r_task × (Fin C' → Fin N_val → X) =>
          multihopMultiClassGoodEvent μ R_mu σ_1 σ_hid σ_out ρ_out p.1 ∧
          (∀ c : Fin C', InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ p.2 c))) ∧
          (∑ c : Fin C', π_cls c * ((1 / (N_val : ℝ)) * ∑ s : Fin N_val, vecNormSq (embed (p.2 c s))) ≤
            (6 / δ_data) * R_X_pi ^ 2)),
        (1 / (Fintype.card (BareRandomEnsemble k m d r_task) : ℝ)) * prodClassWeight π_X p.2) ∧
    -- (4) Flagship Ch. 15–16 deterministic core (exposing Law 1, Law 4, Wall-2 all-class
    --     population & test unseen-risk ceilings, and ALL 5 Appendix A + Ch. 13 nullspace-invariance closure clauses!)
    (∀ {X_val A_cell : Type*} [Fintype X_val] [Fintype A_cell] [DecidableEq A_cell]
      (reg : BalancedRatchetScaleRegime W) {m : ℕ → ℕ} {L N C' r_task N_val N' : ℕ},
      1 ≤ L → 2 ≤ N → 2 ≤ C' → 0 < r_task → 0 < N_val → 0 < N' →
      ∀ (X_tr : Fin N → Fin (m 0) → ℝ) (y_tr : Fin N → Fin C')
      (U : Matrix (Fin N) (Fin r_task) ℝ) (A_0 : MultiStageOps m)
      (b_lay : ∀ ℓ : ℕ, Fin (m (ℓ + 1)) → ℝ) (W_out_0 : Matrix (Fin (m L)) (Fin C') ℝ)
      (g_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C') ℝ → MultiStageOps m)
      (φ_ig : MultiStageOps m → ℝ)
      {π_min lam_tr δ_ig C_ig B_p1 B_out1 G_p1_hid G_p1_out c_macro L_T1_cap
       μ_act δ_0 Λ_0 B_H2 L_H B_hid2 G_hid_cap c_U θ_leak ε_goal : ℝ}
      {G_0 : ℕ → ℝ} {G_out0 : ℝ},
      0 < π_min → 0 < lam_tr →
      (∀ c : Fin C', π_min * (N : ℝ) ≤ (valleyCard y_tr c : ℝ)) →
      (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X_tr s) ≤ reg.R_X ^ 2 →
      Uᵀ * U = 1 → 0 < δ_ig → 0 ≤ B_p1 → 0 ≤ B_out1 → 0 ≤ G_p1_hid → 0 ≤ G_p1_out → 0 < c_macro →
      0 < μ_act → 0 ≤ δ_0 → 0 ≤ Λ_0 → 0 ≤ B_H2 → B_H2 ≤ (1 / 4 : ℝ) * Real.sqrt μ_act →
      0 < c_U → 0 ≤ θ_leak → θ_leak < 1 → 0 < ε_goal → ε_goal / π_min ≤ 1 / 2 →
      0 ≤ G_hid_cap → 0 ≤ L_H → 0 ≤ B_hid2 → L_H * B_hid2 ≤ B_H2 → B_hid2 ≤ (1 / 2 : ℝ) * c_macro →
      (∀ ℓ, ℓ < L → 0 ≤ G_0 ℓ) → 0 ≤ G_out0 →
      (∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (A_0 ℓ *ᵥ u) ≤ G_0 ℓ * vecNorm u) →
      (∀ u : Fin (m L) → ℝ, vecNorm (W_out_0ᵀ *ᵥ u) ≤ G_out0 * vecNorm u) →
      ((Nat.ceil ((C_ig - φ_ig A_0) / δ_ig) + 1 : ℕ) : ℝ) * G_p1_hid ≤ B_p1 →
      ((Nat.ceil ((C_ig - φ_ig A_0) / δ_ig) + 1 : ℕ) : ℝ) * G_p1_out ≤ B_out1 →
      (let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
        fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
       ∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C') ℝ,
         multiStageFrobDist L A A_0 ≤ B_p1 → Real.sqrt (frobSq (W_m - W_out_0)) ≤ B_out1 →
         let R_raw : Matrix (Fin N) (Fin C') ℝ :=
           Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw A * W_m) i' c')) y_tr i c
         let A_next : MultiStageOps m := fun ℓ => A ℓ - reg.η_hid • g_hid A W_m ℓ
         let W_next : Matrix (Fin (m L)) (Fin C') ℝ := W_m - reg.η_out • ((H_raw A)ᵀ * R_raw)
         (φ_ig A < C_ig → C_ig ≤ φ_ig A_next ∨ δ_ig ≤ φ_ig A_next - φ_ig A) ∧
         (C_ig ≤ φ_ig A → C_ig ≤ φ_ig A_next) ∧
         multiStageFrobDist L A_next A ≤ G_p1_hid ∧
         Real.sqrt (frobSq (W_next - W_m)) ≤ G_p1_out) →
      (let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
        fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
       ∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C') ℝ,
         multiStageFrobDist L A A_0 ≤ B_p1 → Real.sqrt (frobSq (W_m - W_out_0)) ≤ B_out1 → C_ig ≤ φ_ig A →
         c_macro ≤ multiStageFrobDist L A A_0 ∧
         empiricalCELoss (fun i c => (H_raw A * W_m) i c) y_tr ≤ L_T1_cap ∧
         (∀ v : Fin r_task → ℝ,
           μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw A))ᵀ *ᵥ v) ⬝ᵥ
             ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw A))ᵀ *ᵥ v)) ∧
         (∀ Z : Matrix (Fin N) (Fin C') ℝ,
           frobSq ((((1 / Real.sqrt (N : ℝ)) • H_raw A) -
             U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw A)))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z) ∧
         (∀ G : Matrix (Fin (m L)) (Fin C') ℝ,
           frobSq (((1 / Real.sqrt (N : ℝ)) • H_raw A) * G) ≤ Λ_0 ^ 2 * frobSq G)) →
      (δ_0 + B_H2) ^ 2 * 2 ≤ θ_leak ^ 2 * (((9 / 16 : ℝ) * μ_act) * c_U) →
      (let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
        fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
       ∀ A₁ A₂ : MultiStageOps m,
         multiStageFrobDist L A₁ A_0 ≤ B_p1 + B_hid2 → multiStageFrobDist L A₂ A_0 ≤ B_p1 + B_hid2 →
         Real.sqrt (frobSq ((1 / Real.sqrt (N : ℝ)) • (H_raw A₁ - H_raw A₂))) ≤
           L_H * multiStageFrobDist L A₁ A₂) →
      (let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
       let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
       ∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C') ℝ,
         multiStageFrobDist L A A_0 ≤ B_p1 + B_hid2 →
         Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap →
         C_ig ≤ φ_ig A →
         ∑ ℓ ∈ Finset.range L, Real.sqrt (frobSq (g_hid A W_m ℓ)) ≤ G_hid_cap ∧
         C_ig ≤ φ_ig (fun ℓ => A ℓ - reg.η_hid • g_hid A W_m ℓ)) →
      (let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
        fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
       let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
       let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
       ∀ A : MultiStageOps m, ∀ W_m : Matrix (Fin (m L)) (Fin C') ℝ,
         multiStageFrobDist L A A_0 ≤ B_p1 + B_hid2 →
         Real.sqrt (frobSq W_m) ≤ Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap →
         ε_goal < empiricalCELoss (fun i c => (H_raw A * W_m) i c) y_tr →
         c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
           Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw A * W_m) i' c')) y_tr i c)) →
      reg.η_out * 2 * (Λ_0 + B_H2) ^ 2 ≤ 1 / 2 →
      reg.η_out * (Λ_0 + B_H2) * Real.sqrt 2 ≤ 1 →
      (let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
       (4 * L_T1_cap / c_act + 1) * (reg.η_hid * G_hid_cap) ≤ reg.η_out * B_hid2) →
      (let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
       let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
       Real.sqrt 2 * (L_H * (Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap + 1) * G_hid_cap) * reg.η_hid ≤
         (reg.η_out / 8) * c_act) →
      (let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
       let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
       2 * (L_H * (Real.sqrt (frobSq W_out_0) + B_out1 + B_out2_cap + 1) * G_hid_cap) ^ 2 * reg.η_hid ^ 2 ≤
         (reg.η_out / 8) * c_act) →
      ∀ (cellOf : X_val → A_cell) (π_cls : Fin C' → ℝ) (π_X : Fin C' → X_val → ℝ)
        (feat : X_val → Fin (m 0) → ℝ) (ω_val : Fin C' → Fin N_val → X_val) (x_rep : A_cell → X_val),
      (∀ c : Fin C', 0 ≤ π_cls c) →
      (∀ c : Fin C', ∀ x : X_val, 0 ≤ π_X c x) →
      (∀ c : Fin C', ∑ x : X_val, π_X c x = 1) →
      (∀ c : Fin C', ∀ a : A_cell, 0 < pushCellDist cellOf (π_X c) a) →
      ∀ (K_ker : Fin C' → A_cell → A_cell → ℝ)
        {κ_pop K_max lam_pop δ_cell_sq δ_cell_emp_sq : Fin C' → ℝ} {γ_test Δ_cell : ℝ},
      (∀ c : Fin C', ∀ a b : A_cell, 0 ≤ K_ker c a b) →
      (∀ c : Fin C', 0 ≤ K_max c) → (∀ c : Fin C', ∀ a b : A_cell, K_ker c a b ≤ K_max c) →
      (∀ c : Fin C', 0 < κ_pop c) → (∀ c : Fin C', 0 < lam_pop c) →
      (∀ c : Fin C', 0 ≤ δ_cell_emp_sq c) → 0 < Δ_cell →
      (∀ c : Fin C', ∑ x : X_val, π_X c x * vecNormSq (feat x - feat (x_rep (cellOf x))) ≤ δ_cell_sq c) →
      (∀ c : Fin C', (1 / (N_val : ℝ)) * ∑ s : Fin N_val,
        vecNormSq (feat (ω_val c s) - feat (x_rep (cellOf (ω_val c s)))) ≤ δ_cell_emp_sq c) →
      (∀ c : Fin C', InGoodCellCoverage (pushCellDist cellOf (π_X c)) (empMeasure (cellOf ∘ ω_val c))) →
      (∀ c : Fin C', ∀ b : A_cell, κ_pop c ≤ ∑ a : A_cell, pushCellDist cellOf (π_X c) a * K_ker c a b) →
      (∀ c : Fin C', ∀ g : A_cell → Fin C' → ℝ,
        let g_mean_π : Fin C' → ℝ := fun c' => ∑ a : A_cell, pushCellDist cellOf (π_X c) a * g a c'
        lam_pop c * (∑ a : A_cell, pushCellDist cellOf (π_X c) a * vecSq (fun c' => g a c' - g_mean_π c')) ≤
          kernelSelfDirichlet (K_ker c) (pushCellDist cellOf (π_X c)) g) →
      (∀ (c : Fin C') (A : MultiStageOps m) (W_m : Matrix (Fin (m L)) (Fin C') ℝ) (c' : Fin C'),
        (1 / (N_val : ℝ)) * ∑ s : Fin N_val,
          stageNetworkEval W L A b_lay W_mᵀ 0 (feat (ω_val c s)) c' =
        valleyAvg y_tr (fun s => stageNetworkEval W L A b_lay W_mᵀ 0 (X_tr s) c') c) →
      (let c_act := (1 - θ_leak) ^ 2 * ((9 / 16 : ℝ) * μ_act) * c_U
       let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
       let B_disp := max (B_p1 + B_hid2) (B_out1 + B_out2_cap)
       let L_eff := (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_0 ℓ + B_disp))
       ∀ c : Fin C', γ_test + Δ_cell < Real.log (π_min / (2 * ε_goal)) -
         Real.sqrt 2 * L_eff * Real.sqrt (δ_cell_emp_sq c)) →
      let H_raw : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
        fun A => Matrix.of fun s j => stageHiddenEval W A b_lay (X_tr s) L j
      let H_emp : MultiStageOps m → Matrix (Fin N) (Fin (m L)) ℝ :=
        fun A => (1 / Real.sqrt (N : ℝ)) • H_raw A
      let μ_eff := (9 / 16 : ℝ) * μ_act
      let c_act := (1 - θ_leak) ^ 2 * μ_eff * c_U
      let T_1 := Nat.ceil ((C_ig - φ_ig A_0) / δ_ig) + 1
      let T_max2 := Nat.ceil (4 * L_T1_cap / (reg.η_out * c_act)) + 1
      let B_out2_cap := Real.sqrt ((4 * L_T1_cap / c_act + 1) * (4 * L_T1_cap))
      let B_disp := max (B_p1 + B_hid2) (B_out1 + B_out2_cap)
      let L_eff := (G_out0 + B_disp) * ∏ ℓ ∈ Finset.range L, (W.L_σ * (G_0 ℓ + B_disp))
      let step_hid : MultiStageOps m → Matrix (Fin (m L)) (Fin C') ℝ → MultiStageOps m :=
        fun A W_m ℓ => A ℓ - reg.η_hid • g_hid A W_m ℓ
      let step : MultiStageOps m × Matrix (Fin (m L)) (Fin C') ℝ →
          MultiStageOps m × Matrix (Fin (m L)) (Fin C') ℝ := fun p =>
        let R_raw : Matrix (Fin N) (Fin C') ℝ :=
          Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw p.1 * p.2) i' c')) y_tr i c
        (step_hid p.1 p.2, p.2 - reg.η_out • ((H_raw p.1)ᵀ * R_raw))
      let traj : ℕ → MultiStageOps m × Matrix (Fin (m L)) (Fin C') ℝ :=
        fun t => Nat.rec (A_0, W_out_0) (fun _ p => step p) t
      let loss_t : ℕ → ℝ := fun t => empiricalCELoss (fun i c => (H_raw (traj t).1 * (traj t).2) i c) y_tr
      let g_out : ℕ → Matrix (Fin (m L)) (Fin C') ℝ := fun t =>
        (H_raw (traj t).1)ᵀ *
          Matrix.of fun i c => baseResidual (logitProb (fun i' c' => (H_raw (traj t).1 * (traj t).2) i' c')) y_tr i c
      -- Law 1 active-window RMS enclosure & Law 4 conservation
      (reg.σ_1 * Real.sqrt ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X_tr s)) ≤
          (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)) / 2 ∧
        W.L_σ * (4 * reg.σ_hid) ≤ 1 / 2) ∧
      (∀ t : ℕ, (traj t).2 *ᵥ (fun _ : Fin C' => (1 : ℝ)) = W_out_0 *ᵥ (fun _ : Fin C' => (1 : ℝ))) ∧
      -- Arrival, Wall-2 all-class unseen risk ceiling, and trajectory wiring (5a)-(5e) clauses
      ∃ τ_star : ℕ, T_1 ≤ τ_star ∧ τ_star ≤ T_1 + T_max2 ∧
        let A_st := (traj τ_star).1
        let W_st := (traj τ_star).2
        let f_st : X_val → Fin C' → ℝ := fun x => stageNetworkEval W L A_st b_lay W_stᵀ 0 (feat x)
        let f_bar_cell : A_cell → Fin C' → ℝ := fun a => f_st (x_rep a)
        let f_bar_tr : Fin C' → Fin C' → ℝ := fun c c' =>
          valleyAvg y_tr (fun s => stageNetworkEval W L A_st b_lay W_stᵀ 0 (X_tr s) c') c
        let γ_eff : Fin C' → ℝ := fun c =>
          Real.log (π_min / (2 * ε_goal)) - Real.sqrt 2 * L_eff * Real.sqrt (δ_cell_emp_sq c)
        let R_lip : Fin C' → ℝ := fun c =>
          (8 / (κ_pop c * (γ_eff c - Δ_cell - γ_test) ^ 2)) *
            ((4 + 6 * K_max c / lam_pop c) * kernelSelfDirichlet (K_ker c) (empMeasure (cellOf ∘ ω_val c)) f_bar_cell) +
          (2 / Δ_cell ^ 2) * (L_eff ^ 2 * δ_cell_sq c)
        loss_t τ_star ≤ ε_goal ∧
        (∑ s ∈ Finset.range (τ_star - T_1), reg.η_out * frobSq (g_out (T_1 + s)) ≤ 4 * loss_t T_1) ∧
        (1 / 2 : ℝ) * c_macro ≤ multiStageFrobDist L A_st A_0 ∧
        A_st ≠ A_0 ∧
        (∀ c : Fin C', HasClassMargin (f_bar_tr c) c (Real.log (π_min / (2 * ε_goal)))) ∧
        (∀ c : Fin C',
          ∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test ≤ R_lip c ∧
          ∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' *
            (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test) ≤ R_lip c) ∧
        (∑ c : Fin C', π_cls c * (∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test) ≤
          ∑ c : Fin C', π_cls c * R_lip c) ∧
        (∑ c : Fin C', π_cls c * (∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' *
            (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test)) ≤
          ∑ c : Fin C', π_cls c * R_lip c) ∧
        -- Wall 2 Stage 2b (`ratchet_flow_spatial_filtering_anisotropic_enclosure_l2_cell` +
        -- `readout_alignment_margin_floor_of_loewner_sandwich`)
        (∀ (c : Fin C')
          (W_0 Δ_res : ∀ ℓ : Fin L, Matrix (Fin (m (ℓ.val + 1))) (Fin (m ℓ.val)) ℝ)
          (U_coh : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin r_task) ℝ)
          (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ)
          (B_C : Matrix (Fin C') (Fin r_task) ℝ) (V_out H_coh : Matrix (Fin (m L)) (Fin r_task) ℝ)
          {σ_hid_sp B_res B_coh : ℕ → ℝ}
          {δ_perp_sq ρ_align_VH κ_V κ_H μ_V Λ_V μ_H Λ_H c_B c_marg θ_split : ℝ},
          (∀ x : X_val, stageHiddenEval W A_st b_lay (feat x) L =
            spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_lay (feat x) L) →
          (∀ ℓ, ℓ < L → 0 ≤ σ_hid_sp ℓ) → (∀ ℓ, ℓ < L → 0 ≤ B_res ℓ) → (∀ ℓ, ℓ < L → 0 ≤ B_coh ℓ) →
          (Q 0)ᵀ * Q 0 = 1 →
          (∀ ℓ : Fin L, ∀ u : Fin (m ℓ.val) → ℝ, vecNorm (W_0 ℓ *ᵥ u) ≤ 4 * σ_hid_sp ℓ.val * vecNorm u) →
          (∀ ℓ : Fin L, frobSq (Δ_res ℓ) ≤ (B_res ℓ.val) ^ 2) →
          (∀ ℓ, ℓ < L → ∀ v : Fin r_task → ℝ, vecNorm (U_coh ℓ *ᵥ v) ≤ B_coh ℓ * vecNorm v) →
          (∑ x : X_val, π_X c x * vecNormSq ((feat x - feat (x_rep (cellOf x))) -
            (Q 0) *ᵥ ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x))))) ≤ δ_perp_sq) →
          W_stᵀ = B_C * V_outᵀ →
          0 < frobSq B_C →
          0 < ρ_align_VH → 1 ≤ κ_V → 1 ≤ κ_H → 0 < c_B → 0 < c_marg →
          0 < μ_V → Λ_V ≤ κ_V * μ_V →
          (∀ u : Fin r_task → ℝ, μ_V * (u ⬝ᵥ u) ≤ quadForm (gram V_out) u) →
          (∀ u : Fin r_task → ℝ, quadForm (gram V_out) u ≤ Λ_V * (u ⬝ᵥ u)) →
          0 < μ_H → Λ_H ≤ κ_H * μ_H →
          (∀ u : Fin r_task → ℝ, μ_H * (u ⬝ᵥ u) ≤ quadForm (gram H_coh) u) →
          (∀ u : Fin r_task → ℝ, quadForm (gram H_coh) u ≤ Λ_H * (u ⬝ᵥ u)) →
          ρ_align_VH ≤ (pairing V_out H_coh).det ^ 2 / ((gram V_out).det * (gram H_coh).det) →
          (∀ u : Fin r_task → ℝ, c_B * frobSq B_C * (u ⬝ᵥ u) ≤ quadForm (gram B_C) u) →
          c_marg * frobSq (W_stᵀ * H_coh) ≤ (γ_eff c - γ_test) ^ 2 →
          0 < θ_split → θ_split < 1 →
          let c_trans : ℕ → ℝ := fun ℓ => W.L_σ * (4 * σ_hid_sp ℓ + B_res ℓ)
          let eval := spatialChainEval W (padFinMat W_0) (padFinMat Δ_res) U_coh Q b_lay
          let h_bar : A_cell → Fin (m L) → ℝ := fun a => eval (feat (x_rep a)) L
          let Δ_par_x : X_val → ℝ := fun x =>
            (∏ ℓ ∈ Finset.range L, c_trans ℓ) * vecNorm ((Q 0)ᵀ *ᵥ (feat x - feat (x_rep (cellOf x)))) +
            ∑ ℓ ∈ Finset.range L, (∏ j ∈ Finset.Ico (ℓ + 1) L, c_trans j) * (W.L_σ * B_coh ℓ) *
              vecNorm ((Q ℓ)ᵀ *ᵥ (eval (feat x) ℓ - eval (feat (x_rep (cellOf x))) ℓ))
          let E_bound : ℝ := 2 * (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * δ_perp_sq +
            2 * ∑ x : X_val, π_X c x * (Δ_par_x x) ^ 2
          let G_coh := frobSq H_coh
          let ρ_align := c_marg * c_B * ρ_align_VH / min κ_V κ_H
          let R_aniso := (8 / (κ_pop c * (1 - θ_split) ^ 2 * ρ_align)) *
              ((4 + 6 * K_max c / lam_pop c) *
                (kernelSelfDirichlet (K_ker c) (empMeasure (cellOf ∘ ω_val c)) h_bar / G_coh)) +
            (2 / (θ_split ^ 2 * ρ_align)) * (E_bound / G_coh)
          ∑ x : X_val, π_X c x * marginErrInd (f_st x) c γ_test ≤ R_aniso ∧
          ∑ ω' : Fin N' → X_val, prodWeight (π_X c) ω' *
            (∑ x' : X_val, empMeasure ω' x' * marginErrInd (f_st x') c γ_test) ≤ R_aniso ∧
          (∀ c_0 : ℝ, 0 ≤ c_0 → (∀ ℓ, ℓ < L → c_trans ℓ ≤ c_0) →
            (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) ≤ c_0 ^ (2 * L))) ∧
        -- Clause (5a): Lemma A.6(2)
        (∀ t : ℕ, T_1 ≤ t → t < τ_star →
          c_act ≤ frobSq (g_out t) ∧
          empiricalCELoss (fun i c => (H_raw (traj t).1 * ((traj t).2 - reg.η_out • g_out t)) i c) y_tr ≤
            loss_t t - (reg.η_out / 2) * c_act ∧
          (m L < N → (H_emp (traj t).1 * (H_emp (traj t).1)ᵀ).det = 0 ∧
            ∃ w : Fin N → ℝ, w ≠ 0 ∧ (H_emp (traj t).1 * (H_emp (traj t).1)ᵀ) *ᵥ w = 0)) ∧
        -- Clause (5b): Lemma A.22(1)(a)
        (∀ (B : ℕ), 1 ≤ B → B < N → ∀ {E_dir_tr : ℝ},
          let g_tr : Fin N → Fin C' → ℝ := fun s c => stageNetworkEval W L A_st b_lay W_stᵀ 0 (X_tr s) c
          let gIntra_tr : Fin N → Fin C' → ℝ := fun s c => g_tr s c - valleyAvg y_tr (fun s' => g_tr s' c) (y_tr s)
          let F_B := (Finset.univ : Finset (Fin N)).powersetCard B
          lam_tr * ((1 / (N : ℝ)) * ∑ s : Fin N, ∑ c : Fin C', (gIntra_tr s c) ^ 2) ≤ E_dir_tr →
          (∀ c : Fin C', (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B, ((1 / (B : ℝ)) * ∑ s ∈ S, g_tr s c) =
            (1 / (N : ℝ)) * ∑ s : Fin N, g_tr s c) ∧
          (1 / (F_B.card : ℝ)) * ∑ S ∈ F_B, ∑ c : Fin C', ((1 / (B : ℝ)) * ∑ s ∈ S, gIntra_tr s c) ^ 2 ≤
            (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) * (E_dir_tr / lam_tr)) ∧
        -- Clause (5c): Ch. 13 (arrival + nullspace simplicity invariance) + Lemma A.21(1)
        (∀ {c_sub : ℝ} (T_ro T_a21 : ℕ), 0 < Λ_0 → 0 < c_sub →
          δ_0 ^ 2 * 2 ≤ θ_leak ^ 2 * (μ_act * c_U) →
          δ_0 ^ 2 ≤ θ_leak ^ 2 * (μ_act * c_sub) →
          reg.η_out * (2 * Λ_0 ^ 2) ≤ 1 → reg.η_out * Λ_0 ^ 2 ≤ 1 / 8 →
          (∀ W_m : Matrix (Fin (m L)) (Fin C') ℝ,
            ε_goal < empiricalCELoss (fun i c => (H_raw (traj T_1).1 * W_m) i c) y_tr →
            c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
              Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw (traj T_1).1 * W_m) i' c')) y_tr i c) ∧
            c_sub * frobSq (Matrix.of fun i c =>
              Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw (traj T_1).1 * W_m) i' c')) y_tr i c) ≤
              frobSq (Uᵀ * Matrix.of fun i c =>
                Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw (traj T_1).1 * W_m) i' c')) y_tr i c)) →
          let step_ro : Matrix (Fin (m L)) (Fin C') ℝ → Matrix (Fin (m L)) (Fin C') ℝ := fun W_m =>
            W_m - reg.η_out • ((H_raw (traj T_1).1)ᵀ * Matrix.of fun i c =>
              baseResidual (logitProb (fun i' c' => (H_raw (traj T_1).1 * W_m) i' c')) y_tr i c)
          let W_ro : ℕ → Matrix (Fin (m L)) (Fin C') ℝ := fun s => Nat.rec (traj T_1).2 (fun _ W_m => step_ro W_m) s
          (loss_t T_1 - ε_goal ≤ (T_ro : ℝ) * ((reg.η_out / 8) * ((1 - θ_leak) ^ 2 * μ_act * c_U)) →
            ∃ s ≤ T_ro, empiricalCELoss (fun i c => (H_raw (traj T_1).1 * W_ro s) i c) y_tr ≤ ε_goal) ∧
          (∀ (V : Matrix (Fin (m L)) (Fin C') ℝ) (s : ℕ), s < T_ro →
            ε_goal < empiricalCELoss (fun i c => (H_raw (traj T_1).1 * W_ro s) i c) y_tr →
            H_raw (traj T_1).1 * V = 0 → frobInner V (W_ro (s + 1)) = frobInner V (W_ro s)) ∧
          (loss_t T_1 - ε_goal < (T_a21 : ℝ) *
              (((reg.η_out * ((1 - θ_leak) ^ 2 * μ_act * c_sub * (N : ℝ)) * (C' : ℝ)) /
                (2 * (N : ℝ) ^ 2 * ((C' : ℝ) - 1))) * (1 - Real.exp (-ε_goal)) ^ 2) →
            ∃ s ≤ T_a21, empiricalCELoss (fun i c => (H_raw (traj T_1).1 * W_ro s) i c) y_tr ≤ ε_goal)) ∧
        -- Clause (5d): UNCONDITIONAL Lemma A.23(2) on `traj`
        (let w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
         let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
         0 < w_min ∧ 0 < r_act ∧
         (∃ r_shift ≤ W.k_star - 2,
           let z_c := z_star + ((r_shift : ℝ) + 1) * W.h
           ∀ z : ℝ, |z - z_c| ≤ r_act → w_min ≤ symSecant W.σ W.h z) ∧
         (∀ t, T_1 ≤ t → t ≤ τ_star →
           let G_t := (Uᵀ * H_emp (traj t).1)ᵀ
           InBilateralLoewnerCone G_t G_t 1 (μ_eff ^ r_task) (μ_eff ^ r_task) ∧
           μ_eff ^ r_task * μ_eff ^ r_task ≤ (pairing G_t G_t).det ^ 2) ∧
         (∀ t, T_1 ≤ t → t < τ_star →
           loss_t (t + 1) ≤ loss_t t - ((reg.η_out / 4) * c_act) * (1 - Real.exp (-loss_t t)) ^ 2 ∧
           ((∃ s ≤ t - T_1 + 1, loss_t (T_1 + s) ≤ ε_goal) ∨
             ((∀ s ≤ t - T_1 + 1, ε_goal < loss_t (T_1 + s)) ∧
               ((reg.η_out / 4) * c_act) * (1 - Real.exp (-ε_goal)) ^ 2 < loss_t t - ε_goal))) ∧
         (loss_t T_1 - ε_goal ≤
             ratchetDropSum (τ_star - T_1) ((reg.η_out / 4) * c_act) 0 ε_goal →
           ∃ s ≤ τ_star - T_1, loss_t (T_1 + s) ≤ ε_goal)) ∧
        -- Clause (5e): Lemma A.24(2)
        (∀ (H_res : ℕ → Matrix (Fin (m L)) (Fin (m L)) ℝ)
          (Δ ξ : ℕ → (Fin (m L) → ℝ)) {C_H C_src e_0 : ℝ},
          reg.η_out * μ_eff ≤ 1 → 0 ≤ C_H → 0 ≤ C_src → 0 ≤ e_0 →
          ε_goal ≤ loss_t T_1 → Δ 0 = 0 →
          (∀ s < τ_star - T_1, loss_t (T_1 + s) ≤ loss_t T_1 / (1 + reg.η_out * μ_eff * (s : ℝ))) →
          1 + reg.η_out * μ_eff * ((τ_star - T_1 : ℕ) : ℝ) ≤ loss_t T_1 / ε_goal →
          (∀ s < τ_star - T_1, ∀ w : Fin N → ℝ,
            vecNormSq ((H_emp (traj (T_1 + s)).1)ᵀ *ᵥ w) ≤ (Λ_0 + B_H2) ^ 2 * vecNormSq w) →
          (∀ s < τ_star - T_1, ∀ v : Fin (m L) → ℝ,
            vecNorm (H_res s *ᵥ v) ≤ C_H * loss_t (T_1 + s) * vecNorm v) →
          (∀ s < τ_star - T_1, vecNorm (ξ s) ≤ reg.η_out * C_src * loss_t (T_1 + s) * e_0) →
          (∀ s < τ_star - T_1,
            Δ (s + 1) = (Δ s - reg.η_out • (((H_emp (traj (T_1 + s)).1)ᵀ * H_emp (traj (T_1 + s)).1) *ᵥ Δ s)) +
              reg.η_out • (H_res s *ᵥ Δ s) + ξ s) →
          let k_GN : ℕ := Nat.ceil (C_H * loss_t T_1 / μ_eff)
          vecNorm (Δ (τ_star - T_1)) ≤
            ((loss_t T_1 / ε_goal) ^ k_GN) *
              ((C_src * loss_t T_1 / μ_eff) * (loss_t T_1 / ε_goal - 1) * e_0))) ∧
    -- (5) Design Law 5 Unified Multi-Class Outer Probabilistic Unseen-Risk Enclosure (`1 - δ_init - δ_data`)
    OuterProbEnclProp W := by
  have hLaw1 := witnessBalancedRatchetScaleRegime_spec W (Real.sqrt_pos.mpr (by positivity : 0 < 1 + D_perp ^ 2))
  have hWit := general_nc_arbitrary_diameter_witness W hC hK hD
  obtain ⟨U_μ, hUμ1, hUμ2, _⟩ := hWit.2.2.2.2.1
  refine ⟨⟨hLaw1.1, hLaw1.2.2.2.1⟩, ⟨U_μ, hUμ1, hUμ2⟩, ?_, ?_, ?_⟩
  · intro X A_cell _ _ _ k m d r_task C' N_val hd hr hNv μ R_mu σ_1 σ_hid σ_out ρ_out δ_init δ_data R_X_pi
      hR_mu hσ_1 hσ_hid hσ_out hρ0 hρ1 hδi hδd hδsum hμ hm_star cellOf π_cls π_X embed
      hπcls_nn hπX_nn hπX_sum hπ_cell_pos hChernoff hMom2
    exact (outer_product_probability_union_bound hd hr hNv μ hR_mu hσ_1 hσ_hid hσ_out hρ0 hρ1
      hδi hδd hδsum hμ hm_star cellOf π_cls π_X embed hπcls_nn hπX_nn hπX_sum hπ_cell_pos
      hChernoff hMom2).2.2.2.2.2
  · intro X_val A_cell _ _ _ reg m L N C' r_task N_val N' hL hN hC' hr_pos hNv hN' X_tr y_tr U A_0 b_lay W_out_0
      g_hid φ_ig π_min lam_tr δ_ig C_ig B_p1 B_out1 G_p1_hid G_p1_out c_macro L_T1_cap
      μ_act δ_0 Λ_0 B_H2 L_H B_hid2 G_hid_cap c_U θ_leak ε_goal G_0 G_out0
      hπ hlam_tr hNc hX_mom2 hU hδig hBp1 hBout1 hGp1h hGp1o hcmacro
      hμ hδ0 hΛ0 hBH2 hBH2_act hcU hθ0 hθ1 hε_goal hεπ hGhid_nn hLH_nn hBhid2_nn hBH2_hid hBhid2_nonlazy
      hG0 hGout0 hA0_op hWout0_op hT1_hid hT1_out hPhase1_ball hIgnite_P1 hLeakCap hLip_H
      hStep_hid_P2 hSub_floor_P2 hη_out_curv hη_out_W hη_hid_drift hη_hid_lin hη_hid_quad
      cellOf π_cls π_X feat ω_val x_rep hπcls_nn hπX_nn hπX_sum hπ_cell_pos K_ker
      κ_pop K_max lam_pop δ_cell_sq δ_cell_emp_sq γ_test Δ_cell
      hK_nn hKmax_nn hK_max hκ hlam_pop hδ_emp_nn hΔ hrep_l2 hrep_emp_l2 hgood hcov_pop
      hPoinc_pop hValSamples hγ_gap
      H_raw H_emp μ_eff c_act T_1 T_max2 B_out2_cap B_disp L_eff step_hid step traj loss_t g_out
    have hCore := end_to_end_general_nc_ratchet_enclosure_corollary W hz_star reg hL hN hC' hr_pos hNv hN'
      X_tr y_tr U A_0 b_lay W_out_0 g_hid φ_ig hπ hlam_tr hNc hX_mom2 hU hδig hBp1 hBout1 hGp1h hGp1o
      hcmacro hμ hδ0 hΛ0 hBH2 hBH2_act hcU hθ0 hθ1 hε_goal hεπ hGhid_nn hLH_nn hBhid2_nn hBH2_hid
      hBhid2_nonlazy hG0 hGout0 hA0_op hWout0_op hT1_hid hT1_out hPhase1_ball hIgnite_P1 hLeakCap
      hLip_H hStep_hid_P2 hSub_floor_P2 hη_out_curv hη_out_W hη_hid_drift hη_hid_lin hη_hid_quad
      cellOf π_cls π_X feat ω_val x_rep hπcls_nn hπX_nn hπX_sum hπ_cell_pos K_ker
      hK_nn hKmax_nn hK_max hκ hlam_pop hδ_emp_nn hΔ hrep_l2 hrep_emp_l2 hgood hcov_pop
      hPoinc_pop hValSamples hγ_gap
    obtain ⟨τ_star, hT1_le_τ, hτ_le_max, hrest⟩ := hCore.2.2
    refine ⟨hCore.1, hCore.2.1, τ_star, hT1_le_τ, hτ_le_max, ?_⟩
    intro A_st W_st f_st f_bar_cell f_bar_tr γ_eff R_lip
    rcases hrest with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h5a, h5b, h5c, h5d, _⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h5a, h5b, h5c, h5d, ?_⟩
    intro H_res Δ ξ C_H C_src e_0 _ hCH hCsrc he0 hεL hΔ0 hr_harm hhit hJ_op hH_b hξ_b hrec
    exact ce_bernoulli_goal_perturbation_closure
      (fun s => H_emp (traj (T_1 + s)).1) H_res Δ ξ
      (fun _ => (Λ_0 + B_H2) ^ 2) (fun s => loss_t (T_1 + s)) (τ_star - T_1)
      reg.hηout_pos (mul_pos (by norm_num) hμ) hCH hCsrc he0 hε_goal hεL hΔ0
      (fun _ _ => sq_nonneg _) hr_harm hhit hJ_op
      (fun _ _ => by linarith only [hη_out_curv]) hH_b hξ_b hrec
  · exact outer_prob_enclosure_entry W hz_star


end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
