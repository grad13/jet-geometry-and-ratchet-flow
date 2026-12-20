module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.CompositionalL1MarginTransfer

/-!
# StructuralGenerality.Core: Net-Free Population Valley Test Risk
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
open Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! ## Section 4 — Net-Free Population `0–1` & Margin Test Risk via Data-Laplacian Dispersion -/
/-- Population `γ`-margin test risk `𝔼_{ξ ~ P_test}[1{margin(logits ξ, label ξ) ≤ γ}]`. -/
def popMarginRisk {Ξ C : Type*} [Fintype Ξ] (P_test : Ξ → ℝ) (logits : Ξ → C → ℝ)
    (label : Ξ → C) (γ : ℝ) : ℝ :=
  ∑ ξ : Ξ, P_test ξ * marginErrInd (logits ξ) (label ξ) γ
/-- True population `0–1` classification test error (`γ = 0`). -/
abbrev popZeroOneRisk {Ξ C : Type*} [Fintype Ξ] (P_test : Ξ → ℝ) (logits : Ξ → C → ℝ)
    (label : Ξ → C) : ℝ :=
  popMarginRisk P_test logits label 0
/-- limit-purged discrete Chebyshev / second-moment tail bound `ℙ(|D| ≥ τ) ≤ M₂ / τ²`. -/
lemma discrete_second_moment_markov_tail {Ξ : Type*} [Fintype Ξ] (P_test : Ξ → ℝ) (D : Ξ → ℝ)
    {M₂ τ : ℝ} (hP : ∀ ξ : Ξ, 0 ≤ P_test ξ) (hτ : 0 < τ)
    (hmom : ∑ ξ : Ξ, P_test ξ * (D ξ) ^ 2 ≤ M₂) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : Ξ => τ ≤ |D ξ|), P_test ξ ≤ M₂ / τ ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hτ), Finset.sum_mul]
  refine (Finset.sum_le_sum fun ξ hξ => ?_).trans
    ((Finset.sum_le_univ_sum_of_nonneg fun ξ => mul_nonneg (hP ξ) (sq_nonneg (D ξ))).trans hmom)
  have hge : τ ≤ |D ξ| := (Finset.mem_filter.mp hξ).2
  have hsq : τ ^ 2 ≤ (D ξ) ^ 2 := (pow_le_pow_left₀ hτ.le hge 2).trans_eq (sq_abs (D ξ))
  exact mul_le_mul_of_nonneg_left hsq (hP ξ)
/-- **Master Theorem 2 (limit-purged Covering-Number-Free Data-Laplacian Population Test-Risk Ceiling)**:
Without VC dimension, Rademacher complexity, or covering nets, Data-Laplacian within-valley
transverse feature dispersion `σ_perp²` directly bounds unseen population `γ_test`-margin risk and
population `0–1` test error (`γ_test = 0`) by `(G² σ_perp²) / (γ_tr - Δ_val - γ_test)²`. -/
theorem net_free_laplacian_valley_population_test_risk
    {Ξ X M₁ C : Type*} [Fintype Ξ] [AddCommGroup X] [Fintype M₁] [Fintype C] [DecidableEq C]
    (P_test : Ξ → ℝ) (hP_nn : ∀ ξ : Ξ, 0 ≤ P_test ξ)
    (L₁ : X →+ (M₁ → ℝ)) (b₁ : M₁ → ℝ) (upper : (M₁ → ℝ) → (C → ℝ)) {G : ℝ} (hG : 0 ≤ G)
    (hupper : ∀ u' u : M₁ → ℝ, ∑ c : C, |upper u' c - upper u c| ≤ G * ∑ j : M₁, |u' j - u j|)
    (x_anchor x_mid x_test : Ξ → X) (label : Ξ → C) {γ_tr Δ_val σ_perp : ℝ}
    (htr : ∀ ξ : Ξ, HasClassMargin (compModel L₁ b₁ upper (x_anchor ξ)) (label ξ) γ_tr)
    (hval : ∀ ξ : Ξ, ∑ c : C, |compModel L₁ b₁ upper (x_mid ξ) c -
      compModel L₁ b₁ upper (x_anchor ξ) c| ≤ Δ_val)
    (hdisp : ∑ ξ : Ξ, P_test ξ * (∑ j : M₁, |L₁ (x_test ξ - x_mid ξ) j|) ^ 2 ≤ σ_perp ^ 2) :
    (∀ {γ_test : ℝ}, γ_test < γ_tr - Δ_val →
      popMarginRisk P_test (fun ξ => compModel L₁ b₁ upper (x_test ξ)) label γ_test ≤
        (G ^ 2 * σ_perp ^ 2) / (γ_tr - Δ_val - γ_test) ^ 2) ∧
    (Δ_val < γ_tr →
      popZeroOneRisk P_test (fun ξ => compModel L₁ b₁ upper (x_test ξ)) label ≤
        (G ^ 2 * σ_perp ^ 2) / (γ_tr - Δ_val) ^ 2) := by
  have hmain : ∀ {γ_test : ℝ}, γ_test < γ_tr - Δ_val →
      popMarginRisk P_test (fun ξ => compModel L₁ b₁ upper (x_test ξ)) label γ_test ≤
        (G ^ 2 * σ_perp ^ 2) / (γ_tr - Δ_val - γ_test) ^ 2 := fun {γ_test} hlt => by
    let τ : ℝ := γ_tr - Δ_val - γ_test
    have hτ : 0 < τ := by dsimp [τ]; linarith
    let D : Ξ → ℝ := fun ξ => G * ∑ j : M₁, |L₁ (x_test ξ - x_mid ξ) j|
    have hD_nn : ∀ ξ : Ξ, 0 ≤ D ξ := fun ξ =>
      mul_nonneg hG (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hgood_zero : ∀ ξ : Ξ, ¬(τ ≤ |D ξ|) →
        marginErrInd (compModel L₁ b₁ upper (x_test ξ)) (label ξ) γ_test = 0 := fun ξ hnot => by
      have hD_lt : D ξ < τ := by rw [abs_of_nonneg (hD_nn ξ)] at hnot; exact lt_of_not_ge hnot
      have htrans := (compositional_anisotropic_valley_test_margin_transfer L₁ b₁ upper hupper).2.2
        (htr ξ) (hval ξ) (le_refl (D ξ))
      exact (htrans.2 (by dsimp [τ] at hD_lt; linarith : γ_test < γ_tr - Δ_val - D ξ)).2
    have hmom : ∑ ξ : Ξ, P_test ξ * (D ξ) ^ 2 ≤ G ^ 2 * σ_perp ^ 2 := by
      calc ∑ ξ : Ξ, P_test ξ * (D ξ) ^ 2
          = G ^ 2 * ∑ ξ : Ξ, P_test ξ * (∑ j : M₁, |L₁ (x_test ξ - x_mid ξ) j|) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ξ _ => by dsimp [D]; ring
        _ ≤ G ^ 2 * σ_perp ^ 2 := mul_le_mul_of_nonneg_left hdisp (sq_nonneg G)
    calc popMarginRisk P_test (fun ξ => compModel L₁ b₁ upper (x_test ξ)) label γ_test
        ≤ ∑ ξ : Ξ, if τ ≤ |D ξ| then P_test ξ else 0 :=
          Finset.sum_le_sum fun ξ _ => by
            by_cases hbad : τ ≤ |D ξ|
            · simp only [hbad, ↓reduceIte]
              exact mul_le_of_le_one_right (hP_nn ξ) (marginErrInd_bounds _ _ _).2
            · simp only [hbad, ↓reduceIte, hgood_zero ξ hbad, mul_zero, le_rfl]
      _ = ∑ ξ ∈ Finset.univ.filter (fun ξ : Ξ => τ ≤ |D ξ|), P_test ξ := (Finset.sum_filter _ _).symm
      _ ≤ (G ^ 2 * σ_perp ^ 2) / τ ^ 2 := discrete_second_moment_markov_tail P_test D hP_nn hτ hmom
  refine ⟨hmain, fun h0 => ?_⟩
  simpa [popZeroOneRisk, sub_zero] using hmain (γ_test := 0) (by linarith)
/-- **Corollary (Expected Pre-Memorization Trajectory Population Test-Risk Ceiling)**:
Averaging over stochastic mini-batch trajectories `ω ~ P_traj` where the pre-memorization stopping
event `GoodTraj` holds with probability `≥ 1 - δ_good` yields `𝔼_ω[R_γ] ≤ ε_pop + δ_good`. -/
theorem expected_trajectory_population_test_risk {Ω Ξ C : Type*} [Fintype Ω] [Fintype Ξ]
    (P_traj : Ω → ℝ) (hPtraj_nn : ∀ ω : Ω, 0 ≤ P_traj ω) (hPtraj_sum : ∑ ω : Ω, P_traj ω = 1)
    (P_test : Ξ → ℝ) (hPtest_nn : ∀ ξ : Ξ, 0 ≤ P_test ξ) (hPtest_sum : ∑ ξ : Ξ, P_test ξ = 1)
    (trajLogits : Ω → Ξ → C → ℝ) (label : Ξ → C) (GoodTraj : Finset Ω)
    {γ_test ε_pop δ_good : ℝ} (hε_nn : 0 ≤ ε_pop)
    (hgood_prob : 1 - δ_good ≤ ∑ ω ∈ GoodTraj, P_traj ω)
    (hgood_risk : ∀ ω ∈ GoodTraj, popMarginRisk P_test (trajLogits ω) label γ_test ≤ ε_pop) :
    ∑ ω : Ω, P_traj ω * popMarginRisk P_test (trajLogits ω) label γ_test ≤ ε_pop + δ_good := by
  classical
  have hdisj : Disjoint GoodTraj GoodTrajᶜ :=
    Finset.disjoint_left.mpr fun _ hx hxc => (Finset.mem_compl.mp hxc) hx
  have huniv : GoodTraj ∪ GoodTrajᶜ = Finset.univ := Finset.union_compl GoodTraj
  have hpart : (∑ ω ∈ GoodTraj, P_traj ω) + ∑ ω ∈ GoodTrajᶜ, P_traj ω = 1 := by
    rw [← Finset.sum_union hdisj, huniv, hPtraj_sum]
  have hgood_le1 : ∑ ω ∈ GoodTraj, P_traj ω ≤ 1 := by
    linarith [Finset.sum_nonneg fun ω (_ : ω ∈ GoodTrajᶜ) => hPtraj_nn ω]
  rw [← huniv, Finset.sum_union hdisj]
  have h1 : ∑ ω ∈ GoodTraj, P_traj ω * popMarginRisk P_test (trajLogits ω) label γ_test ≤ ε_pop :=
    ((Finset.sum_le_sum fun ω hω =>
      mul_le_mul_of_nonneg_left (hgood_risk ω hω) (hPtraj_nn ω)).trans_eq
      (Finset.sum_mul _ _ _).symm).trans ((mul_le_mul_of_nonneg_right hgood_le1 hε_nn).trans_eq (one_mul _))
  have h2 : ∑ ω ∈ GoodTrajᶜ, P_traj ω * popMarginRisk P_test (trajLogits ω) label γ_test ≤ δ_good := by
    refine (Finset.sum_le_sum fun ω _ => mul_le_of_le_one_right (hPtraj_nn ω) ?_).trans (by linarith)
    exact (Finset.sum_le_sum fun ξ _ =>
      mul_le_of_le_one_right (hPtest_nn ξ) (marginErrInd_bounds _ _ _).2).trans_eq hPtest_sum
  linarith

end
end Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
