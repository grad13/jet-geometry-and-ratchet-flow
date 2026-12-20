module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.PopulationValleyRisk

/-! # Covering-Number-Free Anisotropic Valley Test Generalization & Memorization Converse (limit-purged)
Standalone pure-Mathlib (`v4.35.0`), strictly limit-purged (limit-purged) formalization closing the
`"Why They Generalize"` bridge from pre-memorization training dynamics to unseen test points
`x_test ~ P_test` without uniform-convergence covering nets, VC-dimension, or `N → ∞` limits:
1. **Factor-1 `ℓ₁` Multiclass Margin Transfer** (`l1_logit_perturbation_factor_one_margin_transfer`):
   `∑_c |z'_c - z_c| ≤ Δ` transfers multiclass margin `γ₀` to `γ₀ - Δ` (exact factor `1`).
2. **Master Theorem 1 (`compositional_anisotropic_valley_test_margin_transfer`)**: For any additive
   first-layer feature map `L₁`, arbitrary bias `b₁`, and `ℓ₁`-Lipschitz upper composition `upper`
   (instantiated at arbitrary depth `L` for any `(M2)` `OrderKJetMotherWavelet` activations
   with unrestricted biases), training anchor margin `γ_tr` transfers across intra-valley
   shift `Δ_val` and transverse private shift `Δ_perp` to `γ_tr - Δ_val - Δ_perp`.
3. **Adjoint Sensitivity Duality & Finite-Horizon Transverse Drift** (`adjoint_backprop_linf_le_colL1Norm`,
   `finite_horizon_transverse_drift_le`): Exact `‖Wᵀ‖_{∞→∞} = ‖W‖_{1→1}` backprop duality bounds
   pre-memorization transverse drift linearly in stopping horizon `T < M_hor`.
4. **Master Theorem 2 (`net_free_laplacian_valley_population_test_risk`)**: Data-Laplacian
   within-valley transverse dispersion `σ_perp²` yields an explicit covering-number-free population
   `γ_test`-margin and `0–1` classification risk ceiling `(G² σ_perp²) / (γ_tr - Δ_val - γ_test)²`.
5. **Sharp Memorization Non-Transfer Converses** (`general_bias_idiosyncratic_memorization_non_transfer`,
   `localized_kernel_spike_memorization_non_transfer`): Arbitrary-bias kernel-blind spikes and
   Axiom-(M2) localized `OrderKJetMotherWavelet` / B-spline hat memorization spikes fail unseen test transfer. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
open Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! ## Section 5 — Sharp Converses: Arbitrary-Bias & Localized Wavelet/Hat Spike Non-Transfer -/
/-- **Converse Proposition 1 (General-Bias Arbitrary-Depth Idiosyncratic Spike Non-Transfer)**:
Regardless of depth, activations, or biases, fitting opposite-class training points `y_a ≠ y_b` to
margin `γ₀ > 0` purely via idiosyncratic spikes invisible to unseen test fluctuations
(`L₁(x_test_b - x_test_a) = 0`) forces `min(margin_a, margin_b) ≤ 0` and guarantees test error
(`marginErrInd = 1`) on at least one of the unseen test pair. -/
theorem general_bias_idiosyncratic_memorization_non_transfer
    {X M₁ C : Type*} [AddCommGroup X] [Fintype M₁] [Fintype C] [DecidableEq C]
    (L₁ : X →+ (M₁ → ℝ)) (b₁ : M₁ → ℝ) (upper : (M₁ → ℝ) → (C → ℝ)) {G : ℝ}
    (hupper : ∀ u' u : M₁ → ℝ, ∑ c : C, |upper u' c - upper u c| ≤ G * ∑ j : M₁, |u' j - u j|)
    (x_tr_a x_tr_b x_test_a x_test_b : X) (y_a y_b : C) (hy_ne : y_a ≠ y_b) {γ₀ : ℝ}
    (htr_a : HasClassMargin (compModel L₁ b₁ upper x_tr_a) y_a γ₀)
    (htr_b : HasClassMargin (compModel L₁ b₁ upper x_tr_b) y_b γ₀)
    (hblind : ∀ j : M₁, L₁ (x_test_b - x_test_a) j = 0) :
    let f := compModel L₁ b₁ upper
    f x_test_a = f x_test_b ∧
      min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤ 0 ∧
      (marginErrInd (f x_test_a) y_a 0 = 1 ∨ marginErrInd (f x_test_b) y_b 0 = 1) ∧
      (γ₀ ≤ (f x_tr_a y_a - f x_tr_a y_b) - (f x_test_a y_a - f x_test_a y_b) ∨
        γ₀ ≤ (f x_tr_b y_b - f x_tr_b y_a) - (f x_test_b y_b - f x_test_b y_a)) := by
  intro f
  have heq : f x_test_a = f x_test_b :=
    ((compositional_anisotropic_valley_test_margin_transfer L₁ b₁ upper hupper).1 hblind).symm
  have hsum0 : (f x_test_a y_a - f x_test_a y_b) + (f x_test_b y_b - f x_test_b y_a) = 0 := by
    rw [heq]; ring
  have hmin : min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤ 0 := by
    rcases le_total (f x_test_a y_a - f x_test_a y_b) 0 with ha | ha
    · exact min_le_of_left_le ha
    · exact min_le_of_right_le (by linarith)
  have herr_or : (f x_test_a y_a - f x_test_a y_b ≤ 0) ∨ (f x_test_b y_b - f x_test_b y_a ≤ 0) := by
    rcases le_total (f x_test_a y_a - f x_test_a y_b) 0 with ha | ha
    · exact Or.inl ha
    · exact Or.inr (by linarith)
  have hind : marginErrInd (f x_test_a) y_a 0 = 1 ∨ marginErrInd (f x_test_b) y_b 0 = 1 := by
    classical
    rcases herr_or with ha | hb
    · exact Or.inl (marginErrInd_eq_one_of_not_strict fun h => not_lt_of_ge ha (h y_b hy_ne.symm))
    · exact Or.inr (marginErrInd_eq_one_of_not_strict fun h => not_lt_of_ge hb (h y_a hy_ne))
  have hdrop : γ₀ ≤ (f x_tr_a y_a - f x_tr_a y_b) - (f x_test_a y_a - f x_test_a y_b) ∨
      γ₀ ≤ (f x_tr_b y_b - f x_tr_b y_a) - (f x_test_b y_b - f x_test_b y_a) := by
    rcases herr_or with ha | hb
    · exact Or.inl (by linarith [htr_a y_b hy_ne.symm])
    · exact Or.inr (by linarith [htr_b y_a hy_ne])
  exact ⟨heq, hmin, hind, hdrop⟩
/-- Training-sample-centered localized kernel memorizer with unrestricted output bias `b`. -/
def spikeMemorizer {S_tr X C : Type*} [Fintype S_tr] (w : ℝ → ℝ) (b : C → ℝ)
    (α : S_tr → C → ℝ) (dist : S_tr → X → ℝ) (x : X) (c : C) : ℝ :=
  b c + ∑ i : S_tr, α i c * w (dist i x)
/-- Axiom-(M2) compactly supported second-order B-spline (`ReLU` discrete 2-jet) hat kernel. -/
def bsplineHat (h u : ℝ) : ℝ := max 0 (h - |u|)
private lemma raw_localized_kernel_spike_memorization_non_transfer
    {S_tr X C : Type*} [Fintype S_tr] (w φ_tail : ℝ → ℝ) (b : C → ℝ)
    (α : S_tr → C → ℝ) (dist : S_tr → X → ℝ) (x_test_a x_test_b : X) (y_a y_b : C)
    (hy_ne : y_a ≠ y_b) {A_max R_sep : ℝ} (hA : 0 ≤ A_max)
    (hα : ∀ (i : S_tr) (c : C), |α i c| ≤ A_max)
    (hw_tail : ∀ u : ℝ, R_sep ≤ |u| → |w u| ≤ φ_tail |u|)
    (hφ_anti : ∀ ⦃u v : ℝ⦄, R_sep ≤ u → u ≤ v → φ_tail v ≤ φ_tail u)
    (hsep_a : ∀ i : S_tr, R_sep ≤ |dist i x_test_a|)
    (hsep_b : ∀ i : S_tr, R_sep ≤ |dist i x_test_b|) :
    let f := spikeMemorizer w b α dist
    min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤
        2 * (Fintype.card S_tr : ℝ) * A_max * φ_tail R_sep ∧
      (φ_tail R_sep ≤ 0 →
        min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤ 0 ∧
          (marginErrInd (f x_test_a) y_a 0 = 1 ∨ marginErrInd (f x_test_b) y_b 0 = 1)) := by
  intro f
  have hpoint : ∀ (x : X), (∀ i : S_tr, R_sep ≤ |dist i x|) → ∀ (c₁ c₂ : C),
      |∑ i : S_tr, (α i c₁ - α i c₂) * w (dist i x)| ≤
        2 * (Fintype.card S_tr : ℝ) * A_max * φ_tail R_sep := fun x hsep c₁ c₂ => by
    calc |∑ i : S_tr, (α i c₁ - α i c₂) * w (dist i x)|
        ≤ ∑ i : S_tr, |(α i c₁ - α i c₂) * w (dist i x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : S_tr, (2 * A_max) * φ_tail R_sep := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          have h1 : |α i c₁ - α i c₂| ≤ 2 * A_max :=
            (abs_sub _ _).trans (by linarith [hα i c₁, hα i c₂])
          have h2 : |w (dist i x)| ≤ φ_tail R_sep :=
            (hw_tail _ (hsep i)).trans (hφ_anti (le_refl R_sep) (hsep i))
          exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
      _ = 2 * (Fintype.card S_tr : ℝ) * A_max * φ_tail R_sep := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsum : (f x_test_a y_a - f x_test_a y_b) + (f x_test_b y_b - f x_test_b y_a) ≤
      4 * (Fintype.card S_tr : ℝ) * A_max * φ_tail R_sep := by
    have ha := le_abs_self (∑ i : S_tr, (α i y_a - α i y_b) * w (dist i x_test_a))
    have hb := le_abs_self (∑ i : S_tr, (α i y_b - α i y_a) * w (dist i x_test_b))
    have hrew : (f x_test_a y_a - f x_test_a y_b) + (f x_test_b y_b - f x_test_b y_a) =
        (∑ i : S_tr, (α i y_a - α i y_b) * w (dist i x_test_a)) +
          ∑ i : S_tr, (α i y_b - α i y_a) * w (dist i x_test_b) := by
      dsimp [f, spikeMemorizer]; simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    linarith [hrew, ha, hb, hpoint x_test_a hsep_a y_a y_b, hpoint x_test_b hsep_b y_b y_a]
  have hmin : min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤
      2 * (Fintype.card S_tr : ℝ) * A_max * φ_tail R_sep := by
    linarith [min_le_left (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a),
      min_le_right (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a), hsum]
  refine ⟨hmin, fun hφ0 => ?_⟩
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card S_tr : ℝ) := Nat.cast_nonneg _
  have hprod_nonpos : 2 * (Fintype.card S_tr : ℝ) * A_max * φ_tail R_sep ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hφ0
  have hmin0 : min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤ 0 :=
    hmin.trans hprod_nonpos
  refine ⟨hmin0, ?_⟩
  classical
  rcases min_cases (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) with
    ⟨heq, _⟩ | ⟨heq, _⟩
  · exact Or.inl (marginErrInd_eq_one_of_not_strict fun h => not_lt_of_ge (heq ▸ hmin0) (h y_b hy_ne.symm))
  · exact Or.inr (marginErrInd_eq_one_of_not_strict fun h => not_lt_of_ge (heq ▸ hmin0) (h y_a hy_ne))
/-- **Corollary (Compactly Supported B-Spline Hat Spike Complete Non-Transfer)**:
For `bsplineHat h u = max 0 (h - |u|)`, unseen test pairs separated by `R_sep ≥ h` from training
spikes receive zero spike support and suffer `min(margin_a, margin_b) ≤ 0` regardless of biases. -/
theorem bspline_hat_spike_memorization_complete_collapse
    {S_tr X C : Type*} [Fintype S_tr] (h : ℝ) (b : C → ℝ)
    (α : S_tr → C → ℝ) (dist : S_tr → X → ℝ) (x_test_a x_test_b : X) (y_a y_b : C)
    (hy_ne : y_a ≠ y_b) {A_max R_sep : ℝ} (hA : 0 ≤ A_max) (hR : h ≤ R_sep)
    (hα : ∀ (i : S_tr) (c : C), |α i c| ≤ A_max)
    (hsep_a : ∀ i : S_tr, R_sep ≤ |dist i x_test_a|)
    (hsep_b : ∀ i : S_tr, R_sep ≤ |dist i x_test_b|) :
    let f := spikeMemorizer (bsplineHat h) b α dist
    min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤ 0 ∧
      (marginErrInd (f x_test_a) y_a 0 = 1 ∨ marginErrInd (f x_test_b) y_b 0 = 1) := by
  have hw0 : ∀ u : ℝ, R_sep ≤ |u| → |bsplineHat h u| ≤ (fun _ : ℝ => (0 : ℝ)) |u| := fun u hu => by
    dsimp [bsplineHat]
    rw [max_eq_left (by linarith : h - |u| ≤ 0), abs_zero]
  exact ((raw_localized_kernel_spike_memorization_non_transfer (bsplineHat h) (fun _ => 0) b α dist
    x_test_a x_test_b y_a y_b hy_ne hA hα hw0 (fun _ _ _ _ => le_rfl) hsep_a hsep_b).2 le_rfl)

/-- Pure-`(M2)` localized-kernel spike memorization non-transfer bound. -/
lemma m2_localized_kernel_spike_memorization_non_transfer
    {S_tr X C : Type*} [Fintype S_tr] (Act : OrderKJetMotherWavelet) (b : C → ℝ)
    (α : S_tr → C → ℝ) (dist : S_tr → X → ℝ) (x_test_a x_test_b : X) (y_a y_b : C)
    (hy_ne : y_a ≠ y_b) {A_max R_sep : ℝ} (hA : 0 ≤ A_max) (hR : Act.Z_tail ≤ R_sep)
    (hα : ∀ (i : S_tr) (c : C), |α i c| ≤ A_max)
    (hsep_a : ∀ i : S_tr, R_sep ≤ |dist i x_test_a|)
    (hsep_b : ∀ i : S_tr, R_sep ≤ |dist i x_test_b|) :
    let f := spikeMemorizer (jetK Act.σ Act.h Act.k_star) b α dist
    min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤
        2 * (Fintype.card S_tr : ℝ) * A_max * Act.φ_tail R_sep ∧
      (Act.φ_tail R_sep ≤ 0 →
        min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤ 0 ∧
          (marginErrInd (f x_test_a) y_a 0 = 1 ∨ marginErrInd (f x_test_b) y_b 0 = 1)) :=
  raw_localized_kernel_spike_memorization_non_transfer (jetK Act.σ Act.h Act.k_star) Act.φ_tail b
    α dist x_test_a x_test_b y_a y_b hy_ne hA hα (fun u hu => Act.htail_localized u (hR.trans hu))
    (fun _ _ huv₁ huv₂ => Act.hφ_anti (hR.trans huv₁) huv₂) hsep_a hsep_b

end
end Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
