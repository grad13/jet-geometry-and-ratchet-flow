module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
public import Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetFlow
public import Paper.Library.CoherentFitting.PillarNecessity.WaveletNecessityBarriers

/-!
# `Paper.Chapters.Ch17_NecessitySufficiency.DataLaplacianNecessity`

Chapter 17 (`\label{prop:ch10-memorization-nontransfer}`):
Data-Laplacian Continuous Phase Law, High-Dirichlet Depth-`L` Collapse, and
Localized-Kernel / Idiosyncratic Spike-Memorization Non-Transfer Converses.
-/

namespace Paper.Chapters.Ch17_NecessitySufficiency.DataLaplacianNecessity

open scoped BigOperators
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
export Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
  (general_bias_idiosyncratic_memorization_non_transfer)
export Paper.Library.CoherentFitting.PillarNecessity.WaveletNecessityBarriers
  (ratchet_high_dirichlet_depth_L_collapse wavelet_localized_spike_non_transfer)
export Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetFlow
  (multivalley_cluster_eigenspace_lower_bound)

@[expose] public section
noncomputable section
set_option autoImplicit false

section SpikeMemorization
section SpikeMemorization
open scoped BigOperators
open Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization

/-- **Converse Proposition 2 (Axiom-(M2) Localized Wavelet / B-Spline Spike Non-Transfer)**:
Even with arbitrary output biases `b_c`, memorizing random labels via `|S_tr|` localized `(M2)`
mother-wavelet `jetK Act.σ Act.h Act.k_star` kernels forces unseen pairwise margin across any
opposite-class test pair separated by `R_sep ≥ Act.Z_tail` from training spikes to collapse to
`≤ 2 |S_tr| A_max Act.φ_tail R_sep` (and `≤ 0` when `Act.φ_tail R_sep ≤ 0`). -/
theorem localized_kernel_spike_memorization_non_transfer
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
  m2_localized_kernel_spike_memorization_non_transfer Act b α dist x_test_a x_test_b y_a y_b hy_ne
    hA hR hα hsep_a hsep_b

/-- **Explicit Finite-Cutoff `N`-Spike Memorization Witness Construction (`Prop. 14.2(3)`)**:
Given any `(M2)` mother wavelet `Act`, active point `z_star ∈ Act.S_active`, and explicit finite
separation cutoff `R_sep ≥ Act.Z_tail` satisfying `|S_tr| * φ_tail R_sep ≤ κ_wave / 2` and
`4 |S_tr| γ_tr φ_tail R_sep / κ_wave ≤ ε_test`, the zero-bias `N`-spike memorizer with amplitude
`A_max = 2 γ_tr / κ_wave` achieves training margin `≥ γ_tr` on every training sample while collapsing
unseen pairwise margin on any separated opposite-class test pair `(x_test_a, x_test_b)` to `≤ ε_test`. -/
theorem finite_cutoff_spike_memorization_witness
    {S_tr X C : Type*} [Fintype S_tr] [DecidableEq S_tr] [DecidableEq C]
    (Act : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ Act.S_active)
    (y_tr : S_tr → C) (dist : S_tr → X → ℝ) (x_tr : S_tr → X)
    (x_test_a x_test_b : X) (y_a y_b : C) (hy_ne : y_a ≠ y_b)
    {γ_tr ε_test R_sep : ℝ} (hγ : 0 ≤ γ_tr) (hR : Act.Z_tail ≤ R_sep)
    (hdiag : ∀ s : S_tr, dist s (x_tr s) = z_star)
    (hoff : ∀ s s' : S_tr, s ≠ s' → R_sep ≤ |dist s' (x_tr s)|)
    (htest_sep : ∀ s : S_tr, R_sep ≤ |dist s x_test_a| ∧ R_sep ≤ |dist s x_test_b|) :
    let A_max : ℝ := 2 * γ_tr / Act.κ_wave
    let w0 : ℝ := jetK Act.σ Act.h Act.k_star z_star
    let α : S_tr → C → ℝ := fun s c => if c = y_tr s then (if 0 ≤ w0 then A_max else -A_max) else 0
    let f := spikeMemorizer (jetK Act.σ Act.h Act.k_star) (fun _ => 0) α dist
    (∀ s : S_tr, ∀ c : C, c ≠ y_tr s →
      2 * γ_tr - (Fintype.card S_tr : ℝ) * A_max * Act.φ_tail R_sep ≤
        f (x_tr s) (y_tr s) - f (x_tr s) c) ∧
      min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤
        4 * (Fintype.card S_tr : ℝ) * γ_tr * Act.φ_tail R_sep / Act.κ_wave ∧
      ((Fintype.card S_tr : ℝ) * Act.φ_tail R_sep ≤ Act.κ_wave / 2 →
        ∀ s : S_tr, ∀ c : C, c ≠ y_tr s → γ_tr ≤ f (x_tr s) (y_tr s) - f (x_tr s) c) ∧
      (4 * (Fintype.card S_tr : ℝ) * γ_tr * Act.φ_tail R_sep / Act.κ_wave ≤ ε_test →
        min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤ ε_test) := by
  intro A_max w0 α f
  have hκ_pos : 0 < Act.κ_wave := Act.hκ_pos
  have hA_nn : 0 ≤ A_max := div_nonneg (by linarith) hκ_pos.le
  have hα_bd : ∀ (i : S_tr) (c : C), |α i c| ≤ A_max := fun i c => by
    dsimp only [α]
    by_cases h1 : c = y_tr i
    · by_cases h2 : 0 ≤ w0 <;> simp [h1, h2, abs_of_nonneg hA_nn]
    · simp [h1, hA_nn]
  have htrain_quant : ∀ s : S_tr, ∀ c : C, c ≠ y_tr s →
      2 * γ_tr - (Fintype.card S_tr : ℝ) * A_max * Act.φ_tail R_sep ≤
        f (x_tr s) (y_tr s) - f (x_tr s) c := fun s c hc => by
    have hdiff_eq : f (x_tr s) (y_tr s) - f (x_tr s) c =
        ∑ i : S_tr, (α i (y_tr s) - α i c) * jetK Act.σ Act.h Act.k_star (dist i (x_tr s)) := by
      simp only [f, spikeMemorizer, zero_add, ← Finset.sum_sub_distrib, sub_mul]
    rw [hdiff_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    have hdiag_term : 2 * γ_tr ≤
        (α s (y_tr s) - α s c) * jetK Act.σ Act.h Act.k_star (dist s (x_tr s)) := by
      rw [hdiag s]
      have hα_diff : α s (y_tr s) - α s c = if 0 ≤ w0 then A_max else -A_max := by
        dsimp only [α]; simp [hc]
      rw [hα_diff]
      have hprod : (if 0 ≤ w0 then A_max else -A_max) * w0 = A_max * |w0| := by
        split_ifs with hw
        · rw [abs_of_nonneg hw]
        · rw [abs_of_neg (lt_of_not_ge hw)]; ring
      rw [show jetK Act.σ Act.h Act.k_star z_star = w0 from rfl, hprod]
      have hfloor : Act.κ_wave ≤ |w0| := Act.hactive_floor z_star hz_star
      calc 2 * γ_tr = A_max * Act.κ_wave := by dsimp only [A_max]; field_simp [hκ_pos.ne']
        _ ≤ A_max * |w0| := mul_le_mul_of_nonneg_left hfloor hA_nn
    have hoff_term : -(∑ i ∈ Finset.univ.erase s,
        (α i (y_tr s) - α i c) * jetK Act.σ Act.h Act.k_star (dist i (x_tr s))) ≤
        (Fintype.card S_tr : ℝ) * A_max * Act.φ_tail R_sep := by
      have hterm_le : ∀ i ∈ Finset.univ.erase s,
          -((α i (y_tr s) - α i c) * jetK Act.σ Act.h Act.k_star (dist i (x_tr s))) ≤
            A_max * Act.φ_tail R_sep := fun i hi => by
        have hne : s ≠ i := (Finset.mem_erase.mp hi).1.symm
        have hsep : R_sep ≤ |dist i (x_tr s)| := hoff s i hne
        have hjet_bd : |jetK Act.σ Act.h Act.k_star (dist i (x_tr s))| ≤ Act.φ_tail R_sep :=
          (Act.htail_localized _ (hR.trans hsep)).trans (Act.hφ_anti hR hsep)
        have hα_sub : |α i (y_tr s) - α i c| ≤ A_max := by
          dsimp only [α]
          by_cases h1 : y_tr s = y_tr i
          · have h2 : c ≠ y_tr i := h1 ▸ hc
            by_cases h3 : 0 ≤ w0 <;> simp [h1, h2, h3, abs_of_nonneg hA_nn]
          · by_cases h2 : c = y_tr i
            · by_cases h3 : 0 ≤ w0 <;> simp [h1, h2, h3, abs_of_nonneg hA_nn]
            · simp [h1, h2, hA_nn]
        calc -((α i (y_tr s) - α i c) * jetK Act.σ Act.h Act.k_star (dist i (x_tr s)))
            ≤ |(α i (y_tr s) - α i c) * jetK Act.σ Act.h Act.k_star (dist i (x_tr s))| :=
              neg_le_abs _
          _ = |α i (y_tr s) - α i c| * |jetK Act.σ Act.h Act.k_star (dist i (x_tr s))| := abs_mul _ _
          _ ≤ A_max * Act.φ_tail R_sep :=
              mul_le_mul hα_sub hjet_bd (abs_nonneg _) hA_nn
      have hsum_le : -(∑ i ∈ Finset.univ.erase s,
          (α i (y_tr s) - α i c) * jetK Act.σ Act.h Act.k_star (dist i (x_tr s))) ≤
          ((Finset.univ.erase s).card : ℝ) * (A_max * Act.φ_tail R_sep) := by
        rw [← Finset.sum_neg_distrib]
        simpa using Finset.sum_le_sum hterm_le
      have hcard_le : ((Finset.univ.erase s).card : ℝ) ≤ (Fintype.card S_tr : ℝ) := by
        exact_mod_cast Finset.card_le_univ (Finset.univ.erase s)
      have hφ_nn : 0 ≤ Act.φ_tail R_sep := Act.hφ_nonneg R_sep
      calc -(∑ i ∈ Finset.univ.erase s,
              (α i (y_tr s) - α i c) * jetK Act.σ Act.h Act.k_star (dist i (x_tr s)))
          ≤ ((Finset.univ.erase s).card : ℝ) * (A_max * Act.φ_tail R_sep) := hsum_le
        _ ≤ (Fintype.card S_tr : ℝ) * (A_max * Act.φ_tail R_sep) :=
            mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hA_nn hφ_nn)
        _ = (Fintype.card S_tr : ℝ) * A_max * Act.φ_tail R_sep := by ring
    linarith
  have htest_quant : min (f x_test_a y_a - f x_test_a y_b) (f x_test_b y_b - f x_test_b y_a) ≤
      4 * (Fintype.card S_tr : ℝ) * γ_tr * Act.φ_tail R_sep / Act.κ_wave := by
    have hnt := (localized_kernel_spike_memorization_non_transfer Act (fun _ => 0) α dist
      x_test_a x_test_b y_a y_b hy_ne hA_nn hR hα_bd
      (fun i => (htest_sep i).1) (fun i => (htest_sep i).2)).1
    have heq : 2 * (Fintype.card S_tr : ℝ) * A_max * Act.φ_tail R_sep =
        4 * (Fintype.card S_tr : ℝ) * γ_tr * Act.φ_tail R_sep / Act.κ_wave := by
      dsimp only [A_max]; ring
    exact heq ▸ hnt
  refine ⟨htrain_quant, htest_quant, fun h_tr_cut s c hc => ?_, fun h_test_cut => htest_quant.trans h_test_cut⟩
  have hcut : (Fintype.card S_tr : ℝ) * A_max * Act.φ_tail R_sep ≤ γ_tr := by
    calc (Fintype.card S_tr : ℝ) * A_max * Act.φ_tail R_sep
        = A_max * ((Fintype.card S_tr : ℝ) * Act.φ_tail R_sep) := by ring
      _ ≤ A_max * (Act.κ_wave / 2) := mul_le_mul_of_nonneg_left h_tr_cut hA_nn
      _ = γ_tr := by dsimp only [A_max]; field_simp [hκ_pos.ne']
  linarith [htrain_quant s c hc]

end SpikeMemorization
end SpikeMemorization

section WeightedClusterEigenspace
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetFlow
  (multivalley_cluster_eigenspace_lower_bound)

/-- **Weighted Multi-Valley Cluster Eigenspace Lower Bound (`D_π^{1/2}` Wrapper)**:
Given positive sample weights `π : Fin N → ℝ` (`∀ s, 0 < π s`), `D_half := Matrix.diagonal (fun s => Real.sqrt (π s))`,
label matrix `Y : Matrix (Fin N) (Fin C) ℝ`, `Y_tilde := D_half * Y` (with
`frobSq Y_tilde = ∑ s, π s * ∑ c, (Y s c)^2 = ‖Y‖_{L^2(π)}^2`), and normalized symmetric
Data-Laplacian `L_sym = U * diagonal lam * Uᵀ`, applying `multivalley_cluster_eigenspace_lower_bound`
directly to `Y_tilde` yields the `L^2(π)`-weighted spectral Markov lower bound. -/
theorem multivalley_weighted_cluster_eigenspace_lower_bound {N C : ℕ}
    (U : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) (S_cluster : Finset (Fin N))
    (π : Fin N → ℝ) (Y : Matrix (Fin N) (Fin C) ℝ) {lam_C lam_max : ℝ}
    (hU_ortho : Uᵀ * U = 1) (hlam_C : 0 < lam_C) (hlam_le : lam_C ≤ lam_max)
    (hlam_nn : ∀ k : Fin N, 0 ≤ lam k) (hlam_ub : ∀ k : Fin N, lam k ≤ lam_max)
    (hgap : ∀ k : Fin N, k ∉ S_cluster → lam_C ≤ lam k)
    (hπ_pos : ∀ s : Fin N, 0 < π s)
    (hY_pos : 0 < ∑ s : Fin N, π s * ∑ c : Fin C, (Y s c) ^ 2) :
    let D_half : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun s => Real.sqrt (π s))
    let Y_tilde : Matrix (Fin N) (Fin C) ℝ := D_half * Y
    let L_sym : Matrix (Fin N) (Fin N) ℝ := U * Matrix.diagonal lam * Uᵀ
    let P_cluster : Matrix (Fin N) (Fin N) ℝ :=
      U * Matrix.diagonal (fun k : Fin N => if k ∈ S_cluster then (1 : ℝ) else 0) * Uᵀ
    let E_Dir : ℝ := Matrix.trace (Y_tildeᵀ * L_sym * Y_tilde)
    let D_Lap : ℝ := E_Dir / (lam_max * ∑ s : Fin N, π s * ∑ c : Fin C, (Y s c) ^ 2)
    0 ≤ D_Lap ∧ D_Lap ≤ 1 ∧
    1 - (lam_max / lam_C) * D_Lap ≤
      frobSq (P_cluster * (D_half * Y)) / (∑ s : Fin N, π s * ∑ c : Fin C, (Y s c) ^ 2) := by
  intro D_half Y_tilde L_sym P_cluster E_Dir D_Lap
  have hfrob_eq : frobSq Y_tilde = ∑ s : Fin N, π s * ∑ c : Fin C, (Y s c) ^ 2 := by
    dsimp only [Y_tilde, D_half, frobSq]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.diagonal_mul, mul_pow, Real.sq_sqrt (hπ_pos s).le]
  have hbase := multivalley_cluster_eigenspace_lower_bound U lam S_cluster Y_tilde
    hU_ortho hlam_C hlam_le hlam_nn hlam_ub hgap (hfrob_eq.symm ▸ hY_pos)
  rw [hfrob_eq] at hbase
  exact ⟨hbase.1.1, hbase.1.2, hbase.2⟩

end WeightedClusterEigenspace

end
end
end Paper.Chapters.Ch17_NecessitySufficiency.DataLaplacianNecessity
