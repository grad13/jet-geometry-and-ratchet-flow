module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Chapters.Ch16b_DimensionalCollapse.SpectralSearchCollapse
public import Paper.Chapters.Ch14_CrossHessianSpectralDepth.RandomLabelDichotomy
public import Paper.Chapters.Ch17_NecessitySufficiency.DataLaplacianNecessity
public import Paper.Chapters.Ch09_DataLaplacians.DataDAGLabelBundling
public import Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
import Mathlib.Tactic

/-!
# `Paper.Chapters.Ch16b_DimensionalCollapse.CurseReturnConverse`

Curse-of-dimensionality return converse at `r_contrast = d`:
1. Exact volume/packing cell lower bound `(R_∥ / δ_∥)^d ≤ M_core` and sample-starvation pigeonhole,
   composed with `general_bias_idiosyncratic_memorization_non_transfer`,
   `random_label_all_step_unseen_test_ce_loss_ge_log_card`, `DataLaplacianNecessity`,
   `DensityValleyGeneralization`, and `DataDAGLabelBundling`.
2. Exact Boolean hypercube `{±1}^d` Hamming Laplacian `L_sym = I - (1/d) A_cube` eigenfunction
   identity proving `D_Lap(y_{S^*}) = k / d` (hence `D_Lap(y_{[d]}) = 1`), synchronized with
   `DataLaplacianNecessity.multivalley_weighted_cluster_eigenspace_lower_bound`.
3. Exact valley-contrast matrix `X_val(π)` dichotomy on `{±1}^d`: `X_val(π) = 0` for every
   `k ≥ 2` vs. `σ_min(X_val(π)) = 1` (`X_val(π)ᵀ * X_val(π) = 1`) for `k = 1`.
-/

namespace Paper.Chapters.Ch16b_DimensionalCollapse.CurseReturnConverse

open Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.HarmonicLaplacian.DataAndPackets.HighDimPacketDefs (sgnBool boolParity flipAt)
open Paper.Library.CoherentFitting.PillarNecessity.RandomLabelDichotomy (LabelAssignment)
open Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
  (compModel spikeMemorizer general_bias_idiosyncratic_memorization_non_transfer)
open Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
  (hollow_valley_starved_pocket_non_transfer_witness)
open Paper.Chapters.Ch09_DataLaplacians.DataDAGLabelBundling (label_bundling_quotient_dirichlet_and_cutoff)
open Paper.Chapters.Ch14_CrossHessianSpectralDepth.RandomLabelDichotomy
  (multiclassCELoss random_label_all_step_unseen_test_ce_loss_ge_log_card)
open Paper.Chapters.Ch16b_DimensionalCollapse.SpectralSearchCollapse
  (subsetParity subsetParity_sq subsetParity_singleton subsetParity_flipAt subsetParity_orthonormal)
open Paper.Chapters.Ch17_NecessitySufficiency.DataLaplacianNecessity
  (localized_kernel_spike_memorization_non_transfer multivalley_weighted_cluster_eigenspace_lower_bound)
open scoped BigOperators Matrix Classical

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Volume Lower Bound `(R_∥ / δ_∥)^d ≤ M_core` & Composed Non-Transfer Converse -/

/-- **Exact Packing / Volume Lower Bound (`(R_∥ / δ_∥)^{r_contrast} ≤ M_core`)**:
Any partition `cellOf` of `[0, R_∥]^{r_contrast}` into `M_core` cells of coordinate diameter
`≤ δ_∥` requires `(R_∥ / δ_∥)^{r_contrast} ≤ M_core`. -/
theorem contrast_volume_cell_lower_bound {r_contrast M_core : ℕ} {R_par δ_par : ℝ}
    (hR : 0 < R_par) (hδ : 0 < δ_par) (cellOf : (Fin r_contrast → ℝ) → Fin M_core)
    (hdiam : ∀ x y : Fin r_contrast → ℝ, (∀ a, 0 ≤ x a ∧ x a ≤ R_par) →
      (∀ a, 0 ≤ y a ∧ y a ≤ R_par) → cellOf x = cellOf y → ∀ a, |x a - y a| ≤ δ_par) :
    (R_par / δ_par) ^ r_contrast ≤ (M_core : ℝ) := by
  have hratio_pos : 0 < R_par / δ_par := div_pos hR hδ
  set q : ℕ := Nat.ceil (R_par / δ_par)
  have hq_pos : 0 < q := Nat.ceil_pos.mpr hratio_pos
  have hq_ge : R_par / δ_par ≤ (q : ℝ) := Nat.le_ceil _
  by_cases hq1 : q = 1
  · have h1_le : (1 : ℝ) ≤ (M_core : ℝ) := by exact_mod_cast Fin.pos (cellOf (fun _ => 0))
    exact (pow_le_one₀ hratio_pos.le (by simpa [hq1] using hq_ge)).trans h1_le
  · have hq2 : 2 ≤ q := by omega
    have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqm1_lt : ((q - 1 : ℕ) : ℝ) < R_par / δ_par := by
      by_contra hnot; push Not at hnot; have := Nat.ceil_le.mpr hnot; omega
    have hstep_gt : δ_par < R_par / ((q - 1 : ℕ) : ℝ) := by
      rw [lt_div_iff₀ hqm1_pos]; linarith [(lt_div_iff₀ hδ).mp hqm1_lt]
    let gridPt : (Fin r_contrast → Fin q) → (Fin r_contrast → ℝ) :=
      fun g a => ((g a).val : ℝ) * (R_par / ((q - 1 : ℕ) : ℝ))
    have hinBox : ∀ g a, 0 ≤ gridPt g a ∧ gridPt g a ≤ R_par := fun g a => by
      dsimp [gridPt]
      refine ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg hR.le hqm1_pos.le), ?_⟩
      have hga_le : ((g a).val : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt (g a).isLt
      exact (mul_le_mul_of_nonneg_right hga_le (div_nonneg hR.le hqm1_pos.le)).trans_eq
        (mul_div_cancel₀ R_par hqm1_pos.ne')
    have hinj : Function.Injective (fun g : Fin r_contrast → Fin q => cellOf (gridPt g)) := by
      intro g₁ g₂ hcell; by_contra hne
      have hex : ∃ a, g₁ a ≠ g₂ a := by by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨a, ha⟩ := hex
      have hval_ne : (g₁ a).val ≠ (g₂ a).val := fun hv => ha (Fin.ext hv)
      have hdiff_ge1 : (1 : ℝ) ≤ |((g₁ a).val : ℝ) - ((g₂ a).val : ℝ)| := by
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · have : ((g₁ a).val : ℝ) + 1 ≤ ((g₂ a).val : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((g₂ a).val : ℝ) + 1 ≤ ((g₁ a).val : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hcoord_gt : δ_par < |gridPt g₁ a - gridPt g₂ a| := by
        have hfac : |gridPt g₁ a - gridPt g₂ a| =
            |((g₁ a).val : ℝ) - ((g₂ a).val : ℝ)| * (R_par / ((q - 1 : ℕ) : ℝ)) := by
          dsimp [gridPt]; rw [← sub_mul, abs_mul, abs_of_pos (div_pos hR hqm1_pos)]
        rw [hfac]; exact lt_of_lt_of_le hstep_gt (by nlinarith [div_pos hR hqm1_pos])
      exact not_le_of_gt hcoord_gt (hdiam (gridPt g₁) (gridPt g₂) (hinBox g₁) (hinBox g₂) hcell a)
    have hcard_le : q ^ r_contrast ≤ M_core := by
      simpa [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
    exact (pow_le_pow_left₀ hratio_pos.le hq_ge r_contrast).trans (by exact_mod_cast hcard_le)

/-- Euclidean-diameter specialization at `r_contrast = d` plus sample-starvation pigeonhole:
when `(N : ℝ) < (R_∥ / δ_∥)^d`, there exists an unvisited core cell `c_empty : Fin M_core`. -/
theorem starved_cell_of_full_dim_contrast {d M_core N : ℕ} {R_par δ_par : ℝ}
    (hR : 0 < R_par) (hδ : 0 < δ_par) (cellOf : (Fin d → ℝ) → Fin M_core)
    (hdiam_l2 : ∀ x y : Fin d → ℝ, (∀ a, 0 ≤ x a ∧ x a ≤ R_par) →
      (∀ a, 0 ≤ y a ∧ y a ≤ R_par) → cellOf x = cellOf y → vecNorm (x - y) ≤ δ_par)
    (hN_small : (N : ℝ) < (R_par / δ_par) ^ d) (x_tr : Fin N → Fin d → ℝ) :
    (R_par / δ_par) ^ d ≤ (M_core : ℝ) ∧ N < M_core ∧
    ∃ c_empty : Fin M_core, ∀ i : Fin N, cellOf (x_tr i) ≠ c_empty := by
  have hdiam_inf : ∀ x y : Fin d → ℝ, (∀ a, 0 ≤ x a ∧ x a ≤ R_par) →
      (∀ a, 0 ≤ y a ∧ y a ≤ R_par) → cellOf x = cellOf y → ∀ a, |x a - y a| ≤ δ_par :=
    fun x y hx hy hcell a => by
      have hsq : (x a - y a) ^ 2 ≤ vecNormSq (x - y) :=
        Finset.single_le_sum (f := fun b : Fin d => (x b - y b) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      exact (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq : |x a - y a| ≤ vecNorm (x - y)).trans
        (hdiam_l2 x y hx hy hcell)
  have hvol := contrast_volume_cell_lower_bound hR hδ cellOf hdiam_inf
  have hNM : N < M_core := by exact_mod_cast lt_of_lt_of_le hN_small hvol
  have hex_empty : ∃ c_empty : Fin M_core, ∀ i : Fin N, cellOf (x_tr i) ≠ c_empty := by
    by_contra hall; push Not at hall
    have hle : M_core ≤ N := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_surjective (fun i : Fin N => cellOf (x_tr i)) hall
    omega
  exact ⟨hvol, hNM, hex_empty⟩

/-- **Curse-Return Composed Non-Transfer Converse (`r_contrast = d`)**. -/
theorem curse_return_composed_non_transfer_converse
    {d M_core N N_test C : ℕ} {R_par δ_par : ℝ}
    (hR : 0 < R_par) (hδ : 0 < δ_par) (hN_test : 0 < N_test) (hC : 0 < C)
    (cellOf : (Fin d → ℝ) → Fin M_core)
    (hdiam_l2 : ∀ x y : Fin d → ℝ, (∀ a, 0 ≤ x a ∧ x a ≤ R_par) →
      (∀ a, 0 ≤ y a ∧ y a ≤ R_par) → cellOf x = cellOf y → vecNorm (x - y) ≤ δ_par)
    (hN_small : (N : ℝ) < (R_par / δ_par) ^ d) (x_tr : Fin N → Fin d → ℝ)
    {X M₁ : Type*} [AddCommGroup X] [Fintype M₁]
    (L₁ : X →+ (M₁ → ℝ)) (b₁ : M₁ → ℝ) (upper : (M₁ → ℝ) → (Fin C → ℝ)) {G : ℝ}
    (hupper : ∀ u' u : M₁ → ℝ, ∑ c : Fin C, |upper u' c - upper u c| ≤ G * ∑ j : M₁, |u' j - u j|)
    (x_tr_a x_tr_b x_test_a x_test_b : X) (y_a y_b : Fin C) (hy_ne : y_a ≠ y_b) {γ₀ : ℝ}
    (htr_a : HasClassMargin (compModel L₁ b₁ upper x_tr_a) y_a γ₀)
    (htr_b : HasClassMargin (compModel L₁ b₁ upper x_tr_b) y_b γ₀)
    (hblind : ∀ j : M₁, L₁ (x_test_b - x_test_a) j = 0)
    (Act : OrderKJetMotherWavelet) (b_spk : Fin C → ℝ) (α_spk : Fin N → Fin C → ℝ)
    (dist_spk : Fin N → X → ℝ) {A_max R_sep : ℝ} (hA : 0 ≤ A_max) (hR_sep : Act.Z_tail ≤ R_sep)
    (hα : ∀ (i : Fin N) (c : Fin C), |α_spk i c| ≤ A_max)
    (hsep_a : ∀ i : Fin N, R_sep ≤ |dist_spk i x_test_a|) (hsep_b : ∀ i : Fin N, R_sep ≤ |dist_spk i x_test_b|)
    (F_test : ℕ → Matrix (Fin N_test) (Fin C) ℝ) :
    let f_comp := compModel L₁ b₁ upper
    let f_spk := spikeMemorizer (jetK Act.σ Act.h Act.k_star) b_spk α_spk dist_spk
    ((R_par / δ_par) ^ d ≤ (M_core : ℝ) ∧ N < M_core ∧
      ∃ c_empty : Fin M_core, ∀ i : Fin N, cellOf (x_tr i) ≠ c_empty) ∧
    (f_comp x_test_a = f_comp x_test_b ∧
      min (f_comp x_test_a y_a - f_comp x_test_a y_b) (f_comp x_test_b y_b - f_comp x_test_b y_a) ≤ 0 ∧
      (marginErrInd (f_comp x_test_a) y_a 0 = 1 ∨ marginErrInd (f_comp x_test_b) y_b 0 = 1) ∧
      (γ₀ ≤ (f_comp x_tr_a y_a - f_comp x_tr_a y_b) - (f_comp x_test_a y_a - f_comp x_test_a y_b) ∨
        γ₀ ≤ (f_comp x_tr_b y_b - f_comp x_tr_b y_a) - (f_comp x_test_b y_b - f_comp x_test_b y_a))) ∧
    (min (f_spk x_test_a y_a - f_spk x_test_a y_b) (f_spk x_test_b y_b - f_spk x_test_b y_a) ≤
        2 * (N : ℝ) * A_max * Act.φ_tail R_sep ∧
      (Act.φ_tail R_sep ≤ 0 →
        marginErrInd (f_spk x_test_a) y_a 0 = 1 ∨ marginErrInd (f_spk x_test_b) y_b 0 = 1)) ∧
    (∀ t : ℕ, Real.log (C : ℝ) ≤ (1 / ((C : ℝ) ^ N_test)) *
      ∑ y_test : LabelAssignment N_test C, multiclassCELoss (F_test t) y_test) ∧
    ((∀ {γ_tr : ℝ}, 0 < γ_tr →
      let ν : Bool → ℝ := fun b => if b = true then 1 else 0
      let f_w : Bool → Bool → ℝ := fun x c =>
        if x = false then (if c = false then γ_tr else 0) else (if c = true then γ_tr else 0)
      ∑ x' : Bool, ν x' * marginErrInd (f_w x') false 0 = 1) ∧
     (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
        {R : ℕ} (V : Fin (R + 1) → Submodule ℝ H), Monotone V →
        ∀ (lam : Fin (R + 1) → ℝ), lam 0 = 0 → StrictMono lam →
        ∀ (r0 r1 : Fin (R + 1)) (y : H) (δ : ℝ), r0 < r1 → 0 < δ →
        δ ≤ ‖Paper.Definition.ModelAxioms.M1_RedundantJetFiber.bandProj V r1 y‖ ^ 2 →
        lam r1 * δ ≤ treeDirichlet V lam y ∧ lam r0 * δ < lam r1 * δ)) := by
  have hstarv := starved_cell_of_full_dim_contrast hR hδ cellOf hdiam_l2 hN_small x_tr
  have hcomp := general_bias_idiosyncratic_memorization_non_transfer L₁ b₁ upper hupper
    x_tr_a x_tr_b x_test_a x_test_b y_a y_b hy_ne htr_a htr_b hblind
  have hspk := localized_kernel_spike_memorization_non_transfer Act b_spk α_spk dist_spk
    x_test_a x_test_b y_a y_b hy_ne hA hR_sep hα hsep_a hsep_b
  refine ⟨hstarv, hcomp,
    ⟨by simpa [Fintype.card_fin] using hspk.1, fun hφ => (hspk.2 hφ).2⟩,
    fun t => random_label_all_step_unseen_test_ce_loss_ge_log_card hN_test hC F_test t,
    ⟨fun hγ => (hollow_valley_starved_pocket_non_transfer_witness hγ).2.2.2.2.2.2,
     fun V hV_mono lam hlam0 hlam_strict r0 r1 y δ hlt hδp hδle =>
       (label_bundling_quotient_dirichlet_and_cutoff V hV_mono lam hlam0 hlam_strict ⊥ (fun _ => 0)).2.2.2
         r0 r1 y δ hlt hδp hδle⟩⟩

/-! ## Section 2 — Exact Boolean Hypercube `{±1}^d` Hamming Laplacian Eigenfunction Identity -/

/-- Boolean hypercube `{±1}^d` Hamming adjacency matrix `A_cube(x, x') = 1{d_H(x, x') = 1}`. -/
def hammingAdj (d : ℕ) : Matrix (Fin d → Bool) (Fin d → Bool) ℝ :=
  Matrix.of fun x x' => if ∃ a : Fin d, x' = flipAt a x then 1 else 0

/-- Normalized symmetric Hamming Laplacian `L_sym = I - (1 / d) A_cube` on `{±1}^d`. -/
def hammingLapSym (d : ℕ) : Matrix (Fin d → Bool) (Fin d → Bool) ℝ :=
  (1 : Matrix (Fin d → Bool) (Fin d → Bool) ℝ) - (1 / (d : ℝ)) • hammingAdj d

/-- Normalized Data-Laplacian roughness `D_Lap(f) = ⟨f, L_sym f⟩ / (2 * ‖f‖₂²)` (`lam_max = 2`). -/
def hypercubeDLap {d : ℕ} (f : (Fin d → Bool) → ℝ) : ℝ :=
  dotProduct f (hammingLapSym d *ᵥ f) / (2 * dotProduct f f)

private lemma flipAt_inj {d : ℕ} (x : Fin d → Bool) :
    Function.Injective (fun a : Fin d => flipAt a x) := fun a b hab => by
  by_contra hne
  have hval := congrFun hab a
  change (if a = a then !(x a) else x a) = (if a = b then !(x a) else x a) at hval
  simp [hne] at hval

/-- Exact neighbor-sum evaluation `(A_cube *ᵥ f) x = ∑ a : Fin d, f (flipAt a x)`. -/
lemma hammingAdj_mulVec {d : ℕ} (f : (Fin d → Bool) → ℝ) (x : Fin d → Bool) :
    (hammingAdj d *ᵥ f) x = ∑ a : Fin d, f (flipAt a x) := by
  simp only [Matrix.mulVec, dotProduct, hammingAdj, Matrix.of_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun a : Fin d => flipAt a x)))]
  · rw [Finset.sum_image fun a _ b _ hab => flipAt_inj x hab]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hex : ∃ b : Fin d, flipAt a x = flipAt b x := ⟨a, rfl⟩
    simp [hex]
  · intro x' _ hx'
    have hno : ¬ ∃ a : Fin d, x' = flipAt a x := fun ⟨a, ha⟩ =>
      hx' (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha.symm⟩)
    simp [hno]

/-- Exact eigenfunction identity: `L_sym *ᵥ y_S = (2 |S| / d) • y_S` for every `S ⊆ Fin d`. -/
lemma hammingLapSym_mulVec_subsetParity {d : ℕ} (hd : 0 < d) (S : Finset (Fin d)) :
    hammingLapSym d *ᵥ subsetParity S = ((2 * (S.card : ℝ)) / (d : ℝ)) • subsetParity S := by
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  ext x
  simp only [hammingLapSym, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hammingAdj_mulVec]
  have hsum : ∑ a : Fin d, subsetParity S (flipAt a x) =
      ((d : ℝ) - 2 * (S.card : ℝ)) * subsetParity S x := by
    simp_rw [subsetParity_flipAt]; rw [← Finset.sum_add_sum_compl S]
    have h1 : ∑ a ∈ S, (if a ∈ S then -subsetParity S x else subsetParity S x) =
        -((S.card : ℝ) * subsetParity S x) := by
      rw [Finset.sum_congr rfl (g := fun _ => -subsetParity S x) fun a ha => by simp [ha],
        Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : ∑ a ∈ Sᶜ, (if a ∈ S then -subsetParity S x else subsetParity S x) =
        ((d : ℝ) - (S.card : ℝ)) * subsetParity S x := by
      rw [Finset.sum_congr rfl (g := fun _ => subsetParity S x) fun a ha => by simp [Finset.mem_compl.mp ha],
        Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin,
        Nat.cast_sub (by simpa [Fintype.card_fin] using Finset.card_le_univ S)]
    rw [h1, h2]; ring
  rw [hsum]; field_simp [hd_ne]; ring

/-- Exact spectral Rayleigh bracket `0 ≤ ⟨f, L_sym f⟩ ≤ 2 ‖f‖₂²` (proving `lam_max = 2`). -/
theorem hammingLapSym_rayleigh_bounds {d : ℕ} (hd : 0 < d) (f : (Fin d → Bool) → ℝ) :
    dotProduct f (hammingLapSym d *ᵥ f) =
      (1 / (2 * (d : ℝ))) * ∑ x : Fin d → Bool, ∑ a : Fin d, (f x - f (flipAt a x)) ^ 2 ∧
    0 ≤ dotProduct f (hammingLapSym d *ᵥ f) ∧
    dotProduct f (hammingLapSym d *ᵥ f) ≤ 2 * dotProduct f f := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hcross : ∑ x : Fin d → Bool, f x * (hammingLapSym d *ᵥ f) x =
      dotProduct f f - (1 / (d : ℝ)) * ∑ x : Fin d → Bool, ∑ a : Fin d, f x * f (flipAt a x) := by
    simp only [hammingLapSym, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hammingAdj_mulVec, mul_sub, Finset.sum_sub_distrib, dotProduct]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2cross : ∑ x : Fin d → Bool, ∑ a : Fin d, 2 * f x * f (flipAt a x) =
      2 * ∑ x : Fin d → Bool, ∑ a : Fin d, f x * f (flipAt a x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hsq_sum : ∑ x : Fin d → Bool, ∑ _a : Fin d, (f x) ^ 2 = (d : ℝ) * dotProduct f f := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; simp [dotProduct, sq]
  have hfl_sum : ∑ x : Fin d → Bool, ∑ a : Fin d, (f (flipAt a x)) ^ 2 = (d : ℝ) * dotProduct f f := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ a : Fin d, ∑ x : Fin d → Bool, (f (flipAt a x)) ^ 2 = dotProduct f f from
      fun a => by rw [Equiv.sum_comp (flipAt a) (fun x => (f x) ^ 2)]; simp only [dotProduct, sq]]
    simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  have hdiff_sum : ∑ x : Fin d → Bool, ∑ a : Fin d, (f x - f (flipAt a x)) ^ 2 =
      2 * (d : ℝ) * dotProduct f f - 2 * ∑ x : Fin d → Bool, ∑ a : Fin d, f x * f (flipAt a x) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsq_sum, hfl_sum, h2cross]; ring
  have hsum_sum : ∑ x : Fin d → Bool, ∑ a : Fin d, (f x + f (flipAt a x)) ^ 2 =
      2 * (d : ℝ) * dotProduct f f + 2 * ∑ x : Fin d → Bool, ∑ a : Fin d, f x * f (flipAt a x) := by
    simp_rw [add_sq, Finset.sum_add_distrib, hsq_sum, hfl_sum, h2cross]; ring
  have hdir_eq : dotProduct f (hammingLapSym d *ᵥ f) =
      (1 / (2 * (d : ℝ))) * ∑ x : Fin d → Bool, ∑ a : Fin d, (f x - f (flipAt a x)) ^ 2 := by
    change ∑ x : Fin d → Bool, f x * (hammingLapSym d *ᵥ f) x = _; rw [hcross, hdiff_sum]; field_simp [hd_ne]
  have hgap : 2 * dotProduct f f - dotProduct f (hammingLapSym d *ᵥ f) =
      (1 / (2 * (d : ℝ))) * ∑ x : Fin d → Bool, ∑ a : Fin d, (f x + f (flipAt a x)) ^ 2 := by
    change 2 * dotProduct f f - ∑ x : Fin d → Bool, f x * (hammingLapSym d *ᵥ f) x = _; rw [hcross, hsum_sum]; field_simp [hd_ne]; ring
  have hnn : 0 ≤ dotProduct f (hammingLapSym d *ᵥ f) := by
    rw [hdir_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hub : dotProduct f (hammingLapSym d *ᵥ f) ≤ 2 * dotProduct f f := by
    have hadd_nn : 0 ≤ ∑ x : Fin d → Bool, ∑ a : Fin d, (f x + f (flipAt a x)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [mul_nonneg (show (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) by positivity) hadd_nn]
  exact ⟨hdir_eq, hnn, hub⟩

/-- **Exact Boolean Hypercube `D_Lap(y_{S^*}) = k / d` Identity & Full-Parity `D_Lap(y_{[d]}) = 1`**. -/
theorem hypercube_hamming_laplacian_dLap_subsetParity {d : ℕ} (hd : 0 < d) (S : Finset (Fin d)) :
    hammingLapSym d *ᵥ subsetParity S = ((2 * (S.card : ℝ)) / (d : ℝ)) • subsetParity S ∧
    dotProduct (subsetParity S) (hammingLapSym d *ᵥ subsetParity S) =
      ((2 * (S.card : ℝ)) / (d : ℝ)) * (2 : ℝ) ^ d ∧
    hypercubeDLap (subsetParity S) = (S.card : ℝ) / (d : ℝ) ∧
    hypercubeDLap (subsetParity (Finset.univ : Finset (Fin d))) = 1 ∧
    hypercubeDLap (boolParity (d := d)) = 1 := by
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have h2d_ne : ((2 : ℝ) ^ d) ≠ 0 := pow_ne_zero d (by norm_num)
  have hnorm : ∀ T : Finset (Fin d), dotProduct (subsetParity T) (subsetParity T) = (2 : ℝ) ^ d := fun T => by
    simp only [dotProduct, ← sq, subsetParity_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hdir : ∀ T : Finset (Fin d), dotProduct (subsetParity T) (hammingLapSym d *ᵥ subsetParity T) =
      ((2 * (T.card : ℝ)) / (d : ℝ)) * (2 : ℝ) ^ d := fun T => by
    rw [hammingLapSym_mulVec_subsetParity hd T, dotProduct_smul, smul_eq_mul, hnorm T]
  have hdLap : ∀ T : Finset (Fin d), hypercubeDLap (subsetParity T) = (T.card : ℝ) / (d : ℝ) := fun T => by
    unfold hypercubeDLap; rw [hdir T, hnorm T]; field_simp [hd_ne, h2d_ne]
  have huniv : hypercubeDLap (subsetParity (Finset.univ : Finset (Fin d))) = 1 := by
    rw [hdLap Finset.univ, Finset.card_univ, Fintype.card_fin, div_self hd_ne]
  exact ⟨hammingLapSym_mulVec_subsetParity hd S, hdir S, hdLap S, huniv,
    by simpa only [show (boolParity (d := d)) = subsetParity Finset.univ from rfl] using huniv⟩

/-- Exact Walsh-basis sync with `multivalley_weighted_cluster_eigenspace_lower_bound`. -/
theorem hypercube_walsh_spectral_markov_sync {d : ℕ} (hd : 0 < d) (S : Finset (Fin d))
    (k_cut : ℕ) (hk_cut : 0 < k_cut) (hk_le : k_cut ≤ d) :
    let N := Fintype.card (Fin d → Bool)
    let eV : (Fin d → Bool) ≃ Fin N := Fintype.equivFin (Fin d → Bool)
    let eS : Finset (Fin d) ≃ Fin N := (Fintype.equivFin (Finset (Fin d))).trans (finCongr (by simp [N]))
    let U : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun i j => (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * subsetParity (eS.symm j) (eV.symm i)
    let lam : Fin N → ℝ := fun j => 2 * ((eS.symm j).card : ℝ) / (d : ℝ)
    let S_cluster : Finset (Fin N) := Finset.univ.filter (fun j => (eS.symm j).card < k_cut)
    let π : Fin N → ℝ := fun _ => ((2 : ℝ) ^ d)⁻¹
    let Y : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun i _ => subsetParity S (eV.symm i)
    let Y_tilde : Matrix (Fin N) (Fin 1) ℝ := Matrix.diagonal (fun i => Real.sqrt (π i)) * Y
    let L_sym : Matrix (Fin N) (Fin N) ℝ := U * Matrix.diagonal lam * Uᵀ
    let P_cluster : Matrix (Fin N) (Fin N) ℝ :=
      U * Matrix.diagonal (fun j : Fin N => if j ∈ S_cluster then (1 : ℝ) else 0) * Uᵀ
    let D_Lap : ℝ := Matrix.trace (Y_tildeᵀ * L_sym * Y_tilde) /
      (2 * ∑ i : Fin N, π i * ∑ c : Fin 1, (Y i c) ^ 2)
    Uᵀ * U = 1 ∧ D_Lap = (S.card : ℝ) / (d : ℝ) ∧
    1 - (2 / (2 * (k_cut : ℝ) / (d : ℝ))) * ((S.card : ℝ) / (d : ℝ)) ≤
      frobSq (P_cluster * Y_tilde) / (∑ i : Fin N, π i * ∑ c : Fin 1, (Y i c) ^ 2) := by
  intro N eV eS U lam S_cluster π Y Y_tilde L_sym P_cluster D_Lap
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
  have hsq_inv : ((Real.sqrt ((2 : ℝ) ^ d))⁻¹) ^ 2 = ((2 : ℝ) ^ d)⁻¹ := by rw [inv_pow, Real.sq_sqrt h2d_pos.le]
  have hU_ortho : Uᵀ * U = 1 := by
    ext j₁ j₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    simp_rw [show ∀ i : Fin N, ((Real.sqrt ((2 : ℝ) ^ d))⁻¹ * subsetParity (eS.symm j₁) (eV.symm i)) *
        ((Real.sqrt ((2 : ℝ) ^ d))⁻¹ * subsetParity (eS.symm j₂) (eV.symm i)) =
        ((2 : ℝ) ^ d)⁻¹ * (subsetParity (eS.symm j₁) (eV.symm i) * subsetParity (eS.symm j₂) (eV.symm i)) from
      fun _ => by rw [← hsq_inv]; ring, ← Finset.mul_sum]
    rw [Equiv.sum_comp eV.symm (fun x => subsetParity (eS.symm j₁) x * subsetParity (eS.symm j₂) x),
      subsetParity_orthonormal]; simp [eS.symm.injective.eq_iff]
  have hY_sum : ∑ i : Fin N, π i * ∑ c : Fin 1, (Y i c) ^ 2 = 1 := by
    have hN_card : (N : ℝ) = (2 : ℝ) ^ d := by dsimp [N]; simp [Fintype.card_fin]
    simp only [Y, Matrix.of_apply, subsetParity_sq, π, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, mul_one, hN_card]
    exact mul_inv_cancel₀ h2d_pos.ne'
  have hUY : Uᵀ * Y_tilde = Matrix.of fun j (_ : Fin 1) => if j = eS S then 1 else 0 := by
    ext j c; fin_cases c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Y_tilde, Y, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.of_apply, π, Real.sqrt_inv]
    simp_rw [show ∀ i : Fin N, (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * subsetParity (eS.symm j) (eV.symm i) *
        ((Real.sqrt ((2 : ℝ) ^ d))⁻¹ * subsetParity S (eV.symm i)) =
        ((2 : ℝ) ^ d)⁻¹ * (subsetParity (eS.symm j) (eV.symm i) * subsetParity S (eV.symm i)) from
      fun _ => by rw [← hsq_inv]; ring, ← Finset.mul_sum]
    rw [Equiv.sum_comp eV.symm (fun x => subsetParity (eS.symm j) x * subsetParity S x),
      subsetParity_orthonormal]; simp [Equiv.symm_apply_eq]
  have hDLap_eq : D_Lap = (S.card : ℝ) / (d : ℝ) := by
    dsimp [D_Lap]; rw [hY_sum, mul_one]
    have hprod : Y_tildeᵀ * L_sym * Y_tilde = (Uᵀ * Y_tilde)ᵀ * (Matrix.diagonal lam * (Uᵀ * Y_tilde)) := by
      dsimp [L_sym]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hprod, hUY]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.of_apply]
    rw [Finset.sum_eq_single (eS S)]
    · simp only [↓reduceIte, mul_one, one_mul, lam, Equiv.symm_apply_apply]; field_simp [hd_pos.ne']
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ (eS S)) h
  have hmarkov := multivalley_weighted_cluster_eigenspace_lower_bound U lam S_cluster π Y
    (lam_C := 2 * (k_cut : ℝ) / (d : ℝ)) (lam_max := 2) hU_ortho
    (div_pos (mul_pos two_pos (Nat.cast_pos.mpr hk_cut)) hd_pos)
    (by rw [div_le_iff₀ hd_pos]; have hk_r : (k_cut : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk_le
        linarith)
    (fun _ => div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hd_pos.le)
    (fun j => by
      dsimp [lam]; rw [div_le_iff₀ hd_pos]
      have hc : ((eS.symm j).card : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ (eS.symm j))
      linarith)
    (fun j hj => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (by simpa [S_cluster] using hj : k_cut ≤ (eS.symm j).card)) (by norm_num)) hd_pos.le)
    (fun _ => inv_pos.mpr h2d_pos) (by rw [hY_sum]; norm_num)
  refine ⟨hU_ortho, hDLap_eq, ?_⟩
  have hbd := hmarkov.2.2; rwa [show Matrix.trace (Y_tildeᵀ * L_sym * Y_tilde) /
      (2 * ∑ i : Fin N, π i * ∑ c : Fin 1, (Y i c) ^ 2) = (S.card : ℝ) / (d : ℝ) from hDLap_eq] at hbd

/-! ## Section 3 — Exact Valley Contrast Matrix `X_val(π)` Dichotomy (`k ≥ 2` vs. `k = 1`) -/

/-- Class-conditional valley centroid `μ_±(S) = 𝔼_{Unif}[x | y_S(x) = ±1]` on `{±1}^d`. -/
def parityClassCentroid {d : ℕ} (S : Finset (Fin d)) (sign : ℝ) : Fin d → ℝ :=
  fun a => ((2 : ℝ) ^ (d - 1))⁻¹ *
    ∑ x ∈ Finset.univ.filter (fun x : Fin d → Bool => subsetParity S x = sign), sgnBool (x a)

/-- Valley contrast matrix `X_val(π) ∈ ℝ^{d × 1}` for binary parity `y_S` under uniform `π`:
`(X_val(π))_{a, 0} = 𝔼_π[y_S(x) x_a] = (1/2) (μ_+(S)_a - μ_-(S)_a)`. -/
def hypercubeValleyContrast {d : ℕ} (S : Finset (Fin d)) : Matrix (Fin d) (Fin 1) ℝ :=
  Matrix.of fun a _ => ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, subsetParity S x * sgnBool (x a)

/-- Exact centroid identity for every nonempty parity `S`: `μ_+(S) = -μ_-(S) = X_val(π)`. -/
lemma parityClassCentroid_eq_valleyContrast {d : ℕ} {S : Finset (Fin d)} (hS : S.Nonempty) :
    (∀ a : Fin d, parityClassCentroid S 1 a = hypercubeValleyContrast S a 0) ∧
    (∀ a : Fin d, parityClassCentroid S (-1) a = -hypercubeValleyContrast S a 0) ∧
    (∀ a : Fin d, (1 / 2 : ℝ) * (parityClassCentroid S 1 a - parityClassCentroid S (-1) a) =
      hypercubeValleyContrast S a 0) := by
  have hd_pos : 1 ≤ d := by obtain ⟨a, _⟩ := hS; exact Nat.succ_le_of_lt (Fin.pos a)
  have h2pow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  have hsum_sgn : ∀ a : Fin d, ∑ x : Fin d → Bool, sgnBool (x a) = 0 := fun a => by
    have hcomp := Equiv.sum_comp (flipAt a) (fun x => sgnBool (x a))
    have hneg : ∑ x : Fin d → Bool, sgnBool (flipAt a x a) = -∑ x : Fin d → Bool, sgnBool (x a) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
      change sgnBool (if a = a then !(x a) else x a) = -sgnBool (x a)
      simp only [↓reduceIte]; cases x a <;> norm_num [sgnBool]
    linarith
  have hvals : ∀ x : Fin d → Bool, subsetParity S x = 1 ∨ subsetParity S x = -1 :=
    fun x => sq_eq_one_iff.mp (subsetParity_sq S x)
  have h1 : ∀ a : Fin d, parityClassCentroid S 1 a = hypercubeValleyContrast S a 0 := fun a => by
    unfold parityClassCentroid hypercubeValleyContrast; simp only [Matrix.of_apply]; rw [Finset.sum_filter]
    simp_rw [show ∀ x, (if subsetParity S x = 1 then sgnBool (x a) else 0) =
        (1 / 2 : ℝ) * (sgnBool (x a) + subsetParity S x * sgnBool (x a)) from fun x => by
      rcases hvals x with h | h <;> (rw [h]; norm_num; try ring),
      ← Finset.mul_sum, Finset.sum_add_distrib, hsum_sgn a, zero_add]; rw [h2pow, mul_inv]; ring
  have h2 : ∀ a : Fin d, parityClassCentroid S (-1) a = -hypercubeValleyContrast S a 0 := fun a => by
    unfold parityClassCentroid hypercubeValleyContrast; simp only [Matrix.of_apply]; rw [Finset.sum_filter]
    simp_rw [show ∀ x, (if subsetParity S x = -1 then sgnBool (x a) else 0) =
        (1 / 2 : ℝ) * (sgnBool (x a) - subsetParity S x * sgnBool (x a)) from fun x => by
      rcases hvals x with h | h <;> (rw [h]; norm_num; try ring),
      ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_sgn a, zero_sub, mul_neg]; rw [h2pow, mul_inv]; ring
  exact ⟨h1, h2, fun a => by rw [h1 a, h2 a]; ring⟩

/-- **Exact Valley Contrast Matrix `X_val(π)` Dichotomy (`k ≥ 2` Collapse vs. `k = 1` Unit Floor)**:
1. For every `k ≥ 2` (`2 ≤ S.card`): `X_val(π) = 0`, `μ_±(S) = 0`, `X_val(π)ᵀ * X_val(π) = 0`,
   and `∀ v, vecNorm (X_val(π) *ᵥ v) = 0`.
2. For every `k = 1` (`S.card = 1`, `S = {a_star}`): `X_val(π) = e_{a_star}`,
   `X_val(π)ᵀ * X_val(π) = 1`, `∀ v, vecNorm (X_val(π) *ᵥ v) = 1 * vecNorm v`, and
   `vecNorm (X_val(π) *ᵥ (fun _ => 1)) = 1` (exact `σ_min(X_val(π)) = 1`). -/
theorem hypercube_valley_contrast_dichotomy {d : ℕ} :
    (∀ S : Finset (Fin d), 2 ≤ S.card →
      hypercubeValleyContrast S = 0 ∧ parityClassCentroid S 1 = 0 ∧
      parityClassCentroid S (-1) = 0 ∧ (hypercubeValleyContrast S)ᵀ * hypercubeValleyContrast S = 0 ∧
      (∀ v : Fin 1 → ℝ, vecNorm (hypercubeValleyContrast S *ᵥ v) = 0)) ∧
    (∀ S : Finset (Fin d), S.card = 1 →
      (∃ a_star : Fin d, S = {a_star} ∧
        hypercubeValleyContrast S = Matrix.of fun a _ => if a = a_star then 1 else 0) ∧
      (hypercubeValleyContrast S)ᵀ * hypercubeValleyContrast S = 1 ∧
      (∀ v : Fin 1 → ℝ, vecNorm (hypercubeValleyContrast S *ᵥ v) = 1 * vecNorm v) ∧
      vecNorm (hypercubeValleyContrast S *ᵥ (fun _ => 1)) = 1) := by
  refine ⟨fun S hS => ?_, fun S hS => ?_⟩
  · have hX0 : hypercubeValleyContrast S = 0 := by
      ext a c; simp only [hypercubeValleyContrast, Matrix.of_apply, Matrix.zero_apply]
      simp_rw [← subsetParity_singleton a]; rw [subsetParity_orthonormal]
      have hne : S ≠ {a} := fun heq => by
        have hc : S.card = 1 := by rw [heq, Finset.card_singleton]
        omega
      simp [hne]
    have hcent := parityClassCentroid_eq_valleyContrast (Finset.card_pos.mp (by omega : 0 < S.card))
    exact ⟨hX0, funext fun a => by rw [hcent.1 a, hX0]; rfl,
      funext fun a => by rw [hcent.2.1 a, hX0]; simp, by rw [hX0]; simp,
      fun v => by rw [hX0, Matrix.zero_mulVec]; simp [vecNorm, vecNormSq]⟩
  · obtain ⟨a_star, rfl⟩ := Finset.card_eq_one.mp hS
    have hXeq : hypercubeValleyContrast {a_star} =
        Matrix.of fun a (_ : Fin 1) => if a = a_star then 1 else 0 := by
      ext a c; simp only [hypercubeValleyContrast, Matrix.of_apply]
      simp_rw [← subsetParity_singleton a]; rw [subsetParity_orthonormal]
      by_cases h : a = a_star
      · subst h; simp
      · simp [h, Ne.symm h]
    have hgram : (hypercubeValleyContrast {a_star})ᵀ * hypercubeValleyContrast {a_star} = 1 := by
      rw [hXeq]; ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    have hnorm : ∀ v : Fin 1 → ℝ, vecNorm (hypercubeValleyContrast {a_star} *ᵥ v) = 1 * vecNorm v := fun v => by
      rw [hXeq, one_mul]; unfold vecNorm vecNormSq; congr 1
      simp_rw [show ∀ a : Fin d, ((Matrix.of fun a (_ : Fin 1) => if a = a_star then (1 : ℝ) else 0) *ᵥ v) a =
          if a = a_star then v 0 else 0 from fun a => by simp [Matrix.mulVec, dotProduct]]
      rw [Finset.sum_eq_single a_star]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ a_star) h
    exact ⟨⟨a_star, rfl, hXeq⟩, hgram, hnorm, by rw [hnorm]; simp [vecNorm, vecNormSq]⟩

end
end
end Paper.Chapters.Ch16b_DimensionalCollapse.CurseReturnConverse
