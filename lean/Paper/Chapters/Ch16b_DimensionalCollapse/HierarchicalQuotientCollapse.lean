module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Chapters.Ch09_DataLaplacians.DataDAGLabelBundling
public import Paper.Chapters.Ch16b_DimensionalCollapse.CylindricalCollapse
public import Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.ScaleInvariantSNR
public import Paper.Library.CoherentFitting.RatchetEnclosure.Wall2.ReadoutAlignment

/-!
# `Paper.Chapters.Ch16b_DimensionalCollapse.HierarchicalQuotientCollapse`

Stage-2 Hierarchical Quotient Collapse (`d → r_low → r_factor → C`, `M_final = C`), chaining
cleanly after Stage-1 `CylindricalCollapse` (`r_contrast = C - 1 ≤ r_factor ≤ r_low ≤ d`,
preserving all `r_factor` hierarchical factors with zero `r_task` symbol overload):
1. Flat product vs. chain-quotient (`S_max * ∑ M_ℓ`) and rooted tree-DAG (`(K - 1) * M_loc^b`)
   covering complexity, plus the unified `d → r_low → r_factor → C` collapse chain,
2. Re-export and composition of `DataDAGLabelBundling` spectral cutoff (`Q_r y = 0`),
3. Layer-wise quotient-error telescope `∑ Γ_{ℓ→L} ‖ε_{leak,ℓ}‖` with `Γ_{ℓ→L} ≤ c_trans^{L-ℓ}`
   (general `(L + 1)` and depth-free `c_trans < 1` geometric-series `L^2` ceilings),
4. Terminal `M_final = C` Chernoff good-coverage bound (reusing `chernoff_balanced_cell_coverage`)
   wired into `stopped_predictor_scale_invariant_snr_risk_ceiling` via
   `readout_alignment_margin_floor_of_loewner_sandwich` with explicit `0 < ρ_align_VH` guard.
-/

@[expose] public section
namespace Paper.Chapters.Ch16b_DimensionalCollapse.HierarchicalQuotientCollapse

open Matrix
open scoped BigOperators Matrix Classical
open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (gram pairing quadForm)
open Paper.Library.HarmonicLaplacian.DataAndPackets.TreeDAGFiltration
  (starProjection_eq_self_of_mem sum_bandProj_le_eq_starProjection)
open Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_add_le)
open Paper.Chapters.Ch16b_DimensionalCollapse.CylindricalCollapse
  (chernoff_balanced_cell_coverage)

export Paper.Chapters.Ch09_DataLaplacians.DataDAGLabelBundling
  (tree_like_dag_spectral_gap_and_collapse label_bundling_quotient_dirichlet_and_cutoff)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Flat Product vs. Chain / Tree-DAG Covering & `d → r_low → r_factor → C` Chain -/

/-- **Flat Product vs. Chain-Quotient Covering Complexity (`M_flat` vs `S_max * ∑ M_ℓ`)**. -/
theorem chain_quotient_vs_flat_product_covering
    {L : ℕ} (M S : Fin L → ℕ) {S_max M_min M_max : ℕ}
    (hS : ∀ ℓ : Fin L, S ℓ ≤ S_max) (hM_lo : ∀ ℓ : Fin L, M_min ≤ M ℓ)
    (hM_hi : ∀ ℓ : Fin L, M ℓ ≤ M_max) :
    Fintype.card (∀ ℓ : Fin L, Fin (M ℓ)) = ∏ ℓ : Fin L, M ℓ ∧
    ∑ ℓ : Fin L, S ℓ * M ℓ ≤ S_max * ∑ ℓ : Fin L, M ℓ ∧
    S_max * ∑ ℓ : Fin L, M ℓ ≤ S_max * L * M_max ∧
    M_min ^ L ≤ ∏ ℓ : Fin L, M ℓ ∧
    (S_max * L * M_max < M_min ^ L → S_max * ∑ ℓ : Fin L, M ℓ < ∏ ℓ : Fin L, M ℓ) := by
  have hcard : Fintype.card (∀ ℓ : Fin L, Fin (M ℓ)) = ∏ ℓ : Fin L, M ℓ := by
    simp [Fintype.card_pi, Fintype.card_fin]
  have hchain : ∑ ℓ : Fin L, S ℓ * M ℓ ≤ S_max * ∑ ℓ : Fin L, M ℓ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ℓ _ => Nat.mul_le_mul_right (M ℓ) (hS ℓ)
  have hsum_hi : S_max * ∑ ℓ : Fin L, M ℓ ≤ S_max * L * M_max := by
    have h1 : ∑ ℓ : Fin L, M ℓ ≤ L * M_max :=
      (Finset.sum_le_sum fun ℓ _ => hM_hi ℓ).trans_eq (by simp [Finset.sum_const, Fintype.card_fin])
    exact (Nat.mul_le_mul_left S_max h1).trans_eq (Nat.mul_assoc S_max L M_max).symm
  have hprod_lo : M_min ^ L ≤ ∏ ℓ : Fin L, M ℓ := by
    calc M_min ^ L = ∏ _ℓ : Fin L, M_min := by simp [Finset.prod_const, Fintype.card_fin]
      _ ≤ ∏ ℓ : Fin L, M ℓ := Finset.prod_le_prod fun ℓ _ => hM_lo ℓ
  exact ⟨hcard, hchain, hsum_hi, hprod_lo, fun hlt => lt_of_le_of_lt hsum_hi (lt_of_lt_of_le hlt hprod_lo)⟩

/-- **Rooted Tree-DAG Internal Merge-Node Count & Covering Complexity (`(K - 1) * M_loc^b` vs `M_loc^K`)**. -/
theorem tree_dag_vs_flat_product_covering
    {V : Type*} (I : Finset V) (fanin : V → ℕ) {K b M_loc : ℕ}
    (hbal : ∑ v ∈ I, fanin v = K + I.card - 1)
    (hfan2 : ∀ v ∈ I, 2 ≤ fanin v) (hbK : b ≤ K) :
    I.card ≤ K - 1 ∧
    ((∀ v ∈ I, fanin v = b) → 2 ≤ b → (b - 1) * I.card = K - 1) ∧
    I.card * M_loc ^ b ≤ (K - 1) * M_loc ^ b ∧
    M_loc ^ K = M_loc ^ (K - b) * M_loc ^ b ∧
    (0 < M_loc → K - 1 < M_loc ^ (K - b) →
      I.card * M_loc ^ b < M_loc ^ K ∧ (K - 1) * M_loc ^ b < M_loc ^ K) := by
  have h2N : 2 * I.card ≤ K + I.card - 1 := calc
    2 * I.card = ∑ _v ∈ I, 2 := by simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ v ∈ I, fanin v := Finset.sum_le_sum hfan2
      _ = K + I.card - 1 := hbal
  have hN_le : I.card ≤ K - 1 := by omega
  have hfact : M_loc ^ K = M_loc ^ (K - b) * M_loc ^ b := by rw [← pow_add, Nat.sub_add_cancel hbK]
  refine ⟨hN_le, fun hunif hb2 => ?_, Nat.mul_le_mul_right _ hN_le, hfact, fun hM hlt => ?_⟩
  · have hsum : b * I.card = K + I.card - 1 :=
      (by rw [Finset.sum_congr rfl hunif, Finset.sum_const, smul_eq_mul, mul_comm] : ∑ v ∈ I, fanin v = b * I.card).symm.trans hbal
    have hb_mul : (b - 1) * I.card + I.card = b * I.card := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * I.card + I.card = (b - 1 + 1) * I.card := by ring
        _ = b * I.card := by rw [this]
    omega
  · have hlt_tree : (K - 1) * M_loc ^ b < M_loc ^ K := by
      rw [hfact]; exact Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos hM)
    exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_right _ hN_le) hlt_tree, hlt_tree⟩

/-- **Unified Two-Stage Dimensional Collapse Chain (`d → r_low → r_factor → C`)**:
When `C - 1 ≤ r_factor ≤ r_low ≤ d`, Stage 1 removes `d - r_low` ambient dimensions onto `U_low`
without destroying the `r_factor - (C - 1)` intermediate hierarchical factors, and Stage 2 collapses
the remaining `B^{r_low}` cells down to `M_final = C`. -/
theorem two_stage_dimensional_collapse_chain
    {d r_low r_factor C : ℕ} {B : ℝ}
    (h1 : C - 1 ≤ r_factor) (h2 : r_factor ≤ r_low) (h3 : r_low ≤ d) (hB : 1 < B) :
    r_low = (C - 1) + (r_factor - (C - 1)) + (r_low - r_factor) ∧
    B ^ r_low * B ^ (d - r_low) = B ^ d ∧
    B ^ (C - 1) ≤ B ^ r_factor ∧ B ^ r_factor ≤ B ^ r_low ∧ B ^ r_low ≤ B ^ d ∧
    ((C : ℝ) < B ^ r_low → (C : ℝ) < B ^ d) := by
  have hle3 : B ^ r_low ≤ B ^ d := pow_le_pow_right₀ hB.le h3
  exact ⟨by omega, by rw [← pow_add, Nat.add_sub_of_le h3],
    pow_le_pow_right₀ hB.le h1, pow_le_pow_right₀ hB.le h2, hle3, fun hC => lt_of_lt_of_le hC hle3⟩

/-! ## Section 2 — Composed `DataDAGLabelBundling` Spectral Cutoff (`Q_r y = 0`) -/

/-- **Hierarchical Data-DAG Label Spectral Cutoff (`Q_r y = 0`) & Confluence-Stable Energy Ceiling**:
Composes `label_bundling_quotient_dirichlet_and_cutoff` and `tree_like_dag_spectral_gap_and_collapse`
from `Ch09_DataLaplacians/DataDAGLabelBundling` (zero duplication!). -/
theorem hierarchical_dag_label_spectral_cutoff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {R : ℕ} (V : Fin (R + 1) → Submodule ℝ H)
    (hV_mono : Monotone V) (hV_top : V (Fin.last R) = ⊤)
    (lam : Fin (R + 1) → ℝ) (hlam0 : lam 0 = 0) (hlam_strict : StrictMono lam)
    (V_y : Submodule ℝ H) (E_conf : H → ℝ) {ε : ℝ}
    (hconf : ∀ u : H, 0 ≤ E_conf u ∧ E_conf u ≤ ε * ‖u‖ ^ 2)
    (r0 : Fin (R + 1)) (hVy : V_y ≤ V r0) {y : H} (hy : y ∈ V_y) :
    (∀ r : Fin (R + 1), r0 < r → bandProj V r y = 0) ∧
    (∑ r ∈ Finset.univ.filter (fun r : Fin (R + 1) => r ≤ r0), bandProj V r y = y) ∧
    treeDirichlet V lam y ≤ lam r0 * ‖y - bandProj V 0 y‖ ^ 2 ∧
    treeDirichlet V lam y + E_conf y ≤ lam r0 * ‖y - bandProj V 0 y‖ ^ 2 + ε * ‖y‖ ^ 2 ∧
    (∀ γ : ℝ, E_gamma V_y (fun u => treeDirichlet V lam u + E_conf u) γ y =
      treeDirichlet V lam y + E_conf y) ∧
    (∀ (r : Fin (R + 1)) (u : H), bandProj V r u = u →
      (∀ r' : Fin (R + 1), r' ≠ r → bandProj V r' u = 0) ∧
      0 ≤ treeDirichlet V lam u ∧ treeDirichlet V lam u = lam r * ‖u‖ ^ 2 ∧
      lam r * ‖u‖ ^ 2 ≤ treeDirichlet V lam u + E_conf u ∧
      treeDirichlet V lam u + E_conf u ≤ (lam r + ε) * ‖u‖ ^ 2) ∧
    (∀ r r_next : Fin (R + 1), ε < lam r_next - lam r → lam r + ε < lam r_next) ∧
    (∀ r r_next : Fin (R + 1), r < r_next → lam r_next - lam r ≤ ε →
      let E_col : H → ℝ := fun v => ε * ‖bandProj V r v‖ ^ 2
      (∀ v : H, 0 ≤ E_col v ∧ E_col v ≤ ε * ‖v‖ ^ 2) ∧
      (∀ u : H, bandProj V r u = u → lam r_next * ‖u‖ ^ 2 ≤ treeDirichlet V lam u + E_col u) ∧
      (∀ w : H, bandProj V r_next w = w → treeDirichlet V lam w + E_col w = lam r_next * ‖w‖ ^ 2)) := by
  have hdag := tree_like_dag_spectral_gap_and_collapse V hV_mono hV_top lam hlam0 hlam_strict E_conf ε hconf
  have hbun := label_bundling_quotient_dirichlet_and_cutoff V hV_mono lam hlam0 hlam_strict V_y
    (fun u => treeDirichlet V lam u + E_conf u)
  obtain ⟨hcut, hdir_le⟩ := hbun.2.2.1 r0 hVy y hy
  have hrecon : ∑ r ∈ Finset.univ.filter (fun r : Fin (R + 1) => r ≤ r0), bandProj V r y = y := by
    rw [sum_bandProj_le_eq_starProjection V r0 y, starProjection_eq_self_of_mem (V r0) (hVy hy)]
  exact ⟨hcut, hrecon, hdir_le, add_le_add hdir_le (hconf y).2, (hbun.2.1 y).2 hy,
    hdag.1, hdag.2.1, hdag.2.2⟩

/-! ## Section 3 — Layer-Wise Quotient-Error Telescope & Terminal `M_final = C` Enclosure -/

/-- Depth-`ℓ` forward composition `h_{ℓ+1} = F_ℓ(h_ℓ)` from input `h₀`. -/
def layerChainEval {m : ℕ → ℕ} (F : ∀ ℓ : ℕ, (Fin (m ℓ) → ℝ) → (Fin (m (ℓ + 1)) → ℝ))
    (h₀ : Fin (m 0) → ℝ) : ∀ ℓ : ℕ, Fin (m ℓ) → ℝ
  | 0 => h₀
  | ℓ + 1 => F ℓ (layerChainEval F h₀ ℓ)

/-- Propagator gain `Γ_{ℓ→L} = ∏_{j ∈ [ℓ, L)} c_j` from layer `ℓ` to terminal layer `L`. -/
def stagePropagator (c : ℕ → ℝ) (ℓ L : ℕ) : ℝ := ∏ j ∈ Finset.Ico ℓ L, c j

/-- Layer-`ℓ` quotient leakage defect (`ℓ = 0`: `h₀ - h_quot 0`; `ℓ + 1`: `F ℓ (h_quot ℓ) - h_quot (ℓ + 1)`). -/
def quotientLeakDefect {m : ℕ → ℕ} {L : ℕ}
    (F : ∀ ℓ : ℕ, (Fin (m ℓ) → ℝ) → (Fin (m (ℓ + 1)) → ℝ))
    (h₀ : Fin (m 0) → ℝ) (h_quot : ∀ ℓ : Fin (L + 1), Fin (m ℓ.val) → ℝ) :
    ∀ ℓ : Fin (L + 1), Fin (m ℓ.val) → ℝ
  | ⟨0, _⟩ => h₀ - h_quot ⟨0, Nat.zero_lt_succ L⟩
  | ⟨ℓ + 1, hlt⟩ => F ℓ (h_quot ⟨ℓ, Nat.lt_of_succ_lt hlt⟩) - h_quot ⟨ℓ + 1, hlt⟩

private lemma geom_sum_rev_fin_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (L : ℕ) :
    ∑ ℓ : Fin (L + 1), r ^ (L - ℓ.val) ≤ 1 / (1 - r) := by
  have hmul : (1 - r) * ∑ ℓ : Fin (L + 1), r ^ (L - ℓ.val) = 1 - r ^ (L + 1) := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.sub_self, pow_zero]
      have hshift : ∑ ℓ : Fin (L + 1), r ^ (L + 1 - ℓ.castSucc.val) = r * ∑ ℓ : Fin (L + 1), r ^ (L - ℓ.val) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => ?_
        have hℓL : ℓ.val ≤ L := Nat.lt_succ_iff.mp ℓ.isLt
        rw [Fin.val_castSucc, show L + 1 - ℓ.val = (L - ℓ.val) + 1 by omega, pow_succ]; ring
      rw [hshift, mul_add, ← mul_assoc, mul_comm (1 - r) r, mul_assoc, ih]; ring
  rw [le_div_iff₀' (sub_pos.mpr hr1), hmul]; linarith [pow_nonneg hr0 (L + 1)]

/-- **Layer-Wise Quotient-Error Telescope (`∑ Γ_{ℓ→L} ‖ε_{leak,ℓ}‖`, `Γ_{ℓ→L} ≤ c_trans^{L-ℓ}`)**:
For depth-`L` composition `layerChainEval F h₀` against finite-depth quotient anchors `h_quot : ∀ ℓ : Fin (L + 1), ...`
with per-layer contraction `c : Fin L → ℝ`: yields exact propagator telescope, `Γ_{ℓ→L} ≤ c_trans^{L-ℓ}`,
general `(L + 1)` `L^2` ceiling, and depth-free geometric-series `L^2` ceiling when `0 ≤ c_trans < 1`. -/
theorem layerwise_quotient_error_telescope
    {m : ℕ → ℕ} (L : ℕ) (F : ∀ ℓ : ℕ, (Fin (m ℓ) → ℝ) → (Fin (m (ℓ + 1)) → ℝ))
    (h₀ : Fin (m 0) → ℝ) (h_quot : ∀ ℓ : Fin (L + 1), Fin (m ℓ.val) → ℝ) (c : Fin L → ℝ)
    (hc_nn : ∀ ℓ : Fin L, 0 ≤ c ℓ)
    (hstep : ∀ ℓ : Fin L,
      vecNorm (F ℓ.val (layerChainEval F h₀ ℓ.val) - F ℓ.val (h_quot ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩)) ≤
        c ℓ * vecNorm (layerChainEval F h₀ ℓ.val - h_quot ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩)) :
    let c_pad : ℕ → ℝ := fun j => if hj : j < L then c ⟨j, hj⟩ else 0
    let ε_leak := quotientLeakDefect F h₀ h_quot
    vecNorm (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) ≤
      ∑ ℓ : Fin (L + 1), stagePropagator c_pad ℓ.val L * vecNorm (ε_leak ℓ) ∧
    vecNormSq (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) ≤
      ((L : ℝ) + 1) * ∑ ℓ : Fin (L + 1), stagePropagator c_pad ℓ.val L ^ 2 * vecNormSq (ε_leak ℓ) ∧
    (∀ c_trans : ℝ, (∀ j : Fin L, c j ≤ c_trans) →
      (∀ ℓ : Fin (L + 1), stagePropagator c_pad ℓ.val L ≤ c_trans ^ (L - ℓ.val)) ∧
      vecNorm (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) ≤
        ∑ ℓ : Fin (L + 1), c_trans ^ (L - ℓ.val) * vecNorm (ε_leak ℓ) ∧
      (0 ≤ c_trans → c_trans < 1 →
        vecNormSq (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) ≤
          (1 / (1 - c_trans)) * ∑ ℓ : Fin (L + 1), c_trans ^ (L - ℓ.val) * vecNormSq (ε_leak ℓ))) := by
  intro c_pad ε_leak
  have hc_pad_nn : ∀ j, j < L → 0 ≤ c_pad j := fun j hj => by simp only [c_pad, hj, ↓reduceDIte]; exact hc_nn ⟨j, hj⟩
  have htele : ∀ K (hKL : K ≤ L), vecNorm (layerChainEval F h₀ K - h_quot ⟨K, Nat.lt_succ_of_le hKL⟩) ≤
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (L + 1) => ℓ.val ≤ K),
        stagePropagator c_pad ℓ.val K * vecNorm (ε_leak ℓ) := by
    intro K; induction K with
    | zero =>
      intro _
      have hfilt : Finset.univ.filter (fun ℓ : Fin (L + 1) => ℓ.val ≤ 0) = {⟨0, Nat.zero_lt_succ L⟩} := by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
      dsimp only [stagePropagator, layerChainEval, ε_leak, quotientLeakDefect]; simp
    | succ K ih =>
      intro hKL; have hK : K < L := Nat.lt_of_succ_le hKL
      let kF : Fin L := ⟨K, hK⟩
      have h1 : vecNorm (layerChainEval F h₀ (K + 1) - h_quot ⟨K + 1, Nat.lt_succ_of_le hKL⟩) ≤
          c kF * vecNorm (layerChainEval F h₀ K - h_quot ⟨K, Nat.lt_succ_of_le hK.le⟩) +
            vecNorm (ε_leak ⟨K + 1, Nat.lt_succ_of_le hKL⟩) := by
        rw [show layerChainEval F h₀ (K + 1) - h_quot ⟨K + 1, Nat.lt_succ_of_le hKL⟩ =
            (F K (layerChainEval F h₀ K) - F K (h_quot ⟨K, Nat.lt_succ_of_lt hK⟩)) + ε_leak ⟨K + 1, Nat.lt_succ_of_le hKL⟩ by
          dsimp [layerChainEval, ε_leak, quotientLeakDefect]; abel]
        exact (vecNorm_add_le _ _).trans (add_le_add (hstep kF) le_rfl)
      have h2 := mul_le_mul_of_nonneg_left (ih hK.le) (hc_nn kF)
      have hfilt_split : Finset.univ.filter (fun ℓ : Fin (L + 1) => ℓ.val ≤ K + 1) =
          insert ⟨K + 1, Nat.lt_succ_of_le hKL⟩ (Finset.univ.filter (fun ℓ : Fin (L + 1) => ℓ.val ≤ K)) := by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnotmem : (⟨K + 1, Nat.lt_succ_of_le hKL⟩ : Fin (L + 1)) ∉
          Finset.univ.filter (fun ℓ : Fin (L + 1) => ℓ.val ≤ K) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega
      have hpush : c kF * (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (L + 1) => ℓ.val ≤ K),
            stagePropagator c_pad ℓ.val K * vecNorm (ε_leak ℓ)) +
          vecNorm (ε_leak ⟨K + 1, Nat.lt_succ_of_le hKL⟩) =
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (L + 1) => ℓ.val ≤ K + 1),
            stagePropagator c_pad ℓ.val (K + 1) * vecNorm (ε_leak ℓ) := by
        rw [hfilt_split, Finset.sum_insert hnotmem, Finset.mul_sum, add_comm]
        rw [show stagePropagator c_pad (K + 1) (K + 1) * vecNorm (ε_leak ⟨K + 1, Nat.lt_succ_of_le hKL⟩) =
          vecNorm (ε_leak ⟨K + 1, Nat.lt_succ_of_le hKL⟩) by simp [stagePropagator]]
        congr 1; refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hℓK : ℓ.val ≤ K := (Finset.mem_filter.mp hℓ).2
        unfold stagePropagator
        rw [Finset.prod_Ico_succ_top hℓK c_pad, show c_pad K = c kF by simp only [c_pad, kF, hK, ↓reduceDIte]]; ring
      linarith
  have hteleL : vecNorm (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) ≤
      ∑ ℓ : Fin (L + 1), stagePropagator c_pad ℓ.val L * vecNorm (ε_leak ℓ) := by
    have hfilt_univ : Finset.univ.filter (fun ℓ : Fin (L + 1) => ℓ.val ≤ L) = Finset.univ := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact Nat.lt_succ_iff.mp ℓ.isLt
    simpa only [hfilt_univ] using htele L le_rfl
  have hsqL : vecNormSq (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) ≤
      ((L : ℝ) + 1) * ∑ ℓ : Fin (L + 1), stagePropagator c_pad ℓ.val L ^ 2 * vecNormSq (ε_leak ℓ) := by
    rw [← sq_vecNorm]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (L + 1))) (fun _ => (1 : ℝ))
      (fun ℓ => stagePropagator c_pad ℓ.val L * vecNorm (ε_leak ℓ))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
    refine ((pow_le_pow_left₀ (vecNorm_nonneg _) hteleL 2).trans hcs).trans_eq ?_
    push_cast; congr 1; exact Finset.sum_congr rfl fun ℓ _ => by rw [mul_pow, sq_vecNorm]
  refine ⟨hteleL, hsqL, fun c_trans hct => ?_⟩
  have hgam_le : ∀ ℓ : Fin (L + 1), stagePropagator c_pad ℓ.val L ≤ c_trans ^ (L - ℓ.val) := fun ℓ => by
    unfold stagePropagator
    calc ∏ j ∈ Finset.Ico ℓ.val L, c_pad j
        ≤ ∏ _j ∈ Finset.Ico ℓ.val L, c_trans := Finset.prod_le_prod₀
          (fun j hj => hc_pad_nn j (Finset.mem_Ico.mp hj).2)
          (fun j hj => by simp only [c_pad, (Finset.mem_Ico.mp hj).2, ↓reduceDIte]; exact hct ⟨j, (Finset.mem_Ico.mp hj).2⟩)
      _ = c_trans ^ (L - ℓ.val) := by simp
  have hct_tele : vecNorm (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) ≤
      ∑ ℓ : Fin (L + 1), c_trans ^ (L - ℓ.val) * vecNorm (ε_leak ℓ) :=
    hteleL.trans (Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_right (hgam_le ℓ) (vecNorm_nonneg _))
  refine ⟨hgam_le, hct_tele, fun hct0 hct1 => ?_⟩
  rw [← sq_vecNorm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (L + 1)))
    (fun ℓ => Real.sqrt (c_trans ^ (L - ℓ.val))) (fun ℓ => Real.sqrt (c_trans ^ (L - ℓ.val)) * vecNorm (ε_leak ℓ))
  have hlhs : ∑ ℓ : Fin (L + 1), Real.sqrt (c_trans ^ (L - ℓ.val)) * (Real.sqrt (c_trans ^ (L - ℓ.val)) * vecNorm (ε_leak ℓ)) =
      ∑ ℓ : Fin (L + 1), c_trans ^ (L - ℓ.val) * vecNorm (ε_leak ℓ) :=
    Finset.sum_congr rfl fun ℓ _ => by rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hct0 _)]
  have hr1 : ∑ ℓ : Fin (L + 1), Real.sqrt (c_trans ^ (L - ℓ.val)) ^ 2 = ∑ ℓ : Fin (L + 1), c_trans ^ (L - ℓ.val) :=
    Finset.sum_congr rfl fun ℓ _ => Real.sq_sqrt (pow_nonneg hct0 _)
  have hr2 : ∑ ℓ : Fin (L + 1), (Real.sqrt (c_trans ^ (L - ℓ.val)) * vecNorm (ε_leak ℓ)) ^ 2 =
      ∑ ℓ : Fin (L + 1), c_trans ^ (L - ℓ.val) * vecNormSq (ε_leak ℓ) :=
    Finset.sum_congr rfl fun ℓ _ => by rw [mul_pow, Real.sq_sqrt (pow_nonneg hct0 _), sq_vecNorm]
  rw [hlhs, hr1, hr2] at hcs
  exact ((pow_le_pow_left₀ (vecNorm_nonneg _) hct_tele 2).trans hcs).trans
    (mul_le_mul_of_nonneg_right (geom_sum_rev_fin_le hct0 hct1 L)
      (Finset.sum_nonneg fun ℓ _ => mul_nonneg (pow_nonneg hct0 _) (vecNormSq_nonneg _)))

/-- **Coherent-Scale-Relative Quotient-Error Telescope (`r_rel := c_trans / lam_coh < 1`)**:
Lifts `layerwise_quotient_error_telescope` from absolute `c_trans < 1` to coherent-scale-relative
contraction `c_trans / lam_coh < 1` by normalizing layer `ℓ` by `lam_coh ^ ℓ` (allowing `lam_coh > 1`
and `1 ≤ c_trans < lam_coh`), yielding the depth-free geometric ceiling `1 / (1 - c_trans / lam_coh)`
and uniform-leakage ceiling `ε_rel_sq / (1 - c_trans / lam_coh) ^ 2`. -/
theorem layerwise_quotient_relative_error_telescope
    {m : ℕ → ℕ} (L : ℕ) (F : ∀ ℓ : ℕ, (Fin (m ℓ) → ℝ) → (Fin (m (ℓ + 1)) → ℝ))
    (h₀ : Fin (m 0) → ℝ) (h_quot : ∀ ℓ : Fin (L + 1), Fin (m ℓ.val) → ℝ) (c : Fin L → ℝ)
    {c_trans lam_coh : ℝ} (hc_nn : ∀ ℓ : Fin L, 0 ≤ c ℓ) (hct : ∀ ℓ : Fin L, c ℓ ≤ c_trans)
    (hstep : ∀ ℓ : Fin L,
      vecNorm (F ℓ.val (layerChainEval F h₀ ℓ.val) - F ℓ.val (h_quot ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩)) ≤
        c ℓ * vecNorm (layerChainEval F h₀ ℓ.val - h_quot ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩))
    (hct0 : 0 ≤ c_trans) (hct_lt : c_trans < lam_coh) :
    let r_rel := c_trans / lam_coh
    let ε_leak := quotientLeakDefect F h₀ h_quot
    (0 ≤ r_rel ∧ r_rel < 1) ∧
    vecNorm (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) / lam_coh ^ L ≤
      ∑ ℓ : Fin (L + 1), r_rel ^ (L - ℓ.val) * (vecNorm (ε_leak ℓ) / lam_coh ^ ℓ.val) ∧
    vecNormSq (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) / lam_coh ^ (2 * L) ≤
      (1 / (1 - r_rel)) * ∑ ℓ : Fin (L + 1), r_rel ^ (L - ℓ.val) * (vecNormSq (ε_leak ℓ) / lam_coh ^ (2 * ℓ.val)) ∧
    (∀ ε_rel_sq : ℝ,
      (∀ ℓ : Fin (L + 1), vecNormSq (ε_leak ℓ) / lam_coh ^ (2 * ℓ.val) ≤ ε_rel_sq) →
      vecNormSq (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) / lam_coh ^ (2 * L) ≤
        ε_rel_sq / (1 - r_rel) ^ 2) := by
  intro r_rel ε_leak
  have hlam_pos : 0 < lam_coh := lt_of_le_of_lt hct0 hct_lt
  have hr0 : 0 ≤ r_rel := div_nonneg hct0 hlam_pos.le
  have hr1 : r_rel < 1 := (div_lt_one hlam_pos).mpr hct_lt
  have hbase := ((layerwise_quotient_error_telescope L F h₀ h_quot c hc_nn hstep).2.2 c_trans hct).2.1
  have hnorm_rel : vecNorm (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) / lam_coh ^ L ≤
      ∑ ℓ : Fin (L + 1), r_rel ^ (L - ℓ.val) * (vecNorm (ε_leak ℓ) / lam_coh ^ ℓ.val) := by
    calc vecNorm (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) / lam_coh ^ L
        ≤ (∑ ℓ : Fin (L + 1), c_trans ^ (L - ℓ.val) * vecNorm (ε_leak ℓ)) / lam_coh ^ L :=
          div_le_div_of_nonneg_right hbase (pow_nonneg hlam_pos.le L)
      _ = ∑ ℓ : Fin (L + 1), r_rel ^ (L - ℓ.val) * (vecNorm (ε_leak ℓ) / lam_coh ^ ℓ.val) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ℓ _ => ?_
          have hsplit : lam_coh ^ L = lam_coh ^ (L - ℓ.val) * lam_coh ^ ℓ.val := by
            rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp ℓ.isLt)]
          dsimp [r_rel]; rw [hsplit, div_pow]; field_simp [hlam_pos.ne']
  have hsq_rel : vecNormSq (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) / lam_coh ^ (2 * L) ≤
      (1 / (1 - r_rel)) * ∑ ℓ : Fin (L + 1), r_rel ^ (L - ℓ.val) * (vecNormSq (ε_leak ℓ) / lam_coh ^ (2 * ℓ.val)) := by
    have hlhs_sq : vecNormSq (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) / lam_coh ^ (2 * L) =
        (vecNorm (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) / lam_coh ^ L) ^ 2 := by
      rw [div_pow, sq_vecNorm, ← pow_mul, mul_comm L 2]
    rw [hlhs_sq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (L + 1)))
      (fun ℓ => Real.sqrt (r_rel ^ (L - ℓ.val)))
      (fun ℓ => Real.sqrt (r_rel ^ (L - ℓ.val)) * (vecNorm (ε_leak ℓ) / lam_coh ^ ℓ.val))
    have hlhs : ∑ ℓ : Fin (L + 1), Real.sqrt (r_rel ^ (L - ℓ.val)) *
          (Real.sqrt (r_rel ^ (L - ℓ.val)) * (vecNorm (ε_leak ℓ) / lam_coh ^ ℓ.val)) =
        ∑ ℓ : Fin (L + 1), r_rel ^ (L - ℓ.val) * (vecNorm (ε_leak ℓ) / lam_coh ^ ℓ.val) :=
      Finset.sum_congr rfl fun ℓ _ => by rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hr0 _)]
    have hr_sum1 : ∑ ℓ : Fin (L + 1), Real.sqrt (r_rel ^ (L - ℓ.val)) ^ 2 =
        ∑ ℓ : Fin (L + 1), r_rel ^ (L - ℓ.val) :=
      Finset.sum_congr rfl fun ℓ _ => Real.sq_sqrt (pow_nonneg hr0 _)
    have hr_sum2 : ∑ ℓ : Fin (L + 1), (Real.sqrt (r_rel ^ (L - ℓ.val)) * (vecNorm (ε_leak ℓ) / lam_coh ^ ℓ.val)) ^ 2 =
        ∑ ℓ : Fin (L + 1), r_rel ^ (L - ℓ.val) * (vecNormSq (ε_leak ℓ) / lam_coh ^ (2 * ℓ.val)) :=
      Finset.sum_congr rfl fun ℓ _ => by
        rw [mul_pow, Real.sq_sqrt (pow_nonneg hr0 _)]; congr 1; rw [div_pow, sq_vecNorm, ← pow_mul, mul_comm ℓ.val 2]
    rw [hlhs, hr_sum1, hr_sum2] at hcs
    exact ((pow_le_pow_left₀ (div_nonneg (vecNorm_nonneg _) (pow_nonneg hlam_pos.le L)) hnorm_rel 2).trans hcs).trans
      (mul_le_mul_of_nonneg_right (geom_sum_rev_fin_le hr0 hr1 L)
        (Finset.sum_nonneg fun ℓ _ => mul_nonneg (pow_nonneg hr0 _) (div_nonneg (vecNormSq_nonneg _) (pow_nonneg hlam_pos.le _))))
  refine ⟨⟨hr0, hr1⟩, hnorm_rel, hsq_rel, fun ε_rel_sq hε_rel => ?_⟩
  have hε_nn : 0 ≤ ε_rel_sq :=
    (div_nonneg (vecNormSq_nonneg _) (pow_nonneg hlam_pos.le _)).trans (hε_rel ⟨0, Nat.zero_lt_succ L⟩)
  calc vecNormSq (layerChainEval F h₀ L - h_quot ⟨L, Nat.lt_succ_self L⟩) / lam_coh ^ (2 * L)
      ≤ (1 / (1 - r_rel)) * ∑ ℓ : Fin (L + 1), r_rel ^ (L - ℓ.val) * (vecNormSq (ε_leak ℓ) / lam_coh ^ (2 * ℓ.val)) := hsq_rel
    _ ≤ (1 / (1 - r_rel)) * ∑ ℓ : Fin (L + 1), r_rel ^ (L - ℓ.val) * ε_rel_sq :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hε_rel ℓ) (pow_nonneg hr0 _))
          (div_nonneg zero_le_one (sub_pos.mpr hr1).le)
    _ = (1 / (1 - r_rel)) * ((∑ ℓ : Fin (L + 1), r_rel ^ (L - ℓ.val)) * ε_rel_sq) := by rw [← Finset.sum_mul]
    _ ≤ (1 / (1 - r_rel)) * ((1 / (1 - r_rel)) * ε_rel_sq) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (geom_sum_rev_fin_le hr0 hr1 L) hε_nn)
          (div_nonneg zero_le_one (sub_pos.mpr hr1).le)
    _ = ε_rel_sq / (1 - r_rel) ^ 2 := by field_simp [(sub_pos.mpr hr1).ne']

/-- **Terminal `M_final = C` Chernoff Coverage & Hierarchical Quotient Scale-Invariant Enclosure**:
Wires the layer-wise quotient-error telescope (`layerChainEval F (feat x)`) and terminal `M_final = C`
(`A_cell = Fin C`) Chernoff bound (`chernoff_balanced_cell_coverage`) directly into
`stopped_predictor_scale_invariant_snr_risk_ceiling` via `readout_alignment_margin_floor_of_loewner_sandwich`
(rank `r_factor`, explicit `0 < ρ_align_VH` guard). -/
theorem terminal_class_chernoff_and_hierarchical_ratchet_enclosure
    {X : Type*} [Fintype X] {C r_factor L N N' : ℕ} {m : ℕ → ℕ}
    (hr_pos : 0 < r_factor) (hN : 0 < N) (hN' : 0 < N')
    (cellOf : X → Fin C) (π_X : X → ℝ) (feat : X → Fin (m 0) → ℝ)
    (hπX_nn : ∀ x : X, 0 ≤ π_X x) (hπX_sum : ∑ x : X, π_X x = 1)
    {p_min δ_cov : ℝ} (hp_pos : 0 < p_min) (hδcov_pos : 0 < δ_cov)
    (hp_floor : ∀ c : Fin C, p_min ≤ pushCellDist cellOf π_X c)
    (hN_cov : (12 / p_min) * Real.log (2 * (C : ℝ) / δ_cov) ≤ (N : ℝ))
    (F : ∀ ℓ : ℕ, (Fin (m ℓ) → ℝ) → (Fin (m (ℓ + 1)) → ℝ))
    (h_quot : X → ∀ ℓ : Fin (L + 1), Fin (m ℓ.val) → ℝ) (h_bar : Fin C → Fin (m L) → ℝ)
    (c_step : Fin L → ℝ) {c_trans : ℝ}
    (hquot_term : ∀ x : X, h_quot x ⟨L, Nat.lt_succ_self L⟩ = h_bar (cellOf x))
    (hc_nn : ∀ ℓ : Fin L, 0 ≤ c_step ℓ) (hc_le : ∀ ℓ : Fin L, c_step ℓ ≤ c_trans)
    (hstep : ∀ x : X, ∀ ℓ : Fin L,
      vecNorm (F ℓ.val (layerChainEval F (feat x) ℓ.val) - F ℓ.val (h_quot x ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩)) ≤
        c_step ℓ * vecNorm (layerChainEval F (feat x) ℓ.val - h_quot x ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩))
    (A : (Fin N → X) → (X → Fin C → ℝ)) (ω : Fin N → X)
    (W_out : Matrix (Fin C) (Fin (m L)) ℝ) (b_out : Fin C → ℝ)
    (B_C : Matrix (Fin C) (Fin r_factor) ℝ) (V_out H_coh : Matrix (Fin (m L)) (Fin r_factor) ℝ)
    (hA_lin : ∀ x : X, ∀ c : Fin C, A ω x c = (W_out *ᵥ layerChainEval F (feat x) L) c + b_out c)
    (hfact : W_out = B_C * V_outᵀ)
    (hB_pos : 0 < frobSq B_C)
    {ρ_align_VH κ_V κ_H μ_V Λ_V μ_H Λ_H c_B c_marg : ℝ}
    (hρ_VH_pos : 0 < ρ_align_VH) (hκV : 1 ≤ κ_V) (hκH : 1 ≤ κ_H) (hcB : 0 < c_B) (hcmarg : 0 < c_marg)
    (hμV_pos : 0 < μ_V) (hΛV_le : Λ_V ≤ κ_V * μ_V)
    (hV_lo : ∀ u : Fin r_factor → ℝ, μ_V * (u ⬝ᵥ u) ≤ quadForm (gram V_out) u)
    (hV_hi : ∀ u : Fin r_factor → ℝ, quadForm (gram V_out) u ≤ Λ_V * (u ⬝ᵥ u))
    (hμH_pos : 0 < μ_H) (hΛH_le : Λ_H ≤ κ_H * μ_H)
    (hH_lo : ∀ u : Fin r_factor → ℝ, μ_H * (u ⬝ᵥ u) ≤ quadForm (gram H_coh) u)
    (hH_hi : ∀ u : Fin r_factor → ℝ, quadForm (gram H_coh) u ≤ Λ_H * (u ⬝ᵥ u))
    (hρ_VH : ρ_align_VH ≤ (pairing V_out H_coh).det ^ 2 / ((gram V_out).det * (gram H_coh).det))
    (hB_coerc : ∀ u : Fin r_factor → ℝ, c_B * frobSq B_C * (u ⬝ᵥ u) ≤ quadForm (gram B_C) u)
    (K : Fin C → Fin C → ℝ) (y_val : Fin C) {κ_pop K_max lam_pop θ_split γ_tr γ_test : ℝ}
    (hK_nn : ∀ a b : Fin C, 0 ≤ K a b) (hK_max : ∀ a b : Fin C, K a b ≤ K_max)
    (hκ : 0 < κ_pop) (hlam : 0 < lam_pop) (hθ0 : 0 < θ_split) (hθ1 : θ_split < 1) (hγ : γ_test < γ_tr)
    (hmarg : c_marg * frobSq (W_out * H_coh) ≤ (γ_tr - γ_test) ^ 2)
    (hgood : InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω)))
    (hcov_pop : ∀ b : Fin C, κ_pop ≤ ∑ a : Fin C, pushCellDist cellOf π_X a * K a b)
    (hPoinc_pop :
      let f_bar : Fin C → Fin C → ℝ := fun a c => (W_out *ᵥ h_bar a) c + b_out c
      let f_mean_π : Fin C → ℝ := fun c => ∑ a : Fin C, pushCellDist cellOf π_X a * f_bar a c
      lam_pop * (∑ a : Fin C, pushCellDist cellOf π_X a * vecSq (fun c => f_bar a c - f_mean_π c)) ≤
        kernelSelfDirichlet K (pushCellDist cellOf π_X) f_bar)
    (hMargin :
      let f_bar : Fin C → Fin C → ℝ := fun a c => (W_out *ᵥ h_bar a) c + b_out c
      let f_mean_μ : Fin C → ℝ := fun c => ∑ a : Fin C, empMeasure (cellOf ∘ ω) a * f_bar a c
      HasClassMargin f_mean_μ y_val γ_tr) :
    let E_leak : Fin (L + 1) → ℝ := fun ℓ => ∑ x : X, π_X x * vecNormSq (quotientLeakDefect F (feat x) (h_quot x) ℓ)
    let E_tele : ℝ := ((L : ℝ) + 1) * ∑ ℓ : Fin (L + 1), c_trans ^ (2 * (L - ℓ.val)) * E_leak ℓ
    let G_coh : ℝ := frobSq H_coh
    let ρ_align : ℝ := c_marg * c_B * ρ_align_VH / min κ_V κ_H
    let μ_cell := empMeasure (cellOf ∘ ω)
    let R_hier := (8 / (κ_pop * (1 - θ_split) ^ 2 * ρ_align)) *
        ((4 + 6 * K_max / lam_pop) * (kernelSelfDirichlet K μ_cell h_bar / G_coh)) +
      (2 / (θ_split ^ 2 * ρ_align)) * (E_tele / G_coh)
    (1 - 2 * (C : ℝ) * Real.exp (-((N : ℝ) * p_min) / 12) ≤
      ∑ ω' ∈ Finset.univ.filter (fun ω' : Fin N → X =>
        InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω'))), prodWeight π_X ω') ∧
    (1 - δ_cov ≤
      ∑ ω' ∈ Finset.univ.filter (fun ω' : Fin N → X =>
        InGoodCellCoverage (pushCellDist cellOf π_X) (empMeasure (cellOf ∘ ω'))), prodWeight π_X ω') ∧
    (∑ x : X, π_X x * vecNormSq (layerChainEval F (feat x) L - h_bar (cellOf x)) ≤ E_tele) ∧
    (∀ lam_coh : ℝ, 0 ≤ c_trans → c_trans < lam_coh →
      (∑ x : X, π_X x * vecNormSq (layerChainEval F (feat x) L - h_bar (cellOf x))) / lam_coh ^ (2 * L) ≤
        (1 / (1 - c_trans / lam_coh)) * ∑ ℓ : Fin (L + 1), (c_trans / lam_coh) ^ (L - ℓ.val) * (E_leak ℓ / lam_coh ^ (2 * ℓ.val))) ∧
    (0 ≤ c_trans → c_trans < 1 →
      ∑ x : X, π_X x * vecNormSq (layerChainEval F (feat x) L - h_bar (cellOf x)) ≤
        (1 / (1 - c_trans)) * ∑ ℓ : Fin (L + 1), c_trans ^ (L - ℓ.val) * E_leak ℓ) ∧
    ∑ x : X, π_X x * marginErrInd (A ω x) y_val γ_test ≤ R_hier ∧
    ∑ ω' : Fin N' → X,
      prodWeight π_X ω' * (∑ x' : X, empMeasure ω' x' * marginErrInd (A ω x') y_val γ_test) ≤ R_hier := by
  intro E_leak E_tele G_coh ρ_align μ_cell R_hier
  have hKmax_nn : 0 ≤ K_max := (hK_nn y_val y_val).trans (hK_max y_val y_val)
  have hπ_cell_pos : ∀ c : Fin C, 0 < pushCellDist cellOf π_X c := fun c => lt_of_lt_of_le hp_pos (hp_floor c)
  obtain ⟨hcov_C, hcov_δ⟩ := chernoff_balanced_cell_coverage hN cellOf π_X hπX_sum hp_pos hp_floor
    (by simp [Fintype.card_fin] : (Fintype.card (Fin C) : ℝ) ≤ (C : ℝ)) hδcov_pos hN_cov
  let c_pad : ℕ → ℝ := fun j => if hj : j < L then c_step ⟨j, hj⟩ else 0
  have hgam_sq : ∀ ℓ : Fin (L + 1), stagePropagator c_pad ℓ.val L ^ 2 ≤ c_trans ^ (2 * (L - ℓ.val)) := fun ℓ => by
    have hnn : 0 ≤ stagePropagator c_pad ℓ.val L :=
      Finset.prod_nonneg fun j hj => by simp only [c_pad, (Finset.mem_Ico.mp hj).2, ↓reduceDIte]; exact hc_nn ⟨j, (Finset.mem_Ico.mp hj).2⟩
    have hle : stagePropagator c_pad ℓ.val L ≤ c_trans ^ (L - ℓ.val) := by
      unfold stagePropagator
      calc ∏ j ∈ Finset.Ico ℓ.val L, c_pad j
          ≤ ∏ _j ∈ Finset.Ico ℓ.val L, c_trans := Finset.prod_le_prod₀
            (fun j hj => by simp only [c_pad, (Finset.mem_Ico.mp hj).2, ↓reduceDIte]; exact hc_nn ⟨j, (Finset.mem_Ico.mp hj).2⟩)
            (fun j hj => by simp only [c_pad, (Finset.mem_Ico.mp hj).2, ↓reduceDIte]; exact hc_le ⟨j, (Finset.mem_Ico.mp hj).2⟩)
        _ = c_trans ^ (L - ℓ.val) := by simp
    exact (pow_le_pow_left₀ hnn hle 2).trans_eq (by rw [← pow_mul, mul_comm])
  have hE_tele : ∑ x : X, π_X x * vecNormSq (layerChainEval F (feat x) L - h_bar (cellOf x)) ≤ E_tele := by
    have hpt : ∀ x : X, vecNormSq (layerChainEval F (feat x) L - h_bar (cellOf x)) ≤
        ((L : ℝ) + 1) * ∑ ℓ : Fin (L + 1),
          c_trans ^ (2 * (L - ℓ.val)) * vecNormSq (quotientLeakDefect F (feat x) (h_quot x) ℓ) := fun x => by
      rw [← hquot_term x]
      exact (layerwise_quotient_error_telescope L F (feat x) (h_quot x) c_step hc_nn (hstep x)).2.1.trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_right
          (hgam_sq ℓ) (vecNormSq_nonneg _)) (by positivity))
    calc ∑ x : X, π_X x * vecNormSq (layerChainEval F (feat x) L - h_bar (cellOf x))
        ≤ ∑ x : X, π_X x * (((L : ℝ) + 1) * ∑ ℓ : Fin (L + 1),
            c_trans ^ (2 * (L - ℓ.val)) * vecNormSq (quotientLeakDefect F (feat x) (h_quot x) ℓ)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hπX_nn x)
      _ = E_tele := by
          dsimp [E_tele, E_leak]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hE_rel : ∀ lam_coh : ℝ, 0 ≤ c_trans → c_trans < lam_coh →
      (∑ x : X, π_X x * vecNormSq (layerChainEval F (feat x) L - h_bar (cellOf x))) / lam_coh ^ (2 * L) ≤
        (1 / (1 - c_trans / lam_coh)) * ∑ ℓ : Fin (L + 1), (c_trans / lam_coh) ^ (L - ℓ.val) * (E_leak ℓ / lam_coh ^ (2 * ℓ.val)) :=
    fun lam_coh hct0 hct_lt => by
      have hlam_pos : 0 < lam_coh := lt_of_le_of_lt hct0 hct_lt
      have hpt : ∀ x : X, vecNormSq (layerChainEval F (feat x) L - h_bar (cellOf x)) / lam_coh ^ (2 * L) ≤
          (1 / (1 - c_trans / lam_coh)) * ∑ ℓ : Fin (L + 1), (c_trans / lam_coh) ^ (L - ℓ.val) *
            (vecNormSq (quotientLeakDefect F (feat x) (h_quot x) ℓ) / lam_coh ^ (2 * ℓ.val)) := fun x => by
        rw [← hquot_term x]
        exact (layerwise_quotient_relative_error_telescope L F (feat x) (h_quot x) c_step hc_nn hc_le (hstep x) hct0 hct_lt).2.2.1
      calc (∑ x : X, π_X x * vecNormSq (layerChainEval F (feat x) L - h_bar (cellOf x))) / lam_coh ^ (2 * L)
          = ∑ x : X, π_X x * (vecNormSq (layerChainEval F (feat x) L - h_bar (cellOf x)) / lam_coh ^ (2 * L)) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => mul_div_assoc _ _ _
        _ ≤ ∑ x : X, π_X x * ((1 / (1 - c_trans / lam_coh)) * ∑ ℓ : Fin (L + 1), (c_trans / lam_coh) ^ (L - ℓ.val) *
              (vecNormSq (quotientLeakDefect F (feat x) (h_quot x) ℓ) / lam_coh ^ (2 * ℓ.val))) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hπX_nn x)
        _ = (1 / (1 - c_trans / lam_coh)) * ∑ ℓ : Fin (L + 1), (c_trans / lam_coh) ^ (L - ℓ.val) * (E_leak ℓ / lam_coh ^ (2 * ℓ.val)) := by
            dsimp [E_leak]; simp_rw [Finset.sum_div, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hE_geom : 0 ≤ c_trans → c_trans < 1 →
      ∑ x : X, π_X x * vecNormSq (layerChainEval F (feat x) L - h_bar (cellOf x)) ≤
        (1 / (1 - c_trans)) * ∑ ℓ : Fin (L + 1), c_trans ^ (L - ℓ.val) * E_leak ℓ := fun hct0 hct1 => by
    simpa only [one_pow, div_one] using hE_rel 1 hct0 hct1
  obtain ⟨hfrob_W_pos, hGcoh_pos, hρ_align_pos, _, _, halign_derived⟩ :=
    readout_alignment_margin_floor_of_loewner_sandwich hr_pos W_out B_C V_out H_coh
      hfact hB_pos hρ_VH_pos hκV hκH hcB hcmarg
      hμV_pos hΛV_le hV_lo hV_hi hμH_pos hΛH_le hH_lo hH_hi hρ_VH hB_coerc hmarg
  obtain ⟨_, _, hpop_snr, htest_snr⟩ := stopped_predictor_scale_invariant_snr_risk_ceiling
    cellOf π_X hπX_nn hπX_sum hπ_cell_pos hN hN' A ω W_out b_out (fun x => layerChainEval F (feat x) L) h_bar
    hA_lin K y_val hK_nn hKmax_nn hK_max hκ hlam hfrob_W_pos hGcoh_pos hρ_align_pos
    hθ0 hθ1 hγ halign_derived hgood hcov_pop hPoinc_pop hMargin
  have hsnr_le := add_le_add
    (le_refl ((8 / (κ_pop * (1 - θ_split) ^ 2 * ρ_align)) *
      ((4 + 6 * K_max / lam_pop) * (kernelSelfDirichlet K μ_cell h_bar / G_coh))))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hE_tele hGcoh_pos.le)
      (by positivity : 0 ≤ 2 / (θ_split ^ 2 * ρ_align)))
  exact ⟨hcov_C, hcov_δ, hE_tele, hE_rel, hE_geom, hpop_snr.trans hsnr_le, htest_snr.trans hsnr_le⟩

end
end Paper.Chapters.Ch16b_DimensionalCollapse.HierarchicalQuotientCollapse
