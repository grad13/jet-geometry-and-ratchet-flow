module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicLaplacian.DataAndPackets.TreeDAGFiltration

/-!
# `Paper.Chapters.Ch09_DataLaplacians.DataDAGLabelBundling`

Chapter 9 (`\label{thm:10-4-dag}`, `\label{thm:10-5-bundling}`):
Data-DAG Spectral-Gap Stability and Quotient Dirichlet Label Bundling.
-/

namespace Paper.Chapters.Ch09_DataLaplacians.DataDAGLabelBundling

open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicLaplacian.DataAndPackets.TreeDAGFiltration
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 10.4 (Tree-like DAG Spectral-Gap Preservation & Collapse Converse)**:
For a nested filtration `V : Fin (R + 1) → Submodule ℝ H` (`Monotone V`, `V (Fin.last R) = ⊤`),
strictly increasing eigenvalues `lam` (`lam 0 = 0`), and a confluence Dirichlet form `E_conf`
satisfying `0 ≤ E_conf u ≤ ε * ‖u‖ ^ 2`:
1. **(a) Two-sided Rayleigh bracket** on every shell `bandProj V r u = u`.
2. **(b) Spectral-gap preservation**: `ε < lam r_next - lam r → lam r + ε < lam r_next`.
3. **(c) Non-tree-like collapse converse**: when `r < r_next` and `lam r_next - lam r ≤ ε`,
   the shell-localized form `E_col v := ε * ‖bandProj V r v‖ ^ 2` satisfies `0 ≤ E_col v ≤ ε * ‖v‖ ^ 2`,
   pushes shell-`r` energy above `lam r_next * ‖u‖ ^ 2`, and leaves shell-`r_next` energy at
   `lam r_next * ‖w‖ ^ 2` (closing the spectral gap). -/
theorem tree_like_dag_spectral_gap_and_collapse
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {R : ℕ} (V : Fin (R + 1) → Submodule ℝ H)
    (hV_mono : Monotone V) (hV_top : V (Fin.last R) = ⊤)
    (lam : Fin (R + 1) → ℝ) (hlam0 : lam 0 = 0) (hlam_strict : StrictMono lam)
    (E_conf : H → ℝ) (ε : ℝ)
    (hconf : ∀ u : H, 0 ≤ E_conf u ∧ E_conf u ≤ ε * ‖u‖ ^ 2) :
    (∀ (r : Fin (R + 1)) (u : H), bandProj V r u = u →
      (∀ r' : Fin (R + 1), r' ≠ r → bandProj V r' u = 0) ∧
      0 ≤ treeDirichlet V lam u ∧ treeDirichlet V lam u = lam r * ‖u‖ ^ 2 ∧
      lam r * ‖u‖ ^ 2 ≤ treeDirichlet V lam u + E_conf u ∧
      treeDirichlet V lam u + E_conf u ≤ (lam r + ε) * ‖u‖ ^ 2) ∧
    (∀ (r r_next : Fin (R + 1)), ε < lam r_next - lam r → lam r + ε < lam r_next) ∧
    (∀ (r r_next : Fin (R + 1)), r < r_next → lam r_next - lam r ≤ ε →
      let E_col : H → ℝ := fun v => ε * ‖bandProj V r v‖ ^ 2
      (∀ v : H, 0 ≤ E_col v ∧ E_col v ≤ ε * ‖v‖ ^ 2) ∧
      (∀ u : H, bandProj V r u = u → lam r_next * ‖u‖ ^ 2 ≤ treeDirichlet V lam u + E_col u) ∧
      (∀ w : H, bandProj V r_next w = w → treeDirichlet V lam w + E_col w = lam r_next * ‖w‖ ^ 2)) := by
  have hlam_nn : ∀ s : Fin (R + 1), 0 ≤ lam s := fun s =>
    hlam0 ▸ hlam_strict.monotone (by change (0 : Fin (R + 1)).val ≤ s.val; exact Nat.zero_le _)
  have htree_eq : ∀ (r : Fin (R + 1)) (u : H), bandProj V r u = u →
      (∀ r' : Fin (R + 1), r' ≠ r → bandProj V r' u = 0) ∧
      treeDirichlet V lam u = lam r * ‖u‖ ^ 2 := by
    intro r u hu
    have hvan := bandProj_eq_zero_of_bandProj_eq_self V hV_mono hV_top hu
    refine ⟨hvan, ?_⟩
    unfold treeDirichlet
    rw [Finset.sum_eq_single r]
    · rw [hu]
    · intro s _ hne; rw [hvan s hne, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  refine ⟨fun r u hu => ?_, fun _ _ h => by linarith, fun r r_next hlt hcol => ?_⟩
  · obtain ⟨hvan, hdir⟩ := htree_eq r u hu
    have hnn : 0 ≤ treeDirichlet V lam u :=
      Finset.sum_nonneg fun s _ => mul_nonneg (hlam_nn s) (sq_nonneg _)
    obtain ⟨hconf_lo, hconf_hi⟩ := hconf u
    exact ⟨hvan, hnn, hdir, by linarith, by rw [hdir]; linarith⟩
  · have hlam_lt : lam r < lam r_next := hlam_strict hlt
    have hε_nn : 0 ≤ ε := by linarith
    refine ⟨fun v => ⟨mul_nonneg hε_nn (sq_nonneg _), ?_⟩, fun u hu => ?_, fun w hw => ?_⟩
    · have hpars := bandProj_parseval V hV_mono v
      rw [starProjection_eq_self_of_mem (V (Fin.last R)) (hV_top ▸ Submodule.mem_top)] at hpars
      have hproj_le : ‖bandProj V r v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [hpars]
        exact Finset.single_le_sum (f := fun s => ‖bandProj V s v‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
      exact mul_le_mul_of_nonneg_left hproj_le hε_nn
    · dsimp
      rw [(htree_eq r u hu).2, hu]
      have hle : lam r_next ≤ lam r + ε := by linarith
      nlinarith [sq_nonneg ‖u‖]
    · dsimp
      obtain ⟨hvan_w, hdir_w⟩ := htree_eq r_next w hw
      rw [hdir_w, hvan_w r (ne_of_lt hlt), norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, add_zero]

/-! ## Section 2: Near-Leaf Label Bundling as Quotient Dirichlet Form (Theorem 10.5) -/

/-- **Theorem 9.2 (Quotient Dirichlet Label Bundling & Cut-Depth Energy Law)**:
1. **(a) Finite subspace restriction `L_y = Q_y * L_DAG * Q_y`**: for any symmetric PSD `L_DAG`
   and orthogonal projector `Q_y` (`Q_yᵀ = Q_y`, `Q_y * Q_y = Q_y`) onto
   `V_y_mat := LinearMap.range Q_y.mulVecLin`, `L_y := Q_y * L_DAG * Q_y` is self-adjoint, PSD,
   agrees with `L_DAG` on `V_y_mat`, and annihilates every vector orthogonal to `V_y_mat`.
2. **(b) `E_DAG` bounds alongside `E_tree` & static `E_gamma` agreement on `V_y`**: for every
   confluence form `0 ≤ E_conf w ≤ ε * ‖w - bandProj V 0 w‖ ^ 2`, proves both
   `E_DAG(u) ≤ (lam r0 + ε) * ‖u - bandProj V 0 u‖ ^ 2` (when `V_y ≤ V r0`, `u ∈ V_y`) and
   `lam r0 * δ < lam r1 * δ ≤ E_tree(u) ≤ E_DAG(u)`, plus static `E_gamma V_y E_dag γ u = E_dag u`
   on `V_y` for every finite `γ : ℝ` (no `γ → ∞` penalty limit).
3. **(c) Coherent bundling cutoff**: if `V_y ≤ V r0` and `y ∈ V_y`, then `bandProj V r y = 0` for
   `r0 < r` and `treeDirichlet V lam y ≤ lam r0 * ‖y - bandProj V 0 y‖ ^ 2`.
4. **(d) Cross-branch / random bundling converse**: `r0 < r1` and `0 < δ ≤ ‖bandProj V r1 y‖ ^ 2`
   implies `lam r1 * δ ≤ treeDirichlet V lam y` and `lam r0 * δ < lam r1 * δ`. -/
theorem label_bundling_quotient_dirichlet_and_cutoff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {R : ℕ} (V : Fin (R + 1) → Submodule ℝ H) (hV_mono : Monotone V)
    (lam : Fin (R + 1) → ℝ) (hlam0 : lam 0 = 0) (hlam_strict : StrictMono lam)
    (V_y : Submodule ℝ H) (E_dag : H → ℝ) :
    (∀ {N : ℕ} (L_DAG Q_y : Matrix (Fin N) (Fin N) ℝ),
      L_DAGᵀ = L_DAG → (∀ v : Fin N → ℝ, 0 ≤ v ⬝ᵥ (L_DAG *ᵥ v)) →
      Q_yᵀ = Q_y → Q_y * Q_y = Q_y →
      let L_y : Matrix (Fin N) (Fin N) ℝ := Q_y * L_DAG * Q_y
      let V_y_mat : Submodule ℝ (Fin N → ℝ) := LinearMap.range Q_y.mulVecLin
      L_yᵀ = L_y ∧
      (∀ v : Fin N → ℝ, 0 ≤ v ⬝ᵥ (L_y *ᵥ v)) ∧
      (∀ v ∈ V_y_mat, v ⬝ᵥ (L_y *ᵥ v) = v ⬝ᵥ (L_DAG *ᵥ v)) ∧
      (∀ v : Fin N → ℝ, (∀ u ∈ V_y_mat, u ⬝ᵥ v = 0) → L_y *ᵥ v = 0)) ∧
    (∀ u : H,
      (∀ (E_conf : H → ℝ) (ε : ℝ),
        (∀ w : H, 0 ≤ E_conf w ∧ E_conf w ≤ ε * ‖w - bandProj V 0 w‖ ^ 2) →
        (∀ r0 : Fin (R + 1), V_y ≤ V r0 → u ∈ V_y →
          treeDirichlet V lam u ≤ lam r0 * ‖u - bandProj V 0 u‖ ^ 2 ∧
          treeDirichlet V lam u + E_conf u ≤ (lam r0 + ε) * ‖u - bandProj V 0 u‖ ^ 2) ∧
        (∀ (r0 r1 : Fin (R + 1)) (δ : ℝ), r0 < r1 → 0 < δ → δ ≤ ‖bandProj V r1 u‖ ^ 2 →
          lam r0 * δ < lam r1 * δ ∧ lam r1 * δ ≤ treeDirichlet V lam u ∧
          treeDirichlet V lam u ≤ treeDirichlet V lam u + E_conf u)) ∧
      (u ∈ V_y → ∀ γ : ℝ, E_gamma V_y E_dag γ u = E_dag u)) ∧
    (∀ (r0 : Fin (R + 1)), V_y ≤ V r0 → ∀ y ∈ V_y,
      (∀ r : Fin (R + 1), r0 < r → bandProj V r y = 0) ∧
      treeDirichlet V lam y ≤ lam r0 * ‖y - bandProj V 0 y‖ ^ 2) ∧
    (∀ (r0 r1 : Fin (R + 1)) (y : H) (δ : ℝ),
      r0 < r1 → 0 < δ → δ ≤ ‖bandProj V r1 y‖ ^ 2 →
      lam r1 * δ ≤ treeDirichlet V lam y ∧ lam r0 * δ < lam r1 * δ) := by
  have hlam_nn : ∀ r : Fin (R + 1), 0 ≤ lam r := fun r =>
    hlam0 ▸ hlam_strict.monotone (by change (0 : Fin (R + 1)).val ≤ r.val; exact Nat.zero_le _)
  have hcut_core : ∀ (r0 : Fin (R + 1)), V_y ≤ V r0 → ∀ y ∈ V_y,
      (∀ r : Fin (R + 1), r0 < r → bandProj V r y = 0) ∧
      treeDirichlet V lam y ≤ lam r0 * ‖y - bandProj V 0 y‖ ^ 2 := by
    intro r0 hVy y hy
    have hy_r0 : y ∈ V r0 := hVy hy
    have hvan : ∀ r : Fin (R + 1), r0 < r → bandProj V r y = 0 :=
      fun r hr => bandProj_eq_zero_of_mem_lt V hV_mono hr hy_r0
    refine ⟨hvan, ?_⟩
    have hy_last : y ∈ V (Fin.last R) := hV_mono (by change r0.val ≤ R; omega) hy_r0
    have htail := norm_sq_sub_starProjection_eq_tail_of_mem_last V hV_mono 0 hy_last
    have hfilt_not : Finset.univ.filter (fun r : Fin (R + 1) => ¬ (0 : Fin (R + 1)) < r) = {0} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_singleton]
      exact ⟨fun hr => Fin.ext (Nat.eq_zero_of_le_zero hr), fun hr => hr ▸ le_rfl⟩
    have hsplit : treeDirichlet V lam y =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (R + 1) => (0 : Fin (R + 1)) < r),
          lam r * ‖bandProj V r y‖ ^ 2 := by
      unfold treeDirichlet
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r : Fin (R + 1) => (0 : Fin (R + 1)) < r) (fun r => lam r * ‖bandProj V r y‖ ^ 2),
        hfilt_not, Finset.sum_singleton, hlam0, zero_mul, add_zero]
    rw [hsplit, show ‖y - bandProj V 0 y‖ ^ 2 = _ from htail, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hle : r ≤ r0
    · exact mul_le_mul_of_nonneg_right (hlam_strict.monotone hle) (sq_nonneg _)
    · rw [hvan r (lt_of_not_ge hle), norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, mul_zero]
  have hconv_core : ∀ (r0 r1 : Fin (R + 1)) (y : H) (δ : ℝ),
      r0 < r1 → 0 < δ → δ ≤ ‖bandProj V r1 y‖ ^ 2 →
      lam r1 * δ ≤ treeDirichlet V lam y ∧ lam r0 * δ < lam r1 * δ := by
    intro r0 r1 y δ hlt hδ_pos hδ_le
    have hsingle : lam r1 * ‖bandProj V r1 y‖ ^ 2 ≤ treeDirichlet V lam y := by
      unfold treeDirichlet
      exact Finset.single_le_sum (f := fun r => lam r * ‖bandProj V r y‖ ^ 2)
        (fun r _ => mul_nonneg (hlam_nn r) (sq_nonneg _)) (Finset.mem_univ r1)
    exact ⟨le_trans (mul_le_mul_of_nonneg_left hδ_le (hlam_nn r1)) hsingle,
      mul_lt_mul_of_pos_right (hlam_strict hlt) hδ_pos⟩
  refine ⟨?_, ?_, hcut_core, hconv_core⟩
  · intro N L_DAG Q_y hL_sym hL_psd hQ_sym hQ_idem
    have hquad : ∀ v : Fin N → ℝ, v ⬝ᵥ ((Q_y * L_DAG * Q_y) *ᵥ v) =
        (Q_y *ᵥ v) ⬝ᵥ (L_DAG *ᵥ (Q_y *ᵥ v)) := fun v => by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_sym]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, hQ_sym, hL_sym, Matrix.mul_assoc]
    · intro v; rw [hquad v]; exact hL_psd (Q_y *ᵥ v)
    · intro v hv
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hv
      have hfix : Q_y *ᵥ (Q_y.mulVecLin u) = Q_y.mulVecLin u := by
        change Q_y *ᵥ (Q_y *ᵥ u) = Q_y *ᵥ u
        rw [Matrix.mulVec_mulVec, hQ_idem]
      rw [hquad (Q_y.mulVecLin u), hfix]
    · intro v hv_orth
      have hQv_mem : Q_y *ᵥ v ∈ LinearMap.range Q_y.mulVecLin :=
        LinearMap.mem_range.mpr ⟨v, rfl⟩
      have hdot0 : (Q_y *ᵥ v) ⬝ᵥ (Q_y *ᵥ v) = 0 := by
        calc (Q_y *ᵥ v) ⬝ᵥ (Q_y *ᵥ v)
            = (Q_yᵀ *ᵥ (Q_y *ᵥ v)) ⬝ᵥ v := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = (Q_y *ᵥ (Q_y *ᵥ v)) ⬝ᵥ v := by rw [hQ_sym]
          _ = ((Q_y * Q_y) *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_mulVec]
          _ = (Q_y *ᵥ v) ⬝ᵥ v := by rw [hQ_idem]
          _ = 0 := hv_orth (Q_y *ᵥ v) hQv_mem
      have hQv0 : Q_y *ᵥ v = 0 := by
        funext i
        have hsum : ∑ j : Fin N, (Q_y *ᵥ v) j ^ 2 = 0 := by
          simpa [dotProduct, sq] using hdot0
        have hi : (Q_y *ᵥ v) i ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hi
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQv0,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
  · intro u
    refine ⟨fun E_conf ε hconf => ⟨fun r0 hVy hu => ?_, fun r0 r1 δ hlt hδ_pos hδ_le => ?_⟩,
      fun hu γ => ?_⟩
    · have htree := (hcut_core r0 hVy u hu).2
      have hconf_hi := (hconf u).2
      exact ⟨htree, by linarith⟩
    · obtain ⟨h1, h2⟩ := hconv_core r0 r1 u δ hlt hδ_pos hδ_le
      exact ⟨h2, h1, by linarith [(hconf u).1]⟩
    · unfold E_gamma
      rw [starProjection_eq_self_of_mem V_y hu, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, add_zero]

end
end
end Paper.Chapters.Ch09_DataLaplacians.DataDAGLabelBundling
