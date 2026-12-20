module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.GramLoewner
public import Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
public import Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure

/-!
# `Paper.Chapters.Ch16b_DimensionalCollapse.MacroValleySeparation`
Uncut `M_val = C` macro-valley partition & direct `X_val = M_0 + Ẽ` reverse-triangle lower bound
(zero SVD, zero Weyl, zero Davis–Kahan, zero fine-grid `δ`-mesh truncation, zero dropped mass):
1. `pythagorean_projection_split`: orthonormal projection Pythagoras `‖u‖² = ‖Qᵀ u‖² + ‖u - Q Qᵀ u‖²`;
2. `xval_reverse_triangle_lower_bound`: projected reverse-triangle floor, Gram Loewner bound, and
   exact `(1/√2 - 1/5) ≥ 1/2` discharge for `X_val = M_0 + Ẽ`;
3. `macro_valley_uncut_and_reverse_triangle_sep`: `C` disjoint uncut macro-valleys (`M_val = C`,
   zero dropped mass, floor preservation) and direct reverse-triangle norm/separation bounds. -/
@[expose] public section
namespace Paper.Chapters.Ch16b_DimensionalCollapse.MacroValleySeparation
open Matrix
open scoped BigOperators Matrix Classical
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (quadForm)
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
  (pushCellDist pushCellDist_sum)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_add_le)
noncomputable section
set_option autoImplicit false

/-- Exact Pythagorean split `‖u‖² = ‖Qᵀ u‖² + ‖u - Q Qᵀ u‖²` for orthonormal `Qᵀ Q = 1`. -/
lemma pythagorean_projection_split {d r : ℕ}
    (Q : Matrix (Fin d) (Fin r) ℝ) (hQ : Qᵀ * Q = 1) (u : Fin d → ℝ) :
    vecNormSq u = vecNormSq (Qᵀ *ᵥ u) + vecNormSq (u - Q *ᵥ (Qᵀ *ᵥ u)) := by
  have hpar : (Q *ᵥ (Qᵀ *ᵥ u)) ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ u)) = (Qᵀ *ᵥ u) ⬝ᵥ (Qᵀ *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hcross : (u - Q *ᵥ (Qᵀ *ᵥ u)) ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ u)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec, sub_self, zero_dotProduct]
  have hdot : u ⬝ᵥ u = (Qᵀ *ᵥ u) ⬝ᵥ (Qᵀ *ᵥ u) + (u - Q *ᵥ (Qᵀ *ᵥ u)) ⬝ᵥ (u - Q *ᵥ (Qᵀ *ᵥ u)) := by
    conv_lhs => rw [show u = Q *ᵥ (Qᵀ *ᵥ u) + (u - Q *ᵥ (Qᵀ *ᵥ u)) by abel]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hpar, hcross, dotProduct_comm _ (u - _), hcross]
    ring
  simpa only [vecNormSq, dotProduct, sq] using hdot

private lemma vecNorm_neg {d : ℕ} (v : Fin d → ℝ) : vecNorm (-v) = vecNorm v := by
  unfold vecNorm vecNormSq
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply, neg_sq]

private lemma vecNorm_sub_ge {d : ℕ} (a b : Fin d → ℝ) : vecNorm a - vecNorm b ≤ vecNorm (a + b) := by
  have h := vecNorm_add_le (a + b) (-b)
  rw [show (a + b) + -b = a by abel, vecNorm_neg] at h
  linarith

private lemma vecNorm_proj_transpose_le {d r : ℕ}
    (Q : Matrix (Fin d) (Fin r) ℝ) (hQ : Qᵀ * Q = 1) (v : Fin d → ℝ) :
    vecNorm (Qᵀ *ᵥ v) ≤ vecNorm v := by
  have hpy := pythagorean_projection_split Q hQ v
  have hnn := vecNormSq_nonneg (v - Q *ᵥ (Qᵀ *ᵥ v))
  unfold vecNorm
  exact Real.sqrt_le_sqrt (by linarith)

private lemma vecNorm_isometry {d r : ℕ}
    (Q : Matrix (Fin d) (Fin r) ℝ) (hQ : Qᵀ * Q = 1) (w : Fin r → ℝ) :
    vecNorm (Q *ᵥ w) = vecNorm w := by
  have hdot : (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  unfold vecNorm
  congr 1
  simpa only [vecNormSq, dotProduct, sq] using hdot

/-- **Reverse-Triangle Lower Bound for `X_val = M_0 + Ẽ`** (zero SVD, zero Weyl, zero Davis–Kahan):
for orthonormal `Q` (`Qᵀ Q = 1`), `Q Qᵀ M_0 = M_0`, `σ_val0 ‖u‖ ≤ ‖M_0 u‖`, and
`‖Qᵀ (Ẽ u)‖ ≤ η_par ‖u‖`, yields `(σ_val0 - η_par) ‖u‖ ≤ ‖Qᵀ (X_val u)‖ ≤ ‖X_val u‖`,
Gram Loewner floor, and the exact `(1/√2 - 1/5) ≥ 1/2` discharge. -/
theorem xval_reverse_triangle_lower_bound {d r_low r_task : ℕ}
    (Q : Matrix (Fin d) (Fin r_low) ℝ) (hQ : Qᵀ * Q = 1)
    (X_val M_0 E_tilde : Matrix (Fin d) (Fin r_task) ℝ)
    (hdecomp : X_val = M_0 + E_tilde)
    (hM0_in : ∀ u : Fin r_task → ℝ, Q *ᵥ (Qᵀ *ᵥ (M_0 *ᵥ u)) = M_0 *ᵥ u)
    {σ_val0 η_par : ℝ}
    (hM0_lo : ∀ u : Fin r_task → ℝ, σ_val0 * vecNorm u ≤ vecNorm (M_0 *ᵥ u))
    (hE_par : ∀ u : Fin r_task → ℝ, vecNorm (Qᵀ *ᵥ (E_tilde *ᵥ u)) ≤ η_par * vecNorm u) :
    (∀ u : Fin r_task → ℝ,
      (σ_val0 - η_par) * vecNorm u ≤ vecNorm (Qᵀ *ᵥ (X_val *ᵥ u)) ∧
      vecNorm (Qᵀ *ᵥ (X_val *ᵥ u)) ≤ vecNorm (X_val *ᵥ u) ∧
      (σ_val0 - η_par) * vecNorm u ≤ vecNorm (X_val *ᵥ u)) ∧
    (η_par ≤ σ_val0 → ∀ u : Fin r_task → ℝ,
      (σ_val0 - η_par) ^ 2 * (u ⬝ᵥ u) ≤ quadForm (X_valᵀ * X_val) u) ∧
    (∀ σ_min : ℝ, 0 ≤ σ_min → σ_val0 = σ_min / Real.sqrt 2 → η_par ≤ σ_min / 5 →
      ∀ u : Fin r_task → ℝ,
        (1 / 2 : ℝ) * σ_min * vecNorm u ≤ vecNorm (X_val *ᵥ u) ∧
        (1 / 4 : ℝ) * σ_min ^ 2 * (u ⬝ᵥ u) ≤ quadForm (X_valᵀ * X_val) u) := by
  have hmain : ∀ u : Fin r_task → ℝ,
      (σ_val0 - η_par) * vecNorm u ≤ vecNorm (Qᵀ *ᵥ (X_val *ᵥ u)) ∧
      vecNorm (Qᵀ *ᵥ (X_val *ᵥ u)) ≤ vecNorm (X_val *ᵥ u) ∧
      (σ_val0 - η_par) * vecNorm u ≤ vecNorm (X_val *ᵥ u) := fun u => by
    have hM0_iso : vecNorm (Qᵀ *ᵥ (M_0 *ᵥ u)) = vecNorm (M_0 *ᵥ u) := by
      calc vecNorm (Qᵀ *ᵥ (M_0 *ᵥ u))
          = vecNorm (Q *ᵥ (Qᵀ *ᵥ (M_0 *ᵥ u))) := (vecNorm_isometry Q hQ _).symm
        _ = vecNorm (M_0 *ᵥ u) := by rw [hM0_in u]
    have hpar_lo : (σ_val0 - η_par) * vecNorm u ≤ vecNorm (Qᵀ *ᵥ (X_val *ᵥ u)) := by
      rw [hdecomp, Matrix.add_mulVec, Matrix.mulVec_add]
      have hrev := vecNorm_sub_ge (Qᵀ *ᵥ (M_0 *ᵥ u)) (Qᵀ *ᵥ (E_tilde *ᵥ u))
      rw [hM0_iso] at hrev
      linarith [hM0_lo u, hE_par u]
    have hproj_le : vecNorm (Qᵀ *ᵥ (X_val *ᵥ u)) ≤ vecNorm (X_val *ᵥ u) :=
      vecNorm_proj_transpose_le Q hQ (X_val *ᵥ u)
    exact ⟨hpar_lo, hproj_le, hpar_lo.trans hproj_le⟩
  have hquad : ∀ {c : ℝ}, 0 ≤ c →
      (∀ u : Fin r_task → ℝ, c * vecNorm u ≤ vecNorm (X_val *ᵥ u)) →
      ∀ u : Fin r_task → ℝ, c ^ 2 * (u ⬝ᵥ u) ≤ quadForm (X_valᵀ * X_val) u :=
    fun {c} hc hlo u => by
      have hsq := pow_le_pow_left₀ (mul_nonneg hc (vecNorm_nonneg u)) (hlo u) 2
      rw [mul_pow, sq_vecNorm, sq_vecNorm] at hsq
      have hgram : quadForm (X_valᵀ * X_val) u = vecNormSq (X_val *ᵥ u) := by
        unfold quadForm
        have hdot : (X_val *ᵥ u) ⬝ᵥ (X_val *ᵥ u) = u ⬝ᵥ ((X_valᵀ * X_val) *ᵥ u) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.mulVec_mulVec, dotProduct_comm]
        rw [← hdot]
        simp only [vecNormSq, dotProduct, sq]
      rw [hgram, ← show vecNormSq u = u ⬝ᵥ u by simp only [vecNormSq, dotProduct, sq]]
      exact hsq
  refine ⟨hmain, fun hle u => hquad (sub_nonneg.mpr hle) (fun v => (hmain v).2.2) u,
    fun σ_min hσ_nn hσ0 hη_le u => ?_⟩
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_lo : (7 / 10 : ℝ) ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ hsq2_pos]
    by_contra hlt
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsq2_pos, hlt]
  have hcoeff : (1 / 2 : ℝ) * σ_min ≤ σ_val0 - η_par := by
    have h1 : (7 / 10 : ℝ) * σ_min ≤ σ_min / Real.sqrt 2 := by
      rw [show σ_min / Real.sqrt 2 = (1 / Real.sqrt 2) * σ_min by ring]
      exact mul_le_mul_of_nonneg_right hinv_lo hσ_nn
    rw [hσ0]
    linarith
  have hhalf_lo : ∀ v : Fin r_task → ℝ,
      (1 / 2 : ℝ) * σ_min * vecNorm v ≤ vecNorm (X_val *ᵥ v) := fun v =>
    (mul_le_mul_of_nonneg_right hcoeff (vecNorm_nonneg v)).trans (hmain v).2.2
  have hq := hquad (by linarith : 0 ≤ (1 / 2 : ℝ) * σ_min) hhalf_lo u
  rw [show ((1 / 2 : ℝ) * σ_min) ^ 2 = (1 / 4 : ℝ) * σ_min ^ 2 by ring] at hq
  exact ⟨hhalf_lo u, hq⟩

/-- **Uncut `M_val = C` Macro-Valley Partition & Direct Reverse-Triangle Separation**
(zero fine-grid `δ`-mesh truncation, zero discarded probability mass, zero Davis–Kahan):
for `C` disjoint macro-valleys `V c := {x | y_of x = c}` with `feat x = μ (y_of x) + e x` and
`vecNorm (e x) ≤ E_tilde`, proves `M_val = C`, zero dropped mass, floor preservation,
`M_0 - E_tilde ≤ ‖feat x‖` from `M_0 ≤ ‖μ c‖`, and `M_0 - 2 E_tilde ≤ ‖feat x - feat x'‖`
for distinct classes from `M_0 ≤ ‖μ c - μ c'‖`. -/
theorem macro_valley_uncut_and_reverse_triangle_sep
    {X : Type*} [Fintype X] {d C : ℕ}
    (π_X : X → ℝ) (hπ_sum : ∑ x : X, π_X x = 1)
    (y_of : X → Fin C) (feat : X → Fin d → ℝ)
    (μ : Fin C → Fin d → ℝ) (e : X → Fin d → ℝ)
    {M_0 E_tilde π_min : ℝ}
    (hdecomp : ∀ x : X, feat x = μ (y_of x) + e x)
    (he_bd : ∀ x : X, vecNorm (e x) ≤ E_tilde)
    (hπ_floor : ∀ c : Fin C, π_min ≤ pushCellDist y_of π_X c) :
    let V : Fin C → Finset X := fun c => Finset.univ.filter (fun x : X => y_of x = c)
    let V_drop : Finset X := Finset.univ.filter (fun x : X => ∀ c : Fin C, x ∉ V c)
    Fintype.card (Fin C) = C ∧
    (∀ c₁ c₂ : Fin C, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂)) ∧
    Finset.univ.biUnion V = Finset.univ ∧
    (∑ c : Fin C, ∑ x ∈ V c, π_X x = 1) ∧
    (∑ x ∈ V_drop, π_X x = 0) ∧
    (∀ c : Fin C, pushCellDist y_of π_X c = ∑ x ∈ V c, π_X x ∧ π_min ≤ ∑ x ∈ V c, π_X x) ∧
    ((∀ c : Fin C, M_0 ≤ vecNorm (μ c)) →
      ∀ x : X, M_0 - E_tilde ≤ vecNorm (feat x) ∧
        vecNorm (feat x) ≤ vecNorm (μ (y_of x)) + E_tilde ∧
        (E_tilde < M_0 → 0 < vecNorm (feat x))) ∧
    ((∀ c c' : Fin C, c ≠ c' → M_0 ≤ vecNorm (μ c - μ c')) →
      ∀ x x' : X, y_of x ≠ y_of x' →
        M_0 - 2 * E_tilde ≤ vecNorm (feat x - feat x') ∧
        (2 * E_tilde < M_0 → 0 < vecNorm (feat x - feat x'))) := by
  intro V V_drop
  have hdisj : ∀ c₁ c₂ : Fin C, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂) := fun c₁ c₂ hne =>
    Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcover : Finset.univ.biUnion V = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨y_of x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
  have hmass_eq : ∀ c : Fin C, pushCellDist y_of π_X c = ∑ x ∈ V c, π_X x := fun c => by
    unfold pushCellDist
    exact Finset.sum_congr (by ext x; simp [V]) fun _ _ => rfl
  have hsum_one : ∑ c : Fin C, ∑ x ∈ V c, π_X x = 1 :=
    (Finset.sum_congr rfl fun c _ => (hmass_eq c).symm).trans ((pushCellDist_sum y_of π_X).trans hπ_sum)
  have hdrop_empty : V_drop = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      (Finset.mem_filter.mp hx).2 (y_of x) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
  refine ⟨Fintype.card_fin C, hdisj, hcover, hsum_one, by rw [hdrop_empty, Finset.sum_empty],
    fun c => ⟨hmass_eq c, hmass_eq c ▸ hπ_floor c⟩, ?_, ?_⟩
  · intro hμ_lo x
    rw [hdecomp x]
    have hlo : M_0 - E_tilde ≤ vecNorm (μ (y_of x) + e x) := by
      linarith [vecNorm_sub_ge (μ (y_of x)) (e x), hμ_lo (y_of x), he_bd x]
    have hhi : vecNorm (μ (y_of x) + e x) ≤ vecNorm (μ (y_of x)) + E_tilde := by
      linarith [vecNorm_add_le (μ (y_of x)) (e x), he_bd x]
    exact ⟨hlo, hhi, fun hlt => by linarith⟩
  · intro hsep x x' hne
    have hdiff : feat x - feat x' = (μ (y_of x) - μ (y_of x')) + (e x - e x') := by
      rw [hdecomp x, hdecomp x']
      abel
    have herr : vecNorm (e x - e x') ≤ 2 * E_tilde := by
      rw [show e x - e x' = e x + (-e x') by abel]
      have h := vecNorm_add_le (e x) (-e x')
      rw [vecNorm_neg] at h
      linarith [he_bd x, he_bd x']
    have hlo : M_0 - 2 * E_tilde ≤ vecNorm (feat x - feat x') := by
      rw [hdiff]
      linarith [vecNorm_sub_ge (μ (y_of x) - μ (y_of x')) (e x - e x'), hsep (y_of x) (y_of x') hne, herr]
    exact ⟨hlo, fun hlt => by linarith⟩

end
end Paper.Chapters.Ch16b_DimensionalCollapse.MacroValleySeparation
