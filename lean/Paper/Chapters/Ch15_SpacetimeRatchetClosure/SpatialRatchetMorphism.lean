module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.BulkUnsaturationAMGM
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.SecantBregmanRidge
public import Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetFlow
public import Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
public import Paper.Chapters.Ch11_GrassmannianMatrixAMGM.MatrixAMGMPinching
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-!
# `Paper.Chapters.Ch15_SpacetimeRatchetClosure.SpatialRatchetMorphism`

Chapter 15 (`\label{prop:ch10-deep-closure-phase}`):
Spatial Ratchet Flow Instantiation (`ℓ ↦ ℓ + 1`), Bulk-Outlier Matrix AM–GM Floor,
Ridge-Mahalanobis Split Ceiling, Arbitrary-Depth Spatial Chain, and Data-Laplacian SNR Dichotomy.
-/

namespace Paper.Chapters.Ch15_SpacetimeRatchetClosure.SpatialRatchetMorphism

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.DeepClosure
export Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetFlow
  (spatialLayerRatchetCocycle_spec)
export Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
  (spatial_multilayer_ratchet_chain_closure spatial_multilayer_concrete_witness)

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Arbitrary-`(L, r)` bulk-projected Matrix AM–GM floor: replaces uniform `dMin`
by bulk threshold `d0` on `U l` (`S l = Finset.univ \ U l`), subtracting only `F_S l`. -/
theorem bulk_outlier_matrix_amgm_floor {L r m : ℕ} (hr : 0 < r)
    (U : Fin L → Finset (Fin m))
    (d : Fin L → Fin m → ℝ) {d0 : ℝ} (hd0 : 0 ≤ d0)
    (hd_bulk : ∀ l : Fin L, ∀ j ∈ U l, d0 ≤ d l j)
    (C : Fin (L + 1) → Matrix (Fin m) (Fin r) ℝ)
    (V : Fin L → Matrix (Fin m) (Fin r) ℝ)
    (M : Matrix (Fin r) (Fin r) ℝ) :
    let projS : Fin L → Matrix (Fin m) (Fin m) ℝ :=
      fun l => Matrix.diagonal (fun j => if j ∈ U l then 0 else 1)
    let F : Fin L → Matrix (Fin r) (Fin r) ℝ := fun l => (V l)ᵀ * C l.succ
    let F_S : Fin L → Matrix (Fin r) (Fin r) ℝ := fun l => (V l)ᵀ * projS l * C l.succ
    let Dd : Fin L → Matrix (Fin m) (Fin m) ℝ := fun l => Matrix.diagonal (d l)
    let G : Fin (L + 1) → Matrix (Fin r) (Fin r) ℝ := fun k => (C k)ᵀ * C k
    let K : Fin (L + 1) → ℝ := Fin.lastCases ((Mᵀ * M) * G (Fin.last L)).trace
      (fun l => ((Mᵀ * ((V l)ᵀ * Dd l ^ 2 * V l) * M) * G l.castSucc).trace)
    ((L + 1 : ℕ) : ℝ) * (r : ℝ) * (|M.det| ^ 2) ^ ((1 : ℝ) / (r : ℝ)) *
      d0 ^ ((2 * (L : ℝ)) / ((L + 1 : ℕ) : ℝ)) *
      ((G 0).det * ∏ l : Fin L, (F l - F_S l).det ^ 2) ^
        ((1 : ℝ) / ((r : ℝ) * ((L + 1 : ℕ) : ℝ))) ≤
      ∑ k : Fin (L + 1), K k := by
  intro projS F F_S Dd G K
  let projU : Fin L → Matrix (Fin m) (Fin m) ℝ :=
    fun l => Matrix.diagonal (fun j => if j ∈ U l then 1 else 0)
  let Cb : Fin (L + 1) → Matrix (Fin m) (Fin r) ℝ :=
    Fin.cases (C 0) (fun l => projU l * C l.succ)
  let Vb : Fin L → Matrix (Fin m) (Fin r) ℝ := fun l => projU l * V l
  let RC : Fin (L + 1) → Matrix (Fin m) (Fin r) ℝ :=
    Fin.cases 0 (fun l => projS l * C l.succ)
  have hprojU_idem : ∀ l : Fin L, (projU l)ᵀ * projU l = projU l := fun l => by
    dsimp [projU]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext j; split_ifs <;> ring
  have hprojS_idem : ∀ l : Fin L, (projS l)ᵀ * projS l = projS l := fun l => by
    dsimp [projS]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext j; split_ifs <;> ring
  have hproj_add : ∀ l : Fin L, projU l + projS l = 1 := fun l => by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hj : i ∈ U l <;> simp [projU, projS, hj]
    · simp [projU, projS, hij]
  have hG_decomp : ∀ k : Fin (L + 1), G k = (Cb k)ᵀ * Cb k + (RC k)ᵀ * RC k := by
    refine Fin.cases ?_ ?_
    · simp [G, Cb, RC]
    · intro l
      simp only [G, Cb, RC, Fin.cases_succ, Matrix.transpose_mul, Matrix.mul_assoc]
      calc (C l.succ)ᵀ * C l.succ
          = (C l.succ)ᵀ * ((projU l + projS l) * C l.succ) := by rw [hproj_add l, Matrix.one_mul]
        _ = (C l.succ)ᵀ * (projU l * C l.succ) + (C l.succ)ᵀ * (projS l * C l.succ) := by
            rw [Matrix.add_mul, Matrix.mul_add]
        _ = (C l.succ)ᵀ * ((projU l)ᵀ * (projU l * C l.succ)) +
              (C l.succ)ᵀ * ((projS l)ᵀ * (projS l * C l.succ)) := by
            rw [← Matrix.mul_assoc (projU l)ᵀ, hprojU_idem l,
                ← Matrix.mul_assoc (projS l)ᵀ, hprojS_idem l]
  have hF_eq : ∀ l : Fin L, (Vb l)ᵀ * Cb l.succ = F l - F_S l := fun l => by
    dsimp [Vb, Cb, F, F_S]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (projU l)ᵀ, hprojU_idem l]
    have hU : projU l = 1 - projS l := eq_sub_iff_add_eq.mpr (hproj_add l)
    rw [hU, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
    simp [Matrix.mul_assoc]
  have hbase := Paper.Chapters.Ch11_GrassmannianMatrixAMGM.MatrixAMGMPinching.arbitrary_depth_rank_gram_amgm_floor
    hr Cb Vb M hd0
  dsimp only at hbase
  have hG0_eq : ((Cb 0)ᵀ * Cb 0) = G 0 := by simp [Cb, G]
  have hprod_eq : (∏ l : Fin L, ((Vb l)ᵀ * Cb l.succ).det ^ 2) =
      ∏ l : Fin L, (F l - F_S l).det ^ 2 :=
    Finset.prod_congr rfl fun l _ => by rw [hF_eq l]
  rw [hG0_eq, hprod_eq] at hbase
  refine hbase.trans (Finset.sum_le_sum fun k _ => ?_)
  refine Fin.lastCases ?_ ?_ k
  · simp only [K, Fin.lastCases_last]
    rw [hG_decomp (Fin.last L), Matrix.mul_add, Matrix.trace_add]
    linarith [trace_gram_mul_gram_nonneg M (RC (Fin.last L))]
  · intro l
    simp only [K, Fin.lastCases_castSucc]
    let w : Fin m → ℝ := fun j => d l j ^ 2 - if j ∈ U l then d0 ^ 2 else 0
    have hw_nn : ∀ j : Fin m, 0 ≤ w j := fun j => by
      dsimp [w]
      split_ifs with hj
      · have hdl : d0 ≤ d l j := hd_bulk l j hj
        nlinarith
      · rw [sub_zero]; exact sq_nonneg (d l j)
    let RV : Matrix (Fin m) (Fin r) ℝ := Matrix.diagonal (fun j => Real.sqrt (w j)) * V l
    have hV_decomp : (V l)ᵀ * Dd l ^ 2 * V l =
        d0 ^ 2 • ((Vb l)ᵀ * Vb l) + RVᵀ * RV := by
      have hRV : RVᵀ * RV = (V l)ᵀ * Matrix.diagonal w * V l := by
        dsimp [RV]
        rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
        have hdiag : Matrix.diagonal (fun j => Real.sqrt (w j)) *
            Matrix.diagonal (fun j => Real.sqrt (w j)) = Matrix.diagonal w := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext j; exact Real.mul_self_sqrt (hw_nn j)
        calc (V l)ᵀ * Matrix.diagonal (fun j => Real.sqrt (w j)) *
              (Matrix.diagonal (fun j => Real.sqrt (w j)) * V l)
            = (V l)ᵀ * (Matrix.diagonal (fun j => Real.sqrt (w j)) *
                Matrix.diagonal (fun j => Real.sqrt (w j))) * V l := by simp only [Matrix.mul_assoc]
          _ = (V l)ᵀ * Matrix.diagonal w * V l := by rw [hdiag]
      have hVb : d0 ^ 2 • ((Vb l)ᵀ * Vb l) =
          (V l)ᵀ * Matrix.diagonal (fun j => if j ∈ U l then d0 ^ 2 else 0) * V l := by
        dsimp [Vb]
        rw [Matrix.transpose_mul]
        calc d0 ^ 2 • ((V l)ᵀ * (projU l)ᵀ * (projU l * V l))
            = d0 ^ 2 • ((V l)ᵀ * ((projU l)ᵀ * projU l) * V l) := by simp only [Matrix.mul_assoc]
          _ = d0 ^ 2 • ((V l)ᵀ * projU l * V l) := by rw [hprojU_idem l]
          _ = (V l)ᵀ * (d0 ^ 2 • projU l) * V l := by simp [Matrix.mul_smul, Matrix.smul_mul]
          _ = (V l)ᵀ * Matrix.diagonal (fun j => if j ∈ U l then d0 ^ 2 else 0) * V l := by
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; by_cases hj : i ∈ U l <;> simp [projU, hj]
              · simp [projU, hij]
      have hDd2 : Dd l ^ 2 = Matrix.diagonal (fun j => d l j ^ 2) := by
        dsimp [Dd]; rw [sq, Matrix.diagonal_mul_diagonal]; congr 1; ext j; ring
      have hw_sum : Matrix.diagonal (fun j => d l j ^ 2) =
          Matrix.diagonal (fun j => if j ∈ U l then d0 ^ 2 else 0) + Matrix.diagonal w := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [w]
        · simp [hij]
      rw [hRV, hVb, hDd2, hw_sum, Matrix.mul_add, Matrix.add_mul]
    have hA_eq : Mᵀ * ((V l)ᵀ * Dd l ^ 2 * V l) * M =
        (d0 • (Vb l * M))ᵀ * (d0 • (Vb l * M)) + (RV * M)ᵀ * (RV * M) := by
      rw [hV_decomp, Matrix.mul_add, Matrix.add_mul]
      congr 1
      · simp [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, sq, Matrix.mul_assoc]
      · simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have hK_bulk_eq : d0 ^ 2 * ((Mᵀ * ((Vb l)ᵀ * Vb l) * M) * ((Cb l.castSucc)ᵀ * Cb l.castSucc)).trace =
        (((d0 • (Vb l * M))ᵀ * (d0 • (Vb l * M))) * ((Cb l.castSucc)ᵀ * Cb l.castSucc)).trace := by
      have h1 : (d0 • (Vb l * M))ᵀ * (d0 • (Vb l * M)) = d0 ^ 2 • (Mᵀ * ((Vb l)ᵀ * Vb l) * M) := by
        simp [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, sq, Matrix.mul_assoc]
      rw [h1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hK_bulk_eq, hA_eq, hG_decomp l.castSucc, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have hnn1 := trace_gram_mul_gram_nonneg (d0 • (Vb l * M)) (RC l.castSucc)
    have hnn2 := trace_gram_mul_gram_nonneg (RV * M) (Cb l.castSucc)
    have hnn3 := trace_gram_mul_gram_nonneg (RV * M) (RC l.castSucc)
    linarith


/-- Theorem 4(2b) (`finite-step verification`, `0 < lam`): split Mahalanobis ceilings `‖h‖₂² + ‖d‖₂² / lam` and `2×`. -/
theorem ridge_mahalanobis_split_ceiling {m_out m_in : ℕ}
    (A : Fin m_out → Fin m_in → ℝ) (h : Fin m_in → ℝ) (d vz : Fin m_out → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hvz : ∀ i, ∑ j, A i j * (∑ k, A k j * vz k) + lam * vz i = (∑ j, A i j * h j) + d i) :
    (∑ i, ((∑ j, A i j * h j) + d i) * vz i ≤ (∑ j, h j ^ 2) + (1 / lam) * (∑ i, d i ^ 2)) ∧
    (∑ i, ((∑ j, A i j * h j) + d i) * vz i ≤ 2 * (∑ j, h j ^ 2) + (2 / lam) * (∑ i, d i ^ 2)) := by
  have hm := ridge_master_bound A h d vz lam hvz
  have hsq2 : 2 * (∑ i, d i * vz i) - lam * (∑ i, vz i ^ 2) ≤ (1 / lam) * (∑ i, d i ^ 2) := by
    simpa [Finset.sum_sub_distrib, ← Finset.mul_sum] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      show 2 * (d i * vz i) - lam * vz i ^ 2 ≤ (1 / lam) * d i ^ 2 by
        have hid : (1 / lam) * d i ^ 2 - (2 * (d i * vz i) - lam * vz i ^ 2) =
            lam * (vz i - d i / lam) ^ 2 := by field_simp [hlam.ne']; ring
        linarith [mul_nonneg hlam.le (sq_nonneg (vz i - d i / lam))]
  have hsharp : ∑ i, ((∑ j, A i j * h j) + d i) * vz i ≤ (∑ j, h j ^ 2) + (1 / lam) * (∑ i, d i ^ 2) := by linarith
  exact ⟨hsharp, by
    rw [show (2 / lam) = 2 * (1 / lam) by ring, mul_assoc]
    linarith [(by positivity : 0 ≤ (∑ j, h j ^ 2) + (1 / lam) * (∑ i, d i ^ 2))]⟩

end
end
end Paper.Chapters.Ch15_SpacetimeRatchetClosure.SpatialRatchetMorphism
