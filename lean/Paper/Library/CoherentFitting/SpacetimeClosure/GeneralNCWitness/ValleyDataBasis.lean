module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure

/-!
# `GeneralNCWitness.ValleyDataBasis`

General `(N = K * C, C ≥ 2, K ≥ 1, D_perp ≥ 0)` valley indexing, class one-hot + zero-mean
within-valley transverse data `generalNCData`, orthonormal valley-indicator basis
`generalNCValleyBasis`, unconditional valley-subspace CE residual floor, closed-form
general-`C` augmented valley-feature Gram coercivity, and `W₁ *ᵥ x` trace invariance helpers.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCNonlazyWitness

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (logitProb baseResidual)
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss (infoNCELoss infoNCEProb)
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq)
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (base_residual_frobenius_floor_of_loss_gt logitProb_pos logitProb_sum_one)
open Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure

noncomputable section
set_option autoImplicit false

/-- Valley-indexed sample coordinate `(c, j) ↦ j * C + c ∈ Fin (K * C)`. -/
def generalNCValleyIdx {C K : ℕ} (c : Fin C) (j : Fin K) : Fin (K * C) :=
  ⟨j.val * C + c.val, by
    have hj : j.val + 1 ≤ K := j.isLt
    have hmul : (j.val + 1) * C ≤ K * C := Nat.mul_le_mul_right C hj
    rw [Nat.add_mul, one_mul] at hmul
    omega⟩

/-- Class label `s ↦ s % C ∈ Fin C`. -/
def generalNCLabel {C K : ℕ} (hC : 2 ≤ C) (s : Fin (K * C)) : Fin C :=
  ⟨s.val % C, Nat.mod_lt _ (by omega)⟩

/-- Within-valley sample index `s ↦ s / C ∈ Fin K`. -/
def generalNCWithinIdx {C K : ℕ} (_hC : 2 ≤ C) (s : Fin (K * C)) : Fin K :=
  ⟨s.val / C, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq s.isLt (mul_comm K C))⟩

/-- Class one-hot + zero-mean within-valley transverse data `X s ∈ ℝ^{C + K}`. -/
def generalNCData {C K : ℕ} (hC : 2 ≤ C) (D_perp : ℝ)
    (s : Fin (K * C)) : Fin (C + K) → ℝ :=
  Fin.addCases
    (fun c => if c = generalNCLabel hC s then (1 : ℝ) else 0)
    (fun q => D_perp * ((if q = generalNCWithinIdx hC s then (1 : ℝ) else 0) - 1 / (K : ℝ)))

/-- Orthonormal valley-indicator basis `U ∈ ℝ^{(K * C) × C}` (`Uᵀ * U = 1_C`). -/
def generalNCValleyBasis {C K : ℕ} (hC : 2 ≤ C) : Matrix (Fin (K * C)) (Fin C) ℝ :=
  Matrix.of fun s c => if generalNCLabel hC s = c then 1 / Real.sqrt (K : ℝ) else 0

lemma generalNCLabel_idx {C K : ℕ} (hC : 2 ≤ C) (c : Fin C) (j : Fin K) :
    generalNCLabel hC (generalNCValleyIdx c j) = c := by
  apply Fin.ext
  simp only [generalNCLabel, generalNCValleyIdx]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt]

lemma generalNCWithinIdx_idx {C K : ℕ} (hC : 2 ≤ C) (c : Fin C) (j : Fin K) :
    generalNCWithinIdx hC (generalNCValleyIdx c j) = j := by
  apply Fin.ext
  simp only [generalNCWithinIdx, generalNCValleyIdx]
  rw [mul_comm j.val C, Nat.mul_add_div (by omega), Nat.div_eq_of_lt c.isLt, add_zero]

private def generalNCValleyEquiv {C K : ℕ} (hC : 2 ≤ C) : Fin C × Fin K ≃ Fin (K * C) where
  toFun p := generalNCValleyIdx p.1 p.2
  invFun s := (generalNCLabel hC s, generalNCWithinIdx hC s)
  left_inv p := Prod.ext (generalNCLabel_idx hC p.1 p.2) (generalNCWithinIdx_idx hC p.1 p.2)
  right_inv s := by
    apply Fin.ext
    simp only [generalNCValleyIdx, generalNCLabel, generalNCWithinIdx]
    rw [mul_comm]
    exact Nat.div_add_mod s.val C

lemma sum_valleyIdx_eq {C K : ℕ} (hC : 2 ≤ C) (f : Fin (K * C) → ℝ) :
    ∑ s : Fin (K * C), f s = ∑ c : Fin C, ∑ j : Fin K, f (generalNCValleyIdx c j) := by
  rw [← (generalNCValleyEquiv hC).sum_comp, Fintype.sum_prod_type]
  simp [generalNCValleyEquiv]

lemma generalNCData_transverse_sum_zero {C K : ℕ} (hC : 2 ≤ C) (hK : 1 ≤ K)
    (D_perp : ℝ) (c : Fin C) (q : Fin K) :
    ∑ j : Fin K, generalNCData hC D_perp (generalNCValleyIdx c j) (Fin.natAdd C q) = 0 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hterm : ∀ j : Fin K,
      generalNCData hC D_perp (generalNCValleyIdx c j) (Fin.natAdd C q) =
        D_perp * ((if j = q then (1 : ℝ) else 0) - 1 / (K : ℝ)) := fun j => by
    simp only [generalNCData, Fin.addCases_right, generalNCWithinIdx_idx, eq_comm]
  simp only [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hK_pos.ne']
  ring

private lemma generalNCData_vecNormSq_le {C K : ℕ} (hC : 2 ≤ C) (hK : 1 ≤ K)
    (D_perp : ℝ) (s : Fin (K * C)) :
    vecNormSq (generalNCData hC D_perp s) ≤ 1 + D_perp ^ 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  unfold vecNormSq
  rw [Fin.sum_univ_add]
  have hleft : ∑ c : Fin C, (generalNCData hC D_perp s (Fin.castAdd K c)) ^ 2 = 1 := by
    have ht : ∀ c : Fin C, (generalNCData hC D_perp s (Fin.castAdd K c)) ^ 2 =
        if c = generalNCLabel hC s then (1 : ℝ) else 0 := fun c => by
      simp only [generalNCData, Fin.addCases_left]
      split_ifs <;> norm_num
    simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hright : ∑ q : Fin K, (generalNCData hC D_perp s (Fin.natAdd C q)) ^ 2 =
      D_perp ^ 2 * (1 - 1 / (K : ℝ)) := by
    have ht : ∀ q : Fin K, (generalNCData hC D_perp s (Fin.natAdd C q)) ^ 2 =
        D_perp ^ 2 * ((if q = generalNCWithinIdx hC s then (1 : ℝ) else 0) -
          2 / (K : ℝ) * (if q = generalNCWithinIdx hC s then (1 : ℝ) else 0) +
          (1 / (K : ℝ)) ^ 2) := fun q => by
      simp only [generalNCData, Fin.addCases_right]
      split_ifs <;> ring
    simp only [ht, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hK_pos.ne']
    ring
  rw [hleft, hright]
  nlinarith [sq_nonneg D_perp, div_nonneg zero_le_one hK_pos.le]

lemma generalNCData_l2_le {C K : ℕ} (hC : 2 ≤ C) (hK : 1 ≤ K) (D_perp : ℝ) :
    (1 / ((K * C : ℕ) : ℝ)) * ∑ s : Fin (K * C), vecNormSq (generalNCData hC D_perp s) ≤
      1 + D_perp ^ 2 := by
  have hN_pos : (0 : ℝ) < ((K * C : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  have hsum : ∑ s : Fin (K * C), vecNormSq (generalNCData hC D_perp s) ≤
      ((K * C : ℕ) : ℝ) * (1 + D_perp ^ 2) := by
    calc ∑ s : Fin (K * C), vecNormSq (generalNCData hC D_perp s)
        ≤ ∑ _s : Fin (K * C), (1 + D_perp ^ 2) :=
          Finset.sum_le_sum fun s _ => generalNCData_vecNormSq_le hC hK D_perp s
      _ = ((K * C : ℕ) : ℝ) * (1 + D_perp ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  calc (1 / ((K * C : ℕ) : ℝ)) * ∑ s : Fin (K * C), vecNormSq (generalNCData hC D_perp s)
      ≤ (1 / ((K * C : ℕ) : ℝ)) * (((K * C : ℕ) : ℝ) * (1 + D_perp ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 + D_perp ^ 2 := by field_simp [hN_pos.ne']

lemma generalNCData_within_valley_ne {C K : ℕ} (hC : 2 ≤ C) {D_perp : ℝ} (hD : 0 < D_perp)
    (c : Fin C) (j₁ j₂ : Fin K) (hne : j₁ ≠ j₂) :
    generalNCData hC D_perp (generalNCValleyIdx c j₁) ≠
      generalNCData hC D_perp (generalNCValleyIdx c j₂) := by
  intro heq
  have hcoord := congrFun heq (Fin.natAdd C j₁)
  simp only [generalNCData, Fin.addCases_right, generalNCWithinIdx_idx, ↓reduceIte, hne] at hcoord
  nlinarith

lemma generalNCValleyBasis_orthonormal {C K : ℕ} (hC : 2 ≤ C) (hK : 1 ≤ K) :
    (generalNCValleyBasis (K := K) hC)ᵀ * generalNCValleyBasis (K := K) hC = 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  ext c₁ c₂
  rw [Matrix.mul_apply, sum_valleyIdx_eq hC]
  simp only [Matrix.transpose_apply, generalNCValleyBasis, Matrix.of_apply, generalNCLabel_idx]
  by_cases h : c₁ = c₂
  · subst h
    have hinner : ∀ c : Fin C,
        (∑ _j : Fin K, (if c = c₁ then 1 / Real.sqrt (K : ℝ) else 0) *
          (if c = c₁ then 1 / Real.sqrt (K : ℝ) else 0)) =
        if c = c₁ then (K : ℝ) * ((1 / Real.sqrt (K : ℝ)) * (1 / Real.sqrt (K : ℝ))) else 0 := fun c => by
      split_ifs <;> simp [Finset.sum_const, nsmul_eq_mul]
    simp only [hinner, Matrix.one_apply_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [show (1 / Real.sqrt (K : ℝ)) * (1 / Real.sqrt (K : ℝ)) = 1 / (K : ℝ) by
      rw [one_div, ← mul_inv, Real.mul_self_sqrt hK_pos.le, one_div]]
    field_simp [hK_pos.ne']
  · simp only [Matrix.one_apply_ne h]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun _ _ => ?_
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    · simp
    · simp
    · simp

lemma generalNCValleyBasis_valleyConst {C K r : ℕ} (hC : 2 ≤ C) (hK : 1 ≤ K)
    (M : Matrix (Fin (K * C)) (Fin r) ℝ) (g : Fin C → Fin r → ℝ)
    (hconst : ∀ s : Fin (K * C), ∀ j : Fin r, M s j = g (generalNCLabel hC s) j) :
    (∀ c : Fin C, ∀ j : Fin r,
      ((generalNCValleyBasis (K := K) hC)ᵀ * M) c j = Real.sqrt (K : ℝ) * g c j) ∧
    generalNCValleyBasis (K := K) hC * ((generalNCValleyBasis (K := K) hC)ᵀ * M) = M := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hUtM : ∀ c : Fin C, ∀ j : Fin r,
      ((generalNCValleyBasis (K := K) hC)ᵀ * M) c j = Real.sqrt (K : ℝ) * g c j := fun c j => by
    rw [Matrix.mul_apply, sum_valleyIdx_eq hC]
    have hinner : ∀ c' : Fin C,
        (∑ q : Fin K, (generalNCValleyBasis (K := K) hC)ᵀ c (generalNCValleyIdx c' q) *
          M (generalNCValleyIdx c' q) j) =
        if c' = c then Real.sqrt (K : ℝ) * g c j else 0 := fun c' => by
      simp only [Matrix.transpose_apply, generalNCValleyBasis, Matrix.of_apply,
        hconst, generalNCLabel_idx]
      split_ifs with hc
      · subst hc
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, show (K : ℝ) * (1 / Real.sqrt (K : ℝ)) = Real.sqrt (K : ℝ) by
          rw [mul_one_div, div_eq_iff (Real.sqrt_pos.mpr hK_pos).ne',
            Real.mul_self_sqrt hK_pos.le]]
      · simp
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨hUtM, ?_⟩
  ext s j
  rw [Matrix.mul_apply, hconst s j]
  have hterm : ∀ c : Fin C,
      generalNCValleyBasis (K := K) hC s c * ((generalNCValleyBasis (K := K) hC)ᵀ * M) c j =
      if c = generalNCLabel hC s then g (generalNCLabel hC s) j else 0 := fun c => by
    rw [hUtM c j]
    simp only [generalNCValleyBasis, Matrix.of_apply]
    by_cases hc : c = generalNCLabel hC s
    · subst hc
      simp only [↓reduceIte, ← mul_assoc,
        one_div_mul_cancel (Real.sqrt_pos.mpr hK_pos).ne', one_mul]
    · have hne : generalNCLabel hC s ≠ c := fun h => hc h.symm
      simp [hc, hne]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma generalNC_subspace_residual_floor {k m d C K : ℕ} (hC : 2 ≤ C) (hK : 1 ≤ K)
    (W : OrderKJetMotherWavelet) (X : Fin (K * C) → Fin d → ℝ) (θ : BareMLPParam k m d C)
    (hlt : (1 / 4 : ℝ) < bareMLPEmpCELoss W.σ θ X (generalNCLabel hC)) :
    (1 - Real.exp (-(1 / 4 : ℝ))) ^ 2 / ((K : ℝ) ^ 2 * (C : ℝ)) ≤
      frobSq ((generalNCValleyBasis (K := K) hC)ᵀ * Matrix.of fun s c =>
        Real.sqrt ((K * C : ℕ) : ℝ) *
          baseResidual (logitProb fun i' c' => bareMLPLogit W.σ θ (X i') c')
            (generalNCLabel hC) s c) := by
  let y := generalNCLabel (K := K) hC
  let p := logitProb fun i' c' => bareMLPLogit W.σ θ (X i') c'
  let R := Matrix.of fun s c => Real.sqrt ((K * C : ℕ) : ℝ) * baseResidual p y s c
  have hN : 1 ≤ K * C := Nat.mul_pos (by omega) (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  rw [bareMLP_empCELoss_eq_empiricalCELoss] at hlt
  obtain ⟨⟨i_star, _, hgap⟩, _, _, _⟩ :=
    base_residual_frobenius_floor_of_loss_gt (N := K * C) (C := C) hN hC p y
      (fun i c => logitProb_pos (by omega) _ i c)
      (fun i => logitProb_sum_one (by omega) _ i) (by norm_num : (0 : ℝ) < 1 / 4) hlt.le
  set c_star := y i_star
  have hp_le1 : ∀ s : Fin (K * C), p s (y s) ≤ 1 := fun s => by
    have hsum := logitProb_sum_one (by omega) (fun i' c' => bareMLPLogit W.σ θ (X i') c') s
    have hle := Finset.single_le_sum (f := fun c => p s c)
      (fun c _ => (logitProb_pos (by omega) _ s c).le) (Finset.mem_univ (y s))
    linarith
  have hdiag : (1 - Real.exp (-(1 / 4 : ℝ))) / ((K : ℝ) * Real.sqrt (C : ℝ)) ≤
      -((generalNCValleyBasis (K := K) hC)ᵀ * R) c_star c_star := by
    rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    have hnn : ∀ s : Fin (K * C),
        0 ≤ -((generalNCValleyBasis (K := K) hC)ᵀ c_star s * R s c_star) := fun s => by
      simp only [Matrix.transpose_apply, generalNCValleyBasis, R, Matrix.of_apply, baseResidual]
      by_cases hs : generalNCLabel hC s = c_star
      · have hy_eq : c_star = y s := hs.symm
        have hp1 : p s c_star ≤ 1 := by simpa [hy_eq] using hp_le1 s
        simp only [hs, hy_eq, ↓reduceIte]
        have hrew : -((1 / Real.sqrt (K : ℝ)) * (Real.sqrt ((K * C : ℕ) : ℝ) *
            ((1 / ((K * C : ℕ) : ℝ)) * (p s (y s) - 1)))) =
            (1 / Real.sqrt (K : ℝ)) * (Real.sqrt ((K * C : ℕ) : ℝ) *
              ((1 / ((K * C : ℕ) : ℝ)) * (1 - p s (y s)))) := by ring
        rw [hrew]
        have h1m : 0 ≤ 1 - p s (y s) := by linarith [hp_le1 s]
        positivity
      · simp [hs]
    have hsingle := Finset.single_le_sum (fun s _ => hnn s) (Finset.mem_univ i_star)
    have hval : -((generalNCValleyBasis (K := K) hC)ᵀ c_star i_star * R i_star c_star) =
        (1 - p i_star c_star) / ((K : ℝ) * Real.sqrt (C : ℝ)) := by
      have hi_eq : generalNCLabel hC i_star = c_star := rfl
      simp only [Matrix.transpose_apply, generalNCValleyBasis, R, Matrix.of_apply, baseResidual,
        hi_eq, ↓reduceIte]
      have hys : c_star = y i_star := rfl
      simp only [hys, ↓reduceIte]
      have hcast : ((K * C : ℕ) : ℝ) = (K : ℝ) * (C : ℝ) := by push_cast; ring
      rw [hcast, Real.sqrt_mul hK_pos.le]
      have hsqK : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
      have hsqC : Real.sqrt (C : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hC_pos).ne'
      have hCeq : (C : ℝ) = Real.sqrt (C : ℝ) * Real.sqrt (C : ℝ) :=
        (Real.mul_self_sqrt hC_pos.le).symm
      field_simp [hsqK, hsqC, hK_pos.ne', hC_pos.ne']
      rw [hCeq, Real.sqrt_mul_self (Real.sqrt_nonneg _)]
      ring
    rw [hval] at hsingle
    exact (div_le_div_of_nonneg_right hgap (by positivity)).trans hsingle
  have hgap_nn : 0 ≤ (1 - Real.exp (-(1 / 4 : ℝ))) / ((K : ℝ) * Real.sqrt (C : ℝ)) := by
    have : Real.exp (-(1 / 4 : ℝ)) ≤ 1 := (Real.exp_lt_one_iff.mpr (by norm_num)).le
    exact div_nonneg (by linarith) (by positivity)
  have hsq : (1 - Real.exp (-(1 / 4 : ℝ))) ^ 2 / ((K : ℝ) ^ 2 * (C : ℝ)) ≤
      (((generalNCValleyBasis (K := K) hC)ᵀ * R) c_star c_star) ^ 2 := by
    have h1 := pow_le_pow_left₀ hgap_nn hdiag 2
    rw [neg_sq, div_pow, mul_pow, Real.sq_sqrt hC_pos.le] at h1
    exact h1
  refine hsq.trans ?_
  unfold frobSq
  calc (((generalNCValleyBasis (K := K) hC)ᵀ * R) c_star c_star) ^ 2
      ≤ ∑ c : Fin C, (((generalNCValleyBasis (K := K) hC)ᵀ * R) c_star c) ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ c_star)
    _ ≤ ∑ c' : Fin C, ∑ c : Fin C, (((generalNCValleyBasis (K := K) hC)ᵀ * R) c' c) ^ 2 :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ c_star)

lemma generalNC_aug_valley_coercivity {C : ℕ} (hC : 2 ≤ C) (a b : ℝ) (_hb : 0 < b)
    (h_row : Fin C → Fin (C + 1) → ℝ)
    (h_cls : ∀ c c' : Fin C, h_row c c'.castSucc = if c = c' then a + b else a) :
    let M : Matrix (Fin C) (Fin (C + 2)) ℝ := Matrix.of fun c => Fin.snoc (h_row c) (1 : ℝ)
    let μ_raw : ℝ := b ^ 2 / (2 + (C : ℝ) * a ^ 2)
    ∀ v : Fin C → ℝ, μ_raw * (v ⬝ᵥ v) ≤ (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) := by
  intro M μ_raw v
  set S : ℝ := ∑ c : Fin C, v c
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hquad_ge : (∑ c' : Fin C, (b * v c' + a * S) ^ 2) + S ^ 2 ≤ (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) := by
    unfold dotProduct
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hbias : (Mᵀ *ᵥ v) (Fin.last (C + 1)) = S := by
      simp [Matrix.mulVec, dotProduct, M, Fin.snoc, S]
    have hcls : ∀ c' : Fin C, (Mᵀ *ᵥ v) c'.castSucc.castSucc = b * v c' + a * S := fun c' => by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Fin.snoc_castSucc, h_cls]
      have ht : ∀ c : Fin C, (if c = c' then a + b else a) * v c =
          (if c = c' then b * v c else 0) + a * v c := fun c => by split_ifs <;> ring
      simp only [ht, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
      rfl
    have hsum_eq :
        ∑ c' : Fin C, (Mᵀ *ᵥ v) c'.castSucc.castSucc * (Mᵀ *ᵥ v) c'.castSucc.castSucc =
        ∑ c' : Fin C, (b * v c' + a * S) ^ 2 :=
      Finset.sum_congr rfl fun c' _ => by rw [hcls c']; ring
    rw [hsum_eq, hbias, show S * S = S ^ 2 by ring]
    linarith [mul_self_nonneg ((Mᵀ *ᵥ v) (Fin.last C).castSucc)]
  set α : ℝ := (C : ℝ) * a ^ 2 + 1
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hpt : ∀ c' : Fin C,
      (b * v c') ^ 2 / (1 + α) ≤ (b * v c' + a * S) ^ 2 + (a * S) ^ 2 / α := fun c' => by
    rw [div_le_iff₀ (by linarith : 0 < 1 + α)]
    have hid : (α * (b * v c' + a * S) + a * S) ^ 2 ≥ 0 := sq_nonneg _
    have hmul : α * (b * v c') ^ 2 ≤
        α * (1 + α) * (b * v c' + a * S) ^ 2 + (1 + α) * (a * S) ^ 2 := by
      nlinarith [show b * v c' = (b * v c' + a * S) - a * S by ring]
    exact le_of_mul_le_mul_left (hmul.trans_eq (by field_simp [hα_pos.ne'])) hα_pos
  have hsum := Finset.sum_le_sum fun c' (_ : c' ∈ Finset.univ) => hpt c'
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div] at hsum
  have hL : ∑ c' : Fin C, (b * v c') ^ 2 = b ^ 2 * (v ⬝ᵥ v) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  have hR : ∑ _c' : Fin C, (a * S) ^ 2 = (C : ℝ) * a ^ 2 * S ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hL, hR] at hsum
  have hS_le : (C : ℝ) * a ^ 2 * S ^ 2 / α ≤ S ^ 2 := by
    rw [div_le_iff₀ hα_pos]
    dsimp [α]
    nlinarith [sq_nonneg S, sq_nonneg a]
  have h1α : 1 + α = 2 + (C : ℝ) * a ^ 2 := by dsimp [α]; ring
  rw [h1α, show b ^ 2 * (v ⬝ᵥ v) / (2 + (C : ℝ) * a ^ 2) = μ_raw * (v ⬝ᵥ v) by
    dsimp [μ_raw]; ring] at hsum
  linarith

lemma exp_one_le_three_nc : Real.exp 1 ≤ 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have hm := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hm
    linarith
  rw [show Real.exp 1 = Real.exp (1 / 6 : ℝ) ^ 6 by rw [← Real.exp_nat_mul]; norm_num]
  exact (pow_le_pow_left₀ hpos.le h2 6).trans (by norm_num)

lemma quarter_lt_log_three_halves_nc : (1 / 4 : ℝ) < Real.log (3 / 2 : ℝ) := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have hm := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hm
    linarith
  have hlt : Real.exp (1 / 4 : ℝ) < 3 / 2 := lt_of_le_of_lt h2 (by norm_num)
  have hlog := Real.log_lt_log hpos hlt
  rwa [Real.log_exp] at hlog

lemma bareMLPZTrace_eq_of_W1_mulVec_eq {k m d C : ℕ} (σ : ℝ → ℝ)
    (θ : BareMLPParam k m d C) {x₁ x₂ : Fin d → ℝ} (hx : θ.W₁ *ᵥ x₁ = θ.W₁ *ᵥ x₂) :
    ∀ ℓ : Fin (k + 2), bareMLPZTrace σ θ x₁ ℓ = bareMLPZTrace σ θ x₂ ℓ := by
  refine Fin.induction ?_ fun j ih => ?_
  · rw [bareMLPZTrace_zero, bareMLPZTrace_zero, hx]
  · rw [bareMLPZTrace_succ, bareMLPZTrace_succ]
    congr 2
    ext i
    unfold bareMLPHTrace
    rw [ih]

lemma bareMLPDeltaTrace_eq_of_W1_mulVec_eq {k m d C : ℕ} (W : OrderKJetMotherWavelet)
    (θ : BareMLPParam k m d C) {x₁ x₂ : Fin d → ℝ} (hx : θ.W₁ *ᵥ x₁ = θ.W₁ *ᵥ x₂) (y_c : Fin C) :
    ∀ ℓ : Fin (k + 2), bareMLPDeltaTrace W θ x₁ y_c ℓ = bareMLPDeltaTrace W θ x₂ y_c ℓ := by
  have hz := bareMLPZTrace_eq_of_W1_mulVec_eq W.σ θ hx
  have hh : bareMLPHTrace W.σ θ x₁ (Fin.last (k + 1)) = bareMLPHTrace W.σ θ x₂ (Fin.last (k + 1)) := by
    ext i
    unfold bareMLPHTrace
    rw [hz]
  have hlog : bareMLPLogit W.σ θ x₁ = bareMLPLogit W.σ θ x₂ := by
    ext c
    simp only [bareMLPLogit, Pi.add_apply, hh]
  intro ℓ
  have hrev : ∀ r : Fin (k + 2),
      bareMLPDeltaTrace W θ x₁ y_c r.rev = bareMLPDeltaTrace W θ x₂ y_c r.rev := by
    refine Fin.induction ?_ fun r ih => ?_
    · rw [Fin.rev_zero, bareMLPDeltaTrace_last, bareMLPDeltaTrace_last]
      ext i
      simp only [hz, bareMLPLogitGrad, hlog]
    · rw [Fin.rev_castSucc] at ih
      rw [Fin.rev_succ, bareMLPDeltaTrace_castSucc, bareMLPDeltaTrace_castSucc]
      ext j
      rw [hz, ih]
  simpa using hrev ℓ.rev

lemma generalNC_small_one_logit_bounds {C : ℕ} (hC : 2 ≤ C) (c0 : Fin C)
    (f : Fin C → ℝ) {u : ℝ} (hu : |u| ≤ 1 / 4)
    (hf : ∀ c : Fin C, f c = if c = c0 then u else 0) :
    (∀ y_c : Fin C, (1 / 4 : ℝ) < infoNCELoss 1 y_c f) ∧
    (1 / 4 : ℝ) ≤ 1 - infoNCEProb 1 f c0 := by
  have hne_exists : ∃ c1 : Fin C, c1 ≠ c0 := by
    by_cases h0 : c0.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
  obtain ⟨c1, hc1_ne⟩ := hne_exists
  refine ⟨fun y_c => ?_, ?_⟩
  · have hdiff_ge : ∀ c : Fin C, -(1 / 4 : ℝ) ≤ f c - f y_c := fun c => by
      rw [hf c, hf y_c]
      have habs := abs_le.mp hu
      split_ifs <;> linarith
    let c_alt : Fin C := if y_c = c0 then c1 else c0
    have hc_alt_ne : c_alt ≠ y_c := by
      dsimp [c_alt]; split_ifs with h
      · rw [h]; exact hc1_ne
      · exact Ne.symm h
    have hsum_ge : (3 / 2 : ℝ) ≤ ∑ c : Fin C, Real.exp (f c - f y_c) := by
      have hpair : Real.exp (f y_c - f y_c) + Real.exp (f c_alt - f y_c) ≤
          ∑ c : Fin C, Real.exp (f c - f y_c) := by
        calc Real.exp (f y_c - f y_c) + Real.exp (f c_alt - f y_c)
            = ∑ c ∈ ({y_c, c_alt} : Finset (Fin C)), Real.exp (f c - f y_c) := by
              rw [Finset.sum_pair hc_alt_ne.symm]
          _ ≤ ∑ c : Fin C, Real.exp (f c - f y_c) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => (Real.exp_pos _).le
      have h1 : Real.exp (f y_c - f y_c) = 1 := by simp
      have h2 : (3 / 4 : ℝ) ≤ Real.exp (f c_alt - f y_c) :=
        (by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))] :
          (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ))).trans (Real.exp_le_exp.mpr (hdiff_ge c_alt))
      linarith
    unfold infoNCELoss
    simp only [div_one]
    have hfac : ∑ c : Fin C, Real.exp (f c) =
        Real.exp (f y_c) * ∑ c : Fin C, Real.exp (f c - f y_c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [hfac, Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
    linarith [quarter_lt_log_three_halves_nc.trans_le (Real.log_le_log (by norm_num) hsum_ge)]
  · unfold infoNCEProb
    simp only [div_one]
    have htot_pos : 0 < ∑ c : Fin C, Real.exp (f c) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨c0, Finset.mem_univ _⟩
    have hsplit : ∑ c : Fin C, Real.exp (f c) =
        Real.exp (f c0) + ∑ c ∈ Finset.univ.erase c0, Real.exp (f c) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ c0)).symm
    have hrem_ge : (1 : ℝ) ≤ ∑ c ∈ Finset.univ.erase c0, Real.exp (f c) := by
      have hc1_val : Real.exp (f c1) = 1 := by simp [hf c1, hc1_ne]
      rw [← hc1_val]
      exact Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le)
        (Finset.mem_erase.mpr ⟨hc1_ne, Finset.mem_univ _⟩)
    have hf0_le : Real.exp (f c0) ≤ 3 := by
      have h1 : f c0 ≤ 1 := by
        have hfc0 : f c0 = u := by simp [hf c0]
        linarith [hfc0, (abs_le.mp hu).2]
      exact (Real.exp_le_exp.mpr h1).trans exp_one_le_three_nc
    rw [one_sub_div htot_pos.ne', le_div_iff₀ htot_pos]
    linarith

end
end Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCNonlazyWitness
