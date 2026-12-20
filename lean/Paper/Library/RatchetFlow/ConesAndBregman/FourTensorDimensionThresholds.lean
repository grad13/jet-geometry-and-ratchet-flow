module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.ConesAndBregman.FourTensorOrthogonality
public import Mathlib.Tactic

/-!
# Paper.Library.RatchetFlow.ConesAndBregman.FourTensorDimensionThresholds — Low-Dim Vanishing, `n = 4` Weyl Witness & Holonomy Defect

Low-dimensional collapse (`algCurv_pure_scalar_of_n_eq_2`, `traceFreePart_eq_zero_of_n_eq_3`),
bivector-Gram realization (`gramBivector_eq_half_kulkarniNomizu`), constructive `n = 4`
non-vanishing pure-Weyl witness (`traceFreePart_nonzero_witness_n4`), and skew half-adder holonomy
Bianchi defect (`holonomy_skewAlternation_eq_four_thirds_wedge`).
-/

namespace Paper.Library.RatchetFlow.ConesAndBregman.FourTensorOrthogonality

open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Thm 4**: Exact `n = 2` Pure Scalar Curvature Collapse (`Z ≡ 0, W ≡ 0`). -/
theorem algCurv_pure_scalar_of_n_eq_2 (R : AlgCurvTensor 2) :
    (∀ j l, (tracelessMat (singleTrace R.toSym2Bivector)).val j l = 0) ∧
    (∀ i j k l, R.val i j k l = (scalarPart R).val i j k l) ∧
    bivFrobNormSq R.toSym2Bivector = 4 * (R.val 0 1 0 1) ^ 2 := by
  have h11 : ∀ a k l, R.val a a k l = 0 := fun a k l => by linarith [R.skew1 a a k l]
  have h22 : ∀ i j b, R.val i j b b = 0 := fun i j b => by linarith [R.skew2 i j b b]
  have h1001 : R.val 1 0 0 1 = -R.val 0 1 0 1 := R.skew1 1 0 0 1
  have h0110 : R.val 0 1 1 0 = -R.val 0 1 0 1 := R.skew2 0 1 1 0
  have h1010 : R.val 1 0 1 0 = R.val 0 1 0 1 := by rw [R.skew1 1 0 1 0, h0110, neg_neg]
  have hric00 : (singleTrace R.toSym2Bivector).val 0 0 = R.val 0 1 0 1 := by dsimp [singleTrace]; rw [Fin.sum_univ_two, h11 0 0 0, zero_add, h1010]
  have hric11 : (singleTrace R.toSym2Bivector).val 1 1 = R.val 0 1 0 1 := by dsimp [singleTrace]; rw [Fin.sum_univ_two, h11 1 1 1, add_zero]
  have hric01 : (singleTrace R.toSym2Bivector).val 0 1 = 0 := by dsimp [singleTrace]; rw [Fin.sum_univ_two, h11 0 0 1, h22 1 0 1, add_zero]
  have hric10 : (singleTrace R.toSym2Bivector).val 1 0 = 0 := by rw [(singleTrace R.toSym2Bivector).symm 1 0, hric01]
  have hscal : scalarCurv R.toSym2Bivector = 2 * R.val 0 1 0 1 := by dsimp [scalarCurv, matTrace]; rw [Fin.sum_univ_two, hric00, hric11]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro j l; dsimp [tracelessMat, subSymMat, smulSymMat, SymMat.id]
    change (singleTrace R.toSym2Bivector).val j l -
      (scalarCurv R.toSym2Bivector / ((2 : ℕ) : ℝ)) * (if j = l then 1 else 0) = 0
    rw [hscal]; fin_cases j <;> fin_cases l <;> simp [hric00, hric01, hric10, hric11]
  · intro i j k l; dsimp [scalarPart, smulCurv, kulkarniNomizu, SymMat.id]; rw [hscal]
    fin_cases i <;> fin_cases j
    all_goals fin_cases k <;> fin_cases l
    all_goals simp [h11, h22, h1001, h0110, h1010]
    all_goals ring
  · dsimp [bivFrobNormSq, bivFrobInner]; simp only [Fin.sum_univ_two, h11, h22, h1001, h0110, h1010]; ring

/-- **Thm 5**: Exact `n = 3` Vanishing of the Weyl Tensor (`W ≡ 0`). -/
theorem traceFreePart_eq_zero_of_n_eq_3 (R : AlgCurvTensor 3) :
    ∀ i j k l, (traceFreePart R).val i j k l = 0 := by
  let W := (traceFreePart R).toSym2Bivector
  have hRic : ∀ j l, (singleTrace W).val j l = 0 :=
    singleTrace_traceFreePart_eq_zero (by omega : 3 ≤ 3) R
  have h11 : ∀ a k l, W.val a a k l = 0 := fun a k l => by linarith [W.skew1 a a k l]
  have h22 : ∀ i j b, W.val i j b b = 0 := fun i j b => by linarith [W.skew2 i j b b]
  have h2021 : W.val 2 0 2 1 = 0 := by have h := hRic 0 1; dsimp [singleTrace] at h; rw [Fin.sum_univ_three, h11 0 0 1, h22 1 0 1] at h; linarith
  have h1012 : W.val 1 0 1 2 = 0 := by have h := hRic 0 2; dsimp [singleTrace] at h; rw [Fin.sum_univ_three, h11 0 0 2, h22 2 0 2] at h; linarith
  have h0102 : W.val 0 1 0 2 = 0 := by have h := hRic 1 2; dsimp [singleTrace] at h; rw [Fin.sum_univ_three, h11 1 1 2, h22 2 1 2] at h; linarith
  have hdiag0 : W.val 0 1 0 1 + W.val 0 2 0 2 = 0 := by
    have ha := hRic 0 0; dsimp [singleTrace] at ha; rw [Fin.sum_univ_three, h11 0 0 0] at ha
    rw [W.skew1 1 0 1 0, W.skew2 0 1 1 0, W.skew1 2 0 2 0, W.skew2 0 2 2 0] at ha; linarith
  have hdiag1 : W.val 0 1 0 1 + W.val 1 2 1 2 = 0 := by
    have hb := hRic 1 1; dsimp [singleTrace] at hb; rw [Fin.sum_univ_three, h11 1 1 1] at hb
    rw [W.skew1 2 1 2 1, W.skew2 1 2 2 1] at hb; linarith
  have hdiag2 : W.val 0 2 0 2 + W.val 1 2 1 2 = 0 := by
    have hc := hRic 2 2; dsimp [singleTrace] at hc; rw [Fin.sum_univ_three, h11 2 2 2] at hc; linarith
  have h0101 : W.val 0 1 0 1 = 0 := by linarith
  have h0202 : W.val 0 2 0 2 = 0 := by linarith
  have h1212 : W.val 1 2 1 2 = 0 := by linarith
  have htriple : ∀ a b c : Fin 3, W.val a b a c = 0 := fun a b c => by
    fin_cases a <;> fin_cases b
    all_goals fin_cases c
    all_goals first
      | exact h11 _ _ _ | exact h22 _ _ _ | exact h0101 | exact h0202 | exact h1212
      | exact h0102 | exact h1012 | exact h2021
      | (rw [W.pair_symm]; first | exact h0102 | exact h1012 | exact h2021)
      | (rw [W.skew1, W.skew2, neg_neg]; first | exact h0101 | exact h0202 | exact h1212)
  intro i j k l
  have hdisj : i = j ∨ k = l ∨ i = k ∨ i = l ∨ j = k ∨ j = l := by omega
  rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h11 _ _ _
  · exact h22 _ _ _
  · exact htriple i j l
  · rw [W.skew2 i j k i, htriple i j k, neg_zero]
  · rw [W.skew1 i j j l, htriple j i l, neg_zero]
  · rw [W.skew1 i j k j, W.skew2 j i k j, htriple j i k, neg_neg]

/-- **Thm 6**: Bivector-Gram Realization `ℛ^∧(H) = (1/2) (G ⧓ G)` for Arbitrary Width `m` & Dim `n`. -/
theorem gramBivector_eq_half_kulkarniNomizu {m n : ℕ} (H : Fin m → Fin n → ℝ) :
    let G : SymMat n := ⟨fun i j => ∑ u : Fin m, H u i * H u j,
      fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩
    ∀ i j k l, (G.val i k * G.val j l - G.val i l * G.val j k) =
      (1 / 2 : ℝ) * (kulkarniNomizu G G).val i j k l := by
  intro G i j k l; dsimp [kulkarniNomizu]; ring

def coordProj {n : ℕ} (a : Fin n) : SymMat n :=
  ⟨fun i j => if i = a ∧ j = a then 1 else 0, fun i j => by
    by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj]⟩

/-- **Thm 7**: Constructive `n = 4` Non-Vanishing Pure-Weyl Witness (`Ric(W4) = 0`, `‖W4‖_F² = 16`). -/
theorem traceFreePart_nonzero_witness_n4 :
    ∃ W4 : AlgCurvTensor 4,
      (∀ j l, (singleTrace W4.toSym2Bivector).val j l = 0) ∧
      (∀ i j k l, (traceFreePart W4).val i j k l = W4.val i j k l) ∧
      bivFrobNormSq W4.toSym2Bivector = 16 := by
  let E : Fin 4 → SymMat 4 := coordProj
  let K01 := kulkarniNomizu (E 0) (E 1); let K23 := kulkarniNomizu (E 2) (E 3)
  let K02 := kulkarniNomizu (E 0) (E 2); let K13 := kulkarniNomizu (E 1) (E 3)
  let W4 := subCurv (subCurv (addCurv K01 K23) K02) K13
  have hRic_coord : ∀ a b : Fin 4, a ≠ b → ∀ j l,
      (singleTrace (kulkarniNomizu (E a) (E b)).toSym2Bivector).val j l = (E a).val j l + (E b).val j l := by
    intro a b hab j l
    rw [(singleTrace_kulkarniNomizu_and_adjoint (E a) (E b) (kulkarniNomizu (E a) (E b)).toSym2Bivector).1 j l]
    have htr : ∀ c : Fin 4, matTrace (E c) = 1 := fun c => by simp [E, coordProj, matTrace]
    have hmul : ∑ i : Fin 4, ((E a).val j i * (E b).val i l + (E b).val j i * (E a).val i l) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_; dsimp [E, coordProj]
      by_cases hi : i = a
      · simp [hi, hab]
      · simp [hi]
    rw [htr a, htr b, hmul]; ring
  have hRicW : ∀ j l, (singleTrace W4.toSym2Bivector).val j l = 0 := by
    intro j l; dsimp [W4]
    rw [singleTrace_sub, singleTrace_sub, singleTrace_add, hRic_coord 0 1 (by decide) j l,
      hRic_coord 2 3 (by decide) j l, hRic_coord 0 2 (by decide) j l,
      hRic_coord 1 3 (by decide) j l]; ring
  have hWeyl : ∀ i j k l, (traceFreePart W4).val i j k l = W4.val i j k l := by
    intro i j k l
    have hs : scalarCurv W4.toSym2Bivector = 0 := by dsimp [scalarCurv, matTrace]; simp [hRicW]
    have hRic0 : ∀ a b, (tracelessMat (singleTrace W4.toSym2Bivector)).val a b = 0 := fun a b => by
      dsimp [tracelessMat, subSymMat, smulSymMat]
      rw [hRicW a b, show matTrace (singleTrace W4.toSym2Bivector) = 0 from hs]; ring
    dsimp [traceFreePart, subCurv, scalarPart, semiTracePart, smulCurv, kulkarniNomizu]
    rw [hs, hRic0 i k, hRic0 j l, hRic0 i l, hRic0 j k]; ring
  have hproj : ∀ (T : Sym2Bivector 4) (a b : Fin 4),
      bivFrobInner T (kulkarniNomizu (E a) (E b)).toSym2Bivector = 4 * T.val a b a b := by
    intro T a b; rw [bivFrobInner_kulkarni]
    have ht : ∀ i j k l, T.val i j k l * (E a).val i k * (E b).val j l =
        if i = a then if j = b then if k = a then if l = b then T.val i j k l else 0 else 0 else 0 else 0 := by
      intro i j k l; dsimp [E, coordProj]
      by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj]
      by_cases hk : k = a <;> by_cases hl : l = b <;> simp [hk, hl]
    simp_rw [ht]; simp [Finset.sum_ite_eq']
  have hnorm : bivFrobNormSq W4.toSym2Bivector = 16 := by
    dsimp [bivFrobNormSq]
    nth_rw 2 [show W4 = subCurv (subCurv (addCurv K01 K23) K02) K13 from rfl]
    rw [bivFrobInner_sub_right, bivFrobInner_sub_right, bivFrobInner_add_right,
      hproj _ 0 1, hproj _ 2 3, hproj _ 0 2, hproj _ 1 3]
    simp [W4, K01, K23, K02, K13, E, coordProj, kulkarniNomizu, subCurv, addCurv]; norm_num
  exact ⟨W4, hRicW, hWeyl, hnorm⟩

def holonomySkewVal {m n : ℕ} (H Δ : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) (a b : Fin m) : ℝ :=
  (1 / 2 : ℝ) * ((Δ a i * H b j - Δ a j * H b i) - (Δ b i * H a j - Δ b j * H a i))

def holonomyBivector {m n : ℕ} (H Δ : Matrix (Fin m) (Fin n) ℝ) : Sym2Bivector n where
  val i j k l := 2 * ∑ a : Fin m, ∑ b : Fin m, holonomySkewVal H Δ i j a b * holonomySkewVal H Δ k l a b
  skew1 i j k l := by
    have h : ∀ a b, holonomySkewVal H Δ j i a b = -holonomySkewVal H Δ i j a b :=
      fun _ _ => by dsimp [holonomySkewVal]; ring
    simp_rw [h, neg_mul, Finset.sum_neg_distrib, mul_neg]; ring
  skew2 i j k l := by
    have h : ∀ a b, holonomySkewVal H Δ l k a b = -holonomySkewVal H Δ k l a b :=
      fun _ _ => by dsimp [holonomySkewVal]; ring
    simp_rw [h, mul_neg, Finset.sum_neg_distrib]; ring
  pair_symm i j k l :=
    congrArg (2 * ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- **Thm 10 (`Section 3` added — GR-4 Thm 4.2)**: Skew Half-Adder Holonomy Bianchi Defect `(4/3) (K ∧ K)`. -/
theorem holonomy_skewAlternation_eq_four_thirds_wedge {m n : ℕ} (H Δ : Matrix (Fin m) (Fin n) ℝ) :
    let F := Δᵀ * H; let K := (1 / 2 : ℝ) • (F - Fᵀ); let T_hol : Sym2Bivector n := holonomyBivector H Δ
    ∀ i j k l : Fin n, (skewAlternation T_hol).val i j k l =
      (4 / 3 : ℝ) * (K i j * K k l - K i k * K j l + K i l * K j k) := by
  intro F K T_hol i j k l
  let d : Fin m → Fin n → ℝ := fun a x => Δ a x; let h : Fin m → Fin n → ℝ := fun a x => H a x
  let A : Fin n → Fin n → Fin m → Fin m → ℝ := fun p q a b => d a p * h b q - d a q * h b p
  have hskew_eq : ∀ p q a b, holonomySkewVal H Δ p q a b = (1 / 2 : ℝ) * (A p q a b - A p q b a) :=
    fun _ _ _ _ => rfl
  have hhol_exp : ∀ p q u v : Fin n, T_hol.val p q u v =
      (∑ a, ∑ b, A p q a b * A u v a b) - (∑ a, ∑ b, A p q a b * A u v b a) := by
    intro p q u v
    have hterm : ∀ a b : Fin m,
        ((1 / 2 : ℝ) * (A p q a b - A p q b a)) * ((1 / 2 : ℝ) * (A u v a b - A u v b a)) =
        (1 / 4 : ℝ) * ((A p q a b * A u v a b + A p q b a * A u v b a) -
          (A p q a b * A u v b a + A p q b a * A u v a b)) := fun _ _ => by ring
    dsimp [T_hol, holonomyBivector]
    simp_rw [hskew_eq, hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => A p q b a * A u v b a),
      Finset.sum_comm (f := fun a b => A p q b a * A u v a b)]; ring
  have hAA : ∀ p q u v : Fin n, (∑ a, ∑ b, A p q a b * A u v a b) =
      (∑ a, d a p * d a u) * (∑ b, h b q * h b v) + (∑ a, d a q * d a v) * (∑ b, h b p * h b u) -
      (∑ a, d a p * d a v) * (∑ b, h b q * h b u) - (∑ a, d a q * d a u) * (∑ b, h b p * h b v) := by
    intro p q u v; dsimp [A]
    have hexp : ∀ a b : Fin m, (d a p * h b q - d a q * h b p) * (d a u * h b v - d a v * h b u) =
        (d a p * d a u) * (h b q * h b v) + (d a q * d a v) * (h b p * h b u) -
        (d a p * d a v) * (h b q * h b u) - (d a q * d a u) * (h b p * h b v) := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hF_apply : ∀ p q : Fin n, F p q = ∑ a : Fin m, d a p * h a q := fun p q => by
    dsimp [F]; rw [Matrix.mul_apply]; rfl
  have hAAT : ∀ p q u v : Fin n, (∑ a, ∑ b, A p q a b * A u v b a) =
      F u q * F p v + F v p * F q u - F u p * F q v - F v q * F p u := by
    intro p q u v; dsimp [A]
    have hexp : ∀ a b : Fin m, (d a p * h b q - d a q * h b p) * (d b u * h a v - d b v * h a u) =
        (d a p * h a v) * (d b u * h b q) + (d a q * h a u) * (d b v * h b p) -
        (d a q * h a v) * (d b u * h b p) - (d a p * h a u) * (d b v * h b q) := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [← hF_apply]; ring
  have hK_apply : ∀ p q : Fin n, K p q = (1 / 2 : ℝ) * (F p q - F q p) := fun _ _ => by simp [K]
  have hcomm : ∀ (f : Fin m → Fin n → ℝ) (x y : Fin n),
      (∑ a : Fin m, f a x * f a y) = ∑ a : Fin m, f a y * f a x := fun _ _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  dsimp [skewAlternation]
  rw [hhol_exp i j k l, hhol_exp i k l j, hhol_exp i l j k, hAA i j k l, hAA i k l j, hAA i l j k,
    hAAT i j k l, hAAT i k l j, hAAT i l j k, hK_apply i j, hK_apply k l, hK_apply i k,
    hK_apply j l, hK_apply i l, hK_apply j k, hcomm h l j, hcomm h k j, hcomm h l k,
    hcomm d l j, hcomm d k j, hcomm d l k]
  ring

end
end
end Paper.Library.RatchetFlow.ConesAndBregman.FourTensorOrthogonality
