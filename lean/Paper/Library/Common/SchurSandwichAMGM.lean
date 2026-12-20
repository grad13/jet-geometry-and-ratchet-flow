module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.SchurLDLTAlgebra

/-!
# Paper.Library.Common.SchurSandwichAMGM — Pure-Polynomial AM–GM & Schur Sandwich Floor

Zero `sorry`, zero `admit`, zero eigenvalues, zero spectral theorem, zero square roots, zero
`Real.rpow`, standard axioms only:
- `poly_amgm_fin`, `poly_amgm_finset`: pure-polynomial AM–GM via Bernoulli's inequality.
- `proj_sandwich_schur_loewner_floor`: 1-step rational Schur Loewner sandwich floor.
-/

namespace Paper.Library.Common.SchurSandwichAMGM

open Matrix Paper.Library.Common.SchurLDLTAlgebra
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

private lemma bernoulli_pow {h : ℝ} (hh : -1 ≤ h) :
    ∀ n : ℕ, 1 + (n : ℝ) * h ≤ (1 + h) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_pow hh n
    calc 1 + ((n + 1 : ℕ) : ℝ) * h
        = 1 + (n : ℝ) * h + h := by push_cast; ring
      _ ≤ (1 + (n : ℝ) * h) * (1 + h) := by
            nlinarith [sq_nonneg h, Nat.cast_nonneg (α := ℝ) n]
      _ ≤ (1 + h) ^ n * (1 + h) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + h) ^ (n + 1) := by rw [pow_succ]

/-- Pure-polynomial AM–GM for any finite tuple of nonnegative reals (zero `rpow`, zero `log`). -/
theorem poly_amgm_fin :
    ∀ {r : ℕ} (x : Fin r → ℝ), (∀ i, 0 ≤ x i) →
      (r : ℝ) ^ r * ∏ i : Fin r, x i ≤ (∑ i : Fin r, x i) ^ r
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | n + 2, x, hx => by
    let r := n + 1
    let a := x 0
    let y : Fin r → ℝ := fun i => x i.succ
    let S := ∑ i : Fin r, y i
    let P := ∏ i : Fin r, y i
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hy_nn : ∀ i, 0 ≤ y i := fun i => hx i.succ
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hy_nn i
    have hsum : ∑ i : Fin (n + 2), x i = a + S := Fin.sum_univ_succ x
    have hprod : ∏ i : Fin (n + 2), x i = a * P := Fin.prod_univ_succ x
    rw [hsum, hprod]
    change ((r + 1 : ℕ) : ℝ) ^ (r + 1) * (a * P) ≤ (a + S) ^ (r + 1)
    rcases hS_nn.eq_or_lt with hS0 | hS_pos
    · have hy0 : y ⟨0, Nat.zero_lt_succ n⟩ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy_nn i).mp hS0.symm _ (Finset.mem_univ _)
      have hP0 : P = 0 := Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.zero_lt_succ n⟩) hy0
      rw [hP0, mul_zero, mul_zero]
      exact pow_nonneg (by linarith [hx 0]) _
    · let m := S / (r : ℝ)
      have hm_pos : 0 < m := div_pos hS_pos hr_pos
      let h := (a / m - 1) / ((r + 1 : ℕ) : ℝ)
      have ha_nn : 0 ≤ a := hx 0
      have hh_ge : -1 ≤ h := by
        have hnum : -((r + 1 : ℕ) : ℝ) ≤ a / m - 1 := by
          have : (0 : ℝ) ≤ a / m := div_nonneg ha_nn hm_pos.le
          push_cast; linarith
        exact (le_div_iff₀ hr1_pos).mpr (by linarith)
      have hbern : a / m ≤ (1 + h) ^ (r + 1) := by
        have hb := bernoulli_pow hh_ge (r + 1)
        have hlin : 1 + ((r + 1 : ℕ) : ℝ) * h = a / m := by
          dsimp [h]; rw [mul_div_cancel₀ _ hr1_pos.ne']; ring
        rwa [hlin] at hb
      have h1h : 1 + h = (a + S) / (((r + 1 : ℕ) : ℝ) * m) := by
        have hmS : (r : ℝ) * m = S := by dsimp [m]; rw [mul_div_cancel₀ _ hr_pos.ne']
        dsimp [h]
        field_simp [hr1_pos.ne', hm_pos.ne']
        push_cast; linarith
      have hstep : a * m ^ r ≤ ((a + S) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) := by
        rw [h1h] at hbern
        calc a * m ^ r = a / m * m ^ (r + 1) := by
              rw [pow_succ' m r, ← mul_assoc, div_mul_cancel₀ _ hm_pos.ne']
          _ ≤ ((a + S) / (((r + 1 : ℕ) : ℝ) * m)) ^ (r + 1) * m ^ (r + 1) :=
              mul_le_mul_of_nonneg_right hbern (pow_nonneg hm_pos.le _)
          _ = ((a + S) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) := by
              rw [div_pow, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_pos hm_pos _).ne', ← div_pow]
      have hP_le : P ≤ m ^ r := by
        dsimp [m]; rw [div_pow, le_div_iff₀ (pow_pos hr_pos r), mul_comm]
        exact poly_amgm_fin y hy_nn
      have hfin : a * P ≤ ((a + S) / ((r + 1 : ℕ) : ℝ)) ^ (r + 1) :=
        (mul_le_mul_of_nonneg_left hP_le ha_nn).trans hstep
      have hmul := mul_le_mul_of_nonneg_left hfin (pow_nonneg hr1_pos.le (r + 1))
      rw [div_pow, mul_div_cancel₀ _ (pow_pos hr1_pos (r + 1)).ne'] at hmul
      exact hmul

/-- `Finset`-indexed pure-polynomial AM–GM derived from `poly_amgm_fin`. -/
lemma poly_amgm_finset {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) :
    (s.card : ℝ) ^ s.card * ∏ a ∈ s, f a ≤ (∑ a ∈ s, f a) ^ s.card := by
  let e := s.equivFin
  have h := poly_amgm_fin (fun k : Fin s.card => f (e.symm k).1) (fun k => hf _ (e.symm k).2)
  have hprod : ∏ k : Fin s.card, f (e.symm k).1 = ∏ a ∈ s, f a := by
    rw [← Finset.prod_coe_sort s f]; exact Fintype.prod_equiv e.symm _ _ fun _ => rfl
  have hsum : ∑ k : Fin s.card, f (e.symm k).1 = ∑ a ∈ s, f a := by
    rw [← Finset.sum_coe_sort s f]; exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  rwa [hprod, hsum] at h

private lemma exists_inv_mat_col0 {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : w ≠ 0) :
    ∃ P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, P.det ≠ 0 ∧ P *ᵥ Pi.single 0 1 = w := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => if j = i₀ then w i else if i = j then 1 else 0
  let Qi : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j =>
      if i = i₀ then (if j = i₀ then (w i₀)⁻¹ else 0)
      else if j = i₀ then -(w i / w i₀) else if i = j then 1 else 0
  have hQQ : Qi * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · subst i; subst j; simp [Q, Qi, ite_mul, Finset.sum_ite_eq', inv_mul_cancel₀ hi₀]
    · subst i
      have ht : ∀ k, Qi i₀ k * Q k j = 0 := fun k => by
        by_cases hk : k = i₀
        · subst k; simp [Q, Qi, hj, Ne.symm hj]
        · simp [Q, Qi, hk]
      simp [ht, Ne.symm hj]
    · subst j
      have ht : ∀ k, Qi i k * Q k i₀ =
          (if k = i₀ then -(w i / w i₀) * w k else 0) + (if i = k then w k else 0) := fun k => by
        by_cases hk : k = i₀ <;> simp [Q, Qi, hi, hk]
      simp_rw [ht]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq]
      simp [hi, neg_mul, div_mul_cancel₀ _ hi₀]
    · have ht : ∀ k, Qi i k * Q k j = if k = j then (if i = j then 1 else 0) else 0 := fun k => by
        by_cases hk : k = j <;> simp [Q, Qi, hi, hj, hk]
      simp_rw [ht]; rw [Finset.sum_ite_eq']; simp
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  let P := Q.submatrix id σ
  have hPP : Qi.submatrix σ id * P = 1 := by
    ext i j
    simpa [P, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, σ.injective.eq_iff]
      using congrFun (congrFun hQQ (σ i)) (σ j)
  exact ⟨P, right_ne_zero_of_mul_eq_one
      (by simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hPP),
    funext fun _ => by simp [P, Q, σ, Matrix.mulVec, dotProduct, Pi.single_apply]⟩

/-- **Pure-Rational Projection Sandwich Schur Loewner Floor** (zero eigenvalues, zero `√`):
for `PosDef` `G, K` with `K ⪯ G` and `ρ · det G ≤ det K`, `ρ · wᵀ G w ≤ wᵀ K w` for all `w`. -/
theorem proj_sandwich_schur_loewner_floor {r : ℕ}
    {G K : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) (hK : K.PosDef)
    (hKG : ∀ u : Fin r → ℝ, u ⬝ᵥ (K *ᵥ u) ≤ u ⬝ᵥ (G *ᵥ u))
    {ρ : ℝ} (hρ_det : ρ * G.det ≤ K.det) :
    ∀ w : Fin r → ℝ, ρ * (w ⬝ᵥ (G *ᵥ w)) ≤ w ⬝ᵥ (K *ᵥ w) := by
  cases r with
  | zero => intro w; simp [show w = 0 from funext fun i => Fin.elim0 i]
  | succ n =>
    intro w
    by_cases hw : w = 0
    · simp [hw]
    obtain ⟨P, hPdet, hPcol⟩ := exists_inv_mat_col0 hw
    let G₁ := Pᵀ * G * P
    let K₁ := Pᵀ * K * P
    have hPT_ne : Pᵀ.det ≠ 0 := by simpa [Matrix.det_transpose] using hPdet
    have hG₁ : G₁.PosDef := by simpa [G₁, Matrix.transpose_transpose] using congr_pd hG hPT_ne
    have hK₁ : K₁.PosDef := by simpa [K₁, Matrix.transpose_transpose] using congr_pd hK hPT_ne
    have hG₁s : G₁ᵀ = G₁ := Matrix.isHermitian_iff_isSymm.mp hG₁.isHermitian
    have hG10 : G₁ 0 0 = w ⬝ᵥ (G *ᵥ w) := by
      have h1 := dot_congr_mul Pᵀ G (Pi.single 0 1)
      rw [Matrix.transpose_transpose, hPcol] at h1
      simpa [G₁, dotProduct, Matrix.mulVec, Pi.single_apply] using h1
    have hK10 : K₁ 0 0 = w ⬝ᵥ (K *ᵥ w) := by
      have h1 := dot_congr_mul Pᵀ K (Pi.single 0 1)
      rw [Matrix.transpose_transpose, hPcol] at h1
      simpa [K₁, dotProduct, Matrix.mulVec, Pi.single_apply] using h1
    let L := (elimInvBlk G₁)ᵀ
    have hLT_det : Lᵀ.det = 1 := by rw [Matrix.transpose_transpose, elimInvBlk_det]
    have hL_det : L.det = 1 := by rw [← Matrix.det_transpose, hLT_det]
    let G₂b := Lᵀ * toBlk G₁ * L
    let K₂b := Lᵀ * toBlk K₁ * L
    let K₂ := ofBlk K₂b
    have hG₂b : G₂b = diagBlk (G₁ 0 0) (schurStep G₁) := by
      simpa [G₂b, L, Matrix.transpose_transpose] using
        schur_elim_blk hG₁s (posDef_diag_gt hG₁ 0).ne'
    have hK₂ : K₂.PosDef := posDef_ofBlk <| by
      have hpd := congr_pd (posDef_toBlk hK₁) (M := Lᵀ) (by rw [hLT_det]; exact one_ne_zero)
      simpa [K₂b, Matrix.transpose_transpose] using hpd
    have hK₂s : K₂ᵀ = K₂ := Matrix.isHermitian_iff_isSymm.mp hK₂.isHermitian
    let e0 : Fin 1 ⊕ Fin n → ℝ := Sum.elim 1 0
    have hLe0 : L *ᵥ e0 = e0 := by
      dsimp only [L, e0, elimInvBlk]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.fromBlocks_mulVec]; simp
    have hK20 : K₂ 0 0 = w ⬝ᵥ (K *ᵥ w) := by
      have h1 : K₂ 0 0 = e0 ⬝ᵥ (K₂b *ᵥ e0) := by
        dsimp only [K₂, ofBlk]; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
        simp [e0, headTailEquiv, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
      have h2 : e0 ⬝ᵥ (K₂b *ᵥ e0) = e0 ⬝ᵥ (toBlk K₁ *ᵥ e0) := by
        have hd := dot_congr_mul Lᵀ (toBlk K₁) e0
        rwa [Matrix.transpose_transpose, hLe0] at hd
      have h3 : e0 ⬝ᵥ (toBlk K₁ *ᵥ e0) = K₁ 0 0 := by
        dsimp only [toBlk]
        rw [Matrix.reindex_apply]
        simp [e0, headTailEquiv, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
      linarith
    have hSG_pd : (schurStep G₁).PosDef := schurStep_pd hG₁ (posDef_diag_gt hG₁ 0)
    have hSK_pd : (schurStep K₂).PosDef := schurStep_pd hK₂ (posDef_diag_gt hK₂ 0)
    have hSK_le : ∀ y : Fin n → ℝ, y ⬝ᵥ (schurStep K₂ *ᵥ y) ≤ y ⬝ᵥ (schurStep G₁ *ᵥ y) := fun y => by
      have hsub_le := schurStep_quad_le_subMat hK₂s (posDef_diag_gt hK₂ 0) y
      have hsub_eq : y ⬝ᵥ (subMat K₂ *ᵥ y) = Sum.elim 0 y ⬝ᵥ (K₂b *ᵥ Sum.elim 0 y) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
        rfl
      let v := (L *ᵥ Sum.elim 0 y) ∘ (headTailEquiv n).symm
      have hKq : Sum.elim 0 y ⬝ᵥ (K₂b *ᵥ Sum.elim 0 y) = (P *ᵥ v) ⬝ᵥ (K *ᵥ (P *ᵥ v)) := by
        have h1 := dot_congr_mul Lᵀ (toBlk K₁) (Sum.elim 0 y)
        rw [Matrix.transpose_transpose] at h1
        have h2 := dot_congr_mul Pᵀ K v
        rw [Matrix.transpose_transpose] at h2
        exact h1.trans ((toBlk_quad K₁ _).trans h2)
      have hGq : Sum.elim 0 y ⬝ᵥ (G₂b *ᵥ Sum.elim 0 y) = (P *ᵥ v) ⬝ᵥ (G *ᵥ (P *ᵥ v)) := by
        have h1 := dot_congr_mul Lᵀ (toBlk G₁) (Sum.elim 0 y)
        rw [Matrix.transpose_transpose] at h1
        have h2 := dot_congr_mul Pᵀ G v
        rw [Matrix.transpose_transpose] at h2
        exact h1.trans ((toBlk_quad G₁ _).trans h2)
      have hG_eq : Sum.elim 0 y ⬝ᵥ (G₂b *ᵥ Sum.elim 0 y) = y ⬝ᵥ (schurStep G₁ *ᵥ y) := by
        rw [hG₂b]; simp [diagBlk, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
      linarith [hKG (P *ᵥ v)]
    have hdiff : (schurStep G₁ - schurStep K₂).PosSemidef :=
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (Matrix.isHermitian_iff_isSymm.mpr (by
          rw [Matrix.IsSymm, Matrix.transpose_sub, schurStep_symm hG₁s, schurStep_symm hK₂s]))
        fun y => by simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]; linarith [hSK_le y]
    have hdet_S : (schurStep K₂).det ≤ (schurStep G₁).det := by
      simpa [add_sub_cancel] using posDef_add_posSemidef_det_ge_schur hSK_pd hdiff
    have hG₂_det : G₂b.det = (w ⬝ᵥ (G *ᵥ w)) * (schurStep G₁).det := by
      rw [hG₂b, diagBlk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one, hG10]; rfl
    have hK₂_det : K₂.det = (w ⬝ᵥ (K *ᵥ w)) * (schurStep K₂).det := by
      rw [schur_det_step hK₂s (posDef_diag_gt hK₂ 0).ne', hK20]
    have hρ_G₂ : ρ * G₂b.det ≤ K₂.det := by
      have hg : G₂b.det = P.det ^ 2 * G.det := by
        have hrg := Matrix.det_reindex_self (headTailEquiv n).symm G₁
        dsimp only [G₂b]; rw [Matrix.det_mul, Matrix.det_mul, hLT_det, hL_det, hrg, one_mul, mul_one]
        dsimp only [G₁]; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
      have hk : K₂.det = P.det ^ 2 * K.det := by
        have hr1 := Matrix.det_reindex_self (headTailEquiv n) K₂b
        have hrk := Matrix.det_reindex_self (headTailEquiv n).symm K₁
        rw [hr1]; dsimp only [K₂b]
        rw [Matrix.det_mul, Matrix.det_mul, hLT_det, hL_det, hrk, one_mul, mul_one]
        dsimp only [K₁]; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
      rw [hg, hk]; nlinarith [sq_nonneg P.det, hρ_det]
    have hK_pos : 0 < w ⬝ᵥ (K *ᵥ w) := hK20 ▸ posDef_diag_gt hK₂ 0
    have hfin : ρ * (w ⬝ᵥ (G *ᵥ w)) * (schurStep G₁).det ≤
        (w ⬝ᵥ (K *ᵥ w)) * (schurStep G₁).det := by
      calc ρ * (w ⬝ᵥ (G *ᵥ w)) * (schurStep G₁).det = ρ * G₂b.det := by rw [hG₂_det]; ring
        _ ≤ K₂.det := hρ_G₂
        _ = (w ⬝ᵥ (K *ᵥ w)) * (schurStep K₂).det := hK₂_det
        _ ≤ (w ⬝ᵥ (K *ᵥ w)) * (schurStep G₁).det := mul_le_mul_of_nonneg_left hdet_S hK_pos.le
    exact le_of_mul_le_mul_right hfin (posDef_det_gt_zero hSG_pd)

end
end
end Paper.Library.Common.SchurSandwichAMGM
