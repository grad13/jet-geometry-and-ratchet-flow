module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.SchurLDLTAlgebra
public import Paper.Library.Common.SchurSandwichAMGM

/-!
# Paper.Library.Common.SchurRationalMatrixLemmas — Pure-Rational Spectral-Free Matrix Lemmas `(S1)–(S6)`

Companion to `Paper.Library.Common.SchurLDLTAlgebra` and `Paper.Library.Common.SchurSandwichAMGM`
(zero `sorry`, zero `admit`, zero eigenvalues, zero spectral theorem, zero square roots, zero
`Real.rpow`, standard axioms only):
- `(S1)` `posSemidef_quadForm_le_trace_mul_dot`: `uᵀ G u ≤ Tr(G) · ‖u‖²`.
- `(S2)` `posDef_rational_floor`: `(det G / Tr(G)^(r-1)) · ‖v‖² ≤ vᵀ G v`.
- `(S3)` `one_add_trace_le_det_one_add`: `1 + Tr(B) ≤ det(I + B)`.
- `(S4)` `maclaurin_e2_ge_det_sq_rpow_free`: `(r(r-1)/2)^r · (det S)² ≤ (e₂(S))^r`.
- `(S5)` `posDef_anticommutator_eq_zero_iff`: `S K + K S = 0 ↔ K = 0`.
- `(S6)` `posDef_symmPart_det_sq_le`: `(det S)² ≤ (det (S + A))²` for `Aᵀ = -A`.
-/

namespace Paper.Library.Common.SchurRationalMatrixLemmas

open Matrix Paper.Library.Common.SchurLDLTAlgebra Paper.Library.Common.SchurSandwichAMGM
open scoped BigOperators Matrix

export Paper.Library.Common.SchurSandwichAMGM
  (poly_amgm_fin poly_amgm_finset proj_sandwich_schur_loewner_floor)

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Entrywise `2 × 2` Cauchy–Schwarz for PSD matrices: `(G i j)² ≤ G i i · G j j`. -/
lemma posSemidef_entry_sq_le {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosSemidef)
    (i j : Fin r) : G i j ^ 2 ≤ G i i * G j j := by
  by_cases hij : i = j
  · subst j; rw [sq]
  have hGs : Gᵀ = G := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  have hq : ∀ t : ℝ, 0 ≤ G i i * t ^ 2 + 2 * G i j * t + G j j := fun t => by
    let v : Fin r → ℝ := t • Pi.single i 1 + Pi.single j 1
    have hnn : 0 ≤ v ⬝ᵥ (G *ᵥ v) := by simpa [star_trivial] using hG.dotProduct_mulVec_nonneg v
    have h1 : ∀ a b : Fin r, (Pi.single a (1 : ℝ) : Fin r → ℝ) ⬝ᵥ (G *ᵥ Pi.single b 1) = G a b :=
      fun _ _ => by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hev : v ⬝ᵥ (G *ᵥ v) = G i i * t ^ 2 + 2 * G i j * t + G j j := by
      dsimp [v]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
        h1 i i, h1 i j, h1 j i, h1 j j, sym_entry hGs i j]
      simp only [smul_eq_mul]; ring
    linarith
  rcases (posSemidef_diag_nn hG i).eq_or_lt with h0 | hpos
  · by_contra! hlt
    have hne : G i j ≠ 0 := fun hz => by rw [hz, ← h0] at hlt; norm_num at hlt
    have ht := hq (-(G j j + 1) / (2 * G i j))
    rw [← h0, zero_mul, zero_add] at ht
    have hm : 2 * G i j * (-(G j j + 1) / (2 * G i j)) = -(G j j + 1) :=
      mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)
    linarith
  · have ht := hq (-G i j / G i i)
    have hm := mul_le_mul_of_nonneg_left ht hpos.le
    have hcalc : G i i * (G i i * (-G i j / G i i) ^ 2 + 2 * G i j * (-G i j / G i i) + G j j) =
        G i i * G j j - G i j ^ 2 := by field_simp [hpos.ne']; ring
    linarith

/-- **(S1)** Pure-rational trace upper bound on PSD quadratic forms: `uᵀ G u ≤ Tr(G) · (uᵀ u)`. -/
theorem posSemidef_quadForm_le_trace_mul_dot {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ}
    (hG : G.PosSemidef) (u : Fin r → ℝ) : u ⬝ᵥ (G *ᵥ u) ≤ G.trace * (u ⬝ᵥ u) := by
  have hpt : ∀ i j : Fin r, 2 * (u i * (G i j * u j)) ≤ G j j * u i ^ 2 + G i i * u j ^ 2 :=
    fun i j => by
      have hcs := posSemidef_entry_sq_le hG i j
      have hnn : 0 ≤ G j j * u i ^ 2 + G i i * u j ^ 2 :=
        add_nonneg (mul_nonneg (posSemidef_diag_nn hG j) (sq_nonneg _))
          (mul_nonneg (posSemidef_diag_nn hG i) (sq_nonneg _))
      have hsq : (2 * (u i * (G i j * u j))) ^ 2 ≤ (G j j * u i ^ 2 + G i i * u j ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (G j j * u i ^ 2 - G i i * u j ^ 2),
          mul_nonneg (sq_nonneg (u i)) (sq_nonneg (u j))]
      by_contra! hlt; nlinarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
  have hlhs : ∑ i : Fin r, ∑ j : Fin r, 2 * (u i * (G i j * u j)) = 2 * (u ⬝ᵥ (G *ᵥ u)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hrhs : ∑ i : Fin r, ∑ j : Fin r, (G j j * u i ^ 2 + G i i * u j ^ 2) =
      2 * (G.trace * (u ⬝ᵥ u)) := by
    simp_rw [Finset.sum_add_distrib]
    have h1 : ∑ i : Fin r, ∑ j : Fin r, G j j * u i ^ 2 = G.trace * (u ⬝ᵥ u) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      simp [Matrix.trace, Matrix.diag, dotProduct, sq]
    have h2 : ∑ i : Fin r, ∑ j : Fin r, G i i * u j ^ 2 = G.trace * (u ⬝ᵥ u) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      simp [Matrix.trace, Matrix.diag, dotProduct, sq]
    linarith
  linarith

/-- **(S2)** Pure-rational coercivity floor for `PosDef` matrices:
`μ := det G / Tr(G)^(r - 1) > 0` satisfies `μ · (vᵀ v) ≤ vᵀ G v`. -/
theorem posDef_rational_floor {r : ℕ} (hr : 0 < r) {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) :
    let μ : ℝ := G.det / G.trace ^ (r - 1)
    0 < μ ∧ ∀ v : Fin r → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G *ᵥ v) := by
  intro μ
  have ht_pos : 0 < G.trace := Finset.sum_pos (fun i _ => posDef_diag_gt hG i)
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hμ_pos : 0 < μ := div_pos (posDef_det_gt_zero hG) (pow_pos ht_pos _)
  refine ⟨hμ_pos, fun v => ?_⟩
  let Gup : Matrix (Fin r) (Fin r) ℝ := G.trace • 1
  have hGup_pd : Gup.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by simp [Gup, Matrix.IsSymm])) fun u hu => by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
      have hupos : 0 < u ⬝ᵥ u := Finset.sum_pos' (fun j _ => mul_self_nonneg (u j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
      simpa [Gup, star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
        mul_pos ht_pos hupos
  have hKG : ∀ u : Fin r → ℝ, u ⬝ᵥ (G *ᵥ u) ≤ u ⬝ᵥ (Gup *ᵥ u) := fun u => by
    simpa [Gup, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
      posSemidef_quadForm_le_trace_mul_dot hG.posSemidef u
  have hGup_det : Gup.det = G.trace ^ r := by simp [Gup]
  have hρ_det : (G.det / G.trace ^ r) * Gup.det ≤ G.det := by
    rw [hGup_det, div_mul_cancel₀ _ (pow_pos ht_pos r).ne']
  have hfl := proj_sandwich_schur_loewner_floor hGup_pd hG hKG hρ_det v
  have hpow : G.trace ^ r = G.trace ^ (r - 1) * G.trace := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  have hcoef : (G.det / G.trace ^ r) * G.trace = μ := by
    dsimp [μ]; rw [hpow]; field_simp [ht_pos.ne']
  calc μ * (v ⬝ᵥ v) = (G.det / G.trace ^ r) * (G.trace * (v ⬝ᵥ v)) := by rw [← hcoef]; ring
    _ ≤ v ⬝ᵥ (G *ᵥ v) := by
          simpa [Gup, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hfl

/-- **(S3)** Pure-rational determinant–trace floor: `1 + Tr(B) ≤ det(I + B)` for `B.PosSemidef`. -/
theorem one_add_trace_le_det_one_add :
    ∀ {r : ℕ} {B : Matrix (Fin r) (Fin r) ℝ}, B.PosSemidef → 1 + B.trace ≤ (1 + B).det
  | 0, _, _ => by simp
  | _ + 1, B, hB => by
    have hBs : Bᵀ = B := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
    have hCs : (1 + B)ᵀ = 1 + B := by rw [Matrix.transpose_add, Matrix.transpose_one, hBs]
    have hb0 : 0 ≤ B 0 0 := posSemidef_diag_nn hB 0
    have hc0 : 0 < (1 + B) 0 0 := by simp; linarith
    let Δ : Matrix (Fin _) (Fin _) ℝ :=
      Matrix.of fun i j => B i.succ j.succ - B i.succ 0 * B 0 j.succ / (1 + B 0 0)
    have hSC : schurStep (1 + B) = 1 + Δ := by
      ext i j
      simp [schurStep, Δ, Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero,
        Ne.symm (Fin.succ_ne_zero j)]
      ring
    have hΔ_psd : Δ.PosSemidef := by
      rcases hb0.eq_or_lt with hb0eq | hb0pos
      · rw [show Δ = subMat B from Matrix.ext fun i j => by
          simp [Δ, subMat, (posSemidef_zero_pivot hB hb0eq.symm i).1]]
        exact subMat_psd hB
      · have hΔs : Δᵀ = Δ := by
          ext i j; simp only [Matrix.transpose_apply, Δ, Matrix.of_apply,
            sym_entry hBs i.succ j.succ, sym_entry hBs 0 j.succ, sym_entry hBs i.succ 0]; ring
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (Matrix.isHermitian_iff_isSymm.mpr hΔs) fun y => ?_
        have hsq : (∑ i : Fin _, B i.succ 0 * y i) ^ 2 =
            ∑ i : Fin _, ∑ j : Fin _, (B i.succ 0 * y i) * (B j.succ 0 * y j) := by
          rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        have hdiff : y ⬝ᵥ (Δ *ᵥ y) - y ⬝ᵥ (schurStep B *ᵥ y) =
            ((B 0 0)⁻¹ - (1 + B 0 0)⁻¹) * (∑ i : Fin _, B i.succ 0 * y i) ^ 2 := by
          rw [hsq]; simp only [dotProduct, Matrix.mulVec, Δ, schurStep, Matrix.of_apply,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun j _ => ?_
          rw [sym_entry hBs j.succ 0]; ring
        have hSnn : 0 ≤ y ⬝ᵥ (schurStep B *ᵥ y) := by
          simpa [star_trivial] using (schurStep_psd hB hb0pos).dotProduct_mulVec_nonneg y
        have hinv : 0 ≤ (B 0 0)⁻¹ - (1 + B 0 0)⁻¹ := sub_nonneg.mpr (inv_anti₀ hb0pos (by linarith))
        rw [star_trivial]; linarith [mul_nonneg hinv (sq_nonneg (∑ i : Fin _, B i.succ 0 * y i))]
    have ih := one_add_trace_le_det_one_add hΔ_psd
    have htr_gap : 1 + B.trace ≤ (1 + B 0 0) * (1 + Δ.trace) := by
      have hBtr : B.trace = B 0 0 + ∑ i : Fin _, B i.succ i.succ := Fin.sum_univ_succ fun i => B i i
      have hΔtr : Δ.trace = ∑ i : Fin _, (B i.succ i.succ - B i.succ 0 ^ 2 / (1 + B 0 0)) :=
        Finset.sum_congr rfl fun i _ => by simp [Δ, sym_entry hBs i.succ 0, sq]
      have hsum_cs : 0 ≤ ∑ i : Fin _, (B 0 0 * B i.succ i.succ - B i.succ 0 ^ 2) :=
        Finset.sum_nonneg fun i _ => by linarith [posSemidef_entry_sq_le hB i.succ 0]
      have hprod : (1 + B 0 0) * (1 + Δ.trace) - (1 + B.trace) =
          ∑ i : Fin _, (B 0 0 * B i.succ i.succ - B i.succ 0 ^ 2) := by
        rw [hBtr, hΔtr]
        have heq : ∑ i : Fin _, (1 + B 0 0) * (B i.succ i.succ - B i.succ 0 ^ 2 / (1 + B 0 0)) =
            ∑ i : Fin _, (B i.succ i.succ + B 0 0 * B i.succ i.succ - B i.succ 0 ^ 2) :=
          Finset.sum_congr rfl fun i _ => by
            have hne : 1 + B 0 0 ≠ 0 := by linarith
            field_simp [hne]
        rw [show (1 + B 0 0) * (1 + ∑ i : Fin _, (B i.succ i.succ - B i.succ 0 ^ 2 / (1 + B 0 0))) =
            1 + B 0 0 + ∑ i : Fin _, (1 + B 0 0) * (B i.succ i.succ - B i.succ 0 ^ 2 / (1 + B 0 0))
            by rw [mul_add, mul_one, Finset.mul_sum]]
        rw [heq]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
      linarith
    rw [schur_det_step hCs hc0.ne', hSC, show (1 + B) 0 0 = 1 + B 0 0 by simp]
    exact htr_gap.trans (mul_le_mul_of_nonneg_left ih (by linarith))

/-- Second elementary symmetric invariant `e₂(M) = (Tr(M)² - Tr(M²)) / 2`. -/
def elemSym2 {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  (M.trace ^ 2 - (M * M).trace) / 2

private lemma schur_ldlt_pivots :
    ∀ {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ}, S.PosDef →
      ∃ (L : Matrix (Fin r) (Fin r) ℝ) (s : Fin r → ℝ),
        (∀ k, 0 < s k) ∧ (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0) ∧
        S.det = ∏ k, s k ∧ ∀ i j, S i j = ∑ k, s k * L i k * L j k
  | 0, _, _ => ⟨1, Fin.elim0, fun k => Fin.elim0 k, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, by simp, fun i => Fin.elim0 i⟩
  | _ + 1, S, hS => by
    have hSs : Sᵀ = S := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
    have hs0 : 0 < S 0 0 := posDef_diag_gt hS 0
    obtain ⟨L', s', hs'_pos, hL'_d, hL'_l, hdet', hfac'⟩ := schur_ldlt_pivots (schurStep_pd hS hs0)
    let u : Fin _ → ℝ := fun i => S i.succ 0 / S 0 0
    let L := ofBlk (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
      (Matrix.of fun (i : Fin _) (_ : Fin 1) => u i) L')
    have hL00 : L 0 0 = 1 := rfl
    have hL0s : ∀ j : Fin _, L 0 j.succ = 0 := fun _ => rfl
    have hLs0 : ∀ i : Fin _, L i.succ 0 = u i := fun _ => rfl
    have hLss : ∀ i j : Fin _, L i.succ j.succ = L' i j := fun _ _ => rfl
    refine ⟨L, Fin.cons (S 0 0) s', Fin.cases hs0 hs'_pos,
      Fin.cases hL00 fun i => by rw [hLss, hL'_d], fun i j => ?_, ?_, fun i j => ?_⟩
    · refine Fin.cases ?_ (fun m => ?_) i
      · exact Fin.cases (fun h => (lt_irrefl _ h).elim) (fun l _ => hL0s l) j
      · exact Fin.cases (fun h => (not_lt_of_ge (Fin.zero_le _) h).elim)
          (fun l h => by rw [hLss]; exact hL'_l m l (Fin.succ_lt_succ_iff.mp h)) j
    · rw [schur_det_step hSs hs0.ne', hdet', Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
    · rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
      refine Fin.cases ?_ (fun m => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
      · simp [hL00, hL0s]
      · simp only [hL00, hL0s, hLs0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, mul_one, u]
        rw [mul_div_cancel₀ _ hs0.ne', sym_entry hSs l.succ 0]
      · simp only [hL00, hLs0, hL0s, mul_zero, Finset.sum_const_zero, add_zero, mul_one, u]
        exact (mul_div_cancel₀ _ hs0.ne').symm
      · simp only [hLs0, hLss, ← hfac' m l, schurStep, Matrix.of_apply, u]
        rw [sym_entry hSs 0 l.succ]; field_simp [hs0.ne']; ring

private lemma ldlt_minor_ge {r : ℕ} {S L : Matrix (Fin r) (Fin r) ℝ} {s : Fin r → ℝ}
    (hs_pos : ∀ k, 0 < s k) (hdiag : ∀ k, L k k = 1) (hlow : ∀ a b, a < b → L a b = 0)
    (hfac : ∀ a b, S a b = ∑ k, s k * L a k * L b k) {i j : Fin r} (hij : i < j) :
    s i * s j ≤ S i i * S j j - S i j ^ 2 := by
  let f : Fin r × Fin r → ℝ := fun p => s p.1 * s p.2 * (L i p.1 * L j p.2 - L i p.2 * L j p.1) ^ 2
  have hlag : 2 * (S i i * S j j - S i j ^ 2) = ∑ p : Fin r × Fin r, f p := by
    rw [Fintype.sum_prod_type]
    have h1 : S i i * S j j =
        ∑ k : Fin r, ∑ l : Fin r, (s k * L i k * L i k) * (s l * L j l * L j l) := by
      rw [hfac i i, hfac j j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    have h2 : S i j ^ 2 =
        ∑ k : Fin r, ∑ l : Fin r, (s k * L i k * L j k) * (s l * L i l * L j l) := by
      rw [sq, hfac i j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    have h3 : S i i * S j j =
        ∑ k : Fin r, ∑ l : Fin r, (s l * L i l * L i l) * (s k * L j k * L j k) := by
      rw [h1]; exact Finset.sum_comm
    calc 2 * (S i i * S j j - S i j ^ 2) = S i i * S j j + S i i * S j j - 2 * S i j ^ 2 := by ring
      _ = ∑ k : Fin r, ∑ l : Fin r, f (k, l) := by
            nth_rw 1 [h1]; rw [h3, h2]
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, f]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hne : (i, j) ≠ (j, i) := fun h => ne_of_lt hij (congrArg Prod.fst h)
  have hge : f (i, j) + f (j, i) ≤ ∑ p : Fin r × Fin r, f p := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
      mul_nonneg (mul_nonneg (hs_pos p.1).le (hs_pos p.2).le) (sq_nonneg _)
  have hval : f (i, j) + f (j, i) = 2 * (s i * s j) := by
    dsimp [f]; rw [hdiag i, hdiag j, hlow i j hij]; ring
  linarith

/-- **(S4)** Pure-polynomial, `rpow`-free Maclaurin `e₂` inequality for PSD matrices (`r ≥ 2`):
`(r · (r - 1) / 2)^r · (det S)² ≤ (e₂(S))^r` (zero eigenvalues, zero `Real.rpow`, zero `√`). -/
theorem maclaurin_e2_ge_det_sq_rpow_free {r : ℕ} (hr : 2 ≤ r)
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosSemidef) :
    ((r : ℝ) * ((r : ℝ) - 1) / 2) ^ r * S.det ^ 2 ≤ (elemSym2 S) ^ r := by
  have hSs : Sᵀ = S := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have he2_sum : 2 * elemSym2 S = ∑ i : Fin r, ∑ j : Fin r, (S i i * S j j - S i j ^ 2) := by
    unfold elemSym2
    have htr : S.trace ^ 2 = ∑ i : Fin r, ∑ j : Fin r, S i i * S j j := by
      rw [Matrix.trace, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    have hS2 : (S * S).trace = ∑ i : Fin r, ∑ j : Fin r, S i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [sym_entry hSs i j, sq]
    rw [show 2 * ((S.trace ^ 2 - (S * S).trace) / 2) = S.trace ^ 2 - (S * S).trace by ring, htr, hS2]
    simp_rw [← Finset.sum_sub_distrib]
  rcases (posSemidef_det_ge_zero hS).eq_or_lt with hdet0 | hdet_pos
  · rw [← hdet0, zero_pow two_ne_zero, mul_zero]
    have hnn : 0 ≤ 2 * elemSym2 S := he2_sum ▸ Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sub_nonneg.mpr (posSemidef_entry_sq_le hS i j)
    exact pow_nonneg (by linarith) r
  obtain ⟨L, s, hs_pos, hdiag, hlow, hdet_s, hfac⟩ :=
    schur_ldlt_pivots (posDef_of_posSemidef_det_pos hS hdet_pos)
  let pairs : Finset (Fin r × Fin r) := Finset.univ.filter fun p => p.1 < p.2
  let swapP : Finset (Fin r × Fin r) := Finset.univ.filter fun p => p.2 < p.1
  have hdisj : Disjoint pairs swapP := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hunion : pairs ∪ swapP = (Finset.univ : Finset (Fin r)).offDiag := by
    ext p; simp only [pairs, swapP, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_offDiag]
    exact ne_iff_lt_or_gt.symm
  have hcard_swap : swapP.card = pairs.card := Finset.card_bij (fun p _ => p.swap)
    (fun p hp => by simpa [pairs, swapP] using hp) (fun _ _ _ _ h => Prod.swap_injective h)
    (fun q hq => ⟨q.swap, by simpa [pairs, swapP] using hq, Prod.swap_swap q⟩)
  have hcard : 2 * pairs.card = r * (r - 1) := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.offDiag_card, Finset.card_fin, hcard_swap] at hu
    have hmul : r * r - r = r * (r - 1) := by rw [Nat.mul_sub, mul_one]
    omega
  have hcard_r : (pairs.card : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
    have hc : (2 : ℝ) * (pairs.card : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
      have h := congrArg (Nat.cast (R := ℝ)) hcard
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)] at h
      simpa using h
    linarith
  have hsum_le : ∑ p ∈ pairs, s p.1 * s p.2 ≤ elemSym2 S := by
    have hswap_sum : ∑ p ∈ swapP, s p.1 * s p.2 = ∑ p ∈ pairs, s p.1 * s p.2 :=
      Finset.sum_bij (fun p _ => p.swap) (fun p hp => by simpa [pairs, swapP] using hp)
        (fun _ _ _ _ h => Prod.swap_injective h)
        (fun q hq => ⟨q.swap, by simpa [pairs, swapP] using hq, Prod.swap_swap q⟩)
        (fun _ _ => mul_comm _ _)
    have hoff_le : ∑ p ∈ (Finset.univ : Finset (Fin r)).offDiag, s p.1 * s p.2 ≤ 2 * elemSym2 S := by
      rw [he2_sum]
      have hf : ∑ i : Fin r, ∑ j : Fin r, (S i i * S j j - S i j ^ 2) =
          ∑ p : Fin r × Fin r, (S p.1 p.1 * S p.2 p.2 - S p.1 p.2 ^ 2) :=
        (Fintype.sum_prod_type fun p : Fin r × Fin r => S p.1 p.1 * S p.2 p.2 - S p.1 p.2 ^ 2).symm
      rw [hf]
      refine (Finset.sum_le_sum fun p hp => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
          sub_nonneg.mpr (posSemidef_entry_sq_le hS p.1 p.2))
      rcases lt_or_gt_of_ne (Finset.mem_offDiag.mp hp).2.2 with hlt | hgt
      · exact ldlt_minor_ge hs_pos hdiag hlow hfac hlt
      · simpa [mul_comm, sym_entry hSs p.1 p.2] using ldlt_minor_ge hs_pos hdiag hlow hfac hgt
    rw [← hunion, Finset.sum_union hdisj, hswap_sum] at hoff_le; linarith
  have hprod_eq : ∏ p ∈ pairs, s p.1 * s p.2 = S.det ^ (r - 1) := by
    have hswap_prod : ∏ p ∈ swapP, s p.1 * s p.2 = ∏ p ∈ pairs, s p.1 * s p.2 :=
      Finset.prod_bij (fun p _ => p.swap) (fun p hp => by simpa [pairs, swapP] using hp)
        (fun _ _ _ _ h => Prod.swap_injective h)
        (fun q hq => ⟨q.swap, by simpa [pairs, swapP] using hq, Prod.swap_swap q⟩)
        (fun _ _ => mul_comm _ _)
    have h1 : ∏ p ∈ (Finset.univ : Finset (Fin r)).offDiag, s p.1 = (∏ i : Fin r, s i) ^ (r - 1) := by
      have hoff_eq : (Finset.univ : Finset (Fin r)).offDiag =
          (Finset.univ ×ˢ Finset.univ).filter fun p : Fin r × Fin r => p.1 ≠ p.2 := by
        ext p; simp [Finset.mem_offDiag]
      rw [hoff_eq, Finset.prod_filter, Finset.prod_product, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hrow : (∏ j : Fin r, if i ≠ j then s i else 1) = ∏ j ∈ Finset.univ.erase i, s i := by
        rw [← Finset.prod_filter]
        congr 1; ext j; simp [ne_comm]
      rw [hrow, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have h2 : ∏ p ∈ (Finset.univ : Finset (Fin r)).offDiag, s p.2 =
        ∏ p ∈ (Finset.univ : Finset (Fin r)).offDiag, s p.1 :=
      Finset.prod_bij (fun p _ => p.swap)
        (fun p hp => by simpa [Finset.mem_offDiag, ne_comm] using hp)
        (fun _ _ _ _ h => Prod.swap_injective h)
        (fun q hq => ⟨q.swap, by simpa [Finset.mem_offDiag, ne_comm] using hq, Prod.swap_swap q⟩)
        (fun _ _ => rfl)
    have hsq : (∏ p ∈ pairs, s p.1 * s p.2) ^ 2 = (S.det ^ (r - 1)) ^ 2 := by
      calc (∏ p ∈ pairs, s p.1 * s p.2) ^ 2
          = (∏ p ∈ pairs, s p.1 * s p.2) * (∏ p ∈ swapP, s p.1 * s p.2) := by rw [sq, hswap_prod]
        _ = ∏ p ∈ (Finset.univ : Finset (Fin r)).offDiag, s p.1 * s p.2 := by
              rw [← Finset.prod_union hdisj, hunion]
        _ = (∏ i : Fin r, s i) ^ (r - 1) * (∏ i : Fin r, s i) ^ (r - 1) := by
              rw [Finset.prod_mul_distrib, h2, h1]
        _ = (S.det ^ (r - 1)) ^ 2 := by rw [← hdet_s, sq]
    have hnn_l : 0 ≤ ∏ p ∈ pairs, s p.1 * s p.2 :=
      Finset.prod_nonneg fun p _ => mul_nonneg (hs_pos p.1).le (hs_pos p.2).le
    have hnn_r : 0 ≤ S.det ^ (r - 1) := pow_nonneg hdet_pos.le _
    exact (sq_eq_sq₀ hnn_l hnn_r).mp hsq
  have hamgm := poly_amgm_finset pairs (fun p => s p.1 * s p.2)
    (fun p _ => mul_nonneg (hs_pos p.1).le (hs_pos p.2).le)
  have hS_sum_nn : 0 ≤ ∑ p ∈ pairs, s p.1 * s p.2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hs_pos p.1).le (hs_pos p.2).le
  have hbase : (pairs.card : ℝ) ^ pairs.card * S.det ^ (r - 1) ≤ (elemSym2 S) ^ pairs.card := by
    rw [hprod_eq] at hamgm; exact hamgm.trans (pow_le_pow_left₀ hS_sum_nn hsum_le _)
  have hsq_pow : ((pairs.card : ℝ) ^ r * S.det ^ 2) ^ (r - 1) ≤ ((elemSym2 S) ^ r) ^ (r - 1) := by
    have h := pow_le_pow_left₀ (by positivity) hbase 2
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show pairs.card * 2 = r * (r - 1) by linarith,
      mul_comm (r - 1) 2] at h
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    exact h
  rw [← hcard_r]
  by_contra! hlt
  exact not_lt_of_ge hsq_pow (pow_lt_pow_left₀ hlt (pow_nonneg (hS_sum_nn.trans hsum_le) r) (by omega))

/-- **(S5)** Pure-trace uniqueness of the Lyapunov/anticommutator kernel:
for `S.PosDef`, `S K + K S = 0 ↔ K = 0` (zero eigenvalues). -/
theorem posDef_anticommutator_eq_zero_iff {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.PosDef) (K : Matrix (Fin r) (Fin r) ℝ) : S * K + K * S = 0 ↔ K = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, Matrix.mul_zero, Matrix.zero_mul, add_zero]⟩
  have htr : (Kᵀ * S * K).trace + (K * S * Kᵀ).trace = 0 := by
    have h0 : (Kᵀ * (S * K + K * S)).trace = 0 := by rw [h, Matrix.mul_zero, Matrix.trace_zero]
    rw [Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc] at h0
    linarith [Matrix.trace_mul_comm Kᵀ (K * S)]
  have hcol : ∀ M : Matrix (Fin r) (Fin r) ℝ,
      0 ≤ (Mᵀ * S * M).trace ∧ ((Mᵀ * S * M).trace = 0 → M = 0) := fun M => by
    have htr_eq : (Mᵀ * S * M).trace =
        ∑ j : Fin r, (fun i => M i j) ⬝ᵥ (S *ᵥ fun i => M i j) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hnn : ∀ j : Fin r, 0 ≤ (fun i => M i j) ⬝ᵥ (S *ᵥ fun i => M i j) := fun j => by
      simpa [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (fun i => M i j)
    refine ⟨htr_eq ▸ Finset.sum_nonneg fun j _ => hnn j, fun hz => ?_⟩
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).mp (htr_eq ▸ hz)
    ext i j; by_contra hne
    have hpos : 0 < (fun a => M a j) ⬝ᵥ (S *ᵥ fun a => M a j) := by
      simpa [star_trivial] using hS.dotProduct_mulVec_pos (fun h0 => hne (congrFun h0 i))
    linarith [hall j (Finset.mem_univ j)]
  have h2nn : 0 ≤ (K * S * Kᵀ).trace := by
    simpa [Matrix.transpose_transpose] using (hcol Kᵀ).1
  exact (hcol K).2 (by linarith [(hcol K).1, h2nn])

/-- **(S6)** Pure-algebraic determinant floor under skew-symmetric perturbation:
for `S.PosDef` and `Aᵀ = -A`, `(det S)² ≤ (det (S + A))²` (zero `S^{-1/2}`, zero eigenvalues). -/
theorem posDef_symmPart_det_sq_le {r : ℕ} {S A : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.PosDef) (hA : Aᵀ = -A) : S.det ^ 2 ≤ (S + A).det ^ 2 := by
  have hSs : Sᵀ = S := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hSdet_pos : 0 < S.det := posDef_det_gt_zero hS
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hSdet_pos.ne'
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSu
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSu
  have hSinv_s : S⁻¹ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSs]
  have hSinv_psd : S⁻¹.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hSinv_s) fun y => by
      let x := S⁻¹ *ᵥ y
      have hSx : S *ᵥ x = y := by dsimp [x]; rw [Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec]
      change 0 ≤ star y ⬝ᵥ x
      rw [star_trivial, ← hSx, dotProduct_comm]
      simpa [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg x
  have hprod : (S - A) * S⁻¹ * (S + A) = S + Aᵀ * S⁻¹ * A := by
    calc (S - A) * S⁻¹ * (S + A)
        = (1 - A * S⁻¹) * (S + A) := by rw [Matrix.sub_mul, hSSinv]
      _ = S + A - A * (S⁻¹ * S) - A * S⁻¹ * A := by
            simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]; abel
      _ = S - A * S⁻¹ * A := by rw [hSinvS, Matrix.mul_one]; abel
      _ = S + Aᵀ * S⁻¹ * A := by rw [hA, Matrix.neg_mul, Matrix.neg_mul]; abel
  have hdet_ge : S.det ≤ (S + Aᵀ * S⁻¹ * A).det :=
    posDef_add_posSemidef_det_ge_schur hS
      (by simpa [Matrix.transpose_transpose] using congr_psd hSinv_psd Aᵀ)
  have hSsub_det : (S - A).det = (S + A).det := by
    have ht : (S - A)ᵀ = S + A := by rw [Matrix.transpose_sub, hSs, hA, sub_neg_eq_add]
    rw [← Matrix.det_transpose (S - A), ht]
  have hdet_prod : (S + A).det ^ 2 * S.det⁻¹ = (S + Aᵀ * S⁻¹ * A).det := by
    have h := congrArg Matrix.det hprod
    simp only [Matrix.det_mul, hSsub_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at h
    calc (S + A).det ^ 2 * S.det⁻¹ = (S + A).det * S.det⁻¹ * (S + A).det := by ring
      _ = (S + Aᵀ * S⁻¹ * A).det := h
  have hmul := mul_le_mul_of_nonneg_right (hdet_prod ▸ hdet_ge) hSdet_pos.le
  rw [mul_assoc, inv_mul_cancel₀ hSdet_pos.ne', mul_one, ← sq] at hmul
  exact hmul

end
end
end Paper.Library.Common.SchurRationalMatrixLemmas
