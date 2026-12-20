module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.GrassmannAMGM.GrassmannCapacityBarriers
public import Paper.Library.Common.SchurRationalMatrixLemmas

/-! # Coupled Layer-Interface Self-Alignment & Discrete Holonomy Saddle Escape (limit-purged)
Pure-Mathlib (`v4.35.0`), limit-purged formalization of width-`m` capacity ceilings, coupled interface
bonding/anti-bonding dynamics & 1-step orthogonality recovery, skew-symmetric determinant floors &
finite-step anti-alignment self-healing, and two-batch discrete holonomy strict-saddle escape. -/

@[expose] public section
namespace Paper.Library.RatchetFlow.HyperbolicCoupled.CoupledOptimizerSelfAlignment

open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! ## Section 2 — Coupled Layer-Interface Optimizer, Bonding Modes & 1-Step Recovery -/
def coupledStep {m r : ℕ} (η : ℝ) (M : Matrix (Fin r) (Fin r) ℝ)
    (CV : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ :=
  (CV.1 + η • (CV.2 * Mᵀ), CV.2 + η • (CV.1 * M))
def coupledIsoIter {m r : ℕ} (η : ℝ) :
    ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ →
      Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ
  | 0, CV => CV
  | t + 1, CV => coupledStep η 1 (coupledIsoIter η t CV)
def bonding {m r : ℕ} (CV : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ := CV.1 + CV.2
def antiBonding {m r : ℕ} (CV : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ := CV.1 - CV.2

/-- **Closed-Form Isotropic Bonding & Anti-Bonding Mode Evolution**. -/
theorem coupledIso_bonding_antibonding_closed_form {m r : ℕ} (η : ℝ) (t : ℕ)
    (CV : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ) :
    bonding (coupledIsoIter η t CV) = (1 + η) ^ t • bonding CV ∧
      antiBonding (coupledIsoIter η t CV) = (1 - η) ^ t • antiBonding CV := by
  induction t with
  | zero => simp [coupledIsoIter]
  | succ t ih =>
    have hB : bonding (coupledIsoIter η (t + 1) CV) = (1 + η) • bonding (coupledIsoIter η t CV) := by
      ext i j; simp [coupledIsoIter, coupledStep, bonding]; ring
    have hA : antiBonding (coupledIsoIter η (t + 1) CV) = (1 - η) • antiBonding (coupledIsoIter η t CV) := by
      ext i j; simp [coupledIsoIter, coupledStep, antiBonding]; ring
    exact ⟨by rw [hB, ih.1, smul_smul, pow_succ'], by rw [hA, ih.2, smul_smul, pow_succ']⟩

private lemma gram_parallelogram {m r : ℕ} (C V : Matrix (Fin m) (Fin r) ℝ) :
    gram (C + V) + gram (C - V) = (2 : ℝ) • (gram C + gram V) ∧
      gram (C + V) - gram (C - V) = (2 : ℝ) • (pairing V C + (pairing V C)ᵀ) := by
  constructor <;> ·
    simp only [gram, pairing, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma gram_add_smul_of_orth {m r : ℕ} (X Y : Matrix (Fin m) (Fin r) ℝ) (η : ℝ)
    (hXY : Xᵀ * Y = 0) (hYX : Yᵀ * X = 0) : gram (X + η • Y) = gram X + η ^ 2 • gram Y := by
  simp [gram, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, hXY, hYX, smul_smul, sq]

/-- **One-Step Complete Orthogonality Self-Healing**. -/
theorem one_step_orthogonality_recovery {m r : ℕ}
    (CV : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ) {η : ℝ}
    (hη : 0 < η) (horth : pairing CV.2 CV.1 = 0) (hbond : (gram (bonding CV)).PosDef) :
    let CV₁ := coupledStep η 1 CV
    pairing CV₁.2 CV₁.1 = η • (gram CV.1 + gram CV.2) ∧
      gram CV₁.1 = gram CV.1 + η ^ 2 • gram CV.2 ∧ gram CV₁.2 = gram CV.2 + η ^ 2 • gram CV.1 ∧
      (pairing CV₁.2 CV₁.1).PosDef ∧ 0 < (pairing CV₁.2 CV₁.1).det ∧
      (gram CV₁.1).PosDef ∧ (gram CV₁.2).PosDef ∧ 0 < grassmannAlign CV₁.2 CV₁.1 := by
  intro CV₁
  have hVC : CV.2ᵀ * CV.1 = 0 := horth
  have hCV : CV.1ᵀ * CV.2 = 0 := by simpa [pairing, Matrix.transpose_mul] using congrArg Matrix.transpose horth
  have hCV1 : CV₁.1 = CV.1 + η • CV.2 := by simp [CV₁, coupledStep]
  have hCV2 : CV₁.2 = CV.2 + η • CV.1 := by simp [CV₁, coupledStep]
  have hpair1 : pairing CV₁.2 CV₁.1 = η • (gram CV.1 + gram CV.2) := by
    simp [pairing, gram, hCV1, hCV2, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hVC, hCV, smul_add, add_comm]
  have hgram1 : gram CV₁.1 = gram CV.1 + η ^ 2 • gram CV.2 := hCV1 ▸ gram_add_smul_of_orth CV.1 CV.2 η hCV hVC
  have hgram2 : gram CV₁.2 = gram CV.2 + η ^ 2 • gram CV.1 := hCV2 ▸ gram_add_smul_of_orth CV.2 CV.1 η hVC hCV
  have hsum_rel : ∀ u : Fin r → ℝ,
      (1 / 2 : ℝ) * quadForm (gram (bonding CV)) u ≤ quadForm (gram CV.1) u + quadForm (gram CV.2) u := fun u => by
    have hpar := congrArg (fun M => quadForm M u) (gram_parallelogram CV.1 CV.2).1
    have hnn := quadForm_gram_nonneg (CV.1 - CV.2) u
    simp only [quadForm, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, bonding] at hpar hnn ⊢; linarith
  have hpair_pos : (pairing CV₁.2 CV₁.1).PosDef :=
    relLower_posDef hbond
      (hpair1 ▸ Matrix.isHermitian_iff_isSymm.mpr (by simp [gram, Matrix.IsSymm, Matrix.transpose_mul]))
      (by positivity : 0 < η / 2) fun u => by
        have hs := mul_le_mul_of_nonneg_left (hsum_rel u) hη.le
        rw [hpair1]
        simp only [quadForm, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
          dotProduct_add, smul_eq_mul] at hs ⊢
        linarith
  have hcombo : ∀ (X Y : Matrix (Fin m) (Fin r) ℝ),
      (∀ u, (1 / 2 : ℝ) * quadForm (gram (bonding CV)) u ≤ quadForm (gram X) u + quadForm (gram Y) u) →
      (gram X + η ^ 2 • gram Y).PosDef := fun X Y hsum => by
    let c : ℝ := min 1 (η ^ 2)
    have hc : 0 < c := lt_min one_pos (sq_pos_of_pos hη)
    refine relLower_posDef hbond
      (Matrix.isHermitian_iff_isSymm.mpr (by simp [gram, Matrix.IsSymm, Matrix.transpose_mul]))
      (half_pos hc) fun u => ?_
    have hs := mul_le_mul_of_nonneg_left (hsum u) hc.le
    have hc1 := mul_le_mul_of_nonneg_right (min_le_left 1 (η ^ 2)) (quadForm_gram_nonneg X u)
    have hc2 := mul_le_mul_of_nonneg_right (min_le_right 1 (η ^ 2)) (quadForm_gram_nonneg Y u)
    simp only [quadForm, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, c] at hs hc1 hc2 ⊢
    linarith
  have hgram1_pos : (gram CV₁.1).PosDef := hgram1 ▸ hcombo CV.1 CV.2 hsum_rel
  have hgram2_pos : (gram CV₁.2).PosDef := hgram2 ▸ hcombo CV.2 CV.1 fun u => by linarith [hsum_rel u]
  have hdetP_pos : 0 < (pairing CV₁.2 CV₁.1).det :=
    Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hpair_pos
  have hdetG2_pos : 0 < (gram CV₁.2).det :=
    Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hgram2_pos
  have hdetG1_pos : 0 < (gram CV₁.1).det :=
    Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hgram1_pos
  exact ⟨hpair1, hgram1, hgram2, hpair_pos, hdetP_pos, hgram1_pos, hgram2_pos,
    div_pos (sq_pos_of_pos hdetP_pos) (mul_pos hdetG2_pos hdetG1_pos)⟩

/-! ## Section 3 — Skew-Symmetric Determinant Floor & Finite-Step Anti-Alignment Self-Healing -/
/-- **Symmetric-Part Determinant Lower Bound**. -/
theorem posDef_symmPart_det_sq_le {r : ℕ} (F : Matrix (Fin r) (Fin r) ℝ)
    (hS : ((1 / 2 : ℝ) • (F + Fᵀ)).PosDef) :
    (((1 / 2 : ℝ) • (F + Fᵀ)).det) ^ 2 ≤ F.det ^ 2 ∧ F.det ≠ 0 := by
  let S : Matrix (Fin r) (Fin r) ℝ := (1 / 2 : ℝ) • (F + Fᵀ)
  let A : Matrix (Fin r) (Fin r) ℝ := (1 / 2 : ℝ) • (F - Fᵀ)
  have hF_split : F = S + A := by
    ext i j
    simp [S, A]
    ring
  have hAT : Aᵀ = -A := by
    ext i j
    simp [A]
    ring
  have hS_sq : S.det ^ 2 ≤ F.det ^ 2 := by
    have h : S.det ^ 2 ≤ (S + A).det ^ 2 :=
      Paper.Library.Common.SchurRationalMatrixLemmas.posDef_symmPart_det_sq_le hS hAT
    rwa [← hF_split] at h
  refine ⟨hS_sq, fun hF0 => ?_⟩
  have hS_pos : 0 < S.det := Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hS
  have hS_sq_le0 : S.det ^ 2 ≤ 0 := by simpa [hF0] using hS_sq
  linarith [sq_pos_of_pos hS_pos]

lemma one_add_mul_le_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := pow_succ (1 + x) n ▸ mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x)
    push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]

lemma half_sub_gram_relLower {m r : ℕ} (A B : Matrix (Fin m) (Fin r) ℝ) {α : ℝ}
    (hA : ∀ u : Fin r → ℝ, α * (u ⬝ᵥ u) ≤ quadForm (gram A) u)
    (hB : ∀ u : Fin r → ℝ, quadForm (gram B) u ≤ (1 / 4 : ℝ) * α * (u ⬝ᵥ u)) :
    RelLower 1 (gram ((1 / 2 : ℝ) • (A - B))) ((1 / 16 : ℝ) * α) := fun u => by
  have ha := quadForm_gram_eq_sum_sq A u ▸ hA u
  have hb := quadForm_gram_eq_sum_sq B u ▸ hB u
  have hident : (∑ j : Fin m, (A.mulVec u j - B.mulVec u j) ^ 2) - (1 / 4 : ℝ) * ∑ j : Fin m, (A.mulVec u j) ^ 2 =
      (∑ j : Fin m, 2 * ((1 / 2 : ℝ) * A.mulVec u j - B.mulVec u j) ^ 2) +
        ((1 / 4 : ℝ) * ∑ j : Fin m, (A.mulVec u j) ^ 2 - ∑ j : Fin m, (B.mulVec u j) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hnn : 0 ≤ ∑ j : Fin m, 2 * ((1 / 2 : ℝ) * A.mulVec u j - B.mulVec u j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_two (sq_nonneg _)
  have hq : quadForm (gram ((1 / 2 : ℝ) • (A - B))) u =
      (1 / 4 : ℝ) * ∑ j : Fin m, (A.mulVec u j - B.mulVec u j) ^ 2 := by
    rw [quadForm_gram_eq_sum_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
  rw [hq, show quadForm (1 : Matrix (Fin r) (Fin r) ℝ) u = u ⬝ᵥ u by simp [quadForm]]; nlinarith

lemma coupledIso_polarization {m r : ℕ} (η : ℝ) (t : ℕ)
    (CV₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ) :
    let CV_t := coupledIsoIter η t CV₀
    (1 / 2 : ℝ) • (pairing CV_t.2 CV_t.1 + (pairing CV_t.2 CV_t.1)ᵀ) =
        (1 / 4 : ℝ) • ((1 + η) ^ (2 * t) • gram (bonding CV₀) - (1 - η) ^ (2 * t) • gram (antiBonding CV₀)) ∧
      gram CV_t.1 + gram CV_t.2 =
        (1 / 2 : ℝ) • ((1 + η) ^ (2 * t) • gram (bonding CV₀) + (1 - η) ^ (2 * t) • gram (antiBonding CV₀)) := by
  intro CV_t; obtain ⟨hBt, hAt⟩ := coupledIso_bonding_antibonding_closed_form η t CV₀
  obtain ⟨hpar_add, hpar_sub⟩ := gram_parallelogram CV_t.1 CV_t.2
  have hBg : gram (CV_t.1 + CV_t.2) = (1 + η) ^ (2 * t) • gram (bonding CV₀) := by
    change gram (bonding CV_t) = _; rw [hBt, gram_smul, ← pow_mul, mul_comm t 2]
  have hAg : gram (CV_t.1 - CV_t.2) = (1 - η) ^ (2 * t) • gram (antiBonding CV₀) := by
    change gram (antiBonding CV_t) = _; rw [hAt, gram_smul, ← pow_mul, mul_comm t 2]
  exact ⟨by calc (1 / 2 : ℝ) • (pairing CV_t.2 CV_t.1 + (pairing CV_t.2 CV_t.1)ᵀ)
      = (1 / 4 : ℝ) • ((2 : ℝ) • (pairing CV_t.2 CV_t.1 + (pairing CV_t.2 CV_t.1)ᵀ)) := by rw [smul_smul]; norm_num
    _ = _ := by rw [← hpar_sub, hBg, hAg],
    by calc gram CV_t.1 + gram CV_t.2
        = (1 / 2 : ℝ) • ((2 : ℝ) • (gram CV_t.1 + gram CV_t.2)) := by rw [smul_smul]; norm_num
      _ = _ := by rw [← hpar_add, hBg, hAg]⟩

/-! ## Section 4 — Discrete Holonomy (`B₁ ≠ B₂`) Strict-Saddle Escape Theorem -/
/-- **Full-Batch Dead-Saddle Permanent Trapping**. -/
theorem full_batch_saddle_trapped_forever {m r : ℕ} (η : ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ) (hS : Sᵀ = S)
    (CV₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ)
    (hdead : bonding CV₀ = 0) (t : ℕ) :
    let CV_t := Nat.iterate (coupledStep η S) t CV₀
    bonding CV_t = 0 ∧ CV_t.2 = -CV_t.1 ∧
      ∀ u : Fin r → ℝ, quadForm (pairing CV_t.2 CV_t.1) u ≤ 0 := by
  have hstep : ∀ CV : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ,
      bonding CV = 0 → bonding (coupledStep η S CV) = 0 := fun CV h0 => by
    simp only [bonding, coupledStep, hS, eq_neg_of_add_eq_zero_right h0, Matrix.neg_mul, smul_neg]; abel
  have hiter : ∀ (k : ℕ) (CV : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin m) (Fin r) ℝ),
      bonding CV = 0 → bonding (Nat.iterate (coupledStep η S) k CV) = 0 := fun k => by
    induction k with | zero => exact fun _ h => h | succ k ih => exact fun CV h => ih _ (hstep CV h)
  intro CV_t
  have hB0 : bonding CV_t = 0 := hiter t CV₀ hdead
  have hV : CV_t.2 = -CV_t.1 := eq_neg_of_add_eq_zero_right hB0
  refine ⟨hB0, hV, fun u => ?_⟩
  have hpair : quadForm (pairing CV_t.2 CV_t.1) u = -quadForm (gram CV_t.1) u := by
    simp [pairing, gram, hV, quadForm, Matrix.neg_mulVec, dotProduct_neg]
  linarith [quadForm_gram_nonneg CV_t.1 u]

/-- **Unbiased Two-Batch Discrete Holonomy Bonding Kick**. -/
theorem two_batch_discrete_holonomy_bonding_kick {m r : ℕ} (η : ℝ)
    (S K : Matrix (Fin r) (Fin r) ℝ) (hS : Sᵀ = S) (hK : Kᵀ = -K)
    (C₀ V₀ : Matrix (Fin m) (Fin r) ℝ) (hdead : bonding (C₀, V₀) = 0) :
    let CV_12 := coupledStep η (S - K) (coupledStep η (S + K) (C₀, V₀))
    let CV_21 := coupledStep η (S + K) (coupledStep η (S - K) (C₀, V₀))
    bonding CV_12 = (2 * η ^ 2) • (C₀ * (S * K + K * S)) ∧
      bonding CV_21 = -(2 * η ^ 2) • (C₀ * (S * K + K * S)) ∧
      bonding CV_12 - bonding CV_21 = (4 * η ^ 2) • (C₀ * (S * K + K * S)) := by
  have hV₀ : V₀ = -C₀ := eq_neg_of_add_eq_zero_right hdead
  have hcalc : ∀ K' : Matrix (Fin r) (Fin r) ℝ, K'ᵀ = -K' →
      bonding (coupledStep η (S - K') (coupledStep η (S + K') (C₀, V₀))) =
        (2 * η ^ 2) • (C₀ * (S * K' + K' * S)) := fun K' hK' => by
    have hTa : (S + K')ᵀ = S - K' := by rw [Matrix.transpose_add, hS, hK', sub_eq_add_neg]
    have hTs : (S - K')ᵀ = S + K' := by rw [Matrix.transpose_sub, hS, hK', sub_neg_eq_add]
    simp only [bonding, coupledStep, hV₀, hTa, hTs, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.mul_sub, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc, smul_add, smul_sub, smul_neg, smul_smul]
    ext i a; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  intro CV_12 CV_21
  have h12 : bonding CV_12 = (2 * η ^ 2) • (C₀ * (S * K + K * S)) := hcalc K hK
  have h21 : bonding CV_21 = -(2 * η ^ 2) • (C₀ * (S * K + K * S)) := by
    have hc21 := hcalc (-K) (by rw [Matrix.transpose_neg, hK])
    have hneg_eq : C₀ * (S * -K + -K * S) = -(C₀ * (S * K + K * S)) := by
      rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, Matrix.mul_neg]
    simp only [sub_neg_eq_add, ← sub_eq_add_neg] at hc21; rw [hc21, hneg_eq]; ext i a
    simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  refine ⟨h12, h21, ?_⟩
  rw [h12, h21]; ext i a; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- **Positive-Definite Anticommutator Non-Degeneracy (`S * K + K * S = 0 ↔ K = 0`)**. -/
theorem posDef_anticommutator_eq_zero_iff {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef) (K : Matrix (Fin r) (Fin r) ℝ) :
    S * K + K * S = 0 ↔ K = 0 :=
  Paper.Library.Common.SchurRationalMatrixLemmas.posDef_anticommutator_eq_zero_iff hS K

/-- **`2 × 2` Symmetric–Skew Anticommutator Identity (`S * K + K * S = S.trace • K`)**. -/
theorem two_by_two_symm_skew_anticommutator
    (S K : Matrix (Fin 2) (Fin 2) ℝ) (hS : Sᵀ = S) (hK : Kᵀ = -K) :
    S * K + K * S = S.trace • K ∧ (S.PosDef → K ≠ 0 → (S * K + K * S).det ≠ 0) := by
  have hS10 : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS 0) 1
  have hK00 : K 0 0 = 0 := by linarith [show K 0 0 = -K 0 0 from congrFun (congrFun hK 0) 0]
  have hK11 : K 1 1 = 0 := by linarith [show K 1 1 = -K 1 1 from congrFun (congrFun hK 1) 1]
  have hK10 : K 1 0 = -K 0 1 := by simpa using congrFun (congrFun hK 0) 1
  have hanti : S * K + K * S = S.trace • K := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two, hS10, hK00, hK11, hK10] <;> ring
  refine ⟨hanti, fun hSpos hKne => ?_⟩
  have hK01_ne : K 0 1 ≠ 0 := fun h0 => hKne (by ext i j; fin_cases i <;> fin_cases j <;> simp [hK00, hK11, hK10, h0])
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  have h0 : 0 < S 0 0 := by
    simpa [e0, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
      hSpos.dotProduct_mulVec_pos (show e0 ≠ 0 from fun h => one_ne_zero (congrFun h 0))
  have h1 : 0 < S 1 1 := by
    simpa [e1, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
      hSpos.dotProduct_mulVec_pos (show e1 ≠ 0 from fun h => one_ne_zero (congrFun h 1))
  have htr_pos : 0 < S.trace := by simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; linarith
  rw [hanti, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two, hK00, hK11, hK10]
  exact (mul_pos (sq_pos_of_pos htr_pos) (by simpa [sq] using sq_pos_of_ne_zero hK01_ne)).ne'

end
end Paper.Library.RatchetFlow.HyperbolicCoupled.CoupledOptimizerSelfAlignment
