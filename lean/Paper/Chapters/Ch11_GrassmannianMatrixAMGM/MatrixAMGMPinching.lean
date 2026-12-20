module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle
public import Paper.Library.RatchetFlow.GrassmannAMGM.MatrixAMGMFloor
public import Paper.Library.RatchetFlow.GrassmannAMGM.WaveletKurtosisPinching
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic
public import Paper.Library.Common.SchurLDLTAlgebra

/-!
# `Paper.Chapters.Ch11_GrassmannianMatrixAMGM.MatrixAMGMPinching`

Chapter 11 (`\label{prop:ch10-matrix-amgm-and-pinching}`):
Arbitrary-Depth PSD Matrix AM–GM Floor and Two-Zone Mother-Wavelet Kurtosis Pinching.
-/

namespace Paper.Chapters.Ch11_GrassmannianMatrixAMGM.MatrixAMGMPinching

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle
open Paper.Library.RatchetFlow.GrassmannAMGM.MatrixAMGMFloor
open Paper.Library.RatchetFlow.GrassmannAMGM.WaveletKurtosisPinching

@[expose] public section
noncomputable section
set_option autoImplicit false

theorem arbitrary_depth_rank_gram_amgm_floor {L r m : ℕ} (hr : 0 < r)
    (C : Fin (L + 1) → Matrix (Fin m) (Fin r) ℝ) (V : Fin L → Matrix (Fin m) (Fin r) ℝ)
    (M : Matrix (Fin r) (Fin r) ℝ) {dMin : ℝ} (hd : 0 ≤ dMin) :
    let G : Fin (L + 1) → Matrix (Fin r) (Fin r) ℝ := fun k => (C k)ᵀ * C k
    let D : Fin L → Matrix (Fin r) (Fin r) ℝ := fun l => (V l)ᵀ * V l
    let F : Fin L → Matrix (Fin r) (Fin r) ℝ := fun l => (V l)ᵀ * C l.succ
    let K : Fin (L + 1) → ℝ := Fin.lastCases ((Mᵀ * M) * G (Fin.last L)).trace
      (fun l => dMin ^ 2 * ((Mᵀ * D l * M) * G l.castSucc).trace)
    ((L + 1 : ℕ) : ℝ) * (r : ℝ) * (|M.det| ^ 2) ^ ((1 : ℝ) / (r : ℝ)) *
      dMin ^ ((2 * (L : ℝ)) / ((L + 1 : ℕ) : ℝ)) *
      ((G 0).det * ∏ l : Fin L, (F l).det ^ 2) ^ ((1 : ℝ) / ((r : ℝ) * ((L + 1 : ℕ) : ℝ))) ≤
      ∑ k : Fin (L + 1), K k := by
  intro G D F K
  have hG_psd : ∀ k : Fin (L + 1), (G k).PosSemidef := fun k => posSemidef_transpose_mul_self (C k)
  have hD_psd : ∀ l : Fin L, (D l).PosSemidef := fun l => posSemidef_transpose_mul_self (V l)
  have hMTM_psd : (Mᵀ * M).PosSemidef := posSemidef_transpose_mul_self M
  have hK_top : (r : ℝ) * (M.det ^ 2 * (G (Fin.last L)).det) ^ ((1 : ℝ) / (r : ℝ)) ≤ K (Fin.last L) := by
    have htr := posSemidef_trace_mul_ge_r_det hr hMTM_psd (hG_psd (Fin.last L))
    have hdet : (Mᵀ * M).det = M.det ^ 2 := by rw [Matrix.det_mul, Matrix.det_transpose, sq]
    simpa [K, hdet] using htr
  have hK_hid : ∀ l : Fin L,
      dMin ^ 2 * ((r : ℝ) * (M.det ^ 2 * (D l).det * (G l.castSucc).det) ^ ((1 : ℝ) / (r : ℝ))) ≤
        K l.castSucc := fun l => by
    have hMDM_psd : (Mᵀ * D l * M).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hD_psd l).conjTranspose_mul_mul_same M
    have htr := posSemidef_trace_mul_ge_r_det hr hMDM_psd (hG_psd l.castSucc)
    have hdet : (Mᵀ * D l * M).det * (G l.castSucc).det = M.det ^ 2 * (D l).det * (G l.castSucc).det := by
      simp only [Matrix.det_mul, Matrix.det_transpose]; ring
    rw [hdet] at htr
    simpa [K] using mul_le_mul_of_nonneg_left htr (sq_nonneg dMin)
  have hArea : ∀ l : Fin L, (F l).det ^ 2 ≤ (D l).det * (G l.succ).det := fun l => by
    simpa [F, D, G, mul_comm] using gram_areaPairing_sq_le_det_mul_det (C l.succ) (V l)
  exact arbitrary_depth_rank_matrix_amgm_floor hr (fun k => (G k).det) (fun l => (D l).det)
    (fun l => (F l).det) K hd (Paper.Library.Common.SchurLDLTAlgebra.posSemidef_det_ge_zero (hG_psd 0)) (fun l => (Paper.Library.Common.SchurLDLTAlgebra.posSemidef_det_ge_zero (hG_psd l.succ)))
    (fun l => (Paper.Library.Common.SchurLDLTAlgebra.posSemidef_det_ge_zero (hD_psd l))) hK_top hK_hid hArea


/-- **Two-Zone `(M2)` Wavelet IPR Contraction**:
For an `(M2)` mother wavelet `W` with active-zone gain `1 + α * W.κ_wave` on `|z j| ≤ R_act`
and tail-zone gain `1 + α * W.φ_tail R_tail` on `R_tail ≤ |z j|`, the two-zone radially damped
update strictly preserves positivity of the `ℓ₂` norm and contracts `IPR_4(z⁺) ≤ IPR_4(z)`. -/
theorem m2_two_zone_wavelet_ipr_contraction (W : OrderKJetMotherWavelet) {m : ℕ}
    (z : Fin m → ℝ) (α R_act R_tail : ℝ)
    (hα : 0 ≤ α) (_hR_act : 0 ≤ R_act) (_hR_lt : R_act < R_tail) (_hZ_tail : W.Z_tail ≤ R_tail)
    (hz_zone : ∀ j : Fin m, |z j| ≤ R_act ∨ R_tail ≤ |z j|)
    (htail_reg : ∀ j : Fin m, R_tail ≤ |z j| →
      W.φ_tail R_tail ≤ W.κ_wave ∧
        (1 + α * W.κ_wave) * R_act ≤ (1 + α * W.φ_tail R_tail) * R_tail)
    (hz : 0 < ∑ j : Fin m, z j ^ 2) :
    let c : Fin m → ℝ := fun j => if |z j| ≤ R_act then 1 + α * W.κ_wave else 1 + α * W.φ_tail R_tail
    0 < ∑ j : Fin m, (c j * z j) ^ 2 ∧
      (∑ j : Fin m, (c j * z j) ^ 4) / (∑ j : Fin m, (c j * z j) ^ 2) ^ 2 ≤
        (∑ j : Fin m, z j ^ 4) / (∑ j : Fin m, z j ^ 2) ^ 2 := by
  dsimp only
  let c : Fin m → ℝ := fun j =>
    if |z j| ≤ R_act then 1 + α * W.κ_wave else 1 + α * W.φ_tail R_tail
  have hact_ge1 : 1 ≤ 1 + α * W.κ_wave := by
    have := mul_nonneg hα W.hκ_pos.le
    linarith
  have htail_ge1 : 1 ≤ 1 + α * W.φ_tail R_tail := by
    have := mul_nonneg hα (W.hφ_nonneg R_tail)
    linarith
  have hact_nn : 0 ≤ 1 + α * W.κ_wave := by linarith
  have htail_nn : 0 ≤ 1 + α * W.φ_tail R_tail := by linarith
  have hc_ge_one : ∀ j : Fin m, 1 ≤ c j := fun j => by
    dsimp [c]
    split_ifs <;> assumption
  have hc_anti : ∀ i j : Fin m, z i ^ 2 ≤ z j ^ 2 → c j ≤ c i := fun i j hij => by
    have habs : |z i| ≤ |z j| := sq_le_sq.mp hij
    dsimp [c]
    by_cases hi : |z i| ≤ R_act <;> by_cases hj : |z j| ≤ R_act
    · simp [hi, hj]
    · simp only [hi, ↓reduceIte, hj]
      have htail_j : R_tail ≤ |z j| := (hz_zone j).resolve_left hj
      exact add_le_add_right (mul_le_mul_of_nonneg_left (htail_reg j htail_j).1 hα) 1
    · exfalso; exact hi (habs.trans hj)
    · simp [hi, hj]
  have hc_mono : ∀ i j : Fin m, z i ^ 2 ≤ z j ^ 2 → (c i * z i) ^ 2 ≤ (c j * z j) ^ 2 :=
    fun i j hij => by
      have habs : |z i| ≤ |z j| := sq_le_sq.mp hij
      have hnonneg : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x ^ 2 ≤ y ^ 2 := fun x y hx hxy =>
        pow_le_pow_left₀ hx hxy 2
      have hci_nn : 0 ≤ c i := le_trans zero_le_one (hc_ge_one i)
      have hcj_nn : 0 ≤ c j := le_trans zero_le_one (hc_ge_one j)
      have hsq_abs : ∀ k : Fin m, (c k * z k) ^ 2 = (c k * |z k|) ^ 2 := fun k => by
        rw [mul_pow, mul_pow, sq_abs]
      rw [hsq_abs i, hsq_abs j]
      refine hnonneg _ _ (mul_nonneg hci_nn (abs_nonneg _)) ?_
      dsimp [c]
      by_cases hi : |z i| ≤ R_act <;> by_cases hj : |z j| ≤ R_act
      · simp only [hi, ↓reduceIte, hj]
        exact mul_le_mul_of_nonneg_left habs hact_nn
      · simp only [hi, ↓reduceIte, hj]
        have htail_j : R_tail ≤ |z j| := (hz_zone j).resolve_left hj
        calc (1 + α * W.κ_wave) * |z i|
            ≤ (1 + α * W.κ_wave) * R_act := mul_le_mul_of_nonneg_left hi hact_nn
          _ ≤ (1 + α * W.φ_tail R_tail) * R_tail := (htail_reg j htail_j).2
          _ ≤ (1 + α * W.φ_tail R_tail) * |z j| := mul_le_mul_of_nonneg_left htail_j htail_nn
      · exfalso; exact hi (habs.trans hj)
      · simp only [hi, ↓reduceIte, hj]
        exact mul_le_mul_of_nonneg_left habs htail_nn
  exact (radially_damped_ipr_contraction z c hc_ge_one hc_anti hc_mono hz).2

end
end
end Paper.Chapters.Ch11_GrassmannianMatrixAMGM.MatrixAMGMPinching
