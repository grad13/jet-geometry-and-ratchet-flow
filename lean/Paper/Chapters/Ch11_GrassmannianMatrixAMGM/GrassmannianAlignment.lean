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
public import Paper.Library.RatchetFlow.GrassmannAMGM.IndefiniteSignatureBalance
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic

/-!
# `Paper.Chapters.Ch11_GrassmannianMatrixAMGM.GrassmannianAlignment`

Chapter 11 (`\label{prop:ch10-general-dim-ratchet-and-pinching}`):
General-Rank Grassmannian Cocycle, Signature-`(r, r)` Indefinite Balance, and Dinh Alignment Invariance.
-/

namespace Paper.Chapters.Ch11_GrassmannianMatrixAMGM.GrassmannianAlignment

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle
open Paper.Library.RatchetFlow.GrassmannAMGM.IndefiniteSignatureBalance

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Finite-Horizon Arbitrary-Rank Log-Volume Telescope**:
along a Ratchet trajectory from `(G 0).PosDef`, `G N` stays `PosDef` and
`r * ∑_{t < N} log(ρ t) ≤ log det G(N) - log det G(0)`. -/
theorem ratchet_log_det_telescope_gen {r : ℕ}
    (G : ℕ → Matrix (Fin r) (Fin r) ℝ) (ρ : ℕ → ℝ) (N : ℕ)
    (hG0 : (G 0).PosDef) (hGN : (G N).IsHermitian)
    (hρ : ∀ t < N, 0 < ρ t) (hstep : ∀ t < N, RelLower (G t) (G (t + 1)) (ρ t)) :
    (G N).PosDef ∧
    (∏ t ∈ Finset.range N, ρ t) ^ r * (G 0).det ≤ (G N).det ∧
    (r : ℝ) * ∑ t ∈ Finset.range N, Real.log (ρ t) ≤ Real.log (G N).det - Real.log (G 0).det := by
  have hrel := ratchet_relLower_induction G ρ N (fun t ht => (hρ t ht).le) hstep
  have hprod_pos : 0 < ∏ t ∈ Finset.range N, ρ t :=
    Finset.prod_pos fun t ht => hρ t (Finset.mem_range.mp ht)
  have hlog := relLower_log_det_transfer hG0 hGN hprod_pos hrel
  rw [Real.log_prod (fun t ht => (hρ t (Finset.mem_range.mp ht)).ne')] at hlog
  exact ⟨relLower_posDef hG0 hGN hprod_pos hrel, relLower_det_transfer hG0 hGN hprod_pos.le hrel, hlog⟩


/-- **Arbitrary-Rank `r` Matrix Hyperbolic Boost Lorentz Cancellation**:
`Bᵀ J B = diag(-G0⁻¹ + η² Rᵀ R, I_r - η² R G0 Rᵀ)` with zero linear-in-`η` cross terms. -/
theorem indefiniteBalance_metric_cancellation {r : ℕ}
    (G0 G0_inv R : Matrix (Fin r) (Fin r) ℝ)
    (hG0_sym : G0ᵀ = G0) (hG0_mul : G0 * G0_inv = 1) (hG0_inv_mul : G0_inv * G0 = 1) (η : ℝ) :
    let B : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
      Matrix.fromBlocks 1 (η • (G0 * Rᵀ)) (η • R) 1
    let J : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
      Matrix.fromBlocks (-G0_inv) 0 0 1
    Bᵀ * J * B =
      Matrix.fromBlocks (-G0_inv + (η ^ 2) • (Rᵀ * R)) 0 0 (1 - (η ^ 2) • (R * G0 * Rᵀ)) := by
  intro B J
  have hBT : Bᵀ = Matrix.fromBlocks 1 (η • Rᵀ) (η • (R * G0)) 1 := by
    dsimp [B]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hG0_sym]
  have hBTJ : Bᵀ * J = Matrix.fromBlocks (-G0_inv) (η • Rᵀ) (-(η • R)) 1 := by
    rw [hBT]; dsimp [J]; rw [Matrix.fromBlocks_multiply]
    congr 1 <;> simp [Matrix.mul_assoc, hG0_mul]
  rw [hBTJ]; dsimp [B]; rw [Matrix.fromBlocks_multiply]
  congr 1
  · rw [Matrix.neg_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
  · rw [Matrix.neg_mul, mul_smul_comm, ← Matrix.mul_assoc, hG0_inv_mul, Matrix.one_mul,
      Matrix.mul_one, neg_add_cancel]
  · rw [Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, neg_add_cancel]
  · rw [Matrix.neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul, sq, Matrix.one_mul,
      Matrix.mul_assoc, sub_eq_neg_add]


/-- **Exact Layerwise Dinh-Gauge Invariance**: `grassmannAlign (λ V) (λ⁻¹ H) = grassmannAlign V H`. -/
theorem grassmannAlign_dinh_invariant {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    grassmannAlign (lam • V) (lam⁻¹ • H) = grassmannAlign V H :=
  grassmannAlign_smul_invariant V H hlam (inv_ne_zero hlam)

/-- **Neuron-Wise Diagonal Dinh Gauge Invariance** (`rem:ch10-dinh-gauge` and
`\label{prop:ch10-general-dim-ratchet-and-pinching}` (3c)):
for any nonzero diagonal scaling `d : Fin m → ℝ` (`∀ j, d j ≠ 0`), setting
`D := Matrix.diagonal d` and `Dinv := Matrix.diagonal (fun j => (d j)⁻¹)` preserves
the cross-layer pairing and its determinant identically:
`(Dinv * V)ᵀ * (D * H) = Vᵀ * H`, `pairing (Dinv * V) (D * H) = pairing V H`,
and `areaDet (Dinv * V) (D * H) = areaDet V H`. -/
theorem dinh_diagonal_pairing_areaDet_invariant {m r : ℕ}
    (V H : Matrix (Fin m) (Fin r) ℝ) (d : Fin m → ℝ)
    (hd : ∀ j : Fin m, d j ≠ 0) :
    let D := Matrix.diagonal d
    let Dinv := Matrix.diagonal (fun j => (d j)⁻¹)
    (Dinv * V)ᵀ * (D * H) = Vᵀ * H ∧
    pairing (Dinv * V) (D * H) = pairing V H ∧
    areaDet (Dinv * V) (D * H) = areaDet V H := by
  intro D Dinv
  have hDD : Dinv * D = (1 : Matrix (Fin m) (Fin m) ℝ) := by
    dsimp [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext j
    exact inv_mul_cancel₀ (hd j)
  have hpair : (Dinv * V)ᵀ * (D * H) = Vᵀ * H := by
    rw [Matrix.transpose_mul]
    dsimp only [Dinv]
    rw [Matrix.diagonal_transpose]
    calc
      Vᵀ * Matrix.diagonal (fun j => (d j)⁻¹) * (D * H)
        = Vᵀ * (Dinv * D) * H := by simp only [Dinv, Matrix.mul_assoc]
      _ = Vᵀ * H := by rw [hDD, Matrix.mul_one]
  exact ⟨hpair, by unfold pairing; exact hpair, by unfold areaDet pairing; rw [hpair]⟩

end
end
end Paper.Chapters.Ch11_GrassmannianMatrixAMGM.GrassmannianAlignment
