module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
import Mathlib.Tactic

/-!
# Paper.Library.HarmonicLaplacian.Uncertainty.RedundantEnergyCore — Mean–Variance Readout Decomposition & Dilution

Reusable definitions and lemmas for the orthogonal mean–variance decomposition of readout energy
for a `k`-copy expansion block (`blockNet`, `blockMean`, `redundantEnergy`, `excessTension`),
Pythagorean split, fiber invariance under shared gradient updates, and exact dilution.
-/

namespace Paper.Library.HarmonicLaplacian.Uncertainty.RedundantEnergyCore

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Net readout vector `v := ∑ j, V j` of a `k`-copy block. -/
def blockNet {k : ℕ} (V : Fin k → E) : E :=
  ∑ j : Fin k, V j

/-- Block mean readout `v̄ := (k : ℝ)⁻¹ • ∑ j, V j`. -/
def blockMean {k : ℕ} (V : Fin k → E) : E :=
  ((k : ℝ)⁻¹) • blockNet V

/-- Redundant (function-preserving) variance energy `D(V) := ∑ j, ‖V j - v̄‖²`. -/
def redundantEnergy {k : ℕ} (V : Fin k → E) : ℝ :=
  ∑ j : Fin k, ‖V j - blockMean V‖ ^ 2

/-- Excess tension `Δτ(V) := D(V) / ‖blockNet V‖²`. -/
def excessTension {k : ℕ} (V : Fin k → E) : ℝ :=
  redundantEnergy V / ‖blockNet V‖ ^ 2

lemma redundantEnergy_nonneg {k : ℕ} (V : Fin k → E) : 0 ≤ redundantEnergy V :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sum_sub_blockMean {k : ℕ} (hk : 1 ≤ k) (V : Fin k → E) :
    ∑ j : Fin k, (V j - blockMean V) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  simp only [blockMean, blockNet, smul_smul, mul_inv_cancel₀ hk0, one_smul, sub_self]

/-- Exact Pythagorean mean–variance split of readout energy: `∑ j, ‖V j‖² = ‖v‖² / k + D(V)`. -/
lemma redundantEnergy_pythagorean_split {k : ℕ} (hk : 1 ≤ k) (V : Fin k → E) :
    ∑ j : Fin k, ‖V j‖ ^ 2 = ‖blockNet V‖ ^ 2 / (k : ℝ) + redundantEnergy V := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : ∀ j : Fin k,
      ‖V j‖ ^ 2 = ‖V j - blockMean V‖ ^ 2 +
        2 * inner ℝ (V j - blockMean V) (blockMean V) + ‖blockMean V‖ ^ 2 := by
    intro j
    have hdecomp : V j = (V j - blockMean V) + blockMean V := (sub_add_cancel _ _).symm
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real]
  simp_rw [h1, Finset.sum_add_distrib]
  have hcross : ∑ j : Fin k, 2 * inner ℝ (V j - blockMean V) (blockMean V) = 0 := by
    rw [← Finset.mul_sum, ← sum_inner, sum_sub_blockMean hk V, inner_zero_left, mul_zero]
  have hmean_sum : ∑ _j : Fin k, ‖blockMean V‖ ^ 2 = ‖blockNet V‖ ^ 2 / (k : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [blockMean, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk_pos)]
    field_simp
  rw [hcross, hmean_sum]
  dsimp [redundantEnergy]
  ring

/-- Unique Kronecker minimizer characterization: `D(V) = 0 ↔ ∀ j, V j = blockMean V`. -/
lemma redundantEnergy_eq_zero_iff {k : ℕ} (V : Fin k → E) :
    redundantEnergy V = 0 ↔ ∀ j : Fin k, V j = blockMean V := by
  constructor
  · intro h j
    have hsq : ‖V j - blockMean V‖ ^ 2 = 0 := by
      have hle := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (fun i _ => sq_nonneg ‖V i - blockMean V‖)).mp h
      exact hle j (Finset.mem_univ j)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · intro h
    dsimp [redundantEnergy]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [h j, sub_self, norm_zero, sq, zero_mul]

/-- Net readout update under a shared aligned-fiber step `V' j = V j - η • g_v`. -/
lemma blockNet_fiber_step {k : ℕ} (V : Fin k → E) (η : ℝ) (g_v : E) :
    blockNet (fun j => V j - η • g_v) = blockNet V - ((k : ℝ) * η) • g_v := by
  dsimp [blockNet]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- Block mean update under a shared aligned-fiber step `V' j = V j - η • g_v`. -/
lemma blockMean_fiber_step {k : ℕ} (hk : 1 ≤ k) (V : Fin k → E) (η : ℝ) (g_v : E) :
    blockMean (fun j => V j - η • g_v) = blockMean V - η • g_v := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [blockMean]
  rw [blockNet_fiber_step, smul_sub, smul_smul, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul]

/-- Exact one-step SGD invariance of redundant variance energy on an aligned fiber. -/
lemma redundantEnergy_fiber_invariant {k : ℕ} (hk : 1 ≤ k) (V : Fin k → E) (η : ℝ) (g_v : E) :
    redundantEnergy (fun j => V j - η • g_v) = redundantEnergy V := by
  dsimp [redundantEnergy]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : (V j - η • g_v) - blockMean (fun i => V i - η • g_v) = V j - blockMean V := by
    rw [blockMean_fiber_step hk]
    abel
  rw [hsub]

/-- Exact excess-tension dilution under a shared aligned-fiber step. -/
lemma excessTension_fiber_dilution {k : ℕ} (hk : 1 ≤ k) (V : Fin k → E) (η : ℝ) (g_v : E)
    (hv : blockNet V ≠ 0) (hv' : blockNet (fun j => V j - η • g_v) ≠ 0) :
    excessTension (fun j => V j - η • g_v) =
      excessTension V * (‖blockNet V‖ ^ 2 / ‖blockNet (fun j => V j - η • g_v)‖ ^ 2) := by
  have hnv : ‖blockNet V‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hnv' : ‖blockNet (fun j => V j - η • g_v)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hv')
  dsimp [excessTension]
  rw [redundantEnergy_fiber_invariant hk]
  field_simp


/-- Layer signal permeability `p(V) := (‖v‖² / k) / (‖v‖² / k + D)` measuring the fraction of
readout energy aligned with the coherent mean (`1` at Kronecker alignment, `≪ 1` at random init). -/
def layerPermeability {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (V : Fin k → E) : ℝ :=
  (‖blockNet V‖ ^ 2 / (k : ℝ)) / (‖blockNet V‖ ^ 2 / (k : ℝ) + redundantEnergy V)

/-- Continuous finite-depth ceiling `log(ρ_crit / ρ_0) / log α` induced by per-layer
Laplacian distortion `α > 1` against learnability threshold `ρ_crit > ρ_0 > 0`. -/
def depthCeiling (ρ_0 ρ_crit α : ℝ) : ℝ :=
  Real.log (ρ_crit / ρ_0) / Real.log α

end
end
end Paper.Library.HarmonicLaplacian.Uncertainty.RedundantEnergyCore
