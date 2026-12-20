module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle
public import Mathlib.Tactic
public import Paper.Library.Common.SchurLDLTAlgebra

/-!
# Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle — Abstract Compositional Ratchet Flow Semigroup

Unified finite-dimensional primal–dual ratchet semigroupoid (`RatchetState`, `RatchetFlowCocycle`)
with zero probabilistic independence, zero Leave-One-Out surrogates, and zero Grönwall exponentials
(0 `sorry`, 0 `admit`, standard 3 axioms only):
1. **Section 1 — Adjoint Carrier & Coherent Rank-`r` Shear Annihilation**:
   `adjoint_carrier_annihilation`, `coherent_shear_annihilation`, and
   `carrier_plus_shear_pairing_invariance`.
2. **Section 2 — Gram & Dispersion Ratchet Step**:
   `gram_ratchet_step`, `gram_lowerTriangular_shear_det`, `dispersion_ratio_contraction`, and
   `gram_ratchet_step_contraction`.
3. **Section 3 — Primal–Dual State & Heterogeneous-Width Semigroupoid Morphism**:
   `RatchetState`, `RatchetFlowCocycle`, `id`, `comp`, `ofGramStep`, universal contraction &
   invariance theorems, and `chain_closure`.
4. **Section 4 — Concrete Non-Trivial Witnesses**:
   `witnessState1`, `witnessState2`, `witnessCocycle`, and `witness_chain_test`.
-/

namespace Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle

open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Helpers — Gram Hermiticity & Pairing Linearity -/

lemma gram_isHermitian {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) : (gram X).IsHermitian :=
  isHermitian_of_transpose_eq <| by simp [gram, Matrix.transpose_mul]

lemma pairing_add_right {m r : ℕ} (V H₁ H₂ : Matrix (Fin m) (Fin r) ℝ) :
    pairing V (H₁ + H₂) = pairing V H₁ + pairing V H₂ := by
  simp [pairing, Matrix.mul_add]

/-! ## Section 1 — Adjoint Carrier & Coherent Rank-`r` Shear Annihilation -/

/-- **Adjoint Carrier Annihilation (Zero Independence / Zero LOO)**:
from `V₁ = W_0ᵀ * V₂` and `V₁ᵀ * H₁_perp = 0`, `V₂ᵀ * (W_0 * H₁_perp) = 0` follows
deterministically without any independence or Leave-One-Out surrogate. -/
theorem adjoint_carrier_annihilation {m₁ m₂ r : ℕ}
    (V₁ : Matrix (Fin m₁) (Fin r) ℝ) (V₂ : Matrix (Fin m₂) (Fin r) ℝ)
    (W_0 : Matrix (Fin m₂) (Fin m₁) ℝ) (H₁_perp : Matrix (Fin m₁) (Fin r) ℝ)
    (hV : V₁ = W_0ᵀ * V₂) (hperp : pairing V₁ H₁_perp = 0) :
    pairing V₂ (W_0 * H₁_perp) = 0 := by
  unfold pairing
  calc V₂ᵀ * (W_0 * H₁_perp)
      = (V₂ᵀ * W_0) * H₁_perp := by rw [Matrix.mul_assoc]
    _ = (W_0ᵀ * V₂)ᵀ * H₁_perp := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = V₁ᵀ * H₁_perp := by rw [hV]
    _ = 0 := hperp

/-- **Coherent Rank-`r` Shear Annihilation**:
if every column of `H₁_perp` is orthogonal to the columns of `Q`, then `Qᵀ * H₁_perp = 0` and
any coherent rank-`k` shear `(U_coh * Qᵀ) * H₁_perp = 0` regardless of `‖U_coh‖_F`. -/
theorem coherent_shear_annihilation {m₁ m₂ r k : ℕ}
    (U_coh : Matrix (Fin m₂) (Fin k) ℝ) (Q : Matrix (Fin m₁) (Fin k) ℝ)
    (H₁_perp : Matrix (Fin m₁) (Fin r) ℝ)
    (hQ : ∀ j : Fin r, Qᵀ *ᵥ (fun i => H₁_perp i j) = 0) :
    Qᵀ * H₁_perp = 0 ∧ (U_coh * Qᵀ) * H₁_perp = 0 := by
  have hQH : Qᵀ * H₁_perp = 0 := by
    ext a j
    have hj := congrFun (hQ j) a
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hj
  refine ⟨hQH, ?_⟩
  rw [Matrix.mul_assoc, hQH, Matrix.mul_zero]

/-- **Carrier + Coherent Shear Pairing Invariance**:
for `W = W_0 + U_coh * Qᵀ` and primal split `H₁ = H₁_coh + H₁_perp` with `V₁ = W_0ᵀ * V₂`,
`V₁ᵀ * H₁_perp = 0`, and `Qᵀ * H₁_perp = 0`, the dual pairing ignores `H₁_perp` identically. -/
theorem carrier_plus_shear_pairing_invariance {m₁ m₂ r k : ℕ}
    (V₁ : Matrix (Fin m₁) (Fin r) ℝ) (V₂ : Matrix (Fin m₂) (Fin r) ℝ)
    (W_0 : Matrix (Fin m₂) (Fin m₁) ℝ)
    (U_coh : Matrix (Fin m₂) (Fin k) ℝ) (Q : Matrix (Fin m₁) (Fin k) ℝ)
    (H₁_coh H₁_perp : Matrix (Fin m₁) (Fin r) ℝ)
    (hV : V₁ = W_0ᵀ * V₂) (hperp : pairing V₁ H₁_perp = 0)
    (hQ : ∀ j : Fin r, Qᵀ *ᵥ (fun i => H₁_perp i j) = 0) :
    pairing V₂ ((W_0 + U_coh * Qᵀ) * (H₁_coh + H₁_perp)) =
      pairing V₂ ((W_0 + U_coh * Qᵀ) * H₁_coh) := by
  have hadj : pairing V₂ (W_0 * H₁_perp) = 0 :=
    adjoint_carrier_annihilation V₁ V₂ W_0 H₁_perp hV hperp
  have hshear : (U_coh * Qᵀ) * H₁_perp = 0 :=
    (coherent_shear_annihilation U_coh Q H₁_perp hQ).2
  rw [Matrix.mul_add, pairing_add_right, Matrix.add_mul W_0 (U_coh * Qᵀ) H₁_perp,
    pairing_add_right, hadj, hshear]
  simp [pairing]

/-! ## Section 2 — Gram & Dispersion Ratchet Step -/

/-- **Gram Ratchet Step (Congruence Elevation + Relative 2-Jet Leakage)**:
if `gram H₂ = A * gram H₁_coh * Aᵀ + E` with relative congruence gain `1 + α`, relative
2-jet leakage `|uᵀ E u| ≤ ε uᵀ (gram H₁_coh) u`, and `0 < 1 + α - ε`, then `RelLower`,
`PosDef`, and determinant growth `(1 + α - ε)^r * det(gram H₁_coh) ≤ det(gram H₂)` hold. -/
theorem gram_ratchet_step {m₁ m₂ r : ℕ}
    (H₁_coh : Matrix (Fin m₁) (Fin r) ℝ) (H₂ : Matrix (Fin m₂) (Fin r) ℝ)
    (A E : Matrix (Fin r) (Fin r) ℝ) (α ε : ℝ)
    (hH₁ : (gram H₁_coh).PosDef)
    (hgram : gram H₂ = A * gram H₁_coh * Aᵀ + E)
    (hcong : RelLower (gram H₁_coh) (A * gram H₁_coh * Aᵀ) (1 + α))
    (hleak : ∀ u : Fin r → ℝ, |quadForm E u| ≤ ε * quadForm (gram H₁_coh) u)
    (hρ : 0 < 1 + α - ε) :
    RelLower (gram H₁_coh) (gram H₂) (1 + α - ε) ∧
    (gram H₂).PosDef ∧
    (1 + α - ε) ^ r * (gram H₁_coh).det ≤ (gram H₂).det := by
  have hrel : RelLower (gram H₁_coh) (gram H₂) (1 + α - ε) := by
    rw [hgram]
    exact relLower_add_relLeak hcong hleak
  have hH₂ : (gram H₂).PosDef :=
    relLower_posDef hH₁ (gram_isHermitian H₂) hρ hrel
  have hdet : (1 + α - ε) ^ r * (gram H₁_coh).det ≤ (gram H₂).det :=
    relLower_det_transfer hH₁ (gram_isHermitian H₂) hρ.le hrel
  exact ⟨hrel, hH₂, hdet⟩

/-- **Lower-Triangular Borel Congruence Shear Determinant Invariance**:
when `A` is lower-triangular (`i < j → A i j = 0`), `(A * gram H₁_coh * Aᵀ).det` equals
`(∏ i, A i i)^2 * (gram H₁_coh).det`, completely independent of all off-diagonal shears. -/
theorem gram_lowerTriangular_shear_det {m r : ℕ}
    (H₁_coh : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin r) (Fin r) ℝ)
    (hA : ∀ i j : Fin r, i < j → A i j = 0) :
    (A * gram H₁_coh * Aᵀ).det = (∏ i : Fin r, A i i) ^ 2 * (gram H₁_coh).det :=
  det_lowerTriangular_congruence A (gram H₁_coh) hA

/-- **Dispersion Ratio Contraction under Relative Loewner Elevation**:
whenever `G₁.PosDef`, `G₂.IsHermitian`, `RelLower G₁ G₂ ρ` (`0 < ρ`), and `e₂ ≤ β * e₁`
(`0 ≤ β`, `0 ≤ e₁`), the normalized dispersion-to-volume ratio contracts by `β / ρ ^ r`. -/
theorem dispersion_ratio_contraction {r : ℕ}
    {G₁ G₂ : Matrix (Fin r) (Fin r) ℝ} {e₁ e₂ ρ β : ℝ}
    (hG₁ : G₁.PosDef) (hG₂ : G₂.IsHermitian)
    (hρ : 0 < ρ) (hrel : RelLower G₁ G₂ ρ)
    (hβ : 0 ≤ β) (he₁ : 0 ≤ e₁) (he : e₂ ≤ β * e₁) :
    e₂ / G₂.det ≤ (β / ρ ^ r) * (e₁ / G₁.det) := by
  have hdet : ρ ^ r * G₁.det ≤ G₂.det := relLower_det_transfer hG₁ hG₂ hρ.le hrel
  have hd₁ : 0 < G₁.det := (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero hG₁)
  have hρd₁ : 0 < ρ ^ r * G₁.det := mul_pos (pow_pos hρ r) hd₁
  have hd₂ : 0 < G₂.det := lt_of_lt_of_le hρd₁ hdet
  have hβe₁ : 0 ≤ β * e₁ := mul_nonneg hβ he₁
  calc e₂ / G₂.det
      ≤ (β * e₁) / G₂.det := div_le_div_of_nonneg_right he hd₂.le
    _ ≤ (β * e₁) / (ρ ^ r * G₁.det) := div_le_div_of_nonneg_left hβe₁ hρd₁ hdet
    _ = (β / ρ ^ r) * (e₁ / G₁.det) := by ring

/-- **Combined Gram Ratchet Step & Dispersion Ratio Contraction**:
combines `gram_ratchet_step` and `dispersion_ratio_contraction` in one step. -/
theorem gram_ratchet_step_contraction {m₁ m₂ r : ℕ}
    (H₁_coh : Matrix (Fin m₁) (Fin r) ℝ) (H₂ : Matrix (Fin m₂) (Fin r) ℝ)
    (A E : Matrix (Fin r) (Fin r) ℝ) (α ε e₁ e₂ β : ℝ)
    (hH₁ : (gram H₁_coh).PosDef)
    (hgram : gram H₂ = A * gram H₁_coh * Aᵀ + E)
    (hcong : RelLower (gram H₁_coh) (A * gram H₁_coh * Aᵀ) (1 + α))
    (hleak : ∀ u : Fin r → ℝ, |quadForm E u| ≤ ε * quadForm (gram H₁_coh) u)
    (hρ : 0 < 1 + α - ε)
    (hβ : 0 ≤ β) (he₁ : 0 ≤ e₁) (he : e₂ ≤ β * e₁) :
    e₂ / (gram H₂).det ≤ (β / (1 + α - ε) ^ r) * (e₁ / (gram H₁_coh).det) := by
  have hstep := gram_ratchet_step H₁_coh H₂ A E α ε hH₁ hgram hcong hleak hρ
  exact dispersion_ratio_contraction hH₁ (gram_isHermitian H₂) hρ hstep.1 hβ he₁ he

/-! ## Section 3 — Primal–Dual State & Heterogeneous-Width Semigroupoid Morphism -/

/-- **Primal–Dual Split State** at width `m` and coherent signal rank `r`:
carries coherent frame `H_coh`, dispersion residual `H_perp`, dual sensitivity frame `V`,
and certified dispersion energy envelope `norm_perp` with `coh_posDef`, `dual_annihilates`,
`perp_frob_le`, and `norm_perp_nonneg`. -/
structure RatchetState (m r : ℕ) where
  H_coh : Matrix (Fin m) (Fin r) ℝ
  H_perp : Matrix (Fin m) (Fin r) ℝ
  V : Matrix (Fin m) (Fin r) ℝ
  norm_perp : ℝ
  coh_posDef : (gram H_coh).PosDef
  dual_annihilates : pairing V H_perp = 0
  perp_frob_le : frobSq H_perp ≤ norm_perp
  norm_perp_nonneg : 0 ≤ norm_perp

namespace RatchetState

/-- Total primal frame `H = H_coh + H_perp`. -/
def H {m r : ℕ} (S : RatchetState m r) : Matrix (Fin m) (Fin r) ℝ :=
  S.H_coh + S.H_perp

/-- Coherent Gram determinant positivity `0 < det(H_cohᵀ H_coh)`. -/
theorem det_coh_pos {m r : ℕ} (S : RatchetState m r) : 0 < (gram S.H_coh).det :=
  (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero S.coh_posDef)

/-- Certified upper envelope on dispersion Frobenius energy `frobSq H_perp ≤ norm_perp`. -/
theorem frobSq_perp_le {m r : ℕ} (S : RatchetState m r) : frobSq S.H_perp ≤ S.norm_perp :=
  S.perp_frob_le

/-- Exact primal–dual pairing invariance `Vᵀ (H_coh + H_perp) = Vᵀ H_coh`. -/
theorem pairing_H_eq_coh {m r : ℕ} (S : RatchetState m r) :
    pairing S.V (S.H_coh + S.H_perp) = pairing S.V S.H_coh := by
  rw [pairing_add_right, S.dual_annihilates, add_zero]

/-- Non-negativity of the normalized dispersion-to-volume ratio `norm_perp / det(G_coh)`. -/
theorem ratio_nonneg {m r : ℕ} (S : RatchetState m r) :
    0 ≤ S.norm_perp / (gram S.H_coh).det :=
  div_nonneg S.norm_perp_nonneg (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero S.coh_posDef).le

/-- Certified Frobenius dispersion ratio is bounded by the scalar envelope ratio. -/
theorem frobSq_perp_ratio_le {m r : ℕ} (S : RatchetState m r) :
    frobSq S.H_perp / (gram S.H_coh).det ≤ S.norm_perp / (gram S.H_coh).det :=
  div_le_div_of_nonneg_right S.perp_frob_le (Paper.Library.Common.SchurLDLTAlgebra.posDef_det_gt_zero S.coh_posDef).le

/-- Construct a downstream state `S₂ : RatchetState m₂ r` from a Gram ratchet step off `S₁`,
automatically transferring `PosDef` via `gram_ratchet_step`. -/
def ofGramStep {m₁ m₂ r : ℕ} (S₁ : RatchetState m₁ r)
    (H₂_coh H₂_perp V₂ : Matrix (Fin m₂) (Fin r) ℝ) (norm_perp₂ : ℝ)
    (A E : Matrix (Fin r) (Fin r) ℝ) (α ε : ℝ)
    (hgram : gram H₂_coh = A * gram S₁.H_coh * Aᵀ + E)
    (hcong : RelLower (gram S₁.H_coh) (A * gram S₁.H_coh * Aᵀ) (1 + α))
    (hleak : ∀ u : Fin r → ℝ, |quadForm E u| ≤ ε * quadForm (gram S₁.H_coh) u)
    (hρ : 0 < 1 + α - ε)
    (hdual₂ : pairing V₂ H₂_perp = 0)
    (hfrob₂ : frobSq H₂_perp ≤ norm_perp₂)
    (hnonneg₂ : 0 ≤ norm_perp₂) : RatchetState m₂ r where
  H_coh := H₂_coh
  H_perp := H₂_perp
  V := V₂
  norm_perp := norm_perp₂
  coh_posDef :=
    (gram_ratchet_step S₁.H_coh H₂_coh A E α ε S₁.coh_posDef hgram hcong hleak hρ).2.1
  dual_annihilates := hdual₂
  perp_frob_le := hfrob₂
  norm_perp_nonneg := hnonneg₂

end RatchetState

section
set_option linter.dupNamespace false

/-- **Heterogeneous-Width Ratchet Flow Cocycle Morphism** `S₁ → S₂` with coherent relative
Loewner gain `ρ > 0`, dispersion contraction factor `β ≥ 0`, and adjoint carrier `W_0`. -/
structure RatchetFlowCocycle {m₁ m₂ r : ℕ}
    (S₁ : RatchetState m₁ r) (S₂ : RatchetState m₂ r) (ρ β : ℝ) where
  W_0 : Matrix (Fin m₂) (Fin m₁) ℝ
  dual_pullback : S₁.V = W_0ᵀ * S₂.V
  rho_pos : 0 < ρ
  beta_nonneg : 0 ≤ β
  coh_relLower : RelLower (gram S₁.H_coh) (gram S₂.H_coh) ρ
  perp_contraction : S₂.norm_perp ≤ β * S₁.norm_perp

namespace RatchetFlowCocycle

/-- Identity morphism on a `RatchetState m r` (`W_0 = 1`, `ρ = 1`, `β = 1`). -/
def id {m r : ℕ} (S : RatchetState m r) : RatchetFlowCocycle S S 1 1 where
  W_0 := 1
  dual_pullback := by simp [Matrix.transpose_one, Matrix.one_mul]
  rho_pos := zero_lt_one
  beta_nonneg := zero_le_one
  coh_relLower := relLower_refl (gram S.H_coh)
  perp_contraction := by rw [one_mul]

/-- Semigroupoid composition `(S₁ → S₂) ≫ (S₂ → S₃)` with carrier `W₂₃ * W₁₂` and gains
`(ρ₁ * ρ₂, β₁ * β₂)`. -/
def comp {m₁ m₂ m₃ r : ℕ}
    {S₁ : RatchetState m₁ r} {S₂ : RatchetState m₂ r} {S₃ : RatchetState m₃ r}
    {ρ₁ β₁ ρ₂ β₂ : ℝ}
    (F₁₂ : RatchetFlowCocycle S₁ S₂ ρ₁ β₁)
    (F₂₃ : RatchetFlowCocycle S₂ S₃ ρ₂ β₂) :
    RatchetFlowCocycle S₁ S₃ (ρ₁ * ρ₂) (β₁ * β₂) where
  W_0 := F₂₃.W_0 * F₁₂.W_0
  dual_pullback := by
    calc S₁.V = F₁₂.W_0ᵀ * S₂.V := F₁₂.dual_pullback
      _ = F₁₂.W_0ᵀ * (F₂₃.W_0ᵀ * S₃.V) := by rw [F₂₃.dual_pullback]
      _ = (F₁₂.W_0ᵀ * F₂₃.W_0ᵀ) * S₃.V := by rw [Matrix.mul_assoc]
      _ = (F₂₃.W_0 * F₁₂.W_0)ᵀ * S₃.V := by rw [Matrix.transpose_mul]
  rho_pos := mul_pos F₁₂.rho_pos F₂₃.rho_pos
  beta_nonneg := mul_nonneg F₁₂.beta_nonneg F₂₃.beta_nonneg
  coh_relLower := relLower_trans F₁₂.coh_relLower F₂₃.coh_relLower F₂₃.rho_pos.le
  perp_contraction := by
    calc S₃.norm_perp
        ≤ β₂ * S₂.norm_perp := F₂₃.perp_contraction
      _ ≤ β₂ * (β₁ * S₁.norm_perp) :=
          mul_le_mul_of_nonneg_left F₁₂.perp_contraction F₂₃.beta_nonneg
      _ = (β₁ * β₂) * S₁.norm_perp := by ring

/-- Reparameterize `(ρ, β)` along provably equal scalar gains. -/
def reparam {m₁ m₂ r : ℕ} {S₁ : RatchetState m₁ r} {S₂ : RatchetState m₂ r}
    {ρ₁ β₁ ρ₂ β₂ : ℝ} (hρ : ρ₁ = ρ₂) (hβ : β₁ = β₂)
    (F : RatchetFlowCocycle S₁ S₂ ρ₁ β₁) : RatchetFlowCocycle S₁ S₂ ρ₂ β₂ where
  W_0 := F.W_0
  dual_pullback := F.dual_pullback
  rho_pos := hρ ▸ F.rho_pos
  beta_nonneg := hβ ▸ F.beta_nonneg
  coh_relLower := hρ ▸ F.coh_relLower
  perp_contraction := hβ ▸ F.perp_contraction

/-- Construct both the next state `S₂ = RatchetState.ofGramStep ...` (with `PosDef` transferred
automatically) and the morphism `S₁ → S₂` with gains `(1 + α - ε, β)` from a Gram ratchet step. -/
def ofGramStep {m₁ m₂ r : ℕ} (S₁ : RatchetState m₁ r)
    (H₂_coh H₂_perp V₂ : Matrix (Fin m₂) (Fin r) ℝ) (norm_perp₂ : ℝ)
    (W_0 : Matrix (Fin m₂) (Fin m₁) ℝ)
    (A E : Matrix (Fin r) (Fin r) ℝ) (α ε β : ℝ)
    (hV : S₁.V = W_0ᵀ * V₂)
    (hgram : gram H₂_coh = A * gram S₁.H_coh * Aᵀ + E)
    (hcong : RelLower (gram S₁.H_coh) (A * gram S₁.H_coh * Aᵀ) (1 + α))
    (hleak : ∀ u : Fin r → ℝ, |quadForm E u| ≤ ε * quadForm (gram S₁.H_coh) u)
    (hρ : 0 < 1 + α - ε) (hβ : 0 ≤ β)
    (hdual₂ : pairing V₂ H₂_perp = 0)
    (hfrob₂ : frobSq H₂_perp ≤ norm_perp₂)
    (hnonneg₂ : 0 ≤ norm_perp₂)
    (hperp : norm_perp₂ ≤ β * S₁.norm_perp) :
    RatchetFlowCocycle S₁
      (RatchetState.ofGramStep S₁ H₂_coh H₂_perp V₂ norm_perp₂ A E α ε
        hgram hcong hleak hρ hdual₂ hfrob₂ hnonneg₂)
      (1 + α - ε) β where
  W_0 := W_0
  dual_pullback := hV
  rho_pos := hρ
  beta_nonneg := hβ
  coh_relLower :=
    (gram_ratchet_step S₁.H_coh H₂_coh A E α ε S₁.coh_posDef hgram hcong hleak hρ).1
  perp_contraction := hperp

/-- Construct a morphism `S₁ → S₂` to an existing `S₂ : RatchetState m₂ r` from a Gram step. -/
def ofGramStepTo {m₁ m₂ r : ℕ} (S₁ : RatchetState m₁ r) (S₂ : RatchetState m₂ r)
    (W_0 : Matrix (Fin m₂) (Fin m₁) ℝ)
    (A E : Matrix (Fin r) (Fin r) ℝ) (α ε β : ℝ)
    (hV : S₁.V = W_0ᵀ * S₂.V)
    (hgram : gram S₂.H_coh = A * gram S₁.H_coh * Aᵀ + E)
    (hcong : RelLower (gram S₁.H_coh) (A * gram S₁.H_coh * Aᵀ) (1 + α))
    (hleak : ∀ u : Fin r → ℝ, |quadForm E u| ≤ ε * quadForm (gram S₁.H_coh) u)
    (hρ : 0 < 1 + α - ε) (hβ : 0 ≤ β)
    (hperp : S₂.norm_perp ≤ β * S₁.norm_perp) :
    RatchetFlowCocycle S₁ S₂ (1 + α - ε) β where
  W_0 := W_0
  dual_pullback := hV
  rho_pos := hρ
  beta_nonneg := hβ
  coh_relLower :=
    (gram_ratchet_step S₁.H_coh S₂.H_coh A E α ε S₁.coh_posDef hgram hcong hleak hρ).1
  perp_contraction := hperp

/-- Carrier annihilation across any morphism `F : RatchetFlowCocycle S₁ S₂ ρ β`. -/
theorem carrier_annihilates {m₁ m₂ r : ℕ}
    {S₁ : RatchetState m₁ r} {S₂ : RatchetState m₂ r} {ρ β : ℝ}
    (F : RatchetFlowCocycle S₁ S₂ ρ β) :
    pairing S₂.V (F.W_0 * S₁.H_perp) = 0 :=
  adjoint_carrier_annihilation S₁.V S₂.V F.W_0 S₁.H_perp F.dual_pullback S₁.dual_annihilates

/-- Carrier + coherent shear annihilation across any morphism `F : RatchetFlowCocycle S₁ S₂ ρ β`. -/
theorem carrier_shear_annihilates {m₁ m₂ r k : ℕ}
    {S₁ : RatchetState m₁ r} {S₂ : RatchetState m₂ r} {ρ β : ℝ}
    (F : RatchetFlowCocycle S₁ S₂ ρ β)
    (U_coh : Matrix (Fin m₂) (Fin k) ℝ) (Q : Matrix (Fin m₁) (Fin k) ℝ)
    (hQ : ∀ j : Fin r, Qᵀ *ᵥ (fun i => S₁.H_perp i j) = 0) :
    pairing S₂.V ((F.W_0 + U_coh * Qᵀ) * S₁.H_perp) = 0 := by
  have hadj := F.carrier_annihilates
  have hshear := (coherent_shear_annihilation U_coh Q S₁.H_perp hQ).2
  rw [Matrix.add_mul, pairing_add_right, hadj, hshear]
  simp [pairing]

/-- Full primal–dual pairing invariance across `W_0 + U_coh * Qᵀ` on `S₁.H_coh + S₁.H_perp`. -/
theorem carrier_pairing_invariant {m₁ m₂ r k : ℕ}
    {S₁ : RatchetState m₁ r} {S₂ : RatchetState m₂ r} {ρ β : ℝ}
    (F : RatchetFlowCocycle S₁ S₂ ρ β)
    (U_coh : Matrix (Fin m₂) (Fin k) ℝ) (Q : Matrix (Fin m₁) (Fin k) ℝ)
    (hQ : ∀ j : Fin r, Qᵀ *ᵥ (fun i => S₁.H_perp i j) = 0) :
    pairing S₂.V ((F.W_0 + U_coh * Qᵀ) * (S₁.H_coh + S₁.H_perp)) =
      pairing S₂.V ((F.W_0 + U_coh * Qᵀ) * S₁.H_coh) :=
  carrier_plus_shear_pairing_invariance
    S₁.V S₂.V F.W_0 U_coh Q S₁.H_coh S₁.H_perp F.dual_pullback S₁.dual_annihilates hQ

/-- Coherent Gram determinant growth across `F : RatchetFlowCocycle S₁ S₂ ρ β`. -/
theorem det_coh_growth {m₁ m₂ r : ℕ}
    {S₁ : RatchetState m₁ r} {S₂ : RatchetState m₂ r} {ρ β : ℝ}
    (F : RatchetFlowCocycle S₁ S₂ ρ β) :
    ρ ^ r * (gram S₁.H_coh).det ≤ (gram S₂.H_coh).det :=
  relLower_det_transfer S₁.coh_posDef (gram_isHermitian S₂.H_coh) F.rho_pos.le F.coh_relLower

/-- Coherent Gram log-determinant growth across `F : RatchetFlowCocycle S₁ S₂ ρ β`. -/
theorem log_det_coh_growth {m₁ m₂ r : ℕ}
    {S₁ : RatchetState m₁ r} {S₂ : RatchetState m₂ r} {ρ β : ℝ}
    (F : RatchetFlowCocycle S₁ S₂ ρ β) :
    (r : ℝ) * Real.log ρ ≤ Real.log (gram S₂.H_coh).det - Real.log (gram S₁.H_coh).det :=
  relLower_log_det_transfer S₁.coh_posDef (gram_isHermitian S₂.H_coh) F.rho_pos F.coh_relLower

/-- Dispersion envelope-to-volume ratio contraction across `F : RatchetFlowCocycle S₁ S₂ ρ β`. -/
theorem dispersion_contraction {m₁ m₂ r : ℕ}
    {S₁ : RatchetState m₁ r} {S₂ : RatchetState m₂ r} {ρ β : ℝ}
    (F : RatchetFlowCocycle S₁ S₂ ρ β) :
    S₂.norm_perp / (gram S₂.H_coh).det ≤
      (β / ρ ^ r) * (S₁.norm_perp / (gram S₁.H_coh).det) :=
  dispersion_ratio_contraction S₁.coh_posDef (gram_isHermitian S₂.H_coh)
    F.rho_pos F.coh_relLower F.beta_nonneg S₁.norm_perp_nonneg F.perp_contraction

/-- Certified Frobenius dispersion-to-volume ratio contraction across `F`:
`frobSq S₂.H_perp / det(G₂) ≤ (β / ρ^r) * (S₁.norm_perp / det(G₁))`. -/
theorem frobSq_perp_ratio_contraction {m₁ m₂ r : ℕ}
    {S₁ : RatchetState m₁ r} {S₂ : RatchetState m₂ r} {ρ β : ℝ}
    (F : RatchetFlowCocycle S₁ S₂ ρ β) :
    frobSq S₂.H_perp / (gram S₂.H_coh).det ≤
      (β / ρ ^ r) * (S₁.norm_perp / (gram S₁.H_coh).det) :=
  calc frobSq S₂.H_perp / (gram S₂.H_coh).det
      ≤ S₂.norm_perp / (gram S₂.H_coh).det := S₂.frobSq_perp_ratio_le
    _ ≤ (β / ρ ^ r) * (S₁.norm_perp / (gram S₁.H_coh).det) := F.dispersion_contraction

/-- Two-step composition closure bundling coherent determinant growth, dispersion ratio
contraction, Frobenius dispersion ratio contraction, and carrier annihilation. -/
theorem comp_closure {m₁ m₂ m₃ r : ℕ}
    {S₁ : RatchetState m₁ r} {S₂ : RatchetState m₂ r} {S₃ : RatchetState m₃ r}
    {ρ₁ β₁ ρ₂ β₂ : ℝ}
    (F₁₂ : RatchetFlowCocycle S₁ S₂ ρ₁ β₁)
    (F₂₃ : RatchetFlowCocycle S₂ S₃ ρ₂ β₂) :
    (ρ₁ * ρ₂) ^ r * (gram S₁.H_coh).det ≤ (gram S₃.H_coh).det ∧
    S₃.norm_perp / (gram S₃.H_coh).det ≤
      ((β₁ * β₂) / (ρ₁ * ρ₂) ^ r) * (S₁.norm_perp / (gram S₁.H_coh).det) ∧
    frobSq S₃.H_perp / (gram S₃.H_coh).det ≤
      ((β₁ * β₂) / (ρ₁ * ρ₂) ^ r) * (S₁.norm_perp / (gram S₁.H_coh).det) ∧
    pairing S₃.V ((F₂₃.W_0 * F₁₂.W_0) * S₁.H_perp) = 0 :=
  let F₁₃ := F₁₂.comp F₂₃
  ⟨F₁₃.det_coh_growth, F₁₃.dispersion_contraction, F₁₃.frobSq_perp_ratio_contraction,
    F₁₃.carrier_annihilates⟩

/-- Composed morphism across any finite heterogeneous-width chain `S 0 → S 1 → ... → S N`. -/
def chainCocycle {r : ℕ} {m : ℕ → ℕ}
    (S : ∀ k, RatchetState (m k) r) (ρ β : ℕ → ℝ) :
    (N : ℕ) → (∀ k, k < N → RatchetFlowCocycle (S k) (S (k + 1)) (ρ k) (β k)) →
      RatchetFlowCocycle (S 0) (S N) (∏ k ∈ Finset.range N, ρ k) (∏ k ∈ Finset.range N, β k)
  | 0, _ =>
      reparam (Finset.prod_range_zero ρ).symm (Finset.prod_range_zero β).symm (id (S 0))
  | N + 1, F =>
      let F_prev := chainCocycle S ρ β N (fun k hk => F k (Nat.lt_succ_of_lt hk))
      let F_last := F N (Nat.lt_succ_self N)
      reparam (Finset.prod_range_succ ρ N).symm (Finset.prod_range_succ β N).symm
        (F_prev.comp F_last)

/-- **Finite-Chain Compositional Ratchet Closure** across heterogeneous widths `m 0, ..., m N`:
coherent Gram determinant grows by `(∏ ρ_k)^r` while both scalar and Frobenius dispersion-to-volume
ratios contract by `∏ (β_k / ρ_k^r)` (Mean Elevation whenever `β_k < ρ_k^r`). -/
theorem chain_closure {r : ℕ} {m : ℕ → ℕ}
    (S : ∀ k, RatchetState (m k) r) (ρ β : ℕ → ℝ) (N : ℕ)
    (F : ∀ k, k < N → RatchetFlowCocycle (S k) (S (k + 1)) (ρ k) (β k)) :
    (∏ k ∈ Finset.range N, ρ k) ^ r * (gram (S 0).H_coh).det ≤ (gram (S N).H_coh).det ∧
    (S N).norm_perp / (gram (S N).H_coh).det ≤
      (∏ k ∈ Finset.range N, β k / ρ k ^ r) * ((S 0).norm_perp / (gram (S 0).H_coh).det) ∧
    frobSq (S N).H_perp / (gram (S N).H_coh).det ≤
      (∏ k ∈ Finset.range N, β k / ρ k ^ r) * ((S 0).norm_perp / (gram (S 0).H_coh).det) := by
  let Fc := chainCocycle S ρ β N F
  have hprod : (∏ k ∈ Finset.range N, β k) / (∏ k ∈ Finset.range N, ρ k) ^ r =
      ∏ k ∈ Finset.range N, β k / ρ k ^ r := by
    rw [← Finset.prod_pow, Finset.prod_div_distrib]
  have hdisp := Fc.dispersion_contraction
  have hfrob := Fc.frobSq_perp_ratio_contraction
  rw [hprod] at hdisp hfrob
  exact ⟨Fc.det_coh_growth, hdisp, hfrob⟩

end RatchetFlowCocycle
end

/-! ## Section 4 — Concrete Non-Trivial Witnesses (`m₁ = 2`, `m₂ = 1`, `r = 1`) -/

/-- Non-trivial width-`2`, rank-`1` witness state with orthogonal residual `H_perp = (0, 1)ᵀ`. -/
def witnessState1 : RatchetState 2 1 where
  H_coh := Matrix.of fun i _ => if i = (0 : Fin 2) then (1 : ℝ) else 0
  H_perp := Matrix.of fun i _ => if i = (0 : Fin 2) then (0 : ℝ) else 1
  V := Matrix.of fun i _ => if i = (0 : Fin 2) then (1 : ℝ) else 0
  norm_perp := 1
  coh_posDef := posDef_of_quad_pos (gram_isHermitian _) fun u hu => by
    have hu0 : u 0 ≠ 0 := fun h0 => hu (funext fun i => by fin_cases i; exact h0)
    have hq : u ⬝ᵥ (gram (Matrix.of fun i (_ : Fin 1) => if i = (0 : Fin 2) then (1 : ℝ) else 0) *ᵥ u) =
        u 0 * u 0 := by
      unfold gram
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hq]; exact mul_self_pos.mpr hu0
  dual_annihilates := by
    ext i j; fin_cases i; fin_cases j
    unfold pairing
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  perp_frob_le := by simp [frobSq, Fin.sum_univ_two]
  norm_perp_nonneg := zero_le_one

/-- Non-trivial width-`1`, rank-`1` witness state with elevated coherent frame `H_coh = [[2]]`. -/
def witnessState2 : RatchetState 1 1 where
  H_coh := Matrix.of fun _ _ => (2 : ℝ)
  H_perp := 0
  V := Matrix.of fun _ _ => (1 : ℝ)
  norm_perp := 1 / 2
  coh_posDef := posDef_of_quad_pos (gram_isHermitian _) fun u hu => by
    have hu0 : u 0 ≠ 0 := fun h0 => hu (funext fun i => by fin_cases i; exact h0)
    have hq : u ⬝ᵥ (gram (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (2 : ℝ)) *ᵥ u) =
        4 * (u 0 * u 0) := by
      unfold gram
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      ring
    rw [hq]; exact mul_pos (by norm_num) (mul_self_pos.mpr hu0)
  dual_annihilates := by unfold pairing; simp
  perp_frob_le := by unfold frobSq; simp
  norm_perp_nonneg := by norm_num

/-- Non-trivial heterogeneous-width morphism `witnessState1 → witnessState2` (`ρ = 4`, `β = 1/2`). -/
def witnessCocycle : RatchetFlowCocycle witnessState1 witnessState2 4 (1 / 2) where
  W_0 := Matrix.of fun _ j => if j = (0 : Fin 2) then (1 : ℝ) else 0
  dual_pullback := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessState1, witnessState2, Matrix.mul_apply, Matrix.transpose_apply]
  rho_pos := by norm_num
  beta_nonneg := by norm_num
  coh_relLower := fun u => by
    unfold quadForm gram
    simp [witnessState1, witnessState2, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact le_of_eq (by ring)
  perp_contraction := by dsimp [witnessState1, witnessState2]; norm_num

/-- Concrete contraction & determinant elevation test on `witnessCocycle` (`1/8 ≤ 1/8`, `4 ≤ 4`). -/
theorem witness_chain_test :
    (4 : ℝ) * (gram witnessState1.H_coh).det ≤ (gram witnessState2.H_coh).det ∧
    witnessState2.norm_perp / (gram witnessState2.H_coh).det ≤
      (1 / 8 : ℝ) * (witnessState1.norm_perp / (gram witnessState1.H_coh).det) ∧
    frobSq witnessState2.H_perp / (gram witnessState2.H_coh).det ≤
      (1 / 8 : ℝ) * (witnessState1.norm_perp / (gram witnessState1.H_coh).det) := by
  have hd := witnessCocycle.det_coh_growth
  have he := witnessCocycle.dispersion_contraction
  have hf := witnessCocycle.frobSq_perp_ratio_contraction
  have hc : (1 / 2 : ℝ) / (4 : ℝ) ^ 1 = 1 / 8 := by norm_num
  rw [pow_one] at hd; rw [hc] at he hf
  exact ⟨hd, he, hf⟩

end
end
end Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle
