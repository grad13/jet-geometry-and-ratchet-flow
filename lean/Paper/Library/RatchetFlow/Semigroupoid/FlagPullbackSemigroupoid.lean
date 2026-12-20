module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle
public import Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric
public import Paper.Library.RatchetFlow.Semigroupoid.RatchetMetricContraction
public import Mathlib.Tactic

/-!
# Paper.Library.RatchetFlow.Semigroupoid.FlagPullbackSemigroupoid — Multi-Stage Flag-Pullback & Sequential Schur Semigroupoid

Eliminates the single-stage un-sheared composition bottleneck with zero probabilistic independence,
zero Leave-One-Out surrogates, and zero Grönwall exponentials (0 `sorry`, 0 `admit`, standard 3
axioms only):
1. **Section 1 — Multi-Stage Flag-Pullback Subspace & Exact Sheared Cross-Term Annihilation**:
   `layerProd`, `shearedLayer`, `FlagPullbackCondition`, `flag_pullback_multi_stage_sheared_annihilation`,
   `ratchetChain_flag_pullback_sheared_invariant`, and `two_stage_nonflag_leak_counterexample`.
2. **Section 2 — Sequential Schur-Quotient Semigroupoid Order & Borel-Shear Invariance**:
   `SeqSchurLower`, `SeqSchurMorphism`, `borel_shear_breaks_loewner_but_preserves_schur`,
   `seqSchur_chain_closure`, and `borel_scaling_chain_closure`.
3. **Section 3 — Concrete Non-Trivial Witnesses**:
   `witnessMetric`, `witnessSeqSchurMorphism`, and `witness_seqSchur_chain_test`.
-/

namespace Paper.Library.RatchetFlow.Semigroupoid.FlagPullbackSemigroupoid

open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle
open Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle
open Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Multi-Stage Flag-Pullback Subspace & Exact Sheared Annihilation -/

/-- Multi-stage heterogeneous-width matrix product `A (L - 1) * ⋯ * A 0`. -/
def layerProd {m : ℕ → ℕ}
    (A : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ) :
    (L : ℕ) → Matrix (Fin (m L)) (Fin (m 0)) ℝ
  | 0 => (1 : Matrix (Fin (m 0)) (Fin (m 0)) ℝ)
  | L + 1 => A L * layerProd A L

/-- Sheared affine layer `W_ℓ = W_0 ℓ + U_ℓ * Q_ℓᵀ` at depth `ℓ`. -/
def shearedLayer {m k : ℕ → ℕ}
    (W_0 : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (U : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (k ℓ)) ℝ)
    (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin (k ℓ)) ℝ)
    (ℓ : ℕ) : Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ :=
  W_0 ℓ + U ℓ * (Q ℓ)ᵀ

/-- **Flag-Pullback Dual Annihilation Condition** on residual `H₀_perp` across depth `L`:
terminal pullback `V_Lᵀ * (W_{0,L-1}⋯W_{0,0}) * H₀_perp = 0` AND intermediate pullback
`(Q_ℓ)ᵀ * (W_{0,ℓ-1}⋯W_{0,0}) * H₀_perp = 0` for every `0 ≤ ℓ < L`. -/
def FlagPullbackCondition {m k : ℕ → ℕ} {r : ℕ} (L : ℕ)
    (W_0 : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin (k ℓ)) ℝ)
    (V_L : Matrix (Fin (m L)) (Fin r) ℝ)
    (H₀_perp : Matrix (Fin (m 0)) (Fin r) ℝ) : Prop :=
  pairing V_L (layerProd W_0 L * H₀_perp) = 0 ∧
  ∀ ℓ : ℕ, ℓ < L → (Q ℓ)ᵀ * (layerProd W_0 ℓ * H₀_perp) = 0

/-- Pullback transpose identity: `Q_ℓᵀ * (W_{0,ℓ-1}⋯W_{0,0} * H₀_perp) = ((W_{0,ℓ-1}⋯W_{0,0})ᵀ Q_ℓ)ᵀ H₀_perp`. -/
lemma flag_pullback_transpose_eq {m k : ℕ → ℕ} {r : ℕ} (ℓ : ℕ)
    (W_0 : ∀ j : ℕ, Matrix (Fin (m (j + 1))) (Fin (m j)) ℝ)
    (Q : ∀ j : ℕ, Matrix (Fin (m j)) (Fin (k j)) ℝ)
    (H₀_perp : Matrix (Fin (m 0)) (Fin r) ℝ) :
    (Q ℓ)ᵀ * (layerProd W_0 ℓ * H₀_perp) = ((layerProd W_0 ℓ)ᵀ * Q ℓ)ᵀ * H₀_perp := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Terminal dual pullback equivalence: `pairing V_L (∏ W_0 * H₀_perp) = pairing ((∏ W_0)ᵀ * V_L) H₀_perp`. -/
lemma terminal_pullback_pairing_eq {m : ℕ → ℕ} {r : ℕ} (L : ℕ)
    (W_0 : ∀ j : ℕ, Matrix (Fin (m (j + 1))) (Fin (m j)) ℝ)
    (V_L : Matrix (Fin (m L)) (Fin r) ℝ)
    (H₀_perp : Matrix (Fin (m 0)) (Fin r) ℝ) :
    pairing V_L (layerProd W_0 L * H₀_perp) = pairing ((layerProd W_0 L)ᵀ * V_L) H₀_perp := by
  unfold pairing
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Inductive core: under intermediate Flag-Pullback orthogonality, the full multi-stage sheared
product agrees identically with the un-sheared carrier product on `H₀_perp`, for ANY `U_ℓ`. -/
theorem flag_pullback_sheared_prod_eq {m k : ℕ → ℕ} {r : ℕ} (L : ℕ)
    (W_0 : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (U : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (k ℓ)) ℝ)
    (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin (k ℓ)) ℝ)
    (H₀_perp : Matrix (Fin (m 0)) (Fin r) ℝ)
    (hFlag : ∀ ℓ : ℕ, ℓ < L → (Q ℓ)ᵀ * (layerProd W_0 ℓ * H₀_perp) = 0) :
    layerProd (shearedLayer W_0 U Q) L * H₀_perp = layerProd W_0 L * H₀_perp := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have ihL := ih fun ℓ hℓ => hFlag ℓ (Nat.lt_succ_of_lt hℓ)
    have hQL := hFlag L (Nat.lt_succ_self L)
    calc layerProd (shearedLayer W_0 U Q) (L + 1) * H₀_perp
        = (W_0 L + U L * (Q L)ᵀ) * (layerProd (shearedLayer W_0 U Q) L * H₀_perp) := by
            rw [layerProd, shearedLayer, Matrix.mul_assoc]
      _ = (W_0 L + U L * (Q L)ᵀ) * (layerProd W_0 L * H₀_perp) := by rw [ihL]
      _ = (W_0 L * layerProd W_0 L) * H₀_perp + U L * ((Q L)ᵀ * (layerProd W_0 L * H₀_perp)) := by
            rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = layerProd W_0 (L + 1) * H₀_perp := by
            rw [hQL, Matrix.mul_zero, add_zero]; rfl

/-- **Multi-Stage Flag-Pullback Exact Sheared Cross-Term Annihilation**:
Under `FlagPullbackCondition`, for ANY depth `L`, heterogeneous widths `m`, and coherent shears `U_ℓ`:
sheared and carrier products agree identically on `H₀_perp`, every cross-term vanishes identically,
`V_Lᵀ * (∏ (W_0 ℓ + U_ℓ Q_ℓᵀ)) * H₀_perp = 0`, and primal–dual pairing ignores `H₀_perp`. -/
theorem flag_pullback_multi_stage_sheared_annihilation {m k : ℕ → ℕ} {r : ℕ} (L : ℕ)
    (W_0 : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (U : ∀ ℓ : ℕ, Matrix (Fin (m (ℓ + 1))) (Fin (k ℓ)) ℝ)
    (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin (k ℓ)) ℝ)
    (V_L : Matrix (Fin (m L)) (Fin r) ℝ)
    (H₀_perp : Matrix (Fin (m 0)) (Fin r) ℝ)
    (hCond : FlagPullbackCondition L W_0 Q V_L H₀_perp) :
    layerProd (shearedLayer W_0 U Q) L * H₀_perp = layerProd W_0 L * H₀_perp ∧
    (∀ ℓ : ℕ, ℓ < L → ∀ V_next : Matrix (Fin (m (ℓ + 1))) (Fin r) ℝ,
      (V_nextᵀ * U ℓ) * ((Q ℓ)ᵀ * (layerProd (shearedLayer W_0 U Q) ℓ * H₀_perp)) = 0) ∧
    pairing V_L (layerProd (shearedLayer W_0 U Q) L * H₀_perp) = 0 ∧
    (∀ H₀_coh : Matrix (Fin (m 0)) (Fin r) ℝ,
      pairing V_L (layerProd (shearedLayer W_0 U Q) L * (H₀_coh + H₀_perp)) =
        pairing V_L (layerProd (shearedLayer W_0 U Q) L * H₀_coh)) := by
  have hEq := flag_pullback_sheared_prod_eq L W_0 U Q H₀_perp hCond.2
  have hTerm : pairing V_L (layerProd (shearedLayer W_0 U Q) L * H₀_perp) = 0 := by
    rw [hEq]; exact hCond.1
  refine ⟨hEq, ?_, hTerm, ?_⟩
  · intro ℓ hℓ V_next
    have hEqℓ := flag_pullback_sheared_prod_eq ℓ W_0 U Q H₀_perp
      (fun j hj => hCond.2 j (Nat.lt_trans hj hℓ))
    rw [hEqℓ, hCond.2 ℓ hℓ, Matrix.mul_zero]
  · intro H₀_coh
    rw [Matrix.mul_add, pairing_add_right, hTerm, add_zero]

/-- Any heterogeneous-width `RatchetFlowCocycle` chain satisfies terminal dual pullback. -/
lemma ratchetChain_dual_pullback {m : ℕ → ℕ} {r : ℕ}
    (S : ∀ ℓ, RatchetState (m ℓ) r) (ρ β : ℕ → ℝ)
    (F : ∀ ℓ, RatchetFlowCocycle (S ℓ) (S (ℓ + 1)) (ρ ℓ) (β ℓ)) (L : ℕ) :
    (S 0).V = (layerProd (fun ℓ => (F ℓ).W_0) L)ᵀ * (S L).V := by
  induction L with
  | zero => simp [layerProd, Matrix.transpose_one, Matrix.one_mul]
  | succ L ih =>
    calc (S 0).V = (layerProd (fun ℓ => (F ℓ).W_0) L)ᵀ * (S L).V := ih
      _ = (layerProd (fun ℓ => (F ℓ).W_0) L)ᵀ * ((F L).W_0ᵀ * (S (L + 1)).V) := by
          rw [(F L).dual_pullback]
      _ = (layerProd (fun ℓ => (F ℓ).W_0) (L + 1))ᵀ * (S (L + 1)).V := by
          rw [layerProd, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Multi-stage sheared pairing invariance along any `RatchetFlowCocycle` chain. -/
theorem ratchetChain_flag_pullback_sheared_invariant {m k : ℕ → ℕ} {r : ℕ}
    (S : ∀ ℓ, RatchetState (m ℓ) r) (ρ β : ℕ → ℝ)
    (F : ∀ ℓ, RatchetFlowCocycle (S ℓ) (S (ℓ + 1)) (ρ ℓ) (β ℓ))
    (U : ∀ ℓ, Matrix (Fin (m (ℓ + 1))) (Fin (k ℓ)) ℝ)
    (Q : ∀ ℓ, Matrix (Fin (m ℓ)) (Fin (k ℓ)) ℝ) (L : ℕ)
    (hFlag : ∀ ℓ < L, (Q ℓ)ᵀ * (layerProd (fun j => (F j).W_0) ℓ * (S 0).H_perp) = 0) :
    pairing (S L).V
        (layerProd (shearedLayer (fun j => (F j).W_0) U Q) L * ((S 0).H_coh + (S 0).H_perp)) =
      pairing (S L).V
        (layerProd (shearedLayer (fun j => (F j).W_0) U Q) L * (S 0).H_coh) := by
  have hTerm : pairing (S L).V (layerProd (fun j => (F j).W_0) L * (S 0).H_perp) = 0 := by
    rw [terminal_pullback_pairing_eq, ← ratchetChain_dual_pullback S ρ β F L]
    exact (S 0).dual_annihilates
  exact (flag_pullback_multi_stage_sheared_annihilation L (fun j => (F j).W_0) U Q
    (S L).V (S 0).H_perp ⟨hTerm, hFlag⟩).2.2.2 (S 0).H_coh

/-- **Two-Stage Non-Flag Leak Counterexample (`2 × 2` Necessity Witness)**:
Without `Q₂ᵀ * W₀₁ * H₁_perp = 0`, single-stage orthogonality `Q₁ᵀ * H₁_perp = 0 ∧ V₁ᵀ * H₁_perp = 0`
(even with `Q₂ᵀ * H₁_perp = 0` and carrier annihilation) leaks `(V₃ᵀ * U₂) * (Q₂ᵀ * W₀₁ * H₁_perp) ≠ 0`. -/
theorem two_stage_nonflag_leak_counterexample :
    ∃ (W₀₁ W₀₂ U₁ U₂ Q₁ Q₂ V₃ H₁_perp : Matrix (Fin 2) (Fin 2) ℝ),
      let V₂ := W₀₂ᵀ * V₃
      let V₁ := W₀₁ᵀ * V₂
      Q₁ᵀ * H₁_perp = 0 ∧
      pairing V₁ H₁_perp = 0 ∧
      Q₂ᵀ * H₁_perp = 0 ∧
      pairing V₃ ((W₀₂ * W₀₁) * H₁_perp) = 0 ∧
      Q₂ᵀ * (W₀₁ * H₁_perp) ≠ 0 ∧
      (V₃ᵀ * U₂) * (Q₂ᵀ * (W₀₁ * H₁_perp)) ≠ 0 ∧
      pairing V₃ (((W₀₂ + U₂ * Q₂ᵀ) * (W₀₁ + U₁ * Q₁ᵀ)) * H₁_perp) =
        (V₃ᵀ * U₂) * (Q₂ᵀ * (W₀₁ * H₁_perp)) ∧
      pairing V₃ (((W₀₂ + U₂ * Q₂ᵀ) * (W₀₁ + U₁ * Q₁ᵀ)) * H₁_perp) ≠ 0 := by
  let W₀₁ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
  let W₀₂ : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![0, 1]]
  let U₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let U₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
  let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
  let V₃ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let H₁_perp : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![0, 1]]
  refine ⟨W₀₁, W₀₂, U₁, U₂, Q₁, Q₂, V₃, H₁_perp, ?_⟩
  dsimp only
  have hQ1 : Q₁ᵀ * H₁_perp = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        norm_num [Q₁, H₁_perp]
  have hV1 : pairing (W₀₁ᵀ * (W₀₂ᵀ * V₃)) H₁_perp = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [pairing, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        norm_num [W₀₁, W₀₂, V₃, H₁_perp]
  have hCarr : pairing V₃ ((W₀₂ * W₀₁) * H₁_perp) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [pairing, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        norm_num [W₀₁, W₀₂, V₃, H₁_perp]
  have hQ2_leak : Q₂ᵀ * (W₀₁ * H₁_perp) ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h01
    norm_num [Q₂, W₀₁, H₁_perp] at h01
  have hCross_ne : (V₃ᵀ * U₂) * (Q₂ᵀ * (W₀₁ * H₁_perp)) ≠ 0 := by
    simpa [V₃, U₂] using hQ2_leak
  have hPair_eq :
      pairing V₃ (((W₀₂ + U₂ * Q₂ᵀ) * (W₀₁ + U₁ * Q₁ᵀ)) * H₁_perp) =
        (V₃ᵀ * U₂) * (Q₂ᵀ * (W₀₁ * H₁_perp)) := by
    have hStage1 : (W₀₁ + U₁ * Q₁ᵀ) * H₁_perp = W₀₁ * H₁_perp := by
      rw [Matrix.add_mul, Matrix.mul_assoc, hQ1, Matrix.mul_zero, add_zero]
    rw [Matrix.mul_assoc, hStage1, Matrix.add_mul, pairing_add_right,
      ← Matrix.mul_assoc W₀₂ W₀₁ H₁_perp, hCarr, zero_add]
    unfold pairing; simp only [Matrix.mul_assoc]
  exact ⟨hQ1, hV1, hQ1, hCarr, hQ2_leak, hCross_ne, hPair_eq, hPair_eq ▸ hCross_ne⟩

/-! ## Section 2 — Sequential Schur-Quotient Semigroupoid Order & Borel-Shear Invariance -/

/-- Explicit `2 × 2` symmetric matrix realization of a `Sym2Metric`. -/
def toMatrix (G : Sym2Metric) : Matrix (Fin 2) (Fin 2) ℝ := ![![G.gCC, G.gCF], ![G.gCF, G.gFF]]

/-- Unit lower-triangular Borel shear `B(β) = [[1, 0], [β, 1]]` (`G' = B G Bᵀ`). -/
def borelShear (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![β, 1]]

/-- Dual upper-triangular column shear `M(β) = B(β)ᵀ = [[1, β], [0, 1]]` (`Mᵀ G M = B G Bᵀ`). -/
def borelShearUpper (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![1, β], ![0, 1]]

lemma toMatrix_quadForm (G : Sym2Metric) (u : Fin 2 → ℝ) :
    quadForm (toMatrix G) u = G.quad (u 0) (u 1) := by
  unfold quadForm toMatrix Sym2Metric.quad
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

lemma toMatrix_borel_congruence (G : Sym2Metric) (β : ℝ) :
    toMatrix (G.congruence 1 0 β 1) = borelShear β * toMatrix G * (borelShear β)ᵀ ∧
    toMatrix (G.congruence 1 0 β 1) = (borelShearUpper β)ᵀ * toMatrix G * borelShearUpper β := by
  have h1 : toMatrix (G.congruence 1 0 β 1) = borelShear β * toMatrix G * (borelShear β)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
        simp [toMatrix, borelShear, Sym2Metric.congruence]
        try ring
  have hB : (borelShearUpper β)ᵀ = borelShear β := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.transpose_apply]
        simp [borelShearUpper, borelShear]
  refine ⟨h1, ?_⟩
  rw [h1, ← hB, Matrix.transpose_transpose]

/-- **Sequential Schur-Quotient Order** `G₁ ⪯_Schur(ρ_C, ρ_F) G₂`:
monotonicity of `gCC` (`ρ_C`), `schurFine` (`ρ_F`), and `det` (`ρ_C * ρ_F`). -/
def SeqSchurLower (G₁ G₂ : Sym2Metric) (ρ_C ρ_F : ℝ) : Prop :=
  ρ_C * G₁.gCC ≤ G₂.gCC ∧ ρ_F * G₁.schurFine ≤ G₂.schurFine ∧ (ρ_C * ρ_F) * G₁.det ≤ G₂.det

lemma seqSchurLower_refl (G : Sym2Metric) : SeqSchurLower G G 1 1 := by simp [SeqSchurLower]

lemma seqSchurLower_trans {G₁ G₂ G₃ : Sym2Metric} {ρC₁ ρF₁ ρC₂ ρF₂ : ℝ}
    (h12 : SeqSchurLower G₁ G₂ ρC₁ ρF₁) (h23 : SeqSchurLower G₂ G₃ ρC₂ ρF₂)
    (hC₂ : 0 ≤ ρC₂) (hF₂ : 0 ≤ ρF₂) :
    SeqSchurLower G₁ G₃ (ρC₁ * ρC₂) (ρF₁ * ρF₂) := by
  refine ⟨?_, ?_, ?_⟩
  · calc (ρC₁ * ρC₂) * G₁.gCC = ρC₂ * (ρC₁ * G₁.gCC) := by ring
      _ ≤ ρC₂ * G₂.gCC := mul_le_mul_of_nonneg_left h12.1 hC₂
      _ ≤ G₃.gCC := h23.1
  · calc (ρF₁ * ρF₂) * G₁.schurFine = ρF₂ * (ρF₁ * G₁.schurFine) := by ring
      _ ≤ ρF₂ * G₂.schurFine := mul_le_mul_of_nonneg_left h12.2.1 hF₂
      _ ≤ G₃.schurFine := h23.2.1
  · calc (ρC₁ * ρC₂ * (ρF₁ * ρF₂)) * G₁.det = (ρC₂ * ρF₂) * ((ρC₁ * ρF₁) * G₁.det) := by ring
      _ ≤ (ρC₂ * ρF₂) * G₂.det := mul_le_mul_of_nonneg_left h12.2.2 (mul_nonneg hC₂ hF₂)
      _ ≤ G₃.det := h23.2.2

/-- Exact scaling and Borel-shear invariance of `gCC`, `det`, `schurFine`, and `SeqSchurLower`
under `A = [[a, 0], [β, d]]` (`a ≠ 0`, arbitrary shear `β : ℝ`). -/
theorem borel_scaling_exact_invariants (G : Sym2Metric) (a d β : ℝ) (ha : a ≠ 0) :
    let G' := G.congruence a 0 β d
    G'.gCC = a ^ 2 * G.gCC ∧ G'.det = (a ^ 2 * d ^ 2) * G.det ∧
    G'.schurFine = d ^ 2 * G.schurFine ∧ SeqSchurLower G G' (a ^ 2) (d ^ 2) := by
  dsimp only
  have hgCC : (G.congruence a 0 β d).gCC = a ^ 2 * G.gCC := by unfold Sym2Metric.congruence; ring
  have hdet : (G.congruence a 0 β d).det = (a ^ 2 * d ^ 2) * G.det := by rw [det_congruence]; ring
  have hschur : (G.congruence a 0 β d).schurFine = d ^ 2 * G.schurFine := by
    by_cases hcc : G.gCC = 0
    · have hcc' : (G.congruence a 0 β d).gCC = 0 := by rw [hgCC, hcc, mul_zero]
      simp [Sym2Metric.schurFine, hcc, hcc']
    · unfold Sym2Metric.schurFine; rw [hdet, hgCC]; field_simp [ha, hcc]
  exact ⟨hgCC, hdet, hschur, ⟨le_of_eq hgCC.symm, le_of_eq hschur.symm, le_of_eq hdet.symm⟩⟩

/-- **Sequential Schur-Quotient Semigroupoid Morphism** `G₁ → G₂` with positive gains `(ρ_C, ρ_F)`. -/
structure SeqSchurMorphism (G₁ G₂ : Sym2Metric) (ρ_C ρ_F : ℝ) : Type where
  rhoC_pos : 0 < ρ_C
  rhoF_pos : 0 < ρ_F
  order : SeqSchurLower G₁ G₂ ρ_C ρ_F

namespace SeqSchurMorphism

def id (G : Sym2Metric) : SeqSchurMorphism G G 1 1 where
  rhoC_pos := zero_lt_one
  rhoF_pos := zero_lt_one
  order := seqSchurLower_refl G

def comp {G₁ G₂ G₃ : Sym2Metric} {ρC₁ ρF₁ ρC₂ ρF₂ : ℝ}
    (M₁₂ : SeqSchurMorphism G₁ G₂ ρC₁ ρF₁) (M₂₃ : SeqSchurMorphism G₂ G₃ ρC₂ ρF₂) :
    SeqSchurMorphism G₁ G₃ (ρC₁ * ρC₂) (ρF₁ * ρF₂) where
  rhoC_pos := mul_pos M₁₂.rhoC_pos M₂₃.rhoC_pos
  rhoF_pos := mul_pos M₁₂.rhoF_pos M₂₃.rhoF_pos
  order := seqSchurLower_trans M₁₂.order M₂₃.order M₂₃.rhoC_pos.le M₂₃.rhoF_pos.le

def reparam {G₁ G₂ : Sym2Metric} {ρC₁ ρF₁ ρC₂ ρF₂ : ℝ}
    (hC : ρC₁ = ρC₂) (hF : ρF₁ = ρF₂)
    (M : SeqSchurMorphism G₁ G₂ ρC₁ ρF₁) : SeqSchurMorphism G₁ G₂ ρC₂ ρF₂ where
  rhoC_pos := hC ▸ M.rhoC_pos
  rhoF_pos := hF ▸ M.rhoF_pos
  order := hC ▸ hF ▸ M.order

/-- Any Borel shear + nonzero scaling `A = [[a, 0], [β, d]]` (`a ≠ 0, d ≠ 0`, arbitrary `β`)
yields a `SeqSchurMorphism` with exact gains `(a², d²)`. -/
def ofBorelScaling (G : Sym2Metric) (a d β : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) :
    SeqSchurMorphism G (G.congruence a 0 β d) (a ^ 2) (d ^ 2) where
  rhoC_pos := sq_pos_of_ne_zero ha
  rhoF_pos := sq_pos_of_ne_zero hd
  order := (borel_scaling_exact_invariants G a d β ha).2.2.2

/-- Every standard relative Loewner step (`RelLowerBound`) embeds into `SeqSchurMorphism`. -/
def ofRelLowerBound {G₁ G₂ : Sym2Metric} {ρ : ℝ}
    (hG₁ : G₁.IsPD) (hρ : 0 < ρ) (hrel : RelLowerBound G₁ G₂ ρ) :
    SeqSchurMorphism G₁ G₂ ρ ρ where
  rhoC_pos := hρ
  rhoF_pos := hρ
  order := by
    have h := relLowerBound_implies_det_and_schur hG₁ hρ hrel
    exact ⟨h.2.1, h.2.2.1, by simpa [sq] using h.2.2.2⟩

theorem preserves_isPD {G₁ G₂ : Sym2Metric} {ρ_C ρ_F : ℝ}
    (M : SeqSchurMorphism G₁ G₂ ρ_C ρ_F) (hG₁ : G₁.IsPD) : G₂.IsPD :=
  ⟨lt_of_lt_of_le (mul_pos M.rhoC_pos hG₁.1) M.order.1,
    lt_of_lt_of_le (mul_pos (mul_pos M.rhoC_pos M.rhoF_pos) hG₁.2) M.order.2.2⟩

theorem gCC_growth {G₁ G₂ : Sym2Metric} {ρ_C ρ_F : ℝ}
    (M : SeqSchurMorphism G₁ G₂ ρ_C ρ_F) : ρ_C * G₁.gCC ≤ G₂.gCC := M.order.1

theorem schurFine_growth {G₁ G₂ : Sym2Metric} {ρ_C ρ_F : ℝ}
    (M : SeqSchurMorphism G₁ G₂ ρ_C ρ_F) : ρ_F * G₁.schurFine ≤ G₂.schurFine := M.order.2.1

theorem det_growth {G₁ G₂ : Sym2Metric} {ρ_C ρ_F : ℝ}
    (M : SeqSchurMorphism G₁ G₂ ρ_C ρ_F) : (ρ_C * ρ_F) * G₁.det ≤ G₂.det := M.order.2.2

/-- Arbitrary finite-horizon composition of `SeqSchurMorphism` steps. -/
def chain (G : ℕ → Sym2Metric) (ρ_C ρ_F : ℕ → ℝ) :
    (N : ℕ) → (∀ t < N, SeqSchurMorphism (G t) (G (t + 1)) (ρ_C t) (ρ_F t)) →
      SeqSchurMorphism (G 0) (G N) (∏ t ∈ Finset.range N, ρ_C t) (∏ t ∈ Finset.range N, ρ_F t)
  | 0, _ =>
      reparam (Finset.prod_range_zero ρ_C).symm (Finset.prod_range_zero ρ_F).symm (id (G 0))
  | N + 1, M =>
      reparam (Finset.prod_range_succ ρ_C N).symm (Finset.prod_range_succ ρ_F N).symm
        ((chain G ρ_C ρ_F N (fun t ht => M t (Nat.lt_succ_of_lt ht))).comp (M N (Nat.lt_succ_self N)))

end SeqSchurMorphism

/-- **Transitive Sequential Schur Semigroupoid Closure** across arbitrary finite chains mixing
Borel shears, positive scalings, and relative Loewner steps. -/
theorem seqSchur_chain_closure (G : ℕ → Sym2Metric) (ρ_C ρ_F : ℕ → ℝ) (N : ℕ)
    (hG0 : (G 0).IsPD)
    (M : ∀ t < N, SeqSchurMorphism (G t) (G (t + 1)) (ρ_C t) (ρ_F t)) :
    (G N).IsPD ∧
    (∏ t ∈ Finset.range N, ρ_C t) * (G 0).gCC ≤ (G N).gCC ∧
    (∏ t ∈ Finset.range N, ρ_F t) * (G 0).schurFine ≤ (G N).schurFine ∧
    (∏ t ∈ Finset.range N, ρ_C t * ρ_F t) * (G 0).det ≤ (G N).det := by
  let Mc := SeqSchurMorphism.chain G ρ_C ρ_F N M
  refine ⟨Mc.preserves_isPD hG0, Mc.gCC_growth, Mc.schurFine_growth, ?_⟩
  rw [Finset.prod_mul_distrib]; exact Mc.det_growth

/-- **Exact Closure Across Arbitrary Chains of Borel Shears & Positive Scalings**:
for `G (t + 1) = (G t).congruence (a t) 0 (β t) (d t)` (`a t ≠ 0, d t ≠ 0`, arbitrary `β`),
`det` and `schurFine` compose transitively with zero shear dependence. -/
theorem borel_scaling_chain_closure (G : ℕ → Sym2Metric) (a d β : ℕ → ℝ) (N : ℕ)
    (hG0 : (G 0).IsPD) (ha : ∀ t < N, a t ≠ 0) (hd : ∀ t < N, d t ≠ 0)
    (hstep : ∀ t < N, G (t + 1) = (G t).congruence (a t) 0 (β t) (d t)) :
    (G N).IsPD ∧
    SeqSchurLower (G 0) (G N)
      (∏ t ∈ Finset.range N, a t ^ 2) (∏ t ∈ Finset.range N, d t ^ 2) ∧
    (∏ t ∈ Finset.range N, a t ^ 2) * (G 0).gCC ≤ (G N).gCC ∧
    (∏ t ∈ Finset.range N, d t ^ 2) * (G 0).schurFine ≤ (G N).schurFine ∧
    (∏ t ∈ Finset.range N, a t ^ 2 * d t ^ 2) * (G 0).det ≤ (G N).det := by
  have hM : ∀ t < N, SeqSchurMorphism (G t) (G (t + 1)) (a t ^ 2) (d t ^ 2) := fun t ht => by
    rw [hstep t ht]
    exact SeqSchurMorphism.ofBorelScaling (G t) (a t) (d t) (β t) (ha t ht) (hd t ht)
  let Mc := SeqSchurMorphism.chain G (fun t => a t ^ 2) (fun t => d t ^ 2) N hM
  have hcl := seqSchur_chain_closure G (fun t => a t ^ 2) (fun t => d t ^ 2) N hG0 hM
  exact ⟨hcl.1, Mc.order, hcl.2.1, hcl.2.2.1, hcl.2.2.2⟩

/-- **Borel Shear Breaks Standard Loewner Order Yet Preserves Exact Schur Quotients**:
Concrete `2 × 2` witness (`G_id = I₂`, unit Borel shear `B = ![![1, 0], ![1, 1]]` at `β = 1`)
violates `RelLowerBound G_id G' 1` and matrix `RelLower`, YET for ALL `G` and ALL `β : ℝ`,
`G' = G.congruence 1 0 β 1` (`B G Bᵀ = Mᵀ G M`) preserves `gCC`, `det`, and `schurFine` identically. -/
theorem borel_shear_breaks_loewner_but_preserves_schur :
    let G_id : Sym2Metric := ⟨1, 0, 1⟩
    (G_id.IsPD ∧
      ¬ RelLowerBound G_id (G_id.congruence 1 0 1 1) 1 ∧
      ¬ RelLower (toMatrix G_id) (borelShear 1 * toMatrix G_id * (borelShear 1)ᵀ) 1) ∧
    (∀ (G : Sym2Metric) (β : ℝ),
      let G' := G.congruence 1 0 β 1
      toMatrix G' = borelShear β * toMatrix G * (borelShear β)ᵀ ∧
      toMatrix G' = (borelShearUpper β)ᵀ * toMatrix G * borelShearUpper β ∧
      G'.gCC = G.gCC ∧ G'.det = G.det ∧ G'.schurFine = G.schurFine ∧
      SeqSchurLower G G' 1 1) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨by norm_num, ?_⟩; unfold Sym2Metric.det; norm_num
  · intro hrel
    have h := hrel 1 (-1)
    unfold Sym2Metric.quad Sym2Metric.congruence at h
    norm_num at h
  · intro hrel
    have h := hrel ![1, -1]
    rw [← (toMatrix_borel_congruence ⟨1, 0, 1⟩ 1).1, toMatrix_quadForm, toMatrix_quadForm] at h
    unfold Sym2Metric.quad Sym2Metric.congruence at h
    norm_num at h
  · intro G β
    have hinv := borel_scaling_exact_invariants G 1 1 β one_ne_zero
    have hmat := toMatrix_borel_congruence G β
    simp only [one_pow, one_mul] at hinv
    exact ⟨hmat.1, hmat.2, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2⟩

/-! ## Section 3 — Concrete Non-Trivial Witnesses (`SeqSchurMorphism`) -/

/-- Non-trivial `2 × 2` positive-definite witness metric `I₂`. -/
def witnessMetric : Sym2Metric := ⟨1, 0, 1⟩

lemma witnessMetric_isPD : witnessMetric.IsPD :=
  ⟨by norm_num [witnessMetric], by unfold Sym2Metric.det witnessMetric; norm_num⟩

/-- Non-trivial `SeqSchurMorphism` with shear `β = 3` and anisotropic scalings `(a, d) = (2, 5)`. -/
def witnessSeqSchurMorphism :
    SeqSchurMorphism witnessMetric (witnessMetric.congruence 2 0 3 5) (2 ^ 2) (5 ^ 2) :=
  SeqSchurMorphism.ofBorelScaling witnessMetric 2 5 3 (by norm_num) (by norm_num)

/-- Concrete verification of `det` and `schurFine` elevation on `witnessSeqSchurMorphism`. -/
theorem witness_seqSchur_chain_test :
    (witnessMetric.congruence 2 0 3 5).IsPD ∧
    4 * witnessMetric.gCC ≤ (witnessMetric.congruence 2 0 3 5).gCC ∧
    25 * witnessMetric.schurFine ≤ (witnessMetric.congruence 2 0 3 5).schurFine ∧
    100 * witnessMetric.det ≤ (witnessMetric.congruence 2 0 3 5).det := by
  have hpd := witnessSeqSchurMorphism.preserves_isPD witnessMetric_isPD
  have hg := witnessSeqSchurMorphism.gCC_growth
  have hs := witnessSeqSchurMorphism.schurFine_growth
  have hd := witnessSeqSchurMorphism.det_growth
  norm_num at hg hs hd
  exact ⟨hpd, hg, hs, hd⟩

end
end
end Paper.Library.RatchetFlow.Semigroupoid.FlagPullbackSemigroupoid
