module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.CoherentFitting.SpectralAndHinges.BandFilterPrimitives
import Mathlib.Tactic

/-!
# Paper.Library.CoherentFitting.SpectralAndHinges.FinitePoolStopband — Uniform Mini-Batch Stopband & Holonomy Gate

Reusable library lemmas extracted from Pillar 4 (`Ch4SpectralFilter`):
1. `finitePool_minibatch_band_stopband`: First-principles uniform finite-pool mini-batch pairwise
   expectation orthogonality on `Ω = Fin m_r → Fin n_pool` and shell Poincaré–Cross-Hessian
   stopband variance suppression `≤ D_cross / (lam_r * m_r)`.
2. `holonomy_curl_tube_gate`: Discrete two-step holonomy commutator bound `‖sgdComm‖² ≤ 4 δ_tube²`.
3. `quadLoss` & `reluTwoLayerUnit`: Quadratic curvature and 2-layer homogeneous `ReLU` unit
   primitives for multi-point diffusion ASGD.
-/

namespace Paper.Library.CoherentFitting.SpectralAndHinges.FinitePoolStopband

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.CoherentFitting.SpectralAndHinges.BandFilterPrimitives
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **First-Principles Uniform Finite-Pool Mini-Batch Variance & Band-Stopband Bound**:
On `Ω = Fin m_r → Fin n_pool` (`0 < n_pool`, `0 < m_r`) with uniform draw measure
`finitePoolProb n_pool m_r` and zero-sum pool `∑ u, a_pool u = 0`:
1. `finitePoolProb n_pool m_r` is a strictly positive probability distribution summing to `1`;
2. Distinct draw slots `q₁ ≠ q₂` have exact pairwise expectation orthogonality;
3. Expected squared mini-batch norm equals `((∑ u, ‖a_pool u‖²) / n_pool) / m_r`;
4. Under the shell Poincaré–Cross-Hessian bound `(∑ u, ‖a_pool u‖²) / n_pool ≤ D_cross / lam_r`,
   every band-projected mini-batch fluctuation satisfies
   `𝔼_ω[‖bandProj U s ((1 / m_r) • ∑ q, a_pool (ω q))‖²] ≤ D_cross / (lam_r * m_r)`. -/
lemma finitePool_minibatch_band_stopband {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K n_pool m_r : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (hn : 0 < n_pool) (hm : 0 < m_r)
    (a_pool : Fin n_pool → E) (ha_zero : ∑ u : Fin n_pool, a_pool u = 0)
    {D_cross lam_r : ℝ} (hlam : 0 < lam_r)
    (hpoinc : (∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ) ≤ D_cross / lam_r)
    (s : Fin (K + 1)) :
    ((∀ ω : Fin m_r → Fin n_pool, 0 < finitePoolProb n_pool m_r ω) ∧
      (∑ ω : Fin m_r → Fin n_pool, finitePoolProb n_pool m_r ω = 1)) ∧
    (∀ q₁ q₂ : Fin m_r, q₁ ≠ q₂ →
      ∑ ω : Fin m_r → Fin n_pool,
        finitePoolProb n_pool m_r ω * inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂)) = 0) ∧
    (∑ ω : Fin m_r → Fin n_pool,
        finitePoolProb n_pool m_r ω *
          ‖(1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q)‖ ^ 2 =
      ((∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ)) / (m_r : ℝ)) ∧
    (∑ ω : Fin m_r → Fin n_pool,
        finitePoolProb n_pool m_r ω *
          ‖bandProj U s ((1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q))‖ ^ 2 ≤
      D_cross / (lam_r * (m_r : ℝ))) := by
  have : NeZero n_pool := ⟨hn.ne'⟩
  have hn_pos : (0 : ℝ) < (n_pool : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m_r : ℝ) := Nat.cast_pos.mpr hm
  have hnm_pos : (0 : ℝ) < (n_pool : ℝ) ^ m_r := pow_pos hn_pos m_r
  have hprob_pos : ∀ ω : Fin m_r → Fin n_pool, 0 < finitePoolProb n_pool m_r ω := fun _ => by
    unfold finitePoolProb
    exact div_pos one_pos hnm_pos
  have hprob_sum : ∑ ω : Fin m_r → Fin n_pool, finitePoolProb n_pool m_r ω = 1 := by
    unfold finitePoolProb
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    exact mul_one_div_cancel hnm_pos.ne'
  let shiftCoord (q : Fin m_r) (u : Fin n_pool) : Equiv.Perm (Fin m_r → Fin n_pool) :=
    { toFun := fun ω k => if k = q then ω k + u else ω k
      invFun := fun ω k => if k = q then ω k - u else ω k
      left_inv := fun ω => by funext k; by_cases hk : k = q <;> simp [hk]
      right_inv := fun ω => by funext k; by_cases hk : k = q <;> simp [hk] }
  have huncorr : ∀ q₁ q₂ : Fin m_r, q₁ ≠ q₂ →
      ∑ ω : Fin m_r → Fin n_pool,
        finitePoolProb n_pool m_r ω * inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂)) = 0 := by
    intro q₁ q₂ hne
    have hne' : q₂ ≠ q₁ := hne.symm
    set S : ℝ := ∑ ω : Fin m_r → Fin n_pool, inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂))
    have hshift : ∀ u : Fin n_pool,
        S = ∑ ω : Fin m_r → Fin n_pool, inner ℝ (a_pool (ω q₁ + u)) (a_pool (ω q₂)) := by
      intro u
      dsimp [S]
      rw [← Equiv.sum_comp (shiftCoord q₁ u)]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp [shiftCoord, hne']
    have hnS : (n_pool : ℝ) * S = 0 := by
      calc (n_pool : ℝ) * S
          = ∑ _u : Fin n_pool, S := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ u : Fin n_pool, ∑ ω : Fin m_r → Fin n_pool,
              inner ℝ (a_pool (ω q₁ + u)) (a_pool (ω q₂)) :=
              Finset.sum_congr rfl fun u _ => hshift u
        _ = ∑ ω : Fin m_r → Fin n_pool, ∑ u : Fin n_pool,
              inner ℝ (a_pool (ω q₁ + u)) (a_pool (ω q₂)) := Finset.sum_comm
        _ = ∑ ω : Fin m_r → Fin n_pool,
              inner ℝ (∑ u : Fin n_pool, a_pool (ω q₁ + u)) (a_pool (ω q₂)) :=
              Finset.sum_congr rfl fun ω _ => (sum_inner _ _ _).symm
        _ = 0 := by
              refine Finset.sum_eq_zero fun ω _ => ?_
              have htr : ∑ u : Fin n_pool, a_pool (ω q₁ + u) = ∑ u : Fin n_pool, a_pool u :=
                Equiv.sum_comp (Equiv.addLeft (ω q₁)) a_pool
              rw [htr, ha_zero, inner_zero_left]
    have hS0 : S = 0 := (mul_eq_zero.mp hnS).resolve_left hn_pos.ne'
    unfold finitePoolProb
    rw [← Finset.mul_sum]
    change (1 / ((n_pool : ℝ) ^ m_r)) * S = 0
    rw [hS0, mul_zero]
  have hmarg : ∀ q : Fin m_r,
      ∑ ω : Fin m_r → Fin n_pool, finitePoolProb n_pool m_r ω * ‖a_pool (ω q)‖ ^ 2 =
        (∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ) := by
    intro q
    set Tq : ℝ := ∑ ω : Fin m_r → Fin n_pool, ‖a_pool (ω q)‖ ^ 2
    have hshift : ∀ u : Fin n_pool,
        Tq = ∑ ω : Fin m_r → Fin n_pool, ‖a_pool (ω q + u)‖ ^ 2 := by
      intro u
      dsimp [Tq]
      rw [← Equiv.sum_comp (shiftCoord q u)]
      refine Finset.sum_congr rfl fun ω _ => by simp [shiftCoord]
    have hnT : (n_pool : ℝ) * Tq =
        ((n_pool : ℝ) ^ m_r) * ∑ u : Fin n_pool, ‖a_pool u‖ ^ 2 := by
      calc (n_pool : ℝ) * Tq
          = ∑ _u : Fin n_pool, Tq := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ u : Fin n_pool, ∑ ω : Fin m_r → Fin n_pool, ‖a_pool (ω q + u)‖ ^ 2 :=
              Finset.sum_congr rfl fun u _ => hshift u
        _ = ∑ ω : Fin m_r → Fin n_pool, ∑ u : Fin n_pool, ‖a_pool (ω q + u)‖ ^ 2 :=
              Finset.sum_comm
        _ = ∑ _ω : Fin m_r → Fin n_pool, ∑ u : Fin n_pool, ‖a_pool u‖ ^ 2 :=
              Finset.sum_congr rfl fun ω _ =>
                Equiv.sum_comp (Equiv.addLeft (ω q)) (fun v => ‖a_pool v‖ ^ 2)
        _ = ((n_pool : ℝ) ^ m_r) * ∑ u : Fin n_pool, ‖a_pool u‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    unfold finitePoolProb
    rw [← Finset.mul_sum]
    change (1 / ((n_pool : ℝ) ^ m_r)) * Tq = _
    apply mul_left_cancel₀ hn_pos.ne'
    have hlhs :
        (n_pool : ℝ) * ((1 / ((n_pool : ℝ) ^ m_r)) * Tq) =
          (1 / ((n_pool : ℝ) ^ m_r)) * ((n_pool : ℝ) * Tq) := by ring
    rw [hlhs, hnT]
    field_simp [hn_pos.ne', hnm_pos.ne']
  have hvar :
      ∑ ω : Fin m_r → Fin n_pool,
          finitePoolProb n_pool m_r ω *
            ‖(1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q)‖ ^ 2 =
        ((∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ)) / (m_r : ℝ) := by
    have hpt : ∀ ω : Fin m_r → Fin n_pool,
        finitePoolProb n_pool m_r ω *
            ‖(1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q)‖ ^ 2 =
          (1 / (m_r : ℝ)) ^ 2 *
            ∑ q₁ : Fin m_r, ∑ q₂ : Fin m_r,
              finitePoolProb n_pool m_r ω * inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂)) := by
      intro ω
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hm_pos), mul_pow]
      have hinner : ‖∑ q : Fin m_r, a_pool (ω q)‖ ^ 2 =
          ∑ q₁ : Fin m_r, ∑ q₂ : Fin m_r, inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂)) := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        exact Finset.sum_congr rfl fun q₁ _ => inner_sum _ _ _
      rw [hinner]
      calc finitePoolProb n_pool m_r ω *
              ((1 / (m_r : ℝ)) ^ 2 *
                ∑ q₁ : Fin m_r, ∑ q₂ : Fin m_r, inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂)))
          = (1 / (m_r : ℝ)) ^ 2 *
              (finitePoolProb n_pool m_r ω *
                ∑ q₁ : Fin m_r, ∑ q₂ : Fin m_r, inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂))) := by
              ring
        _ = (1 / (m_r : ℝ)) ^ 2 *
              ∑ q₁ : Fin m_r, ∑ q₂ : Fin m_r,
                finitePoolProb n_pool m_r ω * inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂)) := by
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun q₁ _ => Finset.mul_sum _ _ _
    simp_rw [hpt]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hdiag :
        (∑ q₁ : Fin m_r, ∑ ω : Fin m_r → Fin n_pool, ∑ q₂ : Fin m_r,
            finitePoolProb n_pool m_r ω * inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂))) =
          (m_r : ℝ) * ((∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ)) := by
      have hrow : ∀ q₁ : Fin m_r,
          (∑ ω : Fin m_r → Fin n_pool, ∑ q₂ : Fin m_r,
              finitePoolProb n_pool m_r ω * inner ℝ (a_pool (ω q₁)) (a_pool (ω q₂))) =
            (∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ) := by
        intro q₁
        rw [Finset.sum_comm, Finset.sum_eq_single q₁]
        · simpa [real_inner_self_eq_norm_sq] using hmarg q₁
        · intro q₂ _ hne
          exact huncorr q₁ q₂ hne.symm
        · intro h
          exact absurd (Finset.mem_univ q₁) h
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hdiag]
    field_simp [hm_pos.ne']
  have hstop :
      ∑ ω : Fin m_r → Fin n_pool,
          finitePoolProb n_pool m_r ω *
            ‖bandProj U s ((1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q))‖ ^ 2 ≤
        D_cross / (lam_r * (m_r : ℝ)) := by
    have hband_le :
        ∑ ω : Fin m_r → Fin n_pool,
            finitePoolProb n_pool m_r ω *
              ‖bandProj U s ((1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q))‖ ^ 2 ≤
          ∑ ω : Fin m_r → Fin n_pool,
            finitePoolProb n_pool m_r ω *
              ‖(1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q)‖ ^ 2 := by
      refine Finset.sum_le_sum fun ω _ => ?_
      apply mul_le_mul_of_nonneg_left _ (hprob_pos ω).le
      have hnb := norm_bandProj_le U hmono s ((1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q))
      nlinarith [norm_nonneg (bandProj U s ((1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q)))]
    calc ∑ ω : Fin m_r → Fin n_pool,
            finitePoolProb n_pool m_r ω *
              ‖bandProj U s ((1 / (m_r : ℝ)) • ∑ q : Fin m_r, a_pool (ω q))‖ ^ 2
        ≤ ((∑ u : Fin n_pool, ‖a_pool u‖ ^ 2) / (n_pool : ℝ)) / (m_r : ℝ) :=
          hvar ▸ hband_le
      _ ≤ (D_cross / lam_r) / (m_r : ℝ) :=
          div_le_div_of_nonneg_right hpoinc hm_pos.le
      _ = D_cross / (lam_r * (m_r : ℝ)) := by
          have hlam_ne : lam_r ≠ 0 := hlam.ne'
          rw [div_div]
  exact ⟨⟨hprob_pos, hprob_sum⟩, huncorr, hvar, hstop⟩

/-- **Discrete Holonomy Tube Commutator Bound**:
Two-step mini-batch updates remaining within radius `δ_tube` of a local tube anchor `c`
have squared commutator norm `‖sgdComm g₁ g₂ η θ‖² ≤ 4 δ_tube²`. -/
lemma holonomy_curl_tube_gate {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (g₁ g₂ : E → E) {η δ_tube : ℝ} {θ c : E}
    (hstep₁₂ : ‖sgdStep g₂ η (sgdStep g₁ η θ) - c‖ ≤ δ_tube)
    (hstep₂₁ : ‖sgdStep g₁ η (sgdStep g₂ η θ) - c‖ ≤ δ_tube) :
    ‖sgdComm g₁ g₂ η θ‖ ^ 2 ≤ 4 * δ_tube ^ 2 := by
  have hδ_nn : 0 ≤ δ_tube := le_trans (norm_nonneg _) hstep₁₂
  have hcomm_eq : sgdComm g₁ g₂ η θ =
      (sgdStep g₂ η (sgdStep g₁ η θ) - c) - (sgdStep g₁ η (sgdStep g₂ η θ) - c) := by
    unfold sgdComm
    abel
  have hcomm_norm : ‖sgdComm g₁ g₂ η θ‖ ≤ 2 * δ_tube := by
    rw [hcomm_eq]
    calc ‖(sgdStep g₂ η (sgdStep g₁ η θ) - c) - (sgdStep g₁ η (sgdStep g₂ η θ) - c)‖
        ≤ ‖sgdStep g₂ η (sgdStep g₁ η θ) - c‖ + ‖sgdStep g₁ η (sgdStep g₂ η θ) - c‖ :=
          norm_sub_le _ _
      _ ≤ δ_tube + δ_tube := add_le_add hstep₁₂ hstep₂₁
      _ = 2 * δ_tube := by ring
  nlinarith [norm_nonneg (sgdComm g₁ g₂ η θ)]

/-- Quadratic loss `Q(θ) = (1 / 2) ⟨θ, H θ⟩ - ⟨b, θ⟩` for a linear operator `H : E →ₗ[ℝ] E`. -/
def quadLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E →ₗ[ℝ] E) (b θ : E) : ℝ :=
  (1 / 2) * inner ℝ θ (H θ) - inner ℝ b θ

/-- 2-layer homogeneous `ReLU` unit `v * relu(⟨w, x⟩)`. -/
def reluTwoLayerUnit {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (v : ℝ) (w x : X) : ℝ :=
  v * relu (inner ℝ w x)

end
end
end Paper.Library.CoherentFitting.SpectralAndHinges.FinitePoolStopband
