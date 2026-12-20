module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicLaplacian.Plancherel.DataShellResolution
import Mathlib.Tactic

/-!
# Paper.Library.HarmonicLaplacian.Plancherel.DualBandCells

Dual-frequency cells `dualBandCell`, `dualCellEnergy`, exact commutation and orthogonality lemmas, selection-rule helpers, and vector Dirichlet energy bracket.
-/

namespace Paper.Library.HarmonicLaplacian.Plancherel.DualBandCells
open Paper.Definition.TrainingAxioms.T1_DataLaplacian

open Matrix Paper.Definition.ModelAxioms.M1_RedundantJetFiber Paper.Library.HarmonicLaplacian.Plancherel.DataShellResolution
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- `bandProj U s` packaged as an `ℝ`-linear map `E →ₗ[ℝ] E`. -/
def bandProjLinear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (s : Fin (K + 1)) : E →ₗ[ℝ] E :=
  Fin.cases (U 0).starProjection.toLinearMap
    (fun j => (U j.succ).starProjection.toLinearMap -
      (U j.castSucc).starProjection.toLinearMap) s

@[simp]
lemma bandProjLinear_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (s : Fin (K + 1)) (v : E) :
    bandProjLinear U s v = bandProj U s v := by
  cases s using Fin.cases <;> rfl

/-- Joint dual-frequency `(s, r)` projection `Π_s (Q_r g)` on `Fin N → E`. -/
def dualBandCell {N K R : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (s : Fin (K + 1)) (r : Fin (R + 1)) (g : Fin N → E) : Fin N → E :=
  fun i => bandProj U s (Q_lift Q_mat r g i)

/-- Joint dual-frequency `(s, r)` cell spectral energy `‖Π_s Q_r g‖²_{L²(p)}`. -/
def dualCellEnergy {N K R : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (s : Fin (K + 1)) (r : Fin (R + 1)) (g : Fin N → E) : ℝ :=
  l2NormSq p (dualBandCell U Q_mat s r g)

lemma dualCellEnergy_nonneg {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : Fin N → ℝ} (hp : ∀ i : Fin N, 0 ≤ p i)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (s : Fin (K + 1)) (r : Fin (R + 1)) (g : Fin N → E) :
    0 ≤ dualCellEnergy p U Q_mat s r g :=
  l2NormSq_nonneg hp (dualBandCell U Q_mat s r g)

/-! ## 2. Exact Dual Kronecker–Laplacian Plancherel Identity & Cell Orthogonality -/

/-- Exact commutation between parameter-space band projections `bandProj U s` and
data-space shell projections `Q_lift Q_mat r`. -/
lemma bandProj_comm_qLift {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (s : Fin (K + 1)) (r : Fin (R + 1)) (g : Fin N → E) (i : Fin N) :
    bandProj U s (Q_lift Q_mat r g i) =
      Q_lift Q_mat r (fun j => bandProj U s (g j)) i := by
  simp only [← bandProjLinear_apply U s, Q_lift, map_sum, map_smul]

lemma dualBandCell_eq_qLift_bandProj {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (s : Fin (K + 1)) (r : Fin (R + 1)) (g : Fin N → E) :
    dualBandCell U Q_mat s r g = Q_lift Q_mat r (fun j => bandProj U s (g j)) :=
  funext (bandProj_comm_qLift U Q_mat s r g)

/-- Joint 2D `(s, r)` cell reconstruction of any field `g : Fin N → E`. -/
lemma dualBandCell_sum_reconstruction {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hU_top : ∀ v : E, ((U (Fin.last K)).starProjection v : E) = v)
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hQ_sum : ∑ r : Fin (R + 1), Q_mat r = 1)
    (g : Fin N → E) (i : Fin N) :
    ∑ s : Fin (K + 1), ∑ r : Fin (R + 1), dualBandCell U Q_mat s r g i = g i := by
  rw [Finset.sum_comm]
  have hinner : ∀ r : Fin (R + 1),
      ∑ s : Fin (K + 1), dualBandCell U Q_mat s r g i = Q_lift Q_mat r g i := by
    intro r
    unfold dualBandCell
    rw [bandProj_sum_eq_last U, hU_top]
  simp_rw [hinner]
  have hres := qLift_isDataShellResolution E (fun _ => (0 : ℝ)) Q_mat hQ_sum
    (fun _ _ _ => by ext j k; simp [Matrix.mul_apply])
  exact hres.complete g i

/-- Pairwise `L²(p)` orthogonality of distinct 2D dual-frequency cells `(s, r) ≠ (s', r')`. -/
lemma dualBandCell_orthogonal {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hU_mono : Monotone U)
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hQ_sum : ∑ r : Fin (R + 1), Q_mat r = 1)
    (hQ_orth : ∀ r r' : Fin (R + 1), r ≠ r' → (Q_mat r)ᵀ * Matrix.diagonal p * Q_mat r' = 0)
    {s s' : Fin (K + 1)} {r r' : Fin (R + 1)} (hne : (s, r) ≠ (s', r'))
    (f g : Fin N → E) :
    l2Inner p (dualBandCell U Q_mat s r f) (dualBandCell U Q_mat s' r' g) = 0 := by
  by_cases hs : s = s'
  · subst hs
    have hr : r ≠ r' := fun hrr => hne (Prod.ext rfl hrr)
    rw [dualBandCell_eq_qLift_bandProj, dualBandCell_eq_qLift_bandProj]
    exact (qLift_isDataShellResolution E p Q_mat hQ_sum hQ_orth).orthogonal r r' hr
      (fun j => bandProj U s (f j)) (fun j => bandProj U s (g j))
  · unfold l2Inner dualBandCell
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [bandProj_orthogonal U hU_mono hs, mul_zero]

/-- Exact zero-error Dual Plancherel Identity on `L²(p; E)`. -/
lemma dual_plancherel_identity {N K R : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ)
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hU_mono : Monotone U)
    (hU_top : ∀ v : E, ((U (Fin.last K)).starProjection v : E) = v)
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (hQ_sum : ∑ r : Fin (R + 1), Q_mat r = 1)
    (hQ_orth : ∀ r r' : Fin (R + 1), r ≠ r' → (Q_mat r)ᵀ * Matrix.diagonal p * Q_mat r' = 0)
    (g : Fin N → E) :
    l2NormSq p g = ∑ s : Fin (K + 1), ∑ r : Fin (R + 1), dualCellEnergy p U Q_mat s r g := by
  have hQ := qLift_isDataShellResolution E p Q_mat hQ_sum hQ_orth
  rw [isDataShellResolution_parseval hQ g]
  have hshell : ∀ r : Fin (R + 1),
      l2NormSq p (Q_lift Q_mat r g) =
        ∑ s : Fin (K + 1), dualCellEnergy p U Q_mat s r g := by
    intro r
    unfold l2NormSq dualCellEnergy dualBandCell
    have hpt : ∀ i : Fin N,
        p i * ‖Q_lift Q_mat r g i‖ ^ 2 =
          ∑ s : Fin (K + 1), p i * ‖bandProj U s (Q_lift Q_mat r g i)‖ ^ 2 := by
      intro i
      have hpars := bandProj_parseval U hU_mono (Q_lift Q_mat r g i)
      rw [hU_top] at hpars
      rw [hpars, Finset.mul_sum]
    simp_rw [hpt]
    exact Finset.sum_comm
  simp_rw [hshell]
  exact Finset.sum_comm

/-- Orthogonal projection onto a submodule fixes every vector already in that submodule. -/
lemma starProjection_eq_self_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Submodule ℝ E) [W.HasOrthogonalProjection] {v : E} (hv : v ∈ W) :
    (W.starProjection v : E) = v := by
  have hu_mem : v - (W.starProjection v : E) ∈ W :=
    W.sub_mem hv (W.starProjection_apply_mem v)
  have horth : inner ℝ (v - (W.starProjection v : E)) (v - (W.starProjection v : E)) = 0 :=
    W.starProjection_inner_eq_zero v (v - (W.starProjection v : E)) hu_mem
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp horth)).symm

/-- Any vector in `U s₀` has zero projection onto every strictly finer band `s > s₀`. -/
lemma bandProj_eq_zero_of_mem_of_lt {K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hU_mono : Monotone U)
    {s₀ s : Fin (K + 1)} (hs : s₀ < s) {v : E} (hv : v ∈ U s₀) :
    bandProj U s v = 0 := by
  cases s using Fin.cases with
  | zero => exact absurd hs (Nat.not_lt_zero _)
  | succ j =>
    have hle_cast : s₀ ≤ j.castSucc := Nat.le_of_lt_succ hs
    have hle_succ : s₀ ≤ j.succ := le_of_lt hs
    change ((U j.succ).starProjection v : E) - ((U j.castSucc).starProjection v : E) = 0
    rw [starProjection_eq_self_of_mem (U j.succ) (hU_mono hle_succ hv),
        starProjection_eq_self_of_mem (U j.castSucc) (hU_mono hle_cast hv),
        sub_self]

/-- Data-shell lifting `Q_lift` preserves membership in any parameter submodule `W ≤ E`. -/
lemma qLift_mem_of_mem {N R : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (W : Submodule ℝ E) (r : Fin (R + 1)) {g : Fin N → E} (hg : ∀ i : Fin N, g i ∈ W)
    (i : Fin N) :
    Q_lift Q_mat r g i ∈ W := by
  unfold Q_lift
  exact W.sum_mem fun j _ => W.smul_mem (Q_mat r i j) (hg j)

/-- Vector-valued `p`-weighted Laplacian Dirichlet energy
`Dir_U(h) = ∑ i, p_i ⟨h_i, ∑ j, (L_U)_{i,j} h_j⟩_E`. -/
def dirichletEnergy {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin N → ℝ) (L_U : Matrix (Fin N) (Fin N) ℝ) (h : Fin N → E) : ℝ :=
  ∑ i : Fin N, p i * inner ℝ (h i) (∑ j : Fin N, L_U i j • h j)

/-- Coordinate evaluation `v ↦ v.ofLp μ` on `EuclideanSpace ℝ (Fin P)` as an `ℝ`-linear map. -/
private def euclidCoord {P : ℕ} (μ : Fin P) : EuclideanSpace ℝ (Fin P) →ₗ[ℝ] ℝ where
  toFun v := v.ofLp μ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Constructive lift of a scalar Laplacian spectral bracket on `range(Q_mat r)` to the
vector-valued `EuclideanSpace ℝ (Fin P)` bracket on `range(Q_lift Q_mat r)` by summing
coordinates. -/
lemma vector_spectral_bracket_from_scalar {N R P : ℕ}
    (p : Fin N → ℝ) (L_U : Matrix (Fin N) (Fin N) ℝ)
    (Q_mat : Fin (R + 1) → Matrix (Fin N) (Fin N) ℝ)
    (r : Fin (R + 1)) {lam_lo lam_hi : ℝ}
    (hscalar : ∀ u ∈ Set.range (Q_mat r).mulVec,
      lam_lo * (∑ i : Fin N, p i * u i ^ 2) ≤
        ∑ i : Fin N, p i * u i * (L_U *ᵥ u) i ∧
      ∑ i : Fin N, p i * u i * (L_U *ᵥ u) i ≤
        lam_hi * (∑ i : Fin N, p i * u i ^ 2))
    (h : Fin N → EuclideanSpace ℝ (Fin P)) :
    lam_lo * l2NormSq p (Q_lift Q_mat r h) ≤
        dirichletEnergy p L_U (Q_lift Q_mat r h) ∧
      dirichletEnergy p L_U (Q_lift Q_mat r h) ≤
        lam_hi * l2NormSq p (Q_lift Q_mat r h) := by
  let u : Fin P → Fin N → ℝ := fun μ => (Q_mat r).mulVec (fun j => (h j).ofLp μ)
  have hu_coord : ∀ (i : Fin N) (μ : Fin P), (Q_lift Q_mat r h i).ofLp μ = u μ i := by
    intro i μ
    change euclidCoord μ (∑ j : Fin N, Q_mat r i j • h j) =
      ∑ j : Fin N, Q_mat r i j * (h j).ofLp μ
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact map_smul (euclidCoord μ) (Q_mat r i j) (h j)
  have hnorm_eq : l2NormSq p (Q_lift Q_mat r h) =
      ∑ μ : Fin P, ∑ i : Fin N, p i * (u μ i) ^ 2 := by
    unfold l2NormSq
    have hpt : ∀ i : Fin N, p i * ‖Q_lift Q_mat r h i‖ ^ 2 =
        ∑ μ : Fin P, p i * (u μ i) ^ 2 := by
      intro i
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      change p i * ((Q_lift Q_mat r h i).ofLp μ * (Q_lift Q_mat r h i).ofLp μ) = _
      rw [hu_coord i μ]
      ring
    simp_rw [hpt]
    exact Finset.sum_comm
  have hdir_eq : dirichletEnergy p L_U (Q_lift Q_mat r h) =
      ∑ μ : Fin P, ∑ i : Fin N, p i * u μ i * (L_U *ᵥ u μ) i := by
    unfold dirichletEnergy
    have hpt : ∀ i : Fin N,
        p i * inner ℝ (Q_lift Q_mat r h i) (∑ j : Fin N, L_U i j • Q_lift Q_mat r h j) =
          ∑ μ : Fin P, p i * u μ i * (L_U *ᵥ u μ) i := by
      intro i
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hsum_coord : (∑ j : Fin N, L_U i j • Q_lift Q_mat r h j).ofLp μ =
          (L_U *ᵥ u μ) i := by
        change euclidCoord μ (∑ j : Fin N, L_U i j • Q_lift Q_mat r h j) =
          ∑ j : Fin N, L_U i j * u μ j
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        change L_U i j * (Q_lift Q_mat r h j).ofLp μ = L_U i j * u μ j
        rw [hu_coord j μ]
      change p i * ((∑ j : Fin N, L_U i j • Q_lift Q_mat r h j).ofLp μ *
          (Q_lift Q_mat r h i).ofLp μ) = _
      rw [hsum_coord, hu_coord i μ]
      ring
    simp_rw [hpt]
    exact Finset.sum_comm
  rw [hnorm_eq, hdir_eq, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun μ _ => (hscalar (u μ) ⟨fun j => (h j).ofLp μ, rfl⟩).1,
          Finset.sum_le_sum fun μ _ => (hscalar (u μ) ⟨fun j => (h j).ofLp μ, rfl⟩).2⟩

end
end
end Paper.Library.HarmonicLaplacian.Plancherel.DualBandCells
