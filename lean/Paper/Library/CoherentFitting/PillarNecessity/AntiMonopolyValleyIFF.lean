module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.PillarNecessity.SingleNeuronSelfQuenching

/-! # `Paper.Library.CoherentFitting.PillarNecessity.AntiMonopolyValleyIFF` — Valley Exclusivity `IFF`, Braking & Routing
Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0 admit`, zero calculus / limits, zero concrete
activation formulas) formalization above the `OrderKJetMotherWavelet` (`(M2)`) abstraction barrier:
1. Universal single-neuron valley exclusivity `IFF` (`OrderKJetMotherWavelet.single_neuron_valley_exclusivity_iff`)
   and convex-hull sign-obstruction (`OrderKJetMotherWavelet.signed_single_neuron_convex_hull_impossibility`),
2. Multiclass Cross-Entropy residual self-quenching, probability-dominance cross-valley braking,
   `(τ, η)`-free balanced layer Frobenius cap (`ce_self_quenching_braking_and_euler_cap`), and
   `C = 3` small-amplitude non-braking sharpness witness (`multiclass_small_amplitude_non_braking_witness`),
3. Sub-rank (`k_mon < r_task`) active-shell orthogonal complement routing
   (`active_shell_subrank_complement_routing`),
4. Explicit `Nat`-recursive shifted dead-zone zero-backprop trajectory paralysis converse
   (`shifted_dead_zone_zero_backprop_converse`). -/

@[expose] public section
namespace Paper.Library.CoherentFitting.PillarNecessity.AntiMonopolyValleyIFF
open Paper.Library.Common.LinearAlgebra
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
noncomputable section
set_option autoImplicit false

/-! ## Section 3 — Sub-Rank (`k_mon < r_task`) Active-Shell Complement Routing -/
/-- Horizontal concatenation `[H_sub | H_comp] : Matrix (Fin N) (Fin (k₁ + k₂)) ℝ`. -/
def concatCols {N k₁ k₂ : ℕ} (H₁ : Matrix (Fin N) (Fin k₁) ℝ) (H₂ : Matrix (Fin N) (Fin k₂) ℝ) :
    Matrix (Fin N) (Fin (k₁ + k₂)) ℝ :=
  Matrix.of fun i j => Fin.addCases (H₁ i) (H₂ i) j

private lemma exists_kernel_vec_of_lt {m r : ℕ} (hcap : m < r)
    (M : Matrix (Fin m) (Fin r) ℝ) : ∃ u : Fin r → ℝ, u ≠ 0 ∧ M *ᵥ u = 0 := by
  have hnot : ¬ Function.Injective M.mulVecLin := fun hinj => by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ] at hle; omega
  rw [Function.Injective] at hnot; push Not at hnot; rcases hnot with ⟨u, v, huv_eq, huv_ne⟩
  exact ⟨u - v, sub_ne_zero.mpr huv_ne,
    by simpa [Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero] using huv_eq⟩

private lemma vecNormSq_concatCols_transpose_mulVec {N k₁ k₂ : ℕ}
    (H₁ : Matrix (Fin N) (Fin k₁) ℝ) (H₂ : Matrix (Fin N) (Fin k₂) ℝ) (v : Fin N → ℝ) :
    vecNormSq ((concatCols H₁ H₂)ᵀ *ᵥ v) = vecNormSq (H₁ᵀ *ᵥ v) + vecNormSq (H₂ᵀ *ᵥ v) := by
  unfold vecNormSq
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j₁ _ => ?_
    congr 1; simp [concatCols, Matrix.mulVec, dotProduct]
  · refine Finset.sum_congr rfl fun j₂ _ => ?_
    congr 1; simp [concatCols, Matrix.mulVec, dotProduct]

/-- **Active-Shell Sub-Rank (`k_mon < r_task`) Orthogonal Complement Routing**:
Whenever `k_mon < r_task` neurons attempt to monopolize an `r_task`-dimensional active orthonormal
shell `U` (`Uᵀ * U = 1`), rank-nullity produces a unit active contrast `u_act` (`vecNormSq u_act = 1`,
`vecNormSq (U *ᵥ u_act) = 1`) completely invisible to `H_sub` (`H_subᵀ *ᵥ (U *ᵥ u_act) = 0`), routing
`100%` of the active squared drive `≥ μ_act` onto the unrecruited complement `H_comp`. -/
theorem active_shell_subrank_complement_routing {N r_task k_mon : ℕ}
    (hk : k_mon < r_task) (U : Matrix (Fin N) (Fin r_task) ℝ) (hU : Uᵀ * U = 1)
    (H_sub : Matrix (Fin N) (Fin k_mon) ℝ) :
    ∃ u_act : Fin r_task → ℝ,
      vecNormSq u_act = 1 ∧
      vecNormSq (U *ᵥ u_act) = 1 ∧
      H_subᵀ *ᵥ (U *ᵥ u_act) = 0 ∧
      ∀ {k_comp : ℕ} (H_comp : Matrix (Fin N) (Fin k_comp) ℝ) {μ_act : ℝ},
        vecNormSq ((concatCols H_sub H_comp)ᵀ *ᵥ (U *ᵥ u_act)) =
          vecNormSq (H_compᵀ *ᵥ (U *ᵥ u_act)) ∧
        (μ_act ≤ vecNormSq ((concatCols H_sub H_comp)ᵀ *ᵥ (U *ᵥ u_act)) →
          μ_act ≤ vecNormSq (H_compᵀ *ᵥ (U *ᵥ u_act))) := by
  obtain ⟨w, hw_ne, hMw⟩ := exists_kernel_vec_of_lt hk (H_subᵀ * U)
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hw_ne
  have hw_sq_pos : 0 < vecNormSq w :=
    lt_of_lt_of_le (sq_pos_of_ne_zero ha₀)
      (Finset.single_le_sum (fun a _ => sq_nonneg (w a)) (Finset.mem_univ a₀))
  have hw_pos : 0 < vecNorm w := Real.sqrt_pos.mpr hw_sq_pos
  let u_act : Fin r_task → ℝ := (1 / vecNorm w) • w
  have hu_norm : vecNormSq u_act = 1 := by
    have h1 : vecNorm u_act = 1 := by
      dsimp [u_act]; rw [vecNorm_smul, abs_of_pos (one_div_pos.mpr hw_pos), one_div_mul_cancel hw_pos.ne']
    rw [← sq_vecNorm u_act, h1, one_pow]
  have hUu_norm : vecNormSq (U *ᵥ u_act) = 1 := by
    have hdot : ∀ p (v : Fin p → ℝ), vecNormSq v = v ⬝ᵥ v := fun _ _ => by simp [vecNormSq, dotProduct, sq]
    rw [hdot]; nth_rw 2 [← Matrix.transpose_transpose U]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, ← hdot, hu_norm]
  have horth : H_subᵀ *ᵥ (U *ᵥ u_act) = 0 := by
    rw [Matrix.mulVec_mulVec]; dsimp [u_act]; rw [Matrix.mulVec_smul, hMw, smul_zero]
  refine ⟨u_act, hu_norm, hUu_norm, horth, ?_⟩
  intro k_comp H_comp μ_act
  have heq : vecNormSq ((concatCols H_sub H_comp)ᵀ *ᵥ (U *ᵥ u_act)) =
      vecNormSq (H_compᵀ *ᵥ (U *ᵥ u_act)) := by
    rw [vecNormSq_concatCols_transpose_mulVec, horth]
    have h0 : vecNormSq (0 : Fin k_mon → ℝ) = 0 := by simp [vecNormSq]
    rw [h0, zero_add]
  exact ⟨heq, fun hμ => heq ▸ hμ⟩

/-! ## Section 4 — Explicit `Nat`-Recursive Shifted Dead-Zone Zero-Backprop Paralysis Converse -/
/-- Two-layer `(M2)` parameter tuple `(W₁, b₁, W₂, b₂)`. -/
structure M2TwoLayerState (d m C : ℕ) where
  W₁ : Matrix (Fin m) (Fin d) ℝ
  b₁ : Fin m → ℝ
  W₂ : Matrix (Fin C) (Fin m) ℝ
  b₂ : Fin C → ℝ

/-- Two-layer `(M2)` logits with bias shift `-Z_shift`: `W₂ σ.(W₁ x + b₁ - Z_shift) + b₂`. -/
def shiftedTwoLayerLogits (W : OrderKJetMotherWavelet) {d m C : ℕ}
    (Z_shift : ℝ) (s : M2TwoLayerState d m C) (x : Fin d → ℝ) : Fin C → ℝ :=
  fun c => (s.W₂ *ᵥ (fun j => W.σ ((s.W₁ *ᵥ x) j + s.b₁ j - Z_shift))) c + s.b₂ c

/-- Single full-batch multiclass Cross-Entropy `(M2)` discrete-1-jet SGD step with shift `-Z_shift`. -/
def deadZoneStep (W : OrderKJetMotherWavelet) {N d m C : ℕ}
    (x : Fin N → (Fin d → ℝ)) (y : Fin N → Fin C) (Z_shift η : ℝ)
    (s : M2TwoLayerState d m C) : M2TwoLayerState d m C :=
  let u : Fin N → Fin m → ℝ := fun i j => (s.W₁ *ᵥ x i) j + s.b₁ j - Z_shift
  let h : Fin N → Fin m → ℝ := fun i j => W.σ (u i j)
  let r : Fin N → Fin C → ℝ := fun i c =>
    softmaxProb (shiftedTwoLayerLogits W Z_shift s (x i)) c - if c = y i then 1 else 0
  let δ : Fin N → Fin m → ℝ := fun i j => symSecant W.σ W.h (u i j) * ((s.W₂ᵀ *ᵥ r i) j)
  { W₁ := Matrix.of fun j k => s.W₁ j k - (η / (N : ℝ)) * ∑ i : Fin N, δ i j * x i k
    b₁ := fun j => s.b₁ j - (η / (N : ℝ)) * ∑ i : Fin N, δ i j
    W₂ := Matrix.of fun c j => s.W₂ c j - (η / (N : ℝ)) * ∑ i : Fin N, r i c * h i j
    b₂ := fun c => s.b₂ c - (η / (N : ℝ)) * ∑ i : Fin N, r i c }

/-- Explicit `Nat`-recursive two-layer `(M2)` SGD trajectory `t ↦ deadZoneTraj ... t`. -/
def deadZoneTraj (W : OrderKJetMotherWavelet) {N d m C : ℕ}
    (x : Fin N → (Fin d → ℝ)) (y : Fin N → Fin C) (Z_shift η : ℝ)
    (s₀ : M2TwoLayerState d m C) : ℕ → M2TwoLayerState d m C
  | 0 => s₀
  | t + 1 => deadZoneStep W x y Z_shift η (deadZoneTraj W x y Z_shift η s₀ t)

/-- **Shifted Dead-Zone Zero-Backprop Trajectory Paralysis Converse**:
Whenever initial shifted preactivations `(W₁_0 *ᵥ x_i)_j + b₁_0_j - Z_shift` land inside a flat dead
zone (`symSecant W.σ W.h = 0` and `W.σ = 0` on the dataset), for **every** `t : ℕ` along the explicit
`Nat`-recursive multiclass CE `(M2)` SGD trajectory (even for nonzero `W₂_0` and freely evolving `b₂(t)`),
`W₁(t) = W₁_0`, `b₁(t) = b₁_0`, `W₂(t) = W₂_0`, and the predictor collapses to the input-blind constant `b₂(t)`. -/
theorem shifted_dead_zone_zero_backprop_converse
    (W : OrderKJetMotherWavelet) {N d m C : ℕ}
    (x : Fin N → (Fin d → ℝ)) (y : Fin N → Fin C) (Z_shift η : ℝ)
    (W₁_0 : Matrix (Fin m) (Fin d) ℝ) (b₁_0 : Fin m → ℝ)
    (W₂_0 : Matrix (Fin C) (Fin m) ℝ) (b₂_0 : Fin C → ℝ)
    (hflat : ∀ (i : Fin N) (j : Fin m),
      symSecant W.σ W.h ((W₁_0 *ᵥ x i) j + b₁_0 j - Z_shift) = 0 ∧
        W.σ ((W₁_0 *ᵥ x i) j + b₁_0 j - Z_shift) = 0) :
    let traj := deadZoneTraj W x y Z_shift η ⟨W₁_0, b₁_0, W₂_0, b₂_0⟩
    ∀ t : ℕ,
      (traj t).W₁ = W₁_0 ∧ (traj t).b₁ = b₁_0 ∧ (traj t).W₂ = W₂_0 ∧
        (∀ (i : Fin N) (j : Fin m), W.σ (((traj t).W₁ *ᵥ x i) j + (traj t).b₁ j - Z_shift) = 0) ∧
        (∀ i : Fin N, shiftedTwoLayerLogits W Z_shift (traj t) (x i) = (traj t).b₂) := by
  intro traj
  have hfreeze : ∀ t : ℕ, (traj t).W₁ = W₁_0 ∧ (traj t).b₁ = b₁_0 ∧ (traj t).W₂ = W₂_0 := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ t ih =>
      rcases ih with ⟨hW₁, hb₁, hW₂⟩
      change (deadZoneStep W x y Z_shift η (traj t)).W₁ = W₁_0 ∧
        (deadZoneStep W x y Z_shift η (traj t)).b₁ = b₁_0 ∧
        (deadZoneStep W x y Z_shift η (traj t)).W₂ = W₂_0
      unfold deadZoneStep; dsimp only
      refine ⟨?_, ?_, ?_⟩
      · ext j k; rw [Matrix.of_apply, hW₁, hb₁]; simp [(hflat _ j).1]
      · ext j; rw [hW₁, hb₁]; simp [(hflat _ j).1]
      · ext c j; rw [Matrix.of_apply, hW₁, hb₁, hW₂]; simp [(hflat _ j).2]
  intro t
  obtain ⟨hW₁, hb₁, hW₂⟩ := hfreeze t
  have hact0 : ∀ (i : Fin N) (j : Fin m), W.σ (((traj t).W₁ *ᵥ x i) j + (traj t).b₁ j - Z_shift) = 0 :=
    fun i j => by rw [hW₁, hb₁]; exact (hflat i j).2
  refine ⟨hW₁, hb₁, hW₂, hact0, fun i => ?_⟩
  ext c; unfold shiftedTwoLayerLogits
  rw [show (fun j : Fin m => W.σ (((traj t).W₁ *ᵥ x i) j + (traj t).b₁ j - Z_shift)) = 0 by
    ext j; exact hact0 i j, Matrix.mulVec_zero, Pi.zero_apply, zero_add]

end
end Paper.Library.CoherentFitting.PillarNecessity.AntiMonopolyValleyIFF
