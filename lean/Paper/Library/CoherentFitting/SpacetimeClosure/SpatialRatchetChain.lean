module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetFlow
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.SpatialPullbackTransfer
public import Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain` — Arbitrary-Depth Spatial `RatchetFlowCocycle` Chain

Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0 admit`, `0` calculus / limits / `MeasureTheory`,
single-axiom `(M2)` provenance) arbitrary-depth heterogeneous-width spatial composition of
`RatchetFlowCocycle`:
1. **Section 1 — Arbitrary-Depth Spatial Cocycle Composition & Closure**:
   `spatialChainCocycle` composing depth-`L` spatial layers via `RatchetFlowCocycle.ofGramStepTo`
   and `RatchetFlowCocycle.chainCocycle`, plus `spatial_multilayer_ratchet_chain_closure`.
2. **Section 2 — Multilayer Data-Laplacian Transverse SNR Contraction & Converse**:
   `spatialLayerAct`, `spatialChainEval`, rectangular pair contraction, and
   `OrderKJetMotherWavelet.spatial_multilayer_laplacian_snr_chain` via `chain_closure`.
3. **Section 3 — Non-Trivial Concrete Heterogeneous-Width Witness (`L = 3` & Arbitrary `L`)**:
   `witnessChainState`, `witnessChainW0`, `witnessChainA`, `witnessChainE`, `witnessChainCocycle`,
   and `spatial_multilayer_concrete_witness`.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_add_le)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetFlow (opposite_label_bijection_collapse)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle
  (quadForm RelLower gram pairing posDef_of_quad_pos)
open Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle
  (RatchetState RatchetFlowCocycle gram_isHermitian pairing_add_right
    dispersion_ratio_contraction carrier_plus_shear_pairing_invariance)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Arbitrary-Depth Spatial `RatchetFlowCocycle` Composition & Closure -/

/-- Two-sided relative quadratic leakage bound `|uᵀ E u| ≤ ε uᵀ G u` on `ℝ^r`. -/
def RelQuadLeak {r : ℕ} (G E : Matrix (Fin r) (Fin r) ℝ) (ε : ℝ) : Prop :=
  ∀ u : Fin r → ℝ, |quadForm E u| ≤ ε * quadForm G u

/-- Compose a depth-`L` spatial `RatchetFlowCocycle` across heterogeneous widths `m : ℕ → ℕ`
from per-layer Gram ratchet steps via `RatchetFlowCocycle.ofGramStepTo` and
`RatchetFlowCocycle.chainCocycle`. -/
def spatialChainCocycle {r_task : ℕ} {m : ℕ → ℕ}
    (S : ∀ ℓ, RatchetState (m ℓ) r_task)
    (W_0 : ∀ ℓ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (A E : ℕ → Matrix (Fin r_task) (Fin r_task) ℝ) (α_sp ε_sp β_sp : ℕ → ℝ) (L : ℕ)
    (hpull : ∀ ℓ, ℓ < L → (S ℓ).V = (W_0 ℓ)ᵀ * (S (ℓ + 1)).V)
    (hgram : ∀ ℓ, ℓ < L → gram (S (ℓ + 1)).H_coh = A ℓ * gram (S ℓ).H_coh * (A ℓ)ᵀ + E ℓ)
    (hcong : ∀ ℓ, ℓ < L →
      RelLower (gram (S ℓ).H_coh) (A ℓ * gram (S ℓ).H_coh * (A ℓ)ᵀ) (1 + α_sp ℓ))
    (hleak : ∀ ℓ, ℓ < L → RelQuadLeak (gram (S ℓ).H_coh) (E ℓ) (ε_sp ℓ))
    (hρ : ∀ ℓ, ℓ < L → 0 < 1 + α_sp ℓ - ε_sp ℓ) (hβ : ∀ ℓ, ℓ < L → 0 ≤ β_sp ℓ)
    (hperp : ∀ ℓ, ℓ < L → (S (ℓ + 1)).norm_perp ≤ β_sp ℓ * (S ℓ).norm_perp) :
    RatchetFlowCocycle (S 0) (S L)
      (∏ ℓ ∈ Finset.range L, (1 + α_sp ℓ - ε_sp ℓ)) (∏ ℓ ∈ Finset.range L, β_sp ℓ) :=
  RatchetFlowCocycle.chainCocycle S (fun ℓ => 1 + α_sp ℓ - ε_sp ℓ) β_sp L fun ℓ hℓ =>
    RatchetFlowCocycle.ofGramStepTo (S ℓ) (S (ℓ + 1)) (W_0 ℓ) (A ℓ) (E ℓ)
      (α_sp ℓ) (ε_sp ℓ) (β_sp ℓ)
      (hpull ℓ hℓ) (hgram ℓ hℓ) (hcong ℓ hℓ) (hleak ℓ hℓ) (hρ ℓ hℓ) (hβ ℓ hℓ) (hperp ℓ hℓ)

/-- **Arbitrary-Depth Spatial Multilayer Ratchet Chain Closure**:
invokes `RatchetFlowCocycle.chain_closure` and `chainCocycle.carrier_annihilates` across arbitrary
depth `L : ℕ` and heterogeneous widths `m : ℕ → ℕ` (zero independence, zero LOO) to certify:
coherent Gram determinant elevation, scalar & Frobenius dispersion-to-volume contraction,
depth-`L` correlation-immune carrier annihilation, and per-layer `ℓ < L` carrier-plus-shear pairing
invariance with residual `Δ_res` isolation. -/
theorem spatial_multilayer_ratchet_chain_closure {r_task : ℕ} {m : ℕ → ℕ}
    (S : ∀ ℓ, RatchetState (m ℓ) r_task)
    (W_0 : ∀ ℓ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (A E : ℕ → Matrix (Fin r_task) (Fin r_task) ℝ) (α_sp ε_sp β_sp : ℕ → ℝ) (L : ℕ)
    (hpull : ∀ ℓ, ℓ < L → (S ℓ).V = (W_0 ℓ)ᵀ * (S (ℓ + 1)).V)
    (hgram : ∀ ℓ, ℓ < L → gram (S (ℓ + 1)).H_coh = A ℓ * gram (S ℓ).H_coh * (A ℓ)ᵀ + E ℓ)
    (hcong : ∀ ℓ, ℓ < L →
      RelLower (gram (S ℓ).H_coh) (A ℓ * gram (S ℓ).H_coh * (A ℓ)ᵀ) (1 + α_sp ℓ))
    (hleak : ∀ ℓ, ℓ < L → RelQuadLeak (gram (S ℓ).H_coh) (E ℓ) (ε_sp ℓ))
    (hρ : ∀ ℓ, ℓ < L → 0 < 1 + α_sp ℓ - ε_sp ℓ) (hβ : ∀ ℓ, ℓ < L → 0 ≤ β_sp ℓ)
    (hperp : ∀ ℓ, ℓ < L → (S (ℓ + 1)).norm_perp ≤ β_sp ℓ * (S ℓ).norm_perp) :
    let Fc := spatialChainCocycle S W_0 A E α_sp ε_sp β_sp L
      hpull hgram hcong hleak hρ hβ hperp
    (∏ ℓ ∈ Finset.range L, (1 + α_sp ℓ - ε_sp ℓ)) ^ r_task * (gram (S 0).H_coh).det ≤
      (gram (S L).H_coh).det ∧
    (S L).norm_perp / (gram (S L).H_coh).det ≤
      (∏ ℓ ∈ Finset.range L, β_sp ℓ / (1 + α_sp ℓ - ε_sp ℓ) ^ r_task) *
        ((S 0).norm_perp / (gram (S 0).H_coh).det) ∧
    frobSq (S L).H_perp / (gram (S L).H_coh).det ≤
      (∏ ℓ ∈ Finset.range L, β_sp ℓ / (1 + α_sp ℓ - ε_sp ℓ) ^ r_task) *
        ((S 0).norm_perp / (gram (S 0).H_coh).det) ∧
    pairing (S L).V (Fc.W_0 * (S 0).H_perp) = 0 ∧
    (∀ {k : ℕ} (U_0L : Matrix (Fin (m L)) (Fin k) ℝ) (Q_0 : Matrix (Fin (m 0)) (Fin k) ℝ),
      (∀ j : Fin r_task, Q_0ᵀ *ᵥ (fun i => (S 0).H_perp i j) = 0) →
      pairing (S L).V ((Fc.W_0 + U_0L * Q_0ᵀ) * (S 0).H) =
        pairing (S L).V ((Fc.W_0 + U_0L * Q_0ᵀ) * (S 0).H_coh)) ∧
    (∀ ℓ, ℓ < L → ∀ {k : ℕ} (U_coh : Matrix (Fin (m (ℓ + 1))) (Fin k) ℝ)
      (Q : Matrix (Fin (m ℓ)) (Fin k) ℝ) (Δ_res : Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ),
      (∀ j : Fin r_task, Qᵀ *ᵥ (fun i => (S ℓ).H_perp i j) = 0) →
      pairing (S (ℓ + 1)).V ((W_0 ℓ + U_coh * Qᵀ) * (S ℓ).H) =
        pairing (S (ℓ + 1)).V ((W_0 ℓ + U_coh * Qᵀ) * (S ℓ).H_coh) ∧
      pairing (S (ℓ + 1)).V ((W_0 ℓ + U_coh * Qᵀ + Δ_res) * (S ℓ).H) =
        pairing (S (ℓ + 1)).V ((W_0 ℓ + U_coh * Qᵀ) * (S ℓ).H_coh) +
          pairing (S (ℓ + 1)).V (Δ_res * (S ℓ).H)) := by
  intro Fc
  have hchain := RatchetFlowCocycle.chain_closure S (fun ℓ => 1 + α_sp ℓ - ε_sp ℓ) β_sp L
    fun ℓ hℓ => RatchetFlowCocycle.ofGramStepTo (S ℓ) (S (ℓ + 1)) (W_0 ℓ) (A ℓ) (E ℓ)
      (α_sp ℓ) (ε_sp ℓ) (β_sp ℓ)
      (hpull ℓ hℓ) (hgram ℓ hℓ) (hcong ℓ hℓ) (hleak ℓ hℓ) (hρ ℓ hℓ) (hβ ℓ hℓ) (hperp ℓ hℓ)
  refine ⟨hchain.1, hchain.2.1, hchain.2.2, Fc.carrier_annihilates,
    fun {k} U_0L Q_0 hQ0 => Fc.carrier_pairing_invariant U_0L Q_0 hQ0,
    fun ℓ hℓ {k} U_coh Q Δ_res hQ => ?_⟩
  have hpair : pairing (S (ℓ + 1)).V ((W_0 ℓ + U_coh * Qᵀ) * (S ℓ).H) =
      pairing (S (ℓ + 1)).V ((W_0 ℓ + U_coh * Qᵀ) * (S ℓ).H_coh) :=
    carrier_plus_shear_pairing_invariance (S ℓ).V (S (ℓ + 1)).V (W_0 ℓ) U_coh Q
      (S ℓ).H_coh (S ℓ).H_perp (hpull ℓ hℓ) (S ℓ).dual_annihilates hQ
  exact ⟨hpair, by rw [Matrix.add_mul (W_0 ℓ + U_coh * Qᵀ) Δ_res (S ℓ).H, pairing_add_right, hpair]⟩

/-! ## Section 2 — Multilayer Data-Laplacian Transverse SNR Contraction & Collapse -/

/-- Single spatial `(M2)` layer map `h ↦ W.σ ((W_0 + U_coh * Qᵀ + Δ_res) *ᵥ h + b_t)`
between heterogeneous widths `m₁ → m₂`. -/
def spatialLayerAct (W : OrderKJetMotherWavelet) {m₁ m₂ r_task : ℕ}
    (W_0 Δ_res : Matrix (Fin m₂) (Fin m₁) ℝ) (U_coh : Matrix (Fin m₂) (Fin r_task) ℝ)
    (Q : Matrix (Fin m₁) (Fin r_task) ℝ) (b_t : Fin m₂ → ℝ) (h : Fin m₁ → ℝ) : Fin m₂ → ℝ :=
  fun i => W.σ (((W_0 + U_coh * Qᵀ + Δ_res) *ᵥ h) i + b_t i)

/-- Depth-`ℓ` spatial `(M2)` feature map across heterogeneous widths `m : ℕ → ℕ`. -/
def spatialChainEval (W : OrderKJetMotherWavelet) {m : ℕ → ℕ} {r_task : ℕ}
    (W_0 Δ_res : ∀ ℓ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (U_coh : ∀ ℓ, Matrix (Fin (m (ℓ + 1))) (Fin r_task) ℝ)
    (Q : ∀ ℓ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ) (b_t : ∀ ℓ, Fin (m (ℓ + 1)) → ℝ)
    (h₀ : Fin (m 0) → ℝ) : ∀ ℓ : ℕ, Fin (m ℓ) → ℝ
  | 0 => h₀
  | ℓ + 1 => spatialLayerAct W (W_0 ℓ) (Δ_res ℓ) (U_coh ℓ) (Q ℓ) (b_t ℓ)
      (spatialChainEval W W_0 Δ_res U_coh Q b_t h₀ ℓ)

private lemma data_laplacian_pair_contraction_rect (W : OrderKJetMotherWavelet) {m₁ m₂ r_task : ℕ}
    (W_0 Δ_res : Matrix (Fin m₂) (Fin m₁) ℝ) (U_coh : Matrix (Fin m₂) (Fin r_task) ℝ)
    (Q : Matrix (Fin m₁) (Fin r_task) ℝ) (b_t : Fin m₂ → ℝ) {σ_hid B_res : ℝ} (hBres : 0 ≤ B_res)
    (hop : ∀ u : Fin m₁ → ℝ, vecNorm (W_0 *ᵥ u) ≤ 4 * σ_hid * vecNorm u)
    (hres : frobSq Δ_res ≤ B_res ^ 2) (h₁ h₂ : Fin m₁ → ℝ) (hker : Qᵀ *ᵥ (h₁ - h₂) = 0) :
    let f := spatialLayerAct W W_0 Δ_res U_coh Q b_t
    let c_trans : ℝ := W.L_σ * (4 * σ_hid + B_res)
    (U_coh * Qᵀ) *ᵥ (h₁ - h₂) = 0 ∧
    vecNormSq (f h₁ - f h₂) ≤ c_trans ^ 2 * vecNormSq (h₁ - h₂) := by
  intro f c_trans
  let W_t : Matrix (Fin m₂) (Fin m₁) ℝ := W_0 + U_coh * Qᵀ + Δ_res
  have hU0 : (U_coh * Qᵀ) *ᵥ (h₁ - h₂) = 0 := by rw [← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero]
  have hlip_sq : vecNormSq (f h₁ - f h₂) ≤ W.L_σ ^ 2 * vecNormSq (W_t *ᵥ (h₁ - h₂)) := by
    unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    have hl := W.hσ_lip ((W_t *ᵥ h₁) i + b_t i) ((W_t *ᵥ h₂) i + b_t i)
    rw [show ((W_t *ᵥ h₁) i + b_t i) - ((W_t *ᵥ h₂) i + b_t i) = (W_t *ᵥ (h₁ - h₂)) i by
      rw [Matrix.mulVec_sub, Pi.sub_apply]; ring] at hl
    have hp := pow_le_pow_left₀ (abs_nonneg _) hl 2; rwa [sq_abs, mul_pow, sq_abs] at hp
  have hW_vn : vecNorm (W_t *ᵥ (h₁ - h₂)) ≤ (4 * σ_hid + B_res) * vecNorm (h₁ - h₂) := by
    have hsplit : W_t *ᵥ (h₁ - h₂) = W_0 *ᵥ (h₁ - h₂) + Δ_res *ᵥ (h₁ - h₂) := by
      dsimp [W_t]; rw [Matrix.add_mulVec, Matrix.add_mulVec, hU0, add_zero]
    have hres_op : vecNorm (Δ_res *ᵥ (h₁ - h₂)) ≤ B_res * vecNorm (h₁ - h₂) :=
      (mat_mulVec_norm_le_frob Δ_res (h₁ - h₂)).trans (mul_le_mul_of_nonneg_right
        ((Real.sqrt_le_sqrt hres).trans_eq (Real.sqrt_sq hBres)) (vecNorm_nonneg _))
    rw [hsplit]; linarith [vecNorm_add_le (W_0 *ᵥ (h₁ - h₂)) (Δ_res *ᵥ (h₁ - h₂)), hop (h₁ - h₂)]
  have hW_sq : vecNormSq (W_t *ᵥ (h₁ - h₂)) ≤ (4 * σ_hid + B_res) ^ 2 * vecNormSq (h₁ - h₂) := by
    rw [← sq_vecNorm, ← sq_vecNorm (h₁ - h₂), ← mul_pow]; exact pow_le_pow_left₀ (vecNorm_nonneg _) hW_vn 2
  exact ⟨hU0, hlip_sq.trans ((mul_le_mul_of_nonneg_left hW_sq (sq_nonneg _)).trans_eq (by dsimp [c_trans]; ring))⟩

/-- **Arbitrary-Depth Multilayer Data-Laplacian SNR Chain** (pure `(M2)`, heterogeneous widths):
lifts `spatial_data_laplacian_snr_dichotomy` across depth `L : ℕ` via `RatchetFlowCocycle.chain_closure`,
proving coherent Gram elevation, per-layer and depth-`L` transverse Dirichlet & inverse-SNR
contraction by `∏ ℓ < L, c_trans ℓ ^ 2 / ρ_sp ℓ ^ r_task`, and depth-`L` opposite-label collapse. -/
theorem OrderKJetMotherWavelet.spatial_multilayer_laplacian_snr_chain
    (W : OrderKJetMotherWavelet) {r_task : ℕ} {m : ℕ → ℕ} (L : ℕ)
    (W_0 Δ_res : ∀ ℓ, Matrix (Fin (m (ℓ + 1))) (Fin (m ℓ)) ℝ)
    (U_coh : ∀ ℓ, Matrix (Fin (m (ℓ + 1))) (Fin r_task) ℝ)
    (Q : ∀ ℓ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ) (b_t : ∀ ℓ, Fin (m (ℓ + 1)) → ℝ)
    {σ_hid B_res : ℕ → ℝ} (hBres : ∀ ℓ, ℓ < L → 0 ≤ B_res ℓ)
    (hop : ∀ ℓ, ℓ < L → ∀ u : Fin (m ℓ) → ℝ, vecNorm (W_0 ℓ *ᵥ u) ≤ 4 * σ_hid ℓ * vecNorm u)
    (hres : ∀ ℓ, ℓ < L → frobSq (Δ_res ℓ) ≤ (B_res ℓ) ^ 2)
    (S : ∀ ℓ, RatchetState (m ℓ) r_task) (ρ_sp β_sp : ℕ → ℝ)
    (F : ∀ ℓ, ℓ < L → RatchetFlowCocycle (S ℓ) (S (ℓ + 1)) (ρ_sp ℓ) (β_sp ℓ))
    (hFW : ∀ ℓ (hℓ : ℓ < L), (F ℓ hℓ).W_0 = W_0 ℓ) :
    let c_trans : ℕ → ℝ := fun ℓ => W.L_σ * (4 * σ_hid ℓ + B_res ℓ)
    let eval := spatialChainEval W W_0 Δ_res U_coh Q b_t
    let Fc := RatchetFlowCocycle.chainCocycle S ρ_sp β_sp L F
    ((∏ ℓ ∈ Finset.range L, ρ_sp ℓ) ^ r_task * (gram (S 0).H_coh).det ≤ (gram (S L).H_coh).det ∧
      (∀ ℓ, ℓ < L → pairing (S (ℓ + 1)).V (W_0 ℓ * (S ℓ).H_perp) = 0) ∧
      pairing (S L).V (Fc.W_0 * (S 0).H_perp) = 0) ∧
    (∀ {N : ℕ} (h_samp : Fin N → Fin (m 0) → ℝ) (w_edge : Fin N → Fin N → ℝ),
      (∀ s s' : Fin N, 0 ≤ w_edge s s') →
      let h_layer : ∀ ℓ : ℕ, Fin N → Fin (m ℓ) → ℝ := fun ℓ s => eval (h_samp s) ℓ
      (∀ ℓ, ℓ < L → ∀ s s' : Fin N, w_edge s s' ≠ 0 →
        (Q ℓ)ᵀ *ᵥ (h_layer ℓ s - h_layer ℓ s') = 0) →
      let E_dir : ℕ → ℝ := fun ℓ =>
        ∑ s : Fin N, ∑ s' : Fin N, w_edge s s' * vecNormSq (h_layer ℓ s - h_layer ℓ s')
      (∀ ℓ, ℓ < L →
        (∀ s s' : Fin N, w_edge s s' ≠ 0 →
          (U_coh ℓ * (Q ℓ)ᵀ) *ᵥ (h_layer ℓ s - h_layer ℓ s') = 0) ∧
        E_dir (ℓ + 1) ≤ c_trans ℓ ^ 2 * E_dir ℓ) ∧
      E_dir L ≤ (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) * E_dir 0 ∧
      E_dir L / (gram (S L).H_coh).det ≤
        (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2 / ρ_sp ℓ ^ r_task) *
          (E_dir 0 / (gram (S 0).H_coh).det)) ∧
    (∀ {N : ℕ} (π : Fin N ≃ Fin N) (h_samp : Fin N → Fin (m 0) → ℝ)
      (y_cols : Fin r_task → Fin N → ℝ),
      (∀ a : Fin r_task, ∀ s : Fin N, y_cols a (π s) = -y_cols a s) →
      (∀ a : Fin r_task, ∀ s : Fin N, |y_cols a s| ≤ 1) →
      let h_L : Fin N → Fin (m L) → ℝ := fun s => eval (h_samp s) L
      let C_L : Matrix (Fin (m L)) (Fin r_task) ℝ :=
        Matrix.of fun i a => (∑ s : Fin N, y_cols a s • h_L s) i
      (∀ a : Fin r_task,
        vecNorm (∑ s : Fin N, y_cols a s • h_L s) ≤
          (1 / 2 : ℝ) * ∑ s : Fin N, vecNorm (h_L s - h_L (π s))) ∧
      ((∀ s : Fin N, h_samp (π s) = h_samp s) →
        C_L = 0 ∧ (1 ≤ r_task → ¬ (gram C_L).PosDef))) := by
  intro c_trans eval Fc
  have hcc := RatchetFlowCocycle.chain_closure S ρ_sp β_sp L F
  refine ⟨⟨hcc.1, fun ℓ hℓ => ?_, Fc.carrier_annihilates⟩, ?_, ?_⟩
  · rw [← hFW ℓ hℓ]; exact (F ℓ hℓ).carrier_annihilates
  · intro N h_samp w_edge hw_nn h_layer hker_dir E_dir
    have hstep : ∀ ℓ, ℓ < L →
        (∀ s s' : Fin N, w_edge s s' ≠ 0 →
          (U_coh ℓ * (Q ℓ)ᵀ) *ᵥ (h_layer ℓ s - h_layer ℓ s') = 0) ∧
        E_dir (ℓ + 1) ≤ c_trans ℓ ^ 2 * E_dir ℓ := by
      intro ℓ hℓ
      have hpair : ∀ s s' : Fin N, w_edge s s' ≠ 0 →
          (U_coh ℓ * (Q ℓ)ᵀ) *ᵥ (h_layer ℓ s - h_layer ℓ s') = 0 ∧
          vecNormSq (h_layer (ℓ + 1) s - h_layer (ℓ + 1) s') ≤
            c_trans ℓ ^ 2 * vecNormSq (h_layer ℓ s - h_layer ℓ s') := fun s s' hne =>
        data_laplacian_pair_contraction_rect W (W_0 ℓ) (Δ_res ℓ) (U_coh ℓ) (Q ℓ) (b_t ℓ)
          (hBres ℓ hℓ) (hop ℓ hℓ) (hres ℓ hℓ) (h_layer ℓ s) (h_layer ℓ s') (hker_dir ℓ hℓ s s' hne)
      refine ⟨fun s s' hne => (hpair s s' hne).1, ?_⟩
      dsimp [E_dir]; simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => ?_
      by_cases hw0 : w_edge s s' = 0
      · simp [hw0]
      · exact (mul_le_mul_of_nonneg_left (hpair s s' hw0).2 (hw_nn s s')).trans_eq (by ring)
    have hcum : ∀ K, K ≤ L → E_dir K ≤ (∏ ℓ ∈ Finset.range K, c_trans ℓ ^ 2) * E_dir 0 := by
      intro K; induction K with
      | zero => intro _; simp
      | succ K ih =>
          intro hK; have hKL : K < L := Nat.lt_of_succ_le hK
          calc E_dir (K + 1) ≤ c_trans K ^ 2 * E_dir K := (hstep K hKL).2
            _ ≤ c_trans K ^ 2 * ((∏ ℓ ∈ Finset.range K, c_trans ℓ ^ 2) * E_dir 0) :=
                mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hKL)) (sq_nonneg _)
            _ = (∏ ℓ ∈ Finset.range (K + 1), c_trans ℓ ^ 2) * E_dir 0 := by
                rw [Finset.prod_range_succ]; ring
    have hE_L := hcum L le_rfl
    have hE0_nn : 0 ≤ E_dir 0 := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun s' _ =>
      mul_nonneg (hw_nn s s') (vecNormSq_nonneg _)
    have hdisp := dispersion_ratio_contraction (S 0).coh_posDef (gram_isHermitian (S L).H_coh)
      Fc.rho_pos Fc.coh_relLower (Finset.prod_nonneg fun _ _ => sq_nonneg _) hE0_nn hE_L
    have hprod : (∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2) / (∏ ℓ ∈ Finset.range L, ρ_sp ℓ) ^ r_task =
        ∏ ℓ ∈ Finset.range L, c_trans ℓ ^ 2 / ρ_sp ℓ ^ r_task := by
      rw [← Finset.prod_pow, Finset.prod_div_distrib]
    rw [hprod] at hdisp; exact ⟨hstep, hE_L, hdisp⟩
  · intro N π h_samp y_cols hy_opp hy_bdd h_L C_L
    have hbij : ∀ a : Fin r_task,
        vecNorm (∑ s : Fin N, y_cols a s • h_L s) ≤
          (1 / 2 : ℝ) * ∑ s : Fin N, vecNorm (h_L s - h_L (π s)) ∧
        ((∀ s : Fin N, h_L (π s) = h_L s) → ∑ s : Fin N, y_cols a s • h_L s = 0) :=
      fun a => opposite_label_bijection_collapse π h_L (y_cols a) (hy_opp a) (hy_bdd a)
    refine ⟨fun a => (hbij a).1, fun hsame => ?_⟩
    have hC0 : C_L = 0 := by
      ext i a
      have ha : ∑ s : Fin N, y_cols a s • h_L s = 0 :=
        (hbij a).2 fun s => by dsimp [h_L]; rw [hsame s]
      dsimp only [C_L]; simp only [Matrix.of_apply]; rw [ha]; rfl
    refine ⟨hC0, fun hr hpd => ?_⟩
    rw [hC0] at hpd
    let e0 : Fin r_task → ℝ := fun _ => 1
    have he0 : e0 ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hr⟩)
    have hpos := hpd.dotProduct_mulVec_pos he0
    have hz : gram (0 : Matrix (Fin (m L)) (Fin r_task) ℝ) *ᵥ e0 = 0 := by simp [gram]
    rw [hz, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

/-! ## Section 3 — Concrete Non-Trivial Heterogeneous-Width Witness (`L = 3` & Arbitrary `L`) -/

private lemma sum_fin_add_two_eq {n : ℕ} (k : ℕ) (hk : k < n + 2) (f : Fin (n + 2) → ℝ)
    (hf : ∀ i : Fin (n + 2), (i : ℕ) ≠ k → f i = 0) : ∑ i : Fin (n + 2), f i = f ⟨k, hk⟩ := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · intro i _ hi; exact hf i (fun h => hi (Fin.ext h))
  · simp

/-- Heterogeneous-width `(ℓ + 2, 1)` ratchet state (`H_coh = 4^ℓ e₀`, `H_perp = (1/2)^ℓ e₁`). -/
def witnessChainState (ℓ : ℕ) : RatchetState (ℓ + 2) 1 where
  H_coh := Matrix.of fun i _ => if (i : ℕ) = 0 then (4 : ℝ) ^ ℓ else 0
  H_perp := Matrix.of fun i _ => if (i : ℕ) = 1 then (1 / 2 : ℝ) ^ ℓ else 0
  V := Matrix.of fun i _ => if (i : ℕ) = 0 then (1 : ℝ) else 0
  norm_perp := (1 / 4 : ℝ) ^ ℓ
  coh_posDef := posDef_of_quad_pos (gram_isHermitian _) fun u hne => by
    have hu0 : u 0 ≠ 0 := fun h0 => hne (funext fun i => by fin_cases i; exact h0)
    have hq : u ⬝ᵥ (gram (Matrix.of fun (i : Fin (ℓ + 2)) (_ : Fin 1) =>
        if (i : ℕ) = 0 then (4 : ℝ) ^ ℓ else 0) *ᵥ u) = (16 : ℝ) ^ ℓ * (u 0) ^ 2 := by
      unfold gram; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply]
      rw [sum_fin_add_two_eq 0 (by omega) _ fun x hx => by simp only [hx, ↓reduceIte, mul_zero]]
      simp only [↓reduceIte, ← mul_pow]; norm_num; ring
    rw [hq]; exact mul_pos (pow_pos (by norm_num) ℓ) (sq_pos_of_ne_zero hu0)
  dual_annihilates := by
    ext a b; fin_cases a; fin_cases b; unfold pairing
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by by_cases h : (i : ℕ) = 0 <;> simp [h]
  perp_frob_le := by
    unfold frobSq; simp only [Fin.sum_univ_one, Matrix.of_apply]
    rw [sum_fin_add_two_eq 1 (by omega) _ fun i hi => by
      simp only [hi, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]]
    simp only [↓reduceIte]; rw [← pow_mul, mul_comm ℓ 2, pow_mul]; norm_num
  norm_perp_nonneg := by positivity

/-- Heterogeneous-width carrier `W_0 ℓ : ℝ^(ℓ + 2) → ℝ^(ℓ + 3)` along `e₀`. -/
def witnessChainW0 (ℓ : ℕ) : Matrix (Fin (ℓ + 3)) (Fin (ℓ + 2)) ℝ :=
  Matrix.of fun i j => if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (1 : ℝ) else 0

/-- Coherent multiplier `[[3]]` (`1 + α_sp = 9`) and leakage `[[7 * 16^ℓ]]` (`ε_sp = 7`). -/
def witnessChainA : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => (3 : ℝ)

/-- Non-zero coherent relative leakage `[[7 * 16^ℓ]]` (`ε_sp = 7`, net gain `9 - 7 = 2`). -/
def witnessChainE (ℓ : ℕ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ => (7 : ℝ) * (16 : ℝ) ^ ℓ

/-- Coherent shear direction `e₀`, shear matrix `1`, and sample pair `(e₁, -e₁)`. -/
def witnessQ (ℓ : ℕ) : Matrix (Fin (ℓ + 2)) (Fin 1) ℝ :=
  Matrix.of fun i _ => if (i : ℕ) = 0 then 1 else 0

/-- Rank-1 coherent shear matrix `1_{ℓ+3, 1}` for the Data-Laplacian witness. -/
def witnessU (ℓ : ℕ) : Matrix (Fin (ℓ + 3)) (Fin 1) ℝ := Matrix.of fun _ _ => (1 : ℝ)

/-- Opposite-coordinate Data-Laplacian sample pair `(e₁, -e₁)` in `ker (witnessQ 0)ᵀ`. -/
def witnessSamp : Fin 2 → Fin 2 → ℝ :=
  fun s i => if (i : ℕ) = 1 then (if s = 0 then 1 else -1) else 0

private lemma witnessChain_gram_eq (ℓ : ℕ) :
    gram (witnessChainState ℓ).H_coh = Matrix.of fun _ _ => (16 : ℝ) ^ ℓ := by
  ext a b; fin_cases a; fin_cases b; unfold gram witnessChainState
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [sum_fin_add_two_eq 0 (by omega) _ fun i hi => by simp only [hi, ↓reduceIte, mul_zero]]
  simp only [↓reduceIte, ← mul_pow]; norm_num

private lemma witnessChain_W0_op (ℓ : ℕ) (u : Fin (ℓ + 2) → ℝ) :
    vecNorm (witnessChainW0 ℓ *ᵥ u) ≤ 4 * (1 : ℝ) * vecNorm u := by
  have hfrob : frobSq (witnessChainW0 ℓ) ≤ (4 : ℝ) ^ 2 := by
    unfold frobSq; simp only [witnessChainW0, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · rw [sum_fin_add_two_eq 0 (by omega) _ fun j hj => by
        simp only [hj, and_false, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]]
      norm_num
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by
        simp only [show (i : ℕ) ≠ 0 from fun h => hi (Fin.ext h), false_and, ↓reduceIte, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    · simp
  exact (mat_mulVec_norm_le_frob (witnessChainW0 ℓ) u).trans ((mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt hfrob).trans_eq (Real.sqrt_sq (by norm_num))) (vecNorm_nonneg u)).trans_eq (by ring))

/-- Verification of all per-layer Gram ratchet step hypotheses for `witnessChainState`. -/
lemma witnessChain_steps (ℓ : ℕ) :
    (witnessChainState ℓ).V = (witnessChainW0 ℓ)ᵀ * (witnessChainState (ℓ + 1)).V ∧
    gram (witnessChainState (ℓ + 1)).H_coh =
      witnessChainA * gram (witnessChainState ℓ).H_coh * witnessChainAᵀ + witnessChainE ℓ ∧
    RelLower (gram (witnessChainState ℓ).H_coh)
      (witnessChainA * gram (witnessChainState ℓ).H_coh * witnessChainAᵀ) (1 + 8) ∧
    (∀ u : Fin 1 → ℝ,
      |quadForm (witnessChainE ℓ) u| ≤ 7 * quadForm (gram (witnessChainState ℓ).H_coh) u) ∧
    (0 : ℝ) < 1 + 8 - 7 ∧ (0 : ℝ) ≤ 1 / 4 ∧
    (witnessChainState (ℓ + 1)).norm_perp ≤ (1 / 4 : ℝ) * (witnessChainState ℓ).norm_perp := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, ?_⟩
  · ext j k; fin_cases k; simp only [witnessChainState, witnessChainW0, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply]
    rw [sum_fin_add_two_eq 0 (by omega) _ fun i hi => by simp only [hi, false_and, ↓reduceIte, mul_zero]]
    simp
  · rw [witnessChain_gram_eq (ℓ + 1), witnessChain_gram_eq ℓ]; ext a b; fin_cases a; fin_cases b
    simp only [witnessChainA, witnessChainE, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one]; rw [pow_succ]; ring
  · intro u; rw [witnessChain_gram_eq ℓ]; unfold quadForm witnessChainA
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_one]; exact le_of_eq (by ring)
  · intro u; rw [witnessChain_gram_eq ℓ]; unfold quadForm witnessChainE
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_one]
    have hnn : 0 ≤ 7 * (16 : ℝ) ^ ℓ * (u 0) ^ 2 := by positivity
    rw [show u 0 * (7 * (16 : ℝ) ^ ℓ * u 0) = 7 * (16 : ℝ) ^ ℓ * (u 0) ^ 2 by ring,
      abs_of_nonneg hnn]; exact le_of_eq (by ring)
  · dsimp [witnessChainState]; rw [pow_succ]; exact le_of_eq (by ring)

/-- Concrete arbitrary-depth heterogeneous-width witness `RatchetFlowCocycle` via `spatialChainCocycle`. -/
def witnessChainCocycle (L : ℕ) :
    RatchetFlowCocycle (witnessChainState 0) (witnessChainState L)
      (∏ _ℓ ∈ Finset.range L, ((1 : ℝ) + 8 - 7)) (∏ _ℓ ∈ Finset.range L, (1 / 4 : ℝ)) :=
  spatialChainCocycle witnessChainState witnessChainW0 (fun _ => witnessChainA) witnessChainE
    (fun _ => 8) (fun _ => 7) (fun _ => 1 / 4) L
    (fun ℓ _ => (witnessChain_steps ℓ).1) (fun ℓ _ => (witnessChain_steps ℓ).2.1)
    (fun ℓ _ => (witnessChain_steps ℓ).2.2.1) (fun ℓ _ => (witnessChain_steps ℓ).2.2.2.1)
    (fun ℓ _ => (witnessChain_steps ℓ).2.2.2.2.1)
    (fun ℓ _ => (witnessChain_steps ℓ).2.2.2.2.2.1)
    (fun ℓ _ => (witnessChain_steps ℓ).2.2.2.2.2.2)

private lemma witnessChain_closure_L (L : ℕ) :
    (2 : ℝ) ^ L * (gram (witnessChainState 0).H_coh).det ≤ (gram (witnessChainState L).H_coh).det ∧
    (witnessChainState L).norm_perp / (gram (witnessChainState L).H_coh).det ≤
      (1 / 8 : ℝ) ^ L * ((witnessChainState 0).norm_perp / (gram (witnessChainState 0).H_coh).det) ∧
    frobSq (witnessChainState L).H_perp / (gram (witnessChainState L).H_coh).det ≤
      (1 / 8 : ℝ) ^ L * ((witnessChainState 0).norm_perp / (gram (witnessChainState 0).H_coh).det) ∧
    pairing (witnessChainState L).V
      ((witnessChainCocycle L).W_0 * (witnessChainState 0).H_perp) = 0 := by
  have hcl := spatial_multilayer_ratchet_chain_closure witnessChainState witnessChainW0
    (fun _ => witnessChainA) witnessChainE (fun _ => 8) (fun _ => 7) (fun _ => 1 / 4) L
    (fun ℓ _ => (witnessChain_steps ℓ).1) (fun ℓ _ => (witnessChain_steps ℓ).2.1)
    (fun ℓ _ => (witnessChain_steps ℓ).2.2.1) (fun ℓ _ => (witnessChain_steps ℓ).2.2.2.1)
    (fun ℓ _ => (witnessChain_steps ℓ).2.2.2.2.1)
    (fun ℓ _ => (witnessChain_steps ℓ).2.2.2.2.2.1)
    (fun ℓ _ => (witnessChain_steps ℓ).2.2.2.2.2.2)
  have hprod2 : (∏ _ℓ ∈ Finset.range L, ((1 : ℝ) + 8 - 7)) = (2 : ℝ) ^ L := by
    rw [Finset.prod_congr rfl (fun _ _ => show (1 : ℝ) + 8 - 7 = 2 by norm_num)]; simp
  have hprod8 : (∏ _ℓ ∈ Finset.range L, (1 / 4 : ℝ) / ((1 : ℝ) + 8 - 7) ^ 1) = (1 / 8 : ℝ) ^ L := by
    rw [Finset.prod_congr rfl (fun _ _ => show (1 / 4 : ℝ) / ((1 : ℝ) + 8 - 7) ^ 1 = 1 / 8 by norm_num)]
    simp
  have hd := hcl.1; have hn := hcl.2.1; have hf := hcl.2.2.1
  rw [hprod2, pow_one] at hd; rw [hprod8] at hn hf; exact ⟨hd, hn, hf, hcl.2.2.2.1⟩

private def witnessDir (W : OrderKJetMotherWavelet) (ℓ : ℕ) : ℝ :=
  ∑ s : Fin 2, ∑ s' : Fin 2,
    vecNormSq (spatialChainEval W (m := fun ℓ => ℓ + 2) witnessChainW0 (fun _ => 0) witnessU
      witnessQ (fun _ => 0) (witnessSamp s) ℓ -
      spatialChainEval W (m := fun ℓ => ℓ + 2) witnessChainW0 (fun _ => 0) witnessU
        witnessQ (fun _ => 0) (witnessSamp s') ℓ)

private lemma witnessChain_laplacian_snr (W : OrderKJetMotherWavelet) (L : ℕ) :
    witnessDir W L / (gram (witnessChainState L).H_coh).det ≤
      ((W.L_σ * 4) ^ 2 / 2) ^ L *
        (witnessDir W 0 / (gram (witnessChainState 0).H_coh).det) := by
  let hF : ∀ ℓ, ℓ < L →
      RatchetFlowCocycle (witnessChainState ℓ) (witnessChainState (ℓ + 1)) 2 (1 / 4) :=
    fun ℓ _ => RatchetFlowCocycle.reparam (by norm_num) rfl
      (RatchetFlowCocycle.ofGramStepTo (witnessChainState ℓ) (witnessChainState (ℓ + 1))
        (witnessChainW0 ℓ) witnessChainA (witnessChainE ℓ) 8 7 (1 / 4)
        (witnessChain_steps ℓ).1 (witnessChain_steps ℓ).2.1 (witnessChain_steps ℓ).2.2.1
        (witnessChain_steps ℓ).2.2.2.1 (witnessChain_steps ℓ).2.2.2.2.1
        (witnessChain_steps ℓ).2.2.2.2.2.1 (witnessChain_steps ℓ).2.2.2.2.2.2)
  have hsnr := OrderKJetMotherWavelet.spatial_multilayer_laplacian_snr_chain W
    (m := fun ℓ => ℓ + 2) L witnessChainW0 (fun _ => 0) witnessU witnessQ (fun _ => 0)
    (σ_hid := fun _ => 1) (B_res := fun _ => 0)
    (fun _ _ => le_rfl) (fun ℓ _ u => witnessChain_W0_op ℓ u)
    (fun _ _ => by simp [frobSq]) witnessChainState (fun _ => 2) (fun _ => 1 / 4) hF
    (fun _ _ => rfl)
  have hz : ∀ ℓ : ℕ, ∀ s : Fin 2,
      spatialChainEval W (m := fun ℓ => ℓ + 2) witnessChainW0 (fun _ => 0) witnessU witnessQ
        (fun _ => 0) (witnessSamp s) ℓ 0 =
      spatialChainEval W (m := fun ℓ => ℓ + 2) witnessChainW0 (fun _ => 0) witnessU witnessQ
        (fun _ => 0) (witnessSamp 0) ℓ 0 := by
    intro ℓ; induction ℓ with
    | zero => intro s; simp [spatialChainEval, witnessSamp]
    | succ ℓ ih =>
        intro s
        have hker : (witnessQ ℓ)ᵀ *ᵥ
            (spatialChainEval W (m := fun ℓ => ℓ + 2) witnessChainW0 (fun _ => 0) witnessU
              witnessQ (fun _ => 0) (witnessSamp s) ℓ -
             spatialChainEval W (m := fun ℓ => ℓ + 2) witnessChainW0 (fun _ => 0) witnessU
              witnessQ (fun _ => 0) (witnessSamp 0) ℓ) = 0 := by
          ext k; fin_cases k; simp only [witnessQ, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply, Matrix.of_apply, Pi.sub_apply]
          rw [sum_fin_add_two_eq 0 (by omega) _ fun i hi => by simp only [hi, ↓reduceIte, zero_mul]]
          simp [ih s]
        have hU : (witnessU ℓ * (witnessQ ℓ)ᵀ) *ᵥ
            spatialChainEval W (m := fun ℓ => ℓ + 2) witnessChainW0 (fun _ => 0) witnessU
              witnessQ (fun _ => 0) (witnessSamp s) ℓ =
            (witnessU ℓ * (witnessQ ℓ)ᵀ) *ᵥ
            spatialChainEval W (m := fun ℓ => ℓ + 2) witnessChainW0 (fun _ => 0) witnessU
              witnessQ (fun _ => 0) (witnessSamp 0) ℓ := by
          rw [← sub_eq_zero, ← Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero]
        have hW : (witnessChainW0 ℓ *ᵥ
            spatialChainEval W (m := fun ℓ => ℓ + 2) witnessChainW0 (fun _ => 0) witnessU
              witnessQ (fun _ => 0) (witnessSamp s) ℓ) 0 =
            (witnessChainW0 ℓ *ᵥ
            spatialChainEval W (m := fun ℓ => ℓ + 2) witnessChainW0 (fun _ => 0) witnessU
              witnessQ (fun _ => 0) (witnessSamp 0) ℓ) 0 := by
          simp only [Matrix.mulVec, dotProduct, witnessChainW0, Matrix.of_apply]
          rw [sum_fin_add_two_eq 0 (by omega) _ fun j hj => by simp only [hj, and_false,
              ↓reduceIte, zero_mul],
            sum_fin_add_two_eq 0 (by omega) _ fun j hj => by simp only [hj, and_false,
              ↓reduceIte, zero_mul]]
          simp [ih s]
        dsimp only [spatialChainEval, spatialLayerAct]
        simp_rw [Matrix.add_mulVec, Matrix.zero_mulVec, add_zero, Pi.add_apply]
        exact congrArg W.σ (congrArg₂ (· + ·) (congrArg₂ (· + ·) hW (congrFun hU 0)) rfl)
  have hker_dir : ∀ ℓ, ℓ < L → ∀ s s' : Fin 2, (1 : ℝ) ≠ 0 →
      (witnessQ ℓ)ᵀ *ᵥ
        (spatialChainEval W (m := fun ℓ => ℓ + 2) witnessChainW0 (fun _ => 0) witnessU
          witnessQ (fun _ => 0) (witnessSamp s) ℓ -
         spatialChainEval W (m := fun ℓ => ℓ + 2) witnessChainW0 (fun _ => 0) witnessU
          witnessQ (fun _ => 0) (witnessSamp s') ℓ) = 0 := by
    intro ℓ _ s s' _; ext k; fin_cases k
    simp only [witnessQ, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.sub_apply]
    rw [sum_fin_add_two_eq 0 (by omega) _ fun i hi => by simp only [hi, ↓reduceIte, zero_mul]]
    simp [hz ℓ s, hz ℓ s']
  have hratio := (hsnr.2.1 witnessSamp (fun _ _ => 1) (fun _ _ => zero_le_one) hker_dir).2.2
  have hprod : (∏ _ℓ ∈ Finset.range L, (W.L_σ * (4 * (1 : ℝ) + 0)) ^ 2 / (2 : ℝ) ^ 1) =
      ((W.L_σ * 4) ^ 2 / 2) ^ L := by
    rw [Finset.prod_congr rfl (fun _ _ => show (W.L_σ * (4 * (1 : ℝ) + 0)) ^ 2 / (2 : ℝ) ^ 1 =
      (W.L_σ * 4) ^ 2 / 2 by ring), Finset.prod_const, Finset.card_range]
  rw [hprod] at hratio
  dsimp only at hratio
  simp_rw [one_mul] at hratio
  exact hratio

/-- **Concrete Non-Trivial Heterogeneous-Width Spatial Chain Witness (`L = 3` & Arbitrary `L`)**:
proves non-vacuity of `spatialChainCocycle`, `spatial_multilayer_ratchet_chain_closure`, and
`OrderKJetMotherWavelet.spatial_multilayer_laplacian_snr_chain` (`widths ℓ + 2`, `det G₃ = 4096`). -/
theorem spatial_multilayer_concrete_witness :
    (witnessChainState 0).H_perp ≠ 0 ∧ witnessChainE 0 ≠ 0 ∧
    (∀ L : ℕ,
      (2 : ℝ) ^ L * (gram (witnessChainState 0).H_coh).det ≤ (gram (witnessChainState L).H_coh).det ∧
      (witnessChainState L).norm_perp / (gram (witnessChainState L).H_coh).det ≤
        (1 / 8 : ℝ) ^ L * ((witnessChainState 0).norm_perp / (gram (witnessChainState 0).H_coh).det) ∧
      frobSq (witnessChainState L).H_perp / (gram (witnessChainState L).H_coh).det ≤
        (1 / 8 : ℝ) ^ L * ((witnessChainState 0).norm_perp / (gram (witnessChainState 0).H_coh).det) ∧
      pairing (witnessChainState L).V
        ((witnessChainCocycle L).W_0 * (witnessChainState 0).H_perp) = 0 ∧
      (∀ W : OrderKJetMotherWavelet,
        let E_dir : ℕ → ℝ := fun ℓ => ∑ s : Fin 2, ∑ s' : Fin 2,
          vecNormSq (spatialChainEval W (m := fun ℓ => ℓ + 2) witnessChainW0 (fun _ => 0)
            witnessU witnessQ (fun _ => 0) (witnessSamp s) ℓ -
            spatialChainEval W (m := fun ℓ => ℓ + 2) witnessChainW0 (fun _ => 0)
              witnessU witnessQ (fun _ => 0) (witnessSamp s') ℓ)
        E_dir L / (gram (witnessChainState L).H_coh).det ≤
          ((W.L_σ * 4) ^ 2 / 2) ^ L * (E_dir 0 / (gram (witnessChainState 0).H_coh).det))) ∧
    ((gram (witnessChainState 3).H_coh).det = 4096 ∧
      (2 : ℝ) ^ 3 * (gram (witnessChainState 0).H_coh).det ≤ (gram (witnessChainState 3).H_coh).det ∧
      pairing (witnessChainState 3).V
        ((witnessChainCocycle 3).W_0 * (witnessChainState 0).H_perp) = 0) := by
  have hH0 : (witnessChainState 0).H_perp ≠ 0 := fun h0 => by
    have he := congrFun (congrFun h0 ⟨1, by omega⟩) 0; simp [witnessChainState] at he
  have hE0 : witnessChainE 0 ≠ 0 := fun h0 => by
    have he := congrFun (congrFun h0 0) 0; simp [witnessChainE] at he
  have hdet3 : (gram (witnessChainState 3).H_coh).det = 4096 := by
    rw [witnessChain_gram_eq 3, Matrix.det_fin_one]; norm_num
  exact ⟨hH0, hE0, fun L =>
    let h := witnessChain_closure_L L
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun W => witnessChain_laplacian_snr W L⟩,
    hdet3, (witnessChain_closure_L 3).1, (witnessChain_closure_L 3).2.2.2⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.SpatialRatchetChain
