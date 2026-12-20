module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic
public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.TrunkDispersionRatio
/-! # `Paper.Library.CoherentFitting.SpacetimeClosure.Core.TrunkDispersionDischarge` — Arbitrary-Depth `(M2)` Trunk Dispersion
Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0` concrete activation tokens) arbitrary-depth
(`L ≥ 1`) discharge of `η_gate`, `Δ_val`, and `κ_ep` into `TrunkDispersionRatio`. -/
@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.Core.TrunkDispersionDischarge
open Paper.Library.Common.LinearAlgebra
open Matrix
open scoped BigOperators Matrix
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.TrunkDispersionRatio
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Width-Free Hadamard `ℓ₂` Contraction -/
/-- Entrywise (Hadamard) product `a ⊙ b` on `Fin m → ℝ`. -/
def hadamardVec {m : ℕ} (a b : Fin m → ℝ) : Fin m → ℝ := fun j => a j * b j
/-- **Width-Free Hadamard `ℓ₂` Inequality**: `‖a ⊙ b‖₂ ≤ ‖a‖₂ * ‖b‖₂` (constant `1`, zero `√m`). -/
theorem vecNorm_hadamard_le {m : ℕ} (a b : Fin m → ℝ) : vecNorm (hadamardVec a b) ≤ vecNorm a * vecNorm b := by
  have hsq : vecNormSq (hadamardVec a b) ≤ (vecNorm a * vecNorm b) ^ 2 := by
    rw [mul_pow, sq_vecNorm, sq_vecNorm]
    calc vecNormSq (hadamardVec a b)
        = ∑ j : Fin m, (a j) ^ 2 * (b j) ^ 2 := Finset.sum_congr rfl fun j _ => by simp [hadamardVec, mul_pow]
      _ ≤ ∑ j : Fin m, vecNormSq a * (b j) ^ 2 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun i _ => sq_nonneg (a i)) (Finset.mem_univ j)) (sq_nonneg _)
      _ = vecNormSq a * vecNormSq b := by unfold vecNormSq; rw [← Finset.mul_sum]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg (vecNorm_nonneg a) (vecNorm_nonneg b)))
/-- **Uniform Slope Hadamard `ℓ₂` Contraction**: `(∀ j, |s j| ≤ L_σ) → ‖s ⊙ u‖₂ ≤ L_σ * ‖u‖₂`. -/
theorem vecNorm_hadamard_linf_le {m : ℕ} {s u : Fin m → ℝ} {L_σ : ℝ}
    (hL : 0 ≤ L_σ) (hs : ∀ j : Fin m, |s j| ≤ L_σ) : vecNorm (hadamardVec s u) ≤ L_σ * vecNorm u := by
  have hsq : vecNormSq (hadamardVec s u) ≤ (L_σ * vecNorm u) ^ 2 := by
    rw [mul_pow, sq_vecNorm]; unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    have hsj : (s j) ^ 2 ≤ L_σ ^ 2 := by rw [← sq_abs (s j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hs j) 2
    simpa [hadamardVec, mul_pow] using mul_le_mul_of_nonneg_right hsj (sq_nonneg (u j))
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hL (vecNorm_nonneg u)))

/-! ## Section 2 — Arbitrary-Depth `(M2)` Feedforward & Backprop Trunk Stack -/
/-- Affine layer `(W, b)` mapping `Fin d_in → ℝ` to `Fin d_out → ℝ`. -/
structure M2AffineLayer (d_in d_out : ℕ) where (W : Matrix (Fin d_out) (Fin d_in) ℝ) (b : Fin d_out → ℝ)
/-- Two-sided `ℓ₂ → ℓ₂` operator-norm bound `Λ_j` on `W` and `Wᵀ`. -/
def IsOpBoundedLayer {d_in d_out : ℕ} (A : M2AffineLayer d_in d_out) (Λ_j : ℝ) : Prop :=
  (∀ u : Fin d_in → ℝ, vecNorm (A.W *ᵥ u) ≤ Λ_j * vecNorm u) ∧ (∀ w : Fin d_out → ℝ, vecNorm (A.Wᵀ *ᵥ w) ≤ Λ_j * vecNorm w)
/-- Forward hidden-layer activations `h_0(x) = x`, `h_{k+1}(x) = σ.(W_k h_k(x) + b_k)`. -/
def trunkAct (σ : ℝ → ℝ) {L : ℕ} {widths : Fin (L + 1) → ℕ}
    (layers : ∀ k : Fin L, M2AffineLayer (widths k.castSucc) (widths k.succ)) (x : Fin (widths 0) → ℝ) :
    ∀ j : Fin (L + 1), Fin (widths j) → ℝ :=
  Fin.induction x fun k hk r => σ (((layers k).W *ᵥ hk) r + (layers k).b r)
/-- Hidden preactivation `z_k(x) = W_k h_k(x) + b_k` at layer `k : Fin L`. -/
def trunkPreact (σ : ℝ → ℝ) {L : ℕ} {widths : Fin (L + 1) → ℕ}
    (layers : ∀ k : Fin L, M2AffineLayer (widths k.castSucc) (widths k.succ))
    (x : Fin (widths 0) → ℝ) (k : Fin L) : Fin (widths k.succ) → ℝ :=
  fun r => ((layers k).W *ᵥ trunkAct σ layers x k.castSucc) r + (layers k).b r
/-- Output logits `f(x) = W_L h_L(x) + b_L : Fin C → ℝ`. -/
def trunkLogits (σ : ℝ → ℝ) {L C : ℕ} {widths : Fin (L + 1) → ℕ}
    (layers : ∀ k : Fin L, M2AffineLayer (widths k.castSucc) (widths k.succ))
    (readout : M2AffineLayer (widths (Fin.last L)) C) (x : Fin (widths 0) → ℝ) : Fin C → ℝ :=
  fun c => (readout.W *ᵥ trunkAct σ layers x (Fin.last L)) c + readout.b c
/-- Post-activation backward sensitivity `δ_L = W_Lᵀ v_L`, `δ_k = W_kᵀ (s.(z_k(x)) ⊙ δ_{k+1})`. -/
def trunkPostSens (σ s : ℝ → ℝ) {L C : ℕ} {widths : Fin (L + 1) → ℕ}
    (layers : ∀ k : Fin L, M2AffineLayer (widths k.castSucc) (widths k.succ))
    (readout : M2AffineLayer (widths (Fin.last L)) C) (v_L : Fin C → ℝ) (x : Fin (widths 0) → ℝ) :
    ∀ j : Fin (L + 1), Fin (widths j) → ℝ :=
  Fin.reverseInduction (readout.Wᵀ *ᵥ v_L) fun k δ_next =>
    (layers k).Wᵀ *ᵥ hadamardVec (fun r => s (trunkPreact σ layers x k r)) δ_next
/-- Preactivation backward sensitivity `τ_k(x) = s.(z_k(x)) ⊙ δ_{k+1}(x)` (`k : Fin L`). -/
def trunkSens (σ s : ℝ → ℝ) {L C : ℕ} {widths : Fin (L + 1) → ℕ}
    (layers : ∀ k : Fin L, M2AffineLayer (widths k.castSucc) (widths k.succ))
    (readout : M2AffineLayer (widths (Fin.last L)) C) (v_L : Fin C → ℝ) (x : Fin (widths 0) → ℝ) (k : Fin L) :
    Fin (widths k.succ) → ℝ :=
  hadamardVec (fun r => s (trunkPreact σ layers x k r)) (trunkPostSens σ s layers readout v_L x k.succ)
/-- First-layer backward trunk sensitivity `τ_0(x)` (`L ≥ 1`). -/
def trunkZero (σ s : ℝ → ℝ) {L C : ℕ} (hL : 1 ≤ L) {widths : Fin (L + 1) → ℕ}
    (layers : ∀ k : Fin L, M2AffineLayer (widths k.castSucc) (widths k.succ))
    (readout : M2AffineLayer (widths (Fin.last L)) C) (v_L : Fin C → ℝ) (x : Fin (widths 0) → ℝ) :
    Fin (widths (⟨0, hL⟩ : Fin L).succ) → ℝ := trunkSens σ s layers readout v_L x ⟨0, hL⟩
/-- Forward margin Lipschitz constant `M_logit(L) = ‖v_L‖₂ L_σ^L ∏_{j=0}^L Λ_j`. -/
def mLogitBound (L_σ : ℝ) {L C : ℕ} (Λ : Fin (L + 1) → ℝ) (v_L : Fin C → ℝ) : ℝ :=
  vecNorm v_L * L_σ ^ L * ∏ j : Fin (L + 1), Λ j
/-- Backward trunk norm ceiling `τ_max(L) = ‖v_L‖₂ L_σ^L ∏_{ℓ=1}^L Λ_ℓ`. -/
def tauMaxBound (L_σ : ℝ) {L C : ℕ} (Λ : Fin (L + 1) → ℝ) (v_L : Fin C → ℝ) : ℝ :=
  vecNorm v_L * L_σ ^ L * ∏ ℓ : Fin L, Λ ℓ.succ
/-- Backward trunk Lipschitz constant `M_trunk(L)`. -/
def mTrunkBound (K_slope L_σ : ℝ) {L C : ℕ} (Λ : Fin (L + 1) → ℝ) (v_L : Fin C → ℝ) : ℝ :=
  K_slope * vecNorm v_L * L_σ ^ (L - 1) * (∏ j : Fin (L + 1), Λ j) *
    ∑ k : Fin L, (L_σ ^ k.1 * ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L => ℓ.1 < k.1), Λ ℓ.succ)

private lemma vecNorm_pt_lip {m : ℕ} {z z' g g' : Fin m → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ r : Fin m, |g r - g' r| ≤ K * |z r - z' r|) : vecNorm (g - g') ≤ K * vecNorm (z - z') := by
  have hsq : vecNormSq (g - g') ≤ (K * vecNorm (z - z')) ^ 2 := by
    rw [mul_pow, sq_vecNorm]; unfold vecNormSq; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => by simpa [Pi.sub_apply, sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (h r) 2
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (mul_nonneg hK (vecNorm_nonneg _)))

private def prodBefore {L : ℕ} (Λ : Fin (L + 1) → ℝ) (m : ℕ) : ℝ :=
  ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (L + 1) => ℓ.1 < m), Λ ℓ
private def prodFrom {L : ℕ} (Λ : Fin (L + 1) → ℝ) (m : ℕ) : ℝ :=
  ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (L + 1) => m ≤ ℓ.1), Λ ℓ
private def tailAmp (L_σ : ℝ) {L : ℕ} (Λ : Fin (L + 1) → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin L => m ≤ k.1),
    (L_σ ^ (k.1 - m) * ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L => m ≤ ℓ.1 ∧ ℓ.1 < k.1), Λ ℓ.succ)

private lemma prodBefore_step {L : ℕ} (Λ : Fin (L + 1) → ℝ) (k : Fin L) :
    Λ k.castSucc * prodBefore Λ k.1 = prodBefore Λ (k.1 + 1) := by
  unfold prodBefore; set S := Finset.univ.filter (fun ℓ : Fin (L + 1) => ℓ.1 < k.1 + 1)
  have hm : k.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.val_castSucc]; omega⟩
  rw [← Finset.mul_prod_erase S Λ hm,
    show S.erase k.castSucc = Finset.univ.filter (fun ℓ : Fin (L + 1) => ℓ.1 < k.1) by
      ext ℓ; simp [S, Fin.ext_iff, Fin.val_castSucc]; omega]
private lemma prodFrom_step {L : ℕ} (Λ : Fin (L + 1) → ℝ) (k : Fin L) :
    Λ k.castSucc * prodFrom Λ (k.1 + 1) = prodFrom Λ k.1 := by
  unfold prodFrom; set S := Finset.univ.filter (fun ℓ : Fin (L + 1) => k.1 ≤ ℓ.1)
  have hm : k.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.val_castSucc]⟩
  rw [← Finset.mul_prod_erase S Λ hm,
    show S.erase k.castSucc = Finset.univ.filter (fun ℓ : Fin (L + 1) => k.1 + 1 ≤ ℓ.1) by
      ext ℓ; simp [S, Fin.ext_iff, Fin.val_castSucc]; omega]
private lemma prodBefore_mul_prodFrom {L : ℕ} (Λ : Fin (L + 1) → ℝ) (m : ℕ) :
    prodBefore Λ m * prodFrom Λ m = ∏ j : Fin (L + 1), Λ j := by
  unfold prodBefore prodFrom
  rw [show Finset.univ.filter (fun ℓ : Fin (L + 1) => m ≤ ℓ.1) =
    Finset.univ.filter (fun ℓ : Fin (L + 1) => ¬ ℓ.1 < m) by ext ℓ; simp]
  exact Finset.prod_filter_mul_prod_filter_not Finset.univ _ Λ
private lemma tailAmp_step (L_σ : ℝ) {L : ℕ} (Λ : Fin (L + 1) → ℝ) (k₀ : Fin L) :
    1 + L_σ * Λ k₀.succ * tailAmp L_σ Λ (k₀.1 + 1) = tailAmp L_σ Λ k₀.1 := by
  unfold tailAmp; set S₀ := Finset.univ.filter (fun k : Fin L => k₀.1 ≤ k.1)
  rw [← Finset.add_sum_erase S₀ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)]
  have hh : L_σ ^ (k₀.1 - k₀.1) * ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L => k₀.1 ≤ ℓ.1 ∧ ℓ.1 < k₀.1), Λ ℓ.succ = 1 := by
    rw [show Finset.univ.filter (fun ℓ : Fin L => k₀.1 ≤ ℓ.1 ∧ ℓ.1 < k₀.1) = ∅ by ext ℓ; simp]; simp
  rw [hh, show S₀.erase k₀ = Finset.univ.filter (fun k : Fin L => k₀.1 + 1 ≤ k.1) by
      ext k; simp [S₀, Fin.ext_iff]; omega, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k hk => ?_
  have hkle : k₀.1 + 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
  set P₀ := Finset.univ.filter (fun ℓ : Fin L => k₀.1 ≤ ℓ.1 ∧ ℓ.1 < k.1)
  rw [← Finset.mul_prod_erase P₀ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by omega⟩),
    show P₀.erase k₀ = Finset.univ.filter (fun ℓ : Fin L => k₀.1 + 1 ≤ ℓ.1 ∧ ℓ.1 < k.1) by ext ℓ; simp [P₀, Fin.ext_iff]; omega,
    show k.1 - k₀.1 = (k.1 - (k₀.1 + 1)) + 1 by omega, pow_succ]; ring

private theorem multilayer_raw_anchor_trunk_and_margin_lipschitz
    {L C : ℕ} (hL : 1 ≤ L) {widths : Fin (L + 1) → ℕ}
    (layers : ∀ k : Fin L, M2AffineLayer (widths k.castSucc) (widths k.succ))
    (readout : M2AffineLayer (widths (Fin.last L)) C) (Λ : Fin (L + 1) → ℝ) (v_L : Fin C → ℝ)
    {σ s : ℝ → ℝ} {L_σ K_slope : ℝ} (hL_σ : 0 ≤ L_σ) (hK_slope : 0 ≤ K_slope)
    (hΛ_nn : ∀ j : Fin (L + 1), 0 ≤ Λ j) (hσ_lip : ∀ u v : ℝ, |σ u - σ v| ≤ L_σ * |u - v|)
    (hs_bd : ∀ u : ℝ, |s u| ≤ L_σ) (hW_op : ∀ k : Fin L, IsOpBoundedLayer (layers k) (Λ k.castSucc))
    (hread_op : IsOpBoundedLayer readout (Λ (Fin.last L))) (x x_ref : Fin (widths 0) → ℝ)
    (hanchor : ∀ (k : Fin L) (r : Fin (widths k.succ)),
      |s (trunkPreact σ layers x k r) - s (trunkPreact σ layers x_ref k r)| ≤
        K_slope * |trunkPreact σ layers x k r - trunkPreact σ layers x_ref k r|) :
    |v_L ⬝ᵥ (trunkLogits σ layers readout x - trunkLogits σ layers readout x_ref)| ≤
        mLogitBound L_σ Λ v_L * vecNorm (x - x_ref) ∧
      vecNorm (trunkZero σ s hL layers readout v_L x) ≤ tauMaxBound L_σ Λ v_L ∧
      vecNorm (trunkZero σ s hL layers readout v_L x - trunkZero σ s hL layers readout v_L x_ref) ≤
        mTrunkBound K_slope L_σ Λ v_L * vecNorm (x - x_ref) := by
  have hpre_eq : ∀ k : Fin L, trunkPreact σ layers x k - trunkPreact σ layers x_ref k =
      (layers k).W *ᵥ (trunkAct σ layers x k.castSucc - trunkAct σ layers x_ref k.castSucc) :=
    fun k => by ext r; simp [trunkPreact, Matrix.mulVec_sub]
  have hact_lip : ∀ j : Fin (L + 1), vecNorm (trunkAct σ layers x j - trunkAct σ layers x_ref j) ≤
      (L_σ ^ j.1 * prodBefore Λ j.1) * vecNorm (x - x_ref) := by
    refine Fin.induction ?_ fun k ih => ?_
    · have hp0 : prodBefore Λ 0 = 1 := by
        unfold prodBefore; rw [show Finset.univ.filter (fun ℓ : Fin (L + 1) => ℓ.1 < 0) = ∅ by ext ℓ; simp]; simp
      simp [trunkAct, hp0]
    · rw [Fin.val_castSucc] at ih
      change vecNorm ((fun r => σ (trunkPreact σ layers x k r)) - (fun r => σ (trunkPreact σ layers x_ref k r))) ≤ _
      refine ((vecNorm_pt_lip hL_σ fun _ => hσ_lip _ _).trans (mul_le_mul_of_nonneg_left
        ((hpre_eq k ▸ (hW_op k).1 _).trans (mul_le_mul_of_nonneg_left ih (hΛ_nn _))) hL_σ)).trans_eq ?_
      rw [Fin.val_succ, pow_succ, ← prodBefore_step Λ k]; ring
  have hpre_lip : ∀ k : Fin L, vecNorm (trunkPreact σ layers x k - trunkPreact σ layers x_ref k) ≤
      (L_σ ^ k.1 * prodBefore Λ (k.1 + 1)) * vecNorm (x - x_ref) := fun k => by
    have hik := hact_lip k.castSucc; rw [Fin.val_castSucc] at hik
    exact ((hpre_eq k ▸ (hW_op k).1 _).trans (mul_le_mul_of_nonneg_left hik (hΛ_nn _))).trans_eq
      (by rw [← prodBefore_step Λ k]; ring)
  have hFromL : prodFrom Λ L = Λ (Fin.last L) := by
    unfold prodFrom; rw [show Finset.univ.filter (fun ℓ : Fin (L + 1) => L ≤ ℓ.1) = {Fin.last L} by
      ext ℓ; simp [Fin.ext_iff, Fin.last]; omega]; simp
  have hmargin : |v_L ⬝ᵥ (trunkLogits σ layers readout x - trunkLogits σ layers readout x_ref)| ≤
      mLogitBound L_σ Λ v_L * vecNorm (x - x_ref) := by
    set Δf := trunkLogits σ layers readout x - trunkLogits σ layers readout x_ref
    have hf_eq : Δf = readout.W *ᵥ (trunkAct σ layers x (Fin.last L) - trunkAct σ layers x_ref (Fin.last L)) := by
      ext c; simp [Δf, trunkLogits, Matrix.mulVec_sub]
    have hcs : |v_L ⬝ᵥ Δf| ≤ vecNorm v_L * vecNorm Δf := abs_le.mpr
      ⟨by have h := dotProduct_le_vecNorm_mul (-v_L) Δf
          rw [neg_dotProduct, show vecNorm (-v_L) = vecNorm v_L by simpa using vecNorm_smul (-1 : ℝ) v_L] at h; linarith,
        dotProduct_le_vecNorm_mul _ _⟩
    have hactL := hact_lip (Fin.last L); rw [Fin.val_last] at hactL
    refine (hcs.trans (mul_le_mul_of_nonneg_left
      ((hf_eq ▸ hread_op.1 _).trans (mul_le_mul_of_nonneg_left hactL (hΛ_nn _))) (vecNorm_nonneg v_L))).trans_eq ?_
    unfold mLogitBound; rw [← prodBefore_mul_prodFrom Λ L, hFromL]; ring
  have hpost_ub : ∀ (y : Fin (widths 0) → ℝ) (j : Fin (L + 1)), vecNorm (trunkPostSens σ s layers readout v_L y j) ≤
      vecNorm v_L * L_σ ^ (L - j.1) * prodFrom Λ j.1 := fun y => by
    refine Fin.reverseInduction ?_ fun k ih => ?_
    · rw [Fin.val_last, Nat.sub_self, pow_zero, mul_one, hFromL, mul_comm]
      unfold trunkPostSens; rw [Fin.reverseInduction_last]; exact hread_op.2 v_L
    · rw [Fin.val_succ] at ih; simp only [trunkPostSens, Fin.reverseInduction_castSucc, Fin.val_castSucc]
      refine (((hW_op k).2 _).trans (mul_le_mul_of_nonneg_left
        ((vecNorm_hadamard_linf_le hL_σ fun _ => hs_bd _).trans (mul_le_mul_of_nonneg_left ih hL_σ)) (hΛ_nn _))).trans_eq ?_
      rw [← prodFrom_step Λ k, show Λ k.castSucc * (L_σ * (vecNorm v_L * L_σ ^ (L - (k.1 + 1)) * prodFrom Λ (k.1 + 1))) =
        vecNorm v_L * (L_σ * L_σ ^ (L - (k.1 + 1))) * (Λ k.castSucc * prodFrom Λ (k.1 + 1)) by ring,
        ← pow_succ', show L - (k.1 + 1) + 1 = L - k.1 by omega]
  let k0 : Fin L := ⟨0, hL⟩
  have htau_max : vecNorm (trunkZero σ s hL layers readout v_L x) ≤ tauMaxBound L_σ Λ v_L := by
    have hps : prodFrom Λ 1 = ∏ ℓ : Fin L, Λ ℓ.succ :=
      (Finset.prod_bij (fun (ℓ : Fin L) _ => ℓ.succ)
        (fun ℓ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.val_succ]; omega⟩)
        (fun _ _ _ _ h => Fin.succ_inj.mp h)
        (fun j hj => ⟨⟨j.1 - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _,
          Fin.ext (by have := (Finset.mem_filter.mp hj).2; simp; omega)⟩) (fun _ _ => rfl)).symm
    have hp0 := hpost_ub x k0.succ; rw [Fin.val_succ] at hp0; dsimp [k0] at hp0
    refine ((vecNorm_hadamard_linf_le hL_σ fun _ => hs_bd _).trans (mul_le_mul_of_nonneg_left hp0 hL_σ)).trans_eq ?_
    unfold tauMaxBound
    rw [hps, show L_σ * (vecNorm v_L * L_σ ^ (L - (0 + 1)) * ∏ ℓ : Fin L, Λ ℓ.succ) =
      vecNorm v_L * (L_σ * L_σ ^ (L - 1)) * ∏ ℓ : Fin L, Λ ℓ.succ by ring, ← pow_succ', show L - 1 + 1 = L by omega]
  set C_base : ℝ := K_slope * vecNorm v_L * L_σ ^ (L - 1) * ∏ j : Fin (L + 1), Λ j
  have hsens_step : ∀ k : Fin L,
      vecNorm (trunkPostSens σ s layers readout v_L x k.succ - trunkPostSens σ s layers readout v_L x_ref k.succ) ≤
        C_base * (Λ k.succ * tailAmp L_σ Λ (k.1 + 1)) * vecNorm (x - x_ref) →
      vecNorm (trunkSens σ s layers readout v_L x k - trunkSens σ s layers readout v_L x_ref k) ≤
        C_base * tailAmp L_σ Λ k.1 * vecNorm (x - x_ref) := fun k ih => by
    set sx : Fin (widths k.succ) → ℝ := fun r => s (trunkPreact σ layers x k r)
    set sref : Fin (widths k.succ) → ℝ := fun r => s (trunkPreact σ layers x_ref k r)
    set δx := trunkPostSens σ s layers readout v_L x k.succ; set δref := trunkPostSens σ s layers readout v_L x_ref k.succ
    have hpub_k := hpost_ub x_ref k.succ; rw [Fin.val_succ] at hpub_k
    have hpb_nn : 0 ≤ prodBefore Λ (k.1 + 1) := Finset.prod_nonneg fun _ _ => hΛ_nn _
    have ht1 : vecNorm (hadamardVec (sx - sref) δref) ≤ C_base * vecNorm (x - x_ref) :=
      ((vecNorm_hadamard_le _ _).trans (mul_le_mul
        ((vecNorm_pt_lip hK_slope (hanchor k)).trans (mul_le_mul_of_nonneg_left (hpre_lip k) hK_slope))
        hpub_k (vecNorm_nonneg _)
        (mul_nonneg hK_slope (mul_nonneg (mul_nonneg (pow_nonneg hL_σ _) hpb_nn) (vecNorm_nonneg _))))).trans_eq
        (by rw [show (K_slope * ((L_σ ^ k.1 * prodBefore Λ (k.1 + 1)) * vecNorm (x - x_ref))) *
              (vecNorm v_L * L_σ ^ (L - (k.1 + 1)) * prodFrom Λ (k.1 + 1)) =
              K_slope * vecNorm v_L * (L_σ ^ k.1 * L_σ ^ (L - (k.1 + 1))) *
                (prodBefore Λ (k.1 + 1) * prodFrom Λ (k.1 + 1)) * vecNorm (x - x_ref) by ring,
              ← pow_add, show k.1 + (L - (k.1 + 1)) = L - 1 by omega, prodBefore_mul_prodFrom])
    have ht2 := (vecNorm_hadamard_linf_le hL_σ fun r => hs_bd (trunkPreact σ layers x k r)).trans
      (mul_le_mul_of_nonneg_left ih hL_σ)
    rw [show trunkSens σ s layers readout v_L x k - trunkSens σ s layers readout v_L x_ref k =
      hadamardVec (sx - sref) δref + hadamardVec sx (δx - δref) by ext r; simp [trunkSens, hadamardVec, sx, sref, δx, δref]; ring]
    exact (vecNorm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by rw [← tailAmp_step L_σ Λ k]; ring))
  have hpost_lip : ∀ j : Fin (L + 1),
      vecNorm (trunkPostSens σ s layers readout v_L x j - trunkPostSens σ s layers readout v_L x_ref j) ≤
        C_base * (Λ j * tailAmp L_σ Λ j.1) * vecNorm (x - x_ref) := by
    refine Fin.reverseInduction ?_ fun k ih => ?_
    · rw [Fin.val_last, show tailAmp L_σ Λ L = 0 by
        unfold tailAmp; rw [show Finset.univ.filter (fun k : Fin L => L ≤ k.1) = ∅ by ext k; simp]; simp]
      simp [trunkPostSens, vecNorm_zero]
    · rw [Fin.val_succ] at ih
      rw [show trunkPostSens σ s layers readout v_L x k.castSucc - trunkPostSens σ s layers readout v_L x_ref k.castSucc =
        (layers k).Wᵀ *ᵥ (trunkSens σ s layers readout v_L x k - trunkSens σ s layers readout v_L x_ref k) by
        simp only [trunkPostSens, Fin.reverseInduction_castSucc, trunkSens, ← Matrix.mulVec_sub]]
      exact ((hW_op k).2 _).trans ((mul_le_mul_of_nonneg_left (hsens_step k ih) (hΛ_nn _)).trans_eq
        (by rw [Fin.val_castSucc]; ring))
  have hp0 := hpost_lip k0.succ; rw [Fin.val_succ] at hp0
  have h0 := hsens_step k0 hp0
  have hta0 : tailAmp L_σ Λ k0.1 =
      ∑ k : Fin L, (L_σ ^ k.1 * ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L => ℓ.1 < k.1), Λ ℓ.succ) := by
    unfold tailAmp; dsimp [k0]; simp
  rw [hta0] at h0; exact ⟨hmargin, htau_max, h0⟩

/-! ## Section 3 — Two Automatic `(M2)` Discharges of Anchor Slope Stability `K_slope` -/
/-- **Automatic `OrderKJetMotherWavelet` Symmetric Secant Anchor Stability** (`K_slope = W.L_σ / W.h`). -/
theorem symSecant_anchor_slope_stability (W : OrderKJetMotherWavelet) (u u₀ : ℝ) :
    |symSecant W.σ W.h u - symSecant W.σ W.h u₀| ≤ (W.L_σ / W.h) * |u - u₀| :=
  (W.symSecant_regularity u₀ u).2

/-- **Arbitrary-Depth (`L ≥ 1`) `OrderKJetMotherWavelet` Anchor-Slope-Stable Margin & Trunk Lipschitz Theorem**:
Discharges `hσ_lip`, `hs_bd`, and `hanchor` (`K_slope = W.L_σ / W.h`) automatically from `W`! -/
theorem multilayer_m2_anchor_trunk_and_margin_lipschitz (W : OrderKJetMotherWavelet)
    {L C : ℕ} (hL : 1 ≤ L) {widths : Fin (L + 1) → ℕ}
    (layers : ∀ k : Fin L, M2AffineLayer (widths k.castSucc) (widths k.succ))
    (readout : M2AffineLayer (widths (Fin.last L)) C) (Λ : Fin (L + 1) → ℝ) (v_L : Fin C → ℝ)
    (hΛ_nn : ∀ j : Fin (L + 1), 0 ≤ Λ j)
    (hW_op : ∀ k : Fin L, IsOpBoundedLayer (layers k) (Λ k.castSucc))
    (hread_op : IsOpBoundedLayer readout (Λ (Fin.last L))) (x x_ref : Fin (widths 0) → ℝ) :
    let s : ℝ → ℝ := symSecant W.σ W.h
    |v_L ⬝ᵥ (trunkLogits W.σ layers readout x - trunkLogits W.σ layers readout x_ref)| ≤
        mLogitBound W.L_σ Λ v_L * vecNorm (x - x_ref) ∧
      vecNorm (trunkZero W.σ s hL layers readout v_L x) ≤ tauMaxBound W.L_σ Λ v_L ∧
      vecNorm (trunkZero W.σ s hL layers readout v_L x - trunkZero W.σ s hL layers readout v_L x_ref) ≤
        mTrunkBound (W.L_σ / W.h) W.L_σ Λ v_L * vecNorm (x - x_ref) :=
  multilayer_raw_anchor_trunk_and_margin_lipschitz hL layers readout Λ v_L W.hL_pos.le
    (div_nonneg W.hL_pos.le W.hh_pos.le) hΛ_nn W.hσ_lip
    (fun u => abs_le.mpr ⟨by linarith [(W.symSecant_regularity u u).1.1, W.hL_pos],
      (W.symSecant_regularity u u).1.2⟩) hW_op hread_op x x_ref
    (fun k r => symSecant_anchor_slope_stability W _ _)
/-- Sharp threshold step gate `if 0 < u then α_pos else α_neg`. -/
def stepGate (α_pos α_neg u : ℝ) : ℝ := if 0 < u then α_pos else α_neg
/-- **Off-Kink Sharp Step-Gate Anchor Stability** for all `u ∈ ℝ` whenever `|u₀| ≥ h_jet > 0`. -/
theorem step_gate_off_kink_anchor_stability (α_pos α_neg : ℝ) {h_jet u₀ : ℝ}
    (hh : 0 < h_jet) (hu₀ : h_jet ≤ |u₀|) (u : ℝ) :
    |stepGate α_pos α_neg u - stepGate α_pos α_neg u₀| ≤ (|α_pos - α_neg| / h_jet) * |u - u₀| := by
  unfold stepGate; by_cases hu : 0 < u <;> by_cases h0 : 0 < u₀ <;> simp only [hu, h0, ↓reduceIte]
  · simp; positivity
  · rw [abs_of_nonpos (not_lt.mp h0)] at hu₀
    exact (by field_simp [hh.ne'] : |α_pos - α_neg| = (|α_pos - α_neg| / h_jet) * h_jet).le.trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_pos (by linarith)]; linarith) (div_nonneg (abs_nonneg _) hh.le))
  · rw [abs_of_pos h0] at hu₀; rw [abs_sub_comm]
    exact (by field_simp [hh.ne'] : |α_pos - α_neg| = (|α_pos - α_neg| / h_jet) * h_jet).le.trans
      (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith) (div_nonneg (abs_nonneg _) hh.le))
  · simp; positivity

/-! ## Section 4 — `(T1)` Poincaré Variance Discharge & Valley Mean Norm Bound -/
/-- Intra-valley input Dirichlet energy `(1/2) ∑_{i, j} W_U(i, j) ‖x_i - x_j‖₂²`. -/
def valleyInputDirichlet {k d_in : ℕ} (W_U : Fin k → Fin k → ℝ) (x : Fin k → (Fin d_in → ℝ)) : ℝ :=
  (1 / 2) * ∑ i : Fin k, ∑ j : Fin k, W_U i j * vecNormSq (x i - x j)
/-- **`(T1)` Intra-Valley Poincaré Trunk Variance Discharge**. -/
theorem poincare_valley_trunk_variance_discharge {k d_in d_tr : ℕ} (hk : 0 < k)
    (W_U : Fin k → Fin k → ℝ) (x : Fin k → (Fin d_in → ℝ)) (τ : (Fin d_in → ℝ) → (Fin d_tr → ℝ))
    {lam_intra M_trunk : ℝ} (_hlam : 0 < lam_intra) (_hM : 0 ≤ M_trunk)
    (hpoinc : ∀ φ : Fin k → ℝ, (1 / (k : ℝ)) * ∑ i : Fin k, (φ i - valleyScalarMean φ) ^ 2 ≤
      (1 / (2 * lam_intra)) * ∑ i : Fin k, ∑ j : Fin k, W_U i j * (φ i - φ j) ^ 2)
    (htrunk : ∀ i : Fin k, vecNorm (τ (x i) - τ (valleyVecMean x)) ≤ M_trunk * vecNorm (x i - valleyVecMean x)) :
    let τ_vec : Fin k → (Fin d_tr → ℝ) := fun i => τ (x i)
    (1 / (k : ℝ)) * ∑ i : Fin k, vecNormSq (τ_vec i - valleyVecMean τ_vec) ≤
      (M_trunk ^ 2 / lam_intra) * valleyInputDirichlet W_U x := by
  intro τ_vec; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hvec_poinc : (1 / (k : ℝ)) * ∑ i : Fin k, vecNormSq (x i - valleyVecMean x) ≤
      (1 / lam_intra) * valleyInputDirichlet W_U x := by
    have hlhs : (1 / (k : ℝ)) * (∑ i : Fin k, vecNormSq (x i - valleyVecMean x)) =
        ∑ a : Fin d_in, (1 / (k : ℝ)) * ∑ i : Fin k, (x i a - valleyScalarMean (fun i => x i a)) ^ 2 := by
      unfold vecNormSq valleyVecMean valleyScalarMean; simp only [Pi.sub_apply]; rw [Finset.sum_comm, Finset.mul_sum]
    have hrhs : (1 / lam_intra) * valleyInputDirichlet W_U x =
        ∑ a : Fin d_in, (1 / (2 * lam_intra)) * ∑ i : Fin k, ∑ j : Fin k, W_U i j * (x i a - x j a) ^ 2 := by
      unfold valleyInputDirichlet vecNormSq
      calc (1 / lam_intra) * ((1 / 2) * ∑ i : Fin k, ∑ j : Fin k, W_U i j * ∑ a : Fin d_in, (x i a - x j a) ^ 2)
          = ∑ i : Fin k, ∑ a : Fin d_in, ∑ j : Fin k, (1 / (2 * lam_intra)) * (W_U i j * (x i a - x j a) ^ 2) := by
            rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ a : Fin d_in, (1 / (2 * lam_intra)) * ∑ i : Fin k, ∑ j : Fin k, W_U i j * (x i a - x j a) ^ 2 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [hlhs, hrhs]; exact Finset.sum_le_sum fun a _ => hpoinc (fun i => x i a)
  have hcenter : ∑ i : Fin k, vecNormSq (τ_vec i - valleyVecMean τ_vec) ≤
      ∑ i : Fin k, vecNormSq (τ_vec i - τ (valleyVecMean x)) := by
    unfold vecNormSq; simp only [Pi.sub_apply]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun r _ => ?_
    set μ := valleyVecMean τ_vec r; set c := τ (valleyVecMean x) r
    have hz : ∑ i : Fin k, (τ_vec i r - μ) = 0 := by
      dsimp [μ, valleyVecMean]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hk_pos.ne']; ring
    rw [show ∑ i : Fin k, (τ_vec i r - c) ^ 2 = (∑ i : Fin k, (τ_vec i r - μ) ^ 2) + (k : ℝ) * (μ - c) ^ 2 by
      simp_rw [show ∀ i : Fin k, (τ_vec i r - c) ^ 2 =
        (τ_vec i r - μ) ^ 2 + 2 * (μ - c) * (τ_vec i r - μ) + (μ - c) ^ 2 from fun _ => by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]]
    nlinarith [sq_nonneg (μ - c)]
  have hlip_sum : ∑ i : Fin k, vecNormSq (τ_vec i - τ (valleyVecMean x)) ≤
      M_trunk ^ 2 * ∑ i : Fin k, vecNormSq (x i - valleyVecMean x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by simpa [τ_vec, mul_pow, sq_vecNorm] using pow_le_pow_left₀ (vecNorm_nonneg _) (htrunk i) 2
  exact ((mul_le_mul_of_nonneg_left (hcenter.trans hlip_sum) (by positivity)).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left hvec_poinc (sq_nonneg M_trunk)).trans_eq (by ring))

lemma valleyVecMean_norm_le {k d : ℕ} (hk : 0 < k) (f : Fin k → (Fin d → ℝ)) {B : ℝ}
    (hf : ∀ i : Fin k, vecNorm (f i) ≤ B) : vecNorm (valleyVecMean f) ≤ B := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [show valleyVecMean f = (1 / (k : ℝ)) • ∑ i : Fin k, f i by ext r; simp [valleyVecMean],
    vecNorm_smul, abs_of_pos (one_div_pos.mpr hk_pos)]
  exact (mul_le_mul_of_nonneg_left ((vecNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hf i))
    (by positivity)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, hk_pos.ne'])

end
end Paper.Library.CoherentFitting.SpacetimeClosure.Core.TrunkDispersionDischarge
