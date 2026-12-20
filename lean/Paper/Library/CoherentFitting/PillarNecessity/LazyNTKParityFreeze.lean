module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

/-!
# `Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze`

Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0` concrete activation tokens, `0` free sequence
premises) logistic / stopping-time / secant primitives and first-order NTK tangent parity
barrier (`lazy_ntk_linearization_xor_risk_ge_log_two`) around symmetric hidden initialization.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

noncomputable section
set_option autoImplicit false

/-! ## Section 0 — Limit-Free Logistic, Stopping-Time & `(M2)` Secant Helpers -/

lemma logisticResidual_bounds (u : ℝ) :
    0 < logisticResidual u ∧ logisticResidual u < 1 := by
  unfold logisticResidual
  have hexp : 0 < Real.exp u := Real.exp_pos u
  exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

lemma logisticResidual_anti {u v : ℝ} (huv : u ≤ v) :
    logisticResidual v ≤ logisticResidual u := by
  unfold logisticResidual
  have hu : 0 < 1 + Real.exp u := by linarith [Real.exp_pos u]
  exact div_le_div_of_nonneg_left zero_le_one hu (by linarith [Real.exp_le_exp.mpr huv])

private lemma binaryLogisticLoss_sym (f : ℝ) :
    binaryLogisticLoss f (-f) = Real.log (1 + Real.exp (-f)) := by
  unfold binaryLogisticLoss; ring

lemma binaryLogisticLoss_sym_anti {f₁ f₂ : ℝ} (h : f₁ ≤ f₂) :
    binaryLogisticLoss f₂ (-f₂) ≤ binaryLogisticLoss f₁ (-f₁) := by
  rw [binaryLogisticLoss_sym, binaryLogisticLoss_sym]
  exact Real.log_le_log (by linarith [Real.exp_pos (-f₂)])
    (by linarith [Real.exp_le_exp.mpr (neg_le_neg h)])

lemma log_one_add_exp_neg_le_exp (f : ℝ) :
    Real.log (1 + Real.exp (-f)) ≤ Real.exp (-f) := by
  have h1 : 1 + Real.exp (-f) ≤ Real.exp (Real.exp (-f)) := by
    linarith [Real.add_one_le_exp (Real.exp (-f))]
  have hlog := Real.log_le_log (by linarith [Real.exp_pos (-f)]) h1
  rwa [Real.log_exp] at hlog

lemma residual_and_logit_of_sym_loss_gt {f ε : ℝ} (hε : 0 < ε)
    (hloss : ε < binaryLogisticLoss f (-f)) :
    ε / (1 + ε) ≤ logisticResidual f ∧ f < 1 / ε := by
  rw [binaryLogisticLoss_sym] at hloss
  have hexp_gt : ε < Real.exp (-f) := lt_of_lt_of_le hloss (log_one_add_exp_neg_le_exp f)
  have hexp_f : Real.exp f < 1 / ε := by
    rw [Real.exp_neg] at hexp_gt
    have h1 : Real.exp f * ε < Real.exp f * (Real.exp f)⁻¹ :=
      mul_lt_mul_of_pos_left hexp_gt (Real.exp_pos f)
    rw [mul_inv_cancel₀ (Real.exp_pos f).ne'] at h1
    exact (lt_div_iff₀ hε).mpr h1
  have hf_lt : f < 1 / ε := lt_of_le_of_lt (by linarith [Real.add_one_le_exp f]) hexp_f
  unfold logisticResidual
  have hden : 1 + Real.exp f ≤ (1 + ε) / ε := by
    have : 1 + 1 / ε = (1 + ε) / ε := by field_simp [hε.ne']; ring
    linarith
  refine ⟨?_, hf_lt⟩
  calc ε / (1 + ε) = 1 / ((1 + ε) / ε) := by field_simp [hε.ne', (by linarith : (1 + ε) ≠ 0)]
    _ ≤ 1 / (1 + Real.exp f) :=
        div_le_div_of_nonneg_left zero_le_one (by linarith [Real.exp_pos f]) hden

lemma margin_lb_of_sym_loss_le {f ε : ℝ} (hloss : binaryLogisticLoss f (-f) ≤ ε) :
    2 * (Real.log 2 - ε) ≤ f := by
  rw [binaryLogisticLoss_sym] at hloss
  have hsq : 2 * Real.exp (-f / 2) ≤ 1 + Real.exp (-f) := by
    have hexp2 : Real.exp (-f) = Real.exp (-f / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    nlinarith [sq_nonneg (1 - Real.exp (-f / 2)), hexp2]
  have hlog := Real.log_le_log (by positivity) hsq
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

lemma first_hit_of_bounded_step (P : ℕ → Prop) (a : ℕ → ℝ)
    {B δ : ℝ} (ha0 : 0 ≤ a 0) (hδ : 0 < δ)
    (hstep : ∀ t : ℕ, P t → a t ≤ B ∧ a t + δ ≤ a (t + 1)) :
    ∃ τ : ℕ, ¬ P τ ∧ ∀ t < τ, P t := by
  classical
  have hex : ∃ n : ℕ, ¬ P n := by
    by_contra hall
    have hall' : ∀ n : ℕ, P n := fun n => not_not.mp (fun hn => hall ⟨n, hn⟩)
    let K : ℕ := Nat.floor (max B 0 / δ) + 1
    have hlb : ∀ t : ℕ, (t : ℝ) * δ ≤ a t := by
      intro t; induction t with
      | zero => simpa using ha0
      | succ t ih => push_cast; linarith [(hstep t (hall' t)).2]
    have hK_gt : max B 0 / δ < (K : ℝ) := by dsimp [K]; exact_mod_cast Nat.lt_floor_add_one _
    have hK_mul : max B 0 < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK_gt
    linarith [hlb K, (hstep K (hall' K)).1, le_max_left B 0]
  exact ⟨Nat.find hex, Nat.find_spec hex, fun t ht => not_not.mp (Nat.find_min hex ht)⟩

lemma secant_pair_sum_floor_on_h (W : OrderKJetMotherWavelet) {z_2 u : ℝ}
    (hu0 : 0 ≤ u) (huh : u ≤ W.h) :
    W.σ (z_2 + W.h) - W.σ (z_2 - W.h) ≤
      2 * W.h * (symSecant W.σ W.h (z_2 + u) + symSecant W.σ W.h (z_2 - u)) := by
  have h1 := W.hσ_mono (z_2 + W.h) (z_2 + u + W.h) (by linarith)
  have h2 := W.hσ_mono (z_2 + u - W.h) z_2 (by linarith)
  have h3 := W.hσ_mono z_2 (z_2 - u + W.h) (by linarith)
  have h4 := W.hσ_mono (z_2 - u - W.h) (z_2 - W.h) (by linarith)
  have hid : 2 * W.h * (symSecant W.σ W.h (z_2 + u) + symSecant W.σ W.h (z_2 - u)) =
      (W.σ (z_2 + u + W.h) - W.σ (z_2 + u - W.h)) +
        (W.σ (z_2 - u + W.h) - W.σ (z_2 - u - W.h)) := by
    unfold symSecant; field_simp [W.hh_pos.ne']
  rw [hid]; linarith

/-! ## Section 1 — Anti-NTK Parity Barrier Around Symmetric Hidden Initialization -/

/-- Exact first-order linearized NTK tangent predictor of a width-`m` 2-layer `(M2)` network
around symmetric hidden initialization `(W₁_0 = 0, b₁_0 = const z_init)` and arbitrary initial
readout `(W₂_0, b₂_0)`. -/
def ntkTangent2Layer (W : OrderKJetMotherWavelet) {m : ℕ} (z_init : ℝ)
    (W₂_0 : Fin m → ℝ) (b₂_0 : ℝ)
    (W₁ : Matrix (Fin m) (Fin 2) ℝ) (b₁ : Fin m → ℝ)
    (W₂ : Fin m → ℝ) (b₂ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ((∑ j : Fin m, W₂_0 j * W.σ z_init) + b₂_0) +
    ((∑ j : Fin m, (W₂ j - W₂_0 j) * W.σ z_init) + (b₂ - b₂_0)) +
    ∑ j : Fin m, W₂_0 j * symSecant W.σ W.h z_init * ((W₁ *ᵥ x) j + (b₁ j - z_init))

/-- **Theorem 1 (`lazy_ntk_linearization_xor_risk_ge_log_two`)**:
Around symmetric wavelet hidden initialization `(W₁_0 = 0, b₁_0 = const z_init)` with arbitrary
initial readout `(W₂_0, b₂_0)`, every candidate parameter tuple `(W₁, b₁, W₂, b₂)` of the linearized
NTK tangent predictor is trapped at `{±1}²` parity logistic risk `≥ log 2`. -/
theorem lazy_ntk_linearization_xor_risk_ge_log_two (W : OrderKJetMotherWavelet) {m : ℕ}
    (z_init : ℝ) (W₂_0 : Fin m → ℝ) (b₂_0 : ℝ)
    (W₁ : Matrix (Fin m) (Fin 2) ℝ) (b₁ : Fin m → ℝ) (W₂ : Fin m → ℝ) (b₂ : ℝ) :
    Real.log 2 ≤ parityLogisticRisk (ntkTangent2Layer W z_init W₂_0 b₂_0 W₁ b₁ W₂ b₂) := by
  let c_j : Fin m → ℝ := fun j => W₂_0 j * symSecant W.σ W.h z_init
  refine affine_parity_risk_ge_log_two
    (((∑ j : Fin m, W₂_0 j * W.σ z_init) + b₂_0) +
      ((∑ j : Fin m, (W₂ j - W₂_0 j) * W.σ z_init) + (b₂ - b₂_0)) +
      ∑ j : Fin m, c_j j * (b₁ j - z_init))
    (∑ j : Fin m, c_j j * W₁ j 0) (∑ j : Fin m, c_j j * W₁ j 1) fun k => ?_
  unfold ntkTangent2Layer
  have hmv : ∀ j : Fin m, (W₁ *ᵥ parityInput k) j =
      W₁ j 0 * parityInput k 0 + W₁ j 1 * parityInput k 1 := fun j => by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsum : (∑ j : Fin m, c_j j * ((W₁ *ᵥ parityInput k) j + (b₁ j - z_init))) =
      (∑ j : Fin m, c_j j * (b₁ j - z_init)) +
      (∑ j : Fin m, c_j j * W₁ j 0) * parityInput k 0 +
      (∑ j : Fin m, c_j j * W₁ j 1) * parityInput k 1 := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hmv j]; ring
  dsimp [c_j] at hsum; linarith

end
end Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze
