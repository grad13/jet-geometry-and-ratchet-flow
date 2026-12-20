module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.VanillaModels.TwoLayerM2Model
public import Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze
public import Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
public import Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure

/-!
# `Paper.Library.CoherentFitting.PillarNecessity.OverlappingArrival.TwoLayerDynamics`

Overlapping-neuron two-layer simultaneous `(M2)` CE-SGD dynamics and general-width,
general-dimension `{±1}²` XOR NTK paralysis vs. `(M2)` escape lemmas.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.PillarNecessity.OverlappingTwoLayerArrival

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra
open Paper.Definition.VanillaModels.TwoLayerM2Model
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
open Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze

noncomputable section
set_option autoImplicit false

/-! ## Section 2 — Feature-Learning Overlapping-Neuron Two-Layer Simultaneous `(M2)` CE-SGD -/

/-- Standard 2-layer `(M2)` forward logit `(∑_j w₂_j W.σ((W₁ x)_j + b₁_j)) + b₂`. -/
def twoLayerLogit (W : OrderKJetMotherWavelet) {m d : ℕ}
    (b₁ : Fin m → ℝ) (θ : TwoLayerFullParam m d) (x : Fin d → ℝ) : ℝ :=
  (∑ j : Fin m, θ.w₂ j * W.σ ((θ.W₁ *ᵥ x) j + b₁ j)) + θ.b₂

/-- Two-valley binary Cross-Entropy loss on opposite valley centers `(+μ_val, -μ_val)`. -/
def twoValleyCELoss (W : OrderKJetMotherWavelet) {m d : ℕ}
    (b₁ : Fin m → ℝ) (μ_val : Fin d → ℝ) (θ : TwoLayerFullParam m d) : ℝ :=
  binaryLogisticLoss (twoLayerLogit W b₁ θ μ_val) (twoLayerLogit W b₁ θ (-μ_val))

/-- Exact simultaneous Layer-1 + Layer-2 discrete-jet Cross-Entropy SGD step with uniform rate `η`. -/
def twoLayerValleyStep (W : OrderKJetMotherWavelet) {m d : ℕ}
    (b₁ : Fin m → ℝ) (μ_val : Fin d → ℝ) (η : ℝ)
    (θ : TwoLayerFullParam m d) : TwoLayerFullParam m d :=
  let f_pos := twoLayerLogit W b₁ θ μ_val
  let f_neg := twoLayerLogit W b₁ θ (-μ_val)
  let q_pos := logisticResidual f_pos
  let q_neg := logisticResidual (-f_neg)
  { W₁ := Matrix.of fun j l => θ.W₁ j l + (η / 2) * θ.w₂ j *
      (q_pos * symSecant W.σ W.h ((θ.W₁ *ᵥ μ_val) j + b₁ j) * μ_val l -
       q_neg * symSecant W.σ W.h ((θ.W₁ *ᵥ (-μ_val)) j + b₁ j) * (-μ_val) l)
    w₂ := fun j => θ.w₂ j + (η / 2) *
      (q_pos * W.σ ((θ.W₁ *ᵥ μ_val) j + b₁ j) -
       q_neg * W.σ ((θ.W₁ *ᵥ (-μ_val)) j + b₁ j))
    b₂ := θ.b₂ + (η / 2) * (q_pos - q_neg) }

/-- Concrete `Nat`-recursive simultaneous 2-layer `(M2)` CE-SGD trajectory from `θ_0`. -/
def twoLayerValleyTraj (W : OrderKJetMotherWavelet) {m d : ℕ}
    (b₁ : Fin m → ℝ) (μ_val : Fin d → ℝ) (η : ℝ)
    (θ_0 : TwoLayerFullParam m d) : ℕ → TwoLayerFullParam m d
  | 0 => θ_0
  | t + 1 => twoLayerValleyStep W b₁ μ_val η (twoLayerValleyTraj W b₁ μ_val η θ_0 t)

/-- Hidden bias seeding `(j_pos, j_neg)` at `z_2` with arbitrary background biases `b_bg` elsewhere. -/
def overlappingBias {m : ℕ} (b_bg : Fin m → ℝ) (j_pos j_neg : Fin m) (z_2 : ℝ) : Fin m → ℝ :=
  fun j => if j = j_pos ∨ j = j_neg then z_2 else b_bg j

def antipodalTwoLayerState {m d : ℕ} (W_perp : Matrix (Fin m) (Fin d) ℝ)
    (μ_val : Fin d → ℝ) (j_pos j_neg : Fin m) (α v : ℝ) : TwoLayerFullParam m d where
  W₁ := Matrix.of fun j l =>
    W_perp j l + (if j = j_pos then α else if j = j_neg then -α else 0) * μ_val l
  w₂ := fun j => if j = j_pos then v else if j = j_neg then -v else 0
  b₂ := 0

/-- Overlapping-neuron 2-layer initialization with arbitrary overlapping transverse rows `W_perp`. -/
def overlappingTwoLayerInit {m d : ℕ} (W_perp : Matrix (Fin m) (Fin d) ℝ) (μ_val : Fin d → ℝ)
    (j_pos j_neg : Fin m) (δ_0 : ℝ) : TwoLayerFullParam m d :=
  antipodalTwoLayerState W_perp μ_val j_pos j_neg δ_0 δ_0

private lemma antipodal_mulVec_mu {m d : ℕ} (W_perp : Matrix (Fin m) (Fin d) ℝ)
    (μ_val : Fin d → ℝ) (hperp : ∀ j : Fin m, (W_perp *ᵥ μ_val) j = 0)
    (j_pos j_neg : Fin m) (α v c : ℝ) (j : Fin m) :
    ((antipodalTwoLayerState W_perp μ_val j_pos j_neg α v).W₁ *ᵥ (c • μ_val)) j =
      c * (if j = j_pos then α else if j = j_neg then -α else 0) * vecNormSq μ_val := by
  have h1 : ∑ l : Fin d, W_perp j l * (c * μ_val l) = c * (W_perp *ᵥ μ_val) j := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ l : Fin d, (if j = j_pos then α else if j = j_neg then -α else 0) * μ_val l * (c * μ_val l) =
      c * (if j = j_pos then α else if j = j_neg then -α else 0) * vecNormSq μ_val := by
    unfold vecNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [antipodalTwoLayerState, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib]
  rw [h1, h2, hperp j, mul_zero, zero_add]

lemma sum_pair_two {m : ℕ} {j_pos j_neg : Fin m} (hne : j_pos ≠ j_neg)
    (g : Fin m → ℝ) (hzero : ∀ j : Fin m, j ≠ j_pos → j ≠ j_neg → g j = 0) :
    ∑ j : Fin m, g j = g j_pos + g j_neg := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ j_pos),
    ← Finset.add_sum_erase (Finset.univ.erase j_pos) g
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j_neg⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase j_pos).erase j_neg, g j = 0 :=
    Finset.sum_eq_zero fun j hj =>
      hzero j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
  rw [hrest, add_zero]

lemma antipodal_logits_and_step (W : OrderKJetMotherWavelet) {m d : ℕ}
    (b_bg : Fin m → ℝ) (j_pos j_neg : Fin m) (hne : j_pos ≠ j_neg)
    (μ_val : Fin d → ℝ) (W_perp : Matrix (Fin m) (Fin d) ℝ)
    (hperp : ∀ j : Fin m, (W_perp *ᵥ μ_val) j = 0) (z_2 η α v : ℝ) :
    let b₁ := overlappingBias b_bg j_pos j_neg z_2
    let θ := antipodalTwoLayerState W_perp μ_val j_pos j_neg α v
    let u := α * vecNormSq μ_val
    let f_pos := v * (W.σ (z_2 + u) - W.σ (z_2 - u))
    let q := logisticResidual f_pos
    let α' := α + (η / 2) * q * v * (symSecant W.σ W.h (z_2 + u) + symSecant W.σ W.h (z_2 - u))
    let v' := v + (η / 2) * q * (W.σ (z_2 + u) - W.σ (z_2 - u))
    twoLayerLogit W b₁ θ μ_val = f_pos ∧ twoLayerLogit W b₁ θ (-μ_val) = -f_pos ∧
      twoLayerValleyStep W b₁ μ_val η θ = antipodalTwoLayerState W_perp μ_val j_pos j_neg α' v' := by
  intro b₁ θ u f_pos q α' v'
  have hpos_mv : ∀ j : Fin m, (θ.W₁ *ᵥ μ_val) j =
      (if j = j_pos then α else if j = j_neg then -α else 0) * vecNormSq μ_val := fun j => by
    have h := antipodal_mulVec_mu W_perp μ_val hperp j_pos j_neg α v 1 j
    rw [one_smul] at h; rw [h, one_mul]
  have hneg_mv : ∀ j : Fin m, (θ.W₁ *ᵥ (-μ_val)) j =
      -((if j = j_pos then α else if j = j_neg then -α else 0) * vecNormSq μ_val) := fun j => by
    have h := antipodal_mulVec_mu W_perp μ_val hperp j_pos j_neg α v (-1) j
    rw [neg_one_smul] at h; rw [h]; ring
  have hf_pos : twoLayerLogit W b₁ θ μ_val = f_pos := by
    unfold twoLayerLogit
    rw [sum_pair_two hne _ (fun j h1 h2 => by simp [θ, antipodalTwoLayerState, h1, h2])]
    rw [hpos_mv j_pos, hpos_mv j_neg]
    simp [θ, antipodalTwoLayerState, b₁, overlappingBias, hne, hne.symm, f_pos, u]; ring_nf
  have hf_neg : twoLayerLogit W b₁ θ (-μ_val) = -f_pos := by
    unfold twoLayerLogit
    rw [sum_pair_two hne _ (fun j h1 h2 => by simp [θ, antipodalTwoLayerState, h1, h2])]
    rw [hneg_mv j_pos, hneg_mv j_neg]
    simp [θ, antipodalTwoLayerState, b₁, overlappingBias, hne, hne.symm, f_pos, u]; ring_nf
  refine ⟨hf_pos, hf_neg, ?_⟩
  unfold twoLayerValleyStep; simp only [hf_pos, hf_neg, neg_neg]
  congr 1
  · ext j l
    by_cases h1 : j = j_pos
    · subst h1; simp only [hpos_mv, hneg_mv]; simp [θ, antipodalTwoLayerState, b₁, overlappingBias, α', q, u]; ring_nf
    · by_cases h2 : j = j_neg
      · subst h2; simp only [hpos_mv, hneg_mv]; simp [θ, antipodalTwoLayerState, b₁, overlappingBias, h1, α', q, u]; ring_nf
      · simp [θ, antipodalTwoLayerState, h1, h2]
  · ext j
    by_cases h1 : j = j_pos
    · subst h1; simp only [hpos_mv, hneg_mv]; simp [θ, antipodalTwoLayerState, b₁, overlappingBias, v', q, u]; ring_nf
    · by_cases h2 : j = j_neg
      · subst h2; simp only [hpos_mv, hneg_mv]; simp [θ, antipodalTwoLayerState, b₁, overlappingBias, h1, v', q, u]; ring_nf
      · simp only [hpos_mv, hneg_mv]; simp [θ, antipodalTwoLayerState, b₁, overlappingBias, h1, h2]
  · simp [θ, antipodalTwoLayerState]

/-! ## Section 3 — General-Width & General-Dimension `{±1}²` XOR NTK Paralysis vs. `(M2)` Escape -/

/-- Canonical embedding of `{±1}²` parity inputs into `ℝ^d` along distinct coordinates `(c₁, c₂)`. -/
def parityEmbed {d : ℕ} (c₁ c₂ : Fin d) (k : Fin 4) : Fin d → ℝ :=
  fun l => if l = c₁ then parityInput k 0 else if l = c₂ then parityInput k 1 else 0

/-- 4-point `{±1}²` binary logistic risk evaluated on embedded inputs `parityEmbed c₁ c₂ k`. -/
def parityRiskEmbed {d : ℕ} (c₁ c₂ : Fin d) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (1 / 4) * ∑ k : Fin 4, Real.log (1 + Real.exp (-paritySign k * f (parityEmbed c₁ c₂ k)))

lemma parityEmbed_two_eq (k : Fin 4) : parityEmbed (0 : Fin 2) 1 k = parityInput k := by
  ext l; fin_cases l <;> simp [parityEmbed]

lemma parityRiskEmbed_two_eq (f : (Fin 2 → ℝ) → ℝ) :
    parityRiskEmbed (0 : Fin 2) 1 f = parityLogisticRisk f := by
  unfold parityRiskEmbed parityLogisticRisk
  simp_rw [parityEmbed_two_eq]

lemma mulVec_parityEmbed_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    {c₁ c₂ : Fin d} (hc_ne : c₁ ≠ c₂) (k : Fin 4) (j : Fin m) :
    (A *ᵥ parityEmbed c₁ c₂ k) j = A j c₁ * parityInput k 0 + A j c₂ * parityInput k 1 := by
  unfold Matrix.mulVec dotProduct parityEmbed
  rw [sum_pair_two hc_ne _ (fun l h1 h2 => by simp [h1, h2])]
  simp [hc_ne.symm]

/-- Exact first-order linearized NTK tangent predictor of a width-`m`, dim-`d` 2-layer `(M2)`
network around `(θ_0, b₁_0)` evaluated at `(W₁, b₁, w₂, b₂)`. -/
def ntkTangent2LayerGen (W : OrderKJetMotherWavelet) {m d : ℕ}
    (b₁_0 : Fin m → ℝ) (θ_0 : TwoLayerFullParam m d)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (b₁ : Fin m → ℝ)
    (w₂ : Fin m → ℝ) (b₂ : ℝ) (x : Fin d → ℝ) : ℝ :=
  ((∑ j : Fin m, θ_0.w₂ j * W.σ ((θ_0.W₁ *ᵥ x) j + b₁_0 j)) + θ_0.b₂) +
    ((∑ j : Fin m, (w₂ j - θ_0.w₂ j) * W.σ ((θ_0.W₁ *ᵥ x) j + b₁_0 j)) + (b₂ - θ_0.b₂)) +
    ∑ j : Fin m, θ_0.w₂ j * symSecant W.σ W.h ((θ_0.W₁ *ᵥ x) j + b₁_0 j) *
      (((W₁ - θ_0.W₁) *ᵥ x) j + (b₁ j - b₁_0 j))

/-- General-`(m, d)` NTK paralysis theorem: whenever `θ_0.W₁` vanishes on the parity subspace
`{c₁, c₂}` (with arbitrary weights on the remaining `d - 2` coordinates and `m` neurons, and
arbitrary hidden biases `b₁_0`), every candidate `(W₁, b₁, w₂, b₂)` of `ntkTangent2LayerGen` has
embedded `{±1}²` parity logistic risk `≥ log 2`. -/
theorem lazy_ntk_linearization_xor_risk_ge_log_two_gen (W : OrderKJetMotherWavelet) {m d : ℕ}
    (c₁ c₂ : Fin d) (hc_ne : c₁ ≠ c₂) (b₁_0 : Fin m → ℝ) (θ_0 : TwoLayerFullParam m d)
    (hperp : ∀ j : Fin m, θ_0.W₁ j c₁ = 0 ∧ θ_0.W₁ j c₂ = 0)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (b₁ : Fin m → ℝ) (w₂ : Fin m → ℝ) (b₂ : ℝ) :
    Real.log 2 ≤ parityRiskEmbed c₁ c₂ (ntkTangent2LayerGen W b₁_0 θ_0 W₁ b₁ w₂ b₂) := by
  let coeff : Fin m → ℝ := fun j => θ_0.w₂ j * symSecant W.σ W.h (b₁_0 j)
  let w0 : ℝ := ((∑ j : Fin m, θ_0.w₂ j * W.σ (b₁_0 j)) + θ_0.b₂) +
    ((∑ j : Fin m, (w₂ j - θ_0.w₂ j) * W.σ (b₁_0 j)) + (b₂ - θ_0.b₂)) +
    ∑ j : Fin m, coeff j * (b₁ j - b₁_0 j)
  let w_c1 : ℝ := ∑ j : Fin m, coeff j * (W₁ j c₁ - θ_0.W₁ j c₁)
  let w_c2 : ℝ := ∑ j : Fin m, coeff j * (W₁ j c₂ - θ_0.W₁ j c₂)
  let f_2d : (Fin 2 → ℝ) → ℝ := fun y => w0 + w_c1 * y 0 + w_c2 * y 1
  have h2d_eq : parityRiskEmbed c₁ c₂ (ntkTangent2LayerGen W b₁_0 θ_0 W₁ b₁ w₂ b₂) =
      parityLogisticRisk f_2d := by
    unfold parityRiskEmbed parityLogisticRisk
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmv0 : ∀ j : Fin m, (θ_0.W₁ *ᵥ parityEmbed c₁ c₂ k) j = 0 := fun j => by
      rw [mulVec_parityEmbed_eq θ_0.W₁ hc_ne k j, (hperp j).1, (hperp j).2]; ring
    have hmv_diff : ∀ j : Fin m, ((W₁ - θ_0.W₁) *ᵥ parityEmbed c₁ c₂ k) j =
        (W₁ j c₁ - θ_0.W₁ j c₁) * parityInput k 0 +
          (W₁ j c₂ - θ_0.W₁ j c₂) * parityInput k 1 := fun j => by
      rw [mulVec_parityEmbed_eq (W₁ - θ_0.W₁) hc_ne k j]; simp
    have hpt : ntkTangent2LayerGen W b₁_0 θ_0 W₁ b₁ w₂ b₂ (parityEmbed c₁ c₂ k) =
        f_2d (parityInput k) := by
      unfold ntkTangent2LayerGen
      simp_rw [hmv0, zero_add, hmv_diff]
      have hsum : (∑ j : Fin m, coeff j * (((W₁ j c₁ - θ_0.W₁ j c₁) * parityInput k 0 +
            (W₁ j c₂ - θ_0.W₁ j c₂) * parityInput k 1) + (b₁ j - b₁_0 j))) =
          (∑ j : Fin m, coeff j * (b₁ j - b₁_0 j)) + w_c1 * parityInput k 0 +
            w_c2 * parityInput k 1 := by
        dsimp [w_c1, w_c2]
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      dsimp [coeff, f_2d, w0] at hsum ⊢; linarith
    rw [hpt]
  rw [h2d_eq]
  exact affine_parity_risk_ge_log_two w0 w_c1 w_c2 (fun _ => rfl)

/-- Non-zero overlapping symmetric initialization on general `(m, d)` with orthogonal `W_perp`. -/
def xorSymInitGen (W : OrderKJetMotherWavelet) {m d : ℕ}
    (W_perp : Matrix (Fin m) (Fin d) ℝ) (j_pos j_neg : Fin m) (z_init δ_0 : ℝ) :
    TwoLayerFullParam m d where
  W₁ := W_perp
  w₂ := fun j => if j = j_pos ∨ j = j_neg then (if 0 ≤ jet2 W.σ W.h z_init then 1 else -1) * δ_0 else 0
  b₂ := 0

/-- 4-point `{±1}²` mean-centering readout bias on embedded inputs `parityEmbed c₁ c₂ k`. -/
def xorMeanBiasGen (W : OrderKJetMotherWavelet) {m d : ℕ}
    (b₁ : Fin m → ℝ) (c₁ c₂ : Fin d) (W₁ : Matrix (Fin m) (Fin d) ℝ) (w₂ : Fin m → ℝ) : ℝ :=
  -(1 / 4) * ∑ k : Fin 4, ∑ j : Fin m, w₂ j * W.σ ((W₁ *ᵥ parityEmbed c₁ c₂ k) j + b₁ j)

/-- Autonomous two-regime simultaneous Layer-1 + Layer-2 `(M2)` CE-SGD step on embedded `{±1}²`
XOR for general `(m, d)` and non-zero overlapping `W_0 = W_perp`. -/
def xorSimultaneousStepGen (W : OrderKJetMotherWavelet) {m d : ℕ}
    (b₁ : Fin m → ℝ) (W_0 : Matrix (Fin m) (Fin d) ℝ)
    (j_pos j_neg : Fin m) (c₁ c₂ : Fin d) (z_init c_lr η : ℝ)
    (θ : TwoLayerFullParam m d) : TwoLayerFullParam m d :=
  let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
  if frobSq (θ.W₁ - W_0) < (W.h - r_act / 2) ^ 2 then
    let xA := parityEmbed c₁ c₂ 0
    let xB := parityEmbed c₁ c₂ 3
    let zA := (θ.W₁ *ᵥ xA) j_pos + b₁ j_pos
    let zB := (θ.W₁ *ᵥ xB) j_neg + b₁ j_neg
    let qA := logisticResidual (θ.w₂ j_pos * (W.σ zA - W.σ z_init))
    let qB := logisticResidual (θ.w₂ j_neg * (W.σ zB - W.σ z_init))
    let W₁' : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun j l =>
      if j = j_pos then θ.W₁ j l + η * qA * θ.w₂ j_pos * symSecant W.σ W.h zA * xA l
      else if j = j_neg then θ.W₁ j l + η * qB * θ.w₂ j_neg * symSecant W.σ W.h zB * xB l
      else θ.W₁ j l + η * logisticResidual (θ.w₂ j * (W.σ ((θ.W₁ *ᵥ xA) j + b₁ j) - W.σ (b₁ j))) *
        θ.w₂ j * symSecant W.σ W.h ((θ.W₁ *ᵥ xA) j + b₁ j) * xA l
    let w₂' : Fin m → ℝ := fun j =>
      if j = j_pos then θ.w₂ j_pos + η * qA * (W.σ zA - W.σ z_init)
      else if j = j_neg then θ.w₂ j_neg + η * qB * (W.σ zB - W.σ z_init)
      else θ.w₂ j + η * logisticResidual (θ.w₂ j * (W.σ ((θ.W₁ *ᵥ xA) j + b₁ j) - W.σ (b₁ j))) *
        (W.σ ((θ.W₁ *ᵥ xA) j + b₁ j) - W.σ (b₁ j))
    { W₁ := W₁', w₂ := w₂', b₂ := xorMeanBiasGen W b₁ c₁ c₂ W₁' w₂' }
  else
    let q : Fin 4 → ℝ := fun k =>
      logisticResidual (paritySign k * twoLayerLogit W b₁ θ (parityEmbed c₁ c₂ k))
    let W₁' : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun j l =>
      θ.W₁ j l + ((c_lr * η) / 4) * θ.w₂ j *
        ∑ k : Fin 4, paritySign k * q k *
          symSecant W.σ W.h ((θ.W₁ *ᵥ parityEmbed c₁ c₂ k) j + b₁ j) * parityEmbed c₁ c₂ k l
    let w₂' : Fin m → ℝ := fun j =>
      θ.w₂ j + (η / 4) * ∑ k : Fin 4, paritySign k * q k *
        W.σ ((θ.W₁ *ᵥ parityEmbed c₁ c₂ k) j + b₁ j)
    { W₁ := W₁', w₂ := w₂', b₂ := xorMeanBiasGen W b₁ c₁ c₂ W₁' w₂' }

/-- Concrete `Nat`-recursive simultaneous 2-layer `(M2)` embedded-XOR trajectory from `θ_0`. -/
def xorSimultaneousTrajGen (W : OrderKJetMotherWavelet) {m d : ℕ}
    (b₁ : Fin m → ℝ) (W_0 : Matrix (Fin m) (Fin d) ℝ)
    (j_pos j_neg : Fin m) (c₁ c₂ : Fin d) (z_init c_lr η : ℝ)
    (θ_0 : TwoLayerFullParam m d) : ℕ → TwoLayerFullParam m d
  | 0 => θ_0
  | t + 1 => xorSimultaneousStepGen W b₁ W_0 j_pos j_neg c₁ c₂ z_init c_lr η
      (xorSimultaneousTrajGen W b₁ W_0 j_pos j_neg c₁ c₂ z_init c_lr η θ_0 t)

/-- Embed a `2 × 2` parameter tuple `θ₂` into `(m, d)` over orthogonal background `W_perp`. -/
def embed2x2Param {m d : ℕ} (W_perp : Matrix (Fin m) (Fin d) ℝ)
    (j_pos j_neg : Fin m) (c₁ c₂ : Fin d) (θ₂ : TwoLayerFullParam 2 2) :
    TwoLayerFullParam m d where
  W₁ := Matrix.of fun j l => W_perp j l +
    (if j = j_pos then (if l = c₁ then θ₂.W₁ 0 0 else if l = c₂ then θ₂.W₁ 0 1 else 0)
     else if j = j_neg then (if l = c₁ then θ₂.W₁ 1 0 else if l = c₂ then θ₂.W₁ 1 1 else 0)
     else 0)
  w₂ := fun j => if j = j_pos then θ₂.w₂ 0 else if j = j_neg then θ₂.w₂ 1 else 0
  b₂ := θ₂.b₂

lemma embed2x2Param_mulVec_parityEmbed {m d : ℕ} (W_perp : Matrix (Fin m) (Fin d) ℝ)
    {j_pos j_neg : Fin m} (hne : j_pos ≠ j_neg) {c₁ c₂ : Fin d} (hc_ne : c₁ ≠ c₂)
    (hperp : ∀ j : Fin m, W_perp j c₁ = 0 ∧ W_perp j c₂ = 0)
    (θ₂ : TwoLayerFullParam 2 2) (k : Fin 4) :
    let θ := embed2x2Param W_perp j_pos j_neg c₁ c₂ θ₂
    (θ.W₁ *ᵥ parityEmbed c₁ c₂ k) j_pos = (θ₂.W₁ *ᵥ parityInput k) 0 ∧
    (θ.W₁ *ᵥ parityEmbed c₁ c₂ k) j_neg = (θ₂.W₁ *ᵥ parityInput k) 1 ∧
    (∀ j : Fin m, j ≠ j_pos → j ≠ j_neg → (θ.W₁ *ᵥ parityEmbed c₁ c₂ k) j = 0) := by
  intro θ
  have hm0 : (θ₂.W₁ *ᵥ parityInput k) 0 =
      θ₂.W₁ 0 0 * parityInput k 0 + θ₂.W₁ 0 1 * parityInput k 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hm1 : (θ₂.W₁ *ᵥ parityInput k) 1 =
      θ₂.W₁ 1 0 * parityInput k 0 + θ₂.W₁ 1 1 * parityInput k 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, fun j hj1 hj2 => ?_⟩
  · rw [mulVec_parityEmbed_eq θ.W₁ hc_ne k j_pos, hm0]
    simp [θ, embed2x2Param, hc_ne.symm, (hperp j_pos).1, (hperp j_pos).2]
  · rw [mulVec_parityEmbed_eq θ.W₁ hc_ne k j_neg, hm1]
    simp [θ, embed2x2Param, hne.symm, hc_ne.symm, (hperp j_neg).1, (hperp j_neg).2]
  · rw [mulVec_parityEmbed_eq θ.W₁ hc_ne k j]
    simp [θ, embed2x2Param, hj1, hj2, (hperp j).1, (hperp j).2]

lemma embed2x2Param_logit_frob_risk (W : OrderKJetMotherWavelet) {m d : ℕ}
    (W_perp : Matrix (Fin m) (Fin d) ℝ) (b_bg : Fin m → ℝ)
    {j_pos j_neg : Fin m} (hne : j_pos ≠ j_neg) {c₁ c₂ : Fin d} (hc_ne : c₁ ≠ c₂)
    (hperp : ∀ j : Fin m, W_perp j c₁ = 0 ∧ W_perp j c₂ = 0)
    (z_2 : ℝ) (θ₂ : TwoLayerFullParam 2 2) :
    let b₁ := overlappingBias b_bg j_pos j_neg z_2
    let θ := embed2x2Param W_perp j_pos j_neg c₁ c₂ θ₂
    (∀ k : Fin 4, twoLayerLogit W b₁ θ (parityEmbed c₁ c₂ k) =
        twoLayerLogit W (fun _ => z_2) θ₂ (parityInput k)) ∧
      frobSq (θ.W₁ - W_perp) = frobSq θ₂.W₁ ∧
      parityRiskEmbed c₁ c₂ (twoLayerLogit W b₁ θ) =
        parityLogisticRisk (twoLayerLogit W (fun _ => z_2) θ₂) := by
  intro b₁ θ
  have hmv := embed2x2Param_mulVec_parityEmbed W_perp hne hc_ne hperp θ₂
  have hlog : ∀ k : Fin 4, twoLayerLogit W b₁ θ (parityEmbed c₁ c₂ k) =
      twoLayerLogit W (fun _ => z_2) θ₂ (parityInput k) := fun k => by
    unfold twoLayerLogit
    rw [sum_pair_two hne _ (fun j h1 h2 => by simp [θ, embed2x2Param, h1, h2]), Fin.sum_univ_two]
    rw [(hmv k).1, (hmv k).2.1]
    simp [θ, embed2x2Param, b₁, overlappingBias, hne.symm]
  have hfrob : frobSq (θ.W₁ - W_perp) = frobSq θ₂.W₁ := by
    unfold frobSq
    rw [sum_pair_two hne _ (fun j h1 h2 => Finset.sum_eq_zero fun l _ => by
      simp [θ, embed2x2Param, h1, h2])]
    have hrow0 : ∑ l : Fin d, ((θ.W₁ - W_perp) j_pos l) ^ 2 =
        (θ₂.W₁ 0 0) ^ 2 + (θ₂.W₁ 0 1) ^ 2 := by
      rw [sum_pair_two hc_ne _ (fun l h1 h2 => by simp [θ, embed2x2Param, h1, h2])]
      simp [θ, embed2x2Param, hc_ne.symm]
    have hrow1 : ∑ l : Fin d, ((θ.W₁ - W_perp) j_neg l) ^ 2 =
        (θ₂.W₁ 1 0) ^ 2 + (θ₂.W₁ 1 1) ^ 2 := by
      rw [sum_pair_two hc_ne _ (fun l h1 h2 => by simp [θ, embed2x2Param, hne.symm, h1, h2])]
      simp [θ, embed2x2Param, hne.symm, hc_ne.symm]
    rw [hrow0, hrow1, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hrisk : parityRiskEmbed c₁ c₂ (twoLayerLogit W b₁ θ) =
      parityLogisticRisk (twoLayerLogit W (fun _ => z_2) θ₂) := by
    unfold parityRiskEmbed parityLogisticRisk; simp_rw [hlog]
  exact ⟨hlog, hfrob, hrisk⟩

lemma embed2x2Param_meanBias (W : OrderKJetMotherWavelet) {m d : ℕ}
    (W_perp : Matrix (Fin m) (Fin d) ℝ) (b_bg : Fin m → ℝ)
    {j_pos j_neg : Fin m} (hne : j_pos ≠ j_neg) {c₁ c₂ : Fin d} (hc_ne : c₁ ≠ c₂)
    (hperp : ∀ j : Fin m, W_perp j c₁ = 0 ∧ W_perp j c₂ = 0)
    (z_2 : ℝ) (θ₂ : TwoLayerFullParam 2 2) :
    let b₁ := overlappingBias b_bg j_pos j_neg z_2
    let θ := embed2x2Param W_perp j_pos j_neg c₁ c₂ θ₂
    xorMeanBiasGen W b₁ c₁ c₂ θ.W₁ θ.w₂ =
      -(1 / 4) * ∑ k : Fin 4, ∑ j : Fin 2, θ₂.w₂ j * W.σ ((θ₂.W₁ *ᵥ parityInput k) j + z_2) := by
  intro b₁ θ
  have hmv := embed2x2Param_mulVec_parityEmbed W_perp hne hc_ne hperp θ₂
  unfold xorMeanBiasGen
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_pair_two hne _ (fun j h1 h2 => by simp [θ, embed2x2Param, h1, h2]), Fin.sum_univ_two]
  rw [(hmv k).1, (hmv k).2.1]
  simp [θ, embed2x2Param, b₁, overlappingBias, hne.symm]

end
end Paper.Library.CoherentFitting.PillarNecessity.OverlappingTwoLayerArrival
