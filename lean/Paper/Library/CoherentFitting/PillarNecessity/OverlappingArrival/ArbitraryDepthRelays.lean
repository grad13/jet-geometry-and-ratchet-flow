module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.PillarNecessity.OverlappingArrival.TwoLayerDynamics

/-!
# `Paper.Library.CoherentFitting.PillarNecessity.OverlappingArrival.ArbitraryDepthRelays`

Bare `(k + 2)`-layer `(M2)` MLP parameterization, forward/backward traces,
antisymmetric hidden relays, signal amplitude recursion, and exact antipodal step.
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

/-! ## Section 4 — Arbitrary-Depth (`L = k + 2 ≥ 2`) Bare `(M2)` MLP Overlapping Arrival -/

/-- Parameters `(W₁, W_hid, w_out, b_out)` of a standard bare `(k + 2)`-layer `(M2)` MLP
(`1` input layer `W₁`, `k + 1` hidden layers `W_hid 0 .. k`, linear readout `(w_out, b_out)`, zero `P_⊥`). -/
structure BareDepthMLPParam (k m d : ℕ) where
  W₁ : Matrix (Fin m) (Fin d) ℝ
  W_hid : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ
  w_out : Fin m → ℝ
  b_out : ℝ

/-- Concrete parameter-free witness of `BareDepthMLPParam k m d`. -/
def witnessBareDepthMLPParam (k m d : ℕ) : BareDepthMLPParam k m d := ⟨0, 0, 0, 0⟩

lemma witnessBareDepthMLPParam_fields (k m d : ℕ) :
    (witnessBareDepthMLPParam k m d).W₁ = 0 ∧ (witnessBareDepthMLPParam k m d).W_hid = 0 ∧
    (witnessBareDepthMLPParam k m d).w_out = 0 ∧ (witnessBareDepthMLPParam k m d).b_out = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Standard bare forward pre-activation trace `z_0, ..., z_{k+1}` across depth `L = k + 2` (zero `P_⊥`). -/
def bareDepthZTrace {k m d : ℕ} (σ : ℝ → ℝ) (b₁ : Fin m → ℝ)
    (b_hid : Fin (k + 1) → Fin m → ℝ) (θ : BareDepthMLPParam k m d)
    (x : Fin d → ℝ) : Fin (k + 2) → Fin m → ℝ :=
  Fin.induction
    (fun i => (θ.W₁ *ᵥ x) i + b₁ i)
    (fun ℓ z_prev i => (θ.W_hid ℓ *ᵥ (fun j => σ (z_prev j))) i + b_hid ℓ i)

/-- Standard bare forward post-activation trace `h_ℓ(x) = σ ∘ z_ℓ(x)` (zero `P_⊥`). -/
def bareDepthHTrace {k m d : ℕ} (σ : ℝ → ℝ) (b₁ : Fin m → ℝ)
    (b_hid : Fin (k + 1) → Fin m → ℝ) (θ : BareDepthMLPParam k m d)
    (x : Fin d → ℝ) (ℓ : Fin (k + 2)) : Fin m → ℝ :=
  fun i => σ (bareDepthZTrace σ b₁ b_hid θ x ℓ i)

/-- Standard bare `(k + 2)`-layer linear readout logit `w_out ⬝ᵥ h_{k+1}(x) + b_out`. -/
def bareDepthLogit {k m d : ℕ} (σ : ℝ → ℝ) (b₁ : Fin m → ℝ)
    (b_hid : Fin (k + 1) → Fin m → ℝ) (θ : BareDepthMLPParam k m d)
    (x : Fin d → ℝ) : ℝ :=
  θ.w_out ⬝ᵥ bareDepthHTrace σ b₁ b_hid θ x (Fin.last (k + 1)) + θ.b_out

/-- Two-valley binary Cross-Entropy loss on opposite valley centers `(+μ_val, -μ_val)`. -/
def bareDepthTwoValleyCELoss (W : OrderKJetMotherWavelet) {k m d : ℕ}
    (b₁ : Fin m → ℝ) (b_hid : Fin (k + 1) → Fin m → ℝ)
    (μ_val : Fin d → ℝ) (θ : BareDepthMLPParam k m d) : ℝ :=
  binaryLogisticLoss
    (bareDepthLogit W.σ b₁ b_hid θ μ_val)
    (bareDepthLogit W.σ b₁ b_hid θ (-μ_val))

lemma bareDepthZTrace_zero {k m d : ℕ} (σ : ℝ → ℝ) (b₁ : Fin m → ℝ)
    (b_hid : Fin (k + 1) → Fin m → ℝ) (θ : BareDepthMLPParam k m d) (x : Fin d → ℝ) :
    bareDepthZTrace σ b₁ b_hid θ x 0 = fun i => (θ.W₁ *ᵥ x) i + b₁ i := by
  simp [bareDepthZTrace]

lemma bareDepthZTrace_succ {k m d : ℕ} (σ : ℝ → ℝ) (b₁ : Fin m → ℝ)
    (b_hid : Fin (k + 1) → Fin m → ℝ) (θ : BareDepthMLPParam k m d)
    (x : Fin d → ℝ) (ℓ : Fin (k + 1)) :
    bareDepthZTrace σ b₁ b_hid θ x ℓ.succ = fun i =>
      (θ.W_hid ℓ *ᵥ (fun j => σ (bareDepthZTrace σ b₁ b_hid θ x ℓ.castSucc j))) i + b_hid ℓ i := by
  simp [bareDepthZTrace]

/-- Unmodified discrete-jet (`symSecant W.σ W.h`) backward sensitivity trace across depth `L = k + 2`
(zero `P_⊥`, zero `if`-gates). -/
def bareDepthDeltaTrace (W : OrderKJetMotherWavelet) {k m d : ℕ}
    (b₁ : Fin m → ℝ) (b_hid : Fin (k + 1) → Fin m → ℝ)
    (θ : BareDepthMLPParam k m d) (x : Fin d → ℝ) (ℓ : Fin (k + 2)) : Fin m → ℝ :=
  Fin.induction
    (fun i =>
      symSecant W.σ W.h (bareDepthZTrace W.σ b₁ b_hid θ x (Fin.last (k + 1)) i) * θ.w_out i)
    (fun r δ_next j =>
      symSecant W.σ W.h (bareDepthZTrace W.σ b₁ b_hid θ x r.rev.castSucc j) *
        ((θ.W_hid r.rev)ᵀ *ᵥ δ_next) j)
    ℓ.rev

lemma bareDepthDeltaTrace_last (W : OrderKJetMotherWavelet) {k m d : ℕ}
    (b₁ : Fin m → ℝ) (b_hid : Fin (k + 1) → Fin m → ℝ)
    (θ : BareDepthMLPParam k m d) (x : Fin d → ℝ) :
    bareDepthDeltaTrace W b₁ b_hid θ x (Fin.last (k + 1)) = fun i =>
      symSecant W.σ W.h (bareDepthZTrace W.σ b₁ b_hid θ x (Fin.last (k + 1)) i) * θ.w_out i := by
  simp [bareDepthDeltaTrace]

lemma bareDepthDeltaTrace_castSucc (W : OrderKJetMotherWavelet) {k m d : ℕ}
    (b₁ : Fin m → ℝ) (b_hid : Fin (k + 1) → Fin m → ℝ)
    (θ : BareDepthMLPParam k m d) (x : Fin d → ℝ) (ℓ : Fin (k + 1)) :
    bareDepthDeltaTrace W b₁ b_hid θ x ℓ.castSucc = fun j =>
      symSecant W.σ W.h (bareDepthZTrace W.σ b₁ b_hid θ x ℓ.castSucc j) *
        ((θ.W_hid ℓ)ᵀ *ᵥ bareDepthDeltaTrace W b₁ b_hid θ x ℓ.succ) j := by
  unfold bareDepthDeltaTrace
  rw [Fin.rev_castSucc, Fin.induction_succ, Fin.rev_rev, Fin.rev_succ]

/-- Exact unmodified simultaneous `(W₁, w_out, b_out)` discrete-jet CE-SGD step across the
bare `(k + 2)`-layer `(M2)` network with fixed hidden relays `W_hid` (zero `P_⊥`, zero `if`-gates). -/
def bareDepthValleyStep (W : OrderKJetMotherWavelet) {k m d : ℕ}
    (b₁ : Fin m → ℝ) (b_hid : Fin (k + 1) → Fin m → ℝ)
    (μ_val : Fin d → ℝ) (η : ℝ) (θ : BareDepthMLPParam k m d) : BareDepthMLPParam k m d :=
  let f_pos := bareDepthLogit W.σ b₁ b_hid θ μ_val
  let f_neg := bareDepthLogit W.σ b₁ b_hid θ (-μ_val)
  let q_pos := logisticResidual f_pos
  let q_neg := logisticResidual (-f_neg)
  let δ_pos := bareDepthDeltaTrace W b₁ b_hid θ μ_val 0
  let δ_neg := bareDepthDeltaTrace W b₁ b_hid θ (-μ_val) 0
  let top := Fin.last (k + 1)
  let h_pos := bareDepthHTrace W.σ b₁ b_hid θ μ_val top
  let h_neg := bareDepthHTrace W.σ b₁ b_hid θ (-μ_val) top
  { W₁ := Matrix.of fun j l => θ.W₁ j l + (η / 2) * (q_pos * δ_pos j + q_neg * δ_neg j) * μ_val l
    W_hid := θ.W_hid
    w_out := fun j => θ.w_out j + (η / 2) * (q_pos * h_pos j - q_neg * h_neg j)
    b_out := θ.b_out + (η / 2) * (q_pos - q_neg) }

/-- Concrete `Nat`-recursive trajectory of `bareDepthValleyStep` from `θ_0`. -/
def bareDepthValleyTraj (W : OrderKJetMotherWavelet) {k m d : ℕ}
    (b₁ : Fin m → ℝ) (b_hid : Fin (k + 1) → Fin m → ℝ)
    (μ_val : Fin d → ℝ) (η : ℝ) (θ_0 : BareDepthMLPParam k m d) :
    ℕ → BareDepthMLPParam k m d
  | 0 => θ_0
  | t + 1 => bareDepthValleyStep W b₁ b_hid μ_val η
      (bareDepthValleyTraj W b₁ b_hid μ_val η θ_0 t)

/-- Fixed active-window relay gain `β_rel = h / (σ(z_2 + h) - σ(z_2 - h))` keeping all `k + 2`
hidden layers inside `[0, h]` during Phase 1 and `≥ h` during Phase 2. -/
def bareRelayGain (W : OrderKJetMotherWavelet) (z_2 : ℝ) : ℝ :=
  W.h / (W.σ (z_2 + W.h) - W.σ (z_2 - W.h))

/-- Antisymmetric rank-1 hidden relay matrix `β (e_{j_pos} - e_{j_neg})(e_{j_pos} - e_{j_neg})ᵀ`. -/
def antisymRelayMat {m : ℕ} (j_pos j_neg : Fin m) (β : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    (if i = j_pos then (1 : ℝ) else if i = j_neg then -1 else 0) *
    (if j = j_pos then β else if j = j_neg then -β else 0)

/-- Antipodal overlapping state across depth `L = k + 2` with arbitrary orthogonal rows `W_perp`. -/
def antipodalBareDepthState {k m d : ℕ} (W_perp : Matrix (Fin m) (Fin d) ℝ)
    (μ_val : Fin d → ℝ) (j_pos j_neg : Fin m) (β α v : ℝ) : BareDepthMLPParam k m d where
  W₁ := Matrix.of fun j l =>
    W_perp j l + (if j = j_pos then α else if j = j_neg then -α else 0) * μ_val l
  W_hid := fun _ => antisymRelayMat j_pos j_neg β
  w_out := fun j => if j = j_pos then v else if j = j_neg then -v else 0
  b_out := 0

/-- Overlapping-neuron depth-`(k + 2)` initialization with arbitrary `W_perp` and active relay gain `β`. -/
def overlappingBareDepthInit {k m d : ℕ} (W_perp : Matrix (Fin m) (Fin d) ℝ)
    (μ_val : Fin d → ℝ) (j_pos j_neg : Fin m) (β δ_0 : ℝ) : BareDepthMLPParam k m d :=
  antipodalBareDepthState W_perp μ_val j_pos j_neg β δ_0 δ_0

/-- Recursive layerwise signal amplitude `u_ℓ` across depth `ℓ = 0 .. k + 1`. -/
def bareDepthSignalAmp (W : OrderKJetMotherWavelet) (z_2 β u_0 : ℝ) : ℕ → ℝ
  | 0 => u_0
  | ℓ + 1 => β * (W.σ (z_2 + bareDepthSignalAmp W z_2 β u_0 ℓ) -
      W.σ (z_2 - bareDepthSignalAmp W z_2 β u_0 ℓ))

lemma bareDepthSignalAmp_nonneg (W : OrderKJetMotherWavelet) (z_2 β u_0 : ℝ)
    (hβ : 0 ≤ β) (hu0 : 0 ≤ u_0) : ∀ ℓ : ℕ, 0 ≤ bareDepthSignalAmp W z_2 β u_0 ℓ
  | 0 => hu0
  | ℓ + 1 => mul_nonneg hβ (sub_nonneg.mpr (W.hσ_mono _ _ (by
      linarith [bareDepthSignalAmp_nonneg W z_2 β u_0 hβ hu0 ℓ])))

lemma bareDepthSignalAmp_mono (W : OrderKJetMotherWavelet) (z_2 β : ℝ)
    (hβ : 0 ≤ β) {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    ∀ ℓ : ℕ, bareDepthSignalAmp W z_2 β u₁ ℓ ≤ bareDepthSignalAmp W z_2 β u₂ ℓ
  | 0 => hu
  | ℓ + 1 => by
      have ih := bareDepthSignalAmp_mono W z_2 β hβ hu ℓ
      refine mul_le_mul_of_nonneg_left ?_ hβ
      linarith [W.hσ_mono _ _ (by linarith : z_2 + bareDepthSignalAmp W z_2 β u₁ ℓ ≤
        z_2 + bareDepthSignalAmp W z_2 β u₂ ℓ),
        W.hσ_mono _ _ (by linarith : z_2 - bareDepthSignalAmp W z_2 β u₂ ℓ ≤
        z_2 - bareDepthSignalAmp W z_2 β u₁ ℓ)]


lemma bareDepthSignalAmp_le_lip_pow (W : OrderKJetMotherWavelet) (z_2 β u_0 : ℝ)
    (hβ : 0 ≤ β) (hu0 : 0 ≤ u_0) :
    ∀ ℓ : ℕ, bareDepthSignalAmp W z_2 β u_0 ℓ ≤ (2 * β * W.L_σ) ^ ℓ * u_0
  | 0 => by simp [bareDepthSignalAmp]
  | ℓ + 1 => by
      have ih := bareDepthSignalAmp_le_lip_pow W z_2 β u_0 hβ hu0 ℓ
      have hnn := bareDepthSignalAmp_nonneg W z_2 β u_0 hβ hu0 ℓ
      have hlip : W.σ (z_2 + bareDepthSignalAmp W z_2 β u_0 ℓ) -
          W.σ (z_2 - bareDepthSignalAmp W z_2 β u_0 ℓ) ≤
          2 * W.L_σ * bareDepthSignalAmp W z_2 β u_0 ℓ := by
        have hl := W.hσ_lip (z_2 + bareDepthSignalAmp W z_2 β u_0 ℓ)
          (z_2 - bareDepthSignalAmp W z_2 β u_0 ℓ)
        rw [show (z_2 + bareDepthSignalAmp W z_2 β u_0 ℓ) - (z_2 - bareDepthSignalAmp W z_2 β u_0 ℓ) =
            2 * bareDepthSignalAmp W z_2 β u_0 ℓ by ring,
          abs_of_nonneg (sub_nonneg.mpr (W.hσ_mono _ _ (by linarith))),
          abs_of_nonneg (by linarith : 0 ≤ 2 * bareDepthSignalAmp W z_2 β u_0 ℓ)] at hl
        exact hl.trans_eq (by ring)
      calc bareDepthSignalAmp W z_2 β u_0 (ℓ + 1)
          = β * (W.σ (z_2 + bareDepthSignalAmp W z_2 β u_0 ℓ) -
              W.σ (z_2 - bareDepthSignalAmp W z_2 β u_0 ℓ)) := rfl
        _ ≤ β * (2 * W.L_σ * bareDepthSignalAmp W z_2 β u_0 ℓ) :=
              mul_le_mul_of_nonneg_left hlip hβ
        _ ≤ β * (2 * W.L_σ * ((2 * β * W.L_σ) ^ ℓ * u_0)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (by linarith [W.hL_pos])) hβ
        _ = (2 * β * W.L_σ) ^ (ℓ + 1) * u_0 := by rw [pow_succ']; ring

private lemma antisymRelayMat_mulVec {m : ℕ} {j_pos j_neg : Fin m} (hne : j_pos ≠ j_neg)
    (β : ℝ) (v : Fin m → ℝ) (i : Fin m) :
    (antisymRelayMat j_pos j_neg β *ᵥ v) i =
      (if i = j_pos then (1 : ℝ) else if i = j_neg then -1 else 0) * β * (v j_pos - v j_neg) := by
  unfold Matrix.mulVec dotProduct antisymRelayMat
  rw [sum_pair_two hne _ (fun j h1 h2 => by simp [h1, h2])]
  dsimp only [Matrix.of_apply]
  by_cases h1 : i = j_pos
  · simp [h1, hne.symm]; ring
  · by_cases h2 : i = j_neg
    · simp [h2, hne.symm]; ring
    · simp [h1, h2]

private lemma antisymRelayMat_transpose {m : ℕ} (j_pos j_neg : Fin m) (β : ℝ) :
    (antisymRelayMat j_pos j_neg β)ᵀ = antisymRelayMat j_pos j_neg β := by
  ext i j
  simp only [Matrix.transpose_apply, antisymRelayMat, Matrix.of_apply]
  by_cases hi1 : i = j_pos <;> by_cases hi2 : i = j_neg <;>
    by_cases hj1 : j = j_pos <;> by_cases hj2 : j = j_neg <;>
    simp [hi1, hi2, hj1, hj2]

private lemma antipodalBareDepth_mulVec_mu {k m d : ℕ} (W_perp : Matrix (Fin m) (Fin d) ℝ)
    (μ_val : Fin d → ℝ) (hperp : ∀ j : Fin m, (W_perp *ᵥ μ_val) j = 0)
    (j_pos j_neg : Fin m) (β α v c : ℝ) (j : Fin m) :
    ((antipodalBareDepthState (k := k) W_perp μ_val j_pos j_neg β α v).W₁ *ᵥ (c • μ_val)) j =
      c * (if j = j_pos then α else if j = j_neg then -α else 0) * vecNormSq μ_val := by
  have h1 : ∑ l : Fin d, W_perp j l * (c * μ_val l) = c * (W_perp *ᵥ μ_val) j := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ l : Fin d, (if j = j_pos then α else if j = j_neg then -α else 0) * μ_val l * (c * μ_val l) =
      c * (if j = j_pos then α else if j = j_neg then -α else 0) * vecNormSq μ_val := by
    unfold vecNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [antipodalBareDepthState, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib]
  rw [h1, h2, hperp j, mul_zero, zero_add]

/-- Exact forward preactivation trace, logits, backward sensitivity trace, and unmodified
simultaneous `(W₁, w_out, b_out)` step on `antipodalBareDepthState` across arbitrary depth `k : ℕ`. -/
lemma antipodalBareDepth_logits_and_step (W : OrderKJetMotherWavelet) {k m d : ℕ}
    (b_bg : Fin m → ℝ) (b_hid_bg : Fin (k + 1) → Fin m → ℝ)
    (j_pos j_neg : Fin m) (hne : j_pos ≠ j_neg)
    (μ_val : Fin d → ℝ) (W_perp : Matrix (Fin m) (Fin d) ℝ)
    (hperp : ∀ j : Fin m, (W_perp *ᵥ μ_val) j = 0) (z_2 β η α v : ℝ) :
    let b₁ := overlappingBias b_bg j_pos j_neg z_2
    let b_hid : Fin (k + 1) → Fin m → ℝ := fun ℓ => overlappingBias (b_hid_bg ℓ) j_pos j_neg z_2
    let θ := antipodalBareDepthState (k := k) W_perp μ_val j_pos j_neg β α v
    let u := bareDepthSignalAmp W z_2 β (α * vecNormSq μ_val)
    let f_pos := v * (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1)))
    let q := logisticResidual f_pos
    let s_prod := ∏ ℓ : Fin (k + 2),
      (symSecant W.σ W.h (z_2 + u ℓ.val) + symSecant W.σ W.h (z_2 - u ℓ.val))
    let α' := α + (η / 2) * q * v * β ^ (k + 1) * s_prod
    let v' := v + (η / 2) * q * (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1)))
    bareDepthLogit W.σ b₁ b_hid θ μ_val = f_pos ∧
    bareDepthLogit W.σ b₁ b_hid θ (-μ_val) = -f_pos ∧
    bareDepthValleyStep W b₁ b_hid μ_val η θ =
      antipodalBareDepthState W_perp μ_val j_pos j_neg β α' v' := by
  intro b₁ b_hid θ u f_pos q s_prod α' v'
  have hpos_mv : ∀ j : Fin m, (θ.W₁ *ᵥ μ_val) j =
      (if j = j_pos then α else if j = j_neg then -α else 0) * vecNormSq μ_val := fun j => by
    have h := antipodalBareDepth_mulVec_mu (k := k) W_perp μ_val hperp j_pos j_neg β α v 1 j
    rw [one_smul] at h; rw [h, one_mul]
  have hneg_mv : ∀ j : Fin m, (θ.W₁ *ᵥ (-μ_val)) j =
      -((if j = j_pos then α else if j = j_neg then -α else 0) * vecNormSq μ_val) := fun j => by
    have h := antipodalBareDepth_mulVec_mu (k := k) W_perp μ_val hperp j_pos j_neg β α v (-1) j
    rw [neg_one_smul] at h; rw [h]; ring
  have hz_trace : ∀ ℓ : Fin (k + 2),
      bareDepthZTrace W.σ b₁ b_hid θ μ_val ℓ j_pos = z_2 + u ℓ.val ∧
      bareDepthZTrace W.σ b₁ b_hid θ μ_val ℓ j_neg = z_2 - u ℓ.val ∧
      bareDepthZTrace W.σ b₁ b_hid θ (-μ_val) ℓ j_pos = z_2 - u ℓ.val ∧
      bareDepthZTrace W.σ b₁ b_hid θ (-μ_val) ℓ j_neg = z_2 + u ℓ.val := fun ℓ => by
    induction ℓ using Fin.induction with
    | zero =>
      simp only [bareDepthZTrace_zero, Fin.val_zero, u, bareDepthSignalAmp, hpos_mv, hneg_mv,
        b₁, overlappingBias, hne, hne.symm, true_or, or_true, ↓reduceIte]
      refine ⟨by ring, by ring, by ring, by ring⟩
    | succ ℓ ih =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
      simp only [bareDepthZTrace_succ, Fin.val_succ]
      rw [show θ.W_hid ℓ = antisymRelayMat j_pos j_neg β from rfl]
      simp_rw [antisymRelayMat_mulVec hne]
      rw [ih1, ih2, ih3, ih4]
      simp only [b_hid, overlappingBias, hne, hne.symm, true_or, or_true, ↓reduceIte, Fin.val_castSucc]
      have hu_succ : u (ℓ.val + 1) = β * (W.σ (z_2 + u ℓ.val) - W.σ (z_2 - u ℓ.val)) := rfl
      rw [hu_succ]; refine ⟨by ring, by ring, by ring, by ring⟩
  have hlast_z := hz_trace (Fin.last (k + 1))
  simp only [Fin.val_last] at hlast_z
  have hf_pos : bareDepthLogit W.σ b₁ b_hid θ μ_val = f_pos := by
    unfold bareDepthLogit bareDepthHTrace dotProduct
    rw [sum_pair_two hne _ (fun j h1 h2 => by simp [θ, antipodalBareDepthState, h1, h2])]
    dsimp only
    rw [hlast_z.1, hlast_z.2.1]
    simp only [θ, antipodalBareDepthState, hne.symm, ↓reduceIte]
    dsimp [f_pos]; ring
  have hf_neg : bareDepthLogit W.σ b₁ b_hid θ (-μ_val) = -f_pos := by
    unfold bareDepthLogit bareDepthHTrace dotProduct
    rw [sum_pair_two hne _ (fun j h1 h2 => by simp [θ, antipodalBareDepthState, h1, h2])]
    dsimp only
    rw [hlast_z.2.2.1, hlast_z.2.2.2]
    simp only [θ, antipodalBareDepthState, hne.symm, ↓reduceIte]
    dsimp [f_pos]; ring
  let s_sum : ℕ → ℝ := fun n => symSecant W.σ W.h (z_2 + u n) + symSecant W.σ W.h (z_2 - u n)
  let gain : ℕ → ℝ := fun n => v * β ^ n * ∏ i ∈ Finset.range n, s_sum (k + 1 - i)
  have hgain_succ : ∀ n : ℕ, gain (n + 1) = β * s_sum (k + 1 - n) * gain n := fun n => by
    dsimp [gain]; rw [pow_succ, Finset.prod_range_succ]; ring
  have hδ_trace : ∀ r : Fin (k + 2),
      bareDepthDeltaTrace W b₁ b_hid θ μ_val r.rev j_pos =
        gain r.val * symSecant W.σ W.h (z_2 + u r.rev.val) ∧
      bareDepthDeltaTrace W b₁ b_hid θ μ_val r.rev j_neg =
        -(gain r.val * symSecant W.σ W.h (z_2 - u r.rev.val)) ∧
      bareDepthDeltaTrace W b₁ b_hid θ (-μ_val) r.rev j_pos =
        gain r.val * symSecant W.σ W.h (z_2 - u r.rev.val) ∧
      bareDepthDeltaTrace W b₁ b_hid θ (-μ_val) r.rev j_neg =
        -(gain r.val * symSecant W.σ W.h (z_2 + u r.rev.val)) ∧
      (∀ j : Fin m, j ≠ j_pos → j ≠ j_neg →
        bareDepthDeltaTrace W b₁ b_hid θ μ_val r.rev j = 0 ∧
        bareDepthDeltaTrace W b₁ b_hid θ (-μ_val) r.rev j = 0) := fun r => by
    induction r using Fin.induction with
    | zero =>
      rw [Fin.rev_zero]
      simp only [bareDepthDeltaTrace_last, Fin.val_zero, Fin.val_last, hlast_z.1, hlast_z.2.1,
        hlast_z.2.2.1, hlast_z.2.2.2]
      have hg0 : gain 0 = v := by simp [gain]
      rw [hg0]
      refine ⟨by simp [θ, antipodalBareDepthState]; ring,
        by simp [θ, antipodalBareDepthState, hne.symm]; ring,
        by simp [θ, antipodalBareDepthState]; ring,
        by simp [θ, antipodalBareDepthState, hne.symm]; ring,
        fun j hj1 hj2 => by simp [θ, antipodalBareDepthState, hj1, hj2]⟩
    | succ r ih =>
      obtain ⟨ih1, ih2, ih3, ih4, _⟩ := ih
      simp only [Fin.val_castSucc] at ih1 ih2 ih3 ih4
      rw [Fin.rev_succ, Fin.val_succ, bareDepthDeltaTrace_castSucc, bareDepthDeltaTrace_castSucc]
      rw [show θ.W_hid r.rev = antisymRelayMat j_pos j_neg β from rfl]
      simp_rw [antisymRelayMat_transpose, antisymRelayMat_mulVec hne]
      have hrev_succ : r.rev.succ = r.castSucc.rev := by rw [Fin.rev_castSucc]
      rw [hrev_succ, ih1, ih2, ih3, ih4]
      have hrv : (r.castSucc.rev : ℕ) = k + 1 - r.val := by rw [Fin.val_rev, Fin.val_castSucc]; omega
      rw [hrv]
      have hz_r := hz_trace r.rev.castSucc
      have hsub_eq : gain r.val * symSecant W.σ W.h (z_2 + u (k + 1 - r.val)) -
          -(gain r.val * symSecant W.σ W.h (z_2 - u (k + 1 - r.val))) =
          s_sum (k + 1 - r.val) * gain r.val := by
        dsimp [s_sum]; ring
      have hsub_eq2 : gain r.val * symSecant W.σ W.h (z_2 - u (k + 1 - r.val)) -
          -(gain r.val * symSecant W.σ W.h (z_2 + u (k + 1 - r.val))) =
          s_sum (k + 1 - r.val) * gain r.val := by
        dsimp [s_sum]; ring
      rw [hsub_eq, hsub_eq2, hz_r.1, hz_r.2.1, hz_r.2.2.1, hz_r.2.2.2]
      refine ⟨?_, ?_, ?_, ?_, fun j hj1 hj2 => ?_⟩
      · simp only [↓reduceIte, one_mul]; rw [hgain_succ]; ring
      · simp only [hne.symm, ↓reduceIte, neg_one_mul]; rw [hgain_succ]; ring
      · simp only [↓reduceIte, one_mul]; rw [hgain_succ]; ring
      · simp only [hne.symm, ↓reduceIte, neg_one_mul]; rw [hgain_succ]; ring
      · simp [hj1, hj2]
  have hδ0 := hδ_trace (Fin.last (k + 1))
  rw [Fin.rev_last, Fin.val_last, Fin.val_zero] at hδ0
  have hgain_last : gain (k + 1) * s_sum 0 = v * β ^ (k + 1) * s_prod := by
    have href : ∏ i ∈ Finset.range (k + 1), s_sum (k + 1 - i) =
        ∏ i ∈ Finset.range (k + 1), s_sum (i + 1) := by
      have h1 : ∀ i ∈ Finset.range (k + 1), s_sum (k + 1 - i) = s_sum (k - i + 1) := fun i hi => by
        have hlt : i < k + 1 := Finset.mem_range.mp hi
        congr 1; omega
      rw [Finset.prod_congr rfl h1]
      exact Finset.prod_range_reflect (fun i => s_sum (i + 1)) (k + 1)
    have hfin : s_prod = s_sum 0 * ∏ i ∈ Finset.range (k + 1), s_sum (i + 1) := by
      dsimp [s_prod, s_sum]
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ]
      congr 1
      exact Fin.prod_univ_eq_prod_range
        (fun i => symSecant W.σ W.h (z_2 + u (i + 1)) + symSecant W.σ W.h (z_2 - u (i + 1))) (k + 1)
    dsimp [gain]; rw [href, hfin]; ring
  refine ⟨hf_pos, hf_neg, ?_⟩
  unfold bareDepthValleyStep
  simp only [hf_pos, hf_neg, neg_neg]
  congr 1
  · ext j l
    dsimp only [Matrix.of_apply]
    by_cases h1 : j = j_pos
    · rw [h1, hδ0.1, hδ0.2.2.1]
      have hsum : q * (gain (k + 1) * symSecant W.σ W.h (z_2 + u 0)) +
          q * (gain (k + 1) * symSecant W.σ W.h (z_2 - u 0)) =
          q * (gain (k + 1) * s_sum 0) := by dsimp [s_sum]; ring
      dsimp [θ, antipodalBareDepthState, α', q, f_pos]
      rw [show logisticResidual (v * (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1)))) *
          (gain (k + 1) * symSecant W.σ W.h (z_2 + u 0)) +
          logisticResidual (v * (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1)))) *
          (gain (k + 1) * symSecant W.σ W.h (z_2 - u 0)) =
          q * (gain (k + 1) * s_sum 0) from hsum, hgain_last]
      simp [↓reduceIte]; ring
    · by_cases h2 : j = j_neg
      · rw [h2, hδ0.2.1, hδ0.2.2.2.1]
        have hsum : q * (-(gain (k + 1) * symSecant W.σ W.h (z_2 - u 0))) +
            q * (-(gain (k + 1) * symSecant W.σ W.h (z_2 + u 0))) =
            -(q * (gain (k + 1) * s_sum 0)) := by dsimp [s_sum]; ring
        dsimp [θ, antipodalBareDepthState, α', q, f_pos]
        rw [show logisticResidual (v * (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1)))) *
            (-(gain (k + 1) * symSecant W.σ W.h (z_2 - u 0))) +
            logisticResidual (v * (W.σ (z_2 + u (k + 1)) - W.σ (z_2 - u (k + 1)))) *
            (-(gain (k + 1) * symSecant W.σ W.h (z_2 + u 0))) =
            -(q * (gain (k + 1) * s_sum 0)) from hsum, hgain_last]
        simp [hne.symm]; ring
      · rw [(hδ0.2.2.2.2 j h1 h2).1, (hδ0.2.2.2.2 j h1 h2).2]
        simp [θ, antipodalBareDepthState, h1, h2]
  · ext j
    unfold bareDepthHTrace
    by_cases h1 : j = j_pos
    · rw [h1, hlast_z.1, hlast_z.2.2.1]
      simp [θ, antipodalBareDepthState, v', q, f_pos]; ring
    · by_cases h2 : j = j_neg
      · rw [h2, hlast_z.2.1, hlast_z.2.2.2]
        simp [θ, antipodalBareDepthState, hne.symm, v', q, f_pos]; ring
      · have hzb : bareDepthZTrace W.σ b₁ b_hid θ μ_val (Fin.last (k + 1)) j =
            bareDepthZTrace W.σ b₁ b_hid θ (-μ_val) (Fin.last (k + 1)) j := by
          have hz_all : ∀ ℓ : Fin (k + 2),
              bareDepthZTrace W.σ b₁ b_hid θ μ_val ℓ j =
              bareDepthZTrace W.σ b₁ b_hid θ (-μ_val) ℓ j := fun ℓ => by
            induction ℓ using Fin.induction with
            | zero => simp [bareDepthZTrace_zero, θ, hpos_mv, hneg_mv, h1, h2]
            | succ ℓ _ =>
              simp only [bareDepthZTrace_succ]
              rw [show θ.W_hid ℓ = antisymRelayMat j_pos j_neg β from rfl]
              simp_rw [antisymRelayMat_mulVec hne]
              simp [h1, h2]
          exact hz_all (Fin.last (k + 1))
        rw [hzb]; simp [θ, antipodalBareDepthState, h1, h2]
  · simp [θ, antipodalBareDepthState]

end
end Paper.Library.CoherentFitting.PillarNecessity.OverlappingTwoLayerArrival
