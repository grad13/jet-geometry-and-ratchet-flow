module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.SimultaneousTwoHiddenModel

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel` — Arbitrary-Depth `P_⊥` Model

Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0` concrete activation tokens, `0` limits /
`HasDerivAt` / `sSup`, `0` all-neuron `ℓ_∞` caps) definitions and algebraic lemmas for the
arbitrary-depth `L = k + 2 ≥ 2` (`∀ k : ℕ`) static `meanZeroProj` (`P_⊥`)-centered simultaneous
discrete-jet Cross-Entropy SGD architecture (`r_task = 1`):
1. `SimMultiParam`, parametric witness `witnessSimMultiParam` with projection lemmas, static
   `P_⊥`-centered forward traces (`simMultiZTrace`, `simMultiHTrace`, `simMultiLogit`), and exact
   vertical shift invariance `simMultiLogit_shift_invariant`.
2. Unmodified simultaneous discrete-jet (`symSecant W.σ W.h`) backward trace `simMultiDeltaTrace`,
   all-layer update `simMultiCESGDStep`, `Nat.rec` trajectory `simMultiCESGDTraj`, and bare
   Rademacher initialization `simMultiBareInit` (zero `if`-gates, zero exogenous bias resets).
3. Exact `k = 0` equivalence with `SimultaneousTwoHidden` and layerwise `vecNorm` bounds.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (BareRandomEnsemble)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.SimultaneousTwoHiddenModel
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze (logisticResidual_bounds)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Arbitrary-Depth `P_⊥` Parameters, Forward Traces & Shift Invariance -/

/-- Trainable parameters `(W₁, W_hid, w_out, b_out)` of the depth `L = k + 2 ≥ 2` static
`P_⊥`-centered network (`r_task = 1`). -/
structure SimMultiParam (k m d : ℕ) where
  W₁ : Matrix (Fin m) (Fin d) ℝ
  W_hid : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ
  w_out : Fin m → ℝ
  b_out : ℝ

/-- Concrete parametric witness of `SimMultiParam k m d` for arbitrary `(k, m, d)`. -/
def witnessSimMultiParam (k m d : ℕ) : SimMultiParam k m d := ⟨0, 0, 0, 0⟩

lemma witnessSimMultiParam_fields (k m d : ℕ) :
    (witnessSimMultiParam k m d).W₁ = 0 ∧ (witnessSimMultiParam k m d).W_hid = 0 ∧
    (witnessSimMultiParam k m d).w_out = 0 ∧ (witnessSimMultiParam k m d).b_out = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

@[ext]
lemma simMultiParam_ext {k m d : ℕ} {θ₁ θ₂ : SimMultiParam k m d}
    (h₁ : θ₁.W₁ = θ₂.W₁) (h_hid : θ₁.W_hid = θ₂.W_hid)
    (h_out : θ₁.w_out = θ₂.w_out) (h_b : θ₁.b_out = θ₂.b_out) : θ₁ = θ₂ := by
  cases θ₁; cases θ₂; simp only [SimMultiParam.mk.injEq]; exact ⟨h₁, h_hid, h_out, h_b⟩

/-- Static `P_⊥`-centered forward pre-activation trace across all `L = k + 2` hidden layers,
anchored statically at `z_2 : ℝ` (`0` dynamic bias resets). -/
def simMultiZTrace {k m d : ℕ} (σ : ℝ → ℝ) (z_2 : ℝ) (θ : SimMultiParam k m d)
    (x : Fin d → ℝ) : Fin (k + 2) → Fin m → ℝ :=
  Fin.induction
    (fun i => meanZeroProj (θ.W₁ *ᵥ x) i + z_2)
    (fun ℓ z_prev i =>
      meanZeroProj (θ.W_hid ℓ *ᵥ meanZeroProj (fun j => σ (z_prev j))) i + z_2)

/-- Static `P_⊥`-centered post-activation trace `h̃_ℓ(x) = P_⊥(σ(z_ℓ(x)))`. -/
def simMultiHTrace {k m d : ℕ} (σ : ℝ → ℝ) (z_2 : ℝ) (θ : SimMultiParam k m d)
    (x : Fin d → ℝ) (ℓ : Fin (k + 2)) : Fin m → ℝ :=
  meanZeroProj (fun j => σ (simMultiZTrace σ z_2 θ x ℓ j))

/-- Linear readout logit `⟨w_out, h̃_{k+1}(x)⟩ + b_out`. -/
def simMultiLogit {k m d : ℕ} (σ : ℝ → ℝ) (z_2 : ℝ) (θ : SimMultiParam k m d)
    (x : Fin d → ℝ) : ℝ :=
  θ.w_out ⬝ᵥ simMultiHTrace σ z_2 θ x (Fin.last (k + 1)) + θ.b_out

lemma simMultiZTrace_zero {k m d : ℕ} (σ : ℝ → ℝ) (z_2 : ℝ) (θ : SimMultiParam k m d)
    (x : Fin d → ℝ) :
    simMultiZTrace σ z_2 θ x 0 = fun i => meanZeroProj (θ.W₁ *ᵥ x) i + z_2 := by
  simp [simMultiZTrace]

lemma simMultiZTrace_succ {k m d : ℕ} (σ : ℝ → ℝ) (z_2 : ℝ) (θ : SimMultiParam k m d)
    (x : Fin d → ℝ) (ℓ : Fin (k + 1)) :
    simMultiZTrace σ z_2 θ x ℓ.succ = fun i =>
      meanZeroProj (θ.W_hid ℓ *ᵥ meanZeroProj (fun j => σ (simMultiZTrace σ z_2 θ x ℓ.castSucc j)))
        i + z_2 := by
  simp [simMultiZTrace]

lemma simMultiZTrace_zero_neg {k m d : ℕ} (σ : ℝ → ℝ) (z_2 : ℝ) (θ : SimMultiParam k m d)
    (μ : Fin d → ℝ) (i : Fin m) :
    simMultiZTrace σ z_2 θ (-μ) 0 i - z_2 = -(simMultiZTrace σ z_2 θ μ 0 i - z_2) := by
  rw [simMultiZTrace_zero, simMultiZTrace_zero]; dsimp only
  rw [Matrix.mulVec_neg, meanZeroProj_neg, Pi.neg_apply]; ring

lemma simMultiHTrace_meanZero {k m d : ℕ} (σ : ℝ → ℝ) (z_2 : ℝ) (θ : SimMultiParam k m d)
    (x : Fin d → ℝ) (ℓ : Fin (k + 2)) :
    meanZeroProj (simMultiHTrace σ z_2 θ x ℓ) = simMultiHTrace σ z_2 θ x ℓ :=
  meanZeroProj_idem _

lemma simMultiZTrace_sub_meanZero {k m d : ℕ} (σ : ℝ → ℝ) (z_2 : ℝ) (θ : SimMultiParam k m d)
    (x : Fin d → ℝ) (ℓ : Fin (k + 2)) :
    meanZeroProj (fun i => simMultiZTrace σ z_2 θ x ℓ i - z_2) =
      fun i => simMultiZTrace σ z_2 θ x ℓ i - z_2 := by
  induction ℓ using Fin.cases with
  | zero => rw [simMultiZTrace_zero]; simpa [sub_add_cancel_right] using meanZeroProj_idem _
  | succ j => rw [simMultiZTrace_succ]; simpa [sub_add_cancel_right] using meanZeroProj_idem _

lemma simMultiZTrace_shift_invariant (σ : ℝ → ℝ) (C_0 : ℝ) {k m d : ℕ} (z_2 : ℝ)
    (θ : SimMultiParam k m d) (x : Fin d → ℝ) (ℓ : Fin (k + 2)) :
    simMultiZTrace (fun z => σ z + C_0) z_2 θ x ℓ = simMultiZTrace σ z_2 θ x ℓ := by
  induction ℓ using Fin.induction with
  | zero => rw [simMultiZTrace_zero, simMultiZTrace_zero]
  | succ j ih =>
    rw [simMultiZTrace_succ, simMultiZTrace_succ, ih]
    have hproj : meanZeroProj (fun r => σ (simMultiZTrace σ z_2 θ x j.castSucc r) + C_0) =
        meanZeroProj (fun r => σ (simMultiZTrace σ z_2 θ x j.castSucc r)) := by
      rw [show (fun r => σ (simMultiZTrace σ z_2 θ x j.castSucc r) + C_0) =
        (fun r => σ (simMultiZTrace σ z_2 θ x j.castSucc r)) + (fun _ => C_0) from rfl,
        meanZeroProj_add, meanZeroProj_const, add_zero]
    rw [hproj]

/-- **Exact Vertical Shift Invariance**: adding any constant `C_0` to `σ` leaves
`simMultiHTrace`, `simMultiZTrace` (at every `ℓ.succ`), and `simMultiLogit` identically invariant. -/
theorem simMultiLogit_shift_invariant (σ : ℝ → ℝ) (C_0 : ℝ) {k m d : ℕ} (z_2 : ℝ)
    (θ : SimMultiParam k m d) (x : Fin d → ℝ) :
    (∀ ℓ : Fin (k + 2),
      simMultiHTrace (fun z => σ z + C_0) z_2 θ x ℓ = simMultiHTrace σ z_2 θ x ℓ) ∧
    (∀ ℓ : Fin (k + 1),
      simMultiZTrace (fun z => σ z + C_0) z_2 θ x ℓ.succ = simMultiZTrace σ z_2 θ x ℓ.succ) ∧
    simMultiLogit (fun z => σ z + C_0) z_2 θ x = simMultiLogit σ z_2 θ x := by
  have hh : ∀ ℓ : Fin (k + 2),
      simMultiHTrace (fun z => σ z + C_0) z_2 θ x ℓ = simMultiHTrace σ z_2 θ x ℓ := fun ℓ => by
    unfold simMultiHTrace; rw [simMultiZTrace_shift_invariant σ C_0 z_2 θ x ℓ]
    rw [show (fun j => σ (simMultiZTrace σ z_2 θ x ℓ j) + C_0) =
      (fun j => σ (simMultiZTrace σ z_2 θ x ℓ j)) + (fun _ => C_0) from rfl,
      meanZeroProj_add, meanZeroProj_const, add_zero]
  refine ⟨hh, fun ℓ => simMultiZTrace_shift_invariant σ C_0 z_2 θ x ℓ.succ, ?_⟩
  unfold simMultiLogit; rw [hh (Fin.last (k + 1))]

/-! ## Section 2 — Unmodified Discrete-Jet Backprop, Simultaneous CE-SGD & Bare Init -/

/-- Unmodified discrete-jet (`symSecant W.σ W.h`) backward error trace from `Fin.last (k + 1)`
down to `0` (`0` `if`-gates, `0` exogenous normalization). -/
def simMultiDeltaTrace {k m d : ℕ} (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    (θ : SimMultiParam k m d) (x : Fin d → ℝ) (ℓ : Fin (k + 2)) : Fin m → ℝ :=
  Fin.induction
    (meanZeroProj (fun i =>
      symSecant W.σ W.h (simMultiZTrace W.σ z_2 θ x (Fin.last (k + 1)) i) *
        meanZeroProj θ.w_out i))
    (fun r δ_next =>
      meanZeroProj (fun j =>
        symSecant W.σ W.h (simMultiZTrace W.σ z_2 θ x r.rev.castSucc j) *
          meanZeroProj ((θ.W_hid r.rev)ᵀ *ᵥ δ_next) j))
    ℓ.rev

lemma simMultiDeltaTrace_last {k m d : ℕ} (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    (θ : SimMultiParam k m d) (x : Fin d → ℝ) :
    simMultiDeltaTrace W z_2 θ x (Fin.last (k + 1)) =
      meanZeroProj (fun i =>
        symSecant W.σ W.h (simMultiZTrace W.σ z_2 θ x (Fin.last (k + 1)) i) *
          meanZeroProj θ.w_out i) := by
  simp [simMultiDeltaTrace]

lemma simMultiDeltaTrace_castSucc {k m d : ℕ} (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    (θ : SimMultiParam k m d) (x : Fin d → ℝ) (ℓ : Fin (k + 1)) :
    simMultiDeltaTrace W z_2 θ x ℓ.castSucc =
      meanZeroProj (fun j =>
        symSecant W.σ W.h (simMultiZTrace W.σ z_2 θ x ℓ.castSucc j) *
          meanZeroProj ((θ.W_hid ℓ)ᵀ *ᵥ simMultiDeltaTrace W z_2 θ x ℓ.succ) j) := by
  unfold simMultiDeltaTrace
  rw [Fin.rev_castSucc, Fin.induction_succ, Fin.rev_rev, Fin.rev_succ]

lemma simMultiDeltaTrace_meanZero {k m d : ℕ} (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    (θ : SimMultiParam k m d) (x : Fin d → ℝ) (ℓ : Fin (k + 2)) :
    meanZeroProj (simMultiDeltaTrace W z_2 θ x ℓ) = simMultiDeltaTrace W z_2 θ x ℓ := by
  induction ℓ using Fin.lastCases with
  | last => rw [simMultiDeltaTrace_last]; exact meanZeroProj_idem _
  | cast j => rw [simMultiDeltaTrace_castSucc]; exact meanZeroProj_idem _

/-- Positive/negative logistic Cross-Entropy residuals `q_+(θ), q_-(θ) ∈ (0, 1)`. -/
def simMultiQPos (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (μ : Fin d → ℝ) (θ : SimMultiParam k m d) : ℝ :=
  logisticResidual (simMultiLogit W.σ z_2 θ μ)

def simMultiQNeg (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (μ : Fin d → ℝ) (θ : SimMultiParam k m d) : ℝ :=
  logisticResidual (-simMultiLogit W.σ z_2 θ (-μ))

lemma simMultiQ_bounds (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (μ : Fin d → ℝ) (θ : SimMultiParam k m d) :
    (0 < simMultiQPos W z_2 μ θ ∧ simMultiQPos W z_2 μ θ < 1) ∧
    (0 < simMultiQNeg W z_2 μ θ ∧ simMultiQNeg W z_2 μ θ < 1) :=
  ⟨logisticResidual_bounds _, logisticResidual_bounds _⟩

/-- Exact simultaneous discrete-jet Cross-Entropy SGD step updating all `k + 3` tensors
`(W₁, W_hid 0, ..., W_hid k, w_out, b_out)` on `(±μ, ±1)` (`0` `if`-gates, `0` bias resets). -/
def simMultiCESGDStep (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (μ : Fin d → ℝ) (η₁ : ℝ) (η_hid : Fin (k + 1) → ℝ) (η_out η_b : ℝ)
    (θ : SimMultiParam k m d) : SimMultiParam k m d :=
  let q_plus := simMultiQPos W z_2 μ θ
  let q_minus := simMultiQNeg W z_2 μ θ
  let δ_plus := simMultiDeltaTrace W z_2 θ μ
  let δ_minus := simMultiDeltaTrace W z_2 θ (-μ)
  let h_plus := simMultiHTrace W.σ z_2 θ μ
  let h_minus := simMultiHTrace W.σ z_2 θ (-μ)
  let top := Fin.last (k + 1)
  { W₁ := Matrix.of fun j c =>
      θ.W₁ j c + (η₁ / 2) * (q_plus * δ_plus 0 j + q_minus * δ_minus 0 j) * μ c
    W_hid := fun ℓ => Matrix.of fun i j =>
      θ.W_hid ℓ i j + (η_hid ℓ / 2) *
        (q_plus * δ_plus ℓ.succ i * h_plus ℓ.castSucc j -
         q_minus * δ_minus ℓ.succ i * h_minus ℓ.castSucc j)
    w_out := fun j =>
      θ.w_out j + (η_out / 2) * (q_plus * h_plus top j - q_minus * h_minus top j)
    b_out := θ.b_out + (η_b / 2) * (q_plus - q_minus) }

lemma simMultiCESGDStep_fields (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (μ : Fin d → ℝ) (η₁ : ℝ) (η_hid : Fin (k + 1) → ℝ) (η_out η_b : ℝ)
    (θ : SimMultiParam k m d) :
    let step := simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b θ
    step.W₁ = Matrix.of (fun j c => θ.W₁ j c + (η₁ / 2) *
      (simMultiQPos W z_2 μ θ * simMultiDeltaTrace W z_2 θ μ 0 j +
       simMultiQNeg W z_2 μ θ * simMultiDeltaTrace W z_2 θ (-μ) 0 j) * μ c) ∧
    (∀ ℓ : Fin (k + 1), step.W_hid ℓ = Matrix.of fun i j => θ.W_hid ℓ i j + (η_hid ℓ / 2) *
      (simMultiQPos W z_2 μ θ * simMultiDeltaTrace W z_2 θ μ ℓ.succ i *
         simMultiHTrace W.σ z_2 θ μ ℓ.castSucc j -
       simMultiQNeg W z_2 μ θ * simMultiDeltaTrace W z_2 θ (-μ) ℓ.succ i *
         simMultiHTrace W.σ z_2 θ (-μ) ℓ.castSucc j)) ∧
    step.w_out = (fun j => θ.w_out j + (η_out / 2) *
      (simMultiQPos W z_2 μ θ * simMultiHTrace W.σ z_2 θ μ (Fin.last (k + 1)) j -
       simMultiQNeg W z_2 μ θ * simMultiHTrace W.σ z_2 θ (-μ) (Fin.last (k + 1)) j)) ∧
    step.b_out = θ.b_out + (η_b / 2) * (simMultiQPos W z_2 μ θ - simMultiQNeg W z_2 μ θ) :=
  ⟨rfl, fun _ => rfl, rfl, rfl⟩

/-- Unconditional `Nat.rec` trajectory of `simMultiCESGDStep` (`0` `if`-gates, `0` bias resets). -/
def simMultiCESGDTraj (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (μ : Fin d → ℝ) (η₁ : ℝ) (η_hid : Fin (k + 1) → ℝ) (η_out η_b : ℝ)
    (θ_0 : SimMultiParam k m d) : ℕ → SimMultiParam k m d
  | 0 => θ_0
  | t + 1 => simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b
      (simMultiCESGDTraj W z_2 μ η₁ η_hid η_out η_b θ_0 t)

/-- Pure data-blind i.i.d. Rademacher initialization `(W₁, W_hid, w_out, b_out = 0)`
from `BareRandomEnsemble k m d 1`. -/
def simMultiBareInit {k m d : ℕ} (σ_1 σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d 1) : SimMultiParam k m d where
  W₁ := radMatrix m d σ_1 ω.1
  W_hid := fun ℓ => radMatrix m m σ_hid (ω.2.1 ℓ)
  w_out := radRow σ_out (ω.2.2 0)
  b_out := 0

lemma simMultiBareInit_norms {k m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (σ_1 σ_hid σ_out : ℝ) (ω : BareRandomEnsemble k m d 1) :
    vecNormSq (simMultiBareInit σ_1 σ_hid σ_out ω).w_out = σ_out ^ 2 ∧
    frobSq (simMultiBareInit σ_1 σ_hid σ_out ω).W₁ = (m : ℝ) * σ_1 ^ 2 ∧
    (∀ ℓ : Fin (k + 1),
      frobSq ((simMultiBareInit σ_1 σ_hid σ_out ω).W_hid ℓ) = (m : ℝ) * σ_hid ^ 2) :=
  ⟨radRow_normSq hm σ_out (ω.2.2 0), radMatrix_frobSq hd σ_1 ω.1,
    fun ℓ => radMatrix_frobSq hm σ_hid (ω.2.1 ℓ)⟩

/-! ## Section 3 — Exact `k = 0` Equivalence & Layerwise Algebraic/Norm Bounds -/

/-- Embed `SimultaneousTwoHiddenParam 1 m d` into `SimMultiParam 0 m d`. -/
def ofTwoHiddenParam {m d : ℕ} (θ : SimultaneousTwoHiddenParam 1 m d) : SimMultiParam 0 m d where
  W₁ := θ.W₁; W_hid := fun _ => θ.W₂; w_out := θ.W₃ 0; b_out := θ.b₃ 0

/-- Project `SimMultiParam 0 m d` to `SimultaneousTwoHiddenParam 1 m d`. -/
def toTwoHiddenParam {m d : ℕ} (θ : SimMultiParam 0 m d) : SimultaneousTwoHiddenParam 1 m d where
  W₁ := θ.W₁; W₂ := θ.W_hid 0; W₃ := Matrix.of fun _ j => θ.w_out j; b₃ := fun _ => θ.b_out

lemma toTwoHiddenParam_ofTwoHiddenParam {m d : ℕ} (θ : SimultaneousTwoHiddenParam 1 m d) :
    toTwoHiddenParam (ofTwoHiddenParam θ) = θ := by
  cases θ; simp only [toTwoHiddenParam, ofTwoHiddenParam, SimultaneousTwoHiddenParam.mk.injEq,
    true_and]
  exact ⟨by ext a j; fin_cases a; rfl, by ext a; fin_cases a; rfl⟩

lemma ofTwoHiddenParam_toTwoHiddenParam {m d : ℕ} (θ : SimMultiParam 0 m d) :
    ofTwoHiddenParam (toTwoHiddenParam θ) = θ := by
  apply simMultiParam_ext <;> simp [ofTwoHiddenParam, toTwoHiddenParam]
  · funext ℓ; fin_cases ℓ; rfl
  · rfl

lemma simMultiTrace_k0_eq {m d : ℕ} (σ : ℝ → ℝ) (z_2 : ℝ)
    (θ : SimultaneousTwoHiddenParam 1 m d) (x : Fin d → ℝ) :
    simMultiZTrace σ z_2 (ofTwoHiddenParam θ) x 0 = simZ1 z_2 θ x ∧
    simMultiHTrace σ z_2 (ofTwoHiddenParam θ) x 0 = simH1 σ z_2 θ x ∧
    simMultiZTrace σ z_2 (ofTwoHiddenParam θ) x (Fin.last 1) = simZ2 σ z_2 θ x ∧
    simMultiHTrace σ z_2 (ofTwoHiddenParam θ) x (Fin.last 1) = simH2 σ z_2 θ x ∧
    simMultiLogit σ z_2 (ofTwoHiddenParam θ) x = simLogit σ z_2 θ 0 x := by
  have hz0 : simMultiZTrace σ z_2 (ofTwoHiddenParam θ) x 0 = simZ1 z_2 θ x := by
    rw [simMultiZTrace_zero]; rfl
  have hh0 : simMultiHTrace σ z_2 (ofTwoHiddenParam θ) x 0 = simH1 σ z_2 θ x := by
    unfold simMultiHTrace simH1; rw [hz0]
  have hz1 : simMultiZTrace σ z_2 (ofTwoHiddenParam θ) x (Fin.last 1) = simZ2 σ z_2 θ x := by
    change simMultiZTrace σ z_2 (ofTwoHiddenParam θ) x (0 : Fin 1).succ = simZ2 σ z_2 θ x
    rw [simMultiZTrace_succ, Fin.castSucc_zero, hz0]; rfl
  have hh1 : simMultiHTrace σ z_2 (ofTwoHiddenParam θ) x (Fin.last 1) = simH2 σ z_2 θ x := by
    unfold simMultiHTrace simH2; rw [hz1]
  refine ⟨hz0, hh0, hz1, hh1, by unfold simMultiLogit simLogit; rw [hh1]; rfl⟩

lemma simMultiCESGDStep_k0_eq (W : OrderKJetMotherWavelet) (z_2 : ℝ) {m d : ℕ}
    (μ : Fin d → ℝ) (η₁ η₂ η₃ η_b3 : ℝ) (θ : SimultaneousTwoHiddenParam 1 m d) :
    simMultiCESGDStep W z_2 μ η₁ (fun _ => η₂) η₃ η_b3 (ofTwoHiddenParam θ) =
      ofTwoHiddenParam (simCESGDStep W z_2 μ η₁ η₂ η₃ η_b3 θ) := by
  have hp := simMultiTrace_k0_eq W.σ z_2 θ μ; have hm := simMultiTrace_k0_eq W.σ z_2 θ (-μ)
  have hqp : simMultiQPos W z_2 μ (ofTwoHiddenParam θ) =
      logisticResidual (simLogit W.σ z_2 θ 0 μ) := by unfold simMultiQPos; rw [hp.2.2.2.2]
  have hqm : simMultiQNeg W z_2 μ (ofTwoHiddenParam θ) =
      logisticResidual (-simLogit W.σ z_2 θ 0 (-μ)) := by unfold simMultiQNeg; rw [hm.2.2.2.2]
  have hδ1p : simMultiDeltaTrace W z_2 (ofTwoHiddenParam θ) μ (Fin.last 1) =
      meanZeroProj (fun i => symSecant W.σ W.h (simZ2 W.σ z_2 θ μ i) * meanZeroProj (θ.W₃ 0) i) := by
    rw [simMultiDeltaTrace_last, hp.2.2.1]; rfl
  have hδ1m : simMultiDeltaTrace W z_2 (ofTwoHiddenParam θ) (-μ) (Fin.last 1) =
      meanZeroProj (fun i => symSecant W.σ W.h (simZ2 W.σ z_2 θ (-μ) i) * meanZeroProj (θ.W₃ 0) i) := by
    rw [simMultiDeltaTrace_last, hm.2.2.1]; rfl
  have hδ0p : simMultiDeltaTrace W z_2 (ofTwoHiddenParam θ) μ 0 =
      meanZeroProj (fun j => symSecant W.σ W.h (simZ1 z_2 θ μ j) *
        meanZeroProj ((θ.W₂)ᵀ *ᵥ simMultiDeltaTrace W z_2 (ofTwoHiddenParam θ) μ (Fin.last 1)) j) := by
    change simMultiDeltaTrace W z_2 (ofTwoHiddenParam θ) μ (0 : Fin 1).castSucc = _
    rw [simMultiDeltaTrace_castSucc, Fin.castSucc_zero, hp.1]; rfl
  have hδ0m : simMultiDeltaTrace W z_2 (ofTwoHiddenParam θ) (-μ) 0 =
      meanZeroProj (fun j => symSecant W.σ W.h (simZ1 z_2 θ (-μ) j) *
        meanZeroProj ((θ.W₂)ᵀ *ᵥ simMultiDeltaTrace W z_2 (ofTwoHiddenParam θ) (-μ) (Fin.last 1)) j) := by
    change simMultiDeltaTrace W z_2 (ofTwoHiddenParam θ) (-μ) (0 : Fin 1).castSucc = _
    rw [simMultiDeltaTrace_castSucc, Fin.castSucc_zero, hm.1]; rfl
  have hlast : (0 : Fin 1).succ = Fin.last 1 := rfl
  have hcast : (0 : Fin 1).castSucc = 0 := rfl
  have htop : Fin.last (0 + 1) = Fin.last 1 := rfl
  apply simMultiParam_ext
  · ext j c; simp only [simMultiCESGDStep, simCESGDStep, Matrix.of_apply]
    rw [hqp, hqm, hδ0p, hδ0m, hδ1p, hδ1m]; rfl
  · ext ℓ i j; obtain rfl : ℓ = 0 := Fin.ext (by omega)
    simp only [simMultiCESGDStep, simCESGDStep, Matrix.of_apply]
    rw [hlast, hcast, hqp, hqm, hδ1p, hδ1m, hp.2.1, hm.2.1]; rfl
  · ext j; simp only [simMultiCESGDStep, simCESGDStep]
    rw [htop, hqp, hqm, hp.2.2.2.1, hm.2.2.2.1]; rfl
  · simp only [simMultiCESGDStep, simCESGDStep]; rw [hqp, hqm]; rfl

/-- Layer-1 centered feature `Δz₁(θ, μ) := P_⊥(W₁ μ)` at arbitrary depth `k`. -/
def simMultiDz1 {k m d : ℕ} (θ : SimMultiParam k m d) (μ : Fin d → ℝ) : Fin m → ℝ :=
  meanZeroProj (θ.W₁ *ᵥ μ)

lemma simMultiDz1_succ (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (μ : Fin d → ℝ) {R_mu : ℝ} (hμ : vecNormSq μ = R_mu ^ 2)
    (η₁ : ℝ) (η_hid : Fin (k + 1) → ℝ) (η_out η_b : ℝ) (θ : SimMultiParam k m d) :
    simMultiDz1 (simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b θ) μ = simMultiDz1 θ μ +
      ((η₁ * R_mu ^ 2) / 2) •
        (simMultiQPos W z_2 μ θ • simMultiDeltaTrace W z_2 θ μ 0 +
         simMultiQNeg W z_2 μ θ • simMultiDeltaTrace W z_2 θ (-μ) 0) := by
  have hm_dot : ∑ c : Fin d, μ c * μ c = R_mu ^ 2 := by
    have : (∑ c : Fin d, μ c * μ c) = vecNormSq μ := by
      unfold vecNormSq; exact Finset.sum_congr rfl fun c _ => (sq (μ c)).symm
    rw [this, hμ]
  have hmul : (simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b θ).W₁ *ᵥ μ = θ.W₁ *ᵥ μ +
      ((η₁ * R_mu ^ 2) / 2) •
        (simMultiQPos W z_2 μ θ • simMultiDeltaTrace W z_2 θ μ 0 +
         simMultiQNeg W z_2 μ θ • simMultiDeltaTrace W z_2 θ (-μ) 0) := by
    ext j
    simp only [simMultiCESGDStep, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hm_dot]
    ring
  unfold simMultiDz1
  rw [hmul, meanZeroProj_add, meanZeroProj_smul, meanZeroProj_add, meanZeroProj_smul,
    meanZeroProj_smul, simMultiDeltaTrace_meanZero, simMultiDeltaTrace_meanZero]

private lemma vecNorm_meanZeroProj_sigma_diff_le (W : OrderKJetMotherWavelet) {m : ℕ}
    (u v : Fin m → ℝ) :
    vecNorm (meanZeroProj (fun i => W.σ (u i)) - meanZeroProj (fun i => W.σ (v i))) ≤
      W.L_σ * vecNorm (u - v) := by
  rw [← meanZeroProj_sub]; refine (vecNorm_meanZeroProj_le _).trans ?_
  have hsq : vecNormSq (fun i => W.σ (u i) - W.σ (v i)) ≤ W.L_σ ^ 2 * vecNormSq (u - v) := by
    unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    have hl : |W.σ (u i) - W.σ (v i)| ≤ W.L_σ * |u i - v i| := W.hσ_lip (u i) (v i)
    rw [← sq_abs (W.σ (u i) - W.σ (v i)), Pi.sub_apply, ← sq_abs (u i - v i), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hl 2
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq W.hL_pos.le] at hrt

lemma simMultiHTrace_sub_norm_le (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (θ₁ θ₂ : SimMultiParam k m d) (x : Fin d → ℝ) (ℓ : Fin (k + 2)) :
    vecNorm (simMultiHTrace W.σ z_2 θ₁ x ℓ - simMultiHTrace W.σ z_2 θ₂ x ℓ) ≤
      W.L_σ * vecNorm (simMultiZTrace W.σ z_2 θ₁ x ℓ - simMultiZTrace W.σ z_2 θ₂ x ℓ) :=
  vecNorm_meanZeroProj_sigma_diff_le W _ _

lemma simMultiHTrace_norm_le (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (θ : SimMultiParam k m d) (x : Fin d → ℝ) (ℓ : Fin (k + 2)) :
    vecNorm (simMultiHTrace W.σ z_2 θ x ℓ) ≤
      W.L_σ * vecNorm (fun i => simMultiZTrace W.σ z_2 θ x ℓ i - z_2) := by
  have h := vecNorm_meanZeroProj_sigma_diff_le W (simMultiZTrace W.σ z_2 θ x ℓ) (fun _ => z_2)
  rwa [meanZeroProj_const, sub_zero] at h

private lemma vecNorm_meanZeroProj_symSecant_mul_le (W : OrderKJetMotherWavelet) {m : ℕ}
    (z v : Fin m → ℝ) :
    vecNorm (meanZeroProj (fun i => symSecant W.σ W.h (z i) * v i)) ≤ W.L_σ * vecNorm v := by
  refine (vecNorm_meanZeroProj_le _).trans ?_
  have hsq : vecNormSq (fun i => symSecant W.σ W.h (z i) * v i) ≤ W.L_σ ^ 2 * vecNormSq v := by
    unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    have hb := (W.symSecant_regularity (z i) 0).1
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1 hb.2 2) (sq_nonneg _)
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq W.hL_pos.le] at hrt

lemma simMultiDeltaTrace_last_norm_le (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (θ : SimMultiParam k m d) (x : Fin d → ℝ) :
    vecNorm (simMultiDeltaTrace W z_2 θ x (Fin.last (k + 1))) ≤
      W.L_σ * vecNorm (meanZeroProj θ.w_out) := by
  rw [simMultiDeltaTrace_last]; exact vecNorm_meanZeroProj_symSecant_mul_le W _ _

lemma simMultiDeltaTrace_castSucc_norm_le (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (θ : SimMultiParam k m d) (x : Fin d → ℝ) (ℓ : Fin (k + 1)) :
    vecNorm (simMultiDeltaTrace W z_2 θ x ℓ.castSucc) ≤
      W.L_σ * vecNorm ((θ.W_hid ℓ)ᵀ *ᵥ simMultiDeltaTrace W z_2 θ x ℓ.succ) := by
  rw [simMultiDeltaTrace_castSucc]
  exact (vecNorm_meanZeroProj_symSecant_mul_le W _ _).trans
    (mul_le_mul_of_nonneg_left (vecNorm_meanZeroProj_le _) W.hL_pos.le)

end
end Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
