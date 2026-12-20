module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.GaussNewtonHarmonicDecay
public import Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
public import Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
public import Paper.Library.CoherentFitting.RandomEnsemble.PullbackTails
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.LargeStepCatapult


/-!
# `BareMLP.ModelDef`

Standard bare multiclass MLP parameter block (`BareMLPParam`), forward traces
(`bareMLPZTrace`, `bareMLPHTrace`, `bareMLPLogit`), softmax cross-entropy loss/gradient,
simultaneous discrete-jet backprop (`bareMLPDeltaTrace`), all-layer CE-SGD trajectory
(`bareMLPCESGDTraj`), and Law-4 output common-mode conservation.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_zero vecNorm_smul
    vecNorm_add_le vecNorm_sub_le vecNorm_sum_le dotProduct_le_vecNorm_mul)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
  (radRow radMatrix radRow_normSq radMatrix_frobSq)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (BareRandomEnsemble)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)

noncomputable section
set_option autoImplicit false
/-! ## Section 1 — Standard Bare MLP Parameters, Forward Traces & Softmax Cross-Entropy -/

/-- Trainable parameters `(W₁, b₁, W_hid, b_hid, W_out, b_out)` of the standard bare
depth `L = k + 2 ≥ 2` multiclass MLP (`C` classes, width `m`, input dimension `d`, zero `P_⊥`). -/
structure BareMLPParam (k m d C : ℕ) where
  W₁ : Matrix (Fin m) (Fin d) ℝ
  b₁ : Fin m → ℝ
  W_hid : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ
  b_hid : Fin (k + 1) → Fin m → ℝ
  W_out : Matrix (Fin C) (Fin m) ℝ
  b_out : Fin C → ℝ

/-- Concrete parametric witness of `BareMLPParam k m d C` for arbitrary `(k, m, d, C)`. -/
def witnessBareMLPParam (k m d C : ℕ) : BareMLPParam k m d C := ⟨0, 0, 0, 0, 0, 0⟩

lemma witnessBareMLPParam_fields (k m d C : ℕ) :
    (witnessBareMLPParam k m d C).W₁ = 0 ∧ (witnessBareMLPParam k m d C).b₁ = 0 ∧
    (witnessBareMLPParam k m d C).W_hid = 0 ∧ (witnessBareMLPParam k m d C).b_hid = 0 ∧
    (witnessBareMLPParam k m d C).W_out = 0 ∧ (witnessBareMLPParam k m d C).b_out = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

@[ext]
lemma bareMLPParam_ext {k m d C : ℕ} {θ₁ θ₂ : BareMLPParam k m d C}
    (hW1 : θ₁.W₁ = θ₂.W₁) (hb1 : θ₁.b₁ = θ₂.b₁)
    (hWhid : θ₁.W_hid = θ₂.W_hid) (hbhid : θ₁.b_hid = θ₂.b_hid)
    (hWout : θ₁.W_out = θ₂.W_out) (hbout : θ₁.b_out = θ₂.b_out) : θ₁ = θ₂ := by
  cases θ₁; cases θ₂; simp only [BareMLPParam.mk.injEq]
  exact ⟨hW1, hb1, hWhid, hbhid, hWout, hbout⟩

/-- Unmodified bare forward pre-activation trace `z_0, ..., z_{k+1}` (`0` `P_⊥`, `0` fixed `z_2`). -/
def bareMLPZTrace {k m d C : ℕ} (σ : ℝ → ℝ) (θ : BareMLPParam k m d C)
    (x : Fin d → ℝ) : Fin (k + 2) → Fin m → ℝ :=
  Fin.induction
    (fun i => (θ.W₁ *ᵥ x) i + θ.b₁ i)
    (fun ℓ z_prev i => (θ.W_hid ℓ *ᵥ (fun j => σ (z_prev j))) i + θ.b_hid ℓ i)

/-- Unmodified bare post-activation trace `h_ℓ(x) = σ ∘ z_ℓ(x)`. -/
def bareMLPHTrace {k m d C : ℕ} (σ : ℝ → ℝ) (θ : BareMLPParam k m d C)
    (x : Fin d → ℝ) (ℓ : Fin (k + 2)) : Fin m → ℝ :=
  fun i => σ (bareMLPZTrace σ θ x ℓ i)

/-- Linear multiclass readout logits `W_out h_{k+1}(x) + b_out`. -/
def bareMLPLogit {k m d C : ℕ} (σ : ℝ → ℝ) (θ : BareMLPParam k m d C)
    (x : Fin d → ℝ) : Fin C → ℝ :=
  θ.W_out *ᵥ bareMLPHTrace σ θ x (Fin.last (k + 1)) + θ.b_out

lemma bareMLPZTrace_zero {k m d C : ℕ} (σ : ℝ → ℝ) (θ : BareMLPParam k m d C)
    (x : Fin d → ℝ) :
    bareMLPZTrace σ θ x 0 = θ.W₁ *ᵥ x + θ.b₁ := by
  ext i; simp [bareMLPZTrace]

lemma bareMLPZTrace_succ {k m d C : ℕ} (σ : ℝ → ℝ) (θ : BareMLPParam k m d C)
    (x : Fin d → ℝ) (ℓ : Fin (k + 1)) :
    bareMLPZTrace σ θ x ℓ.succ =
      θ.W_hid ℓ *ᵥ bareMLPHTrace σ θ x ℓ.castSucc + θ.b_hid ℓ := by
  ext i; simp only [bareMLPZTrace, Fin.induction_succ, Pi.add_apply]; rfl

/-- Per-sample multiclass softmax cross-entropy loss `infoNCELoss 1 y_c (bareMLPLogit σ θ x)`. -/
def bareMLPSampleCELoss {k m d C : ℕ} (σ : ℝ → ℝ) (θ : BareMLPParam k m d C)
    (x : Fin d → ℝ) (y_c : Fin C) : ℝ :=
  infoNCELoss 1 y_c (bareMLPLogit σ θ x)

/-- Empirical `N`-sample multiclass softmax cross-entropy loss. -/
def bareMLPEmpCELoss {k m d C N : ℕ} (σ : ℝ → ℝ) (θ : BareMLPParam k m d C)
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) : ℝ :=
  (1 / (N : ℝ)) * ∑ s : Fin N, bareMLPSampleCELoss σ θ (X s) (y s)

/-- Per-sample softmax logit residual / gradient `p_s - e_{y_c} = infoNCEGrad 1 y_c f_s`. -/
def bareMLPLogitGrad {k m d C : ℕ} (σ : ℝ → ℝ) (θ : BareMLPParam k m d C)
    (x : Fin d → ℝ) (y_c : Fin C) : Fin C → ℝ :=
  infoNCEGrad 1 y_c (bareMLPLogit σ θ x)

lemma infoNCELoss_nonneg_unit {C : ℕ} (f : Fin C → ℝ) (y_c : Fin C) :
    0 ≤ infoNCELoss 1 y_c f := by
  unfold infoNCELoss
  have hle : Real.exp (f y_c / 1) ≤ ∑ k : Fin C, Real.exp (f k / 1) :=
    Finset.single_le_sum (f := fun k : Fin C => Real.exp (f k / 1))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ y_c)
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  linarith

lemma bareMLPSampleCELoss_nonneg {k m d C : ℕ} (σ : ℝ → ℝ) (θ : BareMLPParam k m d C)
    (x : Fin d → ℝ) (y_c : Fin C) : 0 ≤ bareMLPSampleCELoss σ θ x y_c :=
  infoNCELoss_nonneg_unit _ y_c

lemma bareMLPEmpCELoss_nonneg {k m d C N : ℕ} (σ : ℝ → ℝ) (θ : BareMLPParam k m d C)
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C) : 0 ≤ bareMLPEmpCELoss σ θ X y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => bareMLPSampleCELoss_nonneg σ θ (X s) (y s))

lemma infoNCEProb_bounds_unit {C : ℕ} (f : Fin C → ℝ) (y_c : Fin C) :
    (∀ c : Fin C, 0 < infoNCEProb 1 f c) ∧ (∑ c : Fin C, infoNCEProb 1 f c = 1) ∧
    infoNCEProb 1 f y_c ≤ 1 := by
  have hS : 0 < ∑ k : Fin C, Real.exp (f k / 1) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨y_c, Finset.mem_univ y_c⟩
  have hpos : ∀ c : Fin C, 0 < infoNCEProb 1 f c := fun c => div_pos (Real.exp_pos _) hS
  have hsum : ∑ c : Fin C, infoNCEProb 1 f c = 1 := by
    unfold infoNCEProb; rw [← Finset.sum_div]; exact div_self hS.ne'
  have hle : infoNCEProb 1 f y_c ≤ 1 :=
    (Finset.single_le_sum (f := fun c : Fin C => infoNCEProb 1 f c)
      (fun c _ => (hpos c).le) (Finset.mem_univ y_c)).trans_eq hsum
  exact ⟨hpos, hsum, hle⟩

lemma bareMLPLogitGrad_sum_eq_zero {k m d C : ℕ} (σ : ℝ → ℝ) (θ : BareMLPParam k m d C)
    (x : Fin d → ℝ) (y_c : Fin C) :
    ∑ c : Fin C, bareMLPLogitGrad σ θ x y_c c = 0 := by
  unfold bareMLPLogitGrad infoNCEGrad
  have hsum := (infoNCEProb_bounds_unit (bareMLPLogit σ θ x) y_c).2.1
  simp only [one_div, inv_one, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hsum, sub_self]

lemma bareMLPLogitGrad_norm_bounds {k m d C : ℕ} (σ : ℝ → ℝ) (θ : BareMLPParam k m d C)
    (x : Fin d → ℝ) (y_c : Fin C) :
    let p_y := infoNCEProb 1 (bareMLPLogit σ θ x) y_c
    vecNormSq (bareMLPLogitGrad σ θ x y_c) ≤ 2 * (1 - p_y) ^ 2 ∧
    vecNorm (bareMLPLogitGrad σ θ x y_c) ≤ Real.sqrt 2 * (1 - p_y) ∧
    vecNorm (bareMLPLogitGrad σ θ x y_c) ≤ Real.sqrt 2 := by
  intro p_y
  set p := infoNCEProb 1 (bareMLPLogit σ θ x)
  obtain ⟨hp_pos, hp_sum, hp_le⟩ := infoNCEProb_bounds_unit (bareMLPLogit σ θ x) y_c
  let S := Finset.univ.erase y_c
  have herase : ∑ c ∈ S, p c = 1 - p_y := by
    linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ y_c)]
  have hdecomp : vecNormSq (bareMLPLogitGrad σ θ x y_c) =
      (1 - p_y) ^ 2 + ∑ c ∈ S, (p c) ^ 2 := by
    unfold vecNormSq bareMLPLogitGrad infoNCEGrad
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y_c)]
    have hhead : ((1 / 1 : ℝ) * (p y_c - if y_c = y_c then (1 : ℝ) else 0)) ^ 2 = (1 - p_y) ^ 2 := by
      simp [p_y]; ring
    rw [hhead]; congr 1
    exact Finset.sum_congr rfl fun c hc => by simp [p, Finset.ne_of_mem_erase hc]
  have htail : ∑ c ∈ S, (p c) ^ 2 ≤ (1 - p_y) ^ 2 := by
    refine (Finset.sum_le_sum fun c hc => ?_).trans_eq (by rw [← Finset.mul_sum, herase, sq])
    have hle : p c ≤ 1 - p_y := by
      rw [← herase]; exact Finset.single_le_sum (fun j _ => (hp_pos j).le) hc
    nlinarith [(hp_pos c).le]
  have hsq : vecNormSq (bareMLPLogitGrad σ θ x y_c) ≤ 2 * (1 - p_y) ^ 2 := by linarith
  have hq_nn : 0 ≤ 1 - p_y := by linarith
  have hq_le1 : 1 - p_y ≤ 1 := by linarith [(hp_pos y_c).le]
  have hvn : vecNorm (bareMLPLogitGrad σ θ x y_c) ≤ Real.sqrt 2 * (1 - p_y) := by
    unfold vecNorm
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hq_nn])
  exact ⟨hsq, hvn, hvn.trans (mul_le_of_le_one_right (Real.sqrt_nonneg 2) hq_le1)⟩

/-! ## Section 2 — Unmodified Simultaneous Discrete-Jet Backprop & All-Layer CE-SGD -/

/-- Unmodified simultaneous discrete-jet (`symSecant W.σ W.h`) backward error trace from
`Fin.last (k + 1)` down to `0`, driven by softmax gradient `g_s = bareMLPLogitGrad W.σ θ x y_c`
(`0` `P_⊥`, `0` `if`-gates). -/
def bareMLPDeltaTrace {k m d C : ℕ} (W : OrderKJetMotherWavelet)
    (θ : BareMLPParam k m d C) (x : Fin d → ℝ) (y_c : Fin C) (ℓ : Fin (k + 2)) : Fin m → ℝ :=
  Fin.induction
    (fun i => symSecant W.σ W.h (bareMLPZTrace W.σ θ x (Fin.last (k + 1)) i) *
      ((θ.W_out)ᵀ *ᵥ bareMLPLogitGrad W.σ θ x y_c) i)
    (fun r δ_next j =>
      symSecant W.σ W.h (bareMLPZTrace W.σ θ x r.rev.castSucc j) *
        ((θ.W_hid r.rev)ᵀ *ᵥ δ_next) j)
    ℓ.rev

lemma bareMLPDeltaTrace_last {k m d C : ℕ} (W : OrderKJetMotherWavelet)
    (θ : BareMLPParam k m d C) (x : Fin d → ℝ) (y_c : Fin C) :
    bareMLPDeltaTrace W θ x y_c (Fin.last (k + 1)) =
      fun i => symSecant W.σ W.h (bareMLPZTrace W.σ θ x (Fin.last (k + 1)) i) *
        ((θ.W_out)ᵀ *ᵥ bareMLPLogitGrad W.σ θ x y_c) i := by
  simp [bareMLPDeltaTrace]

lemma bareMLPDeltaTrace_castSucc {k m d C : ℕ} (W : OrderKJetMotherWavelet)
    (θ : BareMLPParam k m d C) (x : Fin d → ℝ) (y_c : Fin C) (ℓ : Fin (k + 1)) :
    bareMLPDeltaTrace W θ x y_c ℓ.castSucc =
      fun j => symSecant W.σ W.h (bareMLPZTrace W.σ θ x ℓ.castSucc j) *
        ((θ.W_hid ℓ)ᵀ *ᵥ bareMLPDeltaTrace W θ x y_c ℓ.succ) j := by
  unfold bareMLPDeltaTrace
  rw [Fin.rev_castSucc, Fin.induction_succ, Fin.rev_rev, Fin.rev_succ]

/-- Unmodified simultaneous all-layer `N`-sample CE-SGD step `θ_{t+1} = θ_t - η ∇ L` updating ALL
parameters `(W₁, b₁, W_hid, b_hid, W_out, b_out)` with zero `if`-gates and zero bias resets. -/
def bareMLPCESGDStep (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C)
    (η₁ η_b1 : ℝ) (η_hid η_bhid : Fin (k + 1) → ℝ) (η_out η_bout : ℝ)
    (θ : BareMLPParam k m d C) : BareMLPParam k m d C :=
  let g : Fin N → Fin C → ℝ := fun s => bareMLPLogitGrad W.σ θ (X s) (y s)
  let h : Fin N → Fin (k + 2) → Fin m → ℝ := fun s => bareMLPHTrace W.σ θ (X s)
  let δ : Fin N → Fin (k + 2) → Fin m → ℝ := fun s => bareMLPDeltaTrace W θ (X s) (y s)
  let top := Fin.last (k + 1)
  { W₁ := Matrix.of fun j c => θ.W₁ j c - η₁ * ((1 / (N : ℝ)) * ∑ s : Fin N, δ s 0 j * X s c)
    b₁ := fun j => θ.b₁ j - η_b1 * ((1 / (N : ℝ)) * ∑ s : Fin N, δ s 0 j)
    W_hid := fun ℓ => Matrix.of fun i j =>
      θ.W_hid ℓ i j - η_hid ℓ * ((1 / (N : ℝ)) * ∑ s : Fin N, δ s ℓ.succ i * h s ℓ.castSucc j)
    b_hid := fun ℓ i => θ.b_hid ℓ i - η_bhid ℓ * ((1 / (N : ℝ)) * ∑ s : Fin N, δ s ℓ.succ i)
    W_out := Matrix.of fun c j =>
      θ.W_out c j - η_out * ((1 / (N : ℝ)) * ∑ s : Fin N, g s c * h s top j)
    b_out := fun c => θ.b_out c - η_bout * ((1 / (N : ℝ)) * ∑ s : Fin N, g s c) }

lemma bareMLPCESGDStep_fields (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C)
    (η₁ η_b1 : ℝ) (η_hid η_bhid : Fin (k + 1) → ℝ) (η_out η_bout : ℝ)
    (θ : BareMLPParam k m d C) :
    let θ' := bareMLPCESGDStep W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ
    θ'.W₁ = Matrix.of (fun j c => θ.W₁ j c - η₁ * ((1 / (N : ℝ)) *
      ∑ s : Fin N, bareMLPDeltaTrace W θ (X s) (y s) 0 j * X s c)) ∧
    θ'.b₁ = (fun j => θ.b₁ j - η_b1 * ((1 / (N : ℝ)) *
      ∑ s : Fin N, bareMLPDeltaTrace W θ (X s) (y s) 0 j)) ∧
    (∀ ℓ : Fin (k + 1), θ'.W_hid ℓ = Matrix.of fun i j => θ.W_hid ℓ i j - η_hid ℓ *
      ((1 / (N : ℝ)) * ∑ s : Fin N, bareMLPDeltaTrace W θ (X s) (y s) ℓ.succ i *
        bareMLPHTrace W.σ θ (X s) ℓ.castSucc j)) ∧
    (∀ ℓ : Fin (k + 1), θ'.b_hid ℓ = fun i => θ.b_hid ℓ i - η_bhid ℓ *
      ((1 / (N : ℝ)) * ∑ s : Fin N, bareMLPDeltaTrace W θ (X s) (y s) ℓ.succ i)) ∧
    θ'.W_out = Matrix.of (fun c j => θ.W_out c j - η_out * ((1 / (N : ℝ)) *
      ∑ s : Fin N, bareMLPLogitGrad W.σ θ (X s) (y s) c *
        bareMLPHTrace W.σ θ (X s) (Fin.last (k + 1)) j)) ∧
    θ'.b_out = (fun c => θ.b_out c - η_bout * ((1 / (N : ℝ)) *
      ∑ s : Fin N, bareMLPLogitGrad W.σ θ (X s) (y s) c)) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

lemma bareMLPCESGDStep_diff_eq (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C)
    (η₁ η_b1 : ℝ) (η_hid η_bhid : Fin (k + 1) → ℝ) (η_out η_bout : ℝ)
    (θ : BareMLPParam k m d C) :
    let θ' := bareMLPCESGDStep W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ
    let D₀ : Matrix (Fin m) (Fin N) ℝ := Matrix.of fun j s => bareMLPDeltaTrace W θ (X s) (y s) 0 j
    let X_mat : Matrix (Fin d) (Fin N) ℝ := Matrix.of fun c s => X s c
    let G : Matrix (Fin C) (Fin N) ℝ := Matrix.of fun c s => bareMLPLogitGrad W.σ θ (X s) (y s) c
    let H_top : Matrix (Fin m) (Fin N) ℝ :=
      Matrix.of fun j s => bareMLPHTrace W.σ θ (X s) (Fin.last (k + 1)) j
    θ'.W₁ - θ.W₁ = (-η₁) • ((1 / (N : ℝ)) • (D₀ * X_matᵀ)) ∧
    θ'.b₁ - θ.b₁ = (-η_b1) • ((1 / (N : ℝ)) • ∑ s : Fin N, bareMLPDeltaTrace W θ (X s) (y s) 0) ∧
    (∀ ℓ : Fin (k + 1),
      let D_ℓ : Matrix (Fin m) (Fin N) ℝ := Matrix.of fun i s => bareMLPDeltaTrace W θ (X s) (y s) ℓ.succ i
      let H_ℓ : Matrix (Fin m) (Fin N) ℝ := Matrix.of fun j s => bareMLPHTrace W.σ θ (X s) ℓ.castSucc j
      θ'.W_hid ℓ - θ.W_hid ℓ = (-η_hid ℓ) • ((1 / (N : ℝ)) • (D_ℓ * H_ℓᵀ))) ∧
    (∀ ℓ : Fin (k + 1), θ'.b_hid ℓ - θ.b_hid ℓ =
      (-η_bhid ℓ) • ((1 / (N : ℝ)) • ∑ s : Fin N, bareMLPDeltaTrace W θ (X s) (y s) ℓ.succ)) ∧
    θ'.W_out - θ.W_out = (-η_out) • ((1 / (N : ℝ)) • (G * H_topᵀ)) ∧
    θ'.b_out - θ.b_out = (-η_bout) • ((1 / (N : ℝ)) • ∑ s : Fin N, bareMLPLogitGrad W.σ θ (X s) (y s)) := by
  refine ⟨?_, ?_, fun ℓ => ?_, fun ℓ => ?_, ?_, ?_⟩
  · ext j c
    simp only [bareMLPCESGDStep, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  · ext j
    simp only [bareMLPCESGDStep, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    ring
  · ext i j
    simp only [bareMLPCESGDStep, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  · ext i
    simp only [bareMLPCESGDStep, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    ring
  · ext c j
    simp only [bareMLPCESGDStep, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  · ext c
    simp only [bareMLPCESGDStep, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    ring

/-- Unconditional `Nat.rec` trajectory of `bareMLPCESGDStep` (`0` `if`-gates, `0` bias resets). -/
def bareMLPCESGDTraj (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C)
    (η₁ η_b1 : ℝ) (η_hid η_bhid : Fin (k + 1) → ℝ) (η_out η_bout : ℝ)
    (θ_0 : BareMLPParam k m d C) : ℕ → BareMLPParam k m d C
  | 0 => θ_0
  | t + 1 => bareMLPCESGDStep W X y η₁ η_b1 η_hid η_bhid η_out η_bout
      (bareMLPCESGDTraj W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ_0 t)

/-- **Law 4 (One-Step Output Common-Mode Conservation)**: because every softmax logit gradient sums
to zero (`∑ c, (p_s - e_{y_s}) c = 0`), a bare `bareMLPCESGDStep` preserves both `W_outᵀ *ᵥ 1` and
`∑ c, b_out c` identically (`∀ k m d C N`). -/
theorem bareMLPCESGDStep_Wout_common_mode_conserved (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C)
    (η₁ η_b1 : ℝ) (η_hid η_bhid : Fin (k + 1) → ℝ) (η_out η_bout : ℝ)
    (θ : BareMLPParam k m d C) :
    ((bareMLPCESGDStep W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ).W_out)ᵀ *ᵥ (fun _ => 1) =
      θ.W_outᵀ *ᵥ (fun _ => 1) ∧
    ∑ c : Fin C, (bareMLPCESGDStep W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ).b_out c =
      ∑ c : Fin C, θ.b_out c := by
  refine ⟨?_, ?_⟩
  · ext j
    unfold Matrix.mulVec dotProduct
    simp only [bareMLPCESGDStep, Matrix.transpose_apply, Matrix.of_apply, mul_one,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum : ∑ c : Fin C, ∑ s : Fin N,
        bareMLPLogitGrad W.σ θ (X s) (y s) c *
          bareMLPHTrace W.σ θ (X s) (Fin.last (k + 1)) j = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [← Finset.sum_mul, bareMLPLogitGrad_sum_eq_zero, zero_mul]
    rw [hsum, mul_zero, mul_zero, sub_zero]
  · simp only [bareMLPCESGDStep, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum : ∑ c : Fin C, ∑ s : Fin N, bareMLPLogitGrad W.σ θ (X s) (y s) c = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun s _ => bareMLPLogitGrad_sum_eq_zero W.σ θ (X s) (y s)
    rw [hsum, mul_zero, mul_zero, sub_zero]

/-- **Law 4 (All-Step Trajectory Output Common-Mode Conservation)**: for every `t : ℕ`,
`bareMLPCESGDTraj` conserves `W_outᵀ *ᵥ 1` and `∑ c, b_out c` identically (`0` drift). -/
theorem bareMLPCESGDTraj_Wout_common_mode_conserved (W : OrderKJetMotherWavelet) {k m d C N : ℕ}
    (X : Fin N → Fin d → ℝ) (y : Fin N → Fin C)
    (η₁ η_b1 : ℝ) (η_hid η_bhid : Fin (k + 1) → ℝ) (η_out η_bout : ℝ)
    (θ_0 : BareMLPParam k m d C) :
    ∀ t : ℕ,
      ((bareMLPCESGDTraj W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ_0 t).W_out)ᵀ *ᵥ
          (fun _ => 1) =
        θ_0.W_outᵀ *ᵥ (fun _ => 1) ∧
      ∑ c : Fin C, (bareMLPCESGDTraj W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ_0 t).b_out c =
        ∑ c : Fin C, θ_0.b_out c
  | 0 => ⟨rfl, rfl⟩
  | t + 1 =>
      let hstep := bareMLPCESGDStep_Wout_common_mode_conserved W X y η₁ η_b1 η_hid η_bhid η_out η_bout
        (bareMLPCESGDTraj W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ_0 t)
      let ih := bareMLPCESGDTraj_Wout_common_mode_conserved W X y η₁ η_b1 η_hid η_bhid η_out η_bout
        θ_0 t
      ⟨hstep.1.trans ih.1, hstep.2.trans ih.2⟩


end
end Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
