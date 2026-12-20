module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.SpatialPullbackTransfer
public import Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
public import Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.Core.SimultaneousTwoHiddenModel` — Static `P_⊥` `L = 2` Model & Pure-`(M2)` Lemmas

Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0` concrete activation tokens, `0` limits /
`HasDerivAt` / `sSup`, `0` all-neuron `ℓ_∞` caps) definitions and core lemmas for the static
`meanZeroProj` (`P_⊥`)-centered `L = 2` simultaneous discrete-jet Cross-Entropy SGD architecture:
1. `SimultaneousTwoHiddenParam`, concrete witness `witnessSimultaneousTwoHiddenParam`, static `P_⊥`
   forward map (`simZ1`, `simH1`, `simZ2`, `simH2`, `simLogit`), exact vertical shift invariance
   `simLogit_shift_invariant`, bare Rademacher init `simBareInit`, and unmodified simultaneous
   discrete-jet step `simCESGDStep` / `simCESGDTraj`.
2. Pure-`(M2)` `contrast_secant_dichotomy_window` and `contrast_window_interior_gap`.
3. Two-signed centered norm floor `meanZeroProj_two_signed_normSq_ge` and Rademacher parity
   `P_⊥`-cancellation lemma (`rademacher_sign_prod_meanZeroProj`,
   `rademacher_parity_symSecant_bounds`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.Core.SimultaneousTwoHiddenModel

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le vecNorm_sub_le
    vecNorm_sum_le dotProduct_le_vecNorm_mul)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
  (BareRandomEnsemble m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze (secant_pair_sum_floor_on_h)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Static `P_⊥`-Centered `L = 2` Model, Shift Invariance & Simultaneous CE-SGD -/

/-- Parameter tuple `(W₁, W₂, W₃, b₃)` of the `L = 2` `P_⊥`-centered network. -/
structure SimultaneousTwoHiddenParam (r_task m d : ℕ) where
  W₁ : Matrix (Fin m) (Fin d) ℝ
  W₂ : Matrix (Fin m) (Fin m) ℝ
  W₃ : Matrix (Fin r_task) (Fin m) ℝ
  b₃ : Fin r_task → ℝ

/-- Concrete parameter-free witness of `SimultaneousTwoHiddenParam 1 1 1`. -/
def witnessSimultaneousTwoHiddenParam : SimultaneousTwoHiddenParam 1 1 1 :=
  ⟨0, 0, 0, 0⟩

lemma witnessSimultaneousTwoHiddenParam_fields :
    witnessSimultaneousTwoHiddenParam.W₁ = 0 ∧ witnessSimultaneousTwoHiddenParam.W₂ = 0 ∧
    witnessSimultaneousTwoHiddenParam.W₃ = 0 ∧ witnessSimultaneousTwoHiddenParam.b₃ = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Static `P_⊥`-centered Layer-1 pre-activation anchored at `z_2`. -/
def simZ1 {r_task m d : ℕ} (z_2 : ℝ) (θ : SimultaneousTwoHiddenParam r_task m d)
    (x : Fin d → ℝ) : Fin m → ℝ :=
  fun i => meanZeroProj (θ.W₁ *ᵥ x) i + z_2

/-- Static `P_⊥`-centered Layer-1 post-activation `h̃₁(x) = P_⊥(σ(z₁(x)))`. -/
def simH1 {r_task m d : ℕ} (σ : ℝ → ℝ) (z_2 : ℝ) (θ : SimultaneousTwoHiddenParam r_task m d)
    (x : Fin d → ℝ) : Fin m → ℝ :=
  meanZeroProj (fun i => σ (simZ1 z_2 θ x i))

/-- Static `P_⊥`-centered Layer-2 pre-activation `z₂^pre(x) = P_⊥(W₂ h̃₁(x)) + z_2 1_m`. -/
def simZ2 {r_task m d : ℕ} (σ : ℝ → ℝ) (z_2 : ℝ) (θ : SimultaneousTwoHiddenParam r_task m d)
    (x : Fin d → ℝ) : Fin m → ℝ :=
  fun i => meanZeroProj (θ.W₂ *ᵥ simH1 σ z_2 θ x) i + z_2

/-- Static `P_⊥`-centered Layer-2 post-activation `h̃₂(x) = P_⊥(σ(z₂^pre(x)))`. -/
def simH2 {r_task m d : ℕ} (σ : ℝ → ℝ) (z_2 : ℝ) (θ : SimultaneousTwoHiddenParam r_task m d)
    (x : Fin d → ℝ) : Fin m → ℝ :=
  meanZeroProj (fun i => σ (simZ2 σ z_2 θ x i))

/-- Linear readout logit `⟨W₃ a, h̃₂(x)⟩ + b₃ a`. -/
def simLogit {r_task m d : ℕ} (σ : ℝ → ℝ) (z_2 : ℝ) (θ : SimultaneousTwoHiddenParam r_task m d)
    (a : Fin r_task) (x : Fin d → ℝ) : ℝ :=
  (θ.W₃ a) ⬝ᵥ simH2 σ z_2 θ x + θ.b₃ a

/-- **Exact Vertical Shift Invariance**: adding any constant `C_0` to `W.σ` leaves `simH1`,
`simZ2`, `simH2`, and `simLogit` identically unchanged via `meanZeroProj_const`. -/
theorem simLogit_shift_invariant (W : OrderKJetMotherWavelet) (C_0 : ℝ) {r_task m d : ℕ}
    (z_2 : ℝ) (θ : SimultaneousTwoHiddenParam r_task m d) (a : Fin r_task) (x : Fin d → ℝ) :
    simH1 (fun z => W.σ z + C_0) z_2 θ x = simH1 W.σ z_2 θ x ∧
    simZ2 (fun z => W.σ z + C_0) z_2 θ x = simZ2 W.σ z_2 θ x ∧
    simH2 (fun z => W.σ z + C_0) z_2 θ x = simH2 W.σ z_2 θ x ∧
    simLogit (fun z => W.σ z + C_0) z_2 θ a x = simLogit W.σ z_2 θ a x := by
  have hh1 : simH1 (fun z => W.σ z + C_0) z_2 θ x = simH1 W.σ z_2 θ x := by
    unfold simH1
    rw [show (fun i => W.σ (simZ1 z_2 θ x i) + C_0) = (fun i => W.σ (simZ1 z_2 θ x i)) + (fun _ => C_0) from rfl,
      meanZeroProj_add, meanZeroProj_const, add_zero]
  have hz2 : simZ2 (fun z => W.σ z + C_0) z_2 θ x = simZ2 W.σ z_2 θ x := by unfold simZ2; rw [hh1]
  have hh2 : simH2 (fun z => W.σ z + C_0) z_2 θ x = simH2 W.σ z_2 θ x := by
    unfold simH2; rw [hz2]
    rw [show (fun i => W.σ (simZ2 W.σ z_2 θ x i) + C_0) =
      (fun i => W.σ (simZ2 W.σ z_2 θ x i)) + (fun _ => C_0) from rfl,
      meanZeroProj_add, meanZeroProj_const, add_zero]
  refine ⟨hh1, hz2, hh2, by unfold simLogit; rw [hh2]⟩

/-- Pure data-blind i.i.d. Rademacher initialization `(W₁, W₂, W₃, b₃ = 0)`. -/
def simBareInit {m d r_task : ℕ} (σ_1 σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble 0 m d r_task) : SimultaneousTwoHiddenParam r_task m d where
  W₁ := radMatrix m d σ_1 ω.1
  W₂ := radMatrix m m σ_hid (ω.2.1 0)
  W₃ := radMatrix r_task m σ_out ω.2.2
  b₃ := 0

/-- Exact chain-rule unmodified simultaneous discrete-jet Cross-Entropy SGD step (`r_task = 1`). -/
def simCESGDStep (W : OrderKJetMotherWavelet) (z_2 : ℝ) {m d : ℕ} (μ : Fin d → ℝ)
    (η₁ η₂ η₃ η_b3 : ℝ) (θ : SimultaneousTwoHiddenParam 1 m d) :
    SimultaneousTwoHiddenParam 1 m d :=
  let q_plus := logisticResidual (simLogit W.σ z_2 θ 0 μ)
  let q_minus := logisticResidual (- simLogit W.σ z_2 θ 0 (-μ))
  let h1_plus := simH1 W.σ z_2 θ μ
  let h1_minus := simH1 W.σ z_2 θ (-μ)
  let h2_plus := simH2 W.σ z_2 θ μ
  let h2_minus := simH2 W.σ z_2 θ (-μ)
  let d2_plus : Fin m → ℝ := fun i => symSecant W.σ W.h (simZ2 W.σ z_2 θ μ i)
  let d2_minus : Fin m → ℝ := fun i => symSecant W.σ W.h (simZ2 W.σ z_2 θ (-μ) i)
  let w3_c := meanZeroProj (θ.W₃ 0)
  let δ2_plus := meanZeroProj (fun i => d2_plus i * w3_c i)
  let δ2_minus := meanZeroProj (fun i => d2_minus i * w3_c i)
  let d1_plus : Fin m → ℝ := fun j => symSecant W.σ W.h (simZ1 z_2 θ μ j)
  let d1_minus : Fin m → ℝ := fun j => symSecant W.σ W.h (simZ1 z_2 θ (-μ) j)
  let δ1_plus := meanZeroProj (fun j => d1_plus j * meanZeroProj ((θ.W₂)ᵀ *ᵥ δ2_plus) j)
  let δ1_minus := meanZeroProj (fun j => d1_minus j * meanZeroProj ((θ.W₂)ᵀ *ᵥ δ2_minus) j)
  { W₁ := Matrix.of fun j k => θ.W₁ j k + (η₁ / 2) * (q_plus * δ1_plus j + q_minus * δ1_minus j) * μ k
    W₂ := Matrix.of fun i j => θ.W₂ i j +
      (η₂ / 2) * (q_plus * δ2_plus i * h1_plus j - q_minus * δ2_minus i * h1_minus j)
    W₃ := Matrix.of fun _ j => θ.W₃ 0 j + (η₃ / 2) * (q_plus * h2_plus j - q_minus * h2_minus j)
    b₃ := fun _ => θ.b₃ 0 + (η_b3 / 2) * (q_plus - q_minus) }

/-- Unconditional `Nat.rec` trajectory of `simCESGDStep` (`0` `if`-gates, `0` bias resets). -/
def simCESGDTraj (W : OrderKJetMotherWavelet) (z_2 : ℝ) {m d : ℕ} (μ : Fin d → ℝ)
    (η₁ η₂ η₃ η_b3 : ℝ) (θ_0 : SimultaneousTwoHiddenParam 1 m d) :
    ℕ → SimultaneousTwoHiddenParam 1 m d
  | 0 => θ_0
  | t + 1 => simCESGDStep W z_2 μ η₁ η₂ η₃ η_b3 (simCESGDTraj W z_2 μ η₁ η₂ η₃ η_b3 θ_0 t)

lemma simZ1_neg {r_task m d : ℕ} (z_2 : ℝ) (θ : SimultaneousTwoHiddenParam r_task m d)
    (x : Fin d → ℝ) (i : Fin m) :
    simZ1 z_2 θ (-x) i = z_2 - meanZeroProj (θ.W₁ *ᵥ x) i := by
  unfold simZ1; rw [Matrix.mulVec_neg, meanZeroProj_neg, Pi.neg_apply]; ring

/-! ## Section 2 — Pure-`(M2)` Contrast–Secant Dichotomy & Interior Gap -/

lemma m2_r_act_le_half_h (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) :
    W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ) ≤ W.h / 2 := by
  obtain ⟨_, _, _, _, hgap, _, _⟩ := m2ActiveCenter_spec W hz_star
  set z_2 := m2ActiveCenter W hz_star
  set Δ_star := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
  have hL : W.σ (z_2 + W.h) - W.σ (z_2 - W.h) ≤ 2 * W.L_σ * W.h := by
    have hl := W.hσ_lip (z_2 + W.h) (z_2 - W.h)
    have hab : |(z_2 + W.h) - (z_2 - W.h)| = 2 * W.h := by
      rw [show (z_2 + W.h) - (z_2 - W.h) = 2 * W.h by ring, abs_of_pos (by linarith [W.hh_pos])]
    rw [hab] at hl
    exact (le_abs_self _).trans (hl.trans_eq (by ring))
  have hΔ_le : Δ_star ≤ W.L_σ * W.h := by linarith
  have hk : W.k_star = (W.k_star - 1) + 1 := by have := W.hk_ge_two; omega
  have heq : W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ) = Δ_star / (2 * W.L_σ) := by
    dsimp [Δ_star]; nth_rw 1 [hk]; rw [pow_succ]; ring
  rw [heq, div_le_div_iff₀ (by positivity [W.hL_pos]) zero_lt_two]
  linarith

/-- **Pure-`(M2)` Contrast–Secant Dichotomy on `|z_bar - z_2| ≤ r_act / 2`**:
either `|Δz| ≤ W.h + r_act / 2` and the pair-averaged scale-`W.h` secant is `≥ (3 / 4) * w_min`,
or `W.h + r_act / 2 ≤ |Δz|` and forward contrast `|W.σ (z_bar + Δz) - W.σ (z_bar - Δz)| ≥ 2 * Δ_star`. -/
theorem contrast_secant_dichotomy_window (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) {z_bar Δz : ℝ}
    (hz : |z_bar - m2ActiveCenter W hz_star| ≤ W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ) / 2) :
    let Δ_star := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
    let w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    (|Δz| ≤ W.h + r_act / 2 →
      (3 / 4 : ℝ) * w_min ≤
        (symSecant W.σ W.h (z_bar + Δz) + symSecant W.σ W.h (z_bar - Δz)) / 2) ∧
    (W.h + r_act / 2 ≤ |Δz| →
      2 * Δ_star ≤ |W.σ (z_bar + Δz) - W.σ (z_bar - Δz)|) := by
  intro Δ_star w_min r_act
  set z_2 := m2ActiveCenter W hz_star
  obtain ⟨_, _, _, _, hgap, _, hball⟩ := m2ActiveCenter_spec W hz_star
  have hr_half : r_act ≤ W.h / 2 := m2_r_act_le_half_h W hz_star
  have hLr : W.L_σ * r_act = Δ_star / 2 := by
    dsimp [r_act, Δ_star]
    have hk : W.k_star = (W.k_star - 1) + 1 := by have := W.hk_ge_two; omega
    nth_rw 1 [hk]; rw [pow_succ]; field_simp [W.hL_pos.ne']
  have hhw : 2 * W.h * w_min = Δ_star := by
    dsimp [w_min, Δ_star]
    have hk : W.k_star = (W.k_star - 1) + 1 := by have := W.hk_ge_two; omega
    nth_rw 1 [hk]; rw [pow_succ]; field_simp [W.hh_pos.ne']
  have hzb_le := abs_le.mp hz
  set u := |Δz|
  have hu_nn : 0 ≤ u := abs_nonneg Δz
  have hsym_u : symSecant W.σ W.h (z_bar + Δz) + symSecant W.σ W.h (z_bar - Δz) =
      symSecant W.σ W.h (z_bar + u) + symSecant W.σ W.h (z_bar - u) := by
    rcases le_total 0 Δz with h | h
    · simp [u, abs_of_nonneg h]
    · simp [u, abs_of_nonpos h, sub_eq_add_neg, add_comm]
  have hid : ∀ a b : ℝ, 2 * W.h * ((symSecant W.σ W.h a + symSecant W.σ W.h b) / 2) =
      ((W.σ (a + W.h) - W.σ (a - W.h)) + (W.σ (b + W.h) - W.σ (b - W.h))) / 2 := fun a b => by
    unfold symSecant; field_simp [W.hh_pos.ne']
  refine ⟨fun hle => ?_, fun hge => ?_⟩
  · rw [hsym_u]
    rcases le_or_gt u (r_act / 2) with hu1 | hu1
    · have hz1 : |z_bar + u - z_2| ≤ r_act := by
        rw [show z_bar + u - z_2 = (z_bar - z_2) + u by ring]
        exact (abs_add_le _ _).trans (by linarith [abs_of_nonneg hu_nn])
      have hz2 : |z_bar - u - z_2| ≤ r_act := by
        rw [show z_bar - u - z_2 = (z_bar - z_2) - u by ring]
        exact (abs_sub _ _).trans (by linarith [abs_of_nonneg hu_nn])
      have h1 : w_min ≤ symSecant W.σ W.h (z_bar + u) := hball (z_bar + u) hz1
      have h2 : w_min ≤ symSecant W.σ W.h (z_bar - u) := hball (z_bar - u) hz2
      linarith
    · have h2h_pos : 0 < 2 * W.h := by linarith [W.hh_pos]
      refine (mul_le_mul_iff_left₀ h2h_pos).mp ?_
      rw [mul_comm _ (2 * W.h), mul_comm _ (2 * W.h), hid,
        show 2 * W.h * ((3 / 4 : ℝ) * w_min) = (3 / 4 : ℝ) * (2 * W.h * w_min) by ring, hhw]
      rcases le_or_gt u W.h with hu2 | hu2
      · have hm_mid : W.σ (z_bar + u - W.h) ≤ W.σ (z_bar - u + W.h) := W.hσ_mono _ _ (by linarith)
        have hup : W.σ (z_2 + W.h) - W.σ (z_bar + u + W.h) ≤ Δ_star / 4 := by
          rcases le_total (z_2 + W.h) (z_bar + u + W.h) with hc | hc
          · linarith [W.hσ_mono _ _ hc]
          · have hl := (le_abs_self _).trans (W.hσ_lip (z_2 + W.h) (z_bar + u + W.h))
            rw [abs_of_nonneg (sub_nonneg.mpr hc)] at hl
            have hdist : z_2 + W.h - (z_bar + u + W.h) ≤ r_act / 2 := by linarith
            linarith [mul_le_mul_of_nonneg_left hdist W.hL_pos.le]
        have hlo : W.σ (z_bar - u - W.h) - W.σ (z_2 - W.h) ≤ Δ_star / 4 := by
          rcases le_total (z_bar - u - W.h) (z_2 - W.h) with hc | hc
          · linarith [W.hσ_mono _ _ hc]
          · have hl := (le_abs_self _).trans (W.hσ_lip (z_bar - u - W.h) (z_2 - W.h))
            rw [abs_of_nonneg (sub_nonneg.mpr hc)] at hl
            have hdist : z_bar - u - W.h - (z_2 - W.h) ≤ r_act / 2 := by linarith
            linarith [mul_le_mul_of_nonneg_left hdist W.hL_pos.le]
        linarith
      · have hup : W.σ (z_2 + W.h) ≤ W.σ (z_bar + u + W.h) := W.hσ_mono _ _ (by linarith)
        have hlo : W.σ (z_bar - u - W.h) ≤ W.σ (z_2 - W.h) := W.hσ_mono _ _ (by linarith)
        have hmid : W.σ (z_bar + u - W.h) - W.σ (z_bar - u + W.h) ≤ Δ_star / 2 := by
          have hl := W.hσ_lip (z_bar + u - W.h) (z_bar - u + W.h)
          have hpos_d : 0 ≤ (z_bar + u - W.h) - (z_bar - u + W.h) := by linarith
          rw [abs_of_nonneg hpos_d] at hl
          have hdist : (z_bar + u - W.h) - (z_bar - u + W.h) ≤ r_act := by linarith
          exact (le_abs_self _).trans (hl.trans ((mul_le_mul_of_nonneg_left hdist W.hL_pos.le).trans hLr.le))
        linarith
  · have hpos : W.σ (z_2 + W.h) ≤ W.σ (z_bar + u) := W.hσ_mono _ _ (by linarith)
    have hneg : W.σ (z_bar - u) ≤ W.σ (z_2 - W.h) := W.hσ_mono _ _ (by linarith)
    have hdiff : 2 * Δ_star ≤ W.σ (z_bar + u) - W.σ (z_bar - u) := by linarith
    rcases le_total 0 Δz with h | h
    · have hu_eq : u = Δz := abs_of_nonneg h
      rw [hu_eq] at hdiff
      exact hdiff.trans (le_abs_self _)
    · have heq : W.σ (z_bar + u) - W.σ (z_bar - u) = -(W.σ (z_bar + Δz) - W.σ (z_bar - Δz)) := by
        have hu_eq : u = -Δz := abs_of_nonpos h; rw [hu_eq]; ring
      rw [heq] at hdiff; exact hdiff.trans (neg_le_abs _)

/-- Inside the window `|z_bar - z_2| ≤ r_act / 4` and `W.h - r_act / 4 ≤ |Δz|`, contrast is
already `≥ (3 / 2) * Δ_star` even while `z_bar ± Δz` stays strictly inside `[-W.h, W.h]`. -/
lemma contrast_window_interior_gap (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) {z_bar Δz : ℝ}
    (hz : |z_bar - m2ActiveCenter W hz_star| ≤ W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ) / 4)
    (hΔ : W.h - W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ) / 4 ≤ |Δz|) :
    let Δ_star := W.κ_wave / (2 : ℝ) ^ (W.k_star - 1)
    (3 / 2 : ℝ) * Δ_star ≤ |W.σ (z_bar + Δz) - W.σ (z_bar - Δz)| := by
  intro Δ_star
  obtain ⟨_, _, _, _, hgap, _, _⟩ := m2ActiveCenter_spec W hz_star
  set z_2 := m2ActiveCenter W hz_star
  set r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
  have hLr : W.L_σ * r_act = Δ_star / 2 := by
    dsimp [r_act, Δ_star]
    have hk : W.k_star = (W.k_star - 1) + 1 := by have := W.hk_ge_two; omega
    nth_rw 1 [hk]; rw [pow_succ]; field_simp [W.hL_pos.ne']
  have hzb := abs_le.mp hz
  set u := |Δz|
  have hup : W.σ (z_2 + W.h) - W.σ (z_bar + u) ≤ Δ_star / 4 := by
    rcases le_total (z_2 + W.h) (z_bar + u) with hc | hc
    · linarith [W.hσ_mono _ _ hc]
    · have hl := (le_abs_self _).trans (W.hσ_lip (z_2 + W.h) (z_bar + u))
      rw [abs_of_nonneg (sub_nonneg.mpr hc)] at hl
      have hdist : z_2 + W.h - (z_bar + u) ≤ r_act / 2 := by linarith
      linarith [mul_le_mul_of_nonneg_left hdist W.hL_pos.le]
  have hlo : W.σ (z_bar - u) - W.σ (z_2 - W.h) ≤ Δ_star / 4 := by
    rcases le_total (z_bar - u) (z_2 - W.h) with hc | hc
    · linarith [W.hσ_mono _ _ hc]
    · have hl := (le_abs_self _).trans (W.hσ_lip (z_bar - u) (z_2 - W.h))
      rw [abs_of_nonneg (sub_nonneg.mpr hc)] at hl
      have hdist : z_bar - u - (z_2 - W.h) ≤ r_act / 2 := by linarith
      linarith [mul_le_mul_of_nonneg_left hdist W.hL_pos.le]
  have hdiff : (3 / 2 : ℝ) * Δ_star ≤ W.σ (z_bar + u) - W.σ (z_bar - u) := by linarith
  rcases le_total 0 Δz with h | h
  · have hu_eq : u = Δz := abs_of_nonneg h
    rw [hu_eq] at hdiff
    exact hdiff.trans (le_abs_self _)
  · have heq : W.σ (z_bar + u) - W.σ (z_bar - u) = -(W.σ (z_bar + Δz) - W.σ (z_bar - Δz)) := by
      have hu_eq : u = -Δz := abs_of_nonpos h; rw [hu_eq]; ring
    rw [heq] at hdiff; exact hdiff.trans (neg_le_abs _)

/-! ## Section 3 — Two-Signed `P_⊥` Norm Floor & Rademacher Parity `P_⊥`-Cancellation -/

/-- **Two-Signed Centered Norm Floor**:
if `v j ≥ Δ` on `J_plus` and `v j ≤ -Δ` on `J_minus` (`0 ≤ Δ`), then
`min |J_plus| |J_minus| * Δ² ≤ vecNormSq (meanZeroProj v)`. -/
theorem meanZeroProj_two_signed_normSq_ge {m : ℕ} (v : Fin m → ℝ)
    (J_plus J_minus : Finset (Fin m)) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hplus : ∀ j ∈ J_plus, Δ ≤ v j) (hminus : ∀ j ∈ J_minus, v j ≤ -Δ) :
    min (J_plus.card : ℝ) (J_minus.card : ℝ) * Δ ^ 2 ≤ vecNormSq (meanZeroProj v) := by
  set μ_v : ℝ := (∑ i : Fin m, v i) / (m : ℝ)
  have hsub_le : ∀ S : Finset (Fin m), ∑ j ∈ S, (meanZeroProj v j) ^ 2 ≤ vecNormSq (meanZeroProj v) :=
    fun S => Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  rcases le_or_gt μ_v 0 with hμ | hμ
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg Δ)).trans ?_
    have hsum : (J_plus.card : ℝ) * Δ ^ 2 ≤ ∑ j ∈ J_plus, (meanZeroProj v j) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj => ?_
      have hge : Δ ≤ meanZeroProj v j := by change Δ ≤ v j - μ_v; linarith [hplus j hj]
      simpa [sq] using mul_self_le_mul_self hΔ hge
    exact hsum.trans (hsub_le J_plus)
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg Δ)).trans ?_
    have hsum : (J_minus.card : ℝ) * Δ ^ 2 ≤ ∑ j ∈ J_minus, (meanZeroProj v j) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj => ?_
      have hle : Δ ≤ -meanZeroProj v j := by change Δ ≤ -(v j - μ_v); linarith [hminus j hj]
      have hsq := mul_self_le_mul_self hΔ hle
      simpa [sq] using hsq
    exact hsum.trans (hsub_le J_minus)

/-- **Exact Binary-Sign `P_⊥` Diagonal Reduction**:
for ANY `s_sign : Fin m → ℝ` with `(s_sign i)^2 = 1`, `s_3 := α • meanZeroProj s_sign`, and ANY
binary-valued function `g : ℝ → ℝ`, `meanZeroProj (fun i => g (s_sign i) * s_3 i)` is
**identically parallel to `s_3`**, with scalar coefficient
`((g 1 + g (-1)) / 2) - m_r * ((g 1 - g (-1)) / 2)` (`m_r = mean s_sign`). -/
theorem rademacher_sign_prod_meanZeroProj {m : ℕ} (s_sign : Fin m → ℝ)
    (hs_sq : ∀ i : Fin m, (s_sign i) ^ 2 = 1) (α : ℝ) (g : ℝ → ℝ) :
    let s_3 := α • meanZeroProj s_sign
    let m_r := (∑ i : Fin m, s_sign i) / (m : ℝ)
    meanZeroProj (fun i => g (s_sign i) * s_3 i) =
      (((g 1 + g (-1)) / 2) - m_r * ((g 1 - g (-1)) / 2)) • s_3 := by
  intro s_3 m_r; set g_bar := (g 1 + g (-1)) / 2; set g_diff := (g 1 - g (-1)) / 2
  have hpt : ∀ i : Fin m, g (s_sign i) = g_bar + g_diff * s_sign i := fun i => by
    rcases sq_eq_one_iff.mp (hs_sq i) with h | h <;> simp [g_bar, g_diff, h] <;> ring
  have hs3_eq : ∀ i : Fin m, s_3 i = α * (s_sign i - m_r) := fun i => by simp [s_3, meanZeroProj, m_r]
  have hfun : (fun i => g (s_sign i) * s_3 i) =
      (α * g_bar - α * m_r * g_diff) • s_sign + (fun _ => α * g_diff - α * m_r * g_bar) := by
    ext i; rw [hpt i, hs3_eq i]; have h1 := hs_sq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination α * g_diff * h1
  rw [hfun, meanZeroProj_add, meanZeroProj_const, add_zero, meanZeroProj_smul]
  ext i; simp only [s_3, Pi.smul_apply, smul_eq_mul]; ring

private lemma rademacher_symSecant_pert_le (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    {m : ℕ} (s_raw ξ_plus ξ_minus e_3 : Fin m → ℝ) {α γ c sgn M_e : ℝ}
    (hα : 0 < α) (hs_abs : ∀ i : Fin m, |s_raw i| = α) (hsgn : |sgn| ≤ 1) (hM_nn : 0 ≤ M_e)
    (hM_bd : ∀ i : Fin m,
      |symSecant W.σ W.h (z_2 + γ * (s_raw i / α) + ξ_plus i) +
        sgn * symSecant W.σ W.h (z_2 - γ * (s_raw i / α) + ξ_minus i)| ≤ M_e) :
    let s_sign : Fin m → ℝ := fun i => s_raw i / α
    let s_3 := meanZeroProj s_raw
    let d_ip : Fin m → ℝ := fun i => symSecant W.σ W.h (z_2 + γ * s_sign i)
    let d_im : Fin m → ℝ := fun i => symSecant W.σ W.h (z_2 - γ * s_sign i)
    let d_p : Fin m → ℝ := fun i => symSecant W.σ W.h (z_2 + γ * s_sign i + ξ_plus i)
    let d_m : Fin m → ℝ := fun i => symSecant W.σ W.h (z_2 - γ * s_sign i + ξ_minus i)
    vecNorm (meanZeroProj (fun i => ((d_p i - d_ip i) + sgn * (d_m i - d_im i)) * (c * s_3 i)) +
      meanZeroProj (fun i => (d_p i + sgn * d_m i) * e_3 i)) ≤
      |c| * (W.L_σ / W.h) * (2 * α) * (vecNorm ξ_plus + vecNorm ξ_minus) + M_e * vecNorm e_3 := by
  intro s_sign s_3 d_ip d_im d_p d_m
  have hs3_inf : ∀ i : Fin m, |s_3 i| ≤ 2 * α := fun i => by
    have hm_le : |(∑ j : Fin m, s_raw j) / (m : ℝ)| ≤ α := by
      by_cases hm0 : m = 0
      · subst hm0; simp [hα.le]
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        rw [abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun j _ => (hs_abs j).le).trans_eq (by simp [mul_comm]))
    change |s_raw i - (∑ j : Fin m, s_raw j) / (m : ℝ)| ≤ 2 * α
    exact (abs_sub _ _).trans (by linarith [hs_abs i])
  have ht2 : vecNorm (meanZeroProj (fun i =>
      ((d_p i - d_ip i) + sgn * (d_m i - d_im i)) * (c * s_3 i))) ≤
      |c| * (W.L_σ / W.h) * (2 * α) * (vecNorm ξ_plus + vecNorm ξ_minus) := by
    refine (vecNorm_meanZeroProj_le _).trans ?_
    have hpt_le : ∀ i : Fin m, (((d_p i - d_ip i) + sgn * (d_m i - d_im i)) * (c * s_3 i)) ^ 2 ≤
        ((|c| * (W.L_σ / W.h) * (2 * α)) * (|ξ_plus i| + |ξ_minus i|)) ^ 2 := fun i => by
      have hp1 : |d_p i - d_ip i| ≤ (W.L_σ / W.h) * |ξ_plus i| := by
        simpa [d_p, d_ip] using (W.symSecant_regularity (z_2 + γ * s_sign i) (z_2 + γ * s_sign i + ξ_plus i)).2
      have hm1 : |d_m i - d_im i| ≤ (W.L_σ / W.h) * |ξ_minus i| := by
        simpa [d_m, d_im] using (W.symSecant_regularity (z_2 - γ * s_sign i) (z_2 - γ * s_sign i + ξ_minus i)).2
      have hm2 : |sgn * (d_m i - d_im i)| ≤ (W.L_σ / W.h) * |ξ_minus i| := by
        rw [abs_mul]; exact (mul_le_mul hsgn hm1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hdm : |((d_p i - d_ip i) + sgn * (d_m i - d_im i)) * (c * s_3 i)| ≤
          (|c| * (W.L_σ / W.h) * (2 * α)) * (|ξ_plus i| + |ξ_minus i|) := by
        rw [abs_mul, abs_mul]
        calc |d_p i - d_ip i + sgn * (d_m i - d_im i)| * (|c| * |s_3 i|)
            ≤ ((W.L_σ / W.h) * |ξ_plus i| + (W.L_σ / W.h) * |ξ_minus i|) * (|c| * (2 * α)) :=
              mul_le_mul ((abs_add_le _ _).trans (add_le_add hp1 hm2))
                (mul_le_mul_of_nonneg_left (hs3_inf i) (abs_nonneg _))
                (mul_nonneg (abs_nonneg c) (abs_nonneg (s_3 i)))
                (by have := W.hL_pos; have := W.hh_pos; positivity)
          _ = (|c| * (W.L_σ / W.h) * (2 * α)) * (|ξ_plus i| + |ξ_minus i|) := by ring
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdm 2
    have hsq : vecNormSq (fun i => ((d_p i - d_ip i) + sgn * (d_m i - d_im i)) * (c * s_3 i)) ≤
        (|c| * (W.L_σ / W.h) * (2 * α)) ^ 2 * vecNormSq (fun i => |ξ_plus i| + |ξ_minus i|) := by
      unfold vecNormSq; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hpt_le i).trans_eq (by ring)
    have hvn : vecNorm (fun i => ((d_p i - d_ip i) + sgn * (d_m i - d_im i)) * (c * s_3 i)) ≤
        (|c| * (W.L_σ / W.h) * (2 * α)) * vecNorm (fun i => |ξ_plus i| + |ξ_minus i|) := by
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by have := W.hL_pos; have := W.hh_pos; positivity)] at hrt
    have htri : vecNorm (fun i => |ξ_plus i| + |ξ_minus i|) ≤ vecNorm ξ_plus + vecNorm ξ_minus := by
      have h1 : vecNorm (fun i => |ξ_plus i|) = vecNorm ξ_plus := by unfold vecNorm vecNormSq; simp [sq_abs]
      have h2 : vecNorm (fun i => |ξ_minus i|) = vecNorm ξ_minus := by unfold vecNorm vecNormSq; simp [sq_abs]
      exact (vecNorm_add_le (fun i => |ξ_plus i|) (fun i => |ξ_minus i|)).trans_eq (by rw [h1, h2])
    exact hvn.trans (mul_le_mul_of_nonneg_left htri (by have := W.hL_pos; have := W.hh_pos; positivity))
  have ht3 : vecNorm (meanZeroProj (fun i => (d_p i + sgn * d_m i) * e_3 i)) ≤ M_e * vecNorm e_3 := by
    refine (vecNorm_meanZeroProj_le _).trans ?_
    have hsq : vecNormSq (fun i => (d_p i + sgn * d_m i) * e_3 i) ≤ M_e ^ 2 * vecNormSq e_3 := by
      unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hM_bd i) 2))
        (sq_nonneg (e_3 i))
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM_nn] at hrt
  exact (vecNorm_add_le _ _).trans (add_le_add ht2 ht3)

/-- **Rademacher Parity Secant Difference & Sum Collinearity** (for ANY asymmetric `OrderKJetMotherWavelet`):
on `s_raw : Fin m → ℝ` (`|s_raw i| = α > 0`, `s_3 = meanZeroProj s_raw`, `w_3 = c • s_3 + e_3`,
`z_{2,±} = z_2 ± γ • (s_raw / α) + ξ_±`):
1. `d_{2,+}^{ideal} + d_{2,-}^{ideal} = d_sum := symSecant(z_2 + γ) + symSecant(z_2 - γ)` is constant across `i`,
2. `δ2_plus - δ2_minus` is bounded purely by `m_r`, `ξ_±`, and `e_3`, and
3. `(δ2_plus + δ2_minus) - (c * d_sum) • s_3` is bounded purely by `ξ_±` and `e_3`. -/
theorem rademacher_parity_symSecant_bounds (W : OrderKJetMotherWavelet) (z_2 : ℝ)
    {m : ℕ} (s_raw ξ_plus ξ_minus e_3 : Fin m → ℝ) {α γ c : ℝ} (hα : 0 < α) :
    let s_sign : Fin m → ℝ := fun i => s_raw i / α
    let s_3 := meanZeroProj s_raw
    let m_r := (∑ i : Fin m, s_sign i) / (m : ℝ)
    let d_sum := symSecant W.σ W.h (z_2 + γ) + symSecant W.σ W.h (z_2 - γ)
    let z_plus : Fin m → ℝ := fun i => z_2 + γ * s_sign i + ξ_plus i
    let z_minus : Fin m → ℝ := fun i => z_2 - γ * s_sign i + ξ_minus i
    let w_3 := c • s_3 + e_3
    let δ2_plus := meanZeroProj (fun i => symSecant W.σ W.h (z_plus i) * w_3 i)
    let δ2_minus := meanZeroProj (fun i => symSecant W.σ W.h (z_minus i) * w_3 i)
    (∀ i : Fin m, |s_raw i| = α) →
    (∀ i : Fin m, (s_sign i) ^ 2 = 1) ∧
    (∀ i : Fin m,
      (symSecant W.σ W.h (z_2 + γ * s_sign i) - symSecant W.σ W.h (z_2 - γ * s_sign i)) * s_raw i =
        (symSecant W.σ W.h (z_2 + γ) - symSecant W.σ W.h (z_2 - γ)) * α) ∧
    (∀ i : Fin m,
      symSecant W.σ W.h (z_2 + γ * s_sign i) + symSecant W.σ W.h (z_2 - γ * s_sign i) = d_sum) ∧
    vecNorm (δ2_plus - δ2_minus) ≤
      |c| * |m_r| * W.L_σ * vecNorm s_3 +
        |c| * (W.L_σ / W.h) * (2 * α) * (vecNorm ξ_plus + vecNorm ξ_minus) + W.L_σ * vecNorm e_3 ∧
    vecNorm ((δ2_plus + δ2_minus) - (c * d_sum) • s_3) ≤
      |c| * (W.L_σ / W.h) * (2 * α) * (vecNorm ξ_plus + vecNorm ξ_minus) + 2 * W.L_σ * vecNorm e_3 := by
  intro s_sign s_3 m_r d_sum z_plus z_minus w_3 δ2_plus δ2_minus hs_abs
  have hs_sq : ∀ i : Fin m, (s_sign i) ^ 2 = 1 := fun i => by
    dsimp [s_sign]; rw [div_pow, ← sq_abs (s_raw i), hs_abs i, div_self (sq_pos_of_pos hα).ne']
  have hideal_d : ∀ i : Fin m,
      (symSecant W.σ W.h (z_2 + γ * s_sign i) - symSecant W.σ W.h (z_2 - γ * s_sign i)) * s_raw i =
        (symSecant W.σ W.h (z_2 + γ) - symSecant W.σ W.h (z_2 - γ)) * α := fun i => by
    have hsi : s_raw i = α * s_sign i := by dsimp [s_sign]; field_simp [hα.ne']
    rcases sq_eq_one_iff.mp (hs_sq i) with h | h <;> rw [hsi, h] <;> ring
  have hideal_s : ∀ i : Fin m,
      symSecant W.σ W.h (z_2 + γ * s_sign i) + symSecant W.σ W.h (z_2 - γ * s_sign i) = d_sum := fun i => by
    rcases sq_eq_one_iff.mp (hs_sq i) with h | h
    · rw [h]; dsimp [d_sum]; ring
    · rw [h]; dsimp [d_sum]; ring
  let d_ip : Fin m → ℝ := fun i => symSecant W.σ W.h (z_2 + γ * s_sign i)
  let d_im : Fin m → ℝ := fun i => symSecant W.σ W.h (z_2 - γ * s_sign i)
  let d_p : Fin m → ℝ := fun i => symSecant W.σ W.h (z_plus i)
  let d_m : Fin m → ℝ := fun i => symSecant W.σ W.h (z_minus i)
  refine ⟨hs_sq, hideal_d, hideal_s, ?_, ?_⟩
  · have hs3_eq : s_3 = α • meanZeroProj s_sign := by
      change meanZeroProj s_raw = α • meanZeroProj s_sign
      rw [← meanZeroProj_smul]
      exact congrArg meanZeroProj (funext fun i => by dsimp [s_sign]; field_simp [hα.ne'])
    let g_d : ℝ → ℝ := fun u => symSecant W.σ W.h (z_2 + γ * u) - symSecant W.σ W.h (z_2 - γ * u)
    have hgd_sum : g_d 1 + g_d (-1) = 0 := by dsimp [g_d]; ring
    have hgd_diff_le : |(g_d 1 - g_d (-1)) / 2| ≤ W.L_σ := by
      have hb1 := (W.symSecant_regularity (z_2 + γ) 0).1
      have hb2 := (W.symSecant_regularity (z_2 - γ) 0).1
      have hge : (g_d 1 - g_d (-1)) / 2 = symSecant W.σ W.h (z_2 + γ) - symSecant W.σ W.h (z_2 - γ) := by
        dsimp [g_d]; ring
      rw [hge, abs_le]; constructor <;> linarith
    have hideal_vec : meanZeroProj (fun i => (d_ip i - d_im i) * (c * s_3 i)) =
        (c * (-m_r * ((g_d 1 - g_d (-1)) / 2))) • s_3 := by
      have hfun : (fun i => g_d (s_sign i) * s_3 i) =
          (fun i => g_d (s_sign i) * (α • meanZeroProj s_sign) i) := by rw [← hs3_eq]
      have hr : meanZeroProj (fun i => g_d (s_sign i) * s_3 i) =
          (-m_r * ((g_d 1 - g_d (-1)) / 2)) • s_3 := by
        rw [hfun]
        simpa [hgd_sum, ← hs3_eq] using rademacher_sign_prod_meanZeroProj s_sign hs_sq α g_d
      rw [show (fun i => (d_ip i - d_im i) * (c * s_3 i)) =
        c • (fun i => g_d (s_sign i) * s_3 i) by ext i; dsimp [d_ip, d_im, g_d]; ring,
        meanZeroProj_smul, hr, smul_smul]
    have hsplit : δ2_plus - δ2_minus =
        meanZeroProj (fun i => (d_ip i - d_im i) * (c * s_3 i)) +
        (meanZeroProj (fun i => ((d_p i - d_ip i) + (-1 : ℝ) * (d_m i - d_im i)) * (c * s_3 i)) +
         meanZeroProj (fun i => (d_p i + (-1 : ℝ) * d_m i) * e_3 i)) := by
      dsimp [δ2_plus, δ2_minus, w_3, d_p, d_m, d_ip, d_im]
      rw [← meanZeroProj_add, ← meanZeroProj_sub, ← meanZeroProj_add]
      exact congrArg meanZeroProj (funext fun i => by dsimp; ring)
    have ht1 : vecNorm (meanZeroProj (fun i => (d_ip i - d_im i) * (c * s_3 i))) ≤
        |c| * |m_r| * W.L_σ * vecNorm s_3 := by
      rw [hideal_vec, vecNorm_smul, abs_mul, abs_mul, abs_neg]
      have h1 : |m_r| * |(g_d 1 - g_d (-1)) / 2| ≤ |m_r| * W.L_σ :=
        mul_le_mul_of_nonneg_left hgd_diff_le (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (vecNorm_nonneg _)).trans_eq (by ring)
    have hpert := rademacher_symSecant_pert_le W z_2 s_raw ξ_plus ξ_minus e_3
      (c := c) (sgn := -1) hα hs_abs
      (by norm_num) W.hL_pos.le (fun i => abs_le.mpr ⟨by linarith [(W.symSecant_regularity (z_plus i) 0).1,
        (W.symSecant_regularity (z_minus i) 0).1], by linarith [(W.symSecant_regularity (z_plus i) 0).1,
        (W.symSecant_regularity (z_minus i) 0).1]⟩)
    rw [hsplit]
    exact ((vecNorm_add_le _ _).trans (add_le_add ht1 hpert)).trans_eq (by ring)
  · have hcol : meanZeroProj (fun i => (d_ip i + d_im i) * (c * s_3 i)) = (c * d_sum) • s_3 := by
      have h1 : (fun i => (d_ip i + d_im i) * (c * s_3 i)) = (c * d_sum) • s_3 := by
        ext i; simp only [d_ip, d_im, Pi.smul_apply, smul_eq_mul]; rw [hideal_s i]; ring
      rw [h1, meanZeroProj_smul, show meanZeroProj s_3 = s_3 from meanZeroProj_idem s_raw]
    have hsplit : (δ2_plus + δ2_minus) - (c * d_sum) • s_3 =
        meanZeroProj (fun i => ((d_p i - d_ip i) + (1 : ℝ) * (d_m i - d_im i)) * (c * s_3 i)) +
        meanZeroProj (fun i => (d_p i + (1 : ℝ) * d_m i) * e_3 i) := by
      rw [← hcol]; dsimp [δ2_plus, δ2_minus, w_3, d_p, d_m, d_ip, d_im]
      rw [← meanZeroProj_add, ← meanZeroProj_sub, ← meanZeroProj_add]
      exact congrArg meanZeroProj (funext fun i => by dsimp; ring)
    rw [hsplit]
    exact rademacher_symSecant_pert_le W z_2 s_raw ξ_plus ξ_minus e_3 (c := c) (sgn := 1) hα hs_abs
      (by norm_num) (by linarith [W.hL_pos]) (fun i => abs_le.mpr
        ⟨by linarith [(W.symSecant_regularity (z_plus i) 0).1, (W.symSecant_regularity (z_minus i) 0).1],
         by linarith [(W.symSecant_regularity (z_plus i) 0).1, (W.symSecant_regularity (z_minus i) 0).1]⟩)

end
end Paper.Library.CoherentFitting.SpacetimeClosure.Core.SimultaneousTwoHiddenModel
