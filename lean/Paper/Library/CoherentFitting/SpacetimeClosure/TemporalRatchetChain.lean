module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.TemporalRatchetBridge
public import Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.TemporalRatchetChain` — Arbitrary-Horizon Temporal Ratchet Chain

Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0 admit`, `0` calculus / limits / `MeasureTheory`,
`0` concrete activation tokens) arbitrary-horizon temporal counterpart to `SpatialRatchetChain.lean`,
completely decoupled from spatial depth `L`:
1. **Section 1 — Arbitrary-Horizon Temporal `RatchetFlowCocycle` Composition & Closure**:
   `temporalStepCocycle`, `temporalChainCocycle`, `temporalChainCocycle_ofGram`, and
   `temporal_ratchet_chain_closure` via `RatchetFlowCocycle.chainCocycle` and `chain_closure`.
2. **Section 2 — Rank-1 Temporal Trajectory Specialization**:
   `temporal_rank1_chain_closure` specializing to `simTemporalRatchetState` across `t = 0..τ`.
3. **Section 3 — Generic Depth-`(k + 2)` Arrival Extraction Bridge**:
   `temporal_macroscopic_frob_of_proj`, `temporal_active_bulk_of_rms` (parameterized by arbitrary
   `r_win > 0`), `temporal_active_bulk_secant_of_rms`, and `temporal_multilayer_arrival_bridge`.
4. **Section 4 — Non-Trivial Concrete Temporal Witness (`τ = 3` & Arbitrary `τ : ℕ`)**:
   `witnessTemporalState`, `witnessTemporalCocycle`, and `temporal_chain_concrete_witness`.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.TemporalRatchetChain

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses (binaryLogisticLoss)
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm frobSq)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (gram pairing quadForm RelLower)
open Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle (RatchetState RatchetFlowCocycle)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration (meanZeroProj)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.SimultaneousTwoHiddenModel (SimultaneousTwoHiddenParam)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (m2ActiveCenter m2ActiveCenter_spec)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.TemporalRatchetBridge
  (simTemporalRatchetState simTemporalRatchetState_det simTemporalRatchetCocycle
    simMacroscopicFrob_of_proj simBinaryLoss_le_of_margin_and_avg)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Arbitrary-Horizon Temporal `RatchetFlowCocycle` Composition & Closure -/

private lemma chainCocycle_W0_eq_one {m r : ℕ} (S : ℕ → RatchetState m r) (ρ β : ℕ → ℝ) :
    ∀ τ : ℕ, (F : ∀ t, t < τ → RatchetFlowCocycle (S t) (S (t + 1)) (ρ t) (β t)) →
      (∀ t (ht : t < τ), (F t ht).W_0 = 1) →
      (RatchetFlowCocycle.chainCocycle S ρ β τ F).W_0 = 1
  | 0, _, _ => rfl
  | τ + 1, F, hW0 => by
      dsimp [RatchetFlowCocycle.chainCocycle, RatchetFlowCocycle.reparam, RatchetFlowCocycle.comp]
      rw [hW0 τ (Nat.lt_succ_self τ),
        chainCocycle_W0_eq_one S ρ β τ (fun t ht => F t (Nat.lt_succ_of_lt ht))
          (fun t ht => hW0 t (Nat.lt_succ_of_lt ht)),
        Matrix.one_mul]

/-- Single training-step temporal morphism `S t → S (t + 1)` with fixed carrier `W_0 = 1`. -/
def temporalStepCocycle {m r : ℕ} (S₁ S₂ : RatchetState m r) (ρ_t β_t : ℝ)
    (hV : S₁.V = S₂.V) (hcoh : RelLower (gram S₁.H_coh) (gram S₂.H_coh) ρ_t)
    (hρ : 0 < ρ_t) (hβ : 0 ≤ β_t) (hperp : S₂.norm_perp ≤ β_t * S₁.norm_perp) :
    RatchetFlowCocycle S₁ S₂ ρ_t β_t where
  W_0 := 1
  dual_pullback := by simpa [Matrix.transpose_one, Matrix.one_mul] using hV
  rho_pos := hρ
  beta_nonneg := hβ
  coh_relLower := hcoh
  perp_contraction := hperp

/-- Compose a horizon-`τ` temporal `RatchetFlowCocycle` across training steps `t = 0 → … → τ`
with fixed carrier `W_0 = 1`, coherent Loewner gains `ρ_tm`, and residual factors `β_tm`. -/
def temporalChainCocycle {m r : ℕ} (S : ℕ → RatchetState m r) (ρ_tm β_tm : ℕ → ℝ) (τ : ℕ)
    (hV : ∀ t, t < τ → (S t).V = (S (t + 1)).V)
    (hcoh : ∀ t, t < τ → RelLower (gram (S t).H_coh) (gram (S (t + 1)).H_coh) (ρ_tm t))
    (hρ : ∀ t, t < τ → 0 < ρ_tm t) (hβ : ∀ t, t < τ → 0 ≤ β_tm t)
    (hperp : ∀ t, t < τ → (S (t + 1)).norm_perp ≤ β_tm t * (S t).norm_perp) :
    RatchetFlowCocycle (S 0) (S τ)
      (∏ t ∈ Finset.range τ, ρ_tm t) (∏ t ∈ Finset.range τ, β_tm t) :=
  RatchetFlowCocycle.chainCocycle S ρ_tm β_tm τ fun t ht =>
    temporalStepCocycle (S t) (S (t + 1)) (ρ_tm t) (β_tm t)
      (hV t ht) (hcoh t ht) (hρ t ht) (hβ t ht) (hperp t ht)

/-- Compose a horizon-`τ` temporal `RatchetFlowCocycle` via per-step Gram ratchet congruences
`RatchetFlowCocycle.ofGramStepTo` with fixed carrier `W_0 = 1`. -/
def temporalChainCocycle_ofGram {m r : ℕ} (S : ℕ → RatchetState m r)
    (A E : ℕ → Matrix (Fin r) (Fin r) ℝ) (α_tm ε_tm β_tm : ℕ → ℝ) (τ : ℕ)
    (hV : ∀ t, t < τ → (S t).V = (S (t + 1)).V)
    (hgram : ∀ t, t < τ → gram (S (t + 1)).H_coh = A t * gram (S t).H_coh * (A t)ᵀ + E t)
    (hcong : ∀ t, t < τ →
      RelLower (gram (S t).H_coh) (A t * gram (S t).H_coh * (A t)ᵀ) (1 + α_tm t))
    (hleak : ∀ t, t < τ → ∀ u : Fin r → ℝ,
      |quadForm (E t) u| ≤ ε_tm t * quadForm (gram (S t).H_coh) u)
    (hρ : ∀ t, t < τ → 0 < 1 + α_tm t - ε_tm t) (hβ : ∀ t, t < τ → 0 ≤ β_tm t)
    (hperp : ∀ t, t < τ → (S (t + 1)).norm_perp ≤ β_tm t * (S t).norm_perp) :
    RatchetFlowCocycle (S 0) (S τ)
      (∏ t ∈ Finset.range τ, (1 + α_tm t - ε_tm t)) (∏ t ∈ Finset.range τ, β_tm t) :=
  RatchetFlowCocycle.chainCocycle S (fun t => 1 + α_tm t - ε_tm t) β_tm τ fun t ht =>
    RatchetFlowCocycle.ofGramStepTo (S t) (S (t + 1)) 1 (A t) (E t)
      (α_tm t) (ε_tm t) (β_tm t)
      (by simpa [Matrix.transpose_one, Matrix.one_mul] using hV t ht)
      (hgram t ht) (hcong t ht) (hleak t ht) (hρ t ht) (hβ t ht) (hperp t ht)

/-- Exact carrier identity `(temporalChainCocycle ...).W_0 = 1` across any horizon `τ : ℕ`. -/
lemma temporalChainCocycle_W0 {m r : ℕ} (S : ℕ → RatchetState m r) (ρ_tm β_tm : ℕ → ℝ) (τ : ℕ)
    (hV : ∀ t, t < τ → (S t).V = (S (t + 1)).V)
    (hcoh : ∀ t, t < τ → RelLower (gram (S t).H_coh) (gram (S (t + 1)).H_coh) (ρ_tm t))
    (hρ : ∀ t, t < τ → 0 < ρ_tm t) (hβ : ∀ t, t < τ → 0 ≤ β_tm t)
    (hperp : ∀ t, t < τ → (S (t + 1)).norm_perp ≤ β_tm t * (S t).norm_perp) :
    (temporalChainCocycle S ρ_tm β_tm τ hV hcoh hρ hβ hperp).W_0 = 1 :=
  chainCocycle_W0_eq_one S ρ_tm β_tm τ _ fun _ _ => rfl

/-- **Arbitrary-Horizon Temporal Ratchet Chain Closure**:
invokes `RatchetFlowCocycle.chain_closure` across ANY horizon `τ : ℕ` to prove coherent Gram
determinant growth, scalar and Frobenius dispersion-to-volume contraction, exact carrier identity
`W_0 = 1`, and dual annihilation `pairing (S τ).V (S 0).H_perp = 0`. -/
theorem temporal_ratchet_chain_closure {m r : ℕ}
    (S : ℕ → RatchetState m r) (ρ_tm β_tm : ℕ → ℝ) (τ : ℕ)
    (hV : ∀ t, t < τ → (S t).V = (S (t + 1)).V)
    (hcoh : ∀ t, t < τ → RelLower (gram (S t).H_coh) (gram (S (t + 1)).H_coh) (ρ_tm t))
    (hρ : ∀ t, t < τ → 0 < ρ_tm t) (hβ : ∀ t, t < τ → 0 ≤ β_tm t)
    (hperp : ∀ t, t < τ → (S (t + 1)).norm_perp ≤ β_tm t * (S t).norm_perp) :
    let Fc := temporalChainCocycle S ρ_tm β_tm τ hV hcoh hρ hβ hperp
    (∏ t ∈ Finset.range τ, ρ_tm t) ^ r * (gram (S 0).H_coh).det ≤ (gram (S τ).H_coh).det ∧
    (S τ).norm_perp / (gram (S τ).H_coh).det ≤
      (∏ t ∈ Finset.range τ, β_tm t / ρ_tm t ^ r) *
        ((S 0).norm_perp / (gram (S 0).H_coh).det) ∧
    frobSq (S τ).H_perp / (gram (S τ).H_coh).det ≤
      (∏ t ∈ Finset.range τ, β_tm t / ρ_tm t ^ r) *
        ((S 0).norm_perp / (gram (S 0).H_coh).det) ∧
    Fc.W_0 = 1 ∧
    pairing (S τ).V (S 0).H_perp = 0 := by
  intro Fc
  have hchain := RatchetFlowCocycle.chain_closure S ρ_tm β_tm τ fun t ht =>
    temporalStepCocycle (S t) (S (t + 1)) (ρ_tm t) (β_tm t)
      (hV t ht) (hcoh t ht) (hρ t ht) (hβ t ht) (hperp t ht)
  have hW0 : Fc.W_0 = 1 := temporalChainCocycle_W0 S ρ_tm β_tm τ hV hcoh hρ hβ hperp
  have hann : pairing (S τ).V (S 0).H_perp = 0 := by
    have hca := Fc.carrier_annihilates; rwa [hW0, Matrix.one_mul] at hca
  exact ⟨hchain.1, hchain.2.1, hchain.2.2, hW0, hann⟩

/-! ## Section 2 — Rank-1 Temporal Trajectory Specialization -/

/-- Orthogonal-complement residual `P_{u^⊥}(x) = x - ((u ⬝ᵥ x) / ‖u‖²) u`. -/
def rank1PerpResid {m : ℕ} (u_dir x : Fin m → ℝ) : Fin m → ℝ :=
  x - ((u_dir ⬝ᵥ x) / vecNormSq u_dir) • u_dir

/-- **Rank-1 Temporal Chain Closure**: specializes `temporal_ratchet_chain_closure` to
`simTemporalRatchetState u_dir (x t) (B_perp t)` (`t = 0..τ`) with `β_tm t = 1`
(`B_perp (t + 1) ≤ B_perp t`) and `ρ_tm t * (u_dir ⬝ᵥ x t)^2 ≤ (u_dir ⬝ᵥ x (t + 1))^2`. -/
theorem temporal_rank1_chain_closure {m : ℕ} (u_dir : Fin m → ℝ)
    (x : ℕ → Fin m → ℝ) (B_perp ρ_tm : ℕ → ℝ) (τ : ℕ)
    (hu : 0 < vecNormSq u_dir)
    (hdot : ∀ t, t ≤ τ → u_dir ⬝ᵥ x t ≠ 0)
    (hB0 : ∀ t, t ≤ τ → 0 ≤ B_perp t)
    (hperp : ∀ t, t ≤ τ → vecNormSq (rank1PerpResid u_dir (x t)) ≤ B_perp t)
    (hρ : ∀ t, t < τ → 0 < ρ_tm t)
    (hgrow : ∀ t, t < τ → ρ_tm t * (u_dir ⬝ᵥ x t) ^ 2 ≤ (u_dir ⬝ᵥ x (t + 1)) ^ 2)
    (hB_le : ∀ t, t < τ → B_perp (t + 1) ≤ B_perp t) :
    let S0 := simTemporalRatchetState u_dir (x 0) (B_perp 0) hu (hdot 0 (Nat.zero_le τ))
      (hB0 0 (Nat.zero_le τ)) (hperp 0 (Nat.zero_le τ))
    let Sτ := simTemporalRatchetState u_dir (x τ) (B_perp τ) hu (hdot τ le_rfl)
      (hB0 τ le_rfl) (hperp τ le_rfl)
    (∏ t ∈ Finset.range τ, ρ_tm t) * (u_dir ⬝ᵥ x 0) ^ 2 ≤ (u_dir ⬝ᵥ x τ) ^ 2 ∧
    B_perp τ / (gram Sτ.H_coh).det ≤
      (1 / ∏ t ∈ Finset.range τ, ρ_tm t) * (B_perp 0 / (gram S0.H_coh).det) ∧
    frobSq Sτ.H_perp / (gram Sτ.H_coh).det ≤
      (1 / ∏ t ∈ Finset.range τ, ρ_tm t) * (B_perp 0 / (gram S0.H_coh).det) ∧
    pairing Sτ.V S0.H_perp = 0 := by
  intro S0 Sτ
  let S : ℕ → RatchetState m 1 := fun t =>
    if ht : t ≤ τ then
      simTemporalRatchetState u_dir (x t) (B_perp t) hu (hdot t ht) (hB0 t ht) (hperp t ht)
    else S0
  have hSt : ∀ t (ht : t ≤ τ), S t =
      simTemporalRatchetState u_dir (x t) (B_perp t) hu (hdot t ht) (hB0 t ht) (hperp t ht) :=
    fun t ht => by dsimp [S]; split_ifs; rfl
  have hS0 : S 0 = S0 := hSt 0 (Nat.zero_le τ)
  have hSτ : S τ = Sτ := hSt τ le_rfl
  have hV : ∀ t, t < τ → (S t).V = (S (t + 1)).V := fun t ht => by
    rw [hSt t ht.le, hSt (t + 1) (Nat.succ_le_of_lt ht)]; rfl
  have hcoh : ∀ t, t < τ → RelLower (gram (S t).H_coh) (gram (S (t + 1)).H_coh) (ρ_tm t) :=
    fun t ht => by
      rw [hSt t ht.le, hSt (t + 1) (Nat.succ_le_of_lt ht)]
      exact (simTemporalRatchetCocycle u_dir (x t) (x (t + 1)) (B_perp t) (B_perp (t + 1)) (ρ_tm t)
        hu (hdot t ht.le) (hdot (t + 1) (Nat.succ_le_of_lt ht))
        (hB0 t ht.le) (hB0 (t + 1) (Nat.succ_le_of_lt ht))
        (hperp t ht.le) (hperp (t + 1) (Nat.succ_le_of_lt ht))
        (hρ t ht) (hgrow t ht) (hB_le t ht)).coh_relLower
  have hperp_step : ∀ t, t < τ → (S (t + 1)).norm_perp ≤ (1 : ℝ) * (S t).norm_perp := fun t ht => by
    rw [hSt t ht.le, hSt (t + 1) (Nat.succ_le_of_lt ht)]
    dsimp [simTemporalRatchetState]; rw [one_mul]; exact hB_le t ht
  have hcl := temporal_ratchet_chain_closure S ρ_tm (fun _ => 1) τ hV hcoh hρ
    (fun _ _ => zero_le_one) hperp_step
  have h1 := hcl.1; have h2 := hcl.2.1; have h3 := hcl.2.2.1; have h5 := hcl.2.2.2.2
  rw [hS0, hSτ] at h1 h2 h3 h5
  have hdet0 := simTemporalRatchetState_det u_dir (x 0) (B_perp 0) hu
    (hdot 0 (Nat.zero_le τ)) (hB0 0 (Nat.zero_le τ)) (hperp 0 (Nat.zero_le τ))
  have hdetτ := simTemporalRatchetState_det u_dir (x τ) (B_perp τ) hu
    (hdot τ le_rfl) (hB0 τ le_rfl) (hperp τ le_rfl)
  have hdot_grow : (∏ t ∈ Finset.range τ, ρ_tm t) * (u_dir ⬝ᵥ x 0) ^ 2 ≤ (u_dir ⬝ᵥ x τ) ^ 2 := by
    rw [pow_one, hdet0, hdetτ, ← mul_div_assoc] at h1
    exact (div_le_div_iff_of_pos_right hu).mp h1
  have hprod : (∏ t ∈ Finset.range τ, (1 : ℝ) / ρ_tm t ^ 1) =
      1 / ∏ t ∈ Finset.range τ, ρ_tm t := by
    simp_rw [pow_one, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [hprod] at h2 h3
  exact ⟨hdot_grow, h2, h3, h5⟩

/-! ## Section 3 — Generic Depth-`(k + 2)` Arrival Extraction Bridge -/

/-- Macroscopic non-lazy two-jet Layer-1 Frobenius movement lower bound for arbitrary `W1_0, W1_τ`. -/
theorem temporal_macroscopic_frob_of_proj {m d : ℕ}
    (W1_0 W1_τ : Matrix (Fin m) (Fin d) ℝ) (μ : Fin d → ℝ) (u_dir : Fin m → ℝ)
    {R_mu c_proj : ℝ} (hR_mu : 0 < R_mu) (hμ : vecNormSq μ ≤ R_mu ^ 2)
    (hu : 0 < vecNormSq u_dir) (hc : 0 ≤ c_proj)
    (hproj : c_proj * vecNorm u_dir * Real.sqrt (m : ℝ) ≤
      |u_dir ⬝ᵥ meanZeroProj ((W1_τ - W1_0) *ᵥ μ)|) :
    (c_proj ^ 2 / R_mu ^ 2) * (m : ℝ) ≤ frobSq (W1_τ - W1_0) :=
  simMacroscopicFrob_of_proj (⟨W1_0, 0, 0, 0⟩ : SimultaneousTwoHiddenParam 1 m d)
    ⟨W1_τ, 0, 0, 0⟩ μ u_dir hR_mu hμ hu hc hproj

/-- Active-bulk survival at both `±μ` across ANY layer pre-activation `z_plus, z_minus : Fin m → ℝ`
and ANY positive window `r_win > 0` (covering both `r_act` and `W.h`). -/
theorem temporal_active_bulk_of_rms {m : ℕ} (z_plus z_minus : Fin m → ℝ) (z_2 : ℝ)
    {B_z r_win ρ_out : ℝ} (hBz : 0 ≤ B_z) (hr_win : 0 < r_win)
    (h_plus : vecNormSq (fun i : Fin m => z_plus i - z_2) ≤ (m : ℝ) * B_z ^ 2)
    (h_minus : vecNormSq (fun i : Fin m => z_minus i - z_2) ≤ (m : ℝ) * B_z ^ 2)
    (hρ : 2 * (B_z / r_win) ^ 2 ≤ ρ_out) :
    (1 - ρ_out) * (m : ℝ) ≤
      ((Finset.univ.filter fun i : Fin m =>
        |z_plus i - z_2| ≤ r_win ∧ |z_minus i - z_2| ≤ r_win).card : ℝ) := by
  classical
  have _ := hBz
  let Good : Finset (Fin m) := Finset.univ.filter fun i : Fin m =>
    |z_plus i - z_2| ≤ r_win ∧ |z_minus i - z_2| ≤ r_win
  let Bad : Finset (Fin m) := Finset.univ.filter fun i : Fin m =>
    ¬ (|z_plus i - z_2| ≤ r_win ∧ |z_minus i - z_2| ≤ r_win)
  have hpart : (Good.card : ℝ) + (Bad.card : ℝ) = (m : ℝ) := by
    have hdisj : Disjoint Good Bad := Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp
    have hunion : Good ∪ Bad = Finset.univ := by
      ext i; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => em _⟩
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin] :
      Good.card + Bad.card = m)
  have hbad_pt : ∀ i ∈ Bad, r_win ^ 2 ≤ (z_plus i - z_2) ^ 2 + (z_minus i - z_2) ^ 2 := fun i hi => by
    rcases not_and_or.mp (Finset.mem_filter.mp hi).2 with hgt | hgt
    · have hp : r_win ^ 2 ≤ (z_plus i - z_2) ^ 2 :=
        (pow_le_pow_left₀ hr_win.le (lt_of_not_ge hgt).le 2).trans_eq (sq_abs _)
      linarith [sq_nonneg (z_minus i - z_2)]
    · have hm_sq : r_win ^ 2 ≤ (z_minus i - z_2) ^ 2 :=
        (pow_le_pow_left₀ hr_win.le (lt_of_not_ge hgt).le 2).trans_eq (sq_abs _)
      linarith [sq_nonneg (z_plus i - z_2)]
  have hbad_sum : (Bad.card : ℝ) * r_win ^ 2 ≤ 2 * (m : ℝ) * B_z ^ 2 := by
    calc (Bad.card : ℝ) * r_win ^ 2
        = ∑ _i ∈ Bad, r_win ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Bad, ((z_plus i - z_2) ^ 2 + (z_minus i - z_2) ^ 2) := Finset.sum_le_sum hbad_pt
      _ ≤ ∑ i : Fin m, ((z_plus i - z_2) ^ 2 + (z_minus i - z_2) ^ 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = vecNormSq (fun i => z_plus i - z_2) + vecNormSq (fun i => z_minus i - z_2) := by
          unfold vecNormSq; exact Finset.sum_add_distrib
      _ ≤ (m : ℝ) * B_z ^ 2 + (m : ℝ) * B_z ^ 2 := add_le_add h_plus h_minus
      _ = 2 * (m : ℝ) * B_z ^ 2 := by ring
  have hbad_card : (Bad.card : ℝ) ≤ ρ_out * (m : ℝ) := by
    have h1 : (Bad.card : ℝ) * r_win ^ 2 ≤ (2 * (B_z / r_win) ^ 2 * (m : ℝ)) * r_win ^ 2 := by
      calc (Bad.card : ℝ) * r_win ^ 2 ≤ 2 * (m : ℝ) * B_z ^ 2 := hbad_sum
        _ = (2 * (B_z / r_win) ^ 2 * (m : ℝ)) * r_win ^ 2 := by field_simp [hr_win.ne']
    exact (le_of_mul_le_mul_right h1 (sq_pos_of_pos hr_win)).trans
      (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg m))
  change (1 - ρ_out) * (m : ℝ) ≤ (Good.card : ℝ); linarith

/-- Active-bulk `symSecant` floor `w_min ≤ symSecant W.σ W.h (z_± i)` at `r_win = r_act` via `(M2)`. -/
theorem temporal_active_bulk_secant_of_rms (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz_star : z_star ∈ W.S_active) {m : ℕ} (z_plus z_minus : Fin m → ℝ)
    {B_z ρ_out : ℝ} (hBz : 0 ≤ B_z)
    (h_plus : vecNormSq (fun i : Fin m => z_plus i - m2ActiveCenter W hz_star) ≤ (m : ℝ) * B_z ^ 2)
    (h_minus : vecNormSq (fun i : Fin m => z_minus i - m2ActiveCenter W hz_star) ≤ (m : ℝ) * B_z ^ 2)
    (hρ : 2 * (B_z / (W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ))) ^ 2 ≤ ρ_out) :
    let w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    (1 - ρ_out) * (m : ℝ) ≤
      ((Finset.univ.filter fun i : Fin m =>
        w_min ≤ symSecant W.σ W.h (z_plus i) ∧ w_min ≤ symSecant W.σ W.h (z_minus i)).card : ℝ) := by
  classical
  intro w_min
  obtain ⟨_, _, hr_act_pos, _, _, _, hball⟩ := m2ActiveCenter_spec W hz_star
  set z_2 := m2ActiveCenter W hz_star
  set r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
  have hbulk := temporal_active_bulk_of_rms z_plus z_minus z_2 hBz hr_act_pos h_plus h_minus hρ
  have hsub :
      (Finset.univ.filter fun i : Fin m => |z_plus i - z_2| ≤ r_act ∧ |z_minus i - z_2| ≤ r_act) ⊆
      (Finset.univ.filter fun i : Fin m =>
        w_min ≤ symSecant W.σ W.h (z_plus i) ∧ w_min ≤ symSecant W.σ W.h (z_minus i)) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hp, hm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hball _ hp, hball _ hm⟩
  exact hbulk.trans (by exact_mod_cast Finset.card_le_card hsub)

/-- **Generic Depth-`(k + 2)` Temporal Arrival Bridge**:
combines Layer-1 macroscopic Frobenius movement, layerwise active-bulk survival across ALL
`ℓ : Fin (k + 2)` at arbitrary positive windows `r_win ℓ`, and binary logistic loss arrival. -/
theorem temporal_multilayer_arrival_bridge {k m d : ℕ}
    (W1_0 W1_τ : Matrix (Fin m) (Fin d) ℝ) (μ : Fin d → ℝ) (u_dir : Fin m → ℝ)
    {R_mu c_proj : ℝ} (hR_mu : 0 < R_mu) (hμ : vecNormSq μ ≤ R_mu ^ 2)
    (hu : 0 < vecNormSq u_dir) (hc : 0 ≤ c_proj)
    (hproj : c_proj * vecNorm u_dir * Real.sqrt (m : ℝ) ≤
      |u_dir ⬝ᵥ meanZeroProj ((W1_τ - W1_0) *ᵥ μ)|)
    (z_plus z_minus : Fin (k + 2) → Fin m → ℝ) (z_2 : ℝ)
    (B_z r_win ρ_out : Fin (k + 2) → ℝ)
    (hBz : ∀ ℓ : Fin (k + 2), 0 ≤ B_z ℓ)
    (hr_win : ∀ ℓ : Fin (k + 2), 0 < r_win ℓ)
    (h_plus : ∀ ℓ : Fin (k + 2),
      vecNormSq (fun i : Fin m => z_plus ℓ i - z_2) ≤ (m : ℝ) * (B_z ℓ) ^ 2)
    (h_minus : ∀ ℓ : Fin (k + 2),
      vecNormSq (fun i : Fin m => z_minus ℓ i - z_2) ≤ (m : ℝ) * (B_z ℓ) ^ 2)
    (hρ_out : ∀ ℓ : Fin (k + 2), 2 * (B_z ℓ / r_win ℓ) ^ 2 ≤ ρ_out ℓ)
    {f_plus f_minus M_goal ε_goal : ℝ} (hε : 0 < ε_goal)
    (hM : Real.log (1 / ε_goal) ≤ M_goal)
    (hdiff : M_goal + |(f_plus + f_minus) / 2| ≤ (f_plus - f_minus) / 2) :
    (c_proj ^ 2 / R_mu ^ 2) * (m : ℝ) ≤ frobSq (W1_τ - W1_0) ∧
    (∀ ℓ : Fin (k + 2), (1 - ρ_out ℓ) * (m : ℝ) ≤
      ((Finset.univ.filter fun i : Fin m =>
        |z_plus ℓ i - z_2| ≤ r_win ℓ ∧ |z_minus ℓ i - z_2| ≤ r_win ℓ).card : ℝ)) ∧
    binaryLogisticLoss f_plus f_minus ≤ ε_goal :=
  ⟨temporal_macroscopic_frob_of_proj W1_0 W1_τ μ u_dir hR_mu hμ hu hc hproj,
   fun ℓ => temporal_active_bulk_of_rms (z_plus ℓ) (z_minus ℓ) z_2 (hBz ℓ) (hr_win ℓ)
     (h_plus ℓ) (h_minus ℓ) (hρ_out ℓ),
   simBinaryLoss_le_of_margin_and_avg hε hM hdiff⟩

/-! ## Section 4 — Concrete Non-Trivial Temporal Witness (`τ = 3` & General `τ : ℕ`) -/

/-- Witness coherent direction `e₀ : ℝ^2`. -/
def witnessTemporalU : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0

/-- Witness temporal trajectory `x t = (2^t, (1/2)^t) : ℝ^2`. -/
def witnessTemporalX (t : ℕ) : Fin 2 → ℝ :=
  fun i => if i = 0 then (2 : ℝ) ^ t else (1 / 2 : ℝ) ^ t

lemma witnessTemporalU_normSq : vecNormSq witnessTemporalU = 1 := by
  simp [vecNormSq, witnessTemporalU]

lemma witnessTemporalU_dot (t : ℕ) :
    witnessTemporalU ⬝ᵥ witnessTemporalX t = (2 : ℝ) ^ t := by
  unfold dotProduct witnessTemporalU witnessTemporalX; simp [Fin.sum_univ_two]

lemma witnessTemporalPerp_normSq (t : ℕ) :
    vecNormSq (witnessTemporalX t -
      ((witnessTemporalU ⬝ᵥ witnessTemporalX t) / vecNormSq witnessTemporalU) •
        witnessTemporalU) = (1 / 4 : ℝ) ^ t := by
  rw [witnessTemporalU_dot, witnessTemporalU_normSq, div_one]
  unfold vecNormSq witnessTemporalX witnessTemporalU
  simp [Fin.sum_univ_two, ← pow_mul, mul_comm t 2]
  rw [pow_mul]; norm_num

/-- Concrete width-`2`, rank-`1` temporal state `simTemporalRatchetState` at step `t`. -/
def witnessTemporalState (t : ℕ) : RatchetState 2 1 :=
  simTemporalRatchetState witnessTemporalU (witnessTemporalX t) ((1 / 4 : ℝ) ^ t)
    (by rw [witnessTemporalU_normSq]; norm_num)
    (by rw [witnessTemporalU_dot]; exact pow_ne_zero t (by norm_num))
    (by positivity)
    (le_of_eq (witnessTemporalPerp_normSq t))

lemma witnessTemporal_step_relLower (t : ℕ) :
    RelLower (gram (witnessTemporalState t).H_coh)
      (gram (witnessTemporalState (t + 1)).H_coh) 4 :=
  (simTemporalRatchetCocycle witnessTemporalU (witnessTemporalX t) (witnessTemporalX (t + 1))
    ((1 / 4 : ℝ) ^ t) ((1 / 4 : ℝ) ^ (t + 1)) 4
    (by rw [witnessTemporalU_normSq]; norm_num)
    (by rw [witnessTemporalU_dot]; exact pow_ne_zero t (by norm_num))
    (by rw [witnessTemporalU_dot]; exact pow_ne_zero (t + 1) (by norm_num))
    (by positivity) (by positivity)
    (le_of_eq (witnessTemporalPerp_normSq t))
    (le_of_eq (witnessTemporalPerp_normSq (t + 1)))
    (by norm_num)
    (by rw [witnessTemporalU_dot, witnessTemporalU_dot, pow_succ]; exact le_of_eq (by ring))
    (by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by norm_num))).coh_relLower

lemma witnessTemporal_step_perp (t : ℕ) :
    (witnessTemporalState (t + 1)).norm_perp ≤ (1 / 4 : ℝ) * (witnessTemporalState t).norm_perp := by
  dsimp [witnessTemporalState, simTemporalRatchetState]; rw [pow_succ]; exact le_of_eq (by ring)

/-- Concrete horizon-`τ` temporal `RatchetFlowCocycle` (`ρ = 4`, `β = 1/4`). -/
def witnessTemporalCocycle (τ : ℕ) :
    RatchetFlowCocycle (witnessTemporalState 0) (witnessTemporalState τ)
      (∏ _t ∈ Finset.range τ, (4 : ℝ)) (∏ _t ∈ Finset.range τ, (1 / 4 : ℝ)) :=
  temporalChainCocycle witnessTemporalState (fun _ => 4) (fun _ => 1 / 4) τ
    (fun _ _ => rfl) (fun t _ => witnessTemporal_step_relLower t)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun t _ => witnessTemporal_step_perp t)

/-- **Concrete Non-Trivial Temporal Chain Witness (`τ = 3` & General `τ : ℕ`)**:
certifies non-trivial orthogonal residual `H_perp ≠ 0`, general-`τ` determinant growth `(4)^τ`,
`1/16^τ` contraction, exact `W_0 = 1`, dual annihilation, rank-1 trajectory closure, and `τ = 3`
values `det(S 3) = 64`, `B_perp 3 / det(S 3) = 1 / 4096`. -/
theorem temporal_chain_concrete_witness :
    (witnessTemporalState 0).H_perp ≠ 0 ∧
    (∀ τ : ℕ,
      (4 : ℝ) ^ τ * (gram (witnessTemporalState 0).H_coh).det ≤
        (gram (witnessTemporalState τ).H_coh).det ∧
      (witnessTemporalState τ).norm_perp / (gram (witnessTemporalState τ).H_coh).det ≤
        (1 / 16 : ℝ) ^ τ *
          ((witnessTemporalState 0).norm_perp / (gram (witnessTemporalState 0).H_coh).det) ∧
      (witnessTemporalCocycle τ).W_0 = 1 ∧
      pairing (witnessTemporalState τ).V (witnessTemporalState 0).H_perp = 0 ∧
      (∏ _t ∈ Finset.range τ, (4 : ℝ)) * (witnessTemporalU ⬝ᵥ witnessTemporalX 0) ^ 2 ≤
        (witnessTemporalU ⬝ᵥ witnessTemporalX τ) ^ 2) ∧
    ((gram (witnessTemporalState 3).H_coh).det = 64 ∧
      (witnessTemporalState 3).norm_perp / (gram (witnessTemporalState 3).H_coh).det = 1 / 4096 ∧
      (4 : ℝ) ^ 3 * (gram (witnessTemporalState 0).H_coh).det ≤
        (gram (witnessTemporalState 3).H_coh).det ∧
      pairing (witnessTemporalState 3).V (witnessTemporalState 0).H_perp = 0) := by
  have hH0 : (witnessTemporalState 0).H_perp ≠ 0 := fun h0 => by
    have he := congrFun (congrFun h0 ⟨1, by omega⟩) 0
    simp [witnessTemporalState, simTemporalRatchetState, witnessTemporalX, witnessTemporalU] at he
  have hdet_gen : ∀ τ : ℕ, (gram (witnessTemporalState τ).H_coh).det = (4 : ℝ) ^ τ := fun τ => by
    dsimp [witnessTemporalState]
    rw [simTemporalRatchetState_det, witnessTemporalU_dot, witnessTemporalU_normSq, div_one,
      ← pow_mul, mul_comm τ 2, pow_mul]; norm_num
  have hgen : ∀ τ : ℕ, (4 : ℝ) ^ τ * (gram (witnessTemporalState 0).H_coh).det ≤
      (gram (witnessTemporalState τ).H_coh).det ∧
    (witnessTemporalState τ).norm_perp / (gram (witnessTemporalState τ).H_coh).det ≤
      (1 / 16 : ℝ) ^ τ *
        ((witnessTemporalState 0).norm_perp / (gram (witnessTemporalState 0).H_coh).det) ∧
    (witnessTemporalCocycle τ).W_0 = 1 ∧
    pairing (witnessTemporalState τ).V (witnessTemporalState 0).H_perp = 0 ∧
    (∏ _t ∈ Finset.range τ, (4 : ℝ)) * (witnessTemporalU ⬝ᵥ witnessTemporalX 0) ^ 2 ≤
      (witnessTemporalU ⬝ᵥ witnessTemporalX τ) ^ 2 := fun τ => by
    have hcl := temporal_ratchet_chain_closure witnessTemporalState (fun _ => 4) (fun _ => 1 / 4) τ
      (fun _ _ => rfl) (fun t _ => witnessTemporal_step_relLower t)
      (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun t _ => witnessTemporal_step_perp t)
    have hrk := temporal_rank1_chain_closure witnessTemporalU witnessTemporalX
      (fun t => (1 / 4 : ℝ) ^ t) (fun _ => 4) τ (by rw [witnessTemporalU_normSq]; norm_num)
      (fun t _ => by rw [witnessTemporalU_dot]; exact pow_ne_zero t (by norm_num))
      (fun _ _ => by positivity) (fun t _ => le_of_eq (witnessTemporalPerp_normSq t))
      (fun _ _ => by norm_num)
      (fun t _ => by rw [witnessTemporalU_dot, witnessTemporalU_dot, pow_succ]; exact le_of_eq (by ring))
      (fun t _ => by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) (by norm_num))
    have hp4 : (∏ _t ∈ Finset.range τ, (4 : ℝ)) ^ 1 = (4 : ℝ) ^ τ := by simp
    have hp16 : (∏ _t ∈ Finset.range τ, (1 / 4 : ℝ) / (4 : ℝ) ^ 1) = (1 / 16 : ℝ) ^ τ := by
      rw [Finset.prod_congr rfl (fun _ _ => show (1 / 4 : ℝ) / (4 : ℝ) ^ 1 = 1 / 16 by norm_num)]; simp
    have hd := hcl.1; have hn := hcl.2.1; rw [hp4] at hd; rw [hp16] at hn
    exact ⟨hd, hn, hcl.2.2.2.1, hcl.2.2.2.2, hrk.1⟩
  have hdet3 : (gram (witnessTemporalState 3).H_coh).det = 64 := by rw [hdet_gen 3]; norm_num
  have hratio3 :
      (witnessTemporalState 3).norm_perp / (gram (witnessTemporalState 3).H_coh).det = 1 / 4096 := by
    rw [hdet3]; dsimp [witnessTemporalState, simTemporalRatchetState]; norm_num
  exact ⟨hH0, hgen, hdet3, hratio3, (hgen 3).1, (hgen 3).2.2.2.1⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.TemporalRatchetChain
