module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
public import Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra`

Pure-Mathlib (`v4.35.0`), limit-free arbitrary-depth (`L = k + 2 ≥ 2`, `r_task ≥ 1`) algebraic
bridge for `meanZeroProj`-centered Rademacher pullback chains and `RatchetFlowCocycle` carriers.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame (radSign radRow radMatrix)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
  (meanZeroProj meanZeroProj_idem meanZeroProj_selfAdjoint gershgorin_gram_coercive_and_posDef)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (BareRandomEnsemble)
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel (SimMultiParam simMultiBareInit)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (gram pairing quadForm RelLower)
open Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle
  (RatchetState RatchetFlowCocycle adjoint_carrier_annihilation)
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Backward Centered Pullback Chain (`L = k + 2 ≥ 2`, `r_task ≥ 1`) -/

def multihopW1 {k m d r_task : ℕ} (σ_1 : ℝ) (ω : BareRandomEnsemble k m d r_task) :
    Matrix (Fin m) (Fin d) ℝ := radMatrix m d σ_1 ω.1
def multihopHiddenW {k m d r_task : ℕ} (σ_hid : ℝ) (ω : BareRandomEnsemble k m d r_task)
    (ℓ : Fin (k + 1)) : Matrix (Fin m) (Fin m) ℝ := radMatrix m m σ_hid (ω.2.1 ℓ)
def multihopWOut {k m d r_task : ℕ} (σ_out : ℝ) (ω : BareRandomEnsemble k m d r_task) :
    Matrix (Fin r_task) (Fin m) ℝ := radMatrix r_task m σ_out ω.2.2

/-- Backward `P_⊥`-centered pullback recursion across `L` hidden layers. -/
def centeredPullbackChain {m L : ℕ} (W_hid : Fin L → Matrix (Fin m) (Fin m) ℝ)
    (v_top : Fin m → ℝ) (ℓ : Fin (L + 1)) : Fin m → ℝ :=
  Fin.induction (meanZeroProj v_top)
    (fun r v_next => meanZeroProj ((W_hid r.rev)ᵀ *ᵥ v_next)) ℓ.rev

lemma centeredPullbackChain_last {m L : ℕ} (W_hid : Fin L → Matrix (Fin m) (Fin m) ℝ)
    (v_top : Fin m → ℝ) : centeredPullbackChain W_hid v_top (Fin.last L) = meanZeroProj v_top := by
  simp [centeredPullbackChain]
lemma centeredPullbackChain_step {m L : ℕ} (W_hid : Fin L → Matrix (Fin m) (Fin m) ℝ)
    (v_top : Fin m → ℝ) (ℓ : Fin L) :
    centeredPullbackChain W_hid v_top ℓ.castSucc =
      meanZeroProj ((W_hid ℓ)ᵀ *ᵥ centeredPullbackChain W_hid v_top ℓ.succ) := by
  unfold centeredPullbackChain; rw [Fin.rev_castSucc, Fin.induction_succ, Fin.rev_rev, Fin.rev_succ]
lemma centeredPullbackChain_meanZero {m L : ℕ} (W_hid : Fin L → Matrix (Fin m) (Fin m) ℝ)
    (v_top : Fin m → ℝ) (ℓ : Fin (L + 1)) :
    meanZeroProj (centeredPullbackChain W_hid v_top ℓ) = centeredPullbackChain W_hid v_top ℓ :=
  Fin.lastCases (by rw [centeredPullbackChain_last]; exact meanZeroProj_idem _)
    (fun j => by rw [centeredPullbackChain_step]; exact meanZeroProj_idem _) ℓ

def multihopPullbackVec {k m d r_task : ℕ} (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (a : Fin r_task) (ℓ : Fin (k + 2)) : Fin m → ℝ :=
  centeredPullbackChain (multihopHiddenW σ_hid ω) (multihopWOut σ_out ω a) ℓ

/-- Pre-centering 1-hop raw pullback vector `r_{a, ℓ}` (`v_{a, ℓ} = meanZeroProj r_{a, ℓ}`). -/
def multihopRawPullbackVec {k m d r_task : ℕ} (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (a : Fin r_task) (ℓ : Fin (k + 2)) : Fin m → ℝ :=
  Fin.lastCases (multihopWOut σ_out ω a)
    (fun j => (multihopHiddenW σ_hid ω j)ᵀ *ᵥ multihopPullbackVec σ_hid σ_out ω a j.succ) ℓ

def multihopPullbackGram {k m d r_task : ℕ} (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (ℓ : Fin (k + 2)) : Matrix (Fin r_task) (Fin r_task) ℝ :=
  Matrix.of fun a b => multihopPullbackVec σ_hid σ_out ω a ℓ ⬝ᵥ multihopPullbackVec σ_hid σ_out ω b ℓ

lemma multihopPullbackVec_last {k m d r_task : ℕ} (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (a : Fin r_task) :
    multihopPullbackVec σ_hid σ_out ω a (Fin.last (k + 1)) =
      meanZeroProj (multihopWOut σ_out ω a) := centeredPullbackChain_last _ _
lemma multihopPullbackVec_step {k m d r_task : ℕ} (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (a : Fin r_task) (ℓ : Fin (k + 1)) :
    multihopPullbackVec σ_hid σ_out ω a ℓ.castSucc =
      meanZeroProj ((multihopHiddenW σ_hid ω ℓ)ᵀ *ᵥ
        multihopPullbackVec σ_hid σ_out ω a ℓ.succ) := centeredPullbackChain_step _ _ ℓ
lemma multihopPullbackVec_meanZero {k m d r_task : ℕ} (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (a : Fin r_task) (ℓ : Fin (k + 2)) :
    meanZeroProj (multihopPullbackVec σ_hid σ_out ω a ℓ) =
      multihopPullbackVec σ_hid σ_out ω a ℓ := centeredPullbackChain_meanZero _ _ ℓ
lemma multihopPullbackVec_eq_meanZeroProj_raw {k m d r_task : ℕ} (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (a : Fin r_task) (ℓ : Fin (k + 2)) :
    multihopPullbackVec σ_hid σ_out ω a ℓ =
      meanZeroProj (multihopRawPullbackVec σ_hid σ_out ω a ℓ) :=
  Fin.lastCases (by simpa [multihopRawPullbackVec] using multihopPullbackVec_last σ_hid σ_out ω a)
    (fun j => by simpa [multihopRawPullbackVec] using multihopPullbackVec_step σ_hid σ_out ω a j) ℓ

/-! ## Section 2 — Exact Adjoint Pullback & `RatchetFlowCocycle` Carrier Identity -/

/-- Static `P_⊥` projection matrix `1 - (1 / m) 1 1ᵀ`. -/
def meanZeroMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - Matrix.of (fun _ _ => (1 : ℝ) / (m : ℝ))
lemma meanZeroMat_transpose (m : ℕ) : (meanZeroMat m)ᵀ = meanZeroMat m := by
  ext i j; simp [meanZeroMat, Matrix.one_apply, eq_comm]
lemma meanZeroMat_mulVec_eq {m : ℕ} (v : Fin m → ℝ) : meanZeroMat m *ᵥ v = meanZeroProj v := by
  rw [meanZeroMat, Matrix.sub_mulVec, Matrix.one_mulVec]; ext i
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, one_div,
    ← Finset.mul_sum, meanZeroProj]; ring

def multihopCarrierMat {k m d r_task : ℕ} (σ_hid : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (ℓ : Fin (k + 1)) : Matrix (Fin m) (Fin m) ℝ :=
  meanZeroMat m * multihopHiddenW σ_hid ω ℓ * meanZeroMat m
def multihopDualFrame {k m d r_task : ℕ} (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (ℓ : Fin (k + 2)) : Matrix (Fin m) (Fin r_task) ℝ :=
  Matrix.of fun i a => multihopPullbackVec σ_hid σ_out ω a ℓ i
def multihopCarrierPrefix {k m d r_task : ℕ} (σ_hid : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (ℓ : Fin (k + 2)) : Matrix (Fin m) (Fin m) ℝ :=
  Fin.induction 1 (fun j W_prev => multihopCarrierMat σ_hid ω j * W_prev) ℓ
def multihopCarrierChain {k m d r_task : ℕ} (σ_hid : ℝ)
    (ω : BareRandomEnsemble k m d r_task) : Matrix (Fin m) (Fin m) ℝ :=
  multihopCarrierPrefix σ_hid ω (Fin.last (k + 1))

theorem multihopDualFrame_pullback {k m d r_task : ℕ} (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (ℓ : Fin (k + 1)) :
    multihopDualFrame σ_hid σ_out ω ℓ.castSucc =
      (multihopCarrierMat σ_hid ω ℓ)ᵀ * multihopDualFrame σ_hid σ_out ω ℓ.succ := by
  ext i a
  rw [show ((multihopCarrierMat σ_hid ω ℓ)ᵀ * multihopDualFrame σ_hid σ_out ω ℓ.succ) i a =
      ((multihopCarrierMat σ_hid ω ℓ)ᵀ *ᵥ
        fun r => multihopDualFrame σ_hid σ_out ω ℓ.succ r a) i from by
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct],
    show (multihopCarrierMat σ_hid ω ℓ)ᵀ =
        meanZeroMat m * (multihopHiddenW σ_hid ω ℓ)ᵀ * meanZeroMat m from by
      simp only [multihopCarrierMat, Matrix.transpose_mul, meanZeroMat_transpose, Matrix.mul_assoc],
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    meanZeroMat_mulVec_eq, meanZeroMat_mulVec_eq]
  change _ = meanZeroProj ((multihopHiddenW σ_hid ω ℓ)ᵀ *ᵥ
    meanZeroProj (multihopPullbackVec σ_hid σ_out ω a ℓ.succ)) i
  rw [multihopPullbackVec_meanZero, ← multihopPullbackVec_step]; rfl
lemma multihopDualFrame_prefix_pullback {k m d r_task : ℕ} (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (ℓ : Fin (k + 2)) :
    multihopDualFrame σ_hid σ_out ω 0 =
      (multihopCarrierPrefix σ_hid ω ℓ)ᵀ * multihopDualFrame σ_hid σ_out ω ℓ := by
  refine Fin.induction (by simp [multihopCarrierPrefix]) (fun j ih => ?_) ℓ
  rw [show multihopCarrierPrefix σ_hid ω j.succ = multihopCarrierMat σ_hid ω j *
      multihopCarrierPrefix σ_hid ω j.castSucc by simp [multihopCarrierPrefix],
    Matrix.transpose_mul, Matrix.mul_assoc, ← multihopDualFrame_pullback]; exact ih
theorem multihop_carrier_annihilation {k m d r_task : ℕ} (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (H_perp_0 : Matrix (Fin m) (Fin r_task) ℝ)
    (hperp : pairing (multihopDualFrame σ_hid σ_out ω 0) H_perp_0 = 0) :
    pairing (multihopDualFrame σ_hid σ_out ω (Fin.last (k + 1)))
      (multihopCarrierChain σ_hid ω * H_perp_0) = 0 :=
  adjoint_carrier_annihilation _ _ _ _
    (multihopDualFrame_prefix_pullback σ_hid σ_out ω (Fin.last (k + 1))) hperp
theorem multihop_oneHop_selfEcho_pairing {k m d r_task : ℕ} (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (ℓ : Fin (k + 1)) (a b : Fin r_task) :
    multihopPullbackVec σ_hid σ_out ω b ℓ.succ ⬝ᵥ
      (multihopHiddenW σ_hid ω ℓ *ᵥ multihopPullbackVec σ_hid σ_out ω a ℓ.castSucc) =
      multihopPullbackGram σ_hid σ_out ω ℓ.castSucc b a := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    ← multihopPullbackVec_meanZero σ_hid σ_out ω a ℓ.castSucc,
    ← meanZeroProj_selfAdjoint, ← multihopPullbackVec_step]; rfl

/-- Two-sided relative quadratic leakage `|uᵀ E u| ≤ ε uᵀ G u` on `ℝ^r`. -/
def MultihopRelQuadLeak {r : ℕ} (G E : Matrix (Fin r) (Fin r) ℝ) (ε : ℝ) : Prop :=
  ∀ u : Fin r → ℝ, |quadForm E u| ≤ ε * quadForm G u

private lemma multihopChainCocycle_W0_eq {k m d r_task : ℕ} (σ_hid : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (S : ℕ → RatchetState m r_task) (ρ β : ℕ → ℝ) :
    ∀ (n : ℕ) (hn : n ≤ k + 1)
      (F : ∀ ℓ, ℓ < n → RatchetFlowCocycle (S ℓ) (S (ℓ + 1)) (ρ ℓ) (β ℓ)),
      (∀ ℓ (hℓ : ℓ < n),
        (F ℓ hℓ).W_0 = multihopCarrierMat σ_hid ω ⟨ℓ, lt_of_lt_of_le hℓ hn⟩) →
      (RatchetFlowCocycle.chainCocycle S ρ β n F).W_0 =
        multihopCarrierPrefix σ_hid ω ⟨n, Nat.lt_succ_of_le hn⟩
  | 0, _, _, _ => rfl
  | n + 1, hn, F, hW => by
    dsimp [RatchetFlowCocycle.chainCocycle, RatchetFlowCocycle.reparam, RatchetFlowCocycle.comp]
    rw [hW n (Nat.lt_succ_self n), multihopChainCocycle_W0_eq σ_hid ω S ρ β n
      (Nat.le_of_succ_le hn) (fun ℓ hℓ => F ℓ (Nat.lt_succ_of_lt hℓ))
      (fun ℓ hℓ => hW ℓ (Nat.lt_succ_of_lt hℓ))]
    change multihopCarrierMat σ_hid ω ⟨n, hn⟩ *
      multihopCarrierPrefix σ_hid ω (⟨n, hn⟩ : Fin (k + 1)).castSucc =
      multihopCarrierPrefix σ_hid ω (⟨n, hn⟩ : Fin (k + 1)).succ
    unfold multihopCarrierPrefix; rw [Fin.induction_succ]

/-- **Multihop `RatchetFlowCocycle` Chain Closure** via `RatchetFlowCocycle.chain_closure`. -/
theorem multihop_ratchet_chain_closure {k m d r_task : ℕ} (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (S : ℕ → RatchetState m r_task)
    (A E : ℕ → Matrix (Fin r_task) (Fin r_task) ℝ) (α ε β : ℕ → ℝ)
    (hV : ∀ ℓ (hℓ : ℓ < k + 2), (S ℓ).V = multihopDualFrame σ_hid σ_out ω ⟨ℓ, hℓ⟩)
    (hgram : ∀ ℓ, ℓ < k + 1 → gram (S (ℓ + 1)).H_coh = A ℓ * gram (S ℓ).H_coh * (A ℓ)ᵀ + E ℓ)
    (hcong : ∀ ℓ, ℓ < k + 1 →
      RelLower (gram (S ℓ).H_coh) (A ℓ * gram (S ℓ).H_coh * (A ℓ)ᵀ) (1 + α ℓ))
    (hleak : ∀ ℓ, ℓ < k + 1 → MultihopRelQuadLeak (gram (S ℓ).H_coh) (E ℓ) (ε ℓ))
    (hρ : ∀ ℓ, ℓ < k + 1 → 0 < 1 + α ℓ - ε ℓ) (hβ : ∀ ℓ, ℓ < k + 1 → 0 ≤ β ℓ)
    (hperp : ∀ ℓ, ℓ < k + 1 → (S (ℓ + 1)).norm_perp ≤ β ℓ * (S ℓ).norm_perp) :
    let ρ := fun ℓ => 1 + α ℓ - ε ℓ
    let F : ∀ ℓ, ℓ < k + 1 → RatchetFlowCocycle (S ℓ) (S (ℓ + 1)) (ρ ℓ) (β ℓ) :=
      fun ℓ hℓ => RatchetFlowCocycle.ofGramStepTo (S ℓ) (S (ℓ + 1))
        (multihopCarrierMat σ_hid ω ⟨ℓ, hℓ⟩) (A ℓ) (E ℓ) (α ℓ) (ε ℓ) (β ℓ)
        (by rw [hV ℓ (Nat.lt_succ_of_lt hℓ), hV (ℓ + 1) (Nat.succ_lt_succ hℓ)]
            exact multihopDualFrame_pullback σ_hid σ_out ω ⟨ℓ, hℓ⟩)
        (hgram ℓ hℓ) (hcong ℓ hℓ) (hleak ℓ hℓ) (hρ ℓ hℓ) (hβ ℓ hℓ) (hperp ℓ hℓ)
    let Fc := RatchetFlowCocycle.chainCocycle S ρ β (k + 1) F
    (∏ ℓ ∈ Finset.range (k + 1), ρ ℓ) ^ r_task * (gram (S 0).H_coh).det ≤ (gram (S (k + 1)).H_coh).det ∧
    (S (k + 1)).norm_perp / (gram (S (k + 1)).H_coh).det ≤
      (∏ ℓ ∈ Finset.range (k + 1), β ℓ / ρ ℓ ^ r_task) * ((S 0).norm_perp / (gram (S 0).H_coh).det) ∧
    frobSq (S (k + 1)).H_perp / (gram (S (k + 1)).H_coh).det ≤
      (∏ ℓ ∈ Finset.range (k + 1), β ℓ / ρ ℓ ^ r_task) * ((S 0).norm_perp / (gram (S 0).H_coh).det) ∧
    Fc.W_0 = multihopCarrierChain σ_hid ω ∧
    pairing (S (k + 1)).V (multihopCarrierChain σ_hid ω * (S 0).H_perp) = 0 := by
  intro ρ F Fc
  have hchain := RatchetFlowCocycle.chain_closure S ρ β (k + 1) F
  have hW0 : Fc.W_0 = multihopCarrierChain σ_hid ω :=
    multihopChainCocycle_W0_eq σ_hid ω S ρ β (k + 1) le_rfl F fun _ _ => rfl
  exact ⟨hchain.1, hchain.2.1, hchain.2.2, hW0, by rw [← hW0]; exact Fc.carrier_annihilates⟩

/-! ## Section 3 — Coercivity, `PosDef`, Determinant Floor & Top-Layer Bounds -/

/-- **Multilayer Pullback Gram Coercivity, `.PosDef`, and Determinant Floor** via Gershgorin. -/
theorem multihopPullbackGram_coercive_and_posDef {k m d r_task : ℕ}
    (hr_task : 1 ≤ r_task) (σ_hid σ_out : ℝ) (ω : BareRandomEnsemble k m d r_task)
    (ℓ : Fin (k + 2)) {scale_ℓ : ℝ} (hscale : 0 < scale_ℓ)
    (hdiag : ∀ a : Fin r_task,
      (1 / 2 : ℝ) * scale_ℓ ^ 2 ≤ multihopPullbackGram σ_hid σ_out ω ℓ a a)
    (hoff : ∀ a b : Fin r_task, a ≠ b →
      |multihopPullbackGram σ_hid σ_out ω ℓ a b| ≤ scale_ℓ ^ 2 / (4 * (r_task : ℝ))) :
    let G := multihopPullbackGram σ_hid σ_out ω ℓ
    G.IsHermitian ∧
    (∀ z : Fin r_task → ℝ, (1 / 4 : ℝ) * scale_ℓ ^ 2 * (z ⬝ᵥ z) ≤ z ⬝ᵥ (G *ᵥ z)) ∧
    G.PosDef ∧ ((1 / 4 : ℝ) * scale_ℓ ^ 2) ^ r_task ≤ G.det := by
  have hres := gershgorin_gram_coercive_and_posDef hr_task (multihopPullbackGram σ_hid σ_out ω ℓ)
    (by ext a b; simp [multihopPullbackGram, dotProduct_comm])
    (c_diag := (1 / 2 : ℝ) * scale_ℓ ^ 2) (c_off := (1 / 4 : ℝ) * scale_ℓ ^ 2) (by positivity)
    (by nlinarith [sq_pos_of_pos hscale]) hdiag (fun a b hab => (hoff a b hab).trans_eq (by ring))
  rwa [show (1 / 2 : ℝ) * scale_ℓ ^ 2 - (1 / 4 : ℝ) * scale_ℓ ^ 2 =
    (1 / 4 : ℝ) * scale_ℓ ^ 2 by ring] at hres

private lemma abs_mean_le_of_sum_le {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) {B : ℝ}
    (hsum : |∑ j : Fin m, v j| ≤ B * Real.sqrt (m : ℝ)) :
    |(∑ j : Fin m, v j) / (m : ℝ)| ≤ B / Real.sqrt (m : ℝ) ∧
    ((∑ j : Fin m, v j) / (m : ℝ)) ^ 2 ≤ B ^ 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hmean : |(∑ j : Fin m, v j) / (m : ℝ)| ≤ B / Real.sqrt (m : ℝ) := by
    rw [abs_div, abs_of_pos hm_pos]
    exact (div_le_div_of_nonneg_right hsum hm_pos.le).trans_eq
      (by field_simp [hm_pos.ne', hsqrt.ne']; rw [Real.sq_sqrt hm_pos.le])
  refine ⟨hmean, ?_⟩; rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hmean 2).trans_eq (by rw [div_pow, Real.sq_sqrt hm_pos.le])

/-- **Top-Layer Sign Preservation & Amplitude Sandwich**. -/
theorem multihop_top_sign_and_bounds {k m d r_task : ℕ} (hm : 0 < m) (hr_task : 1 ≤ r_task)
    (σ_hid σ_out : ℝ) (hσ_out : 0 < σ_out) (ω : BareRandomEnsemble k m d r_task)
    (a : Fin r_task) (hsum : |∑ i : Fin m, multihopWOut σ_out ω a i| ≤
      (1 / (20 * Real.sqrt (r_task : ℝ))) * σ_out * Real.sqrt (m : ℝ)) (i : Fin m) :
    0 < multihopPullbackVec σ_hid σ_out ω a (Fin.last (k + 1)) i * multihopWOut σ_out ω a i ∧
    (19 / 20 : ℝ) * (σ_out / Real.sqrt (m : ℝ)) ≤
      |multihopPullbackVec σ_hid σ_out ω a (Fin.last (k + 1)) i| ∧
    |multihopPullbackVec σ_hid σ_out ω a (Fin.last (k + 1)) i| ≤
      (21 / 20 : ℝ) * (σ_out / Real.sqrt (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hr1 : (1 : ℝ) ≤ Real.sqrt (r_task : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hr_task)
  set w := multihopWOut σ_out ω a; set m_out : ℝ := (∑ j : Fin m, w j) / (m : ℝ)
  have hinv : 1 / (20 * Real.sqrt (r_task : ℝ)) ≤ 1 / 20 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hm_out : |m_out| ≤ (1 / 20 : ℝ) * (σ_out / Real.sqrt (m : ℝ)) :=
    ((abs_mean_le_of_sum_le hm w (hsum.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hinv hσ_out.le) hsqrt.le))).1).trans_eq (by ring)
  have hw_abs : |w i| = σ_out / Real.sqrt (m : ℝ) := by
    change |radRow σ_out (ω.2.2 a) i| = _
    rw [radRow, abs_mul, show |radSign (ω.2.2 a i)| = 1 by cases ω.2.2 a i <;> norm_num [radSign],
      one_mul, abs_of_pos (div_pos hσ_out hsqrt)]
  have hv : multihopPullbackVec σ_hid σ_out ω a (Fin.last (k + 1)) i = w i - m_out := by
    rw [multihopPullbackVec_last]; rfl
  have hmul : |m_out * w i| ≤ (1 / 20 : ℝ) * (σ_out / Real.sqrt (m : ℝ)) ^ 2 := by
    rw [abs_mul, hw_abs]; exact (mul_le_mul_of_nonneg_right hm_out (by positivity)).trans_eq (by ring)
  have hprod : (19 / 20 : ℝ) * (σ_out / Real.sqrt (m : ℝ)) ^ 2 ≤ (w i - m_out) * w i := by
    rw [show (w i - m_out) * w i = w i ^ 2 - m_out * w i by ring, ← sq_abs (w i), hw_abs]
    linarith [(abs_le.mp hmul).2]
  rw [hv]; exact ⟨lt_of_lt_of_le (by positivity) hprod,
    by linarith [hw_abs, abs_sub_abs_le_abs_sub (w i) m_out],
    by linarith [hw_abs, abs_sub (w i) m_out]⟩
/-- **Mean and Centering-Diff Bounds** from raw sum bound `|∑ j, r_j| ≤ B_sum √m`. -/
theorem multihop_mean_and_diff_le {k m d r_task : ℕ} (hm : 0 < m) (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (a : Fin r_task) (ℓ : Fin (k + 2)) {B_sum : ℝ}
    (hsum : |∑ j : Fin m, multihopRawPullbackVec σ_hid σ_out ω a ℓ j| ≤ B_sum * Real.sqrt (m : ℝ)) :
    |(∑ j : Fin m, multihopRawPullbackVec σ_hid σ_out ω a ℓ j) / (m : ℝ)| ≤ B_sum / Real.sqrt (m : ℝ) ∧
    vecNorm (multihopPullbackVec σ_hid σ_out ω a ℓ - multihopRawPullbackVec σ_hid σ_out ω a ℓ) ≤ B_sum ∧
    vecNormSq (multihopPullbackVec σ_hid σ_out ω a ℓ -
      multihopRawPullbackVec σ_hid σ_out ω a ℓ) ≤ B_sum ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hB : 0 ≤ B_sum :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hsum) (Real.sqrt_pos.mpr hm_pos)
  set r := multihopRawPullbackVec σ_hid σ_out ω a ℓ; set m_r : ℝ := (∑ j : Fin m, r j) / (m : ℝ)
  have hm_bd := abs_mean_le_of_sum_le hm r hsum
  have hdiff : vecNormSq (multihopPullbackVec σ_hid σ_out ω a ℓ - r) ≤ B_sum ^ 2 := by
    rw [show multihopPullbackVec σ_hid σ_out ω a ℓ - r = fun _ => -m_r by
        ext j; rw [multihopPullbackVec_eq_meanZeroProj_raw]; simp [meanZeroProj, r, m_r],
      show vecNormSq (fun _ : Fin m => -m_r) = (m : ℝ) * m_r ^ 2 by
        unfold vecNormSq; simp [Finset.sum_const, nsmul_eq_mul]]
    exact (mul_le_mul_of_nonneg_left hm_bd.2 hm_pos.le).trans_eq (by field_simp [hm_pos.ne'])
  exact ⟨hm_bd.1, (Real.sqrt_le_sqrt hdiff).trans_eq (Real.sqrt_sq hB), hdiff⟩
/-- **Relative Outlier Subset-Energy Transfer** onto `multihopPullbackVec`. -/
theorem multihop_outlier_rel_le {k m d r_task : ℕ} (hm : 0 < m) (σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d r_task) (a : Fin r_task) (ℓ : Fin (k + 2))
    {ρ_out scale_ℓ : ℝ} (hρ0 : 0 ≤ ρ_out) (hρ1 : ρ_out ≤ 1)
    (S : Finset (Fin m)) (hS : (S.card : ℝ) ≤ ρ_out * (m : ℝ))
    (hE : ∑ j ∈ S, multihopRawPullbackVec σ_hid σ_out ω a ℓ j ^ 2 ≤ 36 * Real.sqrt ρ_out * scale_ℓ ^ 2)
    (hsum : |∑ j : Fin m, multihopRawPullbackVec σ_hid σ_out ω a ℓ j| ≤ scale_ℓ * Real.sqrt (m : ℝ))
    (hlb : (1 / 2 : ℝ) * scale_ℓ ^ 2 ≤ vecNormSq (multihopPullbackVec σ_hid σ_out ω a ℓ)) :
    ∑ j ∈ S, multihopPullbackVec σ_hid σ_out ω a ℓ j ^ 2 ≤ 74 * Real.sqrt ρ_out * scale_ℓ ^ 2 ∧
    ∑ j ∈ S, multihopPullbackVec σ_hid σ_out ω a ℓ j ^ 2 ≤
      148 * Real.sqrt ρ_out * vecNormSq (multihopPullbackVec σ_hid σ_out ω a ℓ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set r := multihopRawPullbackVec σ_hid σ_out ω a ℓ; set m_r : ℝ := (∑ j : Fin m, r j) / (m : ℝ)
  have hsum_bd : ∑ j ∈ S, multihopPullbackVec σ_hid σ_out ω a ℓ j ^ 2 ≤
      2 * (∑ j ∈ S, r j ^ 2) + 2 * (S.card : ℝ) * m_r ^ 2 := by
    have hpt : ∀ j ∈ S, multihopPullbackVec σ_hid σ_out ω a ℓ j ^ 2 ≤ 2 * r j ^ 2 + 2 * m_r ^ 2 :=
      fun j _ => by
        rw [multihopPullbackVec_eq_meanZeroProj_raw]
        change (r j - m_r) ^ 2 ≤ 2 * r j ^ 2 + 2 * m_r ^ 2; nlinarith [sq_nonneg (r j + m_r)]
    exact (Finset.sum_le_sum hpt).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring)
  have hcard_bd : 2 * (S.card : ℝ) * m_r ^ 2 ≤ 2 * ρ_out * scale_ℓ ^ 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hS zero_le_two)
      (abs_mean_le_of_sum_le hm r hsum).2 (sq_nonneg _) (by positivity)).trans_eq
      (by field_simp [hm_pos.ne'])
  have hρ_le : ρ_out ≤ Real.sqrt ρ_out := (Real.mul_self_sqrt hρ0).symm.trans_le
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hρ1))
  have hscale_bd : ∑ j ∈ S, multihopPullbackVec σ_hid σ_out ω a ℓ j ^ 2 ≤
      74 * Real.sqrt ρ_out * scale_ℓ ^ 2 := by
    have := hsum_bd.trans (add_le_add (mul_le_mul_of_nonneg_left hE zero_le_two) hcard_bd)
    nlinarith [sq_nonneg scale_ℓ]
  exact ⟨hscale_bd, hscale_bd.trans (by nlinarith [Real.sqrt_nonneg ρ_out])⟩

/-! ## Section 4 — Connection to `SimMultiParam` (`simMultiBareInit`) -/

/-- At `r_task = 1`, `simMultiBareInit` matches `multihopW1`, `multihopHiddenW`, `multihopWOut`,
and `centeredPullbackChain` identically. -/
theorem simMultiBareInit_pullback_eq {k m d : ℕ} (σ_1 σ_hid σ_out : ℝ)
    (ω : BareRandomEnsemble k m d 1) :
    let θ_0 := simMultiBareInit σ_1 σ_hid σ_out ω
    θ_0.W₁ = multihopW1 σ_1 ω ∧
    (∀ ℓ : Fin (k + 1), θ_0.W_hid ℓ = multihopHiddenW σ_hid ω ℓ) ∧
    θ_0.w_out = multihopWOut σ_out ω 0 ∧ (∀ ℓ : Fin (k + 2),
      centeredPullbackChain θ_0.W_hid θ_0.w_out ℓ = multihopPullbackVec σ_hid σ_out ω 0 ℓ) :=
  ⟨rfl, fun _ => rfl, rfl, fun _ => rfl⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerPullbackAlgebra
