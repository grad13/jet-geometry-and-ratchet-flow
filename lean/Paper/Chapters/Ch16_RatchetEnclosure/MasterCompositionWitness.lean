module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Chapters.Ch16_RatchetEnclosure.MasterCompositionTheorem

/-!
# `MasterCompositionWitness` — Multi-Layer, Multi-Width Nonlinear Witness

Concrete non-vacuous witness instantiating `master_ratchet_enclosure_composition` on
depth `L = 3` (`k = 1`, three distinct non-identity hidden layers `wM0`, `wM1`, `wM2`),
width `m = wWid := max 2 (multihopMultiClassCriticalWidth 1 2 (1 / 10) (1 / 2))`,
`r_task = 2`, `C = 3`, `N = N' = 4`, `unboundedPiecewiseRampOrder3Witness` (`unitRamp`),
surfacing all four stages (Stages 0--3) with unseen test risk ceiling `R_cone = 1 / 15 < 1 / 10`.
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.MasterCompositionWitness

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Library.Common.LinearAlgebra
open Paper.Library.Common.GramLoewner
open Paper.Library.Common.RationalLyapunovCone
open Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame (unifProb)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble
open Paper.Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition
open Paper.Library.CoherentFitting.RatchetEnclosure.PopulationMomentClosure
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
open Paper.Library.CoherentFitting.RatchetEnclosure.Wall2IntraCellClosure
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
open Paper.Chapters.Ch16_RatchetEnclosure.MasterCompositionTheorem

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Shared-Width Embedding & `2 × 2` Block Lift -/

/-- Critical width shared across `BareMLPParam 1 wWid wWid 3` and `BareRandomEnsemble 1 wWid wWid 2`. -/
def wWid : ℕ := max 2 (multihopMultiClassCriticalWidth 1 2 (1 / 10) (1 / 2))

lemma wWid_ge_two : 2 ≤ wWid := le_max_left _ _

/-- Isometric coordinate embedding `ℝ² ↪ ℝ^{wWid}` onto the first two neurons. -/
def wEmb : Matrix (Fin wWid) (Fin 2) ℝ :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

/-- Embedding index `Fin 2 ↪ Fin wWid`. -/
def wIdx (j : Fin 2) : Fin wWid := ⟨j.val, by have := wWid_ge_two; omega⟩

private lemma wEmb_apply (u : Fin 2 → ℝ) (i : Fin wWid) :
    (wEmb *ᵥ u) i = if hi : i.val < 2 then u ⟨i.val, hi⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, wEmb, Matrix.of_apply]
  by_cases hi : i.val < 2
  · simp only [hi, ↓reduceDIte]; exact (Finset.sum_eq_single ⟨i.val, hi⟩
      (fun j _ hj => by simp [show i.val ≠ j.val from fun he => hj (Fin.ext he.symm)])
      (fun h => absurd (Finset.mem_univ _) h)).trans (by simp)
  · simp only [hi, ↓reduceDIte]; exact Finset.sum_eq_zero fun j _ => by simp [show i.val ≠ j.val by omega]

lemma wEmb_transpose_mul : wEmbᵀ * wEmb = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, wEmb, Matrix.of_apply, Matrix.one_apply]
  exact (Finset.sum_eq_single (wIdx a)
    (fun i _ hi => by simp [show i.val ≠ a.val from fun he => hi (Fin.ext he)])
    (fun h => absurd (Finset.mem_univ _) h)).trans (by
      by_cases hab : a = b
      · subst hab; simp [wIdx]
      · simp [wIdx, hab, show a.val ≠ b.val from fun he => hab (Fin.ext he)])

lemma wEmb_mulVec_normSq (u : Fin 2 → ℝ) : vecNormSq (wEmb *ᵥ u) = vecNormSq u := by
  unfold vecNormSq
  simp_rw [wEmb_apply]
  let e : Fin 2 ↪ Fin wWid := ⟨wIdx, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => by
      change (if hi : (wIdx j).val < 2 then u ⟨(wIdx j).val, hi⟩ else 0) ^ 2 = u j ^ 2
      have hj : (wIdx j).val < 2 := j.isLt
      simp only [hj, ↓reduceDIte]
      rfl
  · intro i _ hi
    simp [show ¬ i.val < 2 from fun lt =>
      hi (Finset.mem_map.mpr ⟨⟨i.val, lt⟩, Finset.mem_univ _, Fin.ext rfl⟩)]

private lemma wEmbT_normSq_le (v : Fin wWid → ℝ) : vecNormSq (wEmbᵀ *ᵥ v) ≤ vecNormSq v := by
  let e : Fin 2 ↪ Fin wWid := ⟨wIdx, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hval : ∀ j : Fin 2, (wEmbᵀ *ᵥ v) j = v (wIdx j) := fun j => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, wEmb, Matrix.of_apply]
    exact (Finset.sum_eq_single (wIdx j)
      (fun i _ hi => by simp [show i.val ≠ j.val from fun he => hi (Fin.ext he)])
      (fun h => absurd (Finset.mem_univ _) h)).trans (by simp [wIdx])
  calc vecNormSq (wEmbᵀ *ᵥ v) = ∑ j ∈ Finset.univ.map e, (v j) ^ 2 := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun j _ => by rw [hval j]; rfl
    _ ≤ vecNormSq v := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

/-- Embeds a `2 × 2` block into `Matrix (Fin wWid) (Fin wWid) ℝ`. -/
def wLift (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin wWid) (Fin wWid) ℝ :=
  wEmb * M * wEmbᵀ

lemma wLift_mul_wEmb (M : Matrix (Fin 2) (Fin 2) ℝ) : wLift M * wEmb = wEmb * M := by
  unfold wLift
  rw [Matrix.mul_assoc, Matrix.mul_assoc, wEmb_transpose_mul, Matrix.mul_one]

lemma wLift_opNorm_le_one (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ u : Fin 2 → ℝ, vecNormSq (M *ᵥ u) ≤ vecNormSq u) (v : Fin wWid → ℝ) :
    vecNorm (wLift M *ᵥ v) ≤ 1 * vecNorm v := by
  have he : wLift M *ᵥ v = wEmb *ᵥ (M *ᵥ (wEmbᵀ *ᵥ v)) := by
    unfold wLift
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [one_mul]
  unfold vecNorm
  rw [he, wEmb_mulVec_normSq]
  exact Real.sqrt_le_sqrt ((hM _).trans (wEmbT_normSq_le v))

lemma wLift_entry_wIdx (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    wLift M (wIdx i) (wIdx j) = M i j := by
  have hmat : wEmbᵀ * wLift M * wEmb = M := by
    rw [Matrix.mul_assoc, wLift_mul_wEmb, ← Matrix.mul_assoc, wEmb_transpose_mul, Matrix.one_mul]
  have hent := congrFun (congrFun hmat i) j
  have hval : (wEmbᵀ * wLift M * wEmb) i j = wLift M (wIdx i) (wIdx j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, wEmb, Matrix.of_apply]
    rw [Finset.sum_eq_single (wIdx j)]
    · rw [show (if (wIdx j).val = j.val then (1 : ℝ) else 0) = 1 by simp [wIdx], mul_one]
      rw [Finset.sum_eq_single (wIdx i)]
      · rw [show (if (wIdx i).val = i.val then (1 : ℝ) else 0) = 1 by simp [wIdx], one_mul]
      · intro a _ ha
        simp [show a.val ≠ i.val from fun he => ha (Fin.ext he)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [show b.val ≠ j.val from fun he => hb (Fin.ext he)]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hval.symm.trans hent

/-! ## Section 2 — Concrete Parameters & Nonlinear Witness -/

def wM0 : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 0, 1 / 2]
def wM1 : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 1 / 2, 1 / 2]
def wM2 : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 4; 1 / 4, 1 / 2]
def wV2 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
def wH2 : Matrix (Fin 2) (Fin 2) ℝ := !![20, 20; 0, 40]
def wB : Matrix (Fin 3) (Fin 2) ℝ := !![2, 1; 0, 2; 1, 0]
def wV : Matrix (Fin wWid) (Fin 2) ℝ := wEmb * wV2
def wH : Matrix (Fin wWid) (Fin 2) ℝ := wEmb * wH2
def wWout : Matrix (Fin 3) (Fin wWid) ℝ := wB * wVᵀ
def wTheta : BareMLPParam 1 wWid wWid 3 :=
  ⟨wLift wM0, 0, fun j => if j = 0 then wLift wM1 else wLift wM2, 0, wWout,
    fun c => if c = 0 then 250 else 0⟩
def wFeat2 : Fin 4 → Fin 2 → ℝ | 0 => ![2, 0] | 1 => ![0, 2] | 2 => ![-4, 2] | 3 => ![-2, 0]
def wFeat : Fin 4 → Fin wWid → ℝ := fun x => wEmb *ᵥ wFeat2 x
def wCell : Fin 4 → Fin 2 | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1
def wPi : Fin 4 → ℝ := fun _ => 1 / 4
def wHbar2 : Fin 2 → Fin 2 → ℝ | 0 => ![7 / 16, 1 / 2] | 1 => ![1 / 16, 1 / 8]
def wHbar : Fin 2 → Fin wWid → ℝ := fun a => wEmb *ᵥ wHbar2 a
def wK : Fin 2 → Fin 2 → ℝ := fun _ _ => 1
def wMuIg : Fin 2 → Fin wWid → ℝ := fun a => wEmb *ᵥ (fun j => if j = a then 1 else 0)

private lemma wLift_step (M : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) :
    (fun i : Fin wWid => unboundedPiecewiseRampOrder3Witness.σ ((wLift M *ᵥ (wEmb *ᵥ u)) i)) =
      wEmb *ᵥ (fun j => unitRamp ((M *ᵥ u) j)) := by
  rw [Matrix.mulVec_mulVec, wLift_mul_wEmb, ← Matrix.mulVec_mulVec]; ext i; rw [wEmb_apply, wEmb_apply]
  by_cases hi : i.val < 2 <;> simp [hi, unboundedPiecewiseRampOrder3Witness, unitRamp]

private lemma wHidden_val (x : Fin 4) :
    stageHiddenEval (m := fun _ => wWid) unboundedPiecewiseRampOrder3Witness
      (bareMLPLayA wTheta) (bareMLPLayB wTheta)
      (wFeat x) 3 = wEmb *ᵥ (match x with
        | 0 => ![3 / 8, 3 / 8] | 1 => ![1 / 2, 5 / 8] | 2 => ![1 / 8, 1 / 4] | 3 => ![0, 0]) := by
  have hB : ∀ ℓ, bareMLPLayB wTheta ℓ = 0 := fun ℓ => by
    unfold bareMLPLayB wTheta
    split_ifs <;> rfl
  change (fun i => unboundedPiecewiseRampOrder3Witness.σ ((bareMLPLayA wTheta 2 *ᵥ
    (fun i' => unboundedPiecewiseRampOrder3Witness.σ ((bareMLPLayA wTheta 1 *ᵥ
      (fun i'' => unboundedPiecewiseRampOrder3Witness.σ ((bareMLPLayA wTheta 0 *ᵥ wFeat x) i'' +
        bareMLPLayB wTheta 0 i''))) i' + bareMLPLayB wTheta 1 i'))) i +
    bareMLPLayB wTheta 2 i)) = _
  rw [show bareMLPLayA wTheta 0 = wLift wM0 from rfl,
    show bareMLPLayA wTheta 1 = wLift wM1 by unfold bareMLPLayA wTheta; simp,
    show bareMLPLayA wTheta 2 = wLift wM2 by unfold bareMLPLayA wTheta; simp, hB 0, hB 1, hB 2]
  simp only [Pi.zero_apply, add_zero, wFeat]
  rw [wLift_step wM0, wLift_step wM1, wLift_step wM2]
  congr 1
  fin_cases x <;> (ext j; fin_cases j <;> (
    simp [wM0, wM1, wM2, wFeat2, unitRamp, Matrix.mulVec, dotProduct, Fin.sum_univ_two];
    try norm_num))

private lemma gram_emb (A : Matrix (Fin 2) (Fin 2) ℝ) : gram (wEmb * A) = gram A := by
  unfold gram
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc wEmbᵀ wEmb A,
    wEmb_transpose_mul, Matrix.one_mul]

private lemma pair_emb (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    pairing (wEmb * A) (wEmb * B) = pairing A B := by
  unfold pairing
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc wEmbᵀ wEmb B,
    wEmb_transpose_mul, Matrix.one_mul]

private lemma frob_emb (A : Matrix (Fin 2) (Fin 2) ℝ) : frobSq (wEmb * A) = frobSq A := by
  have ht : ∀ {p : ℕ} (X : Matrix (Fin p) (Fin 2) ℝ), (gram X).trace = frobSq X := fun X => by
    unfold gram frobSq Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (sq _).symm
  rw [← ht (wEmb * A), ← ht A, gram_emb]

/-- Concrete non-vacuous multi-layer (`k = 1`, `L = 3` distinct non-identity hidden layers),
multi-width (`m = wWid ≥ 2`), multi-class (`r_task = 2, C = 3`) nonlinear witness instantiating
`master_ratchet_enclosure_composition` with `unitRamp`, surfacing all four stages (Stages 0--3)
with unseen test risk ceiling `R_cone = 1 / 15 < 1 / 10`. -/
theorem master_nonlinear_multiwidth_witness :
    let W0 := unboundedPiecewiseRampOrder3Witness
    let h_L := fun x => stageHiddenEval (m := fun _ => wWid) W0
      (bareMLPLayA wTheta) (bareMLPLayB wTheta) (wFeat x) 3
    let f_st := fun x => bareMLPLogit W0.σ wTheta (wFeat x)
    let μ_cell := empMeasure (wCell ∘ id)
    let R_cone := (8 / ((1 : ℝ) * (1 - 1 / 2) ^ 2 * (3 / 20))) *
        ((4 + 6 * (1 : ℝ) / 1) * (kernelSelfDirichlet wK μ_cell wHbar / frobSq wH)) +
      (2 / ((1 / 2 : ℝ) ^ 2 * (3 / 20))) * (((9 / 10 : ℝ) / (9 / 5)) ^ 3 * ((1 / 16 : ℝ) / 100))
    (0 < W0.κ_wave / ((2 : ℝ) ^ W0.k_star * W0.h) ∧
      W0.κ_wave ≤ |jetK W0.σ W0.h W0.k_star (-1 / 2 : ℝ)| ∧
      (∀ α β : ℝ, W0.σ ≠ affineAct α β) ∧
      (∀ z : ℝ, W0.Z_tail ≤ |z| → |jetK W0.σ W0.h W0.k_star z| ≤ W0.φ_tail |z|) ∧
      wTheta.W₁ ≠ 1 ∧ wTheta.W_hid 0 ≠ 1 ∧ wTheta.W_hid 1 ≠ 1 ∧ wTheta.W_hid 0 ≠ wTheta.W_hid 1 ∧
      W0.σ (-1) = 0 ∧ W0.σ (-1) ≠ -1) ∧
    (1 / 2 ≤ unifProb (fun ω : BareRandomEnsemble 1 wWid wWid 2 =>
        multihopMultiClassGoodEvent wMuIg 1 1 1 1 (1 / 10) ω) ∧
      1 / 2 ≤ (prodWeightExpectation (N := 4) wPi (fun _ => by dsimp [wPi]; norm_num)
        (by rw [Fin.sum_univ_four]; dsimp [wPi]; norm_num)).prob
        (fun ω => empAvg (fun i ω' => vecNormSq (wFeat (ω' i))) ω ≤ 16) ∧
      (prodWeightExpectation (N := 4) wPi (fun _ => by dsimp [wPi]; norm_num)
        (by rw [Fin.sum_univ_four]; dsimp [wPi]; norm_num)).prob
        (fun ω => (24 : ℝ) ≤ vecNorm (stagePreactEval (m := fun _ => wWid) W0
          (bareMLPLayA wTheta) (bareMLPLayB wTheta) (wFeat (ω ⟨0, by decide⟩)) 2)) ≤ 1 / 2) ∧
    (0 < (gram wV).det ∧ 0 < (gram wH).det ∧ 0 < frobSq wTheta.W_out ∧ frobSq wH = 2400 ∧
      (∀ x, f_st x = wTheta.W_out *ᵥ h_L x + wTheta.b_out)) ∧
    (R_cone = 1 / 15 ∧ R_cone < 1 / 10 ∧
      ∑ x, wPi x * marginErrInd (f_st x) 0 1 ≤ 1 / 15 ∧
      ∑ ω' : Fin 4 → Fin 4, prodWeight wPi ω' *
        (∑ x', empMeasure ω' x' * marginErrInd (f_st x') 0 1) ≤ 1 / 15) := by
  intro W0 h_L f_st μ_cell R_cone
  have hπ_nn : ∀ x : Fin 4, 0 ≤ wPi x := fun _ => by dsimp [wPi]; norm_num
  have hπ_sum : ∑ x : Fin 4, wPi x = 1 := by rw [Fin.sum_univ_four]; dsimp [wPi]; norm_num
  have hcard : ∀ a : Fin 2, (Finset.univ.filter (fun x : Fin 4 => wCell x = a)).card = 2 := fun a => by
    fin_cases a <;> decide
  have hπc : ∀ a : Fin 2, pushCellDist wCell wPi a = 1 / 2 := fun a => by
    unfold pushCellDist; simp only [wPi, Finset.sum_const, nsmul_eq_mul, hcard a]; norm_num
  have hμc : ∀ a : Fin 2, μ_cell a = 1 / 2 := fun a => by
    change empMeasure (wCell ∘ id) a = 1 / 2; unfold empMeasure
    simp only [Function.comp_def, id_eq, hcard a]; norm_num
  have hμ2 : ∑ x, wPi x * vecNormSq (wFeat x) = 8 := by
    simp_rw [wFeat, wEmb_mulVec_normSq]; rw [Fin.sum_univ_four]
    simp [wPi, vecNormSq, Fin.sum_univ_two, wFeat2]; norm_num
  have hvar : ∑ x, wPi x * (vecNormSq (wFeat x) - ∑ x', wPi x' * vecNormSq (wFeat x')) ^ 2 ≤ 48 := by
    rw [hμ2]; simp_rw [wFeat, wEmb_mulVec_normSq]; rw [Fin.sum_univ_four]
    simp [wPi, vecNormSq, Fin.sum_univ_two, wFeat2]; norm_num
  have hΛ : ∀ ℓ, ℓ ≤ 2 → ∀ u, vecNorm (bareMLPLayA wTheta ℓ *ᵥ u) ≤ 1 * vecNorm u := by
    intro ℓ hℓ u
    interval_cases ℓ
    · rw [show bareMLPLayA wTheta 0 = wLift wM0 from rfl]
      exact wLift_opNorm_le_one wM0 (fun v => by
        simp [vecNormSq, Fin.sum_univ_two, wM0, Matrix.mulVec, dotProduct]
        nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0), sq_nonneg (v 1)]) u
    · rw [show bareMLPLayA wTheta 1 = wLift wM1 by unfold bareMLPLayA wTheta; simp]
      exact wLift_opNorm_le_one wM1 (fun v => by
        simp [vecNormSq, Fin.sum_univ_two, wM1, Matrix.mulVec, dotProduct]
        nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0), sq_nonneg (v 1)]) u
    · rw [show bareMLPLayA wTheta 2 = wLift wM2 by unfold bareMLPLayA wTheta; simp]
      exact wLift_opNorm_le_one wM2 (fun v => by
        simp [vecNormSq, Fin.sum_univ_two, wM2, Matrix.mulVec, dotProduct]
        nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0), sq_nonneg (v 1)]) u
  have hb : ∀ ℓ, ℓ ≤ 2 → vecNormSq (bareMLPLayB wTheta ℓ) ≤ (0 : ℝ) ^ 2 := fun ℓ _ => by
    rw [show bareMLPLayB wTheta ℓ = 0 by unfold bareMLPLayB wTheta; split_ifs <;> rfl]
    simp [vecNormSq]
  have hV_lo : ∀ u : Fin 2 → ℝ, 1 * (u ⬝ᵥ u) ≤ quadForm (gram wV) u := fun u => by
    rw [wV, gram_emb, quadForm_gram_eq_sum_sq, Fin.sum_univ_two]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, wV2]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hV_hi : ∀ u : Fin 2 → ℝ, quadForm (gram wV) u ≤ 4 * (u ⬝ᵥ u) := fun u => by
    rw [wV, gram_emb, quadForm_gram_eq_sum_sq, Fin.sum_univ_two]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, wV2]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hH_lo : ∀ u : Fin 2 → ℝ, 200 * (u ⬝ᵥ u) ≤ quadForm (gram wH) u := fun u => by
    rw [wH, gram_emb, quadForm_gram_eq_sum_sq, Fin.sum_univ_two]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, wH2]; nlinarith [sq_nonneg (u 0 + 2 * u 1), sq_nonneg (u 1)]
  have hH_hi : ∀ u : Fin 2 → ℝ, quadForm (gram wH) u ≤ 2400 * (u ⬝ᵥ u) := fun u => by
    rw [wH, gram_emb, quadForm_gram_eq_sum_sq, Fin.sum_univ_two]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, wH2]; nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 0)]
  have hfH : frobSq wH = 2400 := by rw [wH, frob_emb]; simp [frobSq, Fin.sum_univ_two, wH2]; norm_num
  have hfB : frobSq wB = 10 := by simp [frobSq, Fin.sum_univ_three, Fin.sum_univ_two, wB]; norm_num
  have hdV : (gram wV).det = 4 := by
    rw [wV, gram_emb, Matrix.det_fin_two]; simp [gram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, wV2]
    norm_num
  have hdH : (gram wH).det = 640000 := by
    rw [wH, gram_emb, Matrix.det_fin_two]; simp [gram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, wH2]
    norm_num
  have hdVH : (pairing wV wH).det = 1600 := by
    rw [wV, wH, pair_emb, Matrix.det_fin_two]
    simp [pairing, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, wV2, wH2]; norm_num
  have hBc : ∀ u : Fin 2 → ℝ, (3 / 10 : ℝ) * frobSq wB * (u ⬝ᵥ u) ≤ quadForm (gram wB) u := fun u => by
    rw [hfB, quadForm_gram_eq_sum_sq, Fin.sum_univ_three]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, wB]; nlinarith [sq_nonneg (u 0 + u 1)]
  have hmrg : (2 : ℝ) * frobSq (wTheta.W_out * wH) ≤ (248 - 1 : ℝ) ^ 2 := by
    rw [show wTheta.W_out * wH = wB * pairing wV2 wH2 by
      change (wB * wVᵀ) * wH = _; rw [Matrix.mul_assoc]; change wB * pairing wV wH = _; rw [wV, wH, pair_emb]]
    simp [frobSq, pairing, wB, wV2, wH2, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Fin.sum_univ_two]; norm_num
  have hfb : ∀ a c, (wTheta.W_out *ᵥ wHbar a) c + wTheta.b_out c =
      (wB *ᵥ (wV2ᵀ *ᵥ wHbar2 a) + wTheta.b_out) c := fun a c => congrFun (by
    change (wB * (wEmb * wV2)ᵀ) *ᵥ (wEmb *ᵥ wHbar2 a) + wTheta.b_out = _
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mulVec_mulVec,
      Matrix.mul_assoc (wB * wV2ᵀ) wEmbᵀ wEmb, wEmb_transpose_mul, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]) c
  have hPoinc :
      let f_bar : Fin 2 → Fin 3 → ℝ := fun a c => (wTheta.W_out *ᵥ wHbar a) c + wTheta.b_out c
      let fm : Fin 3 → ℝ := fun c => ∑ a : Fin 2, pushCellDist wCell wPi a * f_bar a c
      (1 : ℝ) * (∑ a, pushCellDist wCell wPi a * vecSq (fun c => f_bar a c - fm c)) ≤
        kernelSelfDirichlet wK (pushCellDist wCell wPi) f_bar := by
    intro f_bar fm
    have hfm : ∀ c, fm c = (1 / 2 : ℝ) * (f_bar 0 c + f_bar 1 c) := fun c => by
      dsimp only [fm]; rw [Fin.sum_univ_two, hπc 0, hπc 1]; ring
    simp only [kernelSelfDirichlet, kernelCrossDirichlet, vecSq, Fin.sum_univ_two,
      Fin.sum_univ_three, hπc 0, hπc 1, hfm, wK]
    exact le_of_eq (by ring)
  have hMarg :
      let f_bar : Fin 2 → Fin 3 → ℝ := fun a c => (wTheta.W_out *ᵥ wHbar a) c + wTheta.b_out c
      HasClassMargin (fun c => ∑ a : Fin 2, μ_cell a * f_bar a c) 0 248 := by
    intro f_bar c hc
    rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
    · exact absurd rfl hc
    all_goals
      dsimp only
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hμc 0, hμc 1]
      dsimp only [f_bar]
      simp_rw [hfb]
      simp only [wB, wV2, wHbar2, wTheta, Pi.add_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hcf : ∑ x, wPi x * vecNormSq (h_L x - wHbar (wCell x)) ≤
      rationalLyapunovCone (9 / 10) (1 / 2) (1 / 5)
        ((1 / 20) * (9 / 10) ^ 3) ((1 / 40) * (9 / 10) ^ 3) := by
    let wTarget : Fin 4 → Fin 2 → ℝ
      | 0 => ![3 / 8, 3 / 8] | 1 => ![1 / 2, 5 / 8] | 2 => ![1 / 8, 1 / 4] | 3 => ![0, 0]
    have hs : ∀ x : Fin 4,
        vecNormSq (h_L x - wHbar (wCell x)) = vecNormSq (wTarget x - wHbar2 (wCell x)) := fun x => by
      dsimp only [h_L]
      rw [wHidden_val x, wHbar, ← Matrix.mulVec_sub, wEmb_mulVec_normSq]
    simp_rw [hs]; rw [Fin.sum_univ_four]
    simp [wPi, wCell, wHbar2, wTarget, vecNormSq, Fin.sum_univ_two, rationalLyapunovCone]; norm_num
  obtain ⟨hS0, hS1, hS2, hS3⟩ := master_ratchet_enclosure_composition
    (X_dom := Fin 4) (A_cell := Fin 2) (k := 1) (m := wWid) (r_task := 2) (N := 4) (N' := 4)
    le_rfl wWid_ge_two (by decide) (by decide) (by decide)
    W0 (Set.mem_singleton (-1 / 2 : ℝ))
    wMuIg (R_mu := 1) (σ_1 := 1) (σ_hid := 1) (σ_out := 1) (ρ_out := 1 / 10) (δ_ig := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a => by rw [wMuIg, wEmb_mulVec_normSq]; fin_cases a <;> simp [vecNormSq])
    (le_max_right _ _) wCell wPi hπ_nn hπ_sum (fun a => by rw [hπc a]; norm_num) id wFeat wTheta
    (R_X_pi := 3) (R_tail := 24) (Λ_mom := fun _ => 1) (B_b_mom := fun _ => 0)
    (by norm_num) hΛ hb (by rw [hμ2]; norm_num) (V_4 := 48) (δ_disp := 1 / 2)
    (by norm_num) (by rw [hμ2]; norm_num) (by norm_num) (by norm_num) (by rw [hμ2]; norm_num) hvar
    (a_c := 4 / 5) (b_c := 1 / 5) (c_eff := 1 / 2) (η_c := 1 / 5) (lam_coh := 9 / 5)
    (δ_par := fun ℓ => (1 / 20 : ℝ) * (9 / 10 : ℝ) ^ ℓ)
    (δ_perp := fun ℓ => (1 / 40 : ℝ) * (9 / 10 : ℝ) ^ ℓ)
    (z_cone := fun ℓ => (100 : ℝ) * (9 / 5 : ℝ) ^ ℓ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun ℓ _ => by rw [pow_succ]; linarith) (fun ℓ _ => by rw [pow_succ]; linarith)
    (fun ℓ _ => by rw [pow_succ]; linarith) (by norm_num)
    wB wV wH rfl (by rw [hfB]; norm_num)
    (ρ_align_VH := 1) (κ_V := 4) (κ_H := 12) (μ_V := 1) (Λ_V := 4)
    (μ_H := 200) (Λ_H := 2400) (c_B := 3 / 10) (c_marg := 2) (θ_margin := 1 / 2)
    (γ_tr := 248) (γ_test := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hV_lo hV_hi (by norm_num) (by norm_num) hH_lo hH_hi
    (by rw [hdVH, hdV, hdH]; norm_num) hBc hmrg wHbar hcf (by rw [hfH]; norm_num) wK 0
    (κ_pop := 1) (K_max := 1) (lam_valley := 1)
    (fun _ _ => by dsimp [wK]; norm_num) (by norm_num) (fun _ _ => by dsimp [wK]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun a => by
      rw [hπc a]
      change _ ≤ μ_cell a ∧ μ_cell a ≤ _
      rw [hμc a]
      constructor <;> norm_num)
    (fun _ => by rw [Fin.sum_univ_two, hπc 0, hπc 1]; simp [wK]; norm_num) hPoinc hMarg
  obtain ⟨_, _, hS0_pos, hS0_sec, hS0_na, hS0_tail⟩ := hS0
  obtain ⟨hProb, _, hDisp, hTail⟩ := hS1
  obtain ⟨hdVp, hdHp, _, _, _, _, hWp, _, _, _⟩ := hS2
  obtain ⟨hf_eq, _, _, _, hpop, htest⟩ := hS3
  have hDir : kernelSelfDirichlet wK μ_cell wHbar = 9 / 128 := by
    have hd : vecSq (fun c => wHbar 0 c - wHbar 1 c) = 9 / 32 := by
      change vecNormSq (wHbar 0 - wHbar 1) = 9 / 32
      rw [wHbar, wHbar, ← Matrix.mulVec_sub, wEmb_mulVec_normSq]; simp [vecNormSq, Fin.sum_univ_two, wHbar2]; norm_num
    simp only [kernelSelfDirichlet, kernelCrossDirichlet, Fin.sum_univ_two, hμc 0, hμc 1, wK]
    rw [show vecSq (fun c => wHbar 0 c - wHbar 0 c) = 0 by simp [vecSq],
      show vecSq (fun c => wHbar 1 c - wHbar 1 c) = 0 by simp [vecSq],
      show vecSq (fun c => wHbar 1 c - wHbar 0 c) = vecSq (fun c => wHbar 0 c - wHbar 1 c) by
        unfold vecSq; exact Finset.sum_congr rfl fun _ _ => by ring, hd]
    norm_num
  have hR : R_cone = 1 / 15 := by dsimp only [R_cone]; rw [hDir, hfH]; norm_num
  have hne : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2),
      i ≠ j → M i j ≠ 0 → wLift M ≠ 1 := fun M i j hij hn he => by
    have ht := congrFun (congrFun he (wIdx i)) (wIdx j)
    have h10 : (1 : Matrix (Fin wWid) (Fin wWid) ℝ) (wIdx i) (wIdx j) = 0 :=
      Matrix.one_apply_ne fun h => hij (Fin.ext (Fin.mk.inj h))
    rw [wLift_entry_wIdx, h10] at ht
    exact hn ht
  have hhid : wTheta.W_hid 0 ≠ wTheta.W_hid 1 := fun he => by
    have ht := congrFun (congrFun he (wIdx 0)) (wIdx 1)
    change wLift wM1 (wIdx 0) (wIdx 1) = wLift wM2 (wIdx 0) (wIdx 1) at ht
    rw [wLift_entry_wIdx wM1 0 1, wLift_entry_wIdx wM2 0 1] at ht; simp [wM1, wM2] at ht
  have hT2 : (prodWeightExpectation (N := 4) wPi hπ_nn hπ_sum).prob
      (fun ω => (24 : ℝ) ≤ vecNorm (stagePreactEval (m := fun _ => wWid) W0
        (bareMLPLayA wTheta) (bareMLPLayB wTheta) (wFeat (ω ⟨0, by decide⟩)) 2)) ≤ 1 / 2 :=
    (hTail 2 le_rfl).trans_eq (by
      simp [closedPreactMomentBound, W0, unboundedPiecewiseRampOrder3Witness, unitRamp]; norm_num)
  have hD16 : (1 / 2 : ℝ) ≤ (prodWeightExpectation (N := 4) wPi hπ_nn hπ_sum).prob
      (fun ω => empAvg (fun i ω' => vecNormSq (wFeat (ω' i))) ω ≤ 16) := by
    rw [hμ2] at hDisp; norm_num at hDisp; exact hDisp
  have hr0 : W0.σ (-1) = 0 := by simp [W0, unboundedPiecewiseRampOrder3Witness, unitRamp]
  have hR_raw :
      8 / (1 * (1 - 1 / 2) ^ 2 * (2 * (3 / 10) * 1 / min 4 12)) *
          ((4 + 6 * 1 / 1) *
            (kernelSelfDirichlet wK (empMeasure (wCell ∘ id)) wHbar / frobSq wH)) +
        2 / ((1 / 2) ^ 2 * (2 * (3 / 10) * 1 / min 4 12)) *
          ((9 / 10 / (9 / 5)) ^ (1 + 2) *
            ((fun ℓ => rationalLyapunovCone (9 / 10) (1 / 2) (1 / 5)
              (1 / 20 * (9 / 10) ^ ℓ) (1 / 40 * (9 / 10) ^ ℓ)) 0 /
              (100 * (9 / 5) ^ 0))) = R_cone := by
    dsimp only [R_cone, μ_cell, rationalLyapunovCone]
    norm_num
  exact ⟨⟨hS0_pos, hS0_sec, hS0_na, hS0_tail,
      hne wM0 0 1 (by decide) (by simp [wM0]), hne wM1 1 0 (by decide) (by simp [wM1]),
      hne wM2 0 1 (by decide) (by simp [wM2]), hhid, hr0, by rw [hr0]; norm_num⟩,
    ⟨by linarith [hProb], hD16, hT2⟩, ⟨hdVp, hdHp, hWp, hfH, hf_eq⟩,
    ⟨hR, by rw [hR]; norm_num, hpop.trans_eq (hR_raw.trans hR), htest.trans_eq (hR_raw.trans hR)⟩⟩

end
end Paper.Chapters.Ch16_RatchetEnclosure.MasterCompositionWitness
