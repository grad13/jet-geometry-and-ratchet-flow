module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.PillarNecessity.BinaryXORTreeCore
public import Paper.Chapters.Ch16b_DimensionalCollapse.CurseReturnConverse
public import Paper.Chapters.Ch16b_DimensionalCollapse.SpectralSearchCollapse
public import Paper.Chapters.Ch15_SpacetimeRatchetClosure.MultimodalPowerFolding
public import Paper.Chapters.Ch15_SpacetimeRatchetClosure.UnfrozenEulerRatchetClosure
import Mathlib.Tactic

/-!
# `Paper.Chapters.Ch16b_DimensionalCollapse.BinaryXORTreeBoundary`

Boundary separation theorems inside Ch. 16b:
1. **`binary_xor_tree_linear_tables_yet_full_parity_impossibility`**: complete depth-`L` binary
   2-bit XOR tree (`d = 2 ^ L`) has linear local tables `4 * (d - 1)` and sequential chain
   count `2 + 4 * (d - 1) = 4 * d - 2` (both strictly below `2 ^ d` for `L ≥ 2`), yet equals
   global `d`-bit parity `subsetParity Finset.univ`, giving `hypercubeDLap = 1` (violating
   Theorem 9.4(2) coarse-shell containment), `X_val = 0` (`L ≥ 1`), `ΔΣ_val = 0` (`L ≥ 2`),
   and the `Nat.choose (2 ^ L) (2 ^ r)` adaptive search barrier for embedded `k = 2 ^ r` subtrees.
2. **`staircase_exposed_dag_two_stage_discharge`** & **`staircase_exposed_dag_vs_xor_tree_dichotomy`**:
   composes Era-1 coarse-shell self-quenching (`coarse_quench_to_fine_power_folding_handoff`),
   Era-2 2-jet Rademacher power amplification & rank-1 Gram floor
   (`rademacher_power_amplification_folds_exp_valleys`), and unfrozen Phase-II Ratchet arrival
   (`decoupled_stencil_phase1b_unfrozen_ratchet_closure`), paired against Theorem 1.
-/

namespace Paper.Chapters.Ch16b_DimensionalCollapse.BinaryXORTreeBoundary

open Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet (OrderKJetMotherWavelet symSecant)
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (gram RelLower pairing)
open Paper.Library.HarmonicLaplacian.DataAndPackets.HighDimPacketDefs (sgnBool boolParity)
open Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet (unitRamp)
open Paper.Library.CoherentFitting.SpacetimeClosure.TwoPhaseJetRatchetClosure
  (InBilateralLoewnerCone grassmannAlign outlierPairing bulkNeurons ratchetDropSum)
open Paper.Library.CoherentFitting.PillarNecessity.BinaryXORTreeCore
open Paper.Chapters.Ch16b_DimensionalCollapse.SpectralSearchCollapse
  (subsetParity subsetParity_univ subsetParity_sq subsetParity_orthonormal
   walshOracle hitProb estProb k_parity_adaptive_search_collapse)
open Paper.Chapters.Ch16b_DimensionalCollapse.CurseReturnConverse
  (hammingLapSym hypercubeDLap parityClassCentroid hypercubeValleyContrast
   hypercube_hamming_laplacian_dLap_subsetParity hypercube_valley_contrast_dichotomy)
open Paper.Chapters.Ch15_SpacetimeRatchetClosure.MultimodalPowerFolding
  (hypercubePocket secantGradStep foldedHypercubeNet
   rademacher_power_amplification_folds_exp_valleys coarse_quench_to_fine_power_folding_handoff)
open Paper.Chapters.Ch15_SpacetimeRatchetClosure.UnfrozenEulerRatchetClosure
  (decoupled_stencil_phase1b_unfrozen_ratchet_closure)
open scoped BigOperators Matrix Classical

export Paper.Library.CoherentFitting.PillarNecessity.BinaryXORTreeCore
  (sgnXorBit sgnXorBit_eq_neg_sgnBool sgnXorBit_xor xorBinaryTree
   xorBinaryTree_linear_table_sum xorBinaryTree_table_sum_lt_flat
   xorBinaryTree_chain_table_sum sgnXorBit_xorBinaryTree era1_coarse_shell_self_quenching)

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Parity Equivalence, Second-Order Contrast & Theorem 1 -/

/-- Exact equality between `xorBinaryTree` (in `{0, 1} ↦ {+1, -1}` encoding) and global
`subsetParity Finset.univ` (`boolParity`) for every `L ≥ 1`, and negation under `sgnBool`. -/
lemma xorBinaryTree_eq_subsetParity {L : ℕ} (hL : 1 ≤ L) (x : Fin (2 ^ L) → Bool) :
    sgnXorBit (xorBinaryTree L x) = subsetParity Finset.univ x ∧
    sgnXorBit (xorBinaryTree L x) = boolParity x ∧
    sgnBool (xorBinaryTree L x) = -subsetParity Finset.univ x := by
  have heven : Even (2 ^ L) := by
    rw [show L = (L - 1) + 1 by omega, pow_succ']
    exact even_two_mul (2 ^ (L - 1))
  have h1 : sgnXorBit (xorBinaryTree L x) = subsetParity Finset.univ x := by
    rw [sgnXorBit_xorBinaryTree]
    simp_rw [sgnXorBit_eq_neg_sgnBool]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, heven.neg_one_pow, one_mul]; rfl
  exact ⟨h1, by rw [h1, subsetParity_univ], by rw [← h1, sgnXorBit_eq_neg_sgnBool, neg_neg]⟩

/-- An embedded depth-`r` (`r ≥ 1`) XOR subtree on `k = 2 ^ r` distinct coordinates `ι`
equals the exact `k`-subset Walsh parity `subsetParity (Finset.univ.image ι)`. -/
lemma embedded_xor_subtree_eq_subsetParity {d r : ℕ} (hr : 1 ≤ r)
    (ι : Fin (2 ^ r) ↪ Fin d) (x : Fin d → Bool) :
    sgnXorBit (xorBinaryTree r (x ∘ ι)) = subsetParity (Finset.univ.image ι) x ∧
    (Finset.univ.image ι).card = 2 ^ r := by
  refine ⟨?_, by rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]⟩
  rw [(xorBinaryTree_eq_subsetParity hr (x ∘ ι)).1]
  unfold subsetParity
  rw [Finset.prod_image fun a _ b _ hab => ι.injective hab]; rfl

/-- Class-conditional second moment `𝔼_{Unif}[x_p x_q | y_S = sign]` on `{±1}^d`. -/
def parityClassSecondMoment {d : ℕ} (S : Finset (Fin d)) (sign : ℝ) (p q : Fin d) : ℝ :=
  ((2 : ℝ) ^ (d - 1))⁻¹ *
    ∑ x ∈ Finset.univ.filter (fun x : Fin d → Bool => subsetParity S x = sign),
      sgnBool (x p) * sgnBool (x q)

/-- Exact second-order contrast collapse: for `3 ≤ S.card`, both class-conditional second
moments equal `δ_{p, q}` and `ΔΣ_val(p, q) = 0` for all `p, q : Fin d`. -/
theorem parity_second_order_contrast_zero {d : ℕ} {S : Finset (Fin d)} (hS : 3 ≤ S.card)
    (p q : Fin d) :
    parityClassSecondMoment S 1 p q = (if p = q then 1 else 0) ∧
    parityClassSecondMoment S (-1) p q = (if p = q then 1 else 0) ∧
    parityClassSecondMoment S 1 p q = parityClassSecondMoment S (-1) p q ∧
    (parityClassSecondMoment S 1 p q - parityClassCentroid S 1 p * parityClassCentroid S 1 q) -
      (parityClassSecondMoment S (-1) p q - parityClassCentroid S (-1) p * parityClassCentroid S (-1) q) = 0 := by
  have hd_pos : 1 ≤ d := by
    obtain ⟨a, _⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact Nat.succ_le_of_lt (Fin.pos a)
  have h2pow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  have hvals : ∀ x : Fin d → Bool, subsetParity S x = 1 ∨ subsetParity S x = -1 :=
    fun x => sq_eq_one_iff.mp (subsetParity_sq S x)
  let T : Finset (Fin d) := if p = q then ∅ else {p, q}
  have hprod_eq : ∀ x : Fin d → Bool, sgnBool (x p) * sgnBool (x q) = subsetParity T x := fun x => by
    dsimp [T]; by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, subsetParity, Finset.prod_empty]
      cases x p <;> norm_num [sgnBool]
    · simp only [hpq, ↓reduceIte, subsetParity]; rw [Finset.prod_pair hpq]
  have hT_ne_S : S ≠ T := fun heq => by
    have hcard_le : T.card ≤ 2 := by
      dsimp [T]; split_ifs with hpq; · simp
      · exact Finset.card_le_two
    have : S.card ≤ 2 := heq ▸ hcard_le; omega
  have hcross : ∑ x : Fin d → Bool, subsetParity S x * (sgnBool (x p) * sgnBool (x q)) = 0 := by
    simp_rw [hprod_eq]; have horth := subsetParity_orthonormal S T
    simp only [hT_ne_S, ↓reduceIte] at horth
    exact (mul_eq_zero.mp horth).resolve_left (inv_ne_zero (pow_ne_zero d (by norm_num)))
  have hbase : ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, sgnBool (x p) * sgnBool (x q) =
      if p = q then 1 else 0 := by
    simp_rw [hprod_eq]
    rw [show ∑ x : Fin d → Bool, subsetParity T x =
        ∑ x : Fin d → Bool, subsetParity ∅ x * subsetParity T x from
      Finset.sum_congr rfl fun x _ => by simp [subsetParity], subsetParity_orthonormal ∅ T]
    dsimp [T]; by_cases hpq : p = q
    · simp [hpq]
    · have hne : (∅ : Finset (Fin d)) ≠ {p, q} := (Finset.insert_nonempty p {q}).ne_empty.symm
      simp [hpq, hne]
  have hpos_eq : parityClassSecondMoment S 1 p q = if p = q then 1 else 0 := by
    unfold parityClassSecondMoment; rw [Finset.sum_filter]
    simp_rw [show ∀ x, (if subsetParity S x = 1 then sgnBool (x p) * sgnBool (x q) else 0) =
        (1 / 2 : ℝ) * (sgnBool (x p) * sgnBool (x q) +
          subsetParity S x * (sgnBool (x p) * sgnBool (x q))) from fun x => by
      rcases hvals x with h | h <;> (rw [h]; norm_num; try ring),
      ← Finset.mul_sum, Finset.sum_add_distrib, hcross, add_zero]
    rw [← hbase, h2pow, mul_inv]; ring
  have hneg_eq : parityClassSecondMoment S (-1) p q = if p = q then 1 else 0 := by
    unfold parityClassSecondMoment; rw [Finset.sum_filter]
    simp_rw [show ∀ x, (if subsetParity S x = -1 then sgnBool (x p) * sgnBool (x q) else 0) =
        (1 / 2 : ℝ) * (sgnBool (x p) * sgnBool (x q) -
          subsetParity S x * (sgnBool (x p) * sgnBool (x q))) from fun x => by
      rcases hvals x with h | h <;> (rw [h]; norm_num; try ring),
      ← Finset.mul_sum, Finset.sum_sub_distrib, hcross, sub_zero]
    rw [← hbase, h2pow, mul_inv]; ring
  have hcent := (hypercube_valley_contrast_dichotomy (d := d)).1 S (by omega)
  refine ⟨hpos_eq, hneg_eq, hpos_eq.trans hneg_eq.symm, ?_⟩
  rw [hpos_eq, hneg_eq, hcent.2.1, hcent.2.2.1]; simp

/-- **Theorem 1 (`binary_xor_tree_linear_tables_yet_full_parity_impossibility`)**:
For every depth `L ≥ 1` (`d = 2 ^ L`), `xorBinaryTree L` has linear local tables `4 * (d - 1)`
and chain count `2 + 4 * (d - 1) = 4 * d - 2` (both `< 2 ^ d` for `L ≥ 2`), yet equals global
parity `subsetParity Finset.univ`: `L_sym *ᵥ y = 2 • y`, `hypercubeDLap = 1` (violating
Theorem 9.4(2) coarse-shell containment), `X_val = 0` (`L ≥ 1`), `ΔΣ_val = 0` (`L ≥ 2`),
and embedded `k = 2 ^ r` subtrees trigger the `Nat.choose d k` adaptive query search barrier. -/
theorem binary_xor_tree_linear_tables_yet_full_parity_impossibility {L : ℕ} (hL : 1 ≤ L) :
    let d := 2 ^ L
    let y : (Fin d → Bool) → ℝ := fun x => sgnXorBit (xorBinaryTree L x)
    let y_s : (Fin d → Bool) → ℝ := fun x => sgnBool (xorBinaryTree L x)
    (∑ ℓ ∈ Finset.range L, 2 ^ (L - 1 - ℓ) * 4 = 4 * (d - 1) ∧
      (2 ≤ L → 4 * (d - 1) < 2 ^ d) ∧
      2 + 4 * (d - 1) = 4 * d - 2 ∧
      (2 ≤ L → 4 * d - 2 < 2 ^ d)) ∧
    ((∀ x : Fin d → Bool, y x = subsetParity Finset.univ x ∧ y_s x = -subsetParity Finset.univ x) ∧
      hammingLapSym d *ᵥ y = (2 : ℝ) • y ∧
      hypercubeDLap y = 1 ∧ hypercubeDLap y_s = 1 ∧
      ∀ r₀ : ℕ, r₀ < d → (r₀ : ℝ) / (d : ℝ) < hypercubeDLap y) ∧
    ((hypercubeValleyContrast (Finset.univ : Finset (Fin d)) = 0 ∧
        parityClassCentroid (Finset.univ : Finset (Fin d)) 1 = 0 ∧
        parityClassCentroid (Finset.univ : Finset (Fin d)) (-1) = 0 ∧
        ∀ p : Fin d, ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, y x * sgnBool (x p) = 0) ∧
      (2 ≤ L → ∀ p q : Fin d,
        parityClassSecondMoment (Finset.univ : Finset (Fin d)) 1 p q =
          parityClassSecondMoment (Finset.univ : Finset (Fin d)) (-1) p q ∧
        (parityClassSecondMoment (Finset.univ : Finset (Fin d)) 1 p q -
            parityClassCentroid (Finset.univ : Finset (Fin d)) 1 p *
              parityClassCentroid (Finset.univ : Finset (Fin d)) 1 q) -
          (parityClassSecondMoment (Finset.univ : Finset (Fin d)) (-1) p q -
            parityClassCentroid (Finset.univ : Finset (Fin d)) (-1) p *
              parityClassCentroid (Finset.univ : Finset (Fin d)) (-1) q) = 0)) ∧
    (∀ (r T : ℕ), r ≤ L →
      let k := 2 ^ r
      let ℋ := (Finset.univ : Finset (Fin d)).powersetCard k
      (1 ≤ r → ∀ (ι : Fin k ↪ Fin d) (x : Fin d → Bool),
        sgnXorBit (xorBinaryTree r (x ∘ ι)) = subsetParity (Finset.univ.image ι) x ∧
        (Finset.univ.image ι).card = k) ∧
      ∀ (query : (t : Fin T) → (Fin t → ℝ) → Finset (Fin d))
        (estimate : (Fin T → ℝ) → Finset (Fin d)),
        ((d : ℝ) / (k : ℝ)) ^ k ≤ (Nat.choose d k : ℝ) ∧
        hitProb ℋ query walshOracle ≤ (T : ℝ) / (Nat.choose d k : ℝ) ∧
        ((1 / 2 : ℝ) < hitProb ℋ query walshOracle → ((d : ℝ) / (k : ℝ)) ^ k / 2 < (T : ℝ)) ∧
        estProb ℋ query estimate walshOracle ≤ ((T : ℝ) + 1) / (Nat.choose d k : ℝ) ∧
        ((1 / 2 : ℝ) < estProb ℋ query estimate walshOracle →
          ((d : ℝ) / (k : ℝ)) ^ k / 2 - 1 < (T : ℝ))) := by
  intro d y y_s
  have hd_pos : 0 < d := Nat.pow_pos (by omega)
  have hd_ge2 : 2 ≤ d := calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
  have hy_eq : y = subsetParity Finset.univ := funext fun x => (xorBinaryTree_eq_subsetParity hL x).1
  have hys_eq : y_s = -subsetParity Finset.univ := funext fun x => (xorBinaryTree_eq_subsetParity hL x).2.2
  have hlap := hypercube_hamming_laplacian_dLap_subsetParity hd_pos (Finset.univ : Finset (Fin d))
  have heig : hammingLapSym d *ᵥ y = (2 : ℝ) • y := by
    rw [hy_eq]; have h := hlap.1; rw [Finset.card_univ, Fintype.card_fin] at h
    simpa [mul_div_cancel_right₀ (2 : ℝ) (Nat.cast_pos.mpr hd_pos).ne'] using h
  have hdLap_y : hypercubeDLap y = 1 := by rw [hy_eq]; exact hlap.2.2.2.1
  have hdLap_ys : hypercubeDLap y_s = 1 := by
    rw [hys_eq]; unfold hypercubeDLap
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    exact hlap.2.2.2.1
  have hXval := (hypercube_valley_contrast_dichotomy (d := d)).1 Finset.univ
    (by simpa [Finset.card_univ, Fintype.card_fin] using hd_ge2)
  have hchain := xorBinaryTree_chain_table_sum hL
  refine ⟨⟨xorBinaryTree_linear_table_sum L, fun hL2 => xorBinaryTree_table_sum_lt_flat hL2,
      hchain.2.1, hchain.2.2⟩,
    ⟨fun x => ⟨(xorBinaryTree_eq_subsetParity hL x).1, (xorBinaryTree_eq_subsetParity hL x).2.2⟩,
      heig, hdLap_y, hdLap_ys, fun r₀ hr₀ => by
        rw [hdLap_y, div_lt_one (Nat.cast_pos.mpr hd_pos)]; exact_mod_cast hr₀⟩,
    ⟨⟨hXval.1, hXval.2.1, hXval.2.2.1, fun p => by
        rw [hy_eq]; simpa [hypercubeValleyContrast] using congrFun (congrFun hXval.1 p) 0⟩,
      fun hL2 p q => by
        have hd_ge3 : 3 ≤ (Finset.univ : Finset (Fin d)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          calc 3 ≤ 4 := by norm_num
            _ = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL2
        have h2nd := parity_second_order_contrast_zero hd_ge3 p q
        exact ⟨h2nd.2.2.1, h2nd.2.2.2⟩⟩,
    fun r T hrL => ⟨fun hr1 ι x => embedded_xor_subtree_eq_subsetParity hr1 ι x,
      fun query estimate => k_parity_adaptive_search_collapse
        (Nat.pow_pos (by omega : 0 < 2)) (Nat.pow_le_pow_right (by omega) hrL) query estimate⟩⟩

/-! ## Section 2 — Two-Stage Staircase Exposed-DAG Discharge & Dichotomy -/

/-- **Theorem 2a (`staircase_exposed_dag_two_stage_discharge`)**:
Composes (1) Era-1 Bregman coarse-shell self-quenching (`coarse_quench_to_fine_power_folding_handoff`),
(2) Era-2 2-jet Rademacher power amplification, `(d, 2^P)`-free sample complexity threshold
`4 * C_var * P * (1 + ρ^2 / R_U_sq) ≤ N`, `2^P`-pocket folding margin `μ_fold > 0`, effective
fine handoff `(3 / 4) * q_F * μ_fold ≤ q_eff * (f_fold (hypercubePocket U r₀ ε) - f_fold 0)`,
and rank-1 Gram floor `RelLower 1 (gram ...) (μ_fold ^ 2)`
(`rademacher_power_amplification_folds_exp_valleys`), and (3) unfrozen Phase-II Ratchet arrival
(`decoupled_stencil_phase1b_unfrozen_ratchet_closure`). -/
theorem staircase_exposed_dag_two_stage_discharge
    {C d P : ℕ} (hC : 1 ≤ C) (hP : 1 ≤ P) (hPd : P ≤ d)
    {q_C q_F B_back γ_C : ℝ} (hqF : 0 < q_F) (hB : 0 ≤ B_back)
    (hqC_bd : q_C ≤ ((C : ℝ) - 1) * Real.exp (-γ_C))
    (hγC : Real.log (4 * ((C : ℝ) - 1) * max 1 B_back / q_F) ≤ γ_C)
    (σ : ℝ → ℝ) {h_jet z₂ c₂ η η₂ c_out σ₁ r₀ : ℝ}
    (hc₂ : 0 < c₂) (hη : 0 < η) (hη₂ : 0 < η₂) (hcout : 0 < c_out) (hσ₁ : 0 < σ₁) (hr₀ : 0 < r₀)
    (hsec : ∀ u : ℝ, |u| ≤ h_jet → symSecant σ h_jet (z₂ + u) - symSecant σ h_jet z₂ = c₂ * u)
    (heven_diff : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ h_jet → (c₂ / 2) * (u₂ ^ 2 - u₁ ^ 2) ≤
      ((σ (z₂ + u₂) + σ (z₂ - u₂)) / 2 - σ z₂) - ((σ (z₂ + u₁) + σ (z₂ - u₁)) / 2 - σ z₂))
    (U : Matrix (Fin d) (Fin P) ℝ) (hU : Uᵀ * U = 1) (w₀ : Fin d → ℝ)
    (hw₀_norm : vecNormSq (Uᵀ *ᵥ w₀) = σ₁ ^ 2 * (P : ℝ) / (d : ℝ))
    (hγ_lt : η * c_out * c₂ * r₀ ^ 2 < 4)
    (hstep_rad : 2 * σ₁ * Real.sqrt ((P : ℝ) * r₀ ^ 2) ≤ h_jet)
    (Act : OrderKJetMotherWavelet) {z_2_rat h_back : ℝ} (hz2 : z_2_rat ∈ Act.S_active) (hh_back : 0 < h_back)
    {L_net r r_samp n_out n_in : ℕ} (hr : 1 ≤ r) (m : Fin (L_net + 1) → ℕ) (T₁ T : ℕ) (hT : T₁ ≤ T)
    (J_fwd J_back : Matrix (Fin n_out) (Fin n_in) ℝ) (R : Fin n_out → ℝ)
    {ε_ally σ_min_R : ℝ} (hε_ally : 0 ≤ ε_ally) (hσR : 0 < σ_min_R) (hally_le : ε_ally ≤ σ_min_R)
    (hdiff : ∀ v : Fin n_in → ℝ, vecNorm ((J_fwd - J_back) *ᵥ v) ≤ ε_ally * vecNorm v)
    (hR_low : σ_min_R * vecNorm R ≤ vecNorm (J_backᵀ *ᵥ R))
    (C_mat : ℕ → ∀ k : Fin (L_net + 1), Matrix (Fin (m k)) (Fin r) ℝ)
    (V : ℕ → ∀ l : Fin L_net, Matrix (Fin (m l.succ)) (Fin r) ℝ)
    (z : ℕ → ∀ l : Fin L_net, Fin r_samp → Fin (m l.succ) → ℝ)
    (K4_phase1 E_l2 : ℕ → Fin L_net → ℝ) (loss : ℕ → ℝ)
    {ρ₀ δ_G δ_D θ_out c_step κ_read ε_goal : ℝ} {κ_G κ_D : Fin L_net → ℝ}
    (hρ₀ : 0 < ρ₀) (hδG : 0 < δ_G) (hδD : 0 < δ_D)
    (hθ0 : 0 ≤ θ_out) (hθ1 : θ_out < 1) (hc : 0 < c_step) (hκr : 0 ≤ κ_read) (hε : 0 < ε_goal)
    (hκG : ∀ l, 0 ≤ κ_G l) (hκD : ∀ l, 0 ≤ κ_D l)
    (hIgnite : ∀ l : Fin L_net, InBilateralLoewnerCone (V T₁ l) (C_mat T₁ l.succ) ρ₀ δ_G δ_D)
    (hStepG : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L_net,
      InBilateralLoewnerCone (V t l) (C_mat t l.succ) ρ₀ δ_G δ_D →
      RelLower (gram (C_mat t l.succ)) (gram (C_mat (t + 1) l.succ)) (1 + κ_G l))
    (hStepD : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L_net,
      InBilateralLoewnerCone (V t l) (C_mat t l.succ) ρ₀ δ_G δ_D →
      RelLower (gram (V t l)) (gram (V (t + 1) l)) (1 + κ_D l))
    (hStepAlign : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L_net,
      InBilateralLoewnerCone (V t l) (C_mat t l.succ) ρ₀ δ_G δ_D →
      ρ₀ ≤ grassmannAlign (V (t + 1) l) (C_mat (t + 1) l.succ))
    (hDescent : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t →
      loss (t + 1) ≤ loss t - c_step * (1 + κ_read) ^ (t - T₁) * (1 - Real.exp (-loss t)) ^ 2) :
    let R_U_sq : ℝ := (P : ℝ) * r₀ ^ 2
    let γ : ℝ := (1 / 4) * η * c_out * c₂ * (R_U_sq / (P : ℝ))
    let q_eff : ℝ := q_F - B_back * q_C
    let wPos : ℕ → Fin d → ℝ := Nat.rec w₀ (fun _ w => secantGradStep σ h_jet z₂ η c_out U r₀ w)
    let wNeg : ℕ → Fin d → ℝ := Nat.rec w₀ (fun _ w => secantGradStep σ h_jet z₂ η (-c_out) U r₀ w)
    let g_sig : Fin P → ℝ := ((1 / 4) * c_out * c₂ * (R_U_sq / (P : ℝ))) • (Uᵀ *ᵥ w₀)
    let w_min : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.h)
    let r_act : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.L_σ)
    (((C : ℝ) - 1) * Real.exp (-γ_C) ≤ q_F / 4 ∧ B_back * q_C ≤ q_F / 4 ∧
      (3 / 4 : ℝ) * q_F ≤ q_eff ∧ 0 < γ ∧ γ < 1 ∧
      ∃ T_amp : ℕ, 1 ≤ T_amp ∧ (T_amp : ℝ) ≤ Real.log ((d : ℝ) / (P : ℝ)) / γ + 1 ∧
        Real.sqrt ((d : ℝ) / (P : ℝ)) ≤ (1 + γ) ^ T_amp ∧
        (∀ t ≤ T_amp, Uᵀ *ᵥ wPos t = (1 + γ) ^ t • (Uᵀ *ᵥ w₀) ∧
          Uᵀ *ᵥ wNeg t = (1 - γ) ^ t • (Uᵀ *ᵥ w₀)) ∧
        (∀ (N : ℕ) (ρ C_var : ℝ), 1 ≤ N → 0 ≤ ρ → 0 < C_var →
          4 * C_var * (P : ℝ) * (1 + ρ ^ 2 / R_U_sq) ≤ (N : ℝ) →
          ∀ (V_samp x_samp : Fin N → Fin d → ℝ) (g_noise_U : Fin P → ℝ),
            (∀ i, vecNormSq (Uᵀ *ᵥ V_samp i) ≤ R_U_sq) → (∀ i, vecNormSq (x_samp i) ≤ ρ ^ 2) →
            vecNormSq g_noise_U ≤ C_var * ((1 / 4) * c_out * c₂) ^ 2 *
              (σ₁ ^ 2 * R_U_sq * (R_U_sq + ρ ^ 2)) / ((N : ℝ) * (d : ℝ)) →
            vecNormSq g_noise_U ≤ (1 / 4) * vecNormSq g_sig ∧
            (1 / 2) * vecNormSq g_sig ≤ (g_sig + g_noise_U) ⬝ᵥ g_sig ∧
            (1 / 4) * vecNormSq g_sig ≤ vecNormSq (g_sig + g_noise_U)) ∧
        (let α_pos := (1 + γ) ^ T_amp * (σ₁ / Real.sqrt (d : ℝ))
         let α_neg := (1 - γ) ^ T_amp * (σ₁ / Real.sqrt (d : ℝ))
         let f_fold := foldedHypercubeNet σ U z₂ c_out α_pos α_neg
         let μ_fold := c_out * c₂ * (α_pos ^ 2 - α_neg ^ 2) * R_U_sq
         0 < μ_fold ∧ 0 < (3 / 4 : ℝ) * q_F * μ_fold ∧
           (∀ ε, μ_fold ≤ f_fold (hypercubePocket U r₀ ε) - f_fold 0) ∧
           (∀ ε, (3 / 4 : ℝ) * q_F * μ_fold ≤ q_eff * (f_fold (hypercubePocket U r₀ ε) - f_fold 0)) ∧
           (∀ ε₁ ε₂, f_fold (hypercubePocket U r₀ ε₁) = f_fold (hypercubePocket U r₀ ε₂)) ∧
           (∀ ε, RelLower (1 : Matrix (Fin 1) (Fin 1) ℝ)
             (gram (Matrix.of fun (_ : Fin 1) (_ : Fin 1) =>
               f_fold (hypercubePocket U r₀ ε) - f_fold 0)) (μ_fold ^ 2)))) ∧
    ((∀ z_pt : ℝ, 0 ≤ symSecant Act.σ h_back z_pt ∧ symSecant Act.σ h_back z_pt ≤ Act.L_σ) ∧
      (∀ z_pt : ℝ, h_back < z_pt → symSecant unitRamp h_back z_pt = 1) ∧
      (0 ≤ (1 - ε_ally / σ_min_R) * vecNormSq (J_backᵀ *ᵥ R) ∧
        (1 - ε_ally / σ_min_R) * vecNormSq (J_backᵀ *ᵥ R) ≤ R ⬝ᵥ (J_fwd *ᵥ (J_backᵀ *ᵥ R)) ∧
        (J_fwd = J_back → R ⬝ᵥ (J_fwd *ᵥ (J_backᵀ *ᵥ R)) = vecNormSq (J_backᵀ *ᵥ R))) ∧
      (∀ t, T₁ ≤ t → t ≤ T → ∀ l : Fin L_net, ∀ A B : Matrix (Fin r) (Fin r) ℝ, A.det = 1 → B.det = 1 →
        (pairing (V t l * A) (C_mat t l.succ * B)).det = (pairing (V t l) (C_mat t l.succ)).det) ∧
      (0 < w_min ∧ 0 < r_act ∧ ∃ r_shift ≤ Act.k_star - 2,
        let z_c : ℝ := z_2_rat + ((r_shift : ℝ) + 1) * Act.h
        (∀ t ≤ T₁, ∀ l : Fin L_net, ∑ a : Fin r_samp, ∑ j : Fin (m l.succ), (z t l a j - z_c) ^ 4 ≤ K4_phase1 t l * (m l.succ : ℝ)) →
        (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L_net, ∀ u : Fin r → ℝ,
          ∑ i : Fin r, ((outlierPairing (V t l) (C_mat t l.succ) (bulkNeurons (z t l) z_c r_act)).mulVec u i) ^ 2 ≤
            θ_out ^ 2 * ∑ i : Fin r, ((pairing (V t l) (C_mat t l.succ)).mulVec u i) ^ 2) →
        (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L_net,
          ∑ a : Fin r_samp, ∑ j : Fin (m l.succ), (z t l a j - z_c) ^ 2 ≤ E_l2 t l) →
        (∀ t ≤ T₁, ∀ l : Fin L_net,
          let U₁ := bulkNeurons (z t l) z_c r_act
          ((Finset.univ \ U₁).card : ℝ) ≤ (K4_phase1 t l * (m l.succ : ℝ)) / r_act ^ 4 ∧
            ∀ j ∈ U₁, ∀ a : Fin r_samp, w_min ≤ symSecant Act.σ Act.h (z t l a j)) ∧
        (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L_net,
          let U := bulkNeurons (z t l) z_c r_act
          InBilateralLoewnerCone (V t l) (C_mat t l.succ) ρ₀ δ_G δ_D ∧
            ((Finset.univ \ U).card : ℝ) ≤ E_l2 t l / r_act ^ 2 ∧
            (gram (C_mat t l.succ)).det ≤ (Matrix.trace (gram (C_mat t l.succ)) / (r : ℝ)) ^ r ∧
            (gram (V t l)).det ≤ (Matrix.trace (gram (V t l)) / (r : ℝ)) ^ r ∧
            (1 - θ_out) ^ (2 * r) * ρ₀ * (1 + κ_G l) ^ (r * (t - T₁)) * (1 + κ_D l) ^ (r * (t - T₁)) * δ_G * δ_D ≤
              (pairing (V t l) (C_mat t l.succ) - outlierPairing (V t l) (C_mat t l.succ) U).det ^ 2) ∧
        (loss T₁ - ε_goal ≤ ratchetDropSum (T - T₁) c_step κ_read ε_goal → ∃ t ≤ T, loss t ≤ ε_goal))) := by
  obtain ⟨hce, hback, hqeff, _⟩ :=
    coarse_quench_to_fine_power_folding_handoff hC hP hPd hqF hB hqC_bd hγC
      σ hc₂ hη hη₂ hcout hσ₁ hr₀ hsec heven_diff U hU w₀ hw₀_norm hγ_lt hstep_rad
  obtain ⟨hγp, hγ1, T_amp, hT1, hTu, hTs, htraj, _, _, _, hsamp, hfold, _⟩ :=
    rademacher_power_amplification_folds_exp_valleys hP hPd
      σ hc₂ hη hη₂ hcout hσ₁ hr₀ hsec heven_diff U hU w₀ hw₀_norm hγ_lt hstep_rad
  have hrat := decoupled_stencil_phase1b_unfrozen_ratchet_closure Act hz2 hh_back hr m T₁ T hT
    J_fwd J_back R hε_ally hσR hally_le hdiff hR_low C_mat V z K4_phase1 E_l2 loss
    hρ₀ hδG hδD hθ0 hθ1 hc hκr hε hκG hκD hIgnite hStepG hStepD hStepAlign hDescent
  obtain ⟨hμp, hm, heq, _, hgram⟩ := hfold
  refine ⟨⟨hce, hback, hqeff, hγp, hγ1, T_amp, hT1, hTu, hTs, htraj, ?_,
    ⟨hμp, by positivity, hm, fun ε => mul_le_mul hqeff (hm ε) hμp.le (by linarith), heq, hgram⟩⟩, hrat⟩
  intro N ρ C_var hN hρ hCvar hNt V_samp x_samp g_noise_U hV hx hg
  exact (hsamp N ρ C_var hN hρ hCvar hNt V_samp x_samp g_noise_U hV hx hg).2

/-- **Theorem 2b (`staircase_exposed_dag_vs_xor_tree_dichotomy`)**:
Unified boundary dichotomy pairing the depth-`L_xor` complete binary XOR tree impossibility
(`binary_xor_tree_linear_tables_yet_full_parity_impossibility`) directly against the positive
two-stage staircase exposed-DAG discharge (`staircase_exposed_dag_two_stage_discharge`). -/
theorem staircase_exposed_dag_vs_xor_tree_dichotomy
    {L_xor C d P : ℕ} (hL_xor : 1 ≤ L_xor) (hC : 1 ≤ C) (hP : 1 ≤ P) (hPd : P ≤ d)
    {q_C q_F B_back γ_C : ℝ} (hqF : 0 < q_F) (hB : 0 ≤ B_back)
    (hqC_bd : q_C ≤ ((C : ℝ) - 1) * Real.exp (-γ_C))
    (hγC : Real.log (4 * ((C : ℝ) - 1) * max 1 B_back / q_F) ≤ γ_C)
    (σ : ℝ → ℝ) {h_jet z₂ c₂ η η₂ c_out σ₁ r₀ : ℝ}
    (hc₂ : 0 < c₂) (hη : 0 < η) (hη₂ : 0 < η₂) (hcout : 0 < c_out) (hσ₁ : 0 < σ₁) (hr₀ : 0 < r₀)
    (hsec : ∀ u : ℝ, |u| ≤ h_jet → symSecant σ h_jet (z₂ + u) - symSecant σ h_jet z₂ = c₂ * u)
    (heven_diff : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ h_jet → (c₂ / 2) * (u₂ ^ 2 - u₁ ^ 2) ≤
      ((σ (z₂ + u₂) + σ (z₂ - u₂)) / 2 - σ z₂) - ((σ (z₂ + u₁) + σ (z₂ - u₁)) / 2 - σ z₂))
    (U : Matrix (Fin d) (Fin P) ℝ) (hU : Uᵀ * U = 1) (w₀ : Fin d → ℝ)
    (hw₀_norm : vecNormSq (Uᵀ *ᵥ w₀) = σ₁ ^ 2 * (P : ℝ) / (d : ℝ))
    (hγ_lt : η * c_out * c₂ * r₀ ^ 2 < 4)
    (hstep_rad : 2 * σ₁ * Real.sqrt ((P : ℝ) * r₀ ^ 2) ≤ h_jet)
    (Act : OrderKJetMotherWavelet) {z_2_rat h_back : ℝ} (hz2 : z_2_rat ∈ Act.S_active) (hh_back : 0 < h_back)
    {L_net r r_samp n_out n_in : ℕ} (hr : 1 ≤ r) (m : Fin (L_net + 1) → ℕ) (T₁ T : ℕ) (hT : T₁ ≤ T)
    (J_fwd J_back : Matrix (Fin n_out) (Fin n_in) ℝ) (R : Fin n_out → ℝ)
    {ε_ally σ_min_R : ℝ} (hε_ally : 0 ≤ ε_ally) (hσR : 0 < σ_min_R) (hally_le : ε_ally ≤ σ_min_R)
    (hdiff : ∀ v : Fin n_in → ℝ, vecNorm ((J_fwd - J_back) *ᵥ v) ≤ ε_ally * vecNorm v)
    (hR_low : σ_min_R * vecNorm R ≤ vecNorm (J_backᵀ *ᵥ R))
    (C_mat : ℕ → ∀ k : Fin (L_net + 1), Matrix (Fin (m k)) (Fin r) ℝ)
    (V : ℕ → ∀ l : Fin L_net, Matrix (Fin (m l.succ)) (Fin r) ℝ)
    (z : ℕ → ∀ l : Fin L_net, Fin r_samp → Fin (m l.succ) → ℝ)
    (K4_phase1 E_l2 : ℕ → Fin L_net → ℝ) (loss : ℕ → ℝ)
    {ρ₀ δ_G δ_D θ_out c_step κ_read ε_goal : ℝ} {κ_G κ_D : Fin L_net → ℝ}
    (hρ₀ : 0 < ρ₀) (hδG : 0 < δ_G) (hδD : 0 < δ_D)
    (hθ0 : 0 ≤ θ_out) (hθ1 : θ_out < 1) (hc : 0 < c_step) (hκr : 0 ≤ κ_read) (hε : 0 < ε_goal)
    (hκG : ∀ l, 0 ≤ κ_G l) (hκD : ∀ l, 0 ≤ κ_D l)
    (hIgnite : ∀ l : Fin L_net, InBilateralLoewnerCone (V T₁ l) (C_mat T₁ l.succ) ρ₀ δ_G δ_D)
    (hStepG : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L_net,
      InBilateralLoewnerCone (V t l) (C_mat t l.succ) ρ₀ δ_G δ_D →
      RelLower (gram (C_mat t l.succ)) (gram (C_mat (t + 1) l.succ)) (1 + κ_G l))
    (hStepD : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L_net,
      InBilateralLoewnerCone (V t l) (C_mat t l.succ) ρ₀ δ_G δ_D →
      RelLower (gram (V t l)) (gram (V (t + 1) l)) (1 + κ_D l))
    (hStepAlign : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L_net,
      InBilateralLoewnerCone (V t l) (C_mat t l.succ) ρ₀ δ_G δ_D →
      ρ₀ ≤ grassmannAlign (V (t + 1) l) (C_mat (t + 1) l.succ))
    (hDescent : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t →
      loss (t + 1) ≤ loss t - c_step * (1 + κ_read) ^ (t - T₁) * (1 - Real.exp (-loss t)) ^ 2) :
    let d_xor := 2 ^ L_xor
    let y : (Fin d_xor → Bool) → ℝ := fun x => sgnXorBit (xorBinaryTree L_xor x)
    let R_U_sq : ℝ := (P : ℝ) * r₀ ^ 2
    let γ : ℝ := (1 / 4) * η * c_out * c₂ * (R_U_sq / (P : ℝ))
    let q_eff : ℝ := q_F - B_back * q_C
    let r_act : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.L_σ)
    (∑ ℓ ∈ Finset.range L_xor, 2 ^ (L_xor - 1 - ℓ) * 4 = 4 * (d_xor - 1) ∧
      2 + 4 * (d_xor - 1) = 4 * d_xor - 2 ∧
      hypercubeDLap y = 1 ∧
      hypercubeValleyContrast (Finset.univ : Finset (Fin d_xor)) = 0 ∧
      (2 ≤ L_xor → ∀ p q : Fin d_xor,
        parityClassSecondMoment (Finset.univ : Finset (Fin d_xor)) 1 p q =
          parityClassSecondMoment (Finset.univ : Finset (Fin d_xor)) (-1) p q) ∧
      ∀ (r_sub T_q : ℕ), r_sub ≤ L_xor →
        let k := 2 ^ r_sub
        let ℋ := (Finset.univ : Finset (Fin d_xor)).powersetCard k
        ∀ (query : (t : Fin T_q) → (Fin t → ℝ) → Finset (Fin d_xor)),
          hitProb ℋ query walshOracle ≤ (T_q : ℝ) / (Nat.choose d_xor k : ℝ)) ∧
    (((C : ℝ) - 1) * Real.exp (-γ_C) ≤ q_F / 4 ∧ B_back * q_C ≤ q_F / 4 ∧
      (3 / 4 : ℝ) * q_F ≤ q_eff ∧ 0 < γ ∧ γ < 1 ∧
      ∃ T_amp : ℕ, 1 ≤ T_amp ∧ (T_amp : ℝ) ≤ Real.log ((d : ℝ) / (P : ℝ)) / γ + 1 ∧
        let α_pos := (1 + γ) ^ T_amp * (σ₁ / Real.sqrt (d : ℝ))
        let α_neg := (1 - γ) ^ T_amp * (σ₁ / Real.sqrt (d : ℝ))
        let f_fold := foldedHypercubeNet σ U z₂ c_out α_pos α_neg
        let μ_fold := c_out * c₂ * (α_pos ^ 2 - α_neg ^ 2) * R_U_sq
        0 < μ_fold ∧
        (∀ ε, (3 / 4 : ℝ) * q_F * μ_fold ≤ q_eff * (f_fold (hypercubePocket U r₀ ε) - f_fold 0)) ∧
        (∀ ε, RelLower (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (gram (Matrix.of fun (_ : Fin 1) (_ : Fin 1) =>
            f_fold (hypercubePocket U r₀ ε) - f_fold 0)) (μ_fold ^ 2))) ∧
    (∃ r_shift ≤ Act.k_star - 2,
      let z_c : ℝ := z_2_rat + ((r_shift : ℝ) + 1) * Act.h
      (∀ t ≤ T₁, ∀ l : Fin L_net, ∑ a : Fin r_samp, ∑ j : Fin (m l.succ), (z t l a j - z_c) ^ 4 ≤ K4_phase1 t l * (m l.succ : ℝ)) →
      (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L_net, ∀ u : Fin r → ℝ,
        ∑ i : Fin r, ((outlierPairing (V t l) (C_mat t l.succ) (bulkNeurons (z t l) z_c r_act)).mulVec u i) ^ 2 ≤
          θ_out ^ 2 * ∑ i : Fin r, ((pairing (V t l) (C_mat t l.succ)).mulVec u i) ^ 2) →
      (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L_net,
        ∑ a : Fin r_samp, ∑ j : Fin (m l.succ), (z t l a j - z_c) ^ 2 ≤ E_l2 t l) →
      loss T₁ - ε_goal ≤ ratchetDropSum (T - T₁) c_step κ_read ε_goal → ∃ t ≤ T, loss t ≤ ε_goal) := by
  have hxor := binary_xor_tree_linear_tables_yet_full_parity_impossibility hL_xor
  have hpos := staircase_exposed_dag_two_stage_discharge hC hP hPd hqF hB hqC_bd hγC
    σ hc₂ hη hη₂ hcout hσ₁ hr₀ hsec heven_diff U hU w₀ hw₀_norm hγ_lt hstep_rad
    Act hz2 hh_back hr m T₁ T hT J_fwd J_back R hε_ally hσR hally_le hdiff hR_low
    C_mat V z K4_phase1 E_l2 loss hρ₀ hδG hδD hθ0 hθ1 hc hκr hε hκG hκD
    hIgnite hStepG hStepD hStepAlign hDescent
  obtain ⟨hce, hback, hqeff, hγp, hγ1, T_amp, hT1, hTu, _, _, _, hfold⟩ := hpos.1
  obtain ⟨_, _, r_shift, hr_le, hU_rat⟩ := hpos.2.2.2.2.2
  exact ⟨⟨hxor.1.1, hxor.1.2.2.1, hxor.2.1.2.2.1, hxor.2.2.1.1.1,
      fun hL2 p q => (hxor.2.2.1.2 hL2 p q).1,
      fun r_sub T_q hrL query => ((hxor.2.2.2 r_sub T_q hrL).2 query (fun _ => ∅)).2.1⟩,
    ⟨hce, hback, hqeff, hγp, hγ1, T_amp, hT1, hTu, hfold.1, hfold.2.2.2.1, hfold.2.2.2.2.2⟩,
    r_shift, hr_le, fun hP1 hOut hEn hDrop => (hU_rat hP1 hOut hEn).2.2 hDrop⟩

end
end
end Paper.Chapters.Ch16b_DimensionalCollapse.BinaryXORTreeBoundary
