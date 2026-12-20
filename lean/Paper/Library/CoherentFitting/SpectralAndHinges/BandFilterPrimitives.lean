module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
import Mathlib.Tactic

/-!
# Paper.Library.CoherentFitting.SpectralAndHinges.BandFilterPrimitives — CE Attenuation & Orthogonal Band Projectors

Reusable library primitives extracted from Pillar 4 (`Ch4SpectralFilter`):
1. Cross-entropy prediction/residual/Fisher margin damping (`ceProb_pos_and_lt_one`,
   `ceResidual_damping_of_ge`, `ceFisherWeight_le_exp_neg_of_ge`).
2. Orthogonal projection and Kronecker band-projector linearity, idempotence, norm contraction
   (`norm_bandProj_le`), symmetry annihilation (`bandProj_eq_zero_of_mem_lt`), and Parseval
   high-frequency tail leakage bounds (`bandProj_tail_leakage_le`).
-/

namespace Paper.Library.CoherentFitting.SpectralAndHinges.BandFilterPrimitives

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Logistic cross-entropy prediction probability lies strictly in `(0, 1)`. -/
lemma ceProb_pos_and_lt_one (γ : ℝ) : 0 < ceProb γ ∧ ceProb γ < 1 := by
  unfold ceProb
  have hexp : 0 < Real.exp (-γ) := Real.exp_pos (-γ)
  have hden : 0 < 1 + Real.exp (-γ) := by linarith
  refine ⟨div_pos one_pos hden, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- Nonnegativity of the cross-entropy residual `1 - ceProb γ`. -/
lemma ceResidual_nonneg (γ : ℝ) : 0 ≤ 1 - ceProb γ := by
  have h := (ceProb_pos_and_lt_one γ).2
  linarith

/-- Exponential margin damping of the cross-entropy residual: `1 - ceProb γ ≤ exp(-γ)`. -/
lemma ceResidual_le_exp_neg (γ : ℝ) : 1 - ceProb γ ≤ Real.exp (-γ) := by
  unfold ceProb
  have hexp : 0 < Real.exp (-γ) := Real.exp_pos (-γ)
  have hden : 0 < 1 + Real.exp (-γ) := by linarith
  have h1 : 1 - 1 / (1 + Real.exp (-γ)) = Real.exp (-γ) / (1 + Real.exp (-γ)) := by
    field_simp
    ring
  rw [h1, div_le_iff₀ hden]
  nlinarith

/-- Saturated-margin CE residual damping: if `γ₀ ≤ γ`, then `1 - ceProb γ ≤ exp(-γ₀)` and
`(1 - ceProb γ)² ≤ exp(-2 γ₀)`. -/
lemma ceResidual_damping_of_ge {γ γ₀ : ℝ} (hγ : γ₀ ≤ γ) :
    1 - ceProb γ ≤ Real.exp (-γ₀) ∧ (1 - ceProb γ) ^ 2 ≤ Real.exp (-2 * γ₀) := by
  have hmono_exp : Real.exp (-γ) ≤ Real.exp (-γ₀) :=
    Real.exp_le_exp.mpr (by linarith)
  have hres : 1 - ceProb γ ≤ Real.exp (-γ₀) :=
    le_trans (ceResidual_le_exp_neg γ) hmono_exp
  have hnn : 0 ≤ 1 - ceProb γ := ceResidual_nonneg γ
  have hsq : (1 - ceProb γ) ^ 2 ≤ (Real.exp (-γ₀)) ^ 2 := by
    nlinarith [Real.exp_pos (-γ₀)]
  have hexp2 : (Real.exp (-γ₀)) ^ 2 = Real.exp (-2 * γ₀) := by
    rw [show -2 * γ₀ = -γ₀ + -γ₀ by ring, Real.exp_add]
    ring
  exact ⟨hres, hexp2 ▸ hsq⟩

/-- Saturated-margin CE Fisher weight damping: if `γ₀ ≤ γ`, then `ceFisherWeight γ ≤ exp(-γ₀)`. -/
lemma ceFisherWeight_le_exp_neg_of_ge {γ γ₀ : ℝ} (hγ : γ₀ ≤ γ) :
    ceFisherWeight γ ≤ Real.exp (-γ₀) :=
  le_trans (ceFisherWeight_le_exp_neg γ) (Real.exp_le_exp.mpr (by linarith))

/-- Orthogonal projection acts as the identity on members of the target subspace `M`. -/
lemma starProjection_eq_self_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Submodule ℝ E) [M.HasOrthogonalProjection] {v : E} (hv : v ∈ M) :
    (M.starProjection v : E) = v := by
  set d : E := v - (M.starProjection v : E)
  have hd_mem : d ∈ M := M.sub_mem hv (M.starProjection_apply_mem v)
  have horth : inner ℝ d d = 0 := M.starProjection_inner_eq_zero v d hd_mem
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp horth)).symm

/-- Orthogonal projection vanishes on vectors orthogonal to `M`. -/
lemma starProjection_eq_zero_of_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Submodule ℝ E) [M.HasOrthogonalProjection] {v : E}
    (horth : ∀ u ∈ M, inner ℝ u v = 0) :
    (M.starProjection v : E) = 0 := by
  set p : E := (M.starProjection v : E)
  have hp_mem : p ∈ M := M.starProjection_apply_mem v
  have h1 : inner ℝ (v - p) p = 0 := M.starProjection_inner_eq_zero v p hp_mem
  have h2 : inner ℝ v p = 0 := by
    rw [real_inner_comm]
    exact horth p hp_mem
  rw [inner_sub_left, h2, zero_sub, neg_eq_zero] at h1
  exact inner_self_eq_zero.mp h1

/-- Orthogonal projection squared-norm contraction via Pythagoras:
`‖M.starProjection v‖² ≤ ‖v‖²`. -/
lemma norm_starProjection_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Submodule ℝ E) [M.HasOrthogonalProjection] (v : E) :
    ‖(M.starProjection v : E)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  set p : E := (M.starProjection v : E)
  set r : E := v - p
  have horth : inner ℝ r p = 0 :=
    M.starProjection_inner_eq_zero v p (M.starProjection_apply_mem v)
  have horth' : inner ℝ p r = 0 := by rw [real_inner_comm]; exact horth
  have hv_eq : v = p + r := by dsimp [p, r]; abel
  have hpyth : ‖v‖ ^ 2 = ‖p‖ ^ 2 + ‖r‖ ^ 2 := by
    rw [hv_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      horth, horth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  nlinarith [sq_nonneg ‖r‖]

/-- Additivity of `bandProj U s`. -/
lemma bandProj_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (s : Fin (K + 1)) (u w : E) :
    bandProj U s (u + w) = bandProj U s u + bandProj U s w := by
  cases s using Fin.cases with
  | zero =>
    exact map_add (U 0).starProjection u w
  | succ j =>
    change (U j.succ).starProjection (u + w) - (U j.castSucc).starProjection (u + w) =
      ((U j.succ).starProjection u - (U j.castSucc).starProjection u) +
        ((U j.succ).starProjection w - (U j.castSucc).starProjection w)
    rw [map_add (U j.succ).starProjection u w, map_add (U j.castSucc).starProjection u w]
    abel

/-- Subtraction linearity of `bandProj U s`. -/
lemma bandProj_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (s : Fin (K + 1)) (u w : E) :
    bandProj U s (u - w) = bandProj U s u - bandProj U s w := by
  cases s using Fin.cases with
  | zero =>
    exact map_sub (U 0).starProjection u w
  | succ j =>
    change (U j.succ).starProjection (u - w) - (U j.castSucc).starProjection (u - w) =
      ((U j.succ).starProjection u - (U j.castSucc).starProjection u) -
        ((U j.succ).starProjection w - (U j.castSucc).starProjection w)
    rw [map_sub (U j.succ).starProjection u w, map_sub (U j.castSucc).starProjection u w]
    abel

/-- Scalar-multiplication linearity of `bandProj U s`. -/
lemma bandProj_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (s : Fin (K + 1)) (c : ℝ) (v : E) :
    bandProj U s (c • v) = c • bandProj U s v := by
  cases s using Fin.cases with
  | zero =>
    exact map_smul (U 0).starProjection c v
  | succ j =>
    change (U j.succ).starProjection (c • v) - (U j.castSucc).starProjection (c • v) =
      c • ((U j.succ).starProjection v - (U j.castSucc).starProjection v)
    rw [map_smul (U j.succ).starProjection c v, map_smul (U j.castSucc).starProjection c v,
      smul_sub]

/-- **Band Projection Norm Contraction** (`‖bandProj U s v‖ ≤ ‖v‖`), proved via
`Paper.Definition.ModelAxioms.M1_RedundantJetFiber.bandProj_parseval` and orthogonal projection Pythagoras. -/
lemma norm_bandProj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (s : Fin (K + 1)) (v : E) :
    ‖bandProj U s v‖ ≤ ‖v‖ := by
  have hsingle : ‖bandProj U s v‖ ^ 2 ≤ ∑ k : Fin (K + 1), ‖bandProj U k v‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖bandProj U k v‖) (Finset.mem_univ s)
  rw [← bandProj_parseval U hmono v] at hsingle
  have hsq : ‖bandProj U s v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    le_trans hsingle (norm_starProjection_sq_le (U (Fin.last K)) v)
  nlinarith [norm_nonneg (bandProj U s v), norm_nonneg v]

/-- Idempotence of each orthogonal Kronecker band projector `bandProj U s`. -/
lemma bandProj_idem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (s : Fin (K + 1)) (v : E) :
    bandProj U s (bandProj U s v) = bandProj U s v := by
  cases s using Fin.cases with
  | zero =>
    exact starProjection_eq_self_of_mem (U 0) ((U 0).starProjection_apply_mem v)
  | succ j =>
    set z : E := bandProj U j.succ v
    have hz_mem : z ∈ U j.succ := bandProj_mem U hmono j.succ v
    have hsucc : ((U j.succ).starProjection z : E) = z :=
      starProjection_eq_self_of_mem (U j.succ) hz_mem
    have hcast : ((U j.castSucc).starProjection z : E) = 0 :=
      starProjection_eq_zero_of_orth (U j.castSucc) (fun u hu =>
        bandProj_succ_orth_of_mem U hmono j u v hu)
    change ((U j.succ).starProjection z : E) - ((U j.castSucc).starProjection z : E) = z
    rw [hsucc, hcast, sub_zero]

/-- Any vector `B_diag ∈ Set.range (bandProj U s)` passes through `bandProj U s` unattenuated. -/
lemma bandProj_eq_self_of_mem_range {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (s : Fin (K + 1)) {B_diag : E}
    (hB : B_diag ∈ Set.range (bandProj U s)) :
    bandProj U s B_diag = B_diag := by
  rcases hB with ⟨w, rfl⟩
  exact bandProj_idem U hmono s w

/-- Exact symmetry vanishing of high parameter-frequency bands (`s₀ < s`) on `U s₀`. -/
lemma bandProj_eq_zero_of_mem_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) {s₀ s : Fin (K + 1)} (hlt : s₀.val < s.val)
    {g_sym : E} (hmem : g_sym ∈ U s₀) :
    bandProj U s g_sym = 0 := by
  cases s using Fin.cases with
  | zero =>
    exact absurd hlt (Nat.not_lt_zero _)
  | succ j =>
    have hle_cast : s₀ ≤ j.castSucc := by
      change s₀.val ≤ j.val
      have hsucc_val : (j.succ).val = j.val + 1 := rfl
      omega
    have hle_succ : j.castSucc ≤ j.succ := by
      change j.val ≤ j.val + 1
      omega
    have hmem_cast : g_sym ∈ U j.castSucc := hmono hle_cast hmem
    have hmem_succ : g_sym ∈ U j.succ := hmono hle_succ hmem_cast
    change ((U j.succ).starProjection g_sym : E) - ((U j.castSucc).starProjection g_sym : E) = 0
    rw [starProjection_eq_self_of_mem (U j.succ) hmem_succ,
      starProjection_eq_self_of_mem (U j.castSucc) hmem_cast, sub_self]

/-- Parseval high-frequency tail leakage bound outside `U s₀.castSucc`: if `g_sym ∈ U s₀.castSucc`
and `‖v - g_sym‖ ≤ L_g * ‖θ - (U s₀.castSucc).starProjection θ‖` inside tube radius `δ_tube`,
then both every single band `s > s₀` and the entire tail sum `∑_{s > s₀} ‖bandProj U s v‖²`
are bounded by `L_g² δ_tube²`. -/
lemma bandProj_tail_leakage_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (U : Fin (K + 1) → Submodule ℝ E)
    [∀ k : Fin (K + 1), (U k).HasOrthogonalProjection]
    (hmono : Monotone U) (s₀ : Fin K) {θ v g_sym : E} {L_g δ_tube : ℝ}
    (hL_nn : 0 ≤ L_g)
    (htube : ‖θ - ((U s₀.castSucc).starProjection θ : E)‖ ≤ δ_tube)
    (hsym : g_sym ∈ U s₀.castSucc)
    (hlip : ‖v - g_sym‖ ≤ L_g * ‖θ - ((U s₀.castSucc).starProjection θ : E)‖) :
    (∀ s : Fin (K + 1), s₀.val < s.val → ‖bandProj U s v‖ ^ 2 ≤ L_g ^ 2 * δ_tube ^ 2) ∧
      (∑ s : Fin (K + 1), (if s₀.val < s.val then ‖bandProj U s v‖ ^ 2 else 0)) ≤
        L_g ^ 2 * δ_tube ^ 2 := by
  have hδ_nn : 0 ≤ δ_tube := le_trans (norm_nonneg _) htube
  have hdiff_le : ‖v - g_sym‖ ≤ L_g * δ_tube :=
    le_trans hlip (mul_le_mul_of_nonneg_left htube hL_nn)
  have hdiff_sq : ‖v - g_sym‖ ^ 2 ≤ L_g ^ 2 * δ_tube ^ 2 := by
    have hmul_nn : 0 ≤ L_g * δ_tube := mul_nonneg hL_nn hδ_nn
    nlinarith [norm_nonneg (v - g_sym)]
  have hband_eq : ∀ s : Fin (K + 1), s₀.val < s.val →
      bandProj U s v = bandProj U s (v - g_sym) := by
    intro s hs
    have hzero : bandProj U s g_sym = 0 :=
      bandProj_eq_zero_of_mem_lt U hmono hs hsym
    have hsub := bandProj_sub U s v g_sym
    rw [hzero, sub_zero] at hsub
    exact hsub.symm
  have htail :
      (∑ s : Fin (K + 1), (if s₀.val < s.val then ‖bandProj U s v‖ ^ 2 else 0)) ≤
        L_g ^ 2 * δ_tube ^ 2 := by
    have hpt : ∀ s : Fin (K + 1),
        (if s₀.val < s.val then ‖bandProj U s v‖ ^ 2 else 0) ≤
          ‖bandProj U s (v - g_sym)‖ ^ 2 := by
      intro s
      by_cases hs : s₀.val < s.val
      · simp [hs, hband_eq s hs]
      · simp only [hs, ↓reduceIte]
        exact sq_nonneg _
    calc (∑ s : Fin (K + 1), (if s₀.val < s.val then ‖bandProj U s v‖ ^ 2 else 0))
        ≤ ∑ s : Fin (K + 1), ‖bandProj U s (v - g_sym)‖ ^ 2 :=
          Finset.sum_le_sum fun s _ => hpt s
      _ = ‖((U (Fin.last K)).starProjection (v - g_sym) : E)‖ ^ 2 :=
          (bandProj_parseval U hmono (v - g_sym)).symm
      _ ≤ ‖v - g_sym‖ ^ 2 := norm_starProjection_sq_le (U (Fin.last K)) (v - g_sym)
      _ ≤ L_g ^ 2 * δ_tube ^ 2 := hdiff_sq
  refine ⟨fun s hs => ?_, htail⟩
  have hsingle :
      ‖bandProj U s v‖ ^ 2 ≤
        ∑ s' : Fin (K + 1), (if s₀.val < s'.val then ‖bandProj U s' v‖ ^ 2 else 0) := by
    have hterm : ‖bandProj U s v‖ ^ 2 =
        (if s₀.val < s.val then ‖bandProj U s v‖ ^ 2 else 0) := by simp [hs]
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun s' : Fin (K + 1) => if s₀.val < s'.val then ‖bandProj U s' v‖ ^ 2 else 0)
      (fun s' _ => by
        by_cases h : s₀.val < s'.val
        · simp only [h, ↓reduceIte]; exact sq_nonneg _
        · simp only [h, ↓reduceIte]; exact le_rfl)
      (Finset.mem_univ s)
  exact le_trans hsingle htail

end
end
end Paper.Library.CoherentFitting.SpectralAndHinges.BandFilterPrimitives
