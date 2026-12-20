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
# Paper.Library.JetGeometry.TransportBounds — Linear Transport & Residual Channel Stability Bounds

Reusable operator-norm transport lemmas for Chapter 2 (Theorem 2.5):
- `cLinSeg`: continuous linear transport segment `J (a + len - 1) ∘ ⋯ ∘ J a`;
- Plain-MLP exponential contraction (`cLinSeg_opNorm_le`, `plain_channel_norm_le`);
- Residual connection `id + A m` perturbation bounds (`cLinSeg_residual_sub_id_norm_le_sum`,
  `cLinSeg_residual_sub_id_norm_le`, `residual_two_sided_bounds`, `residual_channel_sub_norm_le`).
-/

namespace Paper.Library.JetGeometry.TransportBounds

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Continuous linear transport segment `cLinSeg J a len = J (a + len - 1) ∘ ⋯ ∘ J a`
(`id` when `len = 0`). -/
def cLinSeg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ → V →L[ℝ] V) (a : ℕ) : ℕ → (V →L[ℝ] V)
  | 0 => ContinuousLinearMap.id ℝ V
  | len + 1 => (J (a + len)).comp (cLinSeg J a len)

lemma opNorm_id_le (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ‖ContinuousLinearMap.id ℝ V‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound (ContinuousLinearMap.id ℝ V) zero_le_one fun x => by simp

lemma opNorm_bilin_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] V) (u v : V) :
    ‖B u v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
  calc
    ‖B u v‖ ≤ ‖B u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm (B u) v
    _ ≤ (‖B‖ * ‖u‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm B u) (norm_nonneg v)
    _ = ‖B‖ * ‖u‖ * ‖v‖ := rfl

lemma cLinSeg_opNorm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ → V →L[ℝ] V) {ρ : ℝ} (hρ : 0 ≤ ρ) (hJ : ∀ m, ‖J m‖ ≤ ρ) (a len : ℕ) :
    ‖cLinSeg J a len‖ ≤ ρ ^ len := by
  induction len with
  | zero =>
    simpa [cLinSeg] using opNorm_id_le V
  | succ len ih =>
    calc
      ‖cLinSeg J a (len + 1)‖ = ‖(J (a + len)).comp (cLinSeg J a len)‖ := rfl
      _ ≤ ‖J (a + len)‖ * ‖cLinSeg J a len‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ρ * ρ ^ len := mul_le_mul (hJ (a + len)) ih (norm_nonneg _) hρ
      _ = ρ ^ (len + 1) := by ring

lemma plain_channel_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ → V →L[ℝ] V) (Q : ℕ → V →L[ℝ] V →L[ℝ] V)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hJ : ∀ m, ‖J m‖ ≤ ρ)
    {L l : ℕ} (hl : l < L) (u v : V) :
    ‖cLinSeg J (l + 1) (L - 1 - l) (Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v))‖ ≤
      ρ ^ (L - 1 + l) * ‖Q l‖ * ‖u‖ * ‖v‖ := by
  have hpost : ‖cLinSeg J (l + 1) (L - 1 - l)‖ ≤ ρ ^ (L - 1 - l) :=
    cLinSeg_opNorm_le J hρ hJ (l + 1) (L - 1 - l)
  have hpre : ‖cLinSeg J 0 l‖ ≤ ρ ^ l := cLinSeg_opNorm_le J hρ hJ 0 l
  have hu : ‖cLinSeg J 0 l u‖ ≤ ρ ^ l * ‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hpre (norm_nonneg u))
  have hv : ‖cLinSeg J 0 l v‖ ≤ ρ ^ l * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hpre (norm_nonneg v))
  have hQ : ‖Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v)‖ ≤
      ‖Q l‖ * (ρ ^ l * ‖u‖) * (ρ ^ l * ‖v‖) := by
    refine (opNorm_bilin_le (Q l) _ _).trans ?_
    refine mul_le_mul ?_ hv (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left hu (ContinuousLinearMap.opNorm_nonneg (Q l))
  have hexp : L - 1 - l + l + l = L - 1 + l := by omega
  calc
    ‖cLinSeg J (l + 1) (L - 1 - l) (Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v))‖
        ≤ ‖cLinSeg J (l + 1) (L - 1 - l)‖ * ‖Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ρ ^ (L - 1 - l) * (‖Q l‖ * (ρ ^ l * ‖u‖) * (ρ ^ l * ‖v‖)) :=
      mul_le_mul hpost hQ (norm_nonneg _) (pow_nonneg hρ _)
    _ = (ρ ^ (L - 1 - l) * ρ ^ l * ρ ^ l) * ‖Q l‖ * ‖u‖ * ‖v‖ := by ring
    _ = ρ ^ (L - 1 - l + l + l) * ‖Q l‖ * ‖u‖ * ‖v‖ := by
      rw [← pow_add, ← pow_add]
    _ = ρ ^ (L - 1 + l) * ‖Q l‖ * ‖u‖ * ‖v‖ := by rw [hexp]

lemma cLinSeg_residual_sub_id_norm_le_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J A : ℕ → V →L[ℝ] V) (hJ : ∀ m, J m = ContinuousLinearMap.id ℝ V + A m) (a len : ℕ) :
    ‖cLinSeg J a len - ContinuousLinearMap.id ℝ V‖ ≤
      Real.exp (∑ m ∈ Finset.Ico a (a + len), ‖A m‖) - 1 := by
  induction len with
  | zero =>
    simp [cLinSeg]
  | succ len ih =>
    set P := cLinSeg J a len
    set S := ∑ m ∈ Finset.Ico a (a + len), ‖A m‖
    have hP_norm : ‖P‖ ≤ Real.exp S := by
      have hsplit : P = (P - ContinuousLinearMap.id ℝ V) + ContinuousLinearMap.id ℝ V := by
        ext x
        simp only [_root_.add_apply, _root_.sub_apply, ContinuousLinearMap.id_apply]
        abel
      calc
        ‖P‖ = ‖(P - ContinuousLinearMap.id ℝ V) + ContinuousLinearMap.id ℝ V‖ := by
          rw [← hsplit]
        _ ≤ ‖P - ContinuousLinearMap.id ℝ V‖ + ‖ContinuousLinearMap.id ℝ V‖ := norm_add_le _ _
        _ ≤ (Real.exp S - 1) + 1 := add_le_add ih (opNorm_id_le V)
        _ = Real.exp S := by ring
    have hstep_eq : cLinSeg J a (len + 1) - ContinuousLinearMap.id ℝ V =
        (P - ContinuousLinearMap.id ℝ V) + (A (a + len)).comp P := by
      ext x
      simp only [cLinSeg, hJ (a + len)]
      simp only [_root_.sub_apply, _root_.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      abel
    have hsum_succ : ∑ m ∈ Finset.Ico a (a + (len + 1)), ‖A m‖ = S + ‖A (a + len)‖ := by
      rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a len)]
    have hexp_step : ‖A (a + len)‖ + 1 ≤ Real.exp ‖A (a + len)‖ :=
      Real.add_one_le_exp ‖A (a + len)‖
    calc
      ‖cLinSeg J a (len + 1) - ContinuousLinearMap.id ℝ V‖
          = ‖(P - ContinuousLinearMap.id ℝ V) + (A (a + len)).comp P‖ := by rw [hstep_eq]
      _ ≤ ‖P - ContinuousLinearMap.id ℝ V‖ + ‖(A (a + len)).comp P‖ := norm_add_le _ _
      _ ≤ ‖P - ContinuousLinearMap.id ℝ V‖ + ‖A (a + len)‖ * ‖P‖ := by
        linarith [ContinuousLinearMap.opNorm_comp_le (A (a + len)) P]
      _ ≤ (Real.exp S - 1) + ‖A (a + len)‖ * Real.exp S :=
        add_le_add ih (mul_le_mul_of_nonneg_left hP_norm (norm_nonneg _))
      _ = (‖A (a + len)‖ + 1) * Real.exp S - 1 := by ring
      _ ≤ Real.exp ‖A (a + len)‖ * Real.exp S - 1 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_right hexp_step (Real.exp_pos S).le) 1
      _ = Real.exp (S + ‖A (a + len)‖) - 1 := by rw [← Real.exp_add, add_comm ‖A (a + len)‖ S]
      _ = Real.exp (∑ m ∈ Finset.Ico a (a + (len + 1)), ‖A m‖) - 1 := by rw [hsum_succ]

lemma cLinSeg_residual_sub_id_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J A : ℕ → V →L[ℝ] V) (hJ : ∀ m, J m = ContinuousLinearMap.id ℝ V + A m)
    {a len : ℕ} {ε : ℝ} (hsum : ∑ m ∈ Finset.Ico a (a + len), ‖A m‖ ≤ ε) :
    ‖cLinSeg J a len - ContinuousLinearMap.id ℝ V‖ ≤ Real.exp ε - 1 :=
  (cLinSeg_residual_sub_id_norm_le_sum J A hJ a len).trans
    (sub_le_sub_right (Real.exp_le_exp.mpr hsum) 1)

lemma residual_two_sided_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : V →L[ℝ] V) {δ : ℝ} (hδ : ‖P - ContinuousLinearMap.id ℝ V‖ ≤ δ) (w : V) :
    (1 - δ) * ‖w‖ ≤ ‖P w‖ ∧ ‖P w‖ ≤ (1 + δ) * ‖w‖ := by
  have hdiff : ‖P w - w‖ ≤ δ * ‖w‖ := by
    have h1 : P w - w = (P - ContinuousLinearMap.id ℝ V) w := by simp
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg w))
  have hup : ‖P w‖ ≤ (1 + δ) * ‖w‖ := by
    have h1 : P w = (P w - w) + w := by abel
    calc
      ‖P w‖ = ‖(P w - w) + w‖ := by rw [← h1]
      _ ≤ ‖P w - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ δ * ‖w‖ + ‖w‖ := by linarith [hdiff]
      _ = (1 + δ) * ‖w‖ := by ring
  have hlo : (1 - δ) * ‖w‖ ≤ ‖P w‖ := by
    have h1 : w = P w - (P w - w) := by abel
    have htri : ‖w‖ ≤ ‖P w‖ + ‖P w - w‖ := by
      calc
        ‖w‖ = ‖P w + (-(P w - w))‖ := by rw [← sub_eq_add_neg, ← h1]
        _ ≤ ‖P w‖ + ‖-(P w - w)‖ := norm_add_le _ _
        _ = ‖P w‖ + ‖P w - w‖ := by rw [norm_neg]
    linarith
  exact ⟨hlo, hup⟩

lemma residual_channel_sub_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J A : ℕ → V →L[ℝ] V) (Q : ℕ → V →L[ℝ] V →L[ℝ] V)
    (hJ : ∀ m, J m = ContinuousLinearMap.id ℝ V + A m)
    {L l : ℕ} (hl : l < L) {ε δ : ℝ}
    (hsum : ∑ m ∈ Finset.range L, ‖A m‖ ≤ ε) (hδ : Real.exp ε - 1 ≤ δ) (u v : V) :
    ‖cLinSeg J (l + 1) (L - 1 - l) (Q l (cLinSeg J 0 l u) (cLinSeg J 0 l v)) - Q l u v‖ ≤
      ((1 + δ) ^ 3 - 1) * ‖Q l‖ * ‖u‖ * ‖v‖ := by
  set P_post := cLinSeg J (l + 1) (L - 1 - l)
  set P_pre := cLinSeg J 0 l
  have hpost_sub : Finset.Ico (l + 1) (l + 1 + (L - 1 - l)) ⊆ Finset.range L := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Finset.mem_range]
    omega
  have hpre_sub : Finset.Ico 0 (0 + l) ⊆ Finset.range L := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Finset.mem_range]
    omega
  have hpost_ε : ∑ m ∈ Finset.Ico (l + 1) (l + 1 + (L - 1 - l)), ‖A m‖ ≤ ε :=
    (Finset.sum_le_sum_of_subset_of_nonneg hpost_sub fun _ _ _ => norm_nonneg _).trans hsum
  have hpre_ε : ∑ m ∈ Finset.Ico 0 (0 + l), ‖A m‖ ≤ ε :=
    (Finset.sum_le_sum_of_subset_of_nonneg hpre_sub fun _ _ _ => norm_nonneg _).trans hsum
  have hpost_δ : ‖P_post - ContinuousLinearMap.id ℝ V‖ ≤ δ :=
    (cLinSeg_residual_sub_id_norm_le J A hJ hpost_ε).trans hδ
  have hpre_δ : ‖P_pre - ContinuousLinearMap.id ℝ V‖ ≤ δ :=
    (cLinSeg_residual_sub_id_norm_le J A hJ hpre_ε).trans hδ
  have hδ_nn : 0 ≤ δ := (norm_nonneg _).trans hpost_δ
  have hu' : ‖P_pre u‖ ≤ (1 + δ) * ‖u‖ := (residual_two_sided_bounds P_pre hpre_δ u).2
  have hv' : ‖P_pre v‖ ≤ (1 + δ) * ‖v‖ := (residual_two_sided_bounds P_pre hpre_δ v).2
  have hdu : ‖P_pre u - u‖ ≤ δ * ‖u‖ := by
    have h1 : P_pre u - u = (P_pre - ContinuousLinearMap.id ℝ V) u := by simp
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hpre_δ (norm_nonneg u))
  have hdv : ‖P_pre v - v‖ ≤ δ * ‖v‖ := by
    have h1 : P_pre v - v = (P_pre - ContinuousLinearMap.id ℝ V) v := by simp
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hpre_δ (norm_nonneg v))
  have ht1 : ‖(P_post - ContinuousLinearMap.id ℝ V) (Q l (P_pre u) (P_pre v))‖ ≤
      δ * (1 + δ) ^ 2 * ‖Q l‖ * ‖u‖ * ‖v‖ := by
    have hq : ‖Q l (P_pre u) (P_pre v)‖ ≤ ‖Q l‖ * ((1 + δ) * ‖u‖) * ((1 + δ) * ‖v‖) := by
      refine (opNorm_bilin_le (Q l) _ _).trans ?_
      refine mul_le_mul ?_ hv' (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left hu' (ContinuousLinearMap.opNorm_nonneg (Q l))
    calc
      ‖(P_post - ContinuousLinearMap.id ℝ V) (Q l (P_pre u) (P_pre v))‖
          ≤ ‖P_post - ContinuousLinearMap.id ℝ V‖ * ‖Q l (P_pre u) (P_pre v)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ δ * (‖Q l‖ * ((1 + δ) * ‖u‖) * ((1 + δ) * ‖v‖)) :=
        mul_le_mul hpost_δ hq (norm_nonneg _) hδ_nn
      _ = δ * (1 + δ) ^ 2 * ‖Q l‖ * ‖u‖ * ‖v‖ := by ring
  have ht2 : ‖Q l (P_pre u - u) (P_pre v)‖ ≤ δ * (1 + δ) * ‖Q l‖ * ‖u‖ * ‖v‖ := by
    calc
      ‖Q l (P_pre u - u) (P_pre v)‖ ≤ ‖Q l‖ * ‖P_pre u - u‖ * ‖P_pre v‖ :=
        opNorm_bilin_le (Q l) _ _
      _ ≤ ‖Q l‖ * (δ * ‖u‖) * ((1 + δ) * ‖v‖) := by
        refine mul_le_mul ?_ hv' (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hdu (ContinuousLinearMap.opNorm_nonneg (Q l))
      _ = δ * (1 + δ) * ‖Q l‖ * ‖u‖ * ‖v‖ := by ring
  have ht3 : ‖Q l u (P_pre v - v)‖ ≤ δ * ‖Q l‖ * ‖u‖ * ‖v‖ := by
    calc
      ‖Q l u (P_pre v - v)‖ ≤ ‖Q l‖ * ‖u‖ * ‖P_pre v - v‖ := opNorm_bilin_le (Q l) _ _
      _ ≤ ‖Q l‖ * ‖u‖ * (δ * ‖v‖) := mul_le_mul_of_nonneg_left hdv (by positivity)
      _ = δ * ‖Q l‖ * ‖u‖ * ‖v‖ := by ring
  have hdecomp : P_post (Q l (P_pre u) (P_pre v)) - Q l u v =
      (P_post - ContinuousLinearMap.id ℝ V) (Q l (P_pre u) (P_pre v)) +
        (Q l (P_pre u - u) (P_pre v) + Q l u (P_pre v - v)) := by
    have hp : (P_post - ContinuousLinearMap.id ℝ V) (Q l (P_pre u) (P_pre v)) =
        P_post (Q l (P_pre u) (P_pre v)) - Q l (P_pre u) (P_pre v) := by simp
    have hq1 : Q l (P_pre u - u) (P_pre v) =
        Q l (P_pre u) (P_pre v) - Q l u (P_pre v) := by
      rw [map_sub]; simp
    have hq2 : Q l u (P_pre v - v) = Q l u (P_pre v) - Q l u v := by rw [map_sub]
    rw [hp, hq1, hq2]; abel
  calc
    ‖P_post (Q l (P_pre u) (P_pre v)) - Q l u v‖
        = ‖(P_post - ContinuousLinearMap.id ℝ V) (Q l (P_pre u) (P_pre v)) +
            (Q l (P_pre u - u) (P_pre v) + Q l u (P_pre v - v))‖ := by rw [hdecomp]
    _ ≤ ‖(P_post - ContinuousLinearMap.id ℝ V) (Q l (P_pre u) (P_pre v))‖ +
          (‖Q l (P_pre u - u) (P_pre v)‖ + ‖Q l u (P_pre v - v)‖) := by
      linarith [norm_add_le ((P_post - ContinuousLinearMap.id ℝ V) (Q l (P_pre u) (P_pre v)))
        (Q l (P_pre u - u) (P_pre v) + Q l u (P_pre v - v)),
        norm_add_le (Q l (P_pre u - u) (P_pre v)) (Q l u (P_pre v - v))]
    _ ≤ δ * (1 + δ) ^ 2 * ‖Q l‖ * ‖u‖ * ‖v‖ +
          (δ * (1 + δ) * ‖Q l‖ * ‖u‖ * ‖v‖ + δ * ‖Q l‖ * ‖u‖ * ‖v‖) :=
      add_le_add ht1 (add_le_add ht2 ht3)
    _ = ((1 + δ) ^ 3 - 1) * ‖Q l‖ * ‖u‖ * ‖v‖ := by ring

end
end
end Paper.Library.JetGeometry.TransportBounds
