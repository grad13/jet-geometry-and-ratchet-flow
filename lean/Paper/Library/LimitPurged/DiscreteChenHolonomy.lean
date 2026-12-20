module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.LimitPurged.DiscreteLevyArea
import Mathlib.Tactic

/-!
# Paper.Library.LimitPurged.DiscreteChenHolonomy — Discrete Chen–Holonomy Duality

Exact finite-step Chen–Holonomy expansion pairing schedule-space increments `ξ : Fin K → Fin M → ℝ`
(first-order sum `epochSum`, symmetric carry `symMat (epochCarry ξ)`, and skew discrete Lévy area
`discreteLevyArea ξ`) with state-dependent vector fields `V`, directional secant actions `J`, and
the canonical order-`≥ 3` telescoping remainder `chenRem`.

Main results:
1. `discrete_chen_holonomy_duality`: exact telescoping decomposition of `θ_K(ξ) - θ₀`.
2. `discrete_chen_holonomy_linear_fields`: exact cubic-and-higher remainder and forward–reverse
   commutator identity for linear vector fields `V_a(θ) = A_a θ` (exact for `K ≤ 2`).

Vanishing criteria and sequential epoch-partition specializations live in
`Paper.Library.LimitPurged.EpochPartitionLevyArea`.
-/

namespace Paper.Library.LimitPurged.DiscreteChenHolonomy

open Paper.Library.LimitPurged.DiscreteLevyArea

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Auxiliary `k`-step discrete state trajectory indexed by `ℕ`. -/
def chenTrajAux {K M d : ℕ} (V : Fin M → (Fin d → ℝ) → (Fin d → ℝ))
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => θ₀
  | k + 1 =>
      if h : k < K then chenTrajAux V ξ θ₀ k + ∑ a : Fin M, ξ ⟨k, h⟩ a • V a (chenTrajAux V ξ θ₀ k)
      else chenTrajAux V ξ θ₀ k

/-- Discrete state trajectory `θ_0, ..., θ_K` under schedule `ξ` and fields `V`. -/
def chenTraj {K M d : ℕ} (V : Fin M → (Fin d → ℝ) → (Fin d → ℝ))
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) (i : Fin (K + 1)) : Fin d → ℝ :=
  chenTrajAux V ξ θ₀ i.val

/-- Endpoint `θ_K(ξ)` of the `K`-step discrete trajectory starting from `θ₀`. -/
def chenEnd {K M d : ℕ} (V : Fin M → (Fin d → ℝ) → (Fin d → ℝ))
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) : Fin d → ℝ :=
  chenTraj V ξ θ₀ (Fin.last K)

/-- Time-reversed increment schedule `t ↦ ξ (Fin.rev t)`. -/
def revSeq {K M : ℕ} (ξ : Fin K → Fin M → ℝ) : Fin K → Fin M → ℝ :=
  fun t => ξ t.rev

/-- Canonical order-`≥ 3` telescoping remainder `R_{≥ 3}(ξ; θ₀)`.
Here `J a b θ₀` represents the directional secant action `J_b V_a(θ₀)`. -/
def chenRem {K M d : ℕ} (V : Fin M → (Fin d → ℝ) → (Fin d → ℝ))
    (J : Fin M → Fin M → (Fin d → ℝ) → (Fin d → ℝ))
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) : Fin d → ℝ :=
  ∑ t : Fin K, ∑ b : Fin M,
    ξ t b • (V b (chenTraj V ξ θ₀ t.castSucc) - V b θ₀ -
      ∑ a : Fin M, (∑ s : Fin K, if s < t then ξ s a else 0) • J a b θ₀)

/-- Linear vector field `V_a(θ) = A_a θ`. -/
def linearField {M d : ℕ} (A : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (a : Fin M) (θ : Fin d → ℝ) : Fin d → ℝ :=
  (A a).mulVec θ

/-- Directional Jacobian action `J_b V_a(θ) = (A_b * A_a) θ` for linear fields. -/
def linearJac {M d : ℕ} (A : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (a b : Fin M) (θ : Fin d → ℝ) : Fin d → ℝ :=
  (A b * A a).mulVec θ

/-- Initial state identity `θ_0(ξ) = θ₀`. -/
lemma chenTraj_zero {K M d : ℕ} (V : Fin M → (Fin d → ℝ) → (Fin d → ℝ))
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) : chenTraj V ξ θ₀ 0 = θ₀ := rfl

/-- One-step recursion `θ_{t+1} = θ_t + ∑ a, ξ t a • V a θ_t`. -/
lemma chenTraj_succ {K M d : ℕ} (V : Fin M → (Fin d → ℝ) → (Fin d → ℝ))
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) (t : Fin K) :
    chenTraj V ξ θ₀ t.succ =
      chenTraj V ξ θ₀ t.castSucc + ∑ a : Fin M, ξ t a • V a (chenTraj V ξ θ₀ t.castSucc) := by
  simp only [chenTraj, Fin.val_succ, Fin.val_castSucc, chenTrajAux, t.isLt, ↓reduceDIte]

private lemma chenTrajAux_sub_init {K M d : ℕ}
    (V : Fin M → (Fin d → ℝ) → (Fin d → ℝ)) (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) :
    ∀ k : ℕ, k ≤ K → chenTrajAux V ξ θ₀ k - θ₀ =
      ∑ t : Fin K, if t.val < k then ∑ a : Fin M, ξ t a • V a (chenTrajAux V ξ θ₀ t.val) else 0
  | 0, _ => by simp [chenTrajAux]
  | k + 1, hk => by
      have hlt : k < K := Nat.lt_of_succ_le hk
      have ih := chenTrajAux_sub_init V ξ θ₀ k (Nat.le_of_succ_le hk)
      have hstep : chenTrajAux V ξ θ₀ (k + 1) - θ₀ = (chenTrajAux V ξ θ₀ k - θ₀) +
          ∑ a : Fin M, ξ ⟨k, hlt⟩ a • V a (chenTrajAux V ξ θ₀ k) := by
        simp only [chenTrajAux, hlt, ↓reduceDIte]
        rw [add_sub_right_comm]
      rw [hstep, ih]
      have hsplit : (∑ t : Fin K, if t.val < k + 1 then
            ∑ a : Fin M, ξ t a • V a (chenTrajAux V ξ θ₀ t.val) else 0) =
          (∑ t : Fin K, if t.val < k then
            ∑ a : Fin M, ξ t a • V a (chenTrajAux V ξ θ₀ t.val) else 0) +
          (∑ t : Fin K, if t = ⟨k, hlt⟩ then
            ∑ a : Fin M, ξ t a • V a (chenTrajAux V ξ θ₀ t.val) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h1 : t.val < k
        · have h3 : t ≠ ⟨k, hlt⟩ := fun he =>
            absurd (congrArg Fin.val he) (by dsimp; omega)
          simp only [h1, Nat.lt_succ_of_lt h1, h3, ↓reduceIte, add_zero]
        · by_cases h2 : t = ⟨k, hlt⟩
          · subst h2; simp only [Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceIte, zero_add]
          · have h3 : ¬ t.val < k + 1 := fun h4 => h2 (Fin.ext (show t.val = k by omega))
            simp only [h1, h2, h3, ↓reduceIte, add_zero]
      rw [hsplit]
      congr 1
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma chenTraj_sub_init_lt {K M d : ℕ}
    (V : Fin M → (Fin d → ℝ) → (Fin d → ℝ))
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) (t : Fin K) :
    chenTraj V ξ θ₀ t.castSucc - θ₀ =
      ∑ s : Fin K, if s < t then
        ∑ a : Fin M, ξ s a • V a (chenTraj V ξ θ₀ s.castSucc)
      else 0 := by
  have h := chenTrajAux_sub_init V ξ θ₀ t.val (Nat.le_of_lt t.isLt)
  simpa only [chenTraj, Fin.val_castSucc, Fin.lt_def] using h

/-- Exact telescoping identity `θ_K(ξ) - θ₀ = ∑ t, ∑ b, ξ t b • V b θ_t`. -/
lemma chenEnd_sub_init {K M d : ℕ}
    (V : Fin M → (Fin d → ℝ) → (Fin d → ℝ))
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) :
    chenEnd V ξ θ₀ - θ₀ =
      ∑ t : Fin K, ∑ b : Fin M, ξ t b • V b (chenTraj V ξ θ₀ t.castSucc) := by
  have h := chenTrajAux_sub_init V ξ θ₀ K le_rfl
  simp only [chenEnd, chenTraj, Fin.val_last, Fin.val_castSucc]
  rw [h]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [t.isLt, ↓reduceIte]

private lemma sym_skew_bilinear_decomp_real {M : ℕ} (C f : Fin M → Fin M → ℝ) :
    (∑ a : Fin M, ∑ b : Fin M, C a b * f a b) =
      (1 / 2 : ℝ) * (∑ a : Fin M, ∑ b : Fin M, symMat C a b * (f b a + f a b)) +
      (∑ a : Fin M, ∑ b : Fin M, if a < b then skewMat C a b * (f a b - f b a) else 0) := by
  have hsym : (1 / 2 : ℝ) * (∑ a : Fin M, ∑ b : Fin M, symMat C a b * (f b a + f a b)) =
      ∑ a : Fin M, ∑ b : Fin M, symMat C a b * f a b := by
    have hsplit : (∑ a : Fin M, ∑ b : Fin M, symMat C a b * (f b a + f a b)) =
        (∑ a : Fin M, ∑ b : Fin M, symMat C a b * f b a) +
        (∑ a : Fin M, ∑ b : Fin M, symMat C a b * f a b) := by
      simp only [mul_add, Finset.sum_add_distrib]
    have hswap : (∑ a : Fin M, ∑ b : Fin M, symMat C a b * f b a) =
        ∑ a : Fin M, ∑ b : Fin M, symMat C a b * f a b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        unfold symMat; ring
    rw [hsplit, hswap]; ring
  have hskew : (∑ a : Fin M, ∑ b : Fin M, if a < b then skewMat C a b * (f a b - f b a) else 0) =
      ∑ a : Fin M, ∑ b : Fin M, skewMat C a b * f a b := by
    have hpos : (∑ a : Fin M, ∑ b : Fin M, if a < b then skewMat C a b * (f a b - f b a) else 0) =
        (∑ a : Fin M, ∑ b : Fin M, if a < b then skewMat C a b * f a b else 0) +
        (∑ a : Fin M, ∑ b : Fin M, if a < b then skewMat C b a * f b a else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : a < b
      · simp only [h, ↓reduceIte]; unfold skewMat; ring
      · simp only [h, ↓reduceIte, add_zero]
    have hswap : (∑ a : Fin M, ∑ b : Fin M, if a < b then skewMat C b a * f b a else 0) =
        ∑ a : Fin M, ∑ b : Fin M, if b < a then skewMat C a b * f a b else 0 := Finset.sum_comm
    rw [hpos, hswap]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with hlt | heq | hgt
    · simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte, add_zero]
    · subst heq; simp only [lt_irrefl, ↓reduceIte, add_zero]; unfold skewMat; ring
    · simp only [hgt, not_lt.mpr hgt.le, ↓reduceIte, zero_add]
  rw [hsym, hskew]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold symMat skewMat; ring

private lemma chenEnd_expand_coord {K M d : ℕ}
    (V : Fin M → (Fin d → ℝ) → (Fin d → ℝ))
    (J : Fin M → Fin M → (Fin d → ℝ) → (Fin d → ℝ))
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) (i : Fin d) :
    (chenEnd V ξ θ₀ - θ₀) i =
      (∑ a : Fin M, epochSum ξ a * V a θ₀ i) +
      (∑ a : Fin M, ∑ b : Fin M, epochCarry ξ a b * J a b θ₀ i) +
      chenRem V J ξ θ₀ i := by
  have htel := congrFun (chenEnd_sub_init V ξ θ₀) i
  have hfirst : (∑ t : Fin K, ∑ b : Fin M, ξ t b * V b θ₀ i) =
      ∑ a : Fin M, epochSum ξ a * V a θ₀ i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => by unfold epochSum; rw [Finset.sum_mul]
  have hsecond :
      (∑ t : Fin K, ∑ b : Fin M,
        ξ t b * (∑ a : Fin M, (∑ s : Fin K, if s < t then ξ s a else 0) * J a b θ₀ i)) =
      ∑ a : Fin M, ∑ b : Fin M, epochCarry ξ a b * J a b θ₀ i := by
    calc
      (∑ t : Fin K, ∑ b : Fin M,
          ξ t b * (∑ a : Fin M, (∑ s : Fin K, if s < t then ξ s a else 0) * J a b θ₀ i))
          = ∑ t : Fin K, ∑ b : Fin M, ∑ a : Fin M, ∑ s : Fin K,
              (if s < t then ξ s a * ξ t b else 0) * J a b θ₀ i := by
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases h : s < t
            · simp only [h, ↓reduceIte]; ring
            · simp only [h, ↓reduceIte, zero_mul, mul_zero]
      _ = ∑ a : Fin M, ∑ b : Fin M, ∑ s : Fin K, ∑ t : Fin K,
            (if s < t then ξ s a * ξ t b else 0) * J a b θ₀ i := by
            trans ∑ t : Fin K, ∑ a : Fin M, ∑ b : Fin M, ∑ s : Fin K,
              (if s < t then ξ s a * ξ t b else 0) * J a b θ₀ i
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin M, ∑ b : Fin M, epochCarry ξ a b * J a b θ₀ i := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            unfold epochCarry outerMat
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
  rw [htel, ← hfirst, ← hsecond]
  simp only [chenRem, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Discrete Chen–Holonomy Duality**:
Exact algebraic telescoping identity expanding `θ_K(ξ) - θ₀` into the first-order sum
`epochSum ξ`, the symmetric second-order carry `symMat (epochCarry ξ)`, the skew discrete
Lévy area `discreteLevyArea ξ` paired with the discrete commutator `J a b θ₀ - J b a θ₀`,
and the canonical order-`≥ 3` remainder `chenRem V J ξ θ₀`. Here `J a b θ₀` represents
the directional secant action `J_b V_a(θ₀)`. -/
theorem discrete_chen_holonomy_duality {K M d : ℕ}
    (V : Fin M → (Fin d → ℝ) → (Fin d → ℝ)) (J : Fin M → Fin M → (Fin d → ℝ) → (Fin d → ℝ))
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) :
    chenEnd V ξ θ₀ - θ₀ =
      (∑ a : Fin M, epochSum ξ a • V a θ₀) +
      (1 / 2 : ℝ) •
        (∑ a : Fin M, ∑ b : Fin M, symMat (epochCarry ξ) a b • (J b a θ₀ + J a b θ₀)) +
      (∑ a : Fin M, ∑ b : Fin M,
        if a < b then discreteLevyArea ξ a b • (J a b θ₀ - J b a θ₀) else 0) +
      chenRem V J ξ θ₀ := by
  funext i
  have hexp := chenEnd_expand_coord V J ξ θ₀ i
  have hdecomp := sym_skew_bilinear_decomp_real (epochCarry ξ) (fun a b => J a b θ₀ i)
  have hskew_apply : (∑ a : Fin M, ∑ b : Fin M,
      if a < b then discreteLevyArea ξ a b • (J a b θ₀ - J b a θ₀) else 0) i =
      ∑ a : Fin M, ∑ b : Fin M,
        if a < b then skewMat (epochCarry ξ) a b * (J a b θ₀ i - J b a θ₀ i) else 0 := by
    simp only [discreteLevyArea, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a < b
    · simp only [h, ↓reduceIte, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    · simp only [h, ↓reduceIte, Pi.zero_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hskew_apply]
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [hexp, hdecomp]

/-- General forward–reverse difference identity isolating `2 •` the skew Lévy holonomy term
plus the order-`≥ 3` remainder difference. -/
lemma chenEnd_sub_rev {K M d : ℕ}
    (V : Fin M → (Fin d → ℝ) → (Fin d → ℝ)) (J : Fin M → Fin M → (Fin d → ℝ) → (Fin d → ℝ))
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) :
    chenEnd V ξ θ₀ - chenEnd V (revSeq ξ) θ₀ =
      (2 : ℝ) • (∑ a : Fin M, ∑ b : Fin M,
        if a < b then discreteLevyArea ξ a b • (J a b θ₀ - J b a θ₀) else 0) +
      (chenRem V J ξ θ₀ - chenRem V J (revSeq ξ) θ₀) := by
  have hfwd := discrete_chen_holonomy_duality V J ξ θ₀
  have hrev := discrete_chen_holonomy_duality V J (revSeq ξ) θ₀
  have hsum : epochSum (revSeq ξ) = epochSum ξ := funext fun a => by
    unfold epochSum revSeq; exact Equiv.sum_comp Fin.revPerm (fun t => ξ t a)
  have hsym : symMat (epochCarry (revSeq ξ)) = symMat (epochCarry ξ) := funext fun a =>
    funext fun b => sym_epochCarry_perm_invariant ξ Fin.revPerm a b
  have hskew_neg : (∑ a : Fin M, ∑ b : Fin M,
      if a < b then discreteLevyArea (revSeq ξ) a b • (J a b θ₀ - J b a θ₀) else 0) =
      -(∑ a : Fin M, ∑ b : Fin M,
        if a < b then discreteLevyArea ξ a b • (J a b θ₀ - J b a θ₀) else 0) := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a < b
    · have hlevy : discreteLevyArea (revSeq ξ) a b = -discreteLevyArea ξ a b :=
        discreteLevyArea_rev_neg ξ a b
      simp only [h, ↓reduceIte]
      rw [hlevy, neg_smul]
    · simp only [h, ↓reduceIte, neg_zero]
  rw [hsum, hsym, hskew_neg] at hrev
  funext i
  have h1 := congrFun hfwd i
  have h2 := congrFun hrev i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at h1 h2 ⊢
  linarith [h1, h2]

private lemma mulVec_finset_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (M : Matrix (Fin d) (Fin d) ℝ) (f : ι → Fin d → ℝ) :
    M.mulVec (∑ j ∈ s, f j) = ∑ j ∈ s, M.mulVec (f j) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma linear_step_err_eq {K M d : ℕ}
    (A : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) (t : Fin K) (b : Fin M) :
    linearField A b (chenTraj (linearField A) ξ θ₀ t.castSucc) - linearField A b θ₀ -
      (∑ a : Fin M, (∑ s : Fin K, if s < t then ξ s a else 0) • linearJac A a b θ₀) =
    ∑ s : Fin K, ∑ r : Fin K, if r < s ∧ s < t then
      ∑ a : Fin M, ∑ c : Fin M,
        (ξ r c * ξ s a) • (A b * A a * A c).mulVec (chenTraj (linearField A) ξ θ₀ r.castSucc)
    else 0 := by
  have hdiff : linearField A b (chenTraj (linearField A) ξ θ₀ t.castSucc) - linearField A b θ₀ =
      (A b).mulVec (chenTraj (linearField A) ξ θ₀ t.castSucc - θ₀) :=
    (Matrix.mulVec_sub _ _ _).symm
  have hlin_sub :
      (∑ a : Fin M, (∑ s : Fin K, if s < t then ξ s a else 0) • linearJac A a b θ₀) =
      (A b).mulVec (∑ s : Fin K, if s < t then ∑ a : Fin M, ξ s a • (A a).mulVec θ₀ else 0) := by
    rw [mulVec_finset_sum]
    calc
      (∑ a : Fin M, (∑ s : Fin K, if s < t then ξ s a else 0) • linearJac A a b θ₀)
          = ∑ a : Fin M, ∑ s : Fin K, (if s < t then ξ s a else 0) •
              (A b).mulVec ((A a).mulVec θ₀) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun s _ => by unfold linearJac; rw [← Matrix.mulVec_mulVec]
      _ = ∑ s : Fin K, ∑ a : Fin M, (if s < t then ξ s a else 0) •
            (A b).mulVec ((A a).mulVec θ₀) := Finset.sum_comm
      _ = ∑ s : Fin K, (A b).mulVec (if s < t then
            ∑ a : Fin M, ξ s a • (A a).mulVec θ₀ else 0) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases h : s < t
            · simp only [h, ↓reduceIte, mulVec_finset_sum]
              exact Finset.sum_congr rfl fun a _ => (Matrix.mulVec_smul _ _ _).symm
            · simp only [h, ↓reduceIte, zero_smul, Finset.sum_const_zero, Matrix.mulVec_zero]
  rw [hdiff, hlin_sub, chenTraj_sub_init_lt (linearField A) ξ θ₀ t,
    ← Matrix.mulVec_sub, ← Finset.sum_sub_distrib, mulVec_finset_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hst : s < t
  · simp only [hst, ↓reduceIte]
    have hsub_s : (∑ a : Fin M, ξ s a • (A a).mulVec (chenTraj (linearField A) ξ θ₀ s.castSucc)) -
        (∑ a : Fin M, ξ s a • (A a).mulVec θ₀) =
        ∑ a : Fin M, ξ s a • (A a).mulVec (chenTraj (linearField A) ξ θ₀ s.castSucc - θ₀) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [← smul_sub, ← Matrix.mulVec_sub]
    change (A b).mulVec ((∑ a : Fin M, ξ s a • (A a).mulVec
        (chenTraj (linearField A) ξ θ₀ s.castSucc)) - ∑ a : Fin M, ξ s a • (A a).mulVec θ₀) = _
    rw [hsub_s, mulVec_finset_sum]
    simp_rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      chenTraj_sub_init_lt (linearField A) ξ θ₀ s, mulVec_finset_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hrs : r < s
    · simp only [hrs, and_self, ↓reduceIte]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mulVec_finset_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun c _ => by
        rw [linearField, Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_smul, mul_comm]
    · simp only [hrs, false_and, ↓reduceIte, Matrix.mulVec_zero, smul_zero, Finset.sum_const_zero]
  · simp only [hst, and_false, ↓reduceIte, sub_self, Matrix.mulVec_zero, Finset.sum_const_zero]

/-- For linear vector fields `V_a(θ) = A_a θ`, `chenRem` equals the exact cubic-and-higher
matrix-product sum over strictly ordered triples `r < s < t`. -/
lemma chenRem_linear_eq_cubic {K M d : ℕ}
    (A : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) :
    chenRem (linearField A) (linearJac A) ξ θ₀ =
      ∑ t : Fin K, ∑ s : Fin K, ∑ r : Fin K, if r < s ∧ s < t then
        ∑ b : Fin M, ∑ a : Fin M, ∑ c : Fin M,
          (ξ r c * ξ s a * ξ t b) •
            (A b * A a * A c).mulVec (chenTraj (linearField A) ξ θ₀ r.castSucc)
      else 0 := by
  unfold chenRem
  simp_rw [linear_step_err_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : r < s ∧ s < t
  · simp only [h.1, h.2, and_self, ↓reduceIte]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  · simp only [h, ↓reduceIte, smul_zero, Finset.sum_const_zero]

/-- For linear vector fields and `K ≤ 2` steps, `chenRem` vanishes identically. -/
lemma chenRem_linear_eq_zero_of_le_two {K M d : ℕ} (hK : K ≤ 2)
    (A : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) :
    chenRem (linearField A) (linearJac A) ξ θ₀ = 0 := by
  rw [chenRem_linear_eq_cubic]
  refine Finset.sum_eq_zero fun t _ =>
    Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun r _ => ?_
  have hnot : ¬ (r < s ∧ s < t) := by
    rintro ⟨hrs, hst⟩
    have h1 : r.val < s.val := hrs
    have h2 : s.val < t.val := hst
    have h3 : t.val < K := t.isLt
    omega
  simp only [hnot, ↓reduceIte]

/-- **Corollary 1 (Linear Vector Fields & Forward–Reverse Difference)**:
For linear vector fields `V_a(θ) = A_a θ` with `J_b V_a(θ) = (A_b * A_a) θ`:
1. `chenRem` equals the exact cubic-and-higher matrix-product sum over `r < s < t`.
2. Whenever `K ≤ 2`, `chenRem` vanishes identically.
3. `θ_K(ξ) - θ_K(rev ξ)` isolates twice the skew Lévy area paired with the matrix
   commutator `(A_b * A_a - A_a * A_b) θ₀` plus `chenRem(ξ) - chenRem(rev ξ)`.
4. Whenever `K ≤ 2`, the forward–reverse commutator identity is exact. -/
theorem discrete_chen_holonomy_linear_fields {K M d : ℕ}
    (A : Fin M → Matrix (Fin d) (Fin d) ℝ)
    (ξ : Fin K → Fin M → ℝ) (θ₀ : Fin d → ℝ) :
    chenRem (linearField A) (linearJac A) ξ θ₀ =
      (∑ t : Fin K, ∑ s : Fin K, ∑ r : Fin K,
        if r < s ∧ s < t then
          ∑ b : Fin M, ∑ a : Fin M, ∑ c : Fin M,
            (ξ r c * ξ s a * ξ t b) •
              (A b * A a * A c).mulVec (chenTraj (linearField A) ξ θ₀ r.castSucc)
        else 0) ∧
    (K ≤ 2 → chenRem (linearField A) (linearJac A) ξ θ₀ = 0) ∧
    (chenEnd (linearField A) ξ θ₀ - chenEnd (linearField A) (revSeq ξ) θ₀ =
      (2 : ℝ) •
        (∑ a : Fin M, ∑ b : Fin M,
          if a < b then discreteLevyArea ξ a b • (A b * A a - A a * A b).mulVec θ₀ else 0) +
      (chenRem (linearField A) (linearJac A) ξ θ₀ -
        chenRem (linearField A) (linearJac A) (revSeq ξ) θ₀)) ∧
    (K ≤ 2 →
      chenEnd (linearField A) ξ θ₀ - chenEnd (linearField A) (revSeq ξ) θ₀ =
        (2 : ℝ) •
          (∑ a : Fin M, ∑ b : Fin M,
            if a < b then discreteLevyArea ξ a b • (A b * A a - A a * A b).mulVec θ₀ else 0)) := by
  have hfr : chenEnd (linearField A) ξ θ₀ - chenEnd (linearField A) (revSeq ξ) θ₀ =
      (2 : ℝ) • (∑ a : Fin M, ∑ b : Fin M,
        if a < b then discreteLevyArea ξ a b • (A b * A a - A a * A b).mulVec θ₀ else 0) +
      (chenRem (linearField A) (linearJac A) ξ θ₀ -
        chenRem (linearField A) (linearJac A) (revSeq ξ) θ₀) := by
    have h := chenEnd_sub_rev (linearField A) (linearJac A) ξ θ₀
    have hcomm : ∀ a b : Fin M,
        linearJac A a b θ₀ - linearJac A b a θ₀ = (A b * A a - A a * A b).mulVec θ₀ :=
      fun a b => (Matrix.sub_mulVec (A b * A a) (A a * A b) θ₀).symm
    simp_rw [hcomm] at h
    exact h
  refine ⟨chenRem_linear_eq_cubic A ξ θ₀,
    fun hK => chenRem_linear_eq_zero_of_le_two hK A ξ θ₀, hfr, fun hK => ?_⟩
  rw [hfr, chenRem_linear_eq_zero_of_le_two hK A ξ θ₀,
    chenRem_linear_eq_zero_of_le_two hK A (revSeq ξ) θ₀, sub_self, add_zero]

end
end
end Paper.Library.LimitPurged.DiscreteChenHolonomy
