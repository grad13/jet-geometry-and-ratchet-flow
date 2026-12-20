module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.HarmonicLaplacian.DataAndPackets.HighDimPacketDefs
public import Paper.Chapters.Ch14_CrossHessianSpectralDepth.SpectrogramStaircaseDichotomy
import Mathlib.Tactic

/-!
# `Paper.Chapters.Ch16b_DimensionalCollapse.SpectralSearchCollapse`

1. Pure combinatorial barrier `(d / k)^k ≤ C(d, k)` and `k`-subset Walsh-parity orthogonality on `{±1}^d`.
2. Exact off-by-one-free adaptive probe lower bounds (`hitProb ≤ T / M_0`, `estProb ≤ (T + 1) / M_0`,
   randomized extension, `k`-parity instantiation, and concrete `d = 3, k = 2, T = 1 → 2/3 > 1/2` witness).
3. Zero-enumeration `t = 0` alignment & multiclass staircase composing `spectrogram_staircase_vs_corner_dichotomy`.
-/

namespace Paper.Chapters.Ch16b_DimensionalCollapse.SpectralSearchCollapse

open Paper.Library.HarmonicLaplacian.DataAndPackets.HighDimPacketDefs
open Paper.Library.CoherentFitting.SpectralAndHinges.SpectrogramGrid
open Paper.Chapters.Ch14_CrossHessianSpectralDepth.SpectrogramStaircaseDichotomy
open scoped BigOperators Classical

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Combinatorial `(d / k)^k ≤ C(d, k)` & `k`-Subset Parity Orthogonality -/

/-- Exact natural-number binomial lower bound `d ^ k ≤ k ^ k * C(d, k)` for `k ≤ d`. -/
lemma pow_le_pow_mul_choose {d k : ℕ} (hkd : k ≤ d) : d ^ k ≤ k ^ k * Nat.choose d k := by
  have hterm : ∀ i ∈ Finset.range k, d * (k - i) ≤ k * (d - i) := fun i _ => by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_comm k d]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right i hkd) (d * k)
  have hprod : ∏ i ∈ Finset.range k, (d * (k - i)) ≤ ∏ i ∈ Finset.range k, (k * (d - i)) :=
    Finset.prod_le_prod hterm
  have hlhs : ∏ i ∈ Finset.range k, (d * (k - i)) = d ^ k * Nat.factorial k := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have hrhs : ∏ i ∈ Finset.range k, (k * (d - i)) = k ^ k * (Nat.choose d k * Nat.factorial k) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.mul_comm (Nat.factorial k)]
  rw [hlhs, hrhs, ← Nat.mul_assoc] at hprod
  exact Nat.le_of_mul_le_mul_right hprod (Nat.factorial_pos k)

/-- Real-valued combinatorial barrier `(d / k)^k ≤ C(d, k)` for `0 < k ≤ d`. -/
theorem div_pow_le_choose {d k : ℕ} (hk : 0 < k) (hkd : k ≤ d) :
    ((d : ℝ) / (k : ℝ)) ^ k ≤ (Nat.choose d k : ℝ) := by
  have hpow_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hk) k
  rw [div_pow, div_le_iff₀ hpow_pos, mul_comm (Nat.choose d k : ℝ)]
  exact_mod_cast pow_le_pow_mul_choose hkd

/-- `S`-subset Walsh-Fourier parity `χ_S(x) = ∏_{a ∈ S} sgnBool (x a)` on `{±1}^d`. -/
def subsetParity {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) : ℝ :=
  ∏ a ∈ S, sgnBool (x a)

lemma subsetParity_univ {d : ℕ} (x : Fin d → Bool) : subsetParity Finset.univ x = boolParity x := rfl

lemma subsetParity_sq {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) : (subsetParity S x) ^ 2 = 1 := by
  rw [sq]; unfold subsetParity; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun a _ => by cases x a <;> norm_num [sgnBool]

lemma subsetParity_singleton {d : ℕ} (a : Fin d) (x : Fin d → Bool) :
    subsetParity {a} x = sgnBool (x a) := by simp [subsetParity]

lemma subsetParity_flipAt {d : ℕ} (S : Finset (Fin d)) (b : Fin d) (x : Fin d → Bool) :
    subsetParity S (flipAt b x) = if b ∈ S then -subsetParity S x else subsetParity S x := by
  unfold subsetParity
  by_cases hb : b ∈ S
  · simp only [hb, ↓reduceIte]
    rw [← Finset.mul_prod_erase S _ hb, ← Finset.mul_prod_erase S _ hb]
    have hhead : sgnBool (flipAt b x b) = -sgnBool (x b) := by
      change sgnBool (if b = b then !(x b) else x b) = -sgnBool (x b)
      simp only [↓reduceIte]; cases x b <;> norm_num [sgnBool]
    have htail : ∏ i ∈ S.erase b, sgnBool (flipAt b x i) = ∏ i ∈ S.erase b, sgnBool (x i) :=
      Finset.prod_congr rfl fun i hi => by
        change sgnBool (if i = b then !(x i) else x i) = sgnBool (x i)
        simp [(Finset.mem_erase.mp hi).1]
    rw [hhead, htail]; ring
  · simp only [hb, ↓reduceIte]
    exact Finset.prod_congr rfl fun i hi => by
      have hne : i ≠ b := fun h => hb (h ▸ hi)
      change sgnBool (if i = b then !(x i) else x i) = sgnBool (x i); simp [hne]

lemma sum_subsetParity_mul {d : ℕ} (S T : Finset (Fin d)) :
    ∑ x : Fin d → Bool, subsetParity S x * subsetParity T x = if S = T then (2 : ℝ) ^ d else 0 := by
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte, ← sq, subsetParity_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hST, ↓reduceIte]
    have hex : ∃ b : Fin d, (b ∈ S ∧ b ∉ T) ∨ (b ∉ S ∧ b ∈ T) := by
      by_contra hall; push Not at hall
      exact hST (Finset.ext fun b => ⟨(hall b).1, fun hb => by_contra fun hn => (hall b).2 hn hb⟩)
    obtain ⟨b, hb⟩ := hex
    have hcomp := Equiv.sum_comp (flipAt b) (fun x => subsetParity S x * subsetParity T x)
    have hneg : ∑ x : Fin d → Bool, subsetParity S (flipAt b x) * subsetParity T (flipAt b x) =
        -(∑ x : Fin d → Bool, subsetParity S x * subsetParity T x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [subsetParity_flipAt, subsetParity_flipAt]
      rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    linarith

/-- Exact Walsh-Fourier orthonormality on `{±1}^d` (all `2^d` subsets, including all `C(d, k)` `k`-subsets). -/
theorem subsetParity_orthonormal {d : ℕ} (S T : Finset (Fin d)) :
    ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, subsetParity S x * subsetParity T x =
      if S = T then 1 else 0 := by
  rw [sum_subsetParity_mul]
  split_ifs
  · exact inv_mul_cancel₀ (pow_ne_zero d (by norm_num))
  · exact mul_zero _

/-- Exact `k`-subset (`2 ≤ |S|`) parity orthogonality & `L²` floor `≥ 1` against every additive
function `F x = C0 + ∑ a, f a (x a)` on `{±1}^d`. -/
theorem subsetParity_additive_obstruction {d : ℕ} {S : Finset (Fin d)} (hS : 2 ≤ S.card)
    (C0 : ℝ) (f : Fin d → Bool → ℝ) :
    let F : (Fin d → Bool) → ℝ := fun x => C0 + ∑ a : Fin d, f a (x a)
    ∑ x : Fin d → Bool, subsetParity S x * F x = 0 ∧
    ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (subsetParity S x - F x) ^ 2 =
      1 + ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (F x) ^ 2 ∧
    1 ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (subsetParity S x - F x) ^ 2 := by
  intro F
  have hcoord : ∀ (a : Fin d) (g : Bool → ℝ), ∑ x : Fin d → Bool, subsetParity S x * g (x a) = 0 := by
    intro a g
    have hcard : 0 < (S.erase a).card := by have := Finset.pred_card_le_card_erase (s := S) (a := a); omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
    have hcomp := Equiv.sum_comp (flipAt b) (fun x => subsetParity S x * g (x a))
    have hneg : ∑ x : Fin d → Bool, subsetParity S (flipAt b x) * g ((flipAt b x) a) =
        -(∑ x : Fin d → Bool, subsetParity S x * g (x a)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hxa : (flipAt b x) a = x a := by change (if a = b then !(x a) else x a) = x a; simp [hba.symm]
      rw [subsetParity_flipAt, ite_eq_left_iff.mpr fun h => (h hbS).elim, hxa, neg_mul]
    linarith
  have hd_pos : 0 < d := by obtain ⟨a, _⟩ := Finset.card_pos.mp (by omega : 0 < S.card); exact Fin.pos a
  have hzero : ∑ x : Fin d → Bool, subsetParity S x * F x = 0 := by
    have h0 := hcoord ⟨0, hd_pos⟩ (fun _ => C0)
    simp_rw [show ∀ x : Fin d → Bool, subsetParity S x * F x =
        subsetParity S x * C0 + ∑ a : Fin d, subsetParity S x * f a (x a) from
      fun x => by dsimp [F]; rw [mul_add, Finset.mul_sum], Finset.sum_add_distrib, h0, zero_add]
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun a _ => hcoord a (f a)
  have hsum_one : ∑ _x : Fin d → Bool, (1 : ℝ) = (2 : ℝ) ^ d := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hexp : ∑ x : Fin d → Bool, (subsetParity S x - F x) ^ 2 =
      (2 : ℝ) ^ d - 2 * ∑ x : Fin d → Bool, subsetParity S x * F x + ∑ x : Fin d → Bool, (F x) ^ 2 := by
    simp_rw [show ∀ x : Fin d → Bool, (subsetParity S x - F x) ^ 2 =
        1 - 2 * (subsetParity S x * F x) + (F x) ^ 2 from fun x => by have := subsetParity_sq S x; nlinarith,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_one]
  have hid : ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (subsetParity S x - F x) ^ 2 =
      1 + ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (F x) ^ 2 := by
    rw [hexp, hzero, mul_zero, sub_zero, mul_add, inv_mul_cancel₀ (pow_ne_zero d (by norm_num))]
  have hsq : 0 ≤ ∑ x : Fin d → Bool, (F x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg (F x)
  exact ⟨hzero, hid, by linarith [mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d)) hsq]⟩

/-! ## Section 2 — Exact Off-by-One-Free Adaptive Probe Lower Bounds & Sharpness -/

/-- Prefix transcript `(ans_0, ..., ans_{t-1})` generated by an adaptive query strategy
`query : (t : Fin T) → (Fin t → Ans) → Q` interacting with `oracle : Q → Ans`. -/
def runTranscript {Q Ans : Type*} {T : ℕ} (query : (t : Fin T) → (Fin t → Ans) → Q)
    (oracle : Q → Ans) : (t : ℕ) → t ≤ T → (Fin t → Ans)
  | 0, _ => Fin.elim0
  | t + 1, ht =>
    let prev := runTranscript query oracle t (Nat.le_of_succ_le ht)
    let q_t := query ⟨t, ht⟩ prev
    fun i => if h : i.val < t then prev ⟨i.val, h⟩ else oracle q_t

/-- Query issued at round `t : Fin T` by adaptive strategy `query` against `oracle`. -/
def runQuery {Q Ans : Type*} {T : ℕ} (query : (t : Fin T) → (Fin t → Ans) → Q)
    (oracle : Q → Ans) (t : Fin T) : Q :=
  query t (runTranscript query oracle t.val t.isLt.le)

/-- Final estimator output `Ŝ` after `T` adaptive queries against `oracle`. -/
def runEstimate {Q Ans : Type*} {T : ℕ} (query : (t : Fin T) → (Fin t → Ans) → Q)
    (estimate : (Fin T → Ans) → Q) (oracle : Q → Ans) : Q :=
  estimate (runTranscript query oracle T le_rfl)

/-- Predicate that adaptive `T`-query strategy `query` hits `target` against `oracle`. -/
def hitsTarget {Q Ans : Type*} {T : ℕ} (query : (t : Fin T) → (Fin t → Ans) → Q)
    (oracle : Q → Ans) (target : Q) : Prop :=
  ∃ t : Fin T, runQuery query oracle t = target

/-- Uniform hitting probability over hypothesis set `ℋ` during `T` adaptive queries. -/
def hitProb {Q Ans : Type*} {T : ℕ} (ℋ : Finset Q) (query : (t : Fin T) → (Fin t → Ans) → Q)
    (oracle : Q → Q → Ans) : ℝ :=
  ((ℋ.filter (fun s => hitsTarget query (oracle s) s)).card : ℝ) / (ℋ.card : ℝ)

/-- Uniform final-estimator success probability `ℙ_{S^* ~ Unif(ℋ)}[Ŝ(S^*) = S^*]`. -/
def estProb {Q Ans : Type*} [DecidableEq Q] {T : ℕ} (ℋ : Finset Q)
    (query : (t : Fin T) → (Fin t → Ans) → Q) (estimate : (Fin T → Ans) → Q)
    (oracle : Q → Q → Ans) : ℝ :=
  ((ℋ.filter (fun s => runEstimate query estimate (oracle s) = s)).card : ℝ) / (ℋ.card : ℝ)

/-- All-miss transcript invariance: if `s` is never queried along `nullAns`, then the full
`T`-round transcript against `oracle s` coincides identically with the `nullAns` transcript. -/
lemma all_miss_transcript_eq {Q Ans : Type*} {T : ℕ} (query : (t : Fin T) → (Fin t → Ans) → Q)
    (oracle : Q → Q → Ans) (nullAns : Q → Ans) (s : Q)
    (hnull : ∀ q : Q, q ≠ s → oracle s q = nullAns q)
    (hmiss : ∀ t : Fin T, runQuery query nullAns t ≠ s) :
    ∀ (t : ℕ) (ht : t ≤ T), runTranscript query (oracle s) t ht = runTranscript query nullAns t ht := by
  intro t; induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hprev := ih (Nat.le_of_succ_le ht)
    have hq_ne : query ⟨t, ht⟩ (runTranscript query nullAns t (Nat.le_of_succ_le ht)) ≠ s := hmiss ⟨t, ht⟩
    funext i; simp only [runTranscript]
    split_ifs with hi
    · exact congrFun hprev ⟨i.val, hi⟩
    · rw [hprev]; exact hnull _ hq_ne

/-- **Exact Off-by-One-Free Adaptive Probe Lower Bounds**:
For any nonempty finite `ℋ` (`M_0 = ℋ.card`), blind-on-miss oracle (`q ≠ s → oracle s q = nullAns q`),
and deterministic adaptive `T`-query strategy `(query, estimate)`:
1. `hitProb ≤ T / M_0` (`> 1/2 → T > M_0 / 2`);
2. `estProb ≤ (T + 1) / M_0` (`> 1/2 → T > M_0 / 2 - 1`). -/
theorem adaptive_probe_exact_bounds {Q Ans : Type*} [DecidableEq Q] {T : ℕ}
    (ℋ : Finset Q) (hℋ : 0 < ℋ.card) (query : (t : Fin T) → (Fin t → Ans) → Q)
    (estimate : (Fin T → Ans) → Q) (oracle : Q → Q → Ans) (nullAns : Q → Ans)
    (hnull : ∀ s ∈ ℋ, ∀ q : Q, q ≠ s → oracle s q = nullAns q) :
    hitProb ℋ query oracle ≤ (T : ℝ) / (ℋ.card : ℝ) ∧
    ((1 / 2 : ℝ) < hitProb ℋ query oracle → (ℋ.card : ℝ) / 2 < (T : ℝ)) ∧
    estProb ℋ query estimate oracle ≤ ((T : ℝ) + 1) / (ℋ.card : ℝ) ∧
    ((1 / 2 : ℝ) < estProb ℋ query estimate oracle → (ℋ.card : ℝ) / 2 - 1 < (T : ℝ)) := by
  set hitSet : Finset Q := Finset.univ.image (runQuery query nullAns)
  set estSet : Finset Q := insert (runEstimate query estimate nullAns) hitSet
  have hM_pos : (0 : ℝ) < (ℋ.card : ℝ) := Nat.cast_pos.mpr hℋ
  have hhit_sub : ℋ.filter (fun s => hitsTarget query (oracle s) s) ⊆ hitSet := by
    intro s hs; obtain ⟨hsℋ, ⟨t, ht⟩⟩ := Finset.mem_filter.mp hs; by_contra hnot
    have hmiss : ∀ u : Fin T, runQuery query nullAns u ≠ s := fun u heq =>
      hnot (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, heq⟩)
    have hq_eq : runQuery query (oracle s) t = runQuery query nullAns t := by
      unfold runQuery; rw [all_miss_transcript_eq query oracle nullAns s (hnull s hsℋ) hmiss t.val t.isLt.le]
    exact hmiss t (hq_eq.symm.trans ht)
  have hest_sub : ℋ.filter (fun s => runEstimate query estimate (oracle s) = s) ⊆ estSet := by
    intro s hs; obtain ⟨hsℋ, hest⟩ := Finset.mem_filter.mp hs; by_contra hnot
    have hnot_est : runEstimate query estimate nullAns ≠ s := fun heq => hnot (Finset.mem_insert.mpr (Or.inl heq.symm))
    have hmiss : ∀ u : Fin T, runQuery query nullAns u ≠ s := fun u heq =>
      hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, heq⟩)))
    have hest_eq : runEstimate query estimate (oracle s) = runEstimate query estimate nullAns := by
      unfold runEstimate; rw [all_miss_transcript_eq query oracle nullAns s (hnull s hsℋ) hmiss T le_rfl]
    exact hnot_est (hest_eq.symm.trans hest)
  have hhit_card : (ℋ.filter (fun s => hitsTarget query (oracle s) s)).card ≤ T :=
    (Finset.card_le_card hhit_sub).trans (Finset.card_image_le.trans (by simp [Fintype.card_fin]))
  have hest_card : (ℋ.filter (fun s => runEstimate query estimate (oracle s) = s)).card ≤ T + 1 :=
    (Finset.card_le_card hest_sub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans (by simp [Fintype.card_fin])) 1))
  have hhit_prob : hitProb ℋ query oracle ≤ (T : ℝ) / (ℋ.card : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hhit_card) hM_pos.le
  have hest_prob : estProb ℋ query estimate oracle ≤ ((T : ℝ) + 1) / (ℋ.card : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hest_card) hM_pos.le
  refine ⟨hhit_prob, fun hgt => ?_, hest_prob, fun hgt => ?_⟩
  · linarith [(lt_div_iff₀ hM_pos).mp (lt_of_lt_of_le hgt hhit_prob)]
  · linarith [(lt_div_iff₀ hM_pos).mp (lt_of_lt_of_le hgt hest_prob)]

/-- Randomized adaptive probe extension: averaging over any finite strategy distribution `P_alg`
preserves both exact ceilings `T / M_0` and `(T + 1) / M_0`. -/
theorem randomized_adaptive_probe_exact_bounds {Ω Q Ans : Type*} [Fintype Ω] [DecidableEq Q] {T : ℕ}
    (ℋ : Finset Q) (hℋ : 0 < ℋ.card) (P_alg : Ω → ℝ)
    (hP_nn : ∀ ω : Ω, 0 ≤ P_alg ω) (hP_sum : ∑ ω : Ω, P_alg ω = 1)
    (query : Ω → (t : Fin T) → (Fin t → Ans) → Q) (estimate : Ω → (Fin T → Ans) → Q)
    (oracle : Q → Q → Ans) (nullAns : Q → Ans)
    (hnull : ∀ s ∈ ℋ, ∀ q : Q, q ≠ s → oracle s q = nullAns q) :
    (∑ ω : Ω, P_alg ω * hitProb ℋ (query ω) oracle) ≤ (T : ℝ) / (ℋ.card : ℝ) ∧
    (∑ ω : Ω, P_alg ω * estProb ℋ (query ω) (estimate ω) oracle) ≤ ((T : ℝ) + 1) / (ℋ.card : ℝ) := by
  refine ⟨?_, ?_⟩
  · calc ∑ ω : Ω, P_alg ω * hitProb ℋ (query ω) oracle
        ≤ ∑ ω : Ω, P_alg ω * ((T : ℝ) / (ℋ.card : ℝ)) := Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left
            (adaptive_probe_exact_bounds ℋ hℋ (query ω) (estimate ω) oracle nullAns hnull).1 (hP_nn ω)
      _ = (T : ℝ) / (ℋ.card : ℝ) := by rw [← Finset.sum_mul, hP_sum, one_mul]
  · calc ∑ ω : Ω, P_alg ω * estProb ℋ (query ω) (estimate ω) oracle
        ≤ ∑ ω : Ω, P_alg ω * (((T : ℝ) + 1) / (ℋ.card : ℝ)) := Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left
            (adaptive_probe_exact_bounds ℋ hℋ (query ω) (estimate ω) oracle nullAns hnull).2.2.1 (hP_nn ω)
      _ = ((T : ℝ) + 1) / (ℋ.card : ℝ) := by rw [← Finset.sum_mul, hP_sum, one_mul]

/-- Exact Walsh-Fourier correlation oracle `⟨χ_S, χ_q⟩_{Unif({±1}^d)} = 1_{q = S}`. -/
def walshOracle {d : ℕ} (S q : Finset (Fin d)) : ℝ :=
  ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, subsetParity S x * subsetParity q x

/-- **Spectral Search Collapse for `k`-Subset Parities (`1 ≤ k ≤ d`)**:
Composes `div_pow_le_choose`, `subsetParity_orthonormal`, and `adaptive_probe_exact_bounds`
on `ℋ_k = powersetCard k univ` (`M_0 = C(d, k) ≥ (d / k)^k`) against `walshOracle`. -/
theorem k_parity_adaptive_search_collapse {d k T : ℕ} (hk : 0 < k) (hkd : k ≤ d)
    (query : (t : Fin T) → (Fin t → ℝ) → Finset (Fin d))
    (estimate : (Fin T → ℝ) → Finset (Fin d)) :
    let ℋ := (Finset.univ : Finset (Fin d)).powersetCard k
    let M₀ : ℝ := (Nat.choose d k : ℝ)
    ((d : ℝ) / (k : ℝ)) ^ k ≤ M₀ ∧
    hitProb ℋ query walshOracle ≤ (T : ℝ) / M₀ ∧
    ((1 / 2 : ℝ) < hitProb ℋ query walshOracle → ((d : ℝ) / (k : ℝ)) ^ k / 2 < (T : ℝ)) ∧
    estProb ℋ query estimate walshOracle ≤ ((T : ℝ) + 1) / M₀ ∧
    ((1 / 2 : ℝ) < estProb ℋ query estimate walshOracle → ((d : ℝ) / (k : ℝ)) ^ k / 2 - 1 < (T : ℝ)) := by
  intro ℋ M₀
  have hcard : ℋ.card = Nat.choose d k := by simp [ℋ, Finset.card_powersetCard, Fintype.card_fin]
  have hpos : 0 < ℋ.card := hcard ▸ Nat.choose_pos hkd
  have hnull : ∀ s ∈ ℋ, ∀ q : Finset (Fin d), q ≠ s → walshOracle s q = 0 := fun s _ q hne => by
    unfold walshOracle; rw [subsetParity_orthonormal]; simp [hne.symm]
  have hbd := adaptive_probe_exact_bounds ℋ hpos query estimate walshOracle (fun _ => 0) hnull
  have hcomb : ((d : ℝ) / (k : ℝ)) ^ k ≤ M₀ := div_pow_le_choose hk hkd
  rw [hcard] at hbd
  exact ⟨hcomb, hbd.1, fun hgt => lt_of_le_of_lt (by linarith) (hbd.2.1 hgt),
    hbd.2.2.1, fun hgt => lt_of_le_of_lt (by linarith) (hbd.2.2.2 hgt)⟩

/-- Concrete `1`-query adaptive strategy on `Fin 3`: query `{0, 1}` and guess `{0, 2}` on miss. -/
def witnessQuery32 : (t : Fin 1) → (Fin t → ℝ) → Finset (Fin 3) := fun _ _ => {0, 1}
def witnessEst32 : (Fin 1 → ℝ) → Finset (Fin 3) := fun tr =>
  if tr ⟨0, by omega⟩ = 1 then {0, 1} else {0, 2}

/-- **Concrete Sharpness Witness (`d = 3, k = 2, T = 1 → estProb = 2/3 > 1/2`)**:
Exact tightness of `hitProb ≤ T / M_0` (`1/3`) and `estProb ≤ (T + 1) / M_0` (`2/3 > 1/2`),
with `T = 1 ≤ M_0 / 2 = 3/2` yet `T = 1 > M_0 / 2 - 1 = 1/2`. -/
theorem adaptive_est_sharpness_witness_d3_k2_T1 :
    let ℋ := (Finset.univ : Finset (Fin 3)).powersetCard 2
    ℋ.card = 3 ∧ hitProb ℋ witnessQuery32 walshOracle = 1 / 3 ∧
    estProb ℋ witnessQuery32 witnessEst32 walshOracle = 2 / 3 ∧
    (1 / 2 : ℝ) < estProb ℋ witnessQuery32 witnessEst32 walshOracle ∧
    (1 : ℝ) ≤ (ℋ.card : ℝ) / 2 ∧ (ℋ.card : ℝ) / 2 - 1 < (1 : ℝ) := by
  intro ℋ
  set S₀ : Finset (Fin 3) := {0, 1}; set S₁ : Finset (Fin 3) := {0, 2}; set S₂ : Finset (Fin 3) := {1, 2}
  have hℋ_eq : ℋ = {S₀, S₁, S₂} := by decide
  have hcard : ℋ.card = 3 := by rw [hℋ_eq]; decide
  have hhit_iff : ∀ s : Finset (Fin 3), hitsTarget witnessQuery32 (walshOracle s) s ↔ s = S₀ := fun s => by
    unfold hitsTarget; constructor
    · rintro ⟨t, ht⟩; have ht0 : t = ⟨0, by omega⟩ := Subsingleton.elim _ _; rw [ht0] at ht; exact ht.symm
    · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
  have hest_eval : ∀ s : Finset (Fin 3),
      runEstimate witnessQuery32 witnessEst32 (walshOracle s) = if s = S₀ then S₀ else S₁ := fun s => by
    have hval : runTranscript witnessQuery32 (walshOracle s) 1 le_rfl ⟨0, by omega⟩ = walshOracle s S₀ := rfl
    change (if runTranscript witnessQuery32 (walshOracle s) 1 le_rfl ⟨0, by omega⟩ = 1 then S₀ else S₁) = _
    rw [hval, walshOracle, subsetParity_orthonormal]
    by_cases hs : s = S₀ <;> simp [hs]
  have hhit_card : (ℋ.filter (fun s => hitsTarget witnessQuery32 (walshOracle s) s)).card = 1 := by
    have hf : ℋ.filter (fun s => hitsTarget witnessQuery32 (walshOracle s) s) = {S₀} := by
      ext s; simp only [Finset.mem_filter, hhit_iff, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ by rw [hℋ_eq]; simp, h⟩⟩
    rw [hf, Finset.card_singleton]
  have hest_card : (ℋ.filter (fun s => runEstimate witnessQuery32 witnessEst32 (walshOracle s) = s)).card = 2 := by
    have hf : ℋ.filter (fun s => runEstimate witnessQuery32 witnessEst32 (walshOracle s) = s) = {S₀, S₁} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hest_eval]
      constructor
      · intro ⟨_, heq⟩; by_cases hs : s = S₀
        · exact Or.inl hs
        · simp only [hs, ↓reduceIte] at heq; exact Or.inr heq.symm
      · intro hor; rcases hor with rfl | rfl
        · exact ⟨by rw [hℋ_eq]; simp, by simp⟩
        · exact ⟨by rw [hℋ_eq]; simp, by simp [show S₁ ≠ S₀ by decide]⟩
    rw [hf]; decide
  have hhit_p : hitProb ℋ witnessQuery32 walshOracle = 1 / 3 := by
    unfold hitProb; rw [hhit_card, hcard]; norm_num
  have hest_p : estProb ℋ witnessQuery32 witnessEst32 walshOracle = 2 / 3 := by
    unfold estProb; rw [hest_card, hcard]; norm_num
  refine ⟨hcard, hhit_p, hest_p, by linarith, ?_, ?_⟩ <;> rw [hcard] <;> norm_num

/-! ## Section 3 — Zero-Enumeration `t = 0` Alignment & Multiclass Staircase Dichotomy -/

/-- **Zero-Enumeration `t = 0` Alignment vs. `k ≥ 2` Blindness**:
At `k = 1` (`S = {a_star}`), the `t = 0` coordinate correlation vector equals `e_{a_star}` (`0`
enumeration queries!); for every `k ≥ 2` (`2 ≤ S.card`), all `d` coordinate correlations vanish. -/
theorem zero_enumeration_t0_alignment_dichotomy {d : ℕ} :
    (∀ a_star a : Fin d,
      ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, subsetParity {a_star} x * sgnBool (x a) =
        if a = a_star then 1 else 0) ∧
    (∀ S : Finset (Fin d), 2 ≤ S.card → ∀ a : Fin d,
      ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, subsetParity S x * sgnBool (x a) = 0) := by
  refine ⟨fun a_star a => ?_, fun S hS a => ?_⟩
  · simp_rw [← subsetParity_singleton a]; rw [subsetParity_orthonormal]
    by_cases h : a = a_star
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp_rw [← subsetParity_singleton a]; rw [subsetParity_orthonormal]
    have hne : S ≠ {a} := fun heq => by
      have hc : S.card = 1 := by rw [heq, Finset.card_singleton]
      omega
    simp [hne]

/-- Dimension-free polynomial bound `T K ≤ K * ⌈γ₀ / (η β_min / 2)⌉₊` under `β_min ≤ β_s s`. -/
lemma stageHittingTime_le_of_beta_min {K : ℕ} {γ₀ η β_min : ℝ} {β_s : Fin K → ℝ}
    (hγ₀ : 0 < γ₀) (hη : 0 < η) (hβ_min : 0 < β_min) (hβ_lb : ∀ s : Fin K, β_min ≤ β_s s) :
    ∀ n : ℕ, n ≤ K → stageHittingTime γ₀ η β_s n ≤ n * Nat.ceil (γ₀ / (η * (β_min / 2))) := by
  intro n; induction n with
  | zero => intro _; simp [stageHittingTime]
  | succ n ih =>
    intro hn
    have hn_lt : n < K := Nat.lt_of_succ_le hn
    let s : Fin K := ⟨n, hn_lt⟩
    rw [stageHittingTime_succ γ₀ η β_s s, Nat.succ_mul]
    have hhalf : β_min / 2 ≤ β_s s / 2 := div_le_div_of_nonneg_right (hβ_lb s) (by norm_num)
    have hdiv := div_le_div_of_nonneg_left hγ₀.le (mul_pos hη (half_pos hβ_min))
      (mul_le_mul_of_nonneg_left hhalf hη.le)
    exact Nat.add_le_add (ih (Nat.le_of_lt hn_lt)) (Nat.ceil_mono hdiv)

/-- **Zero-Enumeration Multiclass Staircase vs. `k ≥ 2` Parity Corner Collapse**:
Derives `β_parity s = 0` for any `K` additive probes against `k ≥ 2` parity `S`, bounds
`T K ≤ K * ⌈γ₀ / (η β_min / 2)⌉₊` independently of `C(d, k) ≥ (d / k)^k`, and composes
`spectrogram_staircase_vs_corner_dichotomy` with zero duplication. -/
theorem zero_enum_staircase_vs_parity_collapse
    {d K m_batch T_mem : ℕ} {S : Finset (Fin d)} (hS : 2 ≤ S.card)
    (C0_probe : Fin K → ℝ) (f_probe : Fin K → Fin d → Bool → ℝ)
    {γ₀ η β_min E_low_tot D_high_tot lam_high L_g δ_tube γ_mem δ_mem_leak E_tot Δ_mem ε_leak : ℝ}
    (β_s : Fin K → ℝ) (E_spec E_rand E_rand_leaky : ℕ → Fin (K + 1) → Fin (K + 1) → ℝ)
    (m_stage_struct m_stage_rand : Fin K → ℕ → ℝ) (m_noisy_struct m_noisy_rand : ℕ → ℝ)
    (hγ₀ : 0 < γ₀) (hη : 0 < η) (hγ_mem : 0 < γ_mem)
    (hβ_min : 0 < β_min) (hβ_lb : ∀ s : Fin K, β_min ≤ β_s s)
    (hT_mem_sep : stageHittingTime γ₀ η β_s K < T_mem)
    (hE_spec_nn : ∀ t : ℕ, ∀ s' r' : Fin (K + 1), 0 ≤ E_spec t s' r')
    (hQII_res : ∀ s : Fin K, ∀ t : ℕ, stageHittingTime γ₀ η β_s s.val ≤ t →
      t < stageHittingTime γ₀ η β_s (s.val + 1) → β_s s ^ 2 ≤ E_spec t s.castSucc s.castSucc)
    (hQI_bound : ∀ s : Fin K, ∀ t : ℕ, stageHittingTime γ₀ η β_s s.val ≤ t →
      t < stageHittingTime γ₀ η β_s (s.val + 1) →
      quadILowSum (E_spec t) s ≤ Real.exp (-2 * γ₀) * E_low_tot)
    (hQIII_bound : ∀ s : Fin K, ∀ t : ℕ, stageHittingTime γ₀ η β_s s.val ≤ t →
      t < stageHittingTime γ₀ η β_s (s.val + 1) →
      quadIIIHighDataSum (E_spec t) s ≤ D_high_tot / (lam_high * (m_batch : ℝ)))
    (hQIV_bound : ∀ s : Fin K, ∀ t : ℕ, stageHittingTime γ₀ η β_s s.val ≤ t →
      t < stageHittingTime γ₀ η β_s (s.val + 1) →
      quadIVHighParamSum (E_spec t) s ≤ L_g ^ 2 * δ_tube ^ 2)
    (hdom_gap : ∀ s : Fin K, Real.exp (-2 * γ₀) * E_low_tot +
      D_high_tot / (lam_high * (m_batch : ℝ)) + L_g ^ 2 * δ_tube ^ 2 < β_s s ^ 2)
    (hm_struct_entry : ∀ s : Fin K, 0 ≤ m_stage_struct s (stageHittingTime γ₀ η β_s s.val))
    (hm_struct_gain : ∀ s : Fin K, ∀ t : ℕ, stageHittingTime γ₀ η β_s s.val ≤ t →
      t < stageHittingTime γ₀ η β_s (s.val + 1) →
      m_stage_struct s t + η * (β_s s / 2) ≤ m_stage_struct s (t + 1))
    (hm_struct_freeze : ∀ s : Fin K, ∀ t : ℕ,
      stageHittingTime γ₀ η β_s (s.val + 1) ≤ t → m_stage_struct s t ≤ m_stage_struct s (t + 1))
    (hδ_mem_nn : 0 ≤ δ_mem_leak) (hnoisy_struct_init : m_noisy_struct 0 = 0)
    (hnoisy_struct_step : ∀ t : ℕ, t < stageHittingTime γ₀ η β_s K →
      m_noisy_struct (t + 1) ≤ m_noisy_struct t + δ_mem_leak)
    (hnoisy_struct_cap : (stageHittingTime γ₀ η β_s K : ℝ) * δ_mem_leak < γ_mem)
    (hm_rand_init : ∀ s : Fin K, m_stage_rand s 0 = 0)
    (hm_rand_noninc : ∀ t : ℕ, ∀ s : Fin K, m_stage_rand s (t + 1) ≤ m_stage_rand s t)
    (hE_tot_pos : 0 < E_tot)
    (hE_rand_tot : ∀ t : ℕ, ∑ s : Fin (K + 1), ∑ r : Fin (K + 1), E_rand t s r = E_tot)
    (hE_rand_supp : ∀ t : ℕ, ∀ s r : Fin (K + 1), (s, r) ≠ (Fin.last K, Fin.last K) → E_rand t s r = 0)
    (hE_leaky_tot : ∀ t : ℕ, ∑ s : Fin (K + 1), ∑ r : Fin (K + 1), E_rand_leaky t s r = E_tot)
    (hE_leaky_off : ∀ t : ℕ, offDiagEnergySum (E_rand_leaky t) (Fin.last K) (Fin.last K) ≤ ε_leak)
    (hε_leak_gap : 2 * ε_leak < E_tot) (hΔ_mem_pos : 0 < Δ_mem)
    (hnoisy_rand_init : 0 ≤ m_noisy_rand 0)
    (hnoisy_rand_step : ∀ t : ℕ, m_noisy_rand t + Δ_mem ≤ m_noisy_rand (t + 1)) :
    let β_parity : Fin K → ℝ := fun s =>
      ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool,
        subsetParity S x * (C0_probe s + ∑ a : Fin d, f_probe s a (x a))
    let T := stageHittingTime γ₀ η β_s
    let T_mem_rand := Nat.ceil (γ_mem / Δ_mem)
    (∀ s : Fin K, β_parity s = 0) ∧
    T K ≤ K * Nat.ceil (γ₀ / (η * (β_min / 2))) ∧
    T K < T_mem ∧
    completedCoarseStages γ₀ m_stage_struct (T K) = K ∧
    (∀ t : ℕ, t ≤ T K → m_noisy_struct t < γ_mem) ∧
    (∀ s : Fin K, ∀ t : ℕ, T s.val ≤ t → t < T (s.val + 1) →
      offDiagEnergySum (E_spec t) s.castSucc s.castSucc < E_spec t s.castSucc s.castSucc ∧
      (∀ s' r' : Fin (K + 1), (s', r') ≠ (s.castSucc, s.castSucc) →
        E_spec t s' r' < E_spec t s.castSucc s.castSucc)) ∧
    (∀ t : ℕ, completedCoarseStages γ₀ m_stage_rand t = 0) ∧
    ((∀ t : ℕ, E_rand t (Fin.last K) (Fin.last K) = E_tot ∧
        0 < E_rand t (Fin.last K) (Fin.last K) ∧
        offDiagEnergySum (E_rand t) (Fin.last K) (Fin.last K) <
          E_rand t (Fin.last K) (Fin.last K)) ∧
      (∀ t : ℕ, E_tot - ε_leak ≤ E_rand_leaky t (Fin.last K) (Fin.last K) ∧
        offDiagEnergySum (E_rand_leaky t) (Fin.last K) (Fin.last K) <
          E_rand_leaky t (Fin.last K) (Fin.last K))) ∧
    (0 < T_mem_rand ∧ γ_mem ≤ m_noisy_rand T_mem_rand ∧
      completedCoarseStages γ₀ m_stage_rand T_mem_rand = 0) := by
  intro β_parity T T_mem_rand
  have hβ_pos : ∀ s : Fin K, 0 < β_s s := fun s => lt_of_lt_of_le hβ_min (hβ_lb s)
  have hβ_par_zero : ∀ s : Fin K, β_parity s = 0 := fun s => by
    dsimp [β_parity]; rw [(subsetParity_additive_obstruction hS (C0_probe s) (f_probe s)).1, mul_zero]
  have hdich := spectrogram_staircase_vs_corner_dichotomy β_s β_parity E_spec E_rand E_rand_leaky
    m_stage_struct m_stage_rand m_noisy_struct m_noisy_rand hγ₀ hη hγ_mem hβ_pos hT_mem_sep
    hE_spec_nn hQII_res hQI_bound hQIII_bound hQIV_bound hdom_gap hm_struct_entry hm_struct_gain
    hm_struct_freeze hδ_mem_nn hnoisy_struct_init hnoisy_struct_step hnoisy_struct_cap
    hβ_par_zero hm_rand_init hm_rand_noninc hE_tot_pos hE_rand_tot hE_rand_supp
    hE_leaky_tot hE_leaky_off hε_leak_gap hΔ_mem_pos hnoisy_rand_init hnoisy_rand_step
  exact ⟨hβ_par_zero, stageHittingTime_le_of_beta_min hγ₀ hη hβ_min hβ_lb K le_rfl,
    hdich.1.1.2.2.2.2, hdich.1.2.1.2.1, hdich.1.2.1.2.2, hdich.1.2.2,
    hdich.2.1.2.2, hdich.2.2.1, hdich.2.2.2⟩

end
end
end Paper.Chapters.Ch16b_DimensionalCollapse.SpectralSearchCollapse
