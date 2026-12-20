module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.GramLoewner
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet

/-! # Pillar 4 & Mild-`η` Non-Reachability: Unified Two-Phase Jet-Ratchet Closure (limit-purged)
Standalone pure-Mathlib (`v4.35.0`), limit-purged (limit-purged) and pure-`(M2)` formalization of
Mild-`η` trap non-reachability, Stein quartic root (`16 / 5`) & discrete `(M2)` Rademacher Stein,
`L⁴`-Markov bulk unsaturation on derived `(M2)` active balls, arbitrary-rank outlier determinant
transfer, `μ`P `ε_out^(3/4)` excision, and unbundled unified two-phase Jet-Ratchet closure. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.TwoPhaseJetRatchetClosure

open Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
open scoped BigOperators Matrix
open Paper.Library.Common.GramLoewner
export Paper.Library.Common.GramLoewner
  (gram pairing quadForm RelLower areaDet grassmannAlign gram_isHermitian
   relLower_trans relLower_posDef relLower_det_transfer)
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Mild-`η` Secant Reverse-Lipschitz Injectivity & Trap Non-Reachability -/

def gdStep {P : ℕ} (η : ℝ) (g : (Fin P → ℝ) → (Fin P → ℝ)) (θ : Fin P → ℝ) : Fin P → ℝ :=
  fun p => θ p - η * g θ p

private lemma rev_triangle_sq_sum {n : ℕ} (a b : Fin n → ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hb : ∑ i : Fin n, (b i) ^ 2 ≤ θ ^ 2 * ∑ i : Fin n, (a i) ^ 2) :
    (1 - θ) ^ 2 * ∑ i : Fin n, (a i) ^ 2 ≤ ∑ i : Fin n, (a i - b i) ^ 2 := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos
  · have hb0 : ∀ i : Fin n, b i = 0 := fun i => sq_eq_zero_iff.mp <| le_antisymm
      ((Finset.single_le_sum (fun j _ => sq_nonneg (b j)) (Finset.mem_univ i)).trans
        (by simpa using hb)) (sq_nonneg (b i))
    simp [hb0]
  · have hident : θ * ((∑ i : Fin n, (a i - b i) ^ 2) - (1 - θ) ^ 2 * ∑ i : Fin n, (a i) ^ 2) =
        (∑ i : Fin n, (θ * a i - b i) ^ 2) +
          (1 - θ) * (θ ^ 2 * (∑ i : Fin n, (a i) ^ 2) - ∑ i : Fin n, (b i) ^ 2) := by
      simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hnn : 0 ≤ (∑ i : Fin n, (θ * a i - b i) ^ 2) +
        (1 - θ) * (θ ^ 2 * (∑ i : Fin n, (a i) ^ 2) - ∑ i : Fin n, (b i) ^ 2) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
    linarith [nonneg_of_mul_nonneg_right (hident.symm ▸ hnn) hθpos]

/-- **Mild-`η` Strict Secant Reverse-Lipschitz Bound & Injectivity**. -/
theorem mild_step_strict_injectivity {P : ℕ}
    (g : (Fin P → ℝ) → (Fin P → ℝ)) (Ω : Set (Fin P → ℝ))
    {η L_lip : ℝ} (hη : 0 < η) (hL : 0 ≤ L_lip) (hηL : η * L_lip < 1)
    (hlip : ∀ θ ∈ Ω, ∀ θ' ∈ Ω,
      ∑ p : Fin P, (g θ p - g θ' p) ^ 2 ≤ L_lip ^ 2 * ∑ p : Fin P, (θ p - θ' p) ^ 2) :
    (∀ θ ∈ Ω, ∀ θ' ∈ Ω, (1 - η * L_lip) ^ 2 * ∑ p : Fin P, (θ p - θ' p) ^ 2 ≤
      ∑ p : Fin P, (gdStep η g θ p - gdStep η g θ' p) ^ 2) ∧ Set.InjOn (gdStep η g) Ω := by
  have hexp : ∀ θ ∈ Ω, ∀ θ' ∈ Ω, (1 - η * L_lip) ^ 2 * ∑ p : Fin P, (θ p - θ' p) ^ 2 ≤
      ∑ p : Fin P, (gdStep η g θ p - gdStep η g θ' p) ^ 2 := fun θ hθ θ' hθ' => by
    have heq : ∑ p : Fin P, (η * (g θ p - g θ' p)) ^ 2 = η ^ 2 * ∑ p : Fin P, (g θ p - g θ' p) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hscaled : ∑ p : Fin P, (η * (g θ p - g θ' p)) ^ 2 ≤
        (η * L_lip) ^ 2 * ∑ p : Fin P, (θ p - θ' p) ^ 2 :=
      heq.le.trans ((mul_le_mul_of_nonneg_left (hlip θ hθ θ' hθ') (sq_nonneg η)).trans_eq (by ring))
    refine (rev_triangle_sq_sum (fun p => θ p - θ' p) (fun p => η * (g θ p - g θ' p))
      (mul_nonneg hη.le hL) hηL.le hscaled).trans_eq (Finset.sum_congr rfl fun p _ => by
        unfold gdStep
        ring)
  refine ⟨hexp, fun θ hθ θ' hθ' hEq => funext fun p => ?_⟩
  have hzero : ∑ q : Fin P, (gdStep η g θ q - gdStep η g θ' q) ^ 2 = 0 := by simp [hEq]
  have hdist0 : ∑ q : Fin P, (θ q - θ' q) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith [hexp θ hθ θ' hθ'])
      (sq_pos_of_pos (by linarith : 0 < 1 - η * L_lip))
  have hp0 := (Finset.single_le_sum (fun q _ => sq_nonneg (θ q - θ' q)) (Finset.mem_univ p)).trans hdist0
  linarith [sq_eq_zero_iff.mp (le_antisymm hp0 (sq_nonneg (θ p - θ' p)))]

/-- **Non-Reachability of Invariant Degenerate Traps Across Finite Steps ("そもそも到達しない")**. -/
theorem invariant_trap_unreachable_across_steps {E : Type*}
    (T : ℕ) (step : ℕ → E → E) (θ : ℕ → E) (Ω 𝒜 : Set E)
    (h𝒜_sub : 𝒜 ⊆ Ω) (hθ_mem : ∀ t < T, θ t ∈ Ω) (hθ_step : ∀ t < T, θ (t + 1) = step t (θ t))
    (hinj : ∀ t < T, Set.InjOn (step t) Ω)
    (hsurj_trap : ∀ t < T, ∀ a ∈ 𝒜, ∃ a₀ ∈ 𝒜, step t a₀ = a) (hinit : θ 0 ∉ 𝒜) :
    ∀ t ≤ T, θ t ∉ 𝒜 := by
  intro t
  induction t with
  | zero => exact fun _ => hinit
  | succ t ih =>
    intro htT hmem
    have ht : t < T := Nat.lt_of_succ_le htT
    rw [hθ_step t ht] at hmem
    obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := hsurj_trap t ht (step t (θ t)) hmem
    exact ih (Nat.le_of_lt ht) (hinj t ht (h𝒜_sub ha₀_mem) (hθ_mem t ht) ha₀_eq ▸ ha₀_mem)

/-! ## Section 2 — Phase-1 Finite-`m` Stein Quartic Root & `L⁴`-Markov Bulk Unsaturation -/

/-- **Theorem 4.1(1) (limit-purged Stein Quartic Root Bound)**: `M ≤ (16 / 5) * max(A, B_tr, ...)`. -/
theorem stein_quartic_root_bound {M A B_tr B_qf_sqrt B_vv_cbrt : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hBtr : 0 ≤ B_tr) (hBqf : 0 ≤ B_qf_sqrt) (hBvv : 0 ≤ B_vv_cbrt)
    (hquart : M ^ 4 ≤ 3 * A ^ 4 + B_tr * M ^ 3 + 3 * B_qf_sqrt ^ 2 * M ^ 2 +
      (3 * A ^ 2 * B_tr + 6 * B_vv_cbrt ^ 3) * M + 3 * A ^ 2 * B_qf_sqrt ^ 2) :
    M ≤ (16 / 5 : ℝ) * max A (max B_tr (max B_qf_sqrt B_vv_cbrt)) := by
  set μ : ℝ := max A (max B_tr (max B_qf_sqrt B_vv_cbrt))
  by_contra hgt
  push Not at hgt
  have hM_pos : 0 < M := lt_of_le_of_lt (mul_nonneg (by norm_num) (hA.trans (le_max_left _ _))) hgt
  set r : ℝ := (5 / 16 : ℝ) * M
  have hμ_r : μ ≤ r := by dsimp [r]; linarith
  have hA_r : A ≤ r := (le_max_left _ _).trans hμ_r
  have hBtr_r : B_tr ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hμ_r
  have hBqf_r : B_qf_sqrt ≤ r :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hμ_r
  have hBvv_r : B_vv_cbrt ≤ r :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hμ_r
  have h2 : B_tr * M ^ 3 ≤ r * M ^ 3 := mul_le_mul_of_nonneg_right hBtr_r (pow_nonneg hM 3)
  have h3 : 3 * B_qf_sqrt ^ 2 * M ^ 2 ≤ 3 * r ^ 2 * M ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [pow_le_pow_left₀ hBqf hBqf_r 2]) (sq_nonneg M)
  have h4 : A ^ 2 * B_tr ≤ r ^ 3 :=
    (mul_le_mul (pow_le_pow_left₀ hA hA_r 2) hBtr_r hBtr (sq_nonneg r)).trans_eq (by ring)
  have h5 : (3 * A ^ 2 * B_tr + 6 * B_vv_cbrt ^ 3) * M ≤ 9 * r ^ 3 * M :=
    mul_le_mul_of_nonneg_right (by linarith [pow_le_pow_left₀ hBvv hBvv_r 3]) hM
  have h6 : A ^ 2 * B_qf_sqrt ^ 2 ≤ r ^ 4 :=
    (mul_le_mul (pow_le_pow_left₀ hA hA_r 2) (pow_le_pow_left₀ hBqf hBqf_r 2)
      (sq_nonneg _) (sq_nonneg r)).trans_eq (by ring)
  have hsum : 3 * r ^ 4 + r * M ^ 3 + 3 * r ^ 2 * M ^ 2 + 9 * r ^ 3 * M + 3 * r ^ 4 =
      (61430 / 65536 : ℝ) * M ^ 4 := by dsimp [r]; ring
  linarith [pow_le_pow_left₀ hA hA_r 4, pow_pos hM_pos 4]

/-- **Exact limit-purged Pure-`(M2)` Discrete Rademacher Stein Identity**. -/
theorem rademacher_discrete_stein_eq (Act : OrderKJetMotherWavelet) {σ_m : ℝ} (hσ : σ_m ≠ 0) :
    (σ_m * Act.σ σ_m + (-σ_m) * Act.σ (-σ_m)) / 2 =
      σ_m ^ 2 * ((Act.σ σ_m - Act.σ (-σ_m)) / (2 * σ_m)) := by
  field_simp [hσ]
  ring

lemma finset_markov_card_mul_le {m : ℕ} (f : Fin m → ℝ) (S : Finset (Fin m)) {B : ℝ}
    (hf : ∀ j : Fin m, 0 ≤ f j) (hS : ∀ j ∈ S, B ≤ f j) : (S.card : ℝ) * B ≤ ∑ j : Fin m, f j :=
  (show (S.card : ℝ) * B = ∑ _j ∈ S, B by simp [Finset.sum_const, nsmul_eq_mul]).le.trans
    ((Finset.sum_le_sum hS).trans (Finset.sum_le_univ_sum_of_nonneg hf))
lemma pow_four_nonneg (x : ℝ) : 0 ≤ x ^ 4 :=
  (show (0 : ℝ) ≤ (x ^ 2) ^ 2 from sq_nonneg _).trans_eq (by ring)
lemma pow_four_le_of_le_abs {Z0 x : ℝ} (hZ0 : 0 ≤ Z0) (hx : Z0 ≤ |x|) : Z0 ^ 4 ≤ x ^ 4 :=
  (pow_le_pow_left₀ hZ0 hx 4).trans_eq (by rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring)

/-- **Theorem 4.1(2) (limit-purged Pure-`(M2)` `L⁴`-Markov Outlier Cardinality & Bulk Secant Floor)**. -/
theorem l4_markov_outlier_cardinality_bound (Act : OrderKJetMotherWavelet)
    {z_2 : ℝ} (hz2 : z_2 ∈ Act.S_active) :
    let w_min : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.h)
    let r_act : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.L_σ)
    0 < w_min ∧ 0 < r_act ∧
      ∃ r_shift ≤ Act.k_star - 2,
        let z_c : ℝ := z_2 + ((r_shift : ℝ) + 1) * Act.h
        ∀ {m : ℕ} (z : Fin m → ℝ) {M_4 : ℝ},
          ∑ j : Fin m, (z j - z_c) ^ 4 ≤ M_4 * (m : ℝ) →
          let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => r_act < |z j - z_c|)
          (S.card : ℝ) * r_act ^ 4 ≤ ∑ j : Fin m, (z j - z_c) ^ 4 ∧
            (1 - M_4 / r_act ^ 4) * (m : ℝ) ≤ ((Finset.univ \ S).card : ℝ) ∧
            ∀ j ∈ Finset.univ \ S, w_min ≤ symSecant Act.σ Act.h (z j) := by
  intro w_min r_act
  obtain ⟨hw_pos, hr_pos, r_shift, hr_le, _, _, hball⟩ := Act.derived_active_ball_secant_floor hz2
  refine ⟨hw_pos, hr_pos, r_shift, hr_le, ?_⟩
  intro z_c m z M_4 hM4 S
  have hmarkov : (S.card : ℝ) * r_act ^ 4 ≤ ∑ j : Fin m, (z j - z_c) ^ 4 :=
    finset_markov_card_mul_le (fun j => (z j - z_c) ^ 4) S (fun j => pow_four_nonneg _)
      (fun j hj => pow_four_le_of_le_abs hr_pos.le (Finset.mem_filter.mp hj).2.le)
  have hS_le : (S.card : ℝ) ≤ (M_4 / r_act ^ 4) * (m : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr_pos 4)]
    exact hmarkov.trans hM4
  have hsplit : ((Finset.univ \ S).card : ℝ) + (S.card : ℝ) = (m : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)).trans (by simp)
  exact ⟨hmarkov, by linarith, fun j hj =>
    hball (z j) (not_lt.mp (by simpa [S] using (Finset.mem_sdiff.mp hj).2))⟩

/-! ## Section 3 — General-Rank Outlier Determinant Transfer & `μ`P `ε_out^(3/4)` Excision -/

def InBilateralLoewnerCone {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) (ρ₀ δ_G δ_D : ℝ) : Prop :=
  (gram H).PosDef ∧ (gram V).PosDef ∧
    δ_G ≤ (gram H).det ∧ δ_D ≤ (gram V).det ∧ ρ₀ ≤ grassmannAlign V H

/-- **Lemma 4.2(1) (limit-purged Arbitrary-Rank Non-Symmetric Outlier Determinant Floor)**. -/
theorem general_rank_outlier_det_lower {r : ℕ} (F B : Matrix (Fin r) (Fin r) ℝ) {θ_out : ℝ}
    (hθ0 : 0 ≤ θ_out) (hθ1 : θ_out ≤ 1)
    (hB : ∀ u : Fin r → ℝ,
      ∑ i : Fin r, (B.mulVec u i) ^ 2 ≤ θ_out ^ 2 * ∑ i : Fin r, (F.mulVec u i) ^ 2) :
    (1 - θ_out) ^ r * |F.det| ≤ |(F - B).det| := by
  by_cases hF : F.det = 0
  · simp [hF]
  · have huF : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
    let K : Matrix (Fin r) (Fin r) ℝ := 1 - B * F⁻¹
    have hF_posDef : (gram F).PosDef :=
      Matrix.PosDef.of_dotProduct_mulVec_pos (gram_isHermitian F) fun u hu => by
        change 0 < quadForm (gram F) u
        rw [quadForm_gram_eq_sum_sq]
        refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) fun h0 => hu ?_
        have hFu : F *ᵥ u = 0 := funext fun i => sq_eq_zero_iff.mp <| le_antisymm
          ((Finset.single_le_sum (fun j _ => sq_nonneg (F.mulVec u j))
            (Finset.mem_univ i)).trans h0.symm.le) (sq_nonneg _)
        rw [← Matrix.one_mulVec u, ← Matrix.nonsing_inv_mul F huF,
          ← Matrix.mulVec_mulVec, hFu, Matrix.mulVec_zero]
    have hrel : RelLower (gram F) (gram (F - B)) ((1 - θ_out) ^ 2) := fun u => by
      rw [quadForm_gram_eq_sum_sq, quadForm_gram_eq_sum_sq]
      exact (rev_triangle_sq_sum (F.mulVec u) (B.mulVec u) hθ0 hθ1 (hB u)).trans_eq
        (Finset.sum_congr rfl fun i _ => by simp [Matrix.sub_mulVec])
    have hdet := relLower_det_transfer hF_posDef (gram_isHermitian (F - B)) (sq_nonneg _) hrel
    have h1 : ((1 - θ_out) ^ r * |F.det|) ^ 2 = ((1 - θ_out) ^ 2) ^ r * (gram F).det := by
      rw [mul_pow, sq_abs, ← pow_mul, mul_comm r 2, pow_mul]
      simp [gram, Matrix.det_mul, Matrix.det_transpose, sq]
    have h2 : (gram (F - B)).det = |(F - B).det| ^ 2 := by
      rw [gram, Matrix.det_mul, Matrix.det_transpose, sq_abs, sq]
    nlinarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - θ_out) r) (abs_nonneg F.det),
      abs_nonneg (F - B).det]

/-- **Lemma 4.2(2) (limit-purged Pure-`(M2)` `μ`P Outlier Contrast Pairing & `ε_out^(3/4)` Excision)**. -/
theorem mup_outlier_pairing_frob_le (Act : OrderKJetMotherWavelet) {m r : ℕ}
    (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) (S : Finset (Fin m)) {ε_out : ℝ}
    (hC : ∀ j ∈ S, ∀ b : Fin r, |C j b| ≤ 1) (hS : (S.card : ℝ) ≤ ε_out * (m : ℝ)) :
    let F_S := fun a b : Fin r => ∑ j ∈ S, (symSecant Act.σ Act.h (z j) * V j a) * C j b
    (∑ a : Fin r, ∑ b : Fin r, (F_S a b) ^ 2) ^ 2 ≤
        Act.L_σ ^ 4 * (S.card : ℝ) ^ 3 * (r : ℝ) ^ 2 * ∑ j ∈ S, (∑ a : Fin r, (V j a) ^ 2) ^ 2 ∧
      (∑ a : Fin r, ∑ b : Fin r, (F_S a b) ^ 2) ^ 2 ≤
        Act.L_σ ^ 4 * (S.card : ℝ) ^ 3 * (r : ℝ) ^ 3 * ∑ b : Fin r, ∑ j ∈ S, (V j b) ^ 4 ∧
      (∑ a : Fin r, ∑ b : Fin r, (F_S a b) ^ 2) ^ 2 ≤
        Act.L_σ ^ 4 * (ε_out * (m : ℝ)) ^ 3 * (r : ℝ) ^ 2 * ∑ j ∈ S, (∑ a : Fin r, (V j a) ^ 2) ^ 2 := by
  intro F_S
  have hpt : ∀ a b : Fin r, (F_S a b) ^ 2 ≤ ((S.card : ℝ) * Act.L_σ ^ 2) * ∑ j ∈ S, (V j a) ^ 2 := fun a b => by
    have hEq : F_S a b = ∑ j ∈ S, V j a * (symSecant Act.σ Act.h (z j) * C j b) :=
      Finset.sum_congr rfl fun j _ => by ring
    have hW : ∑ j ∈ S, (symSecant Act.σ Act.h (z j) * C j b) ^ 2 ≤ (S.card : ℝ) * Act.L_σ ^ 2 := by
      refine (Finset.sum_le_sum (g := fun _ => Act.L_σ ^ 2) fun j hj => ?_).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
      have hs := (Act.symSecant_regularity (z j) (z j)).1
      have habs : |symSecant Act.σ Act.h (z j) * C j b| ≤ Act.L_σ := by
        rw [abs_mul, abs_of_nonneg hs.1]
        exact (mul_le_mul_of_nonneg_left (hC j hj b) hs.1).trans ((mul_one _).trans_le hs.2)
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) habs 2)
    rw [hEq]
    exact ((Finset.sum_mul_sq_le_sq_mul_sq S (fun j => V j a) (fun j => symSecant Act.σ Act.h (z j) * C j b)).trans
      (mul_le_mul_of_nonneg_left hW (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans_eq (mul_comm _ _)
  have hFrob1 : ∑ a : Fin r, ∑ b : Fin r, (F_S a b) ^ 2 ≤
      (r : ℝ) * (S.card : ℝ) * Act.L_σ ^ 2 * ∑ j ∈ S, ∑ a : Fin r, (V j a) ^ 2 :=
    (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b).trans_eq <| by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      ring
  have hF_nn : 0 ≤ ∑ a : Fin r, ∑ b : Fin r, (F_S a b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs_row := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => ∑ a : Fin r, (V j a) ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs_row
  have hrow : (∑ a : Fin r, ∑ b : Fin r, (F_S a b) ^ 2) ^ 2 ≤
      Act.L_σ ^ 4 * (S.card : ℝ) ^ 3 * (r : ℝ) ^ 2 * ∑ j ∈ S, (∑ a : Fin r, (V j a) ^ 2) ^ 2 :=
    ((pow_le_pow_left₀ hF_nn hFrob1 2).trans_eq (by ring)).trans <|
      (mul_le_mul_of_nonneg_left hcs_row (by positivity : 0 ≤ Act.L_σ ^ 4 * (r : ℝ) ^ 2 * (S.card : ℝ) ^ 2)).trans_eq (by ring)
  have hr_cs : ∑ j ∈ S, (∑ b : Fin r, (V j b) ^ 2) ^ 2 ≤ (r : ℝ) * ∑ j ∈ S, ∑ b : Fin r, (V j b) ^ 4 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r)) (fun _ => (1 : ℝ)) (fun b => (V j b) ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    exact hcs.trans_eq (congrArg ((r : ℝ) * ·) (Finset.sum_congr rfl fun _ _ => by ring))
  exact ⟨hrow, (hrow.trans (mul_le_mul_of_nonneg_left hr_cs (by positivity))).trans_eq
    (by rw [Finset.sum_comm]; ring), hrow.trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hS 3) (by positivity))
        (sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩

/-! ## Section 4 — Unified Two-Phase Jet-Ratchet Forward Invariance & CE Stopping Closure -/

def outlierProj {m : ℕ} (U : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun j => if j ∈ U then 0 else 1)
def bulkNeurons {m r_samp : ℕ} (z : Fin r_samp → Fin m → ℝ) (z_center r_act : ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun j => ∀ a : Fin r_samp, |z a j - z_center| ≤ r_act)
def outlierPairing {m r : ℕ} (V H : Matrix (Fin m) (Fin r) ℝ) (U : Finset (Fin m)) :
    Matrix (Fin r) (Fin r) ℝ := Vᵀ * outlierProj U * H
def ratchetDropSum (K : ℕ) (c_step κ_read ε_goal : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, c_step * (1 + κ_read) ^ k * (1 - Real.exp (-ε_goal)) ^ 2

lemma relLower_pow_det_ge {m r d : ℕ} {X₀ X : Matrix (Fin m) (Fin r) ℝ} {κ δ : ℝ}
    (hpos : (gram X₀).PosDef) (hδ : δ ≤ (gram X₀).det) (hκ : 0 ≤ 1 + κ)
    (hrel : RelLower (gram X₀) (gram X) ((1 + κ) ^ d)) :
    (1 + κ) ^ (r * d) * δ ≤ (gram X).det := by
  have htr := relLower_det_transfer hpos (gram_isHermitian X) (pow_nonneg hκ d) hrel
  rw [← pow_mul, mul_comm d r] at htr
  exact (mul_le_mul_of_nonneg_left hδ (pow_nonneg hκ (r * d))).trans htr

end
end Paper.Library.CoherentFitting.SpacetimeClosure.TwoPhaseJetRatchetClosure
