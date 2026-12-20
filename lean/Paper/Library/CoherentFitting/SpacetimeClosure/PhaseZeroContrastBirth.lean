module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.GramLoewner
public import Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet

/-! # `PhaseZeroContrastBirth` — Phase 0 Second-Jet Contrast Birth (`X_val = 0`, `ΔΣ_val ≠ 0`)
Limit-free `(M2)` contrast birth, multi-class Gram floors, and XOR / shell witnesses. -/
@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.PhaseZeroContrastBirth
open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq)
open Paper.Library.Common.GramLoewner (gram quadForm RelLower quadForm_eq_sum quadForm_gram_eq_sum_sq)
open Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
  (jetK_two_eq_jet2_shifted exists_shifted_twoJet_floor unitRamp unboundedPiecewiseRampOrder3Witness)
noncomputable section
set_option autoImplicit false
/-! ## Part 0 — Moments & Active Center -/
def classMeanVec {N d : ℕ} (S : Finset (Fin N)) (X : Fin N → Fin d → ℝ) : Fin d → ℝ :=
  fun q => (∑ i ∈ S, X i q) / (S.card : ℝ)
def classCovMat {N d : ℕ} (S : Finset (Fin N)) (X : Fin N → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun p q => (∑ i ∈ S, X i p * X i q) / (S.card : ℝ)
def classCovDiff {N d : ℕ} (Sp Sn : Finset (Fin N)) (X : Fin N → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  classCovMat Sp X - classCovMat Sn X
def hiddenFeat (σ : ℝ → ℝ) {d m₁ : ℕ} (W₁ : Matrix (Fin m₁) (Fin d) ℝ) (b₁ : Fin m₁ → ℝ)
    (x : Fin d → ℝ) : Fin m₁ → ℝ := fun j => σ (W₁ j ⬝ᵥ x + b₁ j)
def clsActMean (σ : ℝ → ℝ) {N d : ℕ} (S : Finset (Fin N)) (X : Fin N → Fin d → ℝ)
    (v : Fin d → ℝ) (b : ℝ) : ℝ := (∑ i ∈ S, σ (v ⬝ᵥ X i + b)) / (S.card : ℝ)
def activeCenter2 (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz : z_star ∈ W.S_active) : ℝ :=
  z_star + (((exists_shifted_twoJet_floor W hz).choose : ℝ) + 1) * W.h
def activeKappa2 (W : OrderKJetMotherWavelet) : ℝ := W.κ_wave / (2 : ℝ) ^ (W.k_star - 2)

lemma quadForm_classCovMat {N d : ℕ} (S : Finset (Fin N)) (X : Fin N → Fin d → ℝ) (w : Fin d → ℝ) :
    quadForm (classCovMat S X) w = (∑ i ∈ S, (w ⬝ᵥ X i) ^ 2) / (S.card : ℝ) := by
  rw [quadForm_eq_sum]; simp only [classCovMat, Matrix.of_apply]
  have hst : ∀ p q : Fin d, w p * ((∑ i ∈ S, X i p * X i q) / (S.card : ℝ)) * w q =
      (∑ i ∈ S, (w p * X i p) * (w q * X i q)) / (S.card : ℝ) := fun p q => by
    rw [show w p * ((∑ i ∈ S, X i p * X i q) / (S.card : ℝ)) * w q =
        (w p * (∑ i ∈ S, X i p * X i q) * w q) / (S.card : ℝ) by ring, Finset.mul_sum, Finset.sum_mul]
    exact congrArg (· / (S.card : ℝ)) (Finset.sum_congr rfl fun _ _ => by ring)
  simp_rw [hst, ← Finset.sum_div]; refine congrArg (· / (S.card : ℝ)) ?_
  conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
private lemma quadForm_sub {ι : Type*} [Fintype ι] (G₁ G₂ : Matrix ι ι ℝ) (u : ι → ℝ) :
    quadForm (G₁ - G₂) u = quadForm G₁ u - quadForm G₂ u := by
  simp only [quadForm_eq_sum, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
private lemma qf_one {r : ℕ} (u : Fin r → ℝ) :
    quadForm (1 : Matrix (Fin r) (Fin r) ℝ) u = ∑ a : Fin r, (u a) ^ 2 := by
  simp only [quadForm, Matrix.one_mulVec, dotProduct]; exact Finset.sum_congr rfl fun a _ => (sq (u a)).symm
private lemma rl_gram1 {m : ℕ} (v : Fin m → ℝ) {c : ℝ} (hc : c ≤ vecNormSq v) :
    RelLower (1 : Matrix (Fin 1) (Fin 1) ℝ) (gram (Matrix.of fun j (_ : Fin 1) => v j)) c := fun u => by
  rw [qf_one, quadForm_gram_eq_sum_sq, Fin.sum_univ_one]
  simp_rw [show ∀ j : Fin m, ((Matrix.of fun j (_ : Fin 1) => v j) *ᵥ u) j ^ 2 =
      (v j) ^ 2 * (u 0) ^ 2 from fun j => by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply]; ring, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg (u 0))
lemma activeCenter2_spec (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz : z_star ∈ W.S_active) :
    0 < activeKappa2 W ∧ activeKappa2 W ≤ |jet2 W.σ W.h (activeCenter2 W hz)| :=
  ⟨div_pos W.hκ_pos (by positivity), (exists_shifted_twoJet_floor W hz).choose_spec.2⟩
private lemma abs_u_div (W : OrderKJetMotherWavelet) {s r : ℝ} (hs : s = 1 ∨ s = -1)
    (hr : 0 < r) : |s * (W.h / r)| = W.h / r := by
  rcases hs with rfl | rfl
  · simp [abs_of_pos (div_pos W.hh_pos hr)]
  · simp [abs_of_pos (div_pos W.hh_pos hr)]
private lemma jet2_shell_fl (W : OrderKJetMotherWavelet) {z_star b : ℝ}
    (hz : z_star ∈ W.S_active) (hb : |b - activeCenter2 W hz| ≤ activeKappa2 W / (8 * W.L_σ)) :
    activeKappa2 W / 2 ≤ |jet2 W.σ W.h b| := by
  set z2 := activeCenter2 W hz
  have h1 : |W.σ (z2 + W.h) - W.σ (b + W.h)| ≤ W.L_σ * |z2 - b| := by simpa using W.hσ_lip (z2 + W.h) (b + W.h)
  have h2 := W.hσ_lip z2 b
  have h3 : |W.σ (z2 - W.h) - W.σ (b - W.h)| ≤ W.L_σ * |z2 - b| := by simpa using W.hσ_lip (z2 - W.h) (b - W.h)
  have ht1 := abs_add_le ((W.σ (z2 + W.h) - W.σ (b + W.h)) - 2 * (W.σ z2 - W.σ b))
    (W.σ (z2 - W.h) - W.σ (b - W.h))
  have ht2 := abs_sub (W.σ (z2 + W.h) - W.σ (b + W.h)) (2 * (W.σ z2 - W.σ b))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht2
  have hlip : |jet2 W.σ W.h z2 - jet2 W.σ W.h b| ≤ 4 * W.L_σ * |b - z2| := by
    rw [show jet2 W.σ W.h z2 - jet2 W.σ W.h b = (W.σ (z2 + W.h) - W.σ (b + W.h)) -
      2 * (W.σ z2 - W.σ b) + (W.σ (z2 - W.h) - W.σ (b - W.h)) by unfold jet2; ring, abs_sub_comm b z2]
    linarith
  have hm := mul_le_mul_of_nonneg_left hb (by linarith [W.hL_pos] : 0 ≤ 4 * W.L_σ)
  have hs : 4 * W.L_σ * (activeKappa2 W / (8 * W.L_σ)) = activeKappa2 W / 2 := by
    field_simp [W.hL_pos.ne']; ring
  linarith [(activeCenter2_spec W hz).2, abs_sub_abs_le_abs_sub (jet2 W.σ W.h z2) (jet2 W.σ W.h b)]
private lemma kap2_le_Lh (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz : z_star ∈ W.S_active) : activeKappa2 W ≤ W.L_σ * W.h := by
  set z2 := activeCenter2 W hz
  have ha0 := sub_nonneg.mpr (W.hσ_mono z2 (z2 + W.h) (by linarith [W.hh_pos]))
  have hb0 := sub_nonneg.mpr (W.hσ_mono (z2 - W.h) z2 (by linarith [W.hh_pos]))
  have ha1 : W.σ (z2 + W.h) - W.σ z2 ≤ W.L_σ * W.h := (le_abs_self _).trans <| by
    simpa [add_sub_cancel_left, abs_of_pos W.hh_pos] using W.hσ_lip (z2 + W.h) z2
  have hb1 : W.σ z2 - W.σ (z2 - W.h) ≤ W.L_σ * W.h := (le_abs_self _).trans <| by
    simpa [sub_sub_cancel, abs_of_pos W.hh_pos] using W.hσ_lip z2 (z2 - W.h)
  refine (activeCenter2_spec W hz).2.trans ?_
  rw [show jet2 W.σ W.h z2 = (W.σ (z2 + W.h) - W.σ z2) - (W.σ z2 - W.σ (z2 - W.h)) by
    unfold jet2; ring, abs_le]; exact ⟨by linarith, by linarith⟩
/-! ## Part 1 — Antipodal 2-Jet Identities -/
/-- Exact antipodal 2-jet identity: `((σ(b+h) + σ(b-h))/2) - σ b = (1/2) * jetK σ h 2 (b - h)`. -/
theorem phase0_symmetric_pair_second_diff_identity (σ : ℝ → ℝ) (b : ℝ) {d : ℕ} (w x : Fin d → ℝ) :
    let h : ℝ := w ⬝ᵥ x
    ((σ (b + w ⬝ᵥ x) + σ (b + w ⬝ᵥ (-x))) / 2) - σ b = (1 / 2) * jetK σ h 2 (b - h) := by
  intro h; rw [dotProduct_neg, ← sub_eq_add_neg, jetK_two_eq_jet2_shifted, sub_add_cancel]
  unfold jet2; ring
/-- Paired antipodal-shell class-mean gap in terms of forward 2-jets `jetK σ · 2 (b - ·)`. -/
theorem phase0_antipodal_shell_mean_gap (σ : ℝ → ℝ) (b : ℝ) {P d : ℕ} (hP : 0 < P)
    (w : Fin d → ℝ) (xp xn : Fin P → Fin d → ℝ) :
    ((∑ a : Fin P, (σ (b + w ⬝ᵥ xp a) + σ (b + w ⬝ᵥ (-xp a))) / 2) / (P : ℝ)) -
      ((∑ a : Fin P, (σ (b + w ⬝ᵥ xn a) + σ (b + w ⬝ᵥ (-xn a))) / 2) / (P : ℝ)) =
      (1 / (2 * (P : ℝ))) * ∑ a : Fin P,
        (jetK σ (w ⬝ᵥ xp a) 2 (b - w ⬝ᵥ xp a) - jetK σ (w ⬝ᵥ xn a) 2 (b - w ⬝ᵥ xn a)) := by
  have hPp : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hr : ∀ u : Fin P → Fin d → ℝ,
      (∑ a : Fin P, (σ (b + w ⬝ᵥ u a) + σ (b + w ⬝ᵥ (-u a))) / 2) =
        (P : ℝ) * σ b + (1 / 2) * ∑ a : Fin P, jetK σ (w ⬝ᵥ u a) 2 (b - w ⬝ᵥ u a) := fun u => by
    rw [Finset.sum_congr rfl fun a _ =>
      (show (σ (b + w ⬝ᵥ u a) + σ (b + w ⬝ᵥ (-u a))) / 2 =
        σ b + (1 / 2) * jetK σ (w ⬝ᵥ u a) 2 (b - w ⬝ᵥ u a) by
        linarith [phase0_symmetric_pair_second_diff_identity σ b w (u a)]),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [hr xp, hr xn, Finset.sum_sub_distrib]; field_simp [hPp.ne']; ring
/-! ## Part 2 — General `(M2)` Contrast Birth -/
private lemma sym_mean_eq {N d : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty) (X : Fin N → Fin d → ℝ)
    (v : Fin d → ℝ) {r : ℝ} (hr : 0 < r) (σ : ℝ → ℝ) (b : ℝ)
    (hbal : ∑ i ∈ S, v ⬝ᵥ X i = 0) (habs : ∀ i ∈ S, |v ⬝ᵥ X i| = r) :
    clsActMean σ S X v b - σ b = (1 / 2) * jet2 σ r b := by
  let Sp := S.filter fun i => v ⬝ᵥ X i = r
  let Sm := S.filter fun i => ¬(v ⬝ᵥ X i = r)
  have hme : ∀ i ∈ Sm, v ⬝ᵥ X i = -r := fun i hi => by
    have hm := Finset.mem_filter.mp hi
    exact (eq_or_eq_neg_of_abs_eq (habs i hm.1)).resolve_left hm.2
  have hlin : r * (Sp.card : ℝ) - r * (Sm.card : ℝ) = 0 := by
    have hsp := Finset.sum_filter_add_sum_filter_not S (fun i => v ⬝ᵥ X i = r) (fun i => v ⬝ᵥ X i)
    have h1 : ∑ i ∈ Sp, v ⬝ᵥ X i = (Sp.card : ℝ) * r := by
      rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ Sm, v ⬝ᵥ X i = (Sm.card : ℝ) * (-r) := by
      rw [Finset.sum_congr rfl hme, Finset.sum_const, nsmul_eq_mul]
    change ∑ i ∈ Sp, v ⬝ᵥ X i + ∑ i ∈ Sm, v ⬝ᵥ X i = ∑ i ∈ S, v ⬝ᵥ X i at hsp
    linarith [show (Sp.card : ℝ) * r = r * (Sp.card : ℝ) by ring,
      show (Sm.card : ℝ) * (-r) = -(r * (Sm.card : ℝ)) by ring]
  have hceq : (Sp.card : ℝ) = (Sm.card : ℝ) := by nlinarith
  have hca : (Sp.card : ℝ) + (Sm.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast (show Sp.card + Sm.card = S.card from
      Finset.card_filter_add_card_filter_not (s := S) (fun i => v ⬝ᵥ X i = r))
  have hs1 : ∑ i ∈ Sp, σ (v ⬝ᵥ X i + b) = (Sp.card : ℝ) * σ (b + r) :=
    (Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, add_comm]).trans
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hs2 : ∑ i ∈ Sm, σ (v ⬝ᵥ X i + b) = (Sm.card : ℝ) * σ (b - r) :=
    (Finset.sum_congr rfl fun i hi => by rw [hme i hi, show -r + b = b - r by ring]).trans
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have ht := Finset.sum_filter_add_sum_filter_not S (fun i => v ⬝ᵥ X i = r) fun i => σ (v ⬝ᵥ X i + b)
  change ∑ i ∈ Sp, σ (v ⬝ᵥ X i + b) + ∑ i ∈ Sm, σ (v ⬝ᵥ X i + b) = _ at ht
  rw [hs1, hs2, show (Sp.card : ℝ) = (S.card : ℝ) / 2 by linarith,
    show (Sm.card : ℝ) = (S.card : ℝ) / 2 by linarith] at ht
  have hcS : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  unfold clsActMean jet2; rw [← ht]; field_simp [hcS.ne']; ring
private lemma inner_dev_le (W : OrderKJetMotherWavelet) {N d : ℕ} (S : Finset (Fin N))
    (hS : S.Nonempty) (X : Fin N → Fin d → ℝ) (w : Fin d → ℝ) {c r : ℝ} (b : ℝ)
    (hp : ∀ i ∈ S, |w ⬝ᵥ X i| ≤ r) : |clsActMean W.σ S X (c • w) b - W.σ b| ≤ W.L_σ * |c| * r := by
  have hcS : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [show clsActMean W.σ S X (c • w) b - W.σ b =
      (∑ i ∈ S, (W.σ ((c • w) ⬝ᵥ X i + b) - W.σ b)) / (S.card : ℝ) by
    unfold clsActMean; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp [hcS.ne'],
    abs_div, abs_of_pos hcS, div_le_iff₀ hcS]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ S, |W.σ ((c • w) ⬝ᵥ X i + b) - W.σ b|
      ≤ ∑ _i ∈ S, (W.L_σ * |c| * r) := Finset.sum_le_sum fun i hi => by
          rw [smul_dotProduct, smul_eq_mul]
          have hl := W.hσ_lip (c * (w ⬝ᵥ X i) + b) b
          rw [add_sub_cancel_right, abs_mul, ← mul_assoc] at hl
          exact hl.trans (mul_le_mul_of_nonneg_left (hp i hi) (mul_nonneg W.hL_pos.le (abs_nonneg c)))
    _ = (W.L_σ * |c| * r) * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
private lemma sngc (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz : z_star ∈ W.S_active) {N d : ℕ} (Sp So Sn : Finset (Fin N))
    (hSp : Sp.Nonempty) (hSn : Sn.Nonempty) (hsub : So ⊆ Sp) (X : Fin N → Fin d → ℝ) (w : Fin d → ℝ)
    {ro ri β s b : ℝ} (hro : 0 < ro) (hβ : 0 < β) (hcO : β * (Sp.card : ℝ) ≤ (So.card : ℝ))
    (hbal : ∑ i ∈ So, w ⬝ᵥ X i = 0) (habs : ∀ i ∈ So, |w ⬝ᵥ X i| = ro)
    (hrest : ∀ i ∈ Sp \ So, w ⬝ᵥ X i = 0) (hin : ∀ i ∈ Sn, |w ⬝ᵥ X i| ≤ ri)
    (hri : ri ≤ (β * activeKappa2 W * ro) / (8 * W.L_σ * W.h))
    (hs : s = 1 ∨ s = -1) (hb : |b - activeCenter2 W hz| ≤ activeKappa2 W / (8 * W.L_σ)) :
    let v : Fin d → ℝ := (s * (W.h / ro)) • w
    (0 < quadForm (classCovDiff Sp Sn X) w ∧ quadForm (classCovDiff Sp Sn X) w ≤ ro ^ 2) ∧
      β * activeKappa2 W / 8 ≤ |clsActMean W.σ Sp X v b - clsActMean W.σ Sn X v b| := by
  intro v; set κ := activeKappa2 W
  set μp := clsActMean W.σ Sp X v b
  set μn := clsActMean W.σ Sn X v b
  have hcSp : (0 : ℝ) < (Sp.card : ℝ) := Nat.cast_pos.mpr hSp.card_pos
  have hcSn : (0 : ℝ) < (Sn.card : ℝ) := Nat.cast_pos.mpr hSn.card_pos
  have hSo : So.Nonempty := Finset.card_pos.mp <| Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hβ hcSp) hcO)
  have hβ1 : β ≤ 1 := by
    have hle : (So.card : ℝ) ≤ (Sp.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    nlinarith
  have hcov : 0 < quadForm (classCovDiff Sp Sn X) w ∧ quadForm (classCovDiff Sp Sn X) w ≤ ro ^ 2 := by
    rw [classCovDiff, quadForm_sub]
    have hcp : quadForm (classCovMat Sp X) w = ((So.card : ℝ) / (Sp.card : ℝ)) * ro ^ 2 := by
      rw [quadForm_classCovMat, ← Finset.sum_sdiff hsub, Finset.sum_eq_zero fun i hi => by rw [hrest i hi]; norm_num,
        zero_add, Finset.sum_congr rfl fun i hi => by rw [← sq_abs, habs i hi]]; simp [mul_div_right_comm]
    have hcn : quadForm (classCovMat Sn X) w ≤ ri ^ 2 := by
      rw [quadForm_classCovMat, div_le_iff₀ hcSn]
      calc ∑ i ∈ Sn, (w ⬝ᵥ X i) ^ 2
          ≤ ∑ _i ∈ Sn, ri ^ 2 := Finset.sum_le_sum fun i hi => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hin i hi) 2
        _ = ri ^ 2 * (Sn.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcn0 : 0 ≤ quadForm (classCovMat Sn X) w := by
      rw [quadForm_classCovMat]; exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hcSn.le
    have hrf : ri ≤ β * ro / 8 := hri.trans <|
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (kap2_le_Lh W hz) hβ.le) hro.le)
        (mul_nonneg (mul_nonneg (by norm_num) W.hL_pos.le) W.hh_pos.le)).trans_eq
        (by field_simp [W.hL_pos.ne', W.hh_pos.ne'])
    have hlo := mul_le_mul_of_nonneg_right ((le_div_iff₀ hcSp).mpr hcO) (sq_nonneg ro)
    have hhi := mul_le_of_le_one_left (sq_nonneg ro)
      ((div_le_one hcSp).mpr ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)))
    have hsq := pow_le_pow_left₀ ((abs_nonneg _).trans (hin hSn.choose hSn.choose_spec)) hrf 2
    have hp0 : 0 < β * ro ^ 2 := mul_pos hβ (sq_pos_of_pos hro)
    have h1 : (β * ro / 8) ^ 2 = (β / 64) * (β * ro ^ 2) := by ring
    have h2 := mul_le_mul_of_nonneg_right (by linarith : β / 64 ≤ 1 / 64) hp0.le
    exact ⟨by linarith, by linarith⟩
  have hca := abs_u_div W hs hro
  have hv_eq : μp - W.σ b = ((So.card : ℝ) / (Sp.card : ℝ)) * ((1 / 2) * jet2 W.σ W.h b) := by
    have hbal' : ∑ i ∈ So, v ⬝ᵥ X i = 0 := by
      dsimp only [v]; simp_rw [smul_dotProduct, smul_eq_mul]; rw [← Finset.mul_sum, hbal, mul_zero]
    have habs' : ∀ i ∈ So, |v ⬝ᵥ X i| = W.h := fun i hi => by
      dsimp only [v]; rw [smul_dotProduct, smul_eq_mul, abs_mul, hca, habs i hi]; field_simp [hro.ne']
    have hd : ∑ i ∈ Sp, (W.σ (v ⬝ᵥ X i + b) - W.σ b) = ∑ i ∈ So, (W.σ (v ⬝ᵥ X i + b) - W.σ b) := by
      rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero fun i hi => by
        dsimp only [v]; rw [smul_dotProduct, smul_eq_mul, hrest i hi, mul_zero, zero_add, sub_self], zero_add]
    have hm := congrArg ((So.card : ℝ) * ·) (sym_mean_eq So hSo X v W.hh_pos W.σ b hbal' habs')
    have hcSo : (0 : ℝ) < (So.card : ℝ) := Nat.cast_pos.mpr hSo.card_pos
    have hso : ∑ i ∈ So, (W.σ (v ⬝ᵥ X i + b) - W.σ b) = (So.card : ℝ) * ((1 / 2) * jet2 W.σ W.h b) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      unfold clsActMean at hm; field_simp [hcSo.ne'] at hm ⊢; linarith
    rw [show μp - W.σ b = (∑ i ∈ Sp, (W.σ (v ⬝ᵥ X i + b) - W.σ b)) / (Sp.card : ℝ) by
      dsimp [μp, clsActMean]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp [hcSp.ne'], hd, hso, mul_div_right_comm]
  have hplo : β * κ / 4 ≤ |μp - W.σ b| := by
    rw [hv_eq, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hcSp.le),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hmul := mul_le_mul ((le_div_iff₀ hcSp).mpr hcO) (jet2_shell_fl W hz hb)
      (by linarith [activeCenter2_spec W hz]) (by positivity)
    calc β * κ / 4 = (1 / 2) * (β * (κ / 2)) := by ring
      _ ≤ (1 / 2) * (((So.card : ℝ) / (Sp.card : ℝ)) * |jet2 W.σ W.h b|) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = ((So.card : ℝ) / (Sp.card : ℝ)) * (1 / 2 * |jet2 W.σ W.h b|) := by ring
  have hnhi : |μn - W.σ b| ≤ β * κ / 8 := by
    refine (inner_dev_le W Sn hSn X w b hin).trans ?_; rw [hca]
    exact (mul_le_mul_of_nonneg_left hri (mul_nonneg W.hL_pos.le (div_pos W.hh_pos hro).le)).trans_eq
      (by field_simp [W.hL_pos.ne', W.hh_pos.ne', hro.ne'])
  have htr := abs_sub_abs_le_abs_sub (μp - W.σ b) (μn - W.σ b)
  rw [sub_sub_sub_cancel_right] at htr; exact ⟨hcov, by linarith⟩
/-- **General `(M2)` Second-Jet Contrast Birth** (`0` extra hypotheses on `W.σ`). -/
theorem phase0_second_jet_quadratic_contrast_birth (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz : z_star ∈ W.S_active) {N d m₁ : ℕ} (hm₁ : 0 < m₁) (Sp So Sn : Finset (Fin N))
    (hSp : Sp.Nonempty) (hSn : Sn.Nonempty) (hsub : So ⊆ Sp) (X : Fin N → Fin d → ℝ)
    (hmp : ∀ q, classMeanVec Sp X q = 0) (hmn : ∀ q, classMeanVec Sn X q = 0) (w : Fin d → ℝ)
    {ro ri β α : ℝ} (hro : 0 < ro) (hβ : 0 < β) (hα : 0 < α) (hcO : β * (Sp.card : ℝ) ≤ (So.card : ℝ))
    (hbal : ∑ i ∈ So, w ⬝ᵥ X i = 0) (habs : ∀ i ∈ So, |w ⬝ᵥ X i| = ro)
    (hrest : ∀ i ∈ Sp \ So, w ⬝ᵥ X i = 0) (hin : ∀ i ∈ Sn, |w ⬝ᵥ X i| ≤ ri)
    (hri : ri ≤ (β * activeKappa2 W * ro) / (8 * W.L_σ * W.h)) (W₁ : Matrix (Fin m₁) (Fin d) ℝ)
    (b₁ : Fin m₁ → ℝ) (A : Finset (Fin m₁)) (hcA : α * (m₁ : ℝ) ≤ (A.card : ℝ))
    (hAw : ∀ j ∈ A, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ W₁ j = (s * (W.h / ro)) • w)
    (hAb : ∀ j ∈ A, |b₁ j - activeCenter2 W hz| ≤ activeKappa2 W / (8 * W.L_σ)) :
    let μp := classMeanVec Sp (fun i => hiddenFeat W.σ W₁ b₁ (X i))
    let μn := classMeanVec Sn (fun i => hiddenFeat W.σ W₁ b₁ (X i))
    let cb := α * (m₁ : ℝ) * (β * activeKappa2 W / 8) ^ 2
    let cc := cb * (|quadForm (classCovDiff Sp Sn X) w| / ro ^ 2) ^ 2
    (∀ q, classMeanVec Sp X q = 0 ∧ classMeanVec Sn X q = 0) ∧ 0 < quadForm (classCovDiff Sp Sn X) w ∧
      (0 < cc ∧ cc ≤ cb) ∧ cb ≤ vecNormSq (μp - μn) ∧
      RelLower 1 (gram (Matrix.of fun j (_ : Fin 1) => μp j - μn j)) cb := by
  intro μp μn cb cc
  have hκ := (activeCenter2_spec W hz).1
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp
    (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hα (Nat.cast_pos.mpr hm₁)) hcA))
  obtain ⟨s₀, hs₀, _⟩ := hAw j₀ hj₀
  have hcov := (sngc W hz Sp So Sn hSp hSn hsub X w hro hβ hcO hbal habs hrest hin hri hs₀
    (hAb j₀ hj₀)).1
  have hrp := div_pos (abs_pos.mpr hcov.1.ne') (sq_pos_of_pos hro)
  have hrl : |quadForm (classCovDiff Sp Sn X) w| / ro ^ 2 ≤ 1 := by
    rw [abs_of_pos hcov.1, div_le_one (sq_pos_of_pos hro)]; exact hcov.2
  have hcp : 0 < cb := by
    dsimp [cb]; positivity
  have hvec : cb ≤ vecNormSq (μp - μn) := (mul_le_mul_of_nonneg_right hcA (sq_nonneg _)).trans <|
    (by simp : _ = ∑ _j ∈ A, (β * activeKappa2 W / 8) ^ 2).trans_le <|
    (Finset.sum_le_sum fun j hj => by
      obtain ⟨s, hs, hwj⟩ := hAw j hj
      have hg := (sngc W hz Sp So Sn hSp hSn hsub X w hro hβ hcO hbal habs hrest hin hri hs
        (hAb j hj)).2
      rw [Pi.sub_apply, show μp j - μn j =
          clsActMean W.σ Sp X (W₁ j) (b₁ j) - clsActMean W.σ Sn X (W₁ j) (b₁ j) from rfl, hwj]
      exact (pow_le_pow_left₀ (by positivity) hg 2).trans_eq (sq_abs _)).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
  exact ⟨fun q => ⟨hmp q, hmn q⟩, hcov.1, ⟨mul_pos hcp (pow_pos hrp 2),
    mul_le_of_le_one_right hcp.le (pow_le_one₀ hrp.le hrl)⟩, hvec, rl_gram1 _ hvec⟩
/-! ## Part 3 — Multi-Class (`C ≥ 2`) Birth -/
/-- **Multi-Class (`C ≥ 2`) Zero-Mean Covariance-Contrast Birth**: `r_task` disjoint active-shell
neuron blocks with cross-talk bound `r_cross a` yield `RelLower 1 (gram H1_val) cb`. -/
theorem phase0_multiclass_covariance_contrast_birth (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hz : z_star ∈ W.S_active) {N d m₁ C r_task : ℕ} (_hC : 2 ≤ C) (hm₁ : 0 < m₁)
    (S : Fin C → Finset (Fin N)) (hSne : ∀ c, (S c).Nonempty) (X : Fin N → Fin d → ℝ)
    (hmean : ∀ c q, classMeanVec (S c) X q = 0) (cp cn : Fin r_task → Fin C)
    (So : Fin r_task → Finset (Fin N)) (hsub : ∀ a, So a ⊆ S (cp a)) (w : Fin r_task → Fin d → ℝ)
    (ro ri rc : Fin r_task → ℝ) {β α : ℝ} (hro : ∀ a, 0 < ro a) (hβ : 0 < β) (hα : 0 < α)
    (hcO : ∀ a, β * ((S (cp a)).card : ℝ) ≤ ((So a).card : ℝ)) (hbal : ∀ a, ∑ i ∈ So a, w a ⬝ᵥ X i = 0)
    (habs : ∀ a, ∀ i ∈ So a, |w a ⬝ᵥ X i| = ro a) (hrest : ∀ a, ∀ i ∈ S (cp a) \ So a, w a ⬝ᵥ X i = 0)
    (hin : ∀ a, ∀ i ∈ S (cn a), |w a ⬝ᵥ X i| ≤ ri a)
    (hri : ∀ a, ri a ≤ (β * activeKappa2 W * ro a) / (8 * W.L_σ * W.h))
    (hcross : ∀ a b, b ≠ a → (∀ i ∈ S (cp b), |w a ⬝ᵥ X i| ≤ rc a) ∧ (∀ i ∈ S (cn b), |w a ⬝ᵥ X i| ≤ rc a))
    (hcs : ∀ a, (r_task : ℝ) * (2 * W.L_σ * (W.h / ro a) * rc a) ^ 2 ≤ (1 / 4) * α * (β * activeKappa2 W / 8) ^ 2)
    (W₁ : Matrix (Fin m₁) (Fin d) ℝ) (b₁ : Fin m₁ → ℝ) (B : Fin r_task → Finset (Fin m₁))
    (hdisj : Pairwise fun a b => Disjoint (B a) (B b)) (hcB : ∀ a, α * (m₁ : ℝ) ≤ ((B a).card : ℝ))
    (hBw : ∀ a, ∀ j ∈ B a, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ W₁ j = (s * (W.h / ro a)) • w a)
    (hBb : ∀ a, ∀ j ∈ B a, |b₁ j - activeCenter2 W hz| ≤ activeKappa2 W / (8 * W.L_σ)) :
    let H1 : Matrix (Fin m₁) (Fin r_task) ℝ := Matrix.of fun j a =>
      clsActMean W.σ (S (cp a)) X (W₁ j) (b₁ j) - clsActMean W.σ (S (cn a)) X (W₁ j) (b₁ j)
    let cb := (1 / 4) * α * (m₁ : ℝ) * (β * activeKappa2 W / 8) ^ 2
    (∀ c q, classMeanVec (S c) X q = 0) ∧ (∀ a, 0 < quadForm (classCovDiff (S (cp a)) (S (cn a)) X) (w a)) ∧
      0 < cb ∧ RelLower (1 : Matrix (Fin r_task) (Fin r_task) ℝ) (gram H1) cb := by
  intro H1 cb; set δ := β * activeKappa2 W / 8
  have hκ := (activeCenter2_spec W hz).1
  have hm₁p : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hcov : ∀ a, 0 < quadForm (classCovDiff (S (cp a)) (S (cn a)) X) (w a) := fun a => by
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp <| Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hα hm₁p) (hcB a))
    obtain ⟨s₀, hs₀, _⟩ := hBw a j₀ hj₀
    exact (sngc W hz (S (cp a)) (So a) (S (cn a)) (hSne _) (hSne _)
      (hsub a) X (w a) (hro a) hβ (hcO a) (hbal a) (habs a) (hrest a)
      (hin a) (hri a) hs₀ (hBb a j₀ hj₀)).1.1
  refine ⟨hmean, hcov, by dsimp [cb]; positivity, fun u => ?_⟩
  rw [qf_one, quadForm_gram_eq_sum_sq]
  set Q := ∑ b : Fin r_task, (u b) ^ 2
  have hpd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r_task)) : Set (Fin r_task)) B :=
    fun _ _ _ _ h => hdisj h
  have hblk : ∀ a, ∀ j ∈ B a,
      (1 / 2) * δ ^ 2 * (u a) ^ 2 - (1 / 4) * α * δ ^ 2 * Q ≤ (H1 *ᵥ u) j ^ 2 := fun a j hj => by
    obtain ⟨s, hs, hwj⟩ := hBw a j hj
    have hself : δ ^ 2 * (u a) ^ 2 ≤ (H1 j a * u a) ^ 2 := by
      have hg := (sngc W hz (S (cp a)) (So a) (S (cn a)) (hSne _) (hSne _)
        (hsub a) X (w a) (hro a) hβ (hcO a) (hbal a) (habs a) (hrest a)
        (hin a) (hri a) hs (hBb a j hj)).2
      rw [mul_pow, ← sq_abs (H1 j a)]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (sq_nonneg _)
      dsimp [H1, Matrix.of_apply]; rwa [hwj]
    have hca := abs_u_div W hs (hro a)
    have hcr : ∀ b ∈ Finset.univ.erase a, (H1 j b) ^ 2 ≤ (2 * W.L_σ * (W.h / ro a) * rc a) ^ 2 :=
      fun b hb => by
        have hc := hcross a b (Finset.mem_erase.mp hb).1
        have h1 := inner_dev_le W (S (cp b)) (hSne _) X (w a) (c := s * (W.h / ro a)) (b₁ j) hc.1
        have h2 := inner_dev_le W (S (cn b)) (hSne _) X (w a) (c := s * (W.h / ro a)) (b₁ j) hc.2
        have ht := abs_sub (clsActMean W.σ (S (cp b)) X ((s * (W.h / ro a)) • w a) (b₁ j) - W.σ (b₁ j))
          (clsActMean W.σ (S (cn b)) X ((s * (W.h / ro a)) • w a) (b₁ j) - W.σ (b₁ j))
        rw [sub_sub_sub_cancel_right] at ht; rw [hca] at h1 h2; rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        dsimp [H1, Matrix.of_apply]; rw [hwj]; linarith
    let x := H1 j a * u a
    let y := ∑ b ∈ Finset.univ.erase a, H1 j b * u b
    have hmv : (H1 *ᵥ u) j = x + y := by
      simp only [Matrix.mulVec, dotProduct, x, y]
      exact (Finset.add_sum_erase Finset.univ (fun b => H1 j b * u b) (Finset.mem_univ a)).symm
    have hcle : ((Finset.univ.erase a).card : ℝ) ≤ (r_task : ℝ) := by
      exact_mod_cast Finset.card_erase_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
    have hy : y ^ 2 ≤ (1 / 4) * α * δ ^ 2 * Q :=
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase a) (fun b => H1 j b) u).trans <|
        mul_le_mul (((Finset.sum_le_sum hcr).trans_eq (by simp)).trans <|
          (mul_le_mul_of_nonneg_right hcle (sq_nonneg _)).trans (hcs a))
          (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    rw [hmv]; nlinarith [sq_nonneg (x + 2 * y)]
  have hsb : ∑ a, ((B a).card : ℝ) * ((1 / 2) * δ ^ 2 * (u a) ^ 2 - (1 / 4) * α * δ ^ 2 * Q) ≤
      ∑ j : Fin m₁, (H1 *ᵥ u) j ^ 2 :=
    calc _ = ∑ a, ∑ _j ∈ B a, ((1 / 2) * δ ^ 2 * (u a) ^ 2 - (1 / 4) * α * δ ^ 2 * Q) :=
            Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a, ∑ j ∈ B a, (H1 *ᵥ u) j ^ 2 := Finset.sum_le_sum fun a _ => Finset.sum_le_sum (hblk a)
      _ = ∑ j ∈ Finset.univ.biUnion B, (H1 *ᵥ u) j ^ 2 := (Finset.sum_biUnion hpd).symm
      _ ≤ ∑ j : Fin m₁, (H1 *ᵥ u) j ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hcsum : ∑ a : Fin r_task, ((B a).card : ℝ) ≤ (m₁ : ℝ) := by
    exact_mod_cast (Finset.card_biUnion hpd).symm.le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m₁))
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : (1 / 2) * α * (m₁ : ℝ) * δ ^ 2 * Q ≤ ∑ a, ((B a).card : ℝ) * ((1 / 2) * δ ^ 2 * (u a) ^ 2) := by
    rw [show (1 / 2) * α * (m₁ : ℝ) * δ ^ 2 * Q =
      ∑ a, (α * (m₁ : ℝ)) * ((1 / 2) * δ ^ 2 * (u a) ^ 2) by
        dsimp [Q]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hcB a) (by positivity)
  have hneg : ∑ a, ((B a).card : ℝ) * ((1 / 4) * α * δ ^ 2 * Q) ≤ (m₁ : ℝ) * ((1 / 4) * α * δ ^ 2 * Q) := by
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hcsum (by positivity)
  rw [show (m₁ : ℝ) * ((1 / 4) * α * δ ^ 2 * Q) = (1 / 4) * α * (m₁ : ℝ) * δ ^ 2 * Q by ring] at hneg
  have hsb' : (∑ a, ((B a).card : ℝ) * ((1 / 2) * δ ^ 2 * (u a) ^ 2)) -
      (∑ a, ((B a).card : ℝ) * ((1 / 4) * α * δ ^ 2 * Q)) ≤ ∑ j : Fin m₁, (H1 *ᵥ u) j ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm).trans_le hsb
  have hcb : cb * Q = (1 / 2) * α * (m₁ : ℝ) * δ ^ 2 * Q - (1 / 4) * α * (m₁ : ℝ) * δ ^ 2 * Q := by
    dsimp [cb, δ]; ring
  change cb * Q ≤ ∑ j : Fin m₁, (H1 *ᵥ u) j ^ 2
  linarith
/-! ## Part 4 — XOR & Concentric-Shell Witnesses -/
/-- Order-`2` `OrderKJetMotherWavelet` witness for ReLU `unitRamp z = max z 0` (`h = 1/2`). -/
def reluOrder2Witness : OrderKJetMotherWavelet where
  σ := unitRamp; k_star := 2; hk_ge_two := le_rfl; h := 1 / 2; hh_pos := (by norm_num)
  L_σ := 1; hL_pos := zero_lt_one; κ_wave := 1 / 2; hκ_pos := (by norm_num)
  Z_tail := 1; hZ_tail_nonneg := (by norm_num); S_active := {-1 / 2}; φ_tail := fun _ => 0
  hS_active_nonempty := Set.singleton_nonempty (-1 / 2); hφ_nonneg := fun _ => le_rfl
  hφ_anti := fun _ _ _ _ => le_rfl; hσ_mono := unboundedPiecewiseRampOrder3Witness.hσ_mono
  hσ_lip := unboundedPiecewiseRampOrder3Witness.hσ_lip
  hactive_floor := fun z hz => by rw [Set.mem_singleton_iff.mp hz]; simp only [jetK, unitRamp]; norm_num
  htail_localized := fun z hz => by
    rcases le_abs.mp hz with hp | hn
    · simp only [jetK, unitRamp, max_eq_left (by linarith : (0 : ℝ) ≤ z),
        max_eq_left (by linarith : (0 : ℝ) ≤ z + 1/2), max_eq_left (by linarith : (0 : ℝ) ≤ z + 1/2 + 1/2)]
      ring_nf; norm_num
    · simp only [jetK, unitRamp, max_eq_right (by linarith : z ≤ 0),
        max_eq_right (by linarith : z + 1/2 ≤ 0), max_eq_right (by linarith : z + 1/2 + 1/2 ≤ 0)]
      ring_nf; norm_num

def xorData : Fin 4 → Fin 2 → ℝ | 0 => ![1, 1] | 1 => ![-1, -1] | 2 => ![1, -1] | 3 => ![-1, 1]
def xorPos : Finset (Fin 4) := {0, 1}
def xorNeg : Finset (Fin 4) := {2, 3}
def shellData : Fin 8 → Fin 2 → ℝ
  | 0 => ![2, 0] | 1 => ![-2, 0] | 2 => ![0, 2] | 3 => ![0, -2]
  | 4 => ![1, 0] | 5 => ![-1, 0] | 6 => ![0, 1] | 7 => ![0, -1]
def shellPos : Finset (Fin 8) := {0, 1, 2, 3}
def shellNeg : Finset (Fin 8) := {4, 5, 6, 7}
abbrev fGap (σ : ℝ → ℝ) {N d m₁ : ℕ} (Sp Sn : Finset (Fin N)) (X : Fin N → Fin d → ℝ)
    (W₁ : Matrix (Fin m₁) (Fin d) ℝ) (b₁ : Fin m₁ → ℝ) :=
  classMeanVec Sp (fun i => hiddenFeat σ W₁ b₁ (X i)) - classMeanVec Sn (fun i => hiddenFeat σ W₁ b₁ (X i))
private lemma sum_xp (f : Fin 4 → ℝ) : ∑ i ∈ xorPos, f i = f 0 + f 1 :=
  (Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1))
private lemma sum_xn (f : Fin 4 → ℝ) : ∑ i ∈ xorNeg, f i = f 2 + f 3 :=
  (Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3))
private lemma sum_sp (f : Fin 8 → ℝ) : ∑ i ∈ shellPos, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [shellPos, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring
private lemma sum_sn (f : Fin 8 → ℝ) : ∑ i ∈ shellNeg, f i = f 4 + f 5 + f 6 + f 7 := by
  rw [shellNeg, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring
/-- **Concrete `0`-Open-Premise Witness**: 2D XOR (`ΔΣ = [[0,2],[2,0]]`) and concentric shells
(`ΔΣ = [[3/2,0],[0,3/2]]`) have `X_val = 0`, positive Gram floors on ReLU and B-spline-1 (`1/16`, `1/128`),
and directly instantiate `phase0_second_jet_quadratic_contrast_birth`. -/
theorem phase0_xor_and_concentric_shell_witness :
    let Wx : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ => 1 / 4
    let bx : Fin 1 → ℝ := fun _ => 0
    let Ws : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j q => if j = q then 1 / 4 else 0
    let bs : Fin 2 → ℝ := fun _ => 0
    let μxr := fGap reluOrder2Witness.σ xorPos xorNeg xorData Wx bx
    let μxb := fGap bSpline1Order2Witness.σ xorPos xorNeg xorData Wx bx
    let μsr := fGap reluOrder2Witness.σ shellPos shellNeg shellData Ws bs
    let μsb := fGap bSpline1Order2Witness.σ shellPos shellNeg shellData Ws bs
    (∀ q, classMeanVec xorPos xorData q = 0 ∧ classMeanVec xorNeg xorData q = 0) ∧
      classCovDiff xorPos xorNeg xorData = (Matrix.of fun p q => if p = q then (0 : ℝ) else 2) ∧
      classCovDiff xorPos xorNeg xorData ≠ 0 ∧ (1 / 16 : ℝ) ≤ vecNormSq μxr ∧
      RelLower 1 (gram (Matrix.of fun j (_ : Fin 1) => μxr j)) (1 / 16) ∧
      (1 / 16 : ℝ) ≤ vecNormSq μxb ∧ RelLower 1 (gram (Matrix.of fun j (_ : Fin 1) => μxb j)) (1 / 16) ∧
      (1 / 256 : ℝ) ≤ vecNormSq μxr ∧
      (∀ q, classMeanVec shellPos shellData q = 0 ∧ classMeanVec shellNeg shellData q = 0) ∧
      classCovDiff shellPos shellNeg shellData = (Matrix.of fun p q => if p = q then (3 / 2 : ℝ) else 0) ∧
      classCovDiff shellPos shellNeg shellData ≠ 0 ∧ (1 / 128 : ℝ) ≤ vecNormSq μsr ∧
      RelLower 1 (gram (Matrix.of fun j (_ : Fin 1) => μsr j)) (1 / 128) ∧
      (1 / 128 : ℝ) ≤ vecNormSq μsb ∧ RelLower 1 (gram (Matrix.of fun j (_ : Fin 1) => μsb j)) (1 / 128) := by
  intro Wx bx Ws bs μxr μxb μsr μsb
  have hxcp : xorPos.card = 2 := by decide
  have hxcn : xorNeg.card = 2 := by decide
  have hscp : shellPos.card = 4 := by decide
  have hscn : shellNeg.card = 4 := by decide
  have hxm : ∀ q, classMeanVec xorPos xorData q = 0 ∧ classMeanVec xorNeg xorData q = 0 := fun q => by
    fin_cases q <;>
      exact ⟨by simp [classMeanVec, sum_xp, hxcp, xorData], by simp [classMeanVec, sum_xn, hxcn, xorData]⟩
  have hxc : classCovDiff xorPos xorNeg xorData = Matrix.of fun p q => if p = q then (0 : ℝ) else 2 := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [classCovDiff, classCovMat, sum_xp, sum_xn, hxcp, hxcn, xorData] <;> norm_num
  have hxc0 : classCovDiff xorPos xorNeg xorData ≠ 0 := fun h0 =>
    absurd (congrFun (congrFun (hxc.symm.trans h0) 0) 1) (by simp only [Matrix.of_apply, Matrix.zero_apply]; simp)
  have hxb_eq : μxb = μxr := funext fun j => by
    fin_cases j; simp [μxb, μxr, fGap, classMeanVec, sum_xp, sum_xn, hxcp, hxcn, hiddenFeat,
      bSpline1Order2Witness, reluOrder2Witness, bSpline1Scaling, unitRamp, Wx, bx, xorData,
      dotProduct, Fin.sum_univ_two]; norm_num
  have hxrs : (1 / 16 : ℝ) ≤ vecNormSq μxr := by
    have hg : μxr 0 = 1 / 4 := by
      simp [μxr, fGap, classMeanVec, sum_xp, sum_xn, hxcp, hxcn, hiddenFeat, reluOrder2Witness,
        unitRamp, Wx, bx, xorData, dotProduct, Fin.sum_univ_two]
    rw [vecNormSq, Fin.sum_univ_one, hg]; norm_num
  have hz_mem : (-1 / 2 : ℝ) ∈ reluOrder2Witness.S_active := Set.mem_singleton _
  have hz0 : activeCenter2 reluOrder2Witness hz_mem = 0 := by
    unfold activeCenter2; rw [Nat.eq_zero_of_le_zero
      (exists_shifted_twoJet_floor reluOrder2Witness hz_mem).choose_spec.1]
    norm_num [reluOrder2Witness]
  have hgen := phase0_second_jet_quadratic_contrast_birth reluOrder2Witness
    hz_mem (by decide : 0 < 1) xorPos xorPos xorNeg
    ⟨0, by decide⟩ ⟨2, by decide⟩ (Finset.Subset.refl _) xorData
    (fun q => (hxm q).1) (fun q => (hxm q).2) (![1, 1] : Fin 2 → ℝ) (ro := 2) (ri := 0) (β := 1) (α := 1)
    (by norm_num) (by norm_num) (by norm_num) (by simp)
    (by simp [sum_xp, xorData, dotProduct, Fin.sum_univ_two]) (fun i hi => by
      rcases (show i = 0 ∨ i = 1 by simpa [xorPos] using hi) with rfl | rfl <;>
        (simp [xorData, dotProduct, Fin.sum_univ_two]; norm_num))
    (fun _ hi => by simp at hi) (fun i hi => by
      rcases (show i = 2 ∨ i = 3 by simpa [xorNeg] using hi) with rfl | rfl <;>
        simp [xorData, dotProduct, Fin.sum_univ_two])
    (by norm_num [activeKappa2, reluOrder2Witness]) Wx bx Finset.univ (by simp) (fun _ _ => ⟨1, Or.inl rfl, by
      ext q; fin_cases q <;> (simp [Wx, reluOrder2Witness, Matrix.of_apply]; norm_num)⟩)
    (fun j _ => by
      rw [hz0]; norm_num [bx, activeKappa2, reluOrder2Witness])
  have hsm : ∀ q, classMeanVec shellPos shellData q = 0 ∧ classMeanVec shellNeg shellData q = 0 := fun q => by
    fin_cases q <;>
      exact ⟨by simp [classMeanVec, sum_sp, hscp, shellData], by simp [classMeanVec, sum_sn, hscn, shellData]⟩
  have hsc : classCovDiff shellPos shellNeg shellData = Matrix.of fun p q => if p = q then (3 / 2 : ℝ) else 0 := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [classCovDiff, classCovMat, sum_sp, sum_sn, hscp, hscn, shellData] <;> norm_num
  have hsc0 : classCovDiff shellPos shellNeg shellData ≠ 0 := fun h0 =>
    absurd (congrFun (congrFun (hsc.symm.trans h0) 0) 0)
      (by simp only [Matrix.of_apply, Matrix.zero_apply, ↓reduceIte]; norm_num)
  have hsb_eq : μsb = μsr := funext fun j => by
    fin_cases j <;> simp [μsb, μsr, fGap, classMeanVec, sum_sp, sum_sn, hscp, hscn, hiddenFeat,
      bSpline1Order2Witness, reluOrder2Witness, bSpline1Scaling, unitRamp, Ws, bs, shellData,
      dotProduct] <;> norm_num
  have hsrs : (1 / 128 : ℝ) ≤ vecNormSq μsr := by
    have hg : ∀ j : Fin 2, μsr j = 1 / 16 := fun j => by
      fin_cases j <;> simp [μsr, fGap, classMeanVec, sum_sp, sum_sn, hscp, hscn, hiddenFeat,
        reluOrder2Witness, unitRamp, Ws, bs, shellData, dotProduct] <;> norm_num
    rw [vecNormSq, Fin.sum_univ_two, hg 0, hg 1]; norm_num
  have hgs : (1 / 256 : ℝ) ≤ vecNormSq μxr := by
    dsimp only [μxr]
    exact (show (1 / 256 : ℝ) = 1 * ((1 : ℕ) : ℝ) * (1 * activeKappa2 reluOrder2Witness / 8) ^ 2 by
      norm_num [activeKappa2, reluOrder2Witness]).le.trans hgen.2.2.2.1
  exact ⟨hxm, hxc, hxc0, hxrs, rl_gram1 μxr hxrs, hxb_eq.symm ▸ hxrs,
    hxb_eq.symm ▸ rl_gram1 μxr hxrs, hgs,
    hsm, hsc, hsc0, hsrs, rl_gram1 μsr hsrs, hsb_eq.symm ▸ hsrs,
    hsb_eq.symm ▸ rl_gram1 μsr hsrs⟩

/-- Stage-0-to-Stage-1 handoff corollary on XOR and concentric shells: `X_val = 0`, `ΔΣ_val ≠ 0`,
and strictly positive Stage-1 valley Gram floors `RelLower 1 (gram H1) cb` (`0 < cb`). -/
theorem phase0_to_phase1_xor_trajectory_lift :
    let Wx : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ => 1 / 4
    let bx : Fin 1 → ℝ := fun _ => 0
    let Ws : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j q => if j = q then 1 / 4 else 0
    let bs : Fin 2 → ℝ := fun _ => 0
    let μxr := fGap reluOrder2Witness.σ xorPos xorNeg xorData Wx bx
    let μsr := fGap reluOrder2Witness.σ shellPos shellNeg shellData Ws bs
    ((∀ q, classMeanVec xorPos xorData q = 0 ∧ classMeanVec xorNeg xorData q = 0) ∧
      classCovDiff xorPos xorNeg xorData ≠ 0 ∧ (0 : ℝ) < 1 / 16 ∧
      RelLower 1 (gram (Matrix.of fun j (_ : Fin 1) => μxr j)) (1 / 16)) ∧
    ((∀ q, classMeanVec shellPos shellData q = 0 ∧ classMeanVec shellNeg shellData q = 0) ∧
      classCovDiff shellPos shellNeg shellData ≠ 0 ∧ (0 : ℝ) < 1 / 128 ∧
      RelLower 1 (gram (Matrix.of fun j (_ : Fin 1) => μsr j)) (1 / 128)) := by
  obtain ⟨hxm, _, hxc0, _, hrlx, _, _, _, hsm, _, hsc0, _, hrls, _, _⟩ :=
    phase0_xor_and_concentric_shell_witness
  exact ⟨⟨hxm, hxc0, by norm_num, hrlx⟩, ⟨hsm, hsc0, by norm_num, hrls⟩⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.PhaseZeroContrastBirth
