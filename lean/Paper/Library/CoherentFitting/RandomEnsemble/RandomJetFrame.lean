module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.ElementaryExpBounds
public import Paper.Library.CoherentFitting.RandomEnsemble.UniformFiniteProb

/-!
# `Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame` — limit-purged Finite Rademacher Probability & Spike Collapse

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0 admit`, `0` calculus / limits / `MeasureTheory`,
`0` concrete activation tokens) finite uniform Rademacher probability foundation:
1. Finite uniform counting probability `unifProb` & expectation `unifExpect` with exponential Markov,
   `L²` Chebyshev, and finite Paley–Zygmund inequalities.
2. Limit-free Rademacher sub-Gaussian MGF `(exp t + exp (-t)) / 2 ≤ exp (t² / 2)` (`0` `Real.cosh`),
   two-sided bilinear Hoeffding tail, and collapse of worst-case `Θ(√m)` row spikes to `O(√(log(m/δ)))`.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg)
open Paper.Library.Common.LinearAlgebra (frobSq)
noncomputable section
set_option autoImplicit false
/-! ## Section 2 — Limit-Free Rademacher Sub-Gaussian MGF (`0` `Real.cosh`) & Spike Collapse -/

/-- Finite `p`-coordinate Rademacher sign space `Fin p → Bool`. -/
abbrev RadVec (p : ℕ) : Type := Fin p → Bool

/-- Symmetric Rademacher sign `+1` (`true`) or `-1` (`false`). -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

/-- Scaled Rademacher row `w_j = ± σ / √p`. -/
def radRow {p : ℕ} (σ : ℝ) (ω : RadVec p) : Fin p → ℝ :=
  fun j => radSign (ω j) * (σ / Real.sqrt (p : ℝ))

/-- Scaled `m × p` i.i.d. Rademacher matrix `W_{i, j} = ± σ / √p`. -/
def radMatrix (m p : ℕ) (σ : ℝ) (ω : Fin m → RadVec p) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i j => radRow σ (ω i) j

lemma radSign_sq (b : Bool) : (radSign b) ^ 2 = 1 := by cases b <;> norm_num [radSign]

lemma radRow_normSq {p : ℕ} (hp : 0 < p) (σ : ℝ) (ω : RadVec p) :
    vecNormSq (radRow σ ω) = σ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  unfold vecNormSq radRow
  simp_rw [mul_pow, radSign_sq, one_mul, div_pow, Real.sq_sqrt hp_pos.le,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hp_pos.ne']

lemma radMatrix_frobSq {m p : ℕ} (hp : 0 < p) (σ : ℝ) (ω : Fin m → RadVec p) :
    frobSq (radMatrix m p σ ω) = (m : ℝ) * σ ^ 2 := by
  unfold frobSq radMatrix
  have hrow : ∀ i : Fin m, ∑ j : Fin p, (radRow σ (ω i) j) ^ 2 = σ ^ 2 :=
    fun i => radRow_normSq hp σ (ω i)
  simp only [Matrix.of_apply, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **Limit-Free Rademacher Sub-Gaussian MGF (`0` `Real.cosh`, `0` subdivision, limit-purged)**:
`(exp t + exp (-t)) / 2 ≤ exp (t² / 2)` for all `t ∈ ℝ`. -/
theorem rademacher_exp_avg_le_exp_half_sq (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) :=
  Paper.Library.Common.ElementaryExpBounds.exp_avg_le_exp_half_sq t

private lemma sum_radVec_prod {p : ℕ} (f : Fin p → Bool → ℝ) :
    (∑ ω : RadVec p, ∏ j : Fin p, f j (ω j)) =
      ∏ j : Fin p, (f j true + f j false) := by
  simpa [Fintype.piFinset_univ, Bool.univ_eq] using
    (Fintype.prod_sum (f := fun (j : Fin p) (b : Bool) => f j b)).symm

private lemma card_radVec (p : ℕ) : (Fintype.card (RadVec p) : ℝ) = (2 : ℝ) ^ p := by
  simp [RadVec]

/-- Product MGF bound `𝔼[exp(l * ∑_j ε_j a_j)] ≤ exp((l² / 2) * ‖a‖₂²)` on `RadVec p`. -/
theorem radVec_mgf_le_exp_half_normSq {p : ℕ} (a : Fin p → ℝ) (l : ℝ) :
    unifExpect (fun ω : RadVec p => Real.exp (l * ∑ j : Fin p, radSign (ω j) * a j)) ≤
      Real.exp ((l ^ 2 / 2) * vecNormSq a) := by
  unfold unifExpect; rw [card_radVec p]
  have hprod_exp : ∀ ω : RadVec p,
      Real.exp (l * ∑ j : Fin p, radSign (ω j) * a j) =
        ∏ j : Fin p, Real.exp (radSign (ω j) * (l * a j)) := fun ω => by
    rw [← Real.exp_sum, Finset.mul_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun j _ => by ring)
  simp_rw [hprod_exp]
  rw [sum_radVec_prod (fun j b => Real.exp (radSign b * (l * a j)))]
  have hdiv : (∏ j : Fin p, (Real.exp (radSign true * (l * a j)) +
        Real.exp (radSign false * (l * a j)))) / (2 : ℝ) ^ p =
      ∏ j : Fin p, ((Real.exp (l * a j) + Real.exp (-(l * a j))) / 2) := by
    have h2 : (2 : ℝ) ^ p = ∏ _j : Fin p, (2 : ℝ) := by simp
    rw [h2, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => by simp [radSign]
  rw [hdiv]
  refine (Finset.prod_le_prod₀ (fun j _ => by linarith [Real.exp_pos (l * a j), Real.exp_pos (-(l * a j))])
    (fun j _ => rademacher_exp_avg_le_exp_half_sq (l * a j))).trans_eq ?_
  rw [← Real.exp_sum]; congr 1; unfold vecNormSq; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Matrix bilinear MGF bound `𝔼[exp(l * uᵀ W v)] ≤ exp((l² σ² / (2 p)) ‖u‖₂² ‖v‖₂²)`. -/
theorem radMatrix_bilinear_mgf_le {m p : ℕ} (hp : 0 < p) (σ : ℝ)
    (u : Fin m → ℝ) (v : Fin p → ℝ) (l : ℝ) :
    unifExpect (fun ω : Fin m → RadVec p =>
      Real.exp (l * (u ⬝ᵥ (radMatrix m p σ ω *ᵥ v)))) ≤
        Real.exp ((l ^ 2 * σ ^ 2 / (2 * (p : ℝ))) * (vecNormSq u * vecNormSq v)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hexp_eq : ∀ ω : Fin m → RadVec p,
      Real.exp (l * (u ⬝ᵥ (radMatrix m p σ ω *ᵥ v))) =
        ∏ i : Fin m, Real.exp (l * u i * ∑ j : Fin p, radRow σ (ω i) j * v j) := fun ω => by
    rw [← Real.exp_sum]; congr 1
    simp only [dotProduct, Matrix.mulVec, radMatrix, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold unifExpect
  have hcard : (Fintype.card (Fin m → RadVec p) : ℝ) =
      ∏ _i : Fin m, (Fintype.card (RadVec p) : ℝ) := by simp
  simp_rw [hexp_eq]
  rw [show (∑ ω : Fin m → RadVec p,
      ∏ i : Fin m, Real.exp (l * u i * ∑ j : Fin p, radRow σ (ω i) j * v j)) =
      ∏ i : Fin m, ∑ w : RadVec p, Real.exp (l * u i * ∑ j : Fin p, radRow σ w j * v j) from by
        simpa [Fintype.piFinset_univ] using
          (Fintype.prod_sum (f := fun (i : Fin m) (w : RadVec p) =>
            Real.exp (l * u i * ∑ j : Fin p, radRow σ w j * v j))).symm]
  rw [hcard, ← Finset.prod_div_distrib]
  have hrow_ub : ∀ i : Fin m,
      (∑ w : RadVec p, Real.exp (l * u i * ∑ j : Fin p, radRow σ w j * v j)) /
          (Fintype.card (RadVec p) : ℝ) ≤
        Real.exp ((l ^ 2 * σ ^ 2 / (2 * (p : ℝ))) * ((u i) ^ 2 * vecNormSq v)) := fun i => by
    let a_i : Fin p → ℝ := fun j => (σ / Real.sqrt (p : ℝ)) * v j
    have hrew : ∀ w : RadVec p,
        l * u i * ∑ j : Fin p, radRow σ w j * v j =
          (l * u i) * ∑ j : Fin p, radSign (w j) * a_i j := fun w => by
      congr 1; unfold radRow a_i; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrew]
    refine (radVec_mgf_le_exp_half_normSq a_i (l * u i)).trans_eq ?_
    congr 1
    have ha_norm : vecNormSq a_i = (σ ^ 2 / (p : ℝ)) * vecNormSq v := by
      unfold vecNormSq a_i; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, div_pow, Real.sq_sqrt hp_pos.le]
    rw [ha_norm]; ring
  refine (Finset.prod_le_prod₀
    (fun _ _ => div_nonneg
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Nat.cast_nonneg _))
    (fun i _ => hrow_ub i)).trans_eq ?_
  rw [← Real.exp_sum]; congr 1
  rw [← Finset.mul_sum, show (∑ i : Fin m, (u i) ^ 2 * vecNormSq v) = vecNormSq u * vecNormSq v by
    unfold vecNormSq; rw [Finset.sum_mul]]

/-- Two-sided Rademacher bilinear Hoeffding tail `ℙ[|uᵀ W v| ≥ τ] ≤ 2 exp(- p τ² / (2 σ² B))`. -/
theorem radMatrix_bilinear_tail_le {m p : ℕ} (hp : 0 < p) {σ B τ : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (hτ : 0 ≤ τ)
    (u : Fin m → ℝ) (v : Fin p → ℝ) (huv : vecNormSq u * vecNormSq v ≤ B) :
    unifProb (fun ω : Fin m → RadVec p => τ ≤ |u ⬝ᵥ (radMatrix m p σ ω *ᵥ v)|) ≤
      2 * Real.exp (-((p : ℝ) * τ ^ 2 / (2 * σ ^ 2 * B))) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  set l : ℝ := (p : ℝ) * τ / (σ ^ 2 * B)
  have hl_nn : 0 ≤ l := by dsimp [l]; positivity
  have hone : ∀ s : ℝ, s ^ 2 = 1 →
      unifProb (fun ω : Fin m → RadVec p => τ ≤ (s • u) ⬝ᵥ (radMatrix m p σ ω *ᵥ v)) ≤
        Real.exp (-((p : ℝ) * τ ^ 2 / (2 * σ ^ 2 * B))) := fun s hs2 => by
    have hsnorm : vecNormSq (s • u) * vecNormSq v ≤ B := by
      have hsu : vecNormSq (s • u) = vecNormSq u := by
        unfold vecNormSq; simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, hs2, one_mul]
      rwa [hsu]
    refine (unifProb_chernoff_exp_le (fun ω => (s • u) ⬝ᵥ (radMatrix m p σ ω *ᵥ v)) hl_nn).trans ?_
    refine (mul_le_mul_of_nonneg_left (radMatrix_bilinear_mgf_le hp σ (s • u) v l)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hsnorm
      (by positivity : 0 ≤ l ^ 2 * σ ^ 2 / (2 * (p : ℝ)))
    have hsimp : -(l * τ) + (l ^ 2 * σ ^ 2 / (2 * (p : ℝ))) * B =
        -((p : ℝ) * τ ^ 2 / (2 * σ ^ 2 * B)) := by
      dsimp [l]; field_simp [hp_pos.ne', hσ.ne', hB.ne']; ring
    linarith
  have hcov : ∀ ω : Fin m → RadVec p, τ ≤ |u ⬝ᵥ (radMatrix m p σ ω *ᵥ v)| →
      τ ≤ ((1 : ℝ) • u) ⬝ᵥ (radMatrix m p σ ω *ᵥ v) ∨
        τ ≤ ((-1 : ℝ) • u) ⬝ᵥ (radMatrix m p σ ω *ᵥ v) := fun ω h => by
    rcases le_abs.mp h with hp1 | hn1
    · left; simpa using hp1
    · right; simpa [smul_dotProduct] using hn1
  refine (unifProb_mono hcov).trans ((unifProb_or_le _ _).trans ?_)
  linarith [hone 1 (by norm_num), hone (-1) (by norm_num)]

/-- **Collapse of Worst-Case `Θ(√m)` Square-Matrix Row Spikes to `O(√(log(m / δ)))`**:
Whereas worst-case deterministic `± σ / √m` matrices exhibit `|(W h)_{i₀}| = σ c₀ √m`
(`bare_square_matrix_spike_and_self_echo_obstruction`), on the i.i.d. Rademacher ensemble
`radMatrix m m σ`, `ℙ[∃ i, |(W h)_i| ≥ τ] ≤ 2 m exp(- m τ² / (2 σ² ‖h‖₂²))`. -/
theorem radMatrix_row_spike_collapse_bound {m : ℕ} (hm : 0 < m) {σ B_h τ : ℝ}
    (hσ : 0 < σ) (hBh : 0 < B_h) (hτ : 0 ≤ τ)
    (h : Fin m → ℝ) (hh : vecNormSq h ≤ (m : ℝ) * B_h ^ 2) :
    unifProb (fun ω : Fin m → RadVec m => ∃ i : Fin m, τ ≤ |(radMatrix m m σ ω *ᵥ h) i|) ≤
      2 * (m : ℝ) * Real.exp (-(τ ^ 2 / (2 * σ ^ 2 * B_h ^ 2))) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrow : ∀ i : Fin m,
      unifProb (fun ω : Fin m → RadVec m => τ ≤ |(radMatrix m m σ ω *ᵥ h) i|) ≤
        2 * Real.exp (-(τ ^ 2 / (2 * σ ^ 2 * B_h ^ 2))) := fun i => by
    let e_i : Fin m → ℝ := fun k => if k = i then 1 else 0
    have he_norm : vecNormSq e_i = 1 := by unfold vecNormSq; simp [e_i]
    have hdot : ∀ ω : Fin m → RadVec m,
        e_i ⬝ᵥ (radMatrix m m σ ω *ᵥ h) = (radMatrix m m σ ω *ᵥ h) i := fun _ => by
      simp [dotProduct, e_i]
    have hB : vecNormSq e_i * vecNormSq h ≤ (m : ℝ) * B_h ^ 2 := by rw [he_norm, one_mul]; exact hh
    have htail := radMatrix_bilinear_tail_le hm hσ (by positivity : 0 < (m : ℝ) * B_h ^ 2) hτ e_i h hB
    simp_rw [hdot] at htail
    refine htail.trans_eq ?_; congr 2; field_simp [hm_pos.ne', hσ.ne', hBh.ne']
  refine (unifProb_exists_fin_le _).trans ?_
  calc ∑ i : Fin m, unifProb (fun ω : Fin m → RadVec m => τ ≤ |(radMatrix m m σ ω *ᵥ h) i|)
      ≤ ∑ _i : Fin m, (2 * Real.exp (-(τ ^ 2 / (2 * σ ^ 2 * B_h ^ 2)))) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = 2 * (m : ℝ) * Real.exp (-(τ ^ 2 / (2 * σ ^ 2 * B_h ^ 2))) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

end
end Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
