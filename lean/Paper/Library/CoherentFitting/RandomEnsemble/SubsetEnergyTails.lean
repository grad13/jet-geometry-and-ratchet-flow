module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.PullbackTails

/-!
# `Paper.Library.CoherentFitting.RandomEnsemble.SubsetEnergyTails` — Subset-Energy & Centered Pullback Helpers

Pure-Mathlib (`v4.35.0`), limit-free concentration & matrix helpers for Rademacher pullbacks:
1. `unifExpect_pi_sub_prod` and `radRow_scaled_sq_exp_mgf_le`.
2. `finset_card_le_filter_card_le` and `subsetEntropy_mono_on_Ioc`.
3. `radMatrix_transpose_mulVec_subset_energy_tail_le` and `radMatrix_transpose_mulVec_subset_energy_tail_uniform_le`.
4. Centered pullback Gram coercivity helpers.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg
  vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_sub_le)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
noncomputable section
set_option autoImplicit false
lemma unifExpect_pi_sub_prod {m : ℕ} {Α : Type*} [Fintype Α] [Nonempty Α]
    (S : Finset (Fin m)) (g : Α → ℝ) :
    unifExpect (fun ω : Fin m → Α => ∏ j ∈ S, g (ω j)) = (unifExpect g) ^ S.card := by
  unfold unifExpect
  let h : Fin m → Α → ℝ := fun j a => if j ∈ S then g a else 1
  have hite : ∀ u : Fin m → ℝ, (∏ j : Fin m, if j ∈ S then u j else 1) = ∏ j ∈ S, u j :=
    fun u => by rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; congr 1; ext j; simp
  simp_rw [show ∀ ω : Fin m → Α, (∏ j ∈ S, g (ω j)) = ∏ j : Fin m, h j (ω j) from
    fun ω => (hite fun j => g (ω j)).symm]
  have hsum : (∑ ω : Fin m → Α, ∏ j : Fin m, h j (ω j)) = ∏ j : Fin m, ∑ a : Α, h j a :=
    by simpa [Fintype.piFinset_univ] using (Fintype.prod_sum h).symm
  rw [hsum, show (Fintype.card (Fin m → Α) : ℝ) = ∏ _ : Fin m, (Fintype.card Α : ℝ) by
    simp [Finset.prod_const], ← Finset.prod_div_distrib]
  have hA : (Fintype.card Α : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp_rw [show ∀ j : Fin m, (∑ a : Α, h j a) / (Fintype.card Α : ℝ) =
      if j ∈ S then (∑ a : Α, g a) / (Fintype.card Α : ℝ) else 1 from
    fun j => by by_cases hj : j ∈ S <;> simp [h, hj]]
  rw [hite, Finset.prod_const]
private lemma rad_quad_step {β c z : ℝ} (hβ : 0 ≤ β) (hbc : 2 * β * c ^ 2 < 1) :
    (Real.exp (β * (z + c) ^ 2) + Real.exp (β * (z - c) ^ 2)) / 2 ≤
      Real.exp (β / (1 - 2 * β * c ^ 2) * z ^ 2) / Real.sqrt (1 - 2 * β * c ^ 2) := by
  set u : ℝ := 2 * β * c ^ 2
  have h1u : 0 < 1 - u := by linarith
  have hfac : (Real.exp (β * (z + c) ^ 2) + Real.exp (β * (z - c) ^ 2)) / 2 =
      Real.exp (β * z ^ 2 + β * c ^ 2) * ((Real.exp (2 * β * c * z) + Real.exp (-(2 * β * c * z))) / 2) := by
    rw [show β * (z + c) ^ 2 = (β * z ^ 2 + β * c ^ 2) + 2 * β * c * z by ring,
      show β * (z - c) ^ 2 = (β * z ^ 2 + β * c ^ 2) + -(2 * β * c * z) by ring,
      Real.exp_add (β * z ^ 2 + β * c ^ 2), Real.exp_add (β * z ^ 2 + β * c ^ 2)]; ring
  have hstep1 : (Real.exp (β * (z + c) ^ 2) + Real.exp (β * (z - c) ^ 2)) / 2 ≤
      Real.exp (β * (1 + u) * z ^ 2) * Real.exp (β * c ^ 2) := by
    rw [hfac]; exact (mul_le_mul_of_nonneg_left (rademacher_exp_avg_le_exp_half_sq (2 * β * c * z))
      (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [u]; ring)
  have hcoeff : β * (1 + u) * z ^ 2 ≤ β / (1 - u) * z ^ 2 := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ h1u).mpr (by nlinarith [sq_nonneg u])) hβ) (sq_nonneg z)
  have hexp_c : Real.exp (β * c ^ 2) ≤ 1 / Real.sqrt (1 - u) := by
    have hm := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)] :
      1 - u ≤ Real.exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    have h4_le : Real.exp (2 * (β * c ^ 2)) ≤ 1 / (1 - u) := by
      rw [show 2 * (β * c ^ 2) = u by dsimp [u]; ring, le_div_iff₀ h1u]
      linarith
    have h4 := Real.sqrt_le_sqrt h4_le
    rwa [show 2 * (β * c ^ 2) = β * c ^ 2 + β * c ^ 2 by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le, one_div, Real.sqrt_inv, ← one_div] at h4
  exact hstep1.trans ((mul_le_mul (Real.exp_le_exp.mpr hcoeff) hexp_c
    (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq (by ring))
private lemma radVec_sq_exp_mgf_shift_le :
    ∀ (n : ℕ) (a : Fin n → ℝ) (α z : ℝ), 0 ≤ α → 2 * α * vecNormSq a < 1 →
      unifExpect (fun ω : RadVec n => Real.exp (α * (z + ∑ j : Fin n, radSign (ω j) * a j) ^ 2)) ≤
      Real.exp (α / (1 - 2 * α * vecNormSq a) * z ^ 2) / Real.sqrt (1 - 2 * α * vecNormSq a)
  | 0, a, α, z, _, _ => by
      have hN : (Fintype.card (RadVec 0) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
      unfold unifExpect; simp_rw [Fin.sum_univ_zero, add_zero]
      rw [show vecNormSq a = 0 by simp [vecNormSq], Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hN]; simp
  | n + 1, a, α, z, hα, hαa => by
      let c : ℝ := a 0
      let a' : Fin n → ℝ := fun j => a j.succ
      let s := 1 - 2 * α * vecNormSq a
      let s' := 1 - 2 * α * vecNormSq a'
      have hnorm : vecNormSq a = c ^ 2 + vecNormSq a' := by unfold vecNormSq; rw [Fin.sum_univ_succ]
      have hS'_lt : 2 * α * vecNormSq a' < 1 := by
        linarith [show 2 * α * vecNormSq a = 2 * α * c ^ 2 + 2 * α * vecNormSq a' by rw [hnorm]; ring,
          show 0 ≤ 2 * α * c ^ 2 by positivity]
      have hd_pos : 0 < s' := by dsimp [s']; linarith
      let β : ℝ := α / s'
      have h1bc : 1 - 2 * β * c ^ 2 = s / s' := by
        dsimp [β, s, s']; rw [hnorm]; field_simp [hd_pos.ne']; ring
      have hbc_lt : 2 * β * c ^ 2 < 1 := by linarith [div_pos (by dsimp [s]; linarith : 0 < s) hd_pos]
      let e : (Bool × RadVec n) ≃ RadVec (n + 1) :=
        ⟨fun p => Fin.cons p.1 p.2, fun ω => (ω 0, Fin.tail ω),
         fun ⟨_, _⟩ => Prod.ext (by simp) (by funext j; simp [Fin.tail]),
         fun ω => funext fun i => Fin.cases rfl (fun _ => rfl) i⟩
      let F : RadVec (n + 1) → ℝ := fun ω => Real.exp (α * (z + ∑ j : Fin (n + 1), radSign (ω j) * a j) ^ 2)
      have hsplit : unifExpect F = (unifExpect (fun ω' => F (Fin.cons true ω')) +
          unifExpect (fun ω' => F (Fin.cons false ω'))) / 2 := by
        unfold unifExpect
        have hs : ∑ ω : RadVec (n + 1), F ω =
            (∑ ω', F (Fin.cons true ω')) + ∑ ω', F (Fin.cons false ω') := by
          rw [← e.sum_comp, Fintype.sum_prod_type,
            show (Finset.univ : Finset Bool) = {true, false} by ext b; cases b <;> simp,
            Finset.sum_pair (by decide)]; rfl
        rw [hs, show (Fintype.card (RadVec (n + 1)) : ℝ) = (2 : ℝ) ^ (n + 1) by simp [RadVec],
          show (Fintype.card (RadVec n) : ℝ) = (2 : ℝ) ^ n by simp [RadVec], pow_succ']; ring
      have hFb : ∀ b : Bool, ∀ ω' : RadVec n, F (Fin.cons b ω') =
          Real.exp (α * ((z + radSign b * c) + ∑ j : Fin n, radSign (ω' j) * a' j) ^ 2) := fun b ω' => by
        dsimp [F, c, a']; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; congr 2; ring
      change unifExpect F ≤ Real.exp (α / s * z ^ 2) / Real.sqrt s; rw [hsplit]
      simp_rw [hFb, show radSign true = 1 by simp [radSign], show radSign false = -1 by simp [radSign],
        one_mul, neg_one_mul, ← sub_eq_add_neg]
      have havg := (div_le_div_of_nonneg_right (add_le_add
        (radVec_sq_exp_mgf_shift_le n a' α (z + c) hα hS'_lt)
        (radVec_sq_exp_mgf_shift_le n a' α (z - c) hα hS'_lt)) zero_le_two).trans_eq
        (by dsimp [β, s']; ring : _ = (1 / Real.sqrt s') *
          ((Real.exp (β * (z + c) ^ 2) + Real.exp (β * (z - c) ^ 2)) / 2))
      refine havg.trans ((mul_le_mul_of_nonneg_left
        (rad_quad_step (div_nonneg hα hd_pos.le) hbc_lt) (by positivity)).trans_eq ?_)
      rw [show β / (1 - 2 * β * c ^ 2) = α / s by
            rw [h1bc]; dsimp [β]; rw [div_div_div_cancel_right₀ hd_pos.ne'],
        show (1 / Real.sqrt s') * (Real.exp (α / s * z ^ 2) / Real.sqrt (1 - 2 * β * c ^ 2)) =
          Real.exp (α / s * z ^ 2) / (Real.sqrt s' * Real.sqrt (1 - 2 * β * c ^ 2)) by ring,
        ← Real.sqrt_mul hd_pos.le, h1bc, mul_div_cancel₀ _ hd_pos.ne']

/-- Sub-Gaussian 1-coordinate quadratic exponential MGF bound (`≤ exp (1 / 2)`). -/
theorem radRow_scaled_sq_exp_mgf_le {p : ℕ} (hp : 0 < p) {σ B : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (v : Fin p → ℝ) (hv : vecNormSq v ≤ B) :
    unifExpect (fun u : RadVec p =>
      Real.exp (((Real.sqrt (p : ℝ) / (σ * Real.sqrt B)) * (radRow σ u ⬝ᵥ v)) ^ 2 / 4)) ≤
      Real.exp (1 / 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hsqrt_p : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  let a : Fin p → ℝ := fun j => v j / Real.sqrt B
  have ha_sq : vecNormSq a ≤ 1 := by
    rw [show vecNormSq a = vecNormSq v / B by
      unfold vecNormSq; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by dsimp [a]; rw [div_pow, Real.sq_sqrt hB.le]]
    exact (div_le_one hB).mpr hv
  have harg : ∀ u : RadVec p,
      ((Real.sqrt (p : ℝ) / (σ * Real.sqrt B)) * (radRow σ u ⬝ᵥ v)) ^ 2 / 4 =
        (1 / 4 : ℝ) * (0 + ∑ j : Fin p, radSign (u j) * a j) ^ 2 := fun u => by
    rw [show (Real.sqrt (p : ℝ) / (σ * Real.sqrt B)) * (radRow σ u ⬝ᵥ v) =
        ∑ j : Fin p, radSign (u j) * a j by
      simp only [dotProduct, radRow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        dsimp [a]; field_simp [hσ.ne', hsqrt_p.ne', (Real.sqrt_pos.mpr hB).ne'], zero_add]; ring
  have h0 := radVec_sq_exp_mgf_shift_le p a (1 / 4) 0 (by norm_num) (by linarith [ha_sq])
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero] at h0
  have h1 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num))
    (Real.sqrt_le_sqrt (by linarith : (1 / 2 : ℝ) ≤ 1 - 2 * (1 / 4 : ℝ) * vecNormSq a))
  have h2 : 1 / Real.sqrt (1 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have hrt := Real.sqrt_le_sqrt (by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), show (1 : ℝ) / (1 / 2) = 2 by norm_num]
      exact (by norm_num : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2).trans (pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]) 2) :
      (1 / Real.sqrt (1 / 2 : ℝ)) ^ 2 ≤ Real.exp (1 / 2 : ℝ) ^ 2)
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.exp_pos _).le] at hrt
  simp_rw [harg]; exact (h0.trans h1).trans h2
/-- Entropy density `ρ * (1 + log (1 / ρ))` controlling subset-energy tails on `|S| ≤ ρ * m`. -/
abbrev subsetEntropy (ρ : ℝ) : ℝ := ρ * (1 + Real.log (1 / ρ))
lemma le_subsetEntropy {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) : ρ ≤ subsetEntropy ρ := by
  have hlog : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg ((one_le_div hρ0).mpr hρ1)
  unfold subsetEntropy; exact (mul_one ρ).symm.trans_le (mul_le_mul_of_nonneg_left (by linarith) hρ0.le)
lemma subsetEntropy_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) : 0 < subsetEntropy ρ :=
  lt_of_lt_of_le hρ0 (le_subsetEntropy hρ0 hρ1)
/-- Monotonicity of `subsetEntropy` on `(0, 1]` via `Real.log_le_sub_one_of_pos`. -/
lemma subsetEntropy_mono_on_Ioc {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    subsetEntropy x ≤ subsetEntropy y := by
  have hy_pos : 0 < y := lt_of_lt_of_le hx hxy
  have hx_log := (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy_pos hx))
    hx.le).trans_eq (by field_simp [hx.ne'] : x * (y / x - 1) = y - x)
  have hlog_y : Real.log y ≤ 0 := by
    have hnn := Real.log_nonneg ((one_le_div hy_pos).mpr hy)
    rw [one_div, Real.log_inv] at hnn
    linarith
  have hdiff : subsetEntropy y - subsetEntropy x = (y - x) * (1 - Real.log y) - x * Real.log (y / x) := by
    unfold subsetEntropy; rw [one_div, Real.log_inv, one_div, Real.log_inv, Real.log_div hy_pos.ne' hx.ne']; ring
  linarith [mul_nonneg (sub_nonneg.mpr hxy) (neg_nonneg.mpr hlog_y),
    show (y - x) * (1 - Real.log y) - (y - x) = (y - x) * (-Real.log y) by ring]
private lemma subsetEntropy_div_mul {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : 0 < c) :
    subsetEntropy (c / (m : ℝ)) * (m : ℝ) = c * (1 + Real.log ((m : ℝ) / c)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  unfold subsetEntropy; rw [show (1 : ℝ) / (c / (m : ℝ)) = (m : ℝ) / c by field_simp [hm_pos.ne', hc.ne']]
  field_simp [hm_pos.ne']
/-- Powerset cardinality bound on `|S| ≤ ρ_out * m` without binomial coefficients. -/
lemma finset_card_le_filter_card_le {m : ℕ} {ρ_out : ℝ} (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1) :
    ((Finset.univ.filter (fun S : Finset (Fin m) => (S.card : ℝ) ≤ ρ_out * (m : ℝ))).card : ℝ) *
      Real.exp (-(subsetEntropy ρ_out * (m : ℝ))) ≤ 1 := by
  classical
  let F := Finset.univ.filter (fun S : Finset (Fin m) => (S.card : ℝ) ≤ ρ_out * (m : ℝ))
  have hpow_sum : ∀ s : Finset (Fin m), ∑ t ∈ s.powerset, ρ_out ^ t.card = (1 + ρ_out) ^ s.card := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
        Finset.disjoint_left.mpr fun t ht1 ht2 => by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
          exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
      have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset (Fin m))) := fun t₁ ht₁ t₂ ht₂ heq => by
        simpa [show a ∉ t₁ from fun h => ha (Finset.mem_powerset.mp ht₁ h),
          show a ∉ t₂ from fun h => ha (Finset.mem_powerset.mp ht₂ h)] using
          congrArg (fun u => Finset.erase u a) heq
      have himg : ∑ t ∈ s.powerset, ρ_out ^ (insert a t).card = ρ_out * ∑ t ∈ s.powerset, ρ_out ^ t.card := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t ht => by
          simp [show a ∉ t from fun h => ha (Finset.mem_powerset.mp ht h), pow_succ']
      rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
        Finset.card_insert_of_notMem ha, pow_succ, himg, ih]; ring
  set L : ℝ := Real.log (1 / ρ_out)
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hρ0).mpr hρ1)
  have h1 : (F.card : ℝ) * Real.exp (-(ρ_out * (m : ℝ) * L)) ≤ ∑ S ∈ F, ρ_out ^ S.card := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun S hS =>
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (Finset.mem_filter.mp hS).2 hL_nn))).trans_eq (by
          dsimp [L]; rw [one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hρ0])
  have hF_le : (F.card : ℝ) * Real.exp (-(ρ_out * (m : ℝ) * L)) ≤ Real.exp (ρ_out * (m : ℝ)) :=
    (h1.trans ((Finset.sum_le_univ_sum_of_nonneg fun (S : Finset (Fin m)) => pow_nonneg hρ0.le S.card).trans_eq
      (by simpa [Finset.powerset_univ] using hpow_sum Finset.univ))).trans
      ((pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ρ_out] :
        1 + ρ_out ≤ Real.exp ρ_out) m).trans_eq (by rw [← Real.exp_nat_mul, mul_comm (m : ℝ) ρ_out]))
  rw [show subsetEntropy ρ_out = ρ_out + ρ_out * L by dsimp [subsetEntropy, L]; ring,
    show -((ρ_out + ρ_out * L) * (m : ℝ)) = -(ρ_out * (m : ℝ)) + -(ρ_out * (m : ℝ) * L) by ring,
    Real.exp_add, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hF_le (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; simp)
private lemma radRow_quad_mgf_le {m : ℕ} (hm : 0 < m) {σ B : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (v : Fin m → ℝ) (hv : vecNormSq v ≤ B) :
    unifExpect (fun u : RadVec m => Real.exp (((m : ℝ) / (4 * σ ^ 2 * B)) * (radRow σ u ⬝ᵥ v) ^ 2)) ≤
      Real.exp (1 / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [show (fun u : RadVec m => Real.exp (((m : ℝ) / (4 * σ ^ 2 * B)) * (radRow σ u ⬝ᵥ v) ^ 2)) =
      fun u => Real.exp (((Real.sqrt (m : ℝ) / (σ * Real.sqrt B)) * (radRow σ u ⬝ᵥ v)) ^ 2 / 4) from
    funext fun u => by congr 1; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt hB.le]; ring]
  exact radRow_scaled_sq_exp_mgf_le hm hσ hB v hv
/-- Sub-exponential uniform subset-energy bound for `((radMatrix m m σ w)ᵀ *ᵥ v)`. -/
theorem radMatrix_transpose_mulVec_subset_energy_tail_le {m : ℕ} (hm : 0 < m)
    {σ B ρ_out : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1)
    (v : Fin m → ℝ) (hv : vecNormSq v ≤ B) :
    unifProb (fun w : Fin m → RadVec m => ∃ S : Finset (Fin m),
      (S.card : ℝ) ≤ ρ_out * (m : ℝ) ∧
        10 * subsetEntropy ρ_out * σ ^ 2 * B ≤ ∑ j ∈ S, ((radMatrix m m σ w)ᵀ *ᵥ v) j ^ 2) ≤
      Real.exp (-(subsetEntropy ρ_out * (m : ℝ))) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let E := subsetEntropy ρ_out
  let thr := 10 * E * σ ^ 2 * B
  let t := (m : ℝ) / (4 * σ ^ 2 * B)
  let F := Finset.univ.filter (fun S : Finset (Fin m) => (S.card : ℝ) ≤ ρ_out * (m : ℝ))
  let Q (S : Finset (Fin m)) (w' : Fin m → RadVec m) : Prop := thr ≤ ∑ j ∈ S, (radRow σ (w' j) ⬝ᵥ v) ^ 2
  simp_rw [show ∀ (w : Fin m → RadVec m) (j : Fin m),
    ((radMatrix m m σ w)ᵀ *ᵥ v) j = radRow σ (fun i => w i j) ⬝ᵥ v from fun _ _ => rfl]
  rw [unifProb_transp_eq (fun w' : Fin m → RadVec m => ∃ S : Finset (Fin m), (S.card : ℝ) ≤ ρ_out * (m : ℝ) ∧ Q S w')]
  have hS_prob : ∀ S ∈ F, unifProb (Q S) ≤ Real.exp (-(2 * E * (m : ℝ))) := fun S hS => by
    have hSc : (S.card : ℝ) ≤ ρ_out * (m : ℝ) := (Finset.mem_filter.mp hS).2
    have hmgf : unifExpect (fun w' : Fin m → RadVec m => Real.exp (t * ∑ j ∈ S, (radRow σ (w' j) ⬝ᵥ v) ^ 2)) ≤
        Real.exp ((1 / 2 : ℝ) * ρ_out * (m : ℝ)) := by
      rw [show (fun w' : Fin m → RadVec m => Real.exp (t * ∑ j ∈ S, (radRow σ (w' j) ⬝ᵥ v) ^ 2)) =
        fun w' => ∏ j ∈ S, Real.exp (t * (radRow σ (w' j) ⬝ᵥ v) ^ 2) from
        funext fun w' => by rw [Finset.mul_sum, Real.exp_sum],
        unifExpect_pi_sub_prod S (fun u => Real.exp (t * (radRow σ u ⬝ᵥ v) ^ 2))]
      exact ((pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
        (Nat.cast_nonneg _)) (radRow_quad_mgf_le hm hσ hB v hv) S.card).trans_eq
        (Real.exp_nat_mul (1 / 2 : ℝ) S.card).symm).trans (Real.exp_le_exp.mpr (by nlinarith))
    refine (unifProb_chernoff_exp_le _ (by positivity : 0 ≤ t)).trans
      ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [show -(t * thr) = -((5 / 2 : ℝ) * E * (m : ℝ)) by dsimp [t, thr]; field_simp [hσ.ne', hB.ne']; ring]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_subsetEntropy hρ0 hρ1)) hm_pos.le]
  have hunion : unifProb (fun w' => ∃ S ∈ F, Q S w') ≤ (F.card : ℝ) * Real.exp (-(2 * E * (m : ℝ))) := by
    rw [unifProb_eq_card_filter]
    have hsub := Finset.card_le_card (s := Finset.univ.filter fun w' => ∃ S ∈ F, Q S w')
      (t := F.biUnion fun S => Finset.univ.filter (Q S)) fun w' hw' => by
      obtain ⟨S, hSF, hge⟩ := (Finset.mem_filter.mp hw').2
      exact Finset.mem_biUnion.mpr ⟨S, hSF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩
    have hc := (Nat.cast_le (α := ℝ).mpr (hsub.trans Finset.card_biUnion_le)).trans_eq (Nat.cast_sum (R := ℝ) _ _)
    refine (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)).trans ?_; rw [Finset.sum_div]
    exact (Finset.sum_le_sum fun S hS => (unifProb_eq_card_filter _).symm.trans_le
      (hS_prob S hS)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  refine (unifProb_mono fun w' ⟨S, hSc, hge⟩ => ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSc⟩, hge⟩).trans
    (hunion.trans ?_)
  rw [show -(2 * E * (m : ℝ)) = -(E * (m : ℝ)) + -(E * (m : ℝ)) by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (finset_card_le_filter_card_le hρ0 hρ1)
/-- Discrete integer-partitioned uniform subset-energy tail (`≤ exp (-2) / (m * √m)` for `17 ≤ m`). -/
theorem radMatrix_transpose_mulVec_subset_energy_tail_uniform_le {m : ℕ} (hm : 17 ≤ m)
    {σ B ρ_out : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hρ0 : 0 < ρ_out) (hρ1 : ρ_out ≤ 1)
    (v : Fin m → ℝ) (hv : vecNormSq v ≤ B) :
    unifProb (fun w : Fin m → RadVec m => ∃ S : Finset (Fin m), (S.card : ℝ) ≤ ρ_out * (m : ℝ) ∧
        10 * subsetEntropy ρ_out * σ ^ 2 * B ≤ ∑ j ∈ S, ((radMatrix m m σ w)ᵀ *ᵥ v) j ^ 2) ≤
      Real.exp (-2) / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
  classical
  have hm0 : 0 < m := lt_of_lt_of_le (by decide : 0 < 17) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  let E := subsetEntropy ρ_out
  let thr := 10 * E * σ ^ 2 * B
  let L := Real.log (m : ℝ)
  have hthr_pos : 0 < thr := by have := subsetEntropy_pos hρ0 hρ1; positivity
  by_cases h0 : Nat.floor (ρ_out * (m : ℝ)) = 0
  · rw [unifProb_eq_card_filter, Finset.filter_eq_empty_iff.mpr fun _ _ ⟨S, hSc, hge⟩ => by
      have hS0 : S = ∅ := Finset.card_eq_zero.mp
        (Nat.lt_one_iff.mp (by exact_mod_cast hSc.trans_lt (Nat.floor_eq_zero.mp h0)))
      rw [hS0, Finset.sum_empty] at hge; linarith]; simp; positivity
  · by_cases h1 : Nat.floor (ρ_out * (m : ℝ)) = 1
    · have h1_le : (1 : ℝ) ≤ ρ_out * (m : ℝ) := by
        have hfl := Nat.floor_le (mul_nonneg hρ0.le hm_pos.le)
        rwa [h1, Nat.cast_one] at hfl
      have hlt2 : ρ_out * (m : ℝ) < 2 := by
        have hfl := Nat.lt_floor_add_one (ρ_out * (m : ℝ))
        rw [h1] at hfl
        norm_num at hfl
        exact hfl
      have hEm : 1 + L ≤ E * (m : ℝ) :=
        (mul_le_mul_of_nonneg_right (subsetEntropy_mono_on_Ioc (div_pos one_pos hm_pos)
          ((div_le_iff₀ hm_pos).mpr h1_le) hρ1) hm_pos.le).trans_eq'
          (by simpa [one_mul, div_one] using subsetEntropy_div_mul hm0 one_pos)
      simp_rw [show ∀ (w : Fin m → RadVec m) (j : Fin m),
        ((radMatrix m m σ w)ᵀ *ᵥ v) j = radRow σ (fun i => w i j) ⬝ᵥ v from fun _ _ => rfl]
      rw [unifProb_transp_eq (fun w' : Fin m → RadVec m => ∃ S : Finset (Fin m),
        (S.card : ℝ) ≤ ρ_out * (m : ℝ) ∧ thr ≤ ∑ j ∈ S, (radRow σ (w' j) ⬝ᵥ v) ^ 2)]
      set t : ℝ := (m : ℝ) / (4 * σ ^ 2 * B)
      have hsing : ∀ j : Fin m, unifProb (fun w' : Fin m → RadVec m =>
          thr ≤ (radRow σ (w' j) ⬝ᵥ v) ^ 2) ≤ Real.exp (-2 - (5 / 2 : ℝ) * L) := fun j => by
        have hp := unifExpect_pi_sub_prod ({j} : Finset (Fin m)) (fun u => Real.exp (t * (radRow σ u ⬝ᵥ v) ^ 2))
        simp only [Finset.prod_singleton, Finset.card_singleton, pow_one] at hp
        refine (unifProb_chernoff_exp_le _ (by positivity : 0 ≤ t)).trans
          ((mul_le_mul_of_nonneg_left (hp.trans_le (radRow_quad_mgf_le hm0 hσ hB v hv))
            (Real.exp_pos _).le).trans ?_)
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        linarith [show t * thr = (5 / 2 : ℝ) * (E * (m : ℝ)) by dsimp [t, thr]; field_simp [hσ.ne', hB.ne']; ring]
      have hrt : Real.exp (-(1 / 2 : ℝ) * L) = 1 / Real.sqrt (m : ℝ) := by
        have hsq : Real.exp ((1 / 2 : ℝ) * L) = Real.sqrt (m : ℝ) := by
          rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add,
            show (1 / 2 : ℝ) * L + (1 / 2 : ℝ) * L = L by ring, Real.exp_log hm_pos]
        rw [show -(1 / 2 : ℝ) * L = -((1 / 2 : ℝ) * L) by ring, Real.exp_neg, hsq, one_div]
      refine (unifProb_mono fun w' ⟨S, hSc, hge⟩ => ?_).trans
        ((unifProb_exists_fin_mul_le _ hsing).trans_eq (by
          rw [show -2 - (5 / 2 : ℝ) * L = -2 + -L + -L + -(1 / 2 : ℝ) * L by ring,
            Real.exp_add, Real.exp_add, Real.exp_add, hrt, Real.exp_neg L,
            show Real.exp L = (m : ℝ) from Real.exp_log hm_pos]
          field_simp [hm_pos.ne', hsqrt_pos.ne']))
      have hSle1 : S.card ≤ 1 := Nat.lt_succ_iff.mp (by exact_mod_cast hSc.trans_lt hlt2)
      have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he => by
        rw [he, Finset.sum_empty] at hge; linarith
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hSle1 hSne.card_pos)
      exact ⟨j, by simpa using hge⟩
    · have hk2 : (2 : ℝ) ≤ (Nat.floor (ρ_out * (m : ℝ)) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ Nat.floor (ρ_out * (m : ℝ)))
      have hEm : 2 * (1 + Real.log ((m : ℝ) / 2)) ≤ E * (m : ℝ) :=
        (mul_le_mul_of_nonneg_right (subsetEntropy_mono_on_Ioc (div_pos (by norm_num) hm_pos)
          ((div_le_iff₀ hm_pos).mpr (hk2.trans (Nat.floor_le (mul_nonneg hρ0.le hm_pos.le)))) hρ1)
          hm_pos.le).trans_eq' (subsetEntropy_div_mul hm0 (by norm_num : (0 : ℝ) < 2))
      have h4m : 4 * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        have h4 := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm.trans_le
          (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 16 ≤ m) : (4 : ℝ) ^ 2 ≤ (m : ℝ)))
        have hmul := mul_le_mul_of_nonneg_right h4 hsqrt_pos.le
        rwa [Real.mul_self_sqrt hm_pos.le] at hmul
      refine ((radMatrix_transpose_mulVec_subset_energy_tail_le hm0 hσ hB hρ0 hρ1 v hv).trans
        (Real.exp_le_exp.mpr (neg_le_neg hEm))).trans ?_
      rw [show -(2 * (1 + Real.log ((m : ℝ) / 2))) = -2 + (2 : ℕ) * (-Real.log ((m : ℝ) / 2)) by
          push_cast; ring, Real.exp_add, Real.exp_nat_mul, Real.exp_neg (Real.log ((m : ℝ) / 2)),
        Real.exp_log (div_pos hm_pos (by norm_num)), inv_div,
        show (2 / (m : ℝ)) ^ 2 = 4 / (m : ℝ) ^ 2 by ring, div_eq_mul_one_div (Real.exp (-2))]
      exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (sq_pos_of_pos hm_pos)
        (mul_pos hm_pos hsqrt_pos)).mpr (by nlinarith)) (Real.exp_pos _).le

/-! ## Section 2 — Double-`P_⊥` Centered Pullback Gram Helpers -/

lemma centeredPullback_m3_abs_le {m r_task : ℕ} (hm : 0 < m) {σ_out : ℝ} {w3 : Fin m → ℝ}
    (hw3 : |∑ i : Fin m, w3 i| ≤ (1 / (96 * (r_task : ℝ))) * σ_out * Real.sqrt (m : ℝ)) :
    |(∑ i : Fin m, w3 i) / (m : ℝ)| ≤ (1 / (96 * (r_task : ℝ))) * σ_out / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [abs_div, abs_of_pos hm_pos]
  exact (div_le_div_of_nonneg_right hw3 hm_pos.le).trans_eq (by
    field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']; rw [Real.sq_sqrt hm_pos.le])
lemma mulVec_meanZeroProj_eq {m : ℕ} (W₂ : Matrix (Fin m) (Fin m) ℝ) (w3 : Fin m → ℝ) :
    W₂ᵀ *ᵥ meanZeroProj w3 = W₂ᵀ *ᵥ w3 - ((∑ i : Fin m, w3 i) / (m : ℝ)) • (W₂ᵀ *ᵥ fun _ => 1) := by
  rw [show meanZeroProj w3 = w3 - ((∑ i : Fin m, w3 i) / (m : ℝ)) • (fun _ => 1) by ext i; simp [meanZeroProj],
    Matrix.mulVec_sub, Matrix.mulVec_smul]

lemma centeredPullback_xSum_le_of_bounds {m r_task : ℕ} (hm : 0 < m) (hr_task : 1 ≤ r_task)
    {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    {W₂ : Matrix (Fin m) (Fin m) ℝ} {w3 : Fin m → ℝ} (hW2 : isOpNormLeFour σ_hid W₂)
    (hw3 : |∑ i : Fin m, w3 i| ≤ (1 / (96 * (r_task : ℝ))) * σ_out * Real.sqrt (m : ℝ))
    (hpb : |∑ j : Fin m, (W₂ᵀ *ᵥ w3) j| ≤ (1 / (24 * (r_task : ℝ))) * σ_hid * σ_out * Real.sqrt (m : ℝ)) :
    |∑ j : Fin m, (W₂ᵀ *ᵥ meanZeroProj w3) j| ≤ (1 / (12 * (r_task : ℝ))) * σ_hid * σ_out * Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < (r_task : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr_task)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsq_m : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  let oneV : Fin m → ℝ := fun _ => 1
  have h1n : vecNorm oneV = Real.sqrt (m : ℝ) := by unfold vecNorm vecNormSq oneV; simp
  have h1W21 : |oneV ⬝ᵥ (W₂ᵀ *ᵥ oneV)| ≤ 4 * σ_hid * (m : ℝ) := (abs_dot_le_vecNorm_mul _ _).trans
    (by rw [h1n]; exact (mul_le_mul_of_nonneg_left (by simpa [h1n] using hW2.2 oneV)
      hsqrt_pos.le).trans_eq (by rw [mul_left_comm, ← sq, hsq_m]))
  have hm_t2 : |((∑ i : Fin m, w3 i) / (m : ℝ)) * (oneV ⬝ᵥ (W₂ᵀ *ᵥ oneV))| ≤
      (1 / (24 * (r_task : ℝ))) * σ_hid * σ_out * Real.sqrt (m : ℝ) := by
    rw [abs_mul]; exact (mul_le_mul (centeredPullback_m3_abs_le hm hw3) h1W21 (abs_nonneg _)
      (by positivity)).trans_eq (by field_simp [hsqrt_pos.ne', hr_pos.ne']; rw [hsq_m]; ring)
  rw [show ∑ j : Fin m, (W₂ᵀ *ᵥ meanZeroProj w3) j = ∑ j : Fin m, (W₂ᵀ *ᵥ w3) j -
      ((∑ i : Fin m, w3 i) / (m : ℝ)) * (oneV ⬝ᵥ (W₂ᵀ *ᵥ oneV)) by
    simpa [dotProduct, oneV, Finset.sum_sub_distrib, ← Finset.mul_sum] using
      congrArg (fun v : Fin m → ℝ => ∑ j : Fin m, v j) (mulVec_meanZeroProj_eq W₂ w3)]
  exact (abs_sub _ _).trans ((add_le_add hpb hm_t2).trans_eq (by field_simp [hr_pos.ne']; ring))

lemma centeredPullbackCol_diff_le_of_bounds {m r_task : ℕ} (hm : 0 < m) (hr_task : 1 ≤ r_task)
    {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    {W₂ : Matrix (Fin m) (Fin m) ℝ} {w3 : Fin m → ℝ} (hW2 : isOpNormLeFour σ_hid W₂)
    (hw3 : |∑ i : Fin m, w3 i| ≤ (1 / (96 * (r_task : ℝ))) * σ_out * Real.sqrt (m : ℝ))
    (hpb : |∑ j : Fin m, (W₂ᵀ *ᵥ w3) j| ≤ (1 / (24 * (r_task : ℝ))) * σ_hid * σ_out * Real.sqrt (m : ℝ)) :
    vecNorm (meanZeroProj (W₂ᵀ *ᵥ meanZeroProj w3) - W₂ᵀ *ᵥ w3) ≤ (1 / (8 * (r_task : ℝ))) * σ_hid * σ_out := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < (r_task : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr_task)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  set m3 : ℝ := (∑ i : Fin m, w3 i) / (m : ℝ)
  let oneV : Fin m → ℝ := fun _ => 1
  set y := W₂ᵀ *ᵥ meanZeroProj w3
  have h1n : vecNorm oneV = Real.sqrt (m : ℝ) := by unfold vecNorm vecNormSq oneV; simp
  have hterm2 : vecNorm (m3 • (W₂ᵀ *ᵥ oneV)) ≤ (1 / (24 * (r_task : ℝ))) * σ_hid * σ_out := by
    rw [vecNorm_smul]; exact (mul_le_mul (centeredPullback_m3_abs_le hm hw3)
      (by simpa [h1n] using hW2.2 oneV) (vecNorm_nonneg _) (by positivity)).trans_eq
      (by field_simp [hsqrt_pos.ne', hr_pos.ne']; ring)
  have hterm1 : vecNorm ((-((∑ j : Fin m, y j) / (m : ℝ))) • oneV) ≤ (1 / (12 * (r_task : ℝ))) * σ_hid * σ_out := by
    rw [vecNorm_smul, abs_neg, abs_div, abs_of_pos hm_pos, h1n]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (centeredPullback_xSum_le_of_bounds hm hr_task hσ_hid hσ_out hW2 hw3 hpb) hm_pos.le)
      (Real.sqrt_nonneg _)).trans_eq (by field_simp [hm_pos.ne', hr_pos.ne']; rw [Real.sq_sqrt hm_pos.le])
  rw [show meanZeroProj (W₂ᵀ *ᵥ meanZeroProj w3) - W₂ᵀ *ᵥ w3 =
      (-((∑ j : Fin m, y j) / (m : ℝ))) • oneV - m3 • (W₂ᵀ *ᵥ oneV) by
    ext j
    have h1 := congrFun (mulVec_meanZeroProj_eq W₂ w3) j
    simp only [meanZeroProj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, oneV, mul_one] at h1 ⊢
    dsimp [y, m3] at h1 ⊢; linarith]
  exact (vecNorm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by field_simp [hr_pos.ne']; ring))

lemma centeredPullbackGram_coercive_of_bounds {m r_task : ℕ} (hm : 0 < m) (hr_task : 1 ≤ r_task)
    {σ_hid σ_out : ℝ} (hσ_hid : 0 < σ_hid) (hσ_out : 0 < σ_out)
    (W₂ : Matrix (Fin m) (Fin m) ℝ) (W₃ : Fin r_task → Fin m → ℝ) (hW2 : isOpNormLeFour σ_hid W₂)
    (hW3_sum : ∀ a, |∑ i : Fin m, W₃ a i| ≤ (1 / (96 * (r_task : ℝ))) * σ_out * Real.sqrt (m : ℝ))
    (hpb_diag : ∀ a, (1 / 2 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 ≤ (W₂ᵀ *ᵥ W₃ a) ⬝ᵥ (W₂ᵀ *ᵥ W₃ a))
    (hpb_off : ∀ a b, a ≠ b → |(W₂ᵀ *ᵥ W₃ a) ⬝ᵥ (W₂ᵀ *ᵥ W₃ b)| ≤ σ_hid ^ 2 * σ_out ^ 2 / (6 * (r_task : ℝ)))
    (hpb_sum : ∀ a, |∑ j : Fin m, (W₂ᵀ *ᵥ W₃ a) j| ≤ (1 / (24 * (r_task : ℝ))) * σ_hid * σ_out * Real.sqrt (m : ℝ))
    (hv1_dot : ∀ a, |(W₂ᵀ *ᵥ W₃ a) ⬝ᵥ (W₂ᵀ *ᵥ fun _ => 1)| ≤ 5 * σ_hid ^ 2 * σ_out * Real.sqrt (m : ℝ)) :
    let G := Matrix.of fun a b =>
      meanZeroProj (W₂ᵀ *ᵥ meanZeroProj (W₃ a)) ⬝ᵥ meanZeroProj (W₂ᵀ *ᵥ meanZeroProj (W₃ b))
    G.IsHermitian ∧ (∀ z : Fin r_task → ℝ, (1 / 8 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 * (z ⬝ᵥ z) ≤ z ⬝ᵥ (G *ᵥ z)) ∧
    G.PosDef ∧ ((1 / 8 : ℝ) * σ_hid ^ 2 * σ_out ^ 2) ^ r_task ≤ G.det := by
  intro G
  let r : ℝ := (r_task : ℝ)
  let S₂ : ℝ := σ_hid ^ 2 * σ_out ^ 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : 0 < r := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr_task)
  have hr_ge1 : (1 : ℝ) ≤ r := by dsimp only [r]; exact_mod_cast hr_task
  have hS₂_nn : 0 ≤ S₂ := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsq_m : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  let oneV : Fin m → ℝ := fun _ => 1
  set v₁ : Fin m → ℝ := W₂ᵀ *ᵥ oneV
  have h1n : vecNorm oneV = Real.sqrt (m : ℝ) := by unfold vecNorm vecNormSq oneV; simp
  let pb a := W₂ᵀ *ᵥ W₃ a
  let x a := W₂ᵀ *ᵥ meanZeroProj (W₃ a)
  let m3 a := (∑ i : Fin m, W₃ a i) / (m : ℝ)
  have hgram_eq : ∀ a b, G a b = pb a ⬝ᵥ pb b - m3 a * (pb b ⬝ᵥ v₁) - m3 b * (pb a ⬝ᵥ v₁) +
      m3 a * m3 b * (v₁ ⬝ᵥ v₁) - (∑ j : Fin m, x a j) * (∑ j : Fin m, x b j) / (m : ℝ) := fun a b => by
    change meanZeroProj (x a) ⬝ᵥ meanZeroProj (x b) = _; rw [meanZeroProj_dot_meanZeroProj_eq]; dsimp [x]
    rw [mulVec_meanZeroProj_eq, mulVec_meanZeroProj_eq, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, dotProduct_comm v₁ (pb b)]
    dsimp [pb, m3, v₁]; ring
  have hv1_nn : 0 ≤ v₁ ⬝ᵥ v₁ := by
    rw [show v₁ ⬝ᵥ v₁ = vecNormSq v₁ by simp [vecNormSq, dotProduct, sq]]; exact vecNormSq_nonneg v₁
  have hv1_sq : v₁ ⬝ᵥ v₁ ≤ 16 * σ_hid ^ 2 * (m : ℝ) := by
    have h1 := (isOpNormLeFour_normSq_le hW2 oneV).2
    rw [show vecNormSq oneV = (m : ℝ) by unfold vecNormSq oneV; simp] at h1
    simpa [v₁, vecNormSq, dotProduct, sq] using h1
  have hterm_uv : ∀ a b, |m3 a * (pb b ⬝ᵥ v₁)| ≤ (5 / (96 * r)) * S₂ := fun a b => by
    rw [abs_mul]; exact (mul_le_mul (centeredPullback_m3_abs_le hm (hW3_sum a)) (hv1_dot b)
      (abs_nonneg _) (by positivity)).trans_eq (by dsimp [r, S₂]; field_simp [hsqrt_pos.ne', hr_pos.ne'])
  have hx_sum := fun a => centeredPullback_xSum_le_of_bounds hm hr_task hσ_hid hσ_out hW2 (hW3_sum a) (hpb_sum a)
  have hterm_xx : ∀ a b, |(∑ j : Fin m, x a j) * (∑ j : Fin m, x b j) / (m : ℝ)| ≤ (1 / (144 * r ^ 2)) * S₂ :=
    fun a b => by
      rw [abs_div, abs_mul, abs_of_pos hm_pos]
      exact (div_le_div_of_nonneg_right (mul_le_mul (hx_sum a) (hx_sum b) (abs_nonneg _) (by positivity))
        hm_pos.le).trans_eq (by dsimp [r, S₂]; field_simp [hm_pos.ne', hr_pos.ne']; rw [hsq_m]; ring)
  have hterm_v1 : ∀ a b, |m3 a * m3 b * (v₁ ⬝ᵥ v₁)| ≤ (1 / (576 * r ^ 2)) * S₂ := fun a b => by
    rw [abs_mul, abs_mul, abs_of_nonneg hv1_nn]
    exact (mul_le_mul (mul_le_mul (centeredPullback_m3_abs_le hm (hW3_sum a))
      (centeredPullback_m3_abs_le hm (hW3_sum b)) (abs_nonneg _) (by positivity)) hv1_sq hv1_nn
      (by positivity)).trans_eq (by dsimp [r, S₂]; field_simp [hm_pos.ne', hsqrt_pos.ne', hr_pos.ne']; rw [hsq_m]; ring)
  have hG_diag_lb : ∀ a, ((7 / 10 - 1 / (24 * r)) ^ 2 - 1 / (144 * r ^ 2)) * S₂ ≤ G a a := fun a => by
    have hpb_n : (7 / 10 : ℝ) * σ_hid * σ_out ≤ vecNorm (pb a) :=
      (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt (by
        rw [show vecNormSq (pb a) = pb a ⬝ᵥ pb a by simp [vecNormSq, dotProduct, sq]]
        nlinarith [hpb_diag a, hS₂_nn]))
    have hmv_n : vecNorm (m3 a • v₁) ≤ (1 / (24 * r)) * σ_hid * σ_out := by
      rw [vecNorm_smul]; exact (mul_le_mul (centeredPullback_m3_abs_le hm (hW3_sum a))
        (by simpa [v₁, h1n] using hW2.2 oneV) (vecNorm_nonneg _) (by positivity)).trans_eq
        (by dsimp [r]; field_simp [hsqrt_pos.ne', hr_pos.ne']; ring)
    have htri : vecNorm (pb a) ≤ vecNorm (x a) + vecNorm (m3 a • v₁) := by
      rw [← (by unfold vecNorm vecNormSq; simp : vecNorm (-(m3 a • v₁)) = vecNorm (m3 a • v₁)),
        show pb a = x a - -(m3 a • v₁) by
          dsimp [x, pb, m3, v₁]; rw [mulVec_meanZeroProj_eq, sub_neg_eq_add, sub_add_cancel]]
      exact vecNorm_sub_le _ _
    have hnn : 0 ≤ (7 / 10 - 1 / (24 * r)) * σ_hid * σ_out := mul_nonneg (mul_nonneg (by
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
        (by nlinarith : (24 : ℝ) ≤ 24 * r)]) hσ_hid.le) hσ_out.le
    have hx_sq : (7 / 10 - 1 / (24 * r)) ^ 2 * S₂ ≤ x a ⬝ᵥ x a := by
      have h1 := pow_le_pow_left₀ hnn (by rw [sub_mul, sub_mul]; linarith : _ ≤ vecNorm (x a)) 2
      rwa [sq_vecNorm, show vecNormSq (x a) = x a ⬝ᵥ x a by simp [vecNormSq, dotProduct, sq],
        show ((7 / 10 - 1 / (24 * r)) * σ_hid * σ_out) ^ 2 = (7 / 10 - 1 / (24 * r)) ^ 2 * S₂ by dsimp [S₂]; ring] at h1
    change _ ≤ meanZeroProj (x a) ⬝ᵥ meanZeroProj (x a)
    rw [meanZeroProj_dot_meanZeroProj_eq, sub_mul]; linarith [hx_sq, (abs_le.mp (hterm_xx a a)).2]
  by_cases hr1 : r_task = 1
  · have hres := gershgorin_gram_coercive_and_posDef hr_task G (by ext a b; simp [G, dotProduct_comm])
      (c_diag := (1 / 8 : ℝ) * S₂) (c_off := 0) le_rfl (by dsimp [S₂]; rw [sub_zero]; positivity)
      (fun a => (mul_le_mul_of_nonneg_right (by dsimp [r]; rw [hr1]; norm_num) hS₂_nn).trans (hG_diag_lb a))
      (fun a b hab => (hab (Fin.ext (by omega))).elim)
    simpa only [sub_zero, S₂, mul_assoc] using hres
  · have hr_ge2 : (2 : ℝ) ≤ r := by dsimp only [r]; exact_mod_cast (by omega : 2 ≤ r_task)
    have hdiag : ∀ a, (11 / 25 : ℝ) * S₂ ≤ G a a := fun a => by
      have h1 := div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith : (48 : ℝ) ≤ 24 * r)
      have h2 := div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith : (576 : ℝ) ≤ 144 * r ^ 2)
      have hsq := pow_le_pow_left₀ (by norm_num) (by linarith : (7 / 10 - 1 / 48 : ℝ) ≤ 7 / 10 - 1 / (24 * r)) 2
      exact (mul_le_mul_of_nonneg_right (by linarith [(by norm_num : (11 / 25 : ℝ) ≤ (7 / 10 - 1 / 48) ^ 2 - 1 / 576)])
        hS₂_nn).trans (hG_diag_lb a)
    have hoff : ∀ a b, a ≠ b → |G a b| ≤ ((7 / 25 : ℝ) * S₂) / r := fun a b hab => by
      have htri : |G a b| ≤ |pb a ⬝ᵥ pb b| + |m3 a * (pb b ⬝ᵥ v₁)| + |m3 b * (pb a ⬝ᵥ v₁)| +
          |m3 a * m3 b * (v₁ ⬝ᵥ v₁)| + |(∑ j : Fin m, x a j) * (∑ j : Fin m, x b j) / (m : ℝ)| := by
        rw [hgram_eq a b]; refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)) le_rfl)
      have hdiv_r : ∀ c : ℝ, 0 ≤ c → c / r ^ 2 ≤ c / r := fun c hc => div_le_div_of_nonneg_left hc hr_pos (by nlinarith)
      refine (htri.trans (add_le_add (add_le_add (add_le_add (add_le_add (hpb_off a b hab) (hterm_uv a b))
        (hterm_uv b a))
        (((hterm_v1 a b).trans_eq (by ring)).trans (hdiv_r ((1 / 576 : ℝ) * S₂) (by positivity))))
        (((hterm_xx a b).trans_eq (by ring)).trans (hdiv_r ((1 / 144 : ℝ) * S₂) (by positivity))))).trans ?_
      rw [show S₂ / (6 * r) + 5 / (96 * r) * S₂ + 5 / (96 * r) * S₂ + 1 / 576 * S₂ / r + 1 / 144 * S₂ / r =
          (161 / 576 : ℝ) * S₂ / r by field_simp [hr_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (by nlinarith) hr_pos.le
    have hres := gershgorin_gram_coercive_and_posDef hr_task G (by ext a b; simp [G, dotProduct_comm])
      (c_diag := (11 / 25 : ℝ) * S₂) (c_off := (7 / 25 : ℝ) * S₂) (by positivity)
      (by dsimp [S₂]; nlinarith [mul_pos (sq_pos_of_pos hσ_hid) (sq_pos_of_pos hσ_out)]) hdiag hoff
    have hgap : (1 / 8 : ℝ) * S₂ ≤ (11 / 25 : ℝ) * S₂ - (7 / 25 : ℝ) * S₂ := by nlinarith
    have hL : (1 / 8 : ℝ) * σ_hid ^ 2 * σ_out ^ 2 = (1 / 8 : ℝ) * S₂ := by dsimp [S₂]; ring
    exact ⟨hres.1, fun z => by rw [hL]; exact (mul_le_mul_of_nonneg_right hgap
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).trans (hres.2.1 z), hres.2.2.1,
      by rw [hL]; exact (pow_le_pow_left₀ (by dsimp [S₂]; positivity) hgap r_task).trans hres.2.2.2⟩

end
end Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
