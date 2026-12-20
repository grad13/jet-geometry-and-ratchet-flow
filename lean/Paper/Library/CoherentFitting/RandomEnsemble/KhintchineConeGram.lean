module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.KhintchineConeHit

/-!
# `Paper.Library.CoherentFitting.RandomEnsemble.KhintchineConeGram` — limit-purged Khintchine `L⁴`, Active-Cone Hit & Rank-`r` Gram

Pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0 admit`, `0` calculus/limits/`MeasureTheory`,
`0` concrete activation tokens) static `t = 0` fourth-moment and cone-coverage theorems:
1. Rademacher Khintchine `L⁴` (`𝔼[(∑_j ε_j a_j)⁴] ≤ 3 (‖a‖₂²)²`).
2. Universal single-neuron signed cone-hit probability `≥ 1 / 24` (`radRow_signed_cone_hit_ge_inv_24`)
   and multi-row independent cone-coverage tail `(23 / 24)^m ≤ exp (-m / 24)` (`radMatrix_cone_hit_prob`).
3. Rank-`r_task` square Rademacher Gram variance `≤ (2 σ⁴ r_task² / m²) ‖S‖_F²`
   (`radMatrix_subspace_gram_variance_le`) and PSD quadratic-form `L⁴` (`≤ 3 μ²`, depth-free constant `3`).
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.KhintchineConeGram

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
open Paper.Library.Common.LinearAlgebra (frobSq)
noncomputable section
set_option autoImplicit false
/-! ## Section 2 — Rank-`r_task` Square Rademacher Gram Variance & PSD Quadratic-Form `L⁴` -/

/-- **Rank-`r_task` Square Rademacher Gram Variance Bound (`O(r_task² / m)`)**:
For any symmetric matrix `S ∈ ℝ^{m × m}` and `r_task` independent scaled Rademacher columns
`V = (radMatrix r_task m σ ω)ᵀ ∈ ℝ^{m × r_task}` (`V_{i, a} = ± σ / √m`),
`𝔼[‖Vᵀ S V - (σ² / m) tr(S) I_{r_task}‖_F²] ≤ (2 σ⁴ r_task² / m²) ‖S‖_F²`. -/
theorem radMatrix_subspace_gram_variance_le {m r_task : ℕ} (hm : 0 < m)
    (S : Matrix (Fin m) (Fin m) ℝ) (hS_sym : Sᵀ = S) (σ : ℝ) :
    let μ_S : ℝ := (σ ^ 2 / (m : ℝ)) * ∑ i : Fin m, S i i
    unifExpect (fun ω : Fin r_task → RadVec m =>
      let V : Matrix (Fin m) (Fin r_task) ℝ := (radMatrix r_task m σ ω)ᵀ
      frobSq (Vᵀ * S * V - μ_S • (1 : Matrix (Fin r_task) (Fin r_task) ℝ))) ≤
        (2 * σ ^ 4 * (r_task : ℝ) ^ 2 / (m : ℝ) ^ 2) * frobSq S := by
  intro μ_S
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN : (0 : ℝ) < (Fintype.card (Fin r_task → RadVec m) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have h4one_m : ∀ w : RadVec m, ∀ u v : Fin m,
      radSign (w u) * radSign (w u) * radSign (w v) * radSign (w v) = 1 := fun w u v => by
    have hu := radSign_sq (w u); have hv := radSign_sq (w v); nlinarith
  have hentry : ∀ a b : Fin r_task,
      unifExpect (fun ω : Fin r_task → RadVec m =>
        let V : Matrix (Fin m) (Fin r_task) ℝ := (radMatrix r_task m σ ω)ᵀ
        ((Vᵀ * S * V - μ_S • (1 : Matrix (Fin r_task) (Fin r_task) ℝ)) a b) ^ 2) ≤
      (2 * σ ^ 4 / (m : ℝ) ^ 2) * frobSq S := fun a b => by
    by_cases hab : a = b
    · subst hab
      have hdiag_rew : ∀ ω : Fin r_task → RadVec m,
          (((radMatrix r_task m σ ω)ᵀᵀ * S * (radMatrix r_task m σ ω)ᵀ -
            μ_S • (1 : Matrix (Fin r_task) (Fin r_task) ℝ)) a a) =
          (σ ^ 2 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin m,
            (if i = j then 0 else S i j) * (radSign (ω a i) * radSign (ω a j)) := fun ω => by
        have h1 : (∑ x : Fin m, (∑ j : Fin m, radSign (ω a j) * (σ / Real.sqrt (m : ℝ)) * S j x) *
              (radSign (ω a x) * (σ / Real.sqrt (m : ℝ)))) =
            (σ ^ 2 / (m : ℝ)) * ∑ j : Fin m, ∑ x : Fin m, S j x * (radSign (ω a j) * radSign (ω a x)) := by
          rw [Finset.mul_sum]
          refine (Finset.sum_congr rfl fun x _ => Finset.sum_mul _ _ _).trans
            (Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_))
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          have hsq : (σ / Real.sqrt (m : ℝ)) * (σ / Real.sqrt (m : ℝ)) = σ ^ 2 / (m : ℝ) := by
            rw [← sq, div_pow, Real.sq_sqrt hm_pos.le]
          calc radSign (ω a j) * (σ / Real.sqrt (m : ℝ)) * S j x * (radSign (ω a x) * (σ / Real.sqrt (m : ℝ)))
              = ((σ / Real.sqrt (m : ℝ)) * (σ / Real.sqrt (m : ℝ))) * (S j x * (radSign (ω a j) * radSign (ω a x))) := by ring
            _ = (σ ^ 2 / (m : ℝ)) * (S j x * (radSign (ω a j) * radSign (ω a x))) := by rw [hsq]
        have hrm : ∀ j : Fin m, radMatrix r_task m σ ω a j =
            radSign (ω a j) * (σ / Real.sqrt (m : ℝ)) := fun _ => rfl
        simp only [Matrix.transpose_transpose, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.mul_apply, Matrix.transpose_apply, hrm]
        rw [h1]; dsimp [μ_S]
        rw [← mul_sub]; congr 1
        have hdiag_one : ∑ i : Fin m, S i i =
            ∑ i : Fin m, S i i * (radSign (ω a i) * radSign (ω a i)) :=
          Finset.sum_congr rfl fun i _ => by rw [← sq, radSign_sq, mul_one]
        rw [hdiag_one, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase Finset.univ (fun j => S i j * (radSign (ω a i) * radSign (ω a j)))
          (Finset.mem_univ i), add_sub_cancel_left]
        symm
        rw [← Finset.add_sum_erase Finset.univ
          (fun j => (if i = j then (0 : ℝ) else S i j) * (radSign (ω a i) * radSign (ω a j)))
          (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_mul, zero_add]
        exact Finset.sum_congr rfl fun j hj => by simp [(Finset.ne_of_mem_erase hj).symm]
      simp_rw [hdiag_rew, mul_pow]; unfold unifExpect; rw [← Finset.mul_sum, mul_div_assoc]
      rw [show (σ ^ 2 / (m : ℝ)) ^ 2 = σ ^ 4 / (m : ℝ) ^ 2 by ring,
        show 2 * σ ^ 4 / (m : ℝ) ^ 2 * frobSq S = (σ ^ 4 / (m : ℝ) ^ 2) * (2 * frobSq S) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hproj : (∑ ω : Fin r_task → RadVec m,
          (∑ i : Fin m, ∑ j : Fin m,
            (if i = j then 0 else S i j) * (radSign (ω a i) * radSign (ω a j))) ^ 2) /
          (Fintype.card (Fin r_task → RadVec m) : ℝ) =
        (∑ w : RadVec m,
          (∑ i : Fin m, ∑ j : Fin m,
            (if i = j then 0 else S i j) * (radSign (w i) * radSign (w j))) ^ 2) /
          (Fintype.card (RadVec m) : ℝ) := by
        let eqv := Equiv.piSplitAt a (fun _ : Fin r_task => RadVec m)
        have hsum_eq := Fintype.sum_equiv eqv
          (fun ω => (∑ i : Fin m, ∑ j : Fin m,
            (if i = j then (0 : ℝ) else S i j) * (radSign (ω a i) * radSign (ω a j))) ^ 2)
          (fun p => (∑ i : Fin m, ∑ j : Fin m,
            (if i = j then (0 : ℝ) else S i j) * (radSign (p.1 i) * radSign (p.1 j))) ^ 2)
          (fun ω => by simp [eqv, Equiv.piSplitAt_apply])
        rw [hsum_eq, Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard_eq : (Fintype.card (Fin r_task → RadVec m) : ℝ) =
            (Fintype.card (RadVec m) : ℝ) *
              (Fintype.card ({ i : Fin r_task // i ≠ a } → RadVec m) : ℝ) := by
          exact_mod_cast (Fintype.card_congr eqv).trans (Fintype.card_prod _ _)
        have hrest_pos : (0 : ℝ) < (Fintype.card ({ i : Fin r_task // i ≠ a } → RadVec m) : ℝ) :=
          Nat.cast_pos.mpr Fintype.card_pos
        rw [hcard_eq, ← Finset.mul_sum, mul_comm (Fintype.card (RadVec m) : ℝ),
          mul_div_mul_left _ _ hrest_pos.ne']
      rw [hproj, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
      let B : Fin m → Fin m → ℝ := fun i j => if i = j then 0 else S i j
      have hexp2 : ∀ w : RadVec m,
          (∑ i : Fin m, ∑ j : Fin m, B i j * (radSign (w i) * radSign (w j))) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            (B i j * B k l) * (radSign (w i) * radSign (w j) * radSign (w k) * radSign (w l)) :=
        fun _ => by
          rw [sq]; simp_rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      change ∑ w : RadVec m, (∑ i : Fin m, ∑ j : Fin m, B i j * (radSign (w i) * radSign (w j))) ^ 2 ≤ _
      simp_rw [hexp2]; rw [sum_pull_four]
      have hquad : ∀ i j k l : Fin m,
          (B i j * B k l) *
            (∑ w : RadVec m, radSign (w i) * radSign (w j) * radSign (w k) * radSign (w l)) =
          ((if i = k ∧ j = l then (B i j) ^ 2 else 0) +
           (if i = l ∧ j = k then B i j * B j i else 0)) *
            (Fintype.card (RadVec m) : ℝ) := fun i j k l => by
        by_cases hij : i = j
        · subst hij; simp [B]
        · by_cases hkl : k = l
          · subst hkl
            have : ¬ (i = k ∧ j = k) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
            simp [B, this]
          · by_cases hik : i = k
            · subst hik
              by_cases hjl : j = l
              · subst hjl
                have hs : (∑ w : RadVec m, radSign (w i) * radSign (w j) * radSign (w i) * radSign (w j)) =
                    (Fintype.card (RadVec m) : ℝ) := by
                  simp [show ∀ w : RadVec m, radSign (w i) * radSign (w j) * radSign (w i) * radSign (w j) = 1 from
                    fun w => by linear_combination h4one_m w i j]
                rw [hs]; simp [Ne.symm hij]; ring
              · have hs0 : (∑ w : RadVec m, radSign (w i) * radSign (w j) * radSign (w i) * radSign (w l)) = 0 :=
                  (Finset.sum_congr rfl fun _ _ => by ring).trans (sum_radSign_prod_four j i i l ⟨Ne.symm hij, Ne.symm hij, hjl⟩)
                rw [hs0]; simp [Ne.symm hij, hjl]
            · by_cases hil : i = l
              · subst hil
                by_cases hjk : j = k
                · subst hjk
                  have hs : (∑ w : RadVec m, radSign (w i) * radSign (w j) * radSign (w j) * radSign (w i)) =
                      (Fintype.card (RadVec m) : ℝ) := by
                    simp [show ∀ w : RadVec m, radSign (w i) * radSign (w j) * radSign (w j) * radSign (w i) = 1 from
                      fun w => by linear_combination h4one_m w i j]
                  rw [hs]; simp [hik]
                · have hs0 : (∑ w : RadVec m, radSign (w i) * radSign (w j) * radSign (w k) * radSign (w i)) = 0 :=
                    (Finset.sum_congr rfl fun _ _ => by ring).trans (sum_radSign_prod_four j i k i ⟨Ne.symm hij, hjk, Ne.symm hij⟩)
                  rw [hs0]; simp [hik, hjk]
              · rw [sum_radSign_prod_four i j k l ⟨hij, hik, hil⟩]; simp [hik, hil]
      simp_rw [hquad, ← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      simp only [Finset.sum_add_distrib, ite_and]
      have hBsym : ∀ i j : Fin m, B j i = B i j := fun i j => by
        dsimp [B]; by_cases h : i = j <;> [ (subst h; simp); (simp [h, Ne.symm h]; exact congrFun (congrFun hS_sym i) j) ]
      have hs1 : (∑ x : Fin m, ∑ x_1 : Fin m, ∑ x_2 : Fin m, ∑ x_3 : Fin m,
          if x = x_2 then if x_1 = x_3 then (B x x_1) ^ 2 else 0 else 0) =
          ∑ i : Fin m, ∑ j : Fin m, (B i j) ^ 2 := by simp
      have hs2 : (∑ x : Fin m, ∑ x_1 : Fin m, ∑ x_2 : Fin m, ∑ x_3 : Fin m,
          if x = x_3 then if x_1 = x_2 then B x x_1 * B x_1 x else 0 else 0) =
          ∑ i : Fin m, ∑ j : Fin m, (B i j) ^ 2 := by simp_rw [hBsym, ← sq]; simp
      rw [hs1, hs2]
      have hBle : ∑ i : Fin m, ∑ j : Fin m, (B i j) ^ 2 ≤ frobSq S :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          dsimp [B]; split_ifs <;> [ (norm_num; exact sq_nonneg _); exact le_rfl ]
      linarith
    · have hoff_rew : ∀ ω : Fin r_task → RadVec m,
          (((radMatrix r_task m σ ω)ᵀᵀ * S * (radMatrix r_task m σ ω)ᵀ -
            μ_S • (1 : Matrix (Fin r_task) (Fin r_task) ℝ)) a b) =
          (σ ^ 2 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin m,
            S i j * (radSign (ω a i) * radSign (ω b j)) := fun ω => by
        have h1 : (∑ j : Fin m, (∑ i : Fin m, radSign (ω a i) * (σ / Real.sqrt (m : ℝ)) * S i j) *
              (radSign (ω b j) * (σ / Real.sqrt (m : ℝ)))) =
            (σ ^ 2 / (m : ℝ)) * ∑ i : Fin m, ∑ j : Fin m, S i j * (radSign (ω a i) * radSign (ω b j)) := by
          rw [Finset.mul_sum]
          refine (Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _).trans
            (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_))
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          have hsq : (σ / Real.sqrt (m : ℝ)) * (σ / Real.sqrt (m : ℝ)) = σ ^ 2 / (m : ℝ) := by
            rw [← sq, div_pow, Real.sq_sqrt hm_pos.le]
          calc radSign (ω a i) * (σ / Real.sqrt (m : ℝ)) * S i j *
                  (radSign (ω b j) * (σ / Real.sqrt (m : ℝ)))
              = ((σ / Real.sqrt (m : ℝ)) * (σ / Real.sqrt (m : ℝ))) *
                  (S i j * (radSign (ω a i) * radSign (ω b j))) := by ring
            _ = (σ ^ 2 / (m : ℝ)) * (S i j * (radSign (ω a i) * radSign (ω b j))) := by rw [hsq]
        have hrma : ∀ i : Fin m, radMatrix r_task m σ ω a i =
            radSign (ω a i) * (σ / Real.sqrt (m : ℝ)) := fun _ => rfl
        have hrmb : ∀ j : Fin m, radMatrix r_task m σ ω b j =
            radSign (ω b j) * (σ / Real.sqrt (m : ℝ)) := fun _ => rfl
        simp only [Matrix.transpose_transpose, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_ne hab, smul_eq_mul, mul_zero, sub_zero, Matrix.mul_apply,
          Matrix.transpose_apply, hrma, hrmb]
        exact h1
      simp_rw [hoff_rew, mul_pow]; unfold unifExpect; rw [← Finset.mul_sum, mul_div_assoc]
      rw [show (σ ^ 2 / (m : ℝ)) ^ 2 = σ ^ 4 / (m : ℝ) ^ 2 by ring]
      suffices heq_off : (∑ ω : Fin r_task → RadVec m,
          (∑ i : Fin m, ∑ j : Fin m, S i j * (radSign (ω a i) * radSign (ω b j))) ^ 2) /
          (Fintype.card (Fin r_task → RadVec m) : ℝ) = frobSq S by
        rw [heq_off, show 2 * σ ^ 4 / (m : ℝ) ^ 2 * frobSq S =
          (σ ^ 4 / (m : ℝ) ^ 2) * frobSq S + (σ ^ 4 / (m : ℝ) ^ 2) * frobSq S by ring]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      rw [div_eq_iff hN.ne']
      have hexp2 : ∀ ω : Fin r_task → RadVec m,
          (∑ i : Fin m, ∑ j : Fin m, S i j * (radSign (ω a i) * radSign (ω b j))) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            (S i j * S k l) * (radSign (ω a i) * radSign (ω a k) * radSign (ω b j) * radSign (ω b l)) :=
        fun _ => by
          rw [sq]; simp_rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hexp2]; rw [sum_pull_four]
      have hoff_pair : ∀ i j k l : Fin m,
          (∑ ω : Fin r_task → RadVec m,
            radSign (ω a i) * radSign (ω a k) * radSign (ω b j) * radSign (ω b l)) =
          if i = k ∧ j = l then (Fintype.card (Fin r_task → RadVec m) : ℝ) else 0 := fun i j k l => by
        by_cases hik : i = k
        · subst hik
          by_cases hjl : j = l
          · subst hjl
            simp [show ∀ ω : Fin r_task → RadVec m,
              radSign (ω a i) * radSign (ω a i) * radSign (ω b j) * radSign (ω b j) = 1 from
                fun ω => by have h2 := radSign_sq (ω a i); have h3 := radSign_sq (ω b j); nlinarith]
          · simp only [true_and, hjl, ↓reduceIte]
            let flipB : (Fin r_task → RadVec m) → (Fin r_task → RadVec m) :=
              fun ω => Function.update ω b (Function.update (ω b) j (!(ω b j)))
            have hbij := Fintype.sum_bijective flipB
              (Function.Involutive.bijective (fun ω => by
                ext r s; dsimp [flipB]
                by_cases hr : r = b <;> [ (subst hr; by_cases hs : s = j <;> simp [Function.update, hs]);
                  simp [Function.update, hr] ]))
              (fun ω => radSign (flipB ω a i) * radSign (flipB ω a i) *
                radSign (flipB ω b j) * radSign (flipB ω b l))
              (fun ω => radSign (ω a i) * radSign (ω a i) * radSign (ω b j) * radSign (ω b l)) (fun _ => rfl)
            have hneg : ∀ ω : Fin r_task → RadVec m,
                radSign (flipB ω a i) * radSign (flipB ω a i) *
                  radSign (flipB ω b j) * radSign (flipB ω b l) =
                -(radSign (ω a i) * radSign (ω a i) * radSign (ω b j) * radSign (ω b l)) := fun ω => by
              dsimp [flipB]
              simp only [Function.update_of_ne hab, Function.update_self,
                Function.update_of_ne (Ne.symm hjl), radSign_not]
              ring
            simp_rw [hneg, Finset.sum_neg_distrib] at hbij; linarith
        · simp only [hik, false_and, ↓reduceIte]
          let flipA : (Fin r_task → RadVec m) → (Fin r_task → RadVec m) :=
            fun ω => Function.update ω a (Function.update (ω a) i (!(ω a i)))
          have hbij := Fintype.sum_bijective flipA
            (Function.Involutive.bijective (fun ω => by
              ext r s; dsimp [flipA]
              by_cases hr : r = a <;> [ (subst hr; by_cases hs : s = i <;> simp [Function.update, hs]);
                simp [Function.update, hr] ]))
            (fun ω => radSign (flipA ω a i) * radSign (flipA ω a k) *
              radSign (flipA ω b j) * radSign (flipA ω b l))
            (fun ω => radSign (ω a i) * radSign (ω a k) * radSign (ω b j) * radSign (ω b l)) (fun _ => rfl)
          have hneg : ∀ ω : Fin r_task → RadVec m,
              radSign (flipA ω a i) * radSign (flipA ω a k) *
                radSign (flipA ω b j) * radSign (flipA ω b l) =
              -(radSign (ω a i) * radSign (ω a k) * radSign (ω b j) * radSign (ω b l)) := fun ω => by
            dsimp [flipA]
            simp only [Function.update_self, Function.update_of_ne (Ne.symm hab),
              Function.update_of_ne (Ne.symm hik), radSign_not]
            ring
          simp_rw [hneg, Finset.sum_neg_distrib] at hbij; linarith
      simp_rw [hoff_pair, ite_and, mul_ite, mul_zero]; simp [frobSq, sq, ← Finset.sum_mul]
  unfold unifExpect
  have hswap : (∑ ω : Fin r_task → RadVec m,
      frobSq ((radMatrix r_task m σ ω)ᵀᵀ * S * (radMatrix r_task m σ ω)ᵀ -
        μ_S • (1 : Matrix (Fin r_task) (Fin r_task) ℝ))) /
      (Fintype.card (Fin r_task → RadVec m) : ℝ) =
      ∑ a : Fin r_task, ∑ b : Fin r_task,
        unifExpect (fun ω : Fin r_task → RadVec m =>
          (((radMatrix r_task m σ ω)ᵀᵀ * S * (radMatrix r_task m σ ω)ᵀ -
            μ_S • (1 : Matrix (Fin r_task) (Fin r_task) ℝ)) a b) ^ 2) := by
    unfold frobSq unifExpect; rw [Finset.sum_div]
    refine (Finset.sum_congr rfl fun ω _ => Finset.sum_div _ _ _).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_))
    refine (Finset.sum_congr rfl fun ω _ => Finset.sum_div _ _ _).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => (Finset.sum_div _ _ _).symm))
  rw [hswap]
  calc ∑ a : Fin r_task, ∑ b : Fin r_task,
          unifExpect (fun ω : Fin r_task → RadVec m =>
            (((radMatrix r_task m σ ω)ᵀᵀ * S * (radMatrix r_task m σ ω)ᵀ -
              μ_S • (1 : Matrix (Fin r_task) (Fin r_task) ℝ)) a b) ^ 2)
      ≤ ∑ _a : Fin r_task, ∑ _b : Fin r_task, ((2 * σ ^ 4 / (m : ℝ) ^ 2) * frobSq S) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hentry a b
    _ = (2 * σ ^ 4 * (r_task : ℝ) ^ 2 / (m : ℝ) ^ 2) * frobSq S := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

end
end Paper.Library.CoherentFitting.RandomEnsemble.KhintchineConeGram
