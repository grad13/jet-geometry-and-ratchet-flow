module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.GrassmannAMGM.SchurComplementInvariance

/-! # Active-Laplacian-Shell Coercivity & Multi-Stage Block-Borel Schur Invariance (limit-purged)
Standalone pure-Mathlib (`v4.35.0`), limit-purged (limit-purged) Master-Theorem formalization:
1. **Master Theorem A**: `orthoFine`, `schurFine`, block-Gram `det` & `PosDef` equivalence, identical
   cancellation of arbitrary inter-stage shears `C₂' = C₁ * S + C₂ * A₂`, and background ratchet growth.
2. **Master Theorem B**: `N`-sample Pythagorean split on any isometric subspace `U` (`Uᵀ * U = 1`),
   coherent-oracle dual energy floor (`0` `1/N²` loss), naive `N × N` NTK collapse (`m < N`), `N`-free
   active-subspace 1-step & finite-horizon Bregman descent (`r_task ≤ m`), and `m < r_task` stall witness. -/

@[expose] public section
namespace Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
open Paper.Library.Common.LinearAlgebra
open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! ## Section 2 — Master Theorem B: `N`-Free Active-Subspace Coercivity & `m < N` Descent -/
/-- **Exact `N`-Sample Active-Subspace Pythagorean Split & Active Energy Floor (limit-purged)**. -/
theorem active_laplacian_pythagorean_energy_floor {N r_task C : ℕ}
    (U : Matrix (Fin N) (Fin r_task) ℝ) (R : Matrix (Fin N) (Fin C) ℝ) (hU : Uᵀ * U = 1) :
    frobSq R = frobSq (Uᵀ * R) + frobSq (R - U * (Uᵀ * R)) ∧
      ∀ {ε_res ε_tail : ℝ}, ε_res ≤ frobSq R → frobSq (R - U * (Uᵀ * R)) ≤ ε_tail →
        ε_res - ε_tail ≤ frobSq (Uᵀ * R) := by
  have hOrth : frobInner (U * (Uᵀ * R)) (R - U * (Uᵀ * R)) = 0 := by
    rw [frobInner_mul_left, Matrix.mul_sub, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, sub_self]; simp [frobInner]
  have hPyth : frobSq R = frobSq (Uᵀ * R) + frobSq (R - U * (Uᵀ * R)) := by
    nth_rw 1 [← add_sub_cancel (U * (Uᵀ * R)) R]; rw [frobSq_add_of_orthog _ _ hOrth, frobSq_isometry_of_gram_one U hU]
  exact ⟨hPyth, fun hRes hTail => by linarith⟩

/-- **Coherent-Oracle First-Order Dual Active-Subspace Energy Floor (limit-purged, `N`-Free)**:
Under `ℓ_curr - ℓ_oracle ≤ frobInner R (U * F_star - F_curr)`, Cauchy–Schwarz on `Fin r_task × Fin C`
bounds `frobSq (Uᵀ * R)` below independent of `N` (zero `1 / N²` pigeonhole loss). -/
theorem active_subspace_oracle_dual_energy_floor {N r_task C : ℕ}
    (U : Matrix (Fin N) (Fin r_task) ℝ) (R F_curr : Matrix (Fin N) (Fin C) ℝ)
    (F_star : Matrix (Fin r_task) (Fin C) ℝ) {ℓ_curr ℓ_oracle : ℝ}
    (hDual : ℓ_curr - ℓ_oracle ≤ frobInner R (U * F_star - F_curr)) :
    (∀ {δ_curr : ℝ}, 0 < frobSq F_star → -δ_curr ≤ frobInner R F_curr → 0 ≤ ℓ_curr - ℓ_oracle - δ_curr →
      (ℓ_curr - ℓ_oracle - δ_curr) ^ 2 / frobSq F_star ≤ frobSq (Uᵀ * R)) ∧
    (Uᵀ * U = 1 → ∀ {δ_perp : ℝ}, 0 < frobSq (F_star - Uᵀ * F_curr) →
      -δ_perp ≤ frobInner (R - U * (Uᵀ * R)) (F_curr - U * (Uᵀ * F_curr)) → 0 ≤ ℓ_curr - ℓ_oracle - δ_perp →
      (ℓ_curr - ℓ_oracle - δ_perp) ^ 2 / frobSq (F_star - Uᵀ * F_curr) ≤ frobSq (Uᵀ * R)) := by
  have hCore : ∀ (G_star : Matrix (Fin r_task) (Fin C) ℝ) (G_rem : Matrix (Fin N) (Fin C) ℝ) {δ : ℝ},
      U * F_star - F_curr = U * G_star - G_rem → 0 < frobSq G_star → -δ ≤ frobInner R G_rem →
      0 ≤ ℓ_curr - ℓ_oracle - δ → (ℓ_curr - ℓ_oracle - δ) ^ 2 / frobSq G_star ≤ frobSq (Uᵀ * R) := by
    intro G_star G_rem δ hEq hGpos hRem hGap
    have hIn : ℓ_curr - ℓ_oracle - δ ≤ frobInner (Uᵀ * R) G_star := by
      have hId : frobInner R (U * G_star - G_rem) = frobInner (Uᵀ * R) G_star - frobInner R G_rem := by
        rw [frobInner_sub_right, frobInner_comm R (U * G_star), frobInner_mul_left, frobInner_comm G_star]
      rw [hEq, hId] at hDual; linarith
    exact (div_le_iff₀ hGpos).mpr ((pow_le_pow_left₀ hGap hIn 2).trans (frobInner_sq_le_mul_frobSq _ _))
  refine ⟨fun hFs hRem hGap => hCore F_star F_curr rfl hFs hRem hGap,
    fun hU {δ_perp} hFs hRem hGap => hCore (F_star - Uᵀ * F_curr) (F_curr - U * (Uᵀ * F_curr))
      (by rw [Matrix.mul_sub]; abel) hFs ?_ hGap⟩
  have hOrth : frobInner (U * (Uᵀ * R)) (F_curr - U * (Uᵀ * F_curr)) = 0 := by
    rw [frobInner_mul_left, Matrix.mul_sub, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, sub_self]; simp [frobInner]
  have hSub := frobInner_sub_right (F_curr - U * (Uᵀ * F_curr)) R (U * (Uᵀ * R))
  linarith [hSub, hOrth, frobInner_comm R (F_curr - U * (Uᵀ * F_curr)),
    frobInner_comm (R - U * (Uᵀ * R)) (F_curr - U * (Uᵀ * F_curr)),
    frobInner_comm (U * (Uᵀ * R)) (F_curr - U * (Uᵀ * F_curr))]

/-- **Overparameterization Failure of the Naive `N × N` Full-Sample NTK (`m < N`)**. -/
theorem underparam_full_ntk_det_zero {N m : ℕ} (hunder : m < N) (H : Matrix (Fin N) (Fin m) ℝ) :
    (H * Hᵀ).det = 0 ∧ (∃ w : Fin N → ℝ, w ≠ 0 ∧ (H * Hᵀ) *ᵥ w = 0) ∧ ¬ (H * Hᵀ).PosDef := by
  obtain ⟨w, hw_ne, hHTw⟩ := under_capacity_exists_kernel_vec hunder Hᵀ
  have hNtk : (H * Hᵀ) *ᵥ w = 0 := by rw [← Matrix.mulVec_mulVec, hHTw, Matrix.mulVec_zero]
  refine ⟨det_eq_zero_of_mulVec_eq_zero (H * Hᵀ) hw_ne hNtk, ⟨w, hw_ne, hNtk⟩, fun hPD => ?_⟩
  have hpos := hPD.dotProduct_mulVec_pos hw_ne; rw [hNtk, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

/-- **Active-Subspace Coercivity Gradient Energy Lower Bound (Clean & Leaky Features, limit-purged)**. -/
theorem active_shell_coercivity_gradient_floor {N m r_task C : ℕ}
    (U : Matrix (Fin N) (Fin r_task) ℝ) (H : Matrix (Fin N) (Fin m) ℝ)
    (R : Matrix (Fin N) (Fin C) ℝ) {μ_act ε_res ε_tail : ℝ}
    (hU : Uᵀ * U = 1) (hμ : 0 ≤ μ_act)
    (hCoerc : ∀ v : Fin r_task → ℝ, μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * H)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H)ᵀ *ᵥ v))
    (hRes : ε_res ≤ frobSq R) (hTail : frobSq (R - U * (Uᵀ * R)) ≤ ε_tail) :
    let P_act := Uᵀ * H
    let H_perp := H - U * P_act
    H_perpᵀ * R = H_perpᵀ * (R - U * (Uᵀ * R)) ∧
      μ_act * (ε_res - ε_tail) ≤ frobSq (P_actᵀ * (Uᵀ * R)) ∧
      ((1 - U * Uᵀ) * H = 0 → μ_act * (ε_res - ε_tail) ≤ frobSq (Hᵀ * R)) ∧
      ∀ {δ_leak θ_leak : ℝ}, 0 ≤ θ_leak → θ_leak ≤ 1 →
        (∀ Z : Matrix (Fin N) (Fin C) ℝ, frobSq (H_perpᵀ * Z) ≤ δ_leak ^ 2 * frobSq Z) →
        δ_leak ^ 2 * ε_tail ≤ θ_leak ^ 2 * (μ_act * (ε_res - ε_tail)) →
        (1 - θ_leak) ^ 2 * μ_act * (ε_res - ε_tail) ≤ frobSq (Hᵀ * R) := by
  intro P_act H_perp
  have hFloor := (active_laplacian_pythagorean_energy_floor U R hU).2 hRes hTail
  have hPerpU : H_perpᵀ * U = 0 := by simp [H_perp, P_act, Matrix.transpose_sub, Matrix.sub_mul, Matrix.transpose_mul, Matrix.mul_assoc, hU]
  have hPerpTail : H_perpᵀ * R = H_perpᵀ * (R - U * (Uᵀ * R)) := by rw [Matrix.mul_sub, ← Matrix.mul_assoc H_perpᵀ U, hPerpU, Matrix.zero_mul, sub_zero]
  have hActFloor : μ_act * frobSq (Uᵀ * R) ≤ frobSq (P_actᵀ * (Uᵀ * R)) := by
    have hL : μ_act * frobSq (Uᵀ * R) =
        ∑ c : Fin C, μ_act * ((fun a => (Uᵀ * R) a c) ⬝ᵥ (fun a => (Uᵀ * R) a c)) := by
      simp only [frobSq]; rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by simp [dotProduct, sq]
    have hR : frobSq (P_actᵀ * (Uᵀ * R)) =
        ∑ c : Fin C, (P_actᵀ *ᵥ fun a => (Uᵀ * R) a c) ⬝ᵥ (P_actᵀ *ᵥ fun a => (Uᵀ * R) a c) := by
      simp only [frobSq]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => by simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, sq]
    rw [hL, hR]; exact Finset.sum_le_sum fun c _ => hCoerc (fun a => (Uᵀ * R) a c)
  have hBase : μ_act * (ε_res - ε_tail) ≤ frobSq (P_actᵀ * (Uᵀ * R)) :=
    (mul_le_mul_of_nonneg_left hFloor hμ).trans hActFloor
  have hDecomp : Hᵀ * R = P_actᵀ * (Uᵀ * R) - (-H_perpᵀ * R) := by
    have hH : H = U * P_act + H_perp := by simp [H_perp]
    nth_rw 1 [hH]; rw [Matrix.transpose_add, Matrix.add_mul, Matrix.transpose_mul,
      Matrix.mul_assoc, Matrix.neg_mul, sub_neg_eq_add]
  refine ⟨hPerpTail, hBase, fun hClean => ?_, fun {δ_leak θ_leak} hθ0 hθ1 hLeak hCap => ?_⟩
  · have hHp0 : H_perp = 0 := by simpa [H_perp, P_act, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] using hClean
    exact (show Hᵀ * R = P_actᵀ * (Uᵀ * R) by
      rw [hDecomp, hHp0, Matrix.transpose_zero, neg_zero, Matrix.zero_mul, sub_zero]) ▸ hBase
  · have hB_le : frobSq (-H_perpᵀ * R) ≤ θ_leak ^ 2 * frobSq (P_actᵀ * (Uᵀ * R)) := by
      rw [show frobSq (-H_perpᵀ * R) = frobSq (H_perpᵀ * (R - U * (Uᵀ * R))) by
        rw [Matrix.neg_mul, ← hPerpTail]; simp [frobSq]]
      exact ((hLeak (R - U * (Uᵀ * R))).trans (mul_le_mul_of_nonneg_left hTail (sq_nonneg δ_leak))).trans
        (hCap.trans (mul_le_mul_of_nonneg_left hBase (sq_nonneg θ_leak)))
    have hRev := rev_triangle_frobSq (P_actᵀ * (Uᵀ * R)) (-H_perpᵀ * R) hθ0 hθ1 hB_le
    rw [← hDecomp] at hRev
    exact ((show (1 - θ_leak) ^ 2 * μ_act * (ε_res - ε_tail) =
      (1 - θ_leak) ^ 2 * (μ_act * (ε_res - ε_tail)) by ring).le.trans
      (mul_le_mul_of_nonneg_left hBase (sq_nonneg _))).trans hRev

/-- **Finite-Horizon `N`-Free Active-Subspace Stopping Theorem (limit-purged)**:
Once `T > (2 / (η c_act)) · loss 0` (`0 ≤ loss t`), `∃ t ≤ T, frobSq (R t) < ε_res` while `det(H(t) H(t)ᵀ) = 0`. -/
theorem active_laplacian_shell_finite_horizon_stopping {N m C : ℕ}
    (T : ℕ) (loss : ℕ → ℝ) (R : ℕ → Matrix (Fin N) (Fin C) ℝ)
    (H : ℕ → Matrix (Fin N) (Fin m) ℝ) {η c_act ε_res : ℝ}
    (hη : 0 < η) (hc : 0 < c_act) (hLoss_nn : ∀ t ≤ T, 0 ≤ loss t)
    (hStep : ∀ t < T, ε_res ≤ frobSq (R t) → loss (t + 1) ≤ loss t - (η / 2) * c_act)
    (hHorizon : (2 / (η * c_act)) * loss 0 < (T : ℝ)) :
    (m < N → ∀ t ≤ T, (H t * (H t)ᵀ).det = 0) ∧ ∃ t ≤ T, frobSq (R t) < ε_res := by
  refine ⟨fun hunder t _ => (underparam_full_ntk_det_zero hunder (H t)).1, ?_⟩
  by_contra hno; push Not at hno
  have hSum : ∑ t ∈ Finset.range T, ((η / 2) * c_act) ≤ ∑ t ∈ Finset.range T, (loss t - loss (t + 1)) :=
    Finset.sum_le_sum fun t ht => by
      have hlt : t < T := Finset.mem_range.mp ht; linarith [hStep t hlt (hno t hlt.le)]
  have hTele : ∑ t ∈ Finset.range T, (loss t - loss (t + 1)) = loss 0 - loss T := (Finset.sum_congr rfl fun _ _ => by ring).trans ((Finset.sum_range_sub (fun t => -loss t) T).trans (by ring))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hTele] at hSum
  have hMul := mul_lt_mul_of_pos_right hHorizon (div_pos (mul_pos hη hc) two_pos)
  have hCancel : (2 / (η * c_act)) * loss 0 * ((η * c_act) / 2) = loss 0 := by field_simp [(mul_pos hη hc).ne']
  linarith [hLoss_nn T le_rfl]

/-- **Non-Vacuity Witness for Sufficient Active Capacity Under Underparameterization (`r_task ≤ m < N`)**. -/
theorem sufficient_active_rank_underparam_witness {N m r_task C : ℕ}
    (hcap : r_task ≤ m) (hunder : m < N) (U : Matrix (Fin N) (Fin r_task) ℝ) (hU : Uᵀ * U = 1) :
    ∃ H : Matrix (Fin N) (Fin m) ℝ, (1 - U * Uᵀ) * H = 0 ∧ (Uᵀ * H) * (Uᵀ * H)ᵀ = 1 ∧
      (∀ v : Fin r_task → ℝ, 1 * (v ⬝ᵥ v) ≤ ((Uᵀ * H)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H)ᵀ *ᵥ v)) ∧
      (∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (H * G) ≤ 1 ^ 2 * frobSq G) ∧ (H * Hᵀ).det = 0 := by
  let E : Matrix (Fin r_task) (Fin m) ℝ := Matrix.of fun a j => if a.1 = j.1 then 1 else 0
  let H : Matrix (Fin N) (Fin m) ℝ := U * E
  have hUtH : Uᵀ * H = E := by dsimp [H]; rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hEET : E * Eᵀ = 1 := by
    ext a b; let ja : Fin m := ⟨a.1, lt_of_lt_of_le a.2 hcap⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ja]
    · simp [E, ja, Fin.ext_iff, eq_comm]
    · exact fun j _ hne => by simp [E, show a.1 ≠ j.1 from fun h => hne (Fin.ext h.symm)]
    · exact fun hmem => (hmem (Finset.mem_univ ja)).elim
  have hClean : (1 - U * Uᵀ) * H = 0 := by
    dsimp [H]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc U Uᵀ, ← Matrix.mul_assoc Uᵀ U,
      hU, Matrix.one_mul, sub_self]
  have hCoerc : ∀ v : Fin r_task → ℝ, 1 * (v ⬝ᵥ v) ≤ ((Uᵀ * H)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H)ᵀ *ᵥ v) := fun v => by
    rw [hUtH, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hEET, Matrix.one_mulVec, one_mul]
  let emb : Fin r_task ↪ Fin m :=
    ⟨fun a => ⟨a.1, lt_of_lt_of_le a.2 hcap⟩, fun a₁ a₂ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)⟩
  have hOp : ∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (H * G) ≤ 1 ^ 2 * frobSq G := fun G => by
    have hEG_apply : ∀ (a : Fin r_task) (c : Fin C), (E * G) a c = G (emb a) c := fun a c => by
      have hval : (emb a).1 = a.1 := rfl
      rw [Matrix.mul_apply, Finset.sum_eq_single (emb a)]
      · simp [E, hval]
      · exact fun j _ hne => by simp [E, show a.1 ≠ j.1 from fun h => hne (Fin.ext (h.symm.trans hval.symm))]
      · exact fun hmem => (hmem (Finset.mem_univ (emb a))).elim
    dsimp [H]; rw [Matrix.mul_assoc, frobSq_isometry_of_gram_one U hU, one_pow, one_mul, frobSq, frobSq]
    rw [Finset.sum_comm]; refine (Finset.sum_le_sum fun c _ => ?_).trans_eq Finset.sum_comm
    have hEqSum : ∑ a : Fin r_task, ((E * G) a c) ^ 2 = ∑ j ∈ Finset.univ.map emb, (G j c) ^ 2 := by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun a _ => by rw [hEG_apply a c]
    rw [hEqSum]; exact Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg (G j c)
  exact ⟨H, hClean, by rw [hUtH, hEET], hCoerc, hOp, (underparam_full_ntk_det_zero hunder H).1⟩

/-- **Honest Under-Capacity Converse (`m < r_task` Active-Subspace Stall Witness, limit-purged)**:
Whenever `m < r_task` (`0 < C`, `0 < ε_res`), for every `H` and isometric `U` (`Uᵀ * U = 1`), there
exists `R = U * V₀` (`frobSq R = ε_res > 0`, `R - U * (Uᵀ * R) = 0`) with `Hᵀ * R = 0`. -/
theorem under_active_rank_stall_witness {N m r_task C : ℕ}
    (hunder_act : m < r_task) (hC : 0 < C) {ε_res : ℝ} (hε : 0 < ε_res)
    (U : Matrix (Fin N) (Fin r_task) ℝ) (hU : Uᵀ * U = 1) (H : Matrix (Fin N) (Fin m) ℝ) :
    ∃ V₀ : Matrix (Fin r_task) (Fin C) ℝ,
      let R := U * V₀
      frobSq R = ε_res ∧ R - U * (Uᵀ * R) = 0 ∧ frobSq (R - U * (Uᵀ * R)) = 0 ∧
        Hᵀ * R = 0 ∧ H * (Hᵀ * R) = 0 := by
  obtain ⟨v, hv_ne, hPv⟩ := under_capacity_exists_kernel_vec hunder_act (Uᵀ * H)ᵀ
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hv_ne
  have hv_pos : 0 < v ⬝ᵥ v := by simpa [dotProduct, sq] using lt_of_lt_of_le (sq_pos_of_ne_zero ha₀) (Finset.single_le_sum (fun a _ => sq_nonneg (v a)) (Finset.mem_univ a₀))
  let α : ℝ := Real.sqrt (ε_res / (v ⬝ᵥ v))
  let c₀ : Fin C := ⟨0, hC⟩
  let V₀ : Matrix (Fin r_task) (Fin C) ℝ := Matrix.of fun a c => if c = c₀ then α * v a else 0
  have hV₀_sq : frobSq V₀ = ε_res := by
    rw [frobSq]
    have hrow : ∀ a : Fin r_task, ∑ c : Fin C, (V₀ a c) ^ 2 = α ^ 2 * (v a) ^ 2 := fun a => by
      rw [Finset.sum_eq_single c₀]
      · simp [V₀]; ring
      · exact fun c _ hne => by simp [V₀, hne]
      · exact fun hmem => (hmem (Finset.mem_univ c₀)).elim
    simp_rw [hrow, ← Finset.mul_sum, show (∑ a : Fin r_task, (v a) ^ 2) = v ⬝ᵥ v by simp [dotProduct, sq],
      show α ^ 2 = ε_res / (v ⬝ᵥ v) from Real.sq_sqrt (div_pos hε hv_pos).le, div_mul_cancel₀ _ hv_pos.ne']
  have hTail0 : U * V₀ - U * (Uᵀ * (U * V₀)) = 0 := by rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul, sub_self]
  have hGrad0 : Hᵀ * (U * V₀) = 0 := by
    rw [← Matrix.mul_assoc, show Hᵀ * U = (Uᵀ * H)ᵀ by simp [Matrix.transpose_mul]]
    ext j c; by_cases hc : c = c₀
    · subst hc
      have hcol : (((Uᵀ * H)ᵀ * V₀) j c₀) = α * (((Uᵀ * H)ᵀ *ᵥ v) j) := by
        simp only [V₀, Matrix.mul_apply, Matrix.of_apply, ↓reduceIte, Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hcol, hPv]; simp
    · simp [V₀, hc, Matrix.mul_apply]
  refine ⟨V₀, ?_⟩; dsimp only
  refine ⟨(frobSq_isometry_of_gram_one U hU V₀).trans hV₀_sq, hTail0, ?_, hGrad0, by rw [hGrad0, Matrix.mul_zero]⟩
  rw [hTail0]; simp [frobSq]

end
end Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
