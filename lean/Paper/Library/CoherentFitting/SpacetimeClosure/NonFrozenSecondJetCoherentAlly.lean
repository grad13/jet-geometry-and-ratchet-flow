module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanDischarge.ActiveShellStability

/-! # `NonFrozenSecondJetCoherentAlly` — 2nd-Jet Multilayer Carry Absorption & Coherent Hidden Descent Ally
Pure `(M2)` (`0 sorry`, zero limits/`sSup`/`HasDerivAt`/`MeasureTheory`, zero Grönwall `exp`, zero `∀ t`/`traj t`
corridor premises): exact `L`-layer Carry decomposition & `S^2` bound (`multilinear_prod_carry_decomp`),
negative-ally simultaneous descent (`second_jet_coherent_hidden_ally_one_step`), `ε_goal`-free constant-`η`
`Nat.rec` trajectory discharge (`nonfrozen_second_jet_constant_eta_discharge`), and `(T2)` discrete-jet backprop
secant agreement (`second_jet_t2_secant_agreement_ally_one_step`). -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.NonFrozenSecondJetCoherentAlly

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
  (frobInner frobInner_self frobInner_comm frobSq_nonneg frobInner_sq_le_mul_frobSq frobInner_mul_left)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (frob_smul frob_add_le frobSq_add_le_two frobInner_add_right frobInner_smul_right frob_sum_le)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Exact Multilinear Carry Expansion & Deterministic `S^2` Carry Bound -/

/-- Frobenius norm `√(frobSq M)`, ordered product `∏ A_ℓ`, prefix/suffix products, linear sum, and `≥ 2` Carry. -/
def frobNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ := Real.sqrt (frobSq M)
def layerProd {n : ℕ} : {L : ℕ} → (Fin L → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 1
  | _ + 1, A => A (Fin.last _) * layerProd (fun ℓ => A ℓ.castSucc)
def layerPrefix {n : ℕ} : {L : ℕ} → (Fin L → Matrix (Fin n) (Fin n) ℝ) → Fin L → Matrix (Fin n) (Fin n) ℝ
  | 0, _, ℓ => Fin.elim0 ℓ
  | _ + 1, A, ℓ =>
      Fin.lastCases (layerProd (fun j => A j.castSucc))
        (fun j => layerPrefix (fun i => A i.castSucc) j) ℓ
def layerSuffix {n : ℕ} : {L : ℕ} → (Fin L → Matrix (Fin n) (Fin n) ℝ) → Fin L → Matrix (Fin n) (Fin n) ℝ
  | 0, _, ℓ => Fin.elim0 ℓ
  | _ + 1, A, ℓ =>
      Fin.lastCases 1
        (fun j => A (Fin.last _) * layerSuffix (fun i => A i.castSucc) j) ℓ
def layerLin {n L : ℕ} (A Δ : Fin L → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ ℓ : Fin L, layerSuffix A ℓ * Δ ℓ * layerPrefix A ℓ
def layerCarry {n L : ℕ} (A Δ : Fin L → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  layerProd (fun ℓ => A ℓ + Δ ℓ) - layerProd A - layerLin A Δ

/-- **Limit-Free Elementary Product Carry Bound (ZERO `Real.exp`)**:
for `r : Fin L → ℝ` with `r_ℓ ≥ 0` and `S = ∑_ℓ r_ℓ ≤ 1`, `∏_ℓ (1 + r_ℓ) ≤ 1 + S + S ^ 2`. -/
theorem prod_one_add_le_one_add_sum_add_sq {L : ℕ} (r : Fin L → ℝ)
    (hr : ∀ ℓ, 0 ≤ r ℓ) (hS : ∑ ℓ : Fin L, r ℓ ≤ 1) :
    ∏ ℓ : Fin L, (1 + r ℓ) ≤ 1 + (∑ ℓ : Fin L, r ℓ) + (∑ ℓ : Fin L, r ℓ) ^ 2 := by
  induction L with
  | zero => simp
  | succ k ih =>
    let r' : Fin k → ℝ := fun j => r j.castSucc
    let S_k := ∑ j : Fin k, r' j
    let a := r (Fin.last k)
    have hSk_nn : 0 ≤ S_k := Finset.sum_nonneg fun j _ => hr j.castSucc
    have ha_nn : 0 ≤ a := hr (Fin.last k)
    have hSk_le : S_k ≤ 1 := by linarith [Fin.sum_univ_castSucc r]
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hmul := mul_le_mul_of_nonneg_right
      (ih r' (fun j => hr j.castSucc) hSk_le) (by linarith : 0 ≤ 1 + a)
    nlinarith [mul_nonneg (mul_nonneg ha_nn hSk_nn) (by linarith : 0 ≤ 1 - S_k), sq_nonneg a]

private lemma layerLin_succ {n k : ℕ} (A Δ : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ) :
    layerLin A Δ = A (Fin.last k) * layerLin (fun j => A j.castSucc) (fun j => Δ j.castSucc) +
      Δ (Fin.last k) * layerProd (fun j => A j.castSucc) := by
  unfold layerLin
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by simp [layerSuffix, layerPrefix, Matrix.mul_assoc]
  · simp [layerSuffix, layerPrefix]

private lemma layerCarry_succ {n k : ℕ} (A Δ : Fin (k + 1) → Matrix (Fin n) (Fin n) ℝ) :
    layerCarry A Δ = A (Fin.last k) * layerCarry (fun j => A j.castSucc) (fun j => Δ j.castSucc) +
      Δ (Fin.last k) *
        (layerProd (fun j => A j.castSucc + Δ j.castSucc) - layerProd (fun j => A j.castSucc)) := by
  unfold layerCarry
  rw [layerLin_succ A Δ]
  change (A (Fin.last k) + Δ (Fin.last k)) * layerProd (fun j => A j.castSucc + Δ j.castSucc) -
      A (Fin.last k) * layerProd (fun j => A j.castSucc) -
      (A (Fin.last k) * layerLin (fun j => A j.castSucc) (fun j => Δ j.castSucc) +
        Δ (Fin.last k) * layerProd (fun j => A j.castSucc)) = _
  simp only [Matrix.add_mul, Matrix.mul_sub]
  abel

private lemma layerProd_carry_norm_ind {n p L : ℕ}
    (A Δ : Fin L → Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {M r : Fin L → ℝ} (hM : ∀ ℓ, 0 ≤ M ℓ) (hr : ∀ ℓ, 0 ≤ r ℓ)
    (hA_op : ∀ ℓ (Z : Matrix (Fin n) (Fin p) ℝ), frobNorm (A ℓ * Z) ≤ M ℓ * frobNorm Z)
    (hΔ_op : ∀ ℓ (Z : Matrix (Fin n) (Fin p) ℝ), frobNorm (Δ ℓ * Z) ≤ (M ℓ * r ℓ) * frobNorm Z) :
    frobNorm (layerProd (fun ℓ => A ℓ + Δ ℓ) * X) ≤
      (∏ ℓ : Fin L, M ℓ) * (∏ ℓ : Fin L, (1 + r ℓ)) * frobNorm X ∧
    frobNorm ((layerProd (fun ℓ => A ℓ + Δ ℓ) - layerProd A) * X) ≤
      (∏ ℓ : Fin L, M ℓ) * (∏ ℓ : Fin L, (1 + r ℓ) - 1) * frobNorm X ∧
    frobNorm (layerCarry A Δ * X) ≤
      (∏ ℓ : Fin L, M ℓ) * (∏ ℓ : Fin L, (1 + r ℓ) - 1 - ∑ ℓ : Fin L, r ℓ) * frobNorm X := by
  induction L with
  | zero =>
    refine ⟨by simp [layerProd], by simp [layerProd, frobNorm, frobSq], ?_⟩
    simp [layerCarry, layerProd, layerLin, frobNorm, frobSq]
  | succ k ih =>
    let A' := fun j : Fin k => A j.castSucc
    let Δ' := fun j : Fin k => Δ j.castSucc
    let a := A (Fin.last k)
    let d := Δ (Fin.last k)
    let M_k := M (Fin.last k)
    let r_k := r (Fin.last k)
    obtain ⟨hP, hD, hC⟩ := ih A' Δ'
      (fun j => hM j.castSucc) (fun j => hr j.castSucc)
      (fun j => hA_op j.castSucc) (fun j => hΔ_op j.castSucc)
    have hcomb : ∀ (U V : Matrix (Fin n) (Fin p) ℝ) {u v : ℝ},
        frobNorm U ≤ u → frobNorm V ≤ v →
        frobNorm (a * U + d * V) ≤ M_k * u + M_k * r_k * v := fun U V {_ _} hu hv => by
      have h1 := (frob_add_le (a * U) (d * V)).trans
        (add_le_add (hA_op (Fin.last k) U) (hΔ_op (Fin.last k) V))
      have h2 := mul_le_mul_of_nonneg_left hu (hM (Fin.last k))
      have h3 := mul_le_mul_of_nonneg_left hv (mul_nonneg (hM (Fin.last k)) (hr (Fin.last k)))
      dsimp only [frobNorm] at h1 h2 h3 ⊢
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [show layerProd (fun ℓ => A ℓ + Δ ℓ) * X =
            a * (layerProd (fun j => A' j + Δ' j) * X) +
              d * (layerProd (fun j => A' j + Δ' j) * X) by
          change ((a + d) * layerProd (fun j => A' j + Δ' j)) * X = _
          rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc],
        Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      exact (hcomb _ _ hP hP).trans_eq (by ring)
    · rw [show (layerProd (fun ℓ => A ℓ + Δ ℓ) - layerProd A) * X =
            a * ((layerProd (fun j => A' j + Δ' j) - layerProd A') * X) +
              d * (layerProd (fun j => A' j + Δ' j) * X) by
          change ((a + d) * layerProd (fun j => A' j + Δ' j) - a * layerProd A') * X = _
          simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel,
        Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      exact (hcomb _ _ hD hP).trans_eq (by ring)
    · rw [show layerCarry A Δ * X =
            a * (layerCarry A' Δ' * X) +
              d * ((layerProd (fun j => A' j + Δ' j) - layerProd A') * X) by
          rw [layerCarry_succ A Δ, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc],
        Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      exact (hcomb _ _ hC hD).trans_eq (by ring)

/-- **Exact Multilinear Carry Expansion & Deterministic `S^2` Carry Bound (`L`-Layer Simultaneous Update)**:
`∏ (A_ℓ + Δ_ℓ) - ∏ A_ℓ = ∑_ℓ P_{>ℓ} Δ_ℓ P_{<ℓ} + Carry_{≥2}` and `‖Carry_{≥2} X‖_F ≤ (∏ M_ℓ)(∑ r_ℓ)^2 ‖X‖_F`
for `∑ r_ℓ ≤ 1 / 2` (ZERO `Real.exp`). -/
theorem multilinear_prod_carry_decomp {n p L : ℕ}
    (A Δ : Fin L → Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {M r : Fin L → ℝ} (hM : ∀ ℓ, 0 ≤ M ℓ) (hr : ∀ ℓ, 0 ≤ r ℓ) (hS : ∑ ℓ : Fin L, r ℓ ≤ 1 / 2)
    (hA_op : ∀ ℓ (Z : Matrix (Fin n) (Fin p) ℝ), frobNorm (A ℓ * Z) ≤ M ℓ * frobNorm Z)
    (hΔ_op : ∀ ℓ (Z : Matrix (Fin n) (Fin p) ℝ), frobNorm (Δ ℓ * Z) ≤ (M ℓ * r ℓ) * frobNorm Z) :
    layerProd (fun ℓ => A ℓ + Δ ℓ) - layerProd A =
      (∑ ℓ : Fin L, layerSuffix A ℓ * Δ ℓ * layerPrefix A ℓ) + layerCarry A Δ ∧
    ∏ ℓ : Fin L, (1 + r ℓ) - 1 - ∑ ℓ : Fin L, r ℓ ≤ (∑ ℓ : Fin L, r ℓ) ^ 2 ∧
    frobNorm (layerCarry A Δ * X) ≤
      (∏ ℓ : Fin L, M ℓ) * (∏ ℓ : Fin L, (1 + r ℓ) - 1 - ∑ ℓ : Fin L, r ℓ) * frobNorm X ∧
    frobNorm (layerCarry A Δ * X) ≤
      (∏ ℓ : Fin L, M ℓ) * (∑ ℓ : Fin L, r ℓ) ^ 2 * frobNorm X := by
  have hprod_le : ∏ ℓ : Fin L, (1 + r ℓ) - 1 - ∑ ℓ : Fin L, r ℓ ≤ (∑ ℓ : Fin L, r ℓ) ^ 2 := by
    linarith [prod_one_add_le_one_add_sum_add_sq r hr (hS.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))]
  have hcarry := (layerProd_carry_norm_ind A Δ X hM hr hA_op hΔ_op).2.2
  refine ⟨by unfold layerCarry layerLin; abel, hprod_le, hcarry, ?_⟩
  exact hcarry.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod_le (Finset.prod_nonneg fun ℓ _ => hM ℓ))
      (Real.sqrt_nonneg _))

/-! ## Section 2 — Coherent Hidden Motion as a NEGATIVE Bregman Descent Ally -/

private lemma frobInner_le_mul_frobNorm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B ≤ frobNorm A * frobNorm B := by
  have hsq : (frobInner A B) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [mul_pow, frobNorm, frobNorm,
      Real.sq_sqrt (frobSq_nonneg A), Real.sq_sqrt (frobSq_nonneg B)]
    exact frobInner_sq_le_mul_frobSq A B
  have hnn : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact (le_abs_self _).trans (by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq)

private lemma frobInner_sum_right {m n : ℕ} {ι : Type*} (S : Finset ι)
    (A : Matrix (Fin m) (Fin n) ℝ) (F : ι → Matrix (Fin m) (Fin n) ℝ) :
    frobInner A (∑ s ∈ S, F s) = ∑ s ∈ S, frobInner A (F s) := by
  classical
  exact Finset.induction_on S (by simp [frobInner]) fun a s ha ih => by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_right, ih]

private lemma frobSq_quad_from_step {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} {L_breg c S H_sum E_hid θ : ℝ}
    (hL : 0 ≤ L_breg) (hE : 0 ≤ E_hid) (hnorm : frobNorm M ≤ |c| * S)
    (hCS : S ^ 2 ≤ H_sum * E_hid) (hcurv : 2 * L_breg * c ^ 2 * H_sum ≤ θ) :
    2 * L_breg * frobSq M ≤ θ * E_hid := by
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
  rw [Real.sq_sqrt (frobSq_nonneg _), mul_pow, sq_abs] at h1
  have h2 := mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_left hCS (sq_nonneg c))) (by linarith : 0 ≤ 2 * L_breg)
  linarith [mul_le_mul_of_nonneg_right hcurv hE,
    show 2 * L_breg * (c ^ 2 * (H_sum * E_hid)) = (2 * L_breg * c ^ 2 * H_sum) * E_hid by ring]

/-- **2nd-Jet Coherent Hidden Motion as a NEGATIVE Bregman Descent Ally (`ε_goal`-Free One-Step Law)**:
under simultaneous update of `W_out` (`η_out`) and ALL `L` hidden layers (`η_hid ℓ`), hidden linear motion
contributes `-∑ ℓ, η_hid ℓ ‖g_{coh,ℓ}‖_F^2 ≤ 0` while Carry and curvature are absorbed at `ε_goal`-free
`η = O(1/L)`, giving `loss (F + ΔF) ≤ loss F - (1/2) (η_out ‖g_out‖_F^2 + ∑ ℓ, η_hid ℓ ‖g_{coh,ℓ}‖_F^2)`. -/
theorem second_jet_coherent_hidden_ally_one_step {N m C L : ℕ} {n_out n_in : Fin L → ℕ}
    (loss : Matrix (Fin N) (Fin C) ℝ → ℝ) (F R : Matrix (Fin N) (Fin C) ℝ)
    (H : Matrix (Fin N) (Fin m) ℝ)
    (J_hid : ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (n_in ℓ)) ℝ → Matrix (Fin N) (Fin C) ℝ)
    (g_coh : ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (n_in ℓ)) ℝ)
    (ΔF_carry ΔF_perp : Matrix (Fin N) (Fin C) ℝ)
    {L_breg η_out Λ_out Λ_hid C_carry R_max B_step : ℝ} {η_hid : Fin L → ℝ}
    (hL_breg : 0 ≤ L_breg)
    (hBreg : ∀ Δ : Matrix (Fin N) (Fin C) ℝ,
      loss (F + Δ) ≤ loss F + frobInner R Δ + (L_breg / 2) * frobSq Δ)
    (hη_out : 0 < η_out) (hη_hid : ∀ ℓ, 0 < η_hid ℓ) (hC_carry : 0 ≤ C_carry)
    (hOp_out : frobSq (H * (Hᵀ * R)) ≤ Λ_out ^ 2 * frobSq (Hᵀ * R))
    (hAdj : ∀ ℓ : Fin L, frobInner R (J_hid ℓ (g_coh ℓ)) = frobSq (g_coh ℓ))
    (hOp_hid : ∀ ℓ : Fin L, frobSq (J_hid ℓ (g_coh ℓ)) ≤ Λ_hid ^ 2 * frobSq (g_coh ℓ))
    (hR_bound : frobNorm R ≤ R_max)
    (hStep_cap : ∑ ℓ : Fin L, η_hid ℓ * frobNorm (g_coh ℓ) ≤ B_step)
    (hCarry_bound : frobNorm ΔF_carry ≤
      C_carry * (∑ ℓ : Fin L, η_hid ℓ * frobNorm (g_coh ℓ)) ^ 2)
    (hPerp_lin : frobInner R ΔF_perp ≤
      (1 / 8 : ℝ) * (η_out * frobSq (Hᵀ * R) + ∑ ℓ : Fin L, η_hid ℓ * frobSq (g_coh ℓ)))
    (hPerp_quad : 2 * L_breg * frobSq ΔF_perp ≤
      (1 / 16 : ℝ) * (η_out * frobSq (Hᵀ * R) + ∑ ℓ : Fin L, η_hid ℓ * frobSq (g_coh ℓ)))
    (hCarry_lin_budget : R_max * C_carry * (∑ ℓ : Fin L, η_hid ℓ) ≤ 1 / 8)
    (hOut_curv : 2 * L_breg * η_out * Λ_out ^ 2 ≤ 3 / 16)
    (hHid_curv : 2 * L_breg * Λ_hid ^ 2 * (∑ ℓ : Fin L, η_hid ℓ) ≤ 1 / 8)
    (hCarry_curv : 2 * L_breg * (C_carry * B_step) ^ 2 * (∑ ℓ : Fin L, η_hid ℓ) ≤ 1 / 16) :
    let g_out := Hᵀ * R
    let ΔF_out := (-η_out) • (H * g_out)
    let ΔF_hid_lin := ∑ ℓ : Fin L, (-η_hid ℓ) • J_hid ℓ (g_coh ℓ)
    let ΔF := ΔF_out + ΔF_hid_lin + ΔF_carry + ΔF_perp
    let E_tot := η_out * frobSq g_out + ∑ ℓ : Fin L, η_hid ℓ * frobSq (g_coh ℓ)
    frobInner R ΔF_out = -η_out * frobSq g_out ∧
    frobInner R ΔF_hid_lin = -(∑ ℓ : Fin L, η_hid ℓ * frobSq (g_coh ℓ)) ∧
    frobInner R (ΔF_carry + ΔF_perp) ≤ (1 / 4 : ℝ) * E_tot ∧
    (L_breg / 2) * frobSq ΔF ≤ (1 / 4 : ℝ) * E_tot ∧
    loss (F + ΔF) ≤ loss F - (1 / 2 : ℝ) * E_tot := by
  intro g_out ΔF_out ΔF_hid_lin ΔF E_tot
  let E_out := η_out * frobSq g_out
  let E_hid := ∑ ℓ : Fin L, η_hid ℓ * frobSq (g_coh ℓ)
  let H_sum := ∑ ℓ : Fin L, η_hid ℓ
  let S_step := ∑ ℓ : Fin L, η_hid ℓ * frobNorm (g_coh ℓ)
  have hE_out_nn : 0 ≤ E_out := mul_nonneg hη_out.le (frobSq_nonneg _)
  have hE_hid_nn : 0 ≤ E_hid :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (hη_hid ℓ).le (frobSq_nonneg _)
  have hS_nn : 0 ≤ S_step :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (hη_hid ℓ).le (Real.sqrt_nonneg _)
  have hCS : S_step ^ 2 ≤ H_sum * E_hid := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ℓ : Fin L => Real.sqrt (η_hid ℓ))
      (fun ℓ : Fin L => Real.sqrt (η_hid ℓ) * frobNorm (g_coh ℓ))
    have h1 : ∑ ℓ : Fin L, Real.sqrt (η_hid ℓ) *
        (Real.sqrt (η_hid ℓ) * frobNorm (g_coh ℓ)) = S_step :=
      Finset.sum_congr rfl fun ℓ _ => by rw [← mul_assoc, Real.mul_self_sqrt (hη_hid ℓ).le]
    have h2 : ∑ ℓ : Fin L, (Real.sqrt (η_hid ℓ)) ^ 2 = H_sum :=
      Finset.sum_congr rfl fun ℓ _ => Real.sq_sqrt (hη_hid ℓ).le
    have h3 : ∑ ℓ : Fin L, (Real.sqrt (η_hid ℓ) * frobNorm (g_coh ℓ)) ^ 2 = E_hid :=
      Finset.sum_congr rfl fun ℓ _ => by
        rw [mul_pow, Real.sq_sqrt (hη_hid ℓ).le, frobNorm, Real.sq_sqrt (frobSq_nonneg _)]
    rwa [h1, h2, h3] at h
  have hIn_out : frobInner R ΔF_out = -η_out * frobSq g_out := by
    dsimp only [ΔF_out]
    rw [frobInner_smul_right, frobInner_comm, frobInner_mul_left, frobInner_self]
  have hIn_hid : frobInner R ΔF_hid_lin = -E_hid := by
    dsimp only [ΔF_hid_lin, E_hid]
    rw [frobInner_sum_right, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ℓ _ => by rw [frobInner_smul_right, hAdj ℓ]; ring
  have hIn_carry : frobInner R ΔF_carry ≤ (1 / 8 : ℝ) * E_hid := by
    have h1 := (frobInner_le_mul_frobNorm R ΔF_carry).trans
      (mul_le_mul hR_bound hCarry_bound (Real.sqrt_nonneg _)
        ((Real.sqrt_nonneg _).trans hR_bound))
    have h2 := mul_le_mul_of_nonneg_left hCS
      (mul_nonneg ((Real.sqrt_nonneg _).trans hR_bound) hC_carry)
    linarith [mul_le_mul_of_nonneg_right hCarry_lin_budget hE_hid_nn,
      show R_max * C_carry * (H_sum * E_hid) = (R_max * C_carry * H_sum) * E_hid by ring]
  have hIn_res : frobInner R (ΔF_carry + ΔF_perp) ≤ (1 / 4 : ℝ) * E_tot := by
    rw [frobInner_add_right]
    change _ ≤ (1 / 4 : ℝ) * (E_out + E_hid)
    linarith
  have hQ_out : 2 * L_breg * frobSq ΔF_out ≤ (3 / 16 : ℝ) * E_out := by
    have hsq : frobSq ΔF_out = η_out ^ 2 * frobSq (H * g_out) := by
      have h := congrArg (· ^ 2) (frob_smul (-η_out) (H * g_out))
      rwa [Real.sq_sqrt (frobSq_nonneg _), mul_pow, abs_neg, sq_abs,
        Real.sq_sqrt (frobSq_nonneg _)] at h
    rw [hsq]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hOp_out (sq_nonneg η_out)) (by linarith : 0 ≤ 2 * L_breg)
    linarith [mul_le_mul_of_nonneg_right hOut_curv hE_out_nn,
      show 2 * L_breg * (η_out ^ 2 * (Λ_out ^ 2 * frobSq g_out)) =
        (2 * L_breg * η_out * Λ_out ^ 2) * E_out by dsimp [E_out]; ring]
  have hnorm_hid : frobNorm ΔF_hid_lin ≤ |Λ_hid| * S_step :=
    (frob_sum_le Finset.univ _).trans (by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [frob_smul, abs_neg, abs_of_pos (hη_hid ℓ)]
      have hJ : frobNorm (J_hid ℓ (g_coh ℓ)) ≤ |Λ_hid| * frobNorm (g_coh ℓ) := by
        rw [frobNorm, frobNorm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg Λ_hid)]
        exact Real.sqrt_le_sqrt (hOp_hid ℓ)
      have hm := mul_le_mul_of_nonneg_left hJ (hη_hid ℓ).le
      dsimp only [frobNorm] at hm ⊢
      linarith)
  have hQ_hid : 2 * L_breg * frobSq ΔF_hid_lin ≤ (1 / 8 : ℝ) * E_hid :=
    frobSq_quad_from_step hL_breg hE_hid_nn hnorm_hid hCS hHid_curv
  have hnorm_carry : frobNorm ΔF_carry ≤ |C_carry * B_step| * S_step :=
    hCarry_bound.trans (by
      rw [sq, ← mul_assoc, abs_of_nonneg (mul_nonneg hC_carry (hS_nn.trans hStep_cap))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hStep_cap hC_carry) hS_nn)
  have hQ_carry : 2 * L_breg * frobSq ΔF_carry ≤ (1 / 16 : ℝ) * E_hid :=
    frobSq_quad_from_step hL_breg hE_hid_nn hnorm_carry hCS hCarry_curv
  have hQuad : (L_breg / 2) * frobSq ΔF ≤ (1 / 4 : ℝ) * E_tot := by
    have h4 : frobSq ΔF ≤ 4 * (frobSq ΔF_out + frobSq ΔF_hid_lin + frobSq ΔF_carry + frobSq ΔF_perp) := by
      dsimp only [ΔF]
      rw [show ΔF_out + ΔF_hid_lin + ΔF_carry + ΔF_perp =
        (ΔF_out + ΔF_hid_lin) + (ΔF_carry + ΔF_perp) by abel]
      linarith [frobSq_add_le_two (ΔF_out + ΔF_hid_lin) (ΔF_carry + ΔF_perp),
        frobSq_add_le_two ΔF_out ΔF_hid_lin, frobSq_add_le_two ΔF_carry ΔF_perp]
    have hm := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ L_breg / 2)
    change _ ≤ (1 / 4 : ℝ) * (E_out + E_hid)
    linarith
  have hDesc : loss (F + ΔF) ≤ loss F - (1 / 2 : ℝ) * E_tot := by
    have hB := hBreg ΔF
    have hIn_all :
        frobInner R ΔF =
          frobInner R ΔF_out + frobInner R ΔF_hid_lin + frobInner R (ΔF_carry + ΔF_perp) := by
      dsimp only [ΔF]
      rw [show ΔF_out + ΔF_hid_lin + ΔF_carry + ΔF_perp =
            (ΔF_out + ΔF_hid_lin) + (ΔF_carry + ΔF_perp) by abel,
        frobInner_add_right, frobInner_add_right]
    change _ ≤ loss F - (1 / 2 : ℝ) * (E_out + E_hid)
    dsimp only [E_out] at hIn_res hQuad ⊢
    linarith
  exact ⟨hIn_out, hIn_hid, hIn_res, hQuad, hDesc⟩

/-! ## Section 3 — Unfrozen `ε_goal`-Free Constant-`η` Simultaneous Trajectory Discharge -/

private lemma bregman_energy_arrival {loss_t E_t : ℕ → ℝ} (hnn : ∀ t, 0 ≤ loss_t t)
    (hdrop : ∀ t, loss_t (t + 1) ≤ loss_t t - (1 / 2 : ℝ) * E_t t) :
    (∀ T : ℕ, ∑ s ∈ Finset.range T, E_t s ≤ 2 * loss_t 0) ∧
    (∀ {ε_goal c_step : ℝ}, 0 < c_step → (∀ t, ε_goal < loss_t t → c_step ≤ E_t t) →
      ∃ τ_star ≤ Nat.ceil (2 * loss_t 0 / c_step) + 1,
        loss_t τ_star ≤ ε_goal ∧ ∀ t < τ_star, ε_goal < loss_t t) := by
  have hTele : ∀ T : ℕ, loss_t T + (1 / 2 : ℝ) * (∑ s ∈ Finset.range T, E_t s) ≤ loss_t 0 :=
    fun T => by
      induction T with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ]; linarith [hdrop k]
  have hQuench : ∀ T : ℕ, ∑ s ∈ Finset.range T, E_t s ≤ 2 * loss_t 0 := fun T => by
    linarith [hTele T, hnn T]
  refine ⟨hQuench, fun {ε_goal c_step} hc hFloor => ?_⟩
  let T_max : ℕ := Nat.ceil (2 * loss_t 0 / c_step) + 1
  have hex : ∃ t ≤ T_max, loss_t t ≤ ε_goal := by
    by_contra hno
    push Not at hno
    have hsum_lb : (T_max : ℝ) * c_step ≤ ∑ s ∈ Finset.range T_max, E_t s := by
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum fun s (hs : s ∈ Finset.range T_max) =>
          hFloor s (hno s (Finset.mem_range.mp hs).le)
    have hT_gt : 2 * loss_t 0 < (T_max : ℝ) * c_step := (div_lt_iff₀ hc).mp (by
      have hceil := Nat.le_ceil (2 * loss_t 0 / c_step)
      push_cast [T_max]
      linarith)
    linarith [hQuench T_max]
  classical
  obtain ⟨t_arr, htT, ht_le⟩ := hex
  have hexP : ∃ t, loss_t t ≤ ε_goal := ⟨t_arr, ht_le⟩
  exact ⟨Nat.find hexP, (Nat.find_min' hexP ht_le).trans htT,
    Nat.find_spec hexP, fun t ht => lt_of_not_ge (Nat.find_min hexP ht)⟩

/-- **Unfrozen `ε_goal`-Free Constant-`η` Simultaneous Trajectory Discharge (`Nat.rec`)**:
ONE `ε_goal`-independent step-size vector `(η_out, η_hid)` and ONE `Nat.rec` trajectory `traj`,
proving all-time descent, Bregman self-quenching `∑ E_step ≤ 2 L_0`, and arrival `≤ ⌈2 L_0/(η_out c_act)⌉ + 1`. -/
theorem nonfrozen_second_jet_constant_eta_discharge {N m C L : ℕ} {n_out n_in : Fin L → ℕ} {Θ : Type*}
    (step : Θ → Θ) (θ_0 : Θ) (StateInv : Θ → Prop) (hState0 : StateInv θ_0)
    (H_map : Θ → Matrix (Fin N) (Fin m) ℝ) (F_map : Θ → Matrix (Fin N) (Fin C) ℝ)
    (loss : Matrix (Fin N) (Fin C) ℝ → ℝ)
    (R_grad : Matrix (Fin N) (Fin C) ℝ → Matrix (Fin N) (Fin C) ℝ)
    (J_hid : Θ → ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (n_in ℓ)) ℝ → Matrix (Fin N) (Fin C) ℝ)
    (g_coh : Θ → ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (n_in ℓ)) ℝ)
    (ΔF_carry ΔF_perp : Θ → Matrix (Fin N) (Fin C) ℝ)
    {L_breg η_out Λ_out Λ_hid C_carry R_max B_step : ℝ} {η_hid : Fin L → ℝ}
    (hL_breg : 0 ≤ L_breg) (hLoss_nn : ∀ F, 0 ≤ loss F)
    (hBreg_loss : ∀ F Δ, loss (F + Δ) ≤ loss F + frobInner (R_grad F) Δ + (L_breg / 2) * frobSq Δ)
    (hη_out : 0 < η_out) (hη_hid : ∀ ℓ, 0 < η_hid ℓ) (hC_carry : 0 ≤ C_carry)
    (hCarry_lin_budget : R_max * C_carry * (∑ ℓ : Fin L, η_hid ℓ) ≤ 1 / 8)
    (hOut_curv : 2 * L_breg * η_out * Λ_out ^ 2 ≤ 3 / 16)
    (hHid_curv : 2 * L_breg * Λ_hid ^ 2 * (∑ ℓ : Fin L, η_hid ℓ) ≤ 1 / 8)
    (hCarry_curv : 2 * L_breg * (C_carry * B_step) ^ 2 * (∑ ℓ : Fin L, η_hid ℓ) ≤ 1 / 16)
    (hStep_inv : ∀ θ, StateInv θ →
      let R := R_grad (F_map θ)
      let g_o := (H_map θ)ᵀ * R
      let E_θ := η_out * frobSq g_o + ∑ ℓ : Fin L, η_hid ℓ * frobSq (g_coh θ ℓ)
      StateInv (step θ) ∧ F_map (step θ) = F_map θ + ((-η_out) • (H_map θ * g_o) +
        (∑ ℓ : Fin L, (-η_hid ℓ) • J_hid θ ℓ (g_coh θ ℓ)) + ΔF_carry θ + ΔF_perp θ) ∧
      frobSq (H_map θ * g_o) ≤ Λ_out ^ 2 * frobSq g_o ∧
      (∀ ℓ : Fin L, frobInner R (J_hid θ ℓ (g_coh θ ℓ)) = frobSq (g_coh θ ℓ)) ∧
      (∀ ℓ : Fin L, frobSq (J_hid θ ℓ (g_coh θ ℓ)) ≤ Λ_hid ^ 2 * frobSq (g_coh θ ℓ)) ∧
      frobNorm R ≤ R_max ∧ ∑ ℓ : Fin L, η_hid ℓ * frobNorm (g_coh θ ℓ) ≤ B_step ∧
      frobNorm (ΔF_carry θ) ≤ C_carry * (∑ ℓ : Fin L, η_hid ℓ * frobNorm (g_coh θ ℓ)) ^ 2 ∧
      frobInner R (ΔF_perp θ) ≤ (1 / 8 : ℝ) * E_θ ∧
      2 * L_breg * frobSq (ΔF_perp θ) ≤ (1 / 16 : ℝ) * E_θ) :
    let traj : ℕ → Θ := fun t => Nat.rec θ_0 (fun _ θ => step θ) t
    let L_0 := loss (F_map θ_0)
    let g_out := fun t => (H_map (traj t))ᵀ * R_grad (F_map (traj t))
    let E_step := fun t => η_out * frobSq (g_out t) + ∑ ℓ : Fin L, η_hid ℓ * frobSq (g_coh (traj t) ℓ)
    (∀ t : ℕ, StateInv (traj t) ∧
      loss (F_map (traj (t + 1))) ≤ loss (F_map (traj t)) - (1 / 2 : ℝ) * E_step t) ∧
    (∀ T : ℕ, ∑ s ∈ Finset.range T, E_step s ≤ 2 * L_0) ∧
    (∀ (ε_goal c_act : ℝ), 0 < ε_goal → 0 < c_act →
      (∀ θ, StateInv θ → ε_goal < loss (F_map θ) →
        η_out * c_act ≤
          η_out * frobSq ((H_map θ)ᵀ * R_grad (F_map θ)) +
            ∑ ℓ : Fin L, η_hid ℓ * frobSq (g_coh θ ℓ)) →
      ∃ τ_star ≤ Nat.ceil (2 * L_0 / (η_out * c_act)) + 1,
        loss (F_map (traj τ_star)) ≤ ε_goal ∧
        (∀ t < τ_star, ε_goal < loss (F_map (traj t))) ∧
        ∑ s ∈ Finset.range τ_star, E_step s ≤ 2 * L_0 ∧
        (∀ ℓ : Fin L,
          ∑ s ∈ Finset.range τ_star, η_hid ℓ * frobSq (g_coh (traj s) ℓ) ≤ 2 * L_0)) := by
  intro traj L_0 g_out E_step
  have hInv : ∀ t : ℕ, StateInv (traj t) :=
    fun t => Nat.rec hState0 (fun k ih => (hStep_inv (traj k) ih).1) t
  have hDrop : ∀ t : ℕ,
      loss (F_map (traj (t + 1))) ≤ loss (F_map (traj t)) - (1 / 2 : ℝ) * E_step t := fun t => by
    obtain ⟨_, hF_eq, hOp_o, hAdj, hOp_h, hRb, hSc, hCb, hPl, hPq⟩ := hStep_inv (traj t) (hInv t)
    have h1 := (second_jet_coherent_hidden_ally_one_step loss (F_map (traj t))
      (R_grad (F_map (traj t))) (H_map (traj t)) (J_hid (traj t)) (g_coh (traj t))
      (ΔF_carry (traj t)) (ΔF_perp (traj t))
      hL_breg (hBreg_loss (F_map (traj t))) hη_out hη_hid hC_carry hOp_o hAdj hOp_h hRb hSc hCb
      hPl hPq hCarry_lin_budget hOut_curv hHid_curv hCarry_curv).2.2.2.2
    change loss (F_map (step (traj t))) ≤ _
    rw [hF_eq]
    exact h1
  obtain ⟨hQuench, hArr⟩ := bregman_energy_arrival (fun t => hLoss_nn (F_map (traj t))) hDrop
  refine ⟨fun t => ⟨hInv t, hDrop t⟩, hQuench, fun ε_goal c_act _ hc_act hFloor => ?_⟩
  obtain ⟨τ_star, hτT, hτ_le, hτ_min⟩ :=
    hArr (mul_pos hη_out hc_act) (fun t hlt => hFloor (traj t) (hInv t) hlt)
  refine ⟨τ_star, hτT, hτ_le, hτ_min, hQuench τ_star, fun ℓ =>
    (Finset.sum_le_sum fun s _ => ?_).trans (hQuench τ_star)⟩
  have hs := Finset.single_le_sum
    (fun j _ => mul_nonneg (hη_hid j).le (frobSq_nonneg (g_coh (traj s) j))) (Finset.mem_univ ℓ)
  dsimp only [E_step]
  linarith [mul_nonneg hη_out.le (frobSq_nonneg (g_out s))]

/-! ## Section 4 — `(T2)` Discrete-Jet Backprop Bulk Secant Agreement -/

/-- **Discrete-Jet `(T2)` Secant-Agreement Ally Descent (One-Step Law)**: splitting
`ΔF_hid_true = ΔF_hid_sym + ΔF_sec_err` with `‖ΔF_sec_err‖_F ≤ ε_ally * G_hid` (zero at `ε_ally = 0`)
wires `ΔF_sec_err` into `second_jet_coherent_hidden_ally_one_step`, preserving ally descent. -/
theorem second_jet_t2_secant_agreement_ally_one_step {N m C L : ℕ} {n_out n_in : Fin L → ℕ}
    (loss : Matrix (Fin N) (Fin C) ℝ → ℝ) (F R : Matrix (Fin N) (Fin C) ℝ)
    (H : Matrix (Fin N) (Fin m) ℝ)
    (J_hid : ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (n_in ℓ)) ℝ → Matrix (Fin N) (Fin C) ℝ)
    (g_coh : ∀ ℓ : Fin L, Matrix (Fin (n_out ℓ)) (Fin (n_in ℓ)) ℝ)
    (ΔF_hid_true ΔF_sec_err ΔF_carry : Matrix (Fin N) (Fin C) ℝ)
    {L_breg η_out η_hid Λ_out Λ_hid C_carry R_max B_step c_ally E_grad ε_ally G_hid : ℝ}
    (hL_breg : 0 ≤ L_breg) (hη_out : 0 < η_out) (hη_hid : 0 < η_hid) (hC_carry : 0 ≤ C_carry)
    (hBreg : ∀ Δ : Matrix (Fin N) (Fin C) ℝ,
      loss (F + Δ) ≤ loss F + frobInner R Δ + (L_breg / 2) * frobSq Δ)
    (hOp_out : frobSq (H * (Hᵀ * R)) ≤ Λ_out ^ 2 * frobSq (Hᵀ * R))
    (hAdj : ∀ ℓ : Fin L, frobInner R (J_hid ℓ (g_coh ℓ)) = frobSq (g_coh ℓ))
    (hOp_hid : ∀ ℓ : Fin L, frobSq (J_hid ℓ (g_coh ℓ)) ≤ Λ_hid ^ 2 * frobSq (g_coh ℓ))
    (hR_bound : frobNorm R ≤ R_max)
    (hStep_cap : ∑ ℓ : Fin L, η_hid * frobNorm (g_coh ℓ) ≤ B_step)
    (hCarry_bound : frobNorm ΔF_carry ≤
      C_carry * (∑ ℓ : Fin L, η_hid * frobNorm (g_coh ℓ)) ^ 2)
    (hCarry_lin_budget : R_max * C_carry * ((L : ℝ) * η_hid) ≤ 1 / 8)
    (hOut_curv : 2 * L_breg * η_out * Λ_out ^ 2 ≤ 3 / 16)
    (hHid_curv : 2 * L_breg * Λ_hid ^ 2 * ((L : ℝ) * η_hid) ≤ 1 / 8)
    (hCarry_curv : 2 * L_breg * (C_carry * B_step) ^ 2 * ((L : ℝ) * η_hid) ≤ 1 / 16)
    (hSplit : ΔF_hid_true = (∑ ℓ : Fin L, (-η_hid) • J_hid ℓ (g_coh ℓ)) + ΔF_sec_err)
    (hAlly_floor : c_ally * E_grad ≤ ∑ ℓ : Fin L, frobSq (g_coh ℓ))
    (hSec_err : frobNorm ΔF_sec_err ≤ ε_ally * G_hid)
    (hSec_lin : R_max * (ε_ally * G_hid) ≤ (1 / 8 : ℝ) * (η_hid * c_ally * E_grad))
    (hSec_quad : 2 * L_breg * (ε_ally * G_hid) ^ 2 ≤ (1 / 16 : ℝ) * (η_hid * c_ally * E_grad)) :
    let g_out := Hᵀ * R
    let ΔF_out := (-η_out) • (H * g_out)
    let ΔF_hid_sym := ∑ ℓ : Fin L, (-η_hid) • J_hid ℓ (g_coh ℓ)
    let E_tot := η_out * frobSq g_out + ∑ ℓ : Fin L, η_hid * frobSq (g_coh ℓ)
    frobInner R ΔF_hid_sym ≤ -η_hid * c_ally * E_grad ∧
    (ε_ally = 0 → ΔF_sec_err = 0 ∧ ΔF_hid_true = ΔF_hid_sym) ∧
    frobInner R (ΔF_carry + ΔF_sec_err) ≤ (1 / 4 : ℝ) * E_tot ∧
    loss (F + (ΔF_out + ΔF_hid_true + ΔF_carry)) ≤ loss F - (1 / 2 : ℝ) * E_tot ∧
    loss (F + (ΔF_out + ΔF_hid_true + ΔF_carry)) ≤
      loss F - (1 / 2 : ℝ) * (η_out * frobSq g_out + η_hid * c_ally * E_grad) := by
  intro g_out ΔF_out ΔF_hid_sym E_tot
  have hAlly_sum : η_hid * c_ally * E_grad ≤ ∑ ℓ : Fin L, η_hid * frobSq (g_coh ℓ) := by
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left hAlly_floor hη_hid.le
  have hAlly_E : η_hid * c_ally * E_grad ≤ E_tot := by
    dsimp only [E_tot]
    linarith [mul_nonneg hη_out.le (frobSq_nonneg g_out)]
  have hPerp_lin : frobInner R ΔF_sec_err ≤ (1 / 8 : ℝ) * E_tot := by
    have h1 := (frobInner_le_mul_frobNorm R ΔF_sec_err).trans
      (mul_le_mul hR_bound hSec_err (Real.sqrt_nonneg _)
        ((Real.sqrt_nonneg _).trans hR_bound))
    linarith
  have hPerp_quad : 2 * L_breg * frobSq ΔF_sec_err ≤ (1 / 16 : ℝ) * E_tot := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (show Real.sqrt (frobSq ΔF_sec_err) ≤ ε_ally * G_hid from hSec_err) 2
    rw [Real.sq_sqrt (frobSq_nonneg _)] at h1
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * L_breg)]
  have hH_sum : (∑ _ℓ : Fin L, η_hid) = (L : ℝ) * η_hid := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hBase := second_jet_coherent_hidden_ally_one_step loss F R H J_hid g_coh
    ΔF_carry ΔF_sec_err (η_hid := fun _ => η_hid)
    hL_breg hBreg hη_out (fun _ => hη_hid) hC_carry hOp_out hAdj hOp_hid
    hR_bound hStep_cap hCarry_bound hPerp_lin hPerp_quad
    (by rw [hH_sum]; exact hCarry_lin_budget) hOut_curv
    (by rw [hH_sum]; exact hHid_curv) (by rw [hH_sum]; exact hCarry_curv)
  have hZero : ε_ally = 0 → ΔF_sec_err = 0 ∧ ΔF_hid_true = ΔF_hid_sym := fun hε0 => by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by simpa [hε0, frobNorm] using hSec_err) 2
    rw [Real.sq_sqrt (frobSq_nonneg _), sq, zero_mul] at h1
    have hzero : frobSq ΔF_sec_err = 0 := le_antisymm h1 (frobSq_nonneg _)
    have hmat0 : ΔF_sec_err = 0 := by
      ext i j
      have hij :=
        (Finset.single_le_sum (fun b _ => sq_nonneg (ΔF_sec_err i b)) (Finset.mem_univ j)).trans
          (Finset.single_le_sum
            (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (ΔF_sec_err a b))
            (Finset.mem_univ i))
      exact sq_eq_zero_iff.mp (le_antisymm (hij.trans_eq hzero) (sq_nonneg _))
    exact ⟨hmat0, by rw [hSplit, hmat0, add_zero]⟩
  have hDesc : loss (F + (ΔF_out + ΔF_hid_true + ΔF_carry)) ≤ loss F - (1 / 2 : ℝ) * E_tot := by
    rw [show ΔF_out + ΔF_hid_true + ΔF_carry = ΔF_out + ΔF_hid_sym + ΔF_carry + ΔF_sec_err by
      rw [hSplit]
      dsimp only [ΔF_hid_sym]
      abel]
    exact hBase.2.2.2.2
  exact ⟨by linarith [hBase.2.1, hAlly_sum], hZero, hBase.2.2.1, hDesc, by linarith [hDesc, hAlly_sum]⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.NonFrozenSecondJetCoherentAlly
