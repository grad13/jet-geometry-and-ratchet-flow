module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.RatchetFlow.ConesAndBregman.BorelSylvesterFoliation
public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Mathlib.Tactic

/-!
# Paper.Library.RatchetFlow.ConesAndBregman.BorelTreePushforward — Lorentzian Trace, Tree Pushforward & Bianchi Propagation

Arbitrary-rank `L = 1` boost Lorentzian trace law (`borelSylvester_indefinite_trace_and_skew_step`),
activation-universal binary tree-Haar depth pushforward (`borelSylvester_universal_tree_pushforward`), and
exact nonlinear Bianchi / balance propagation (`borelSylvester_balance_propagation`).
-/

namespace Paper.Library.RatchetFlow.ConesAndBregman.BorelSylvesterFoliation
open Paper.Library.Common.LinearAlgebra

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Thm 4**: Arbitrary-Rank L = 1 Boost Lorentzian Trace Law & Exact Finite-η² Violation. -/
theorem borelSylvester_indefinite_trace_and_skew_step {r m : ℕ}
    (G0 G0_inv R : Matrix (Fin r) (Fin r) ℝ)
    (hG0_sym : G0ᵀ = G0) (hG0_inv_sym : G0_invᵀ = G0_inv) (hG0_mul : G0 * G0_inv = 1)
    (H1 P1 : Matrix (Fin m) (Fin r) ℝ) (η_tilde : ℝ) :
    let H1' := H1 + η_tilde • (P1 * R * G0)
    let P1' := P1 + η_tilde • (H1 * Rᵀ)
    let G1 := H1ᵀ * H1; let D1 := P1ᵀ * P1
    let G1' := H1'ᵀ * H1'; let D1' := P1'ᵀ * P1'
    let K1 := (Rᵀ * R * G1).trace
    let K0 := (Rᵀ * D1 * R * G0).trace
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) (η_tilde • (G0 * Rᵀ)) (η_tilde • R) 1)ᵀ *
      Matrix.fromBlocks (-G0_inv) 0 0 (1 : Matrix (Fin r) (Fin r) ℝ) *
      Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) (η_tilde • (G0 * Rᵀ)) (η_tilde • R) 1 =
      Matrix.fromBlocks (-G0_inv + η_tilde ^ 2 • (Rᵀ * R)) 0 0 (1 - η_tilde ^ 2 • (R * G0 * Rᵀ)) ∧
    (D1' - G0_inv * G1').trace - (D1 - G0_inv * G1).trace = η_tilde ^ 2 * (K1 - K0) ∧
    angularMomentum H1' P1' - angularMomentum H1 P1 =
      η_tilde • (H1 * (R - Rᵀ) * H1ᵀ + P1 * (R * G0 - G0 * Rᵀ) * P1ᵀ) +
        η_tilde ^ 2 • (P1 * R * G0 * R * H1ᵀ - H1 * Rᵀ * G0 * Rᵀ * P1ᵀ) := by
  intro H1' P1' G1 D1 G1' D1' K1 K0
  have hG0_inv_mul : G0_inv * G0 = 1 := by
    simpa [Matrix.transpose_mul, hG0_sym, hG0_inv_sym] using congrArg Matrix.transpose hG0_mul
  refine ⟨?_, ?_, ?_⟩
  · let B : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
      Matrix.fromBlocks 1 (η_tilde • (G0 * Rᵀ)) (η_tilde • R) 1
    let J : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := Matrix.fromBlocks (-G0_inv) 0 0 1
    have hBT : Bᵀ = Matrix.fromBlocks 1 (η_tilde • Rᵀ) (η_tilde • (R * G0)) 1 := by
      dsimp [B]; rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hG0_sym]
    have hBTJ : Bᵀ * J = Matrix.fromBlocks (-G0_inv) (η_tilde • Rᵀ) (-(η_tilde • R)) 1 := by
      rw [hBT]; simp only [J, Matrix.fromBlocks_multiply]
      congr 1 <;> simp [Matrix.mul_assoc, hG0_mul]
    rw [hBTJ, Matrix.fromBlocks_multiply]; congr 1
    · rw [Matrix.neg_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
    · rw [Matrix.neg_mul, mul_smul_comm, ← Matrix.mul_assoc, hG0_inv_mul, Matrix.one_mul,
        Matrix.mul_one, neg_add_cancel]
    · rw [Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, neg_add_cancel]
    · rw [Matrix.neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul, sq, Matrix.one_mul,
        Matrix.mul_assoc, sub_eq_neg_add]
  · have hD1' : D1' = D1 + η_tilde • (P1ᵀ * (H1 * Rᵀ) + (H1 * Rᵀ)ᵀ * P1) +
        (η_tilde ^ 2) • ((H1 * Rᵀ)ᵀ * (H1 * Rᵀ)) := gram_add_smul P1 (H1 * Rᵀ) η_tilde
    have hG1' : G1' = G1 + η_tilde • (H1ᵀ * (P1 * R * G0) + (P1 * R * G0)ᵀ * H1) +
        (η_tilde ^ 2) • ((P1 * R * G0)ᵀ * (P1 * R * G0)) := gram_add_smul H1 (P1 * R * G0) η_tilde
    have htr_Dlin1 : (P1ᵀ * (H1 * Rᵀ)).trace = (R * H1ᵀ * P1).trace := by
      rw [← Matrix.trace_transpose (P1ᵀ * (H1 * Rᵀ))]
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have htr_Glin1 : (G0_inv * (H1ᵀ * (P1 * R * G0))).trace = (R * H1ᵀ * P1).trace := by
      calc (G0_inv * (H1ᵀ * (P1 * R * G0))).trace
          = ((G0_inv * H1ᵀ * P1 * R) * G0).trace := by simp only [Matrix.mul_assoc]
        _ = (G0 * (G0_inv * H1ᵀ * P1 * R)).trace := Matrix.trace_mul_comm _ G0
        _ = (H1ᵀ * (P1 * R)).trace := by simp only [← Matrix.mul_assoc, hG0_mul, Matrix.one_mul]
        _ = ((H1ᵀ * P1) * R).trace := by simp only [Matrix.mul_assoc]
        _ = (R * (H1ᵀ * P1)).trace := Matrix.trace_mul_comm (H1ᵀ * P1) R
        _ = (R * H1ᵀ * P1).trace := by simp only [Matrix.mul_assoc]
    have htr_Glin2 : (G0_inv * ((P1 * R * G0)ᵀ * H1)).trace = ((H1 * Rᵀ)ᵀ * P1).trace := by
      have hT : (P1 * R * G0)ᵀ * H1 = G0 * Rᵀ * P1ᵀ * H1 := by
        simp [Matrix.transpose_mul, hG0_sym, Matrix.mul_assoc]
      have hcyc : (Rᵀ * P1ᵀ * H1).trace = (R * H1ᵀ * P1).trace := by
        rw [← Matrix.trace_transpose (Rᵀ * P1ᵀ * H1), Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.transpose_transpose, ← Matrix.mul_assoc H1ᵀ P1 R,
          Matrix.trace_mul_comm (H1ᵀ * P1) R, Matrix.mul_assoc]
      rw [hT, show G0_inv * (G0 * Rᵀ * P1ᵀ * H1) = (G0_inv * G0) * (Rᵀ * P1ᵀ * H1) by
        simp only [Matrix.mul_assoc], hG0_inv_mul, Matrix.one_mul, hcyc]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have htr_K1 : ((H1 * Rᵀ)ᵀ * (H1 * Rᵀ)).trace = K1 := by
      calc ((H1 * Rᵀ)ᵀ * (H1 * Rᵀ)).trace = ((R * G1) * Rᵀ).trace := by
            simp [G1, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (Rᵀ * (R * G1)).trace := Matrix.trace_mul_comm _ Rᵀ
        _ = K1 := by dsimp [K1]; simp only [Matrix.mul_assoc]
    have htr_K0 : (G0_inv * ((P1 * R * G0)ᵀ * (P1 * R * G0))).trace = K0 := by
      have hT : (P1 * R * G0)ᵀ * (P1 * R * G0) = G0 * (Rᵀ * D1 * R * G0) := by
        simp [D1, Matrix.transpose_mul, hG0_sym, Matrix.mul_assoc]
      rw [hT, ← Matrix.mul_assoc, hG0_inv_mul, Matrix.one_mul]
    rw [hD1', hG1', Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add]
    rw [htr_Dlin1, htr_Glin1, htr_Glin2, htr_K1, htr_K0]; ring
  · have hHP : H1' * P1'ᵀ = H1 * P1ᵀ +
        η_tilde • (H1 * (R * H1ᵀ) + P1 * R * G0 * P1ᵀ) +
        (η_tilde ^ 2) • (P1 * R * G0 * R * H1ᵀ) := by
      simpa [H1', P1', Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
        add_smul_mul_transpose_add_smul H1 (P1 * R * G0) P1 (H1 * Rᵀ) η_tilde
    have hPH : P1' * H1'ᵀ = P1 * H1ᵀ +
        η_tilde • (P1 * (G0 * Rᵀ * P1ᵀ) + H1 * Rᵀ * H1ᵀ) +
        (η_tilde ^ 2) • (H1 * Rᵀ * G0 * Rᵀ * P1ᵀ) := by
      simpa [H1', P1', Matrix.transpose_mul, hG0_sym, Matrix.mul_assoc] using
        add_smul_mul_transpose_add_smul P1 (H1 * Rᵀ) H1 (P1 * R * G0) η_tilde
    dsimp [angularMomentum]; rw [hHP, hPH]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, smul_sub, smul_add]; abel

private lemma sum_eAB_mul {C : ℕ} (A B : Finset (Fin C)) (hDisj : Disjoint A B)
    (hA : 0 < A.card) (hB : 0 < B.card) (f : Fin C → ℝ) :
    let a : ℝ := (A.card : ℝ)
    let b : ℝ := (B.card : ℝ)
    let e_AB : Fin C → ℝ := fun c =>
      if c ∈ A then Real.sqrt (b / (a * (a + b)))
      else if c ∈ B then -Real.sqrt (a / (b * (a + b))) else 0
    ∑ c : Fin C, e_AB c * f c =
      Real.sqrt (a * b / (a + b)) * ((∑ c ∈ A, f c) / a - (∑ c ∈ B, f c) / b) := by
  intro a b e_AB
  have ha : 0 < a := Nat.cast_pos.mpr hA
  have hb : 0 < b := Nat.cast_pos.mpr hB
  let cA : ℝ := Real.sqrt (b / (a * (a + b)))
  let cB : ℝ := Real.sqrt (a / (b * (a + b)))
  have hpt : ∀ c : Fin C, e_AB c * f c =
      (if c ∈ A then cA * f c else 0) + (if c ∈ B then (-cB) * f c else 0) := by
    intro c; dsimp [e_AB, cA, cB]
    by_cases hcA : c ∈ A
    · simp [hcA, Finset.disjoint_left.mp hDisj hcA]
    · by_cases hcB : c ∈ B <;> simp [hcA, hcB]
  have hsum : ∑ c : Fin C, e_AB c * f c = cA * (∑ c ∈ A, f c) - cB * (∑ c ∈ B, f c) := by
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    ring
  have hsq (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      x * Real.sqrt (y / (x * (x + y))) = Real.sqrt (x * y / (x + y)) := by
    nth_rw 1 [← Real.sqrt_sq hx.le]
    rw [← Real.sqrt_mul (sq_nonneg x)]
    congr 1; field_simp [hx.ne', (add_pos hx hy).ne']
  have hsqA : a * cA = Real.sqrt (a * b / (a + b)) := by dsimp [cA]; exact hsq a b ha hb
  have hsqB : b * cB = Real.sqrt (a * b / (a + b)) := by
    dsimp [cB]; rw [mul_comm a b, add_comm a b]; exact hsq b a hb ha
  rw [hsum]
  calc cA * (∑ c ∈ A, f c) - cB * (∑ c ∈ B, f c)
      = (a * cA) * ((∑ c ∈ A, f c) / a) - (b * cB) * ((∑ c ∈ B, f c) / b) := by
        field_simp [ha.ne', hb.ne']
    _ = Real.sqrt (a * b / (a + b)) * ((∑ c ∈ A, f c) / a - (∑ c ∈ B, f c) / b) := by
        rw [hsqA, hsqB]; ring

/-- **Thm 5**: Activation-Universal Binary Tree-Haar Depth Pushforward (Zero MVT). -/
theorem borelSylvester_universal_tree_pushforward {C m_in m_out : ℕ}
    (Act : OrderKJetMotherWavelet) (W : Matrix (Fin m_out) (Fin m_in) ℝ)
    (h_in : Fin C → Fin m_in → ℝ)
    (A B : Finset (Fin C)) (hDisj : Disjoint A B) (hA : 0 < A.card) (hB : 0 < B.card) :
    let a : ℝ := (A.card : ℝ); let b : ℝ := (B.card : ℝ)
    let e_AB : Fin C → ℝ := fun c =>
      if c ∈ A then Real.sqrt (b / (a * (a + b)))
      else if c ∈ B then -Real.sqrt (a / (b * (a + b))) else 0
    let z : Fin C → Fin m_out → ℝ := fun c => W *ᵥ h_in c
    let z_bar_A : Fin m_out → ℝ := fun j => (∑ c ∈ A, z c j) / a
    let z_bar_B : Fin m_out → ℝ := fun j => (∑ c ∈ B, z c j) / b
    let h_in_AB : Fin m_in → ℝ := fun i => ∑ c : Fin C, e_AB c * h_in c i
    let h_out_AB : Fin m_out → ℝ := fun j => ∑ c : Fin C, e_AB c * Act.σ (z c j)
    ∀ j : Fin m_out,
      h_out_AB j =
        chordSecant Act (z_bar_B j) (z_bar_A j) * (W *ᵥ h_in_AB) j +
          Real.sqrt (a * b / (a + b)) * (jensenTwoJet Act z A j - jensenTwoJet Act z B j) := by
  intro a b e_AB z z_bar_A z_bar_B h_in_AB h_out_AB j
  have hWh : (W *ᵥ h_in_AB) j = ∑ c : Fin C, e_AB c * z c j := by
    simp only [Matrix.mulVec, dotProduct, h_in_AB, z]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
  have hlin : (W *ᵥ h_in_AB) j = Real.sqrt (a * b / (a + b)) * (z_bar_A j - z_bar_B j) := by
    rw [hWh]; exact sum_eAB_mul A B hDisj hA hB (fun c => z c j)
  have hout : h_out_AB j =
      Real.sqrt (a * b / (a + b)) * ((∑ c ∈ A, Act.σ (z c j)) / a - (∑ c ∈ B, Act.σ (z c j)) / b) :=
    sum_eAB_mul A B hDisj hA hB (fun c => Act.σ (z c j))
  have hsec : Act.σ (z_bar_A j) - Act.σ (z_bar_B j) =
      chordSecant Act (z_bar_B j) (z_bar_A j) * (z_bar_A j - z_bar_B j) := by
    dsimp [chordSecant]
    by_cases h : z_bar_B j = z_bar_A j
    · simp [h]
    · simp only [h, ↓reduceIte]; exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))).symm
  rw [hout, hlin]
  dsimp [jensenTwoJet, a, b, z_bar_A, z_bar_B] at *
  linear_combination Real.sqrt (a * b / (a + b)) * hsec

private lemma quadForm_gram_le_frobSq {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (u : Fin q → ℝ) :
    u ⬝ᵥ ((Mᵀ * M) *ᵥ u) ≤ frobSq M * (u ⬝ᵥ u) := by
  have hdot : u ⬝ᵥ ((Mᵀ * M) *ᵥ u) = ∑ c : Fin p, (∑ i : Fin q, M c i * u i) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec, ← sq]
  rw [hdot, frobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  simpa [dotProduct, ← sq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q)) (fun i => M c i) u

/-- **Thm 6**: Exact Nonlinear Bianchi / Balance Propagation & Sharp `S3-UPGRADE-4` Ceiling (`dotProduct` fixed). -/
theorem borelSylvester_balance_propagation {m_in m_mid m_out I : ℕ}
    (Act : OrderKJetMotherWavelet) (η : ℝ) (w : Fin I → ℝ)
    (W_prev : Matrix (Fin m_mid) (Fin m_in) ℝ)
    (W_curr : Matrix (Fin m_out) (Fin m_mid) ℝ)
    (h_prev : Fin I → Fin m_in → ℝ) (δ_next : Fin I → Fin m_out → ℝ) :
    let z_prev : Fin I → Fin m_mid → ℝ := fun u => W_prev *ᵥ h_prev u
    let h_mid : Fin I → Fin m_mid → ℝ := fun u i => Act.σ (z_prev u i)
    let δ_mid : Fin I → Fin m_mid → ℝ := fun u i =>
      symSecant Act.σ Act.h (z_prev u i) * (∑ c : Fin m_out, W_curr c i * δ_next u c)
    let g_prev : Matrix (Fin m_mid) (Fin m_in) ℝ :=
      Matrix.of fun i k => ∑ u : Fin I, w u * δ_mid u i * h_prev u k
    let g_curr : Matrix (Fin m_out) (Fin m_mid) ℝ :=
      Matrix.of fun c i => ∑ u : Fin I, w u * δ_next u c * h_mid u i
    let B := W_currᵀ * W_curr - W_prev * W_prevᵀ
    let B' := (W_curr + η • g_curr)ᵀ * (W_curr + η • g_curr) -
              (W_prev + η • g_prev) * (W_prev + η • g_prev)ᵀ
    let C_mom := eulerHomogDefect Act w δ_next W_curr z_prev
    B' - B = η • (C_mom + C_momᵀ) + η ^ 2 • (g_currᵀ * g_curr - g_prev * g_prevᵀ) ∧
    (∀ u : Fin I, ∀ i : Fin m_mid,
      0 ≤ symSecant Act.σ Act.h (z_prev u i) ∧ symSecant Act.σ Act.h (z_prev u i) ≤ Act.L_σ) ∧
    (∀ u : Fin m_mid → ℝ,
      |u ⬝ᵥ ((g_currᵀ * g_curr - g_prev * g_prevᵀ) *ᵥ u)| ≤
        (frobSq g_curr + frobSq g_prev) * (u ⬝ᵥ u)) := by
  intro z_prev h_mid δ_mid g_prev g_curr B B' C_mom
  refine ⟨?_, ?_, ?_⟩
  · have hC : W_currᵀ * g_curr - g_prev * W_prevᵀ = C_mom := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        g_curr, g_prev, Matrix.of_apply, h_mid, δ_mid, C_mom, eulerHomogDefect]
      have h1 : (∑ c : Fin m_out, W_curr c a * ∑ u : Fin I, w u * δ_next u c * Act.σ (z_prev u b)) =
          ∑ u : Fin I, w u * (∑ c : Fin m_out, W_curr c a * δ_next u c) * Act.σ (z_prev u b) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        calc (∑ c : Fin m_out, W_curr c a * (w u * δ_next u c * Act.σ (z_prev u b)))
            = ∑ c : Fin m_out, (w u * (W_curr c a * δ_next u c)) * Act.σ (z_prev u b) :=
              Finset.sum_congr rfl fun c _ => by ring
          _ = (∑ c : Fin m_out, w u * (W_curr c a * δ_next u c)) * Act.σ (z_prev u b) :=
              (Finset.sum_mul _ _ _).symm
      have h2 : (∑ k : Fin m_in,
          (∑ u : Fin I, w u * (symSecant Act.σ Act.h (z_prev u a) * ∑ c : Fin m_out, W_curr c a * δ_next u c) *
            h_prev u k) * W_prev b k) =
          ∑ u : Fin I, w u * (∑ c : Fin m_out, W_curr c a * δ_next u c) *
            (symSecant Act.σ Act.h (z_prev u a) * z_prev u b) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hz : z_prev u b = ∑ k : Fin m_in, W_prev b k * h_prev u k := by
          simp [z_prev, Matrix.mulVec, dotProduct]
        have hrew : ∀ k : Fin m_in,
            w u * (symSecant Act.σ Act.h (z_prev u a) * ∑ c : Fin m_out, W_curr c a * δ_next u c) *
              h_prev u k * W_prev b k =
            (w u * (∑ c : Fin m_out, W_curr c a * δ_next u c) * symSecant Act.σ Act.h (z_prev u a)) *
              (W_prev b k * h_prev u k) := fun k => by ring
        simp_rw [hrew, ← Finset.mul_sum, ← hz]
        ring
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    have hCT : g_currᵀ * W_curr - W_prev * g_prevᵀ = C_momᵀ := by
      rw [← hC, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose]
    have hB' : B' = B + η • ((W_currᵀ * g_curr - g_prev * W_prevᵀ) +
        (g_currᵀ * W_curr - W_prev * g_prevᵀ)) +
        η ^ 2 • (g_currᵀ * g_curr - g_prev * g_prevᵀ) := by
      dsimp [B', B]
      rw [gram_add_smul W_curr g_curr η, add_smul_mul_transpose_add_smul W_prev g_prev W_prev g_prev η]
      simp only [smul_add, smul_sub]; abel
    rw [hB', hC, hCT]; abel
  · intro u i
    exact (Act.symSecant_regularity (z_prev u i) (z_prev u i)).1
  · intro u
    rw [Matrix.sub_mulVec, dotProduct_sub]
    have hc1 := quadForm_gram_nonneg g_curr u
    have hc2 := quadForm_gram_le_frobSq g_curr u
    have hp1 : 0 ≤ u ⬝ᵥ ((g_prev * g_prevᵀ) *ᵥ u) := by
      simpa [Matrix.transpose_transpose] using quadForm_gram_nonneg g_prevᵀ u
    have hp2 : u ⬝ᵥ ((g_prev * g_prevᵀ) *ᵥ u) ≤ frobSq g_prev * (u ⬝ᵥ u) := by
      simpa [Matrix.transpose_transpose, frobSq_transpose] using quadForm_gram_le_frobSq g_prevᵀ u
    rw [add_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end
end Paper.Library.RatchetFlow.ConesAndBregman.BorelSylvesterFoliation
