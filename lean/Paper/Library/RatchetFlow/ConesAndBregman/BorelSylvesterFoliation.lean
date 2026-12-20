module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Tactic
public import Paper.Library.Common.LinearAlgebra
public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet

/-!
# Paper.Library.RatchetFlow.ConesAndBregman.BorelSylvesterFoliation — Discrete ADM 3+1 Foliation & Constraints

Standalone pure-Mathlib Lean 4 (`v4.35.0`) formalization at **full finite generality**
(`(M2)` `OrderKJetMotherWavelet` activations, arbitrary finite rank `r`, widths `m`, class count `C`,
batch size `I`, `0 sorry`, `0 admit`, `0` MVT / `0` calculus, standard 3 axioms only).
-/

namespace Paper.Library.RatchetFlow.ConesAndBregman.BorelSylvesterFoliation

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet

@[expose] public section
noncomputable section
set_option autoImplicit false

def discreteLieDeriv {r : ℕ} (B G : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (1 + B) * G * (1 + B)ᵀ - G

def discreteExtrinsicCurv {r : ℕ} (N : Fin r → ℝ) (B G G' : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => (G' i j - (G + discreteLieDeriv B G) i j) / (N i + N j)

def angularMomentum {m r : ℕ} (H P : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  H * Pᵀ - P * Hᵀ


def chordSecant (Act : OrderKJetMotherWavelet) (u v : ℝ) : ℝ :=
  if u = v then symSecant Act.σ Act.h u else (Act.σ v - Act.σ u) / (v - u)

def jensenTwoJet {C m' : ℕ} (Act : OrderKJetMotherWavelet) (z : Fin C → Fin m' → ℝ)
    (S : Finset (Fin C)) : Fin m' → ℝ :=
  fun j => (∑ c ∈ S, Act.σ (z c j)) / (S.card : ℝ) - Act.σ ((∑ c ∈ S, z c j) / (S.card : ℝ))

def eulerHomogDefect {m_mid m_out I : ℕ}
    (Act : OrderKJetMotherWavelet) (w : Fin I → ℝ) (δ_next : Fin I → Fin m_out → ℝ)
    (W_curr : Matrix (Fin m_out) (Fin m_mid) ℝ)
    (z_prev : Fin I → Fin m_mid → ℝ) : Matrix (Fin m_mid) (Fin m_mid) ℝ :=
  Matrix.of fun a b =>
    ∑ u : Fin I, w u * (∑ c : Fin m_out, W_curr c a * δ_next u c) *
      (Act.σ (z_prev u b) - symSecant Act.σ Act.h (z_prev u a) * z_prev u b)

private lemma submatrix_lowerTri_mul {r k : ℕ} (hk : k ≤ r)
    (M X : Matrix (Fin r) (Fin r) ℝ) (hM : ∀ i j : Fin r, i < j → M i j = 0) :
    (M * X).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      M.submatrix (Fin.castLE hk) (Fin.castLE hk) *
        X.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  calc (∑ m : Fin r, M (Fin.castLE hk i) m * X m (Fin.castLE hk j))
      = ∑ m ∈ Finset.univ.image (Fin.castLE hk),
          M (Fin.castLE hk i) m * X m (Fin.castLE hk j) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
          have hmk : k ≤ m.val := by
            by_contra hlt
            exact hm (Finset.mem_image.mpr ⟨⟨m.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
          have him : Fin.castLE hk i < m := Fin.lt_def.mpr (Nat.lt_of_lt_of_le i.isLt hmk)
          rw [hM _ _ him, zero_mul]
    _ = ∑ m' : Fin k, M (Fin.castLE hk i) (Fin.castLE hk m') *
          X (Fin.castLE hk m') (Fin.castLE hk j) :=
          Finset.sum_image fun a _ b _ hab => Fin.castLE_injective hk hab

lemma submatrix_lowerTri_congr_det {r k : ℕ} (hk : k ≤ r)
    (M G : Matrix (Fin r) (Fin r) ℝ) (hM : ∀ i j : Fin r, i < j → M i j = 0) :
    ((M * G * Mᵀ).submatrix (Fin.castLE hk) (Fin.castLE hk)).det =
      (∏ j : Fin k, M (Fin.castLE hk j) (Fin.castLE hk j) ^ 2) *
        (G.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  let f := Fin.castLE hk
  have hGM : (G * Mᵀ).submatrix f f = G.submatrix f f * (M.submatrix f f)ᵀ := by
    have hT : (G * Mᵀ).submatrix f f = ((M * Gᵀ).submatrix f f)ᵀ := by
      ext i j; simp [f, Matrix.mul_apply, mul_comm]
    rw [hT, submatrix_lowerTri_mul hk M Gᵀ hM, Matrix.transpose_mul]
    ext i j; simp [f, Matrix.mul_apply, mul_comm]
  have hsub : (M * G * Mᵀ).submatrix f f =
      M.submatrix f f * G.submatrix f f * (M.submatrix f f)ᵀ := by
    rw [Matrix.mul_assoc, submatrix_lowerTri_mul hk M (G * Mᵀ) hM, hGM, Matrix.mul_assoc]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_of_isLowerTriangular (M.submatrix f f) (fun i j hij => hM (f i) (f j) hij)]
  simp only [Matrix.submatrix_apply, f]
  rw [mul_right_comm _ (G.submatrix (Fin.castLE hk) (Fin.castLE hk)).det, ← sq,
    Finset.prod_pow]

lemma add_smul_mul_transpose_add_smul {p q s : ℕ}
    (X1 Y1 : Matrix (Fin p) (Fin q) ℝ) (X2 Y2 : Matrix (Fin s) (Fin q) ℝ) (η : ℝ) :
    (X1 + η • Y1) * (X2 + η • Y2)ᵀ =
      X1 * X2ᵀ + η • (X1 * Y2ᵀ + Y1 * X2ᵀ) + (η ^ 2) • (Y1 * Y2ᵀ) := by
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [smul_add, sq]; abel

lemma gram_add_smul {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) :
    (X + η • Y)ᵀ * (X + η • Y) =
      Xᵀ * X + η • (Xᵀ * Y + Yᵀ * X) + (η ^ 2) • (Yᵀ * Y) := by
  simpa [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_transpose] using
    add_smul_mul_transpose_add_smul Xᵀ Yᵀ Xᵀ Yᵀ η

lemma frobSq_transpose {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    frobSq Mᵀ = frobSq M := by
  unfold frobSq
  simpa [Matrix.transpose_apply] using
    (Finset.sum_comm (s := (Finset.univ : Finset (Fin q))) (t := (Finset.univ : Finset (Fin p)))
      (f := fun j i => M i j ^ 2))

private lemma trace_transpose_mul_self {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    (Mᵀ * M).trace = frobSq M := by
  unfold Matrix.trace Matrix.diag frobSq
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]; exact Finset.sum_comm

private lemma frobSq_sub_transpose_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (1 / 2 : ℝ) * frobSq (A - Aᵀ) = (Aᵀ * A).trace - (A * A).trace := by
  have htr2 : (A * A).trace = ∑ i : Fin n, ∑ j : Fin n, A i j * A j i := by
    unfold Matrix.trace Matrix.diag; simp only [Matrix.mul_apply]
  have hsym : (∑ i : Fin n, ∑ j : Fin n, A j i ^ 2) = frobSq A := by
    unfold frobSq; exact Finset.sum_comm
  have hpt : ∀ i j : Fin n, ((A - Aᵀ) i j) ^ 2 = (A i j ^ 2 + A j i ^ 2) - 2 * (A i j * A j i) :=
    fun i j => by simp only [Matrix.sub_apply, Matrix.transpose_apply]; ring
  have hsum : frobSq (A - Aᵀ) = 2 * frobSq A - 2 * ∑ i : Fin n, ∑ j : Fin n, A i j * A j i := by
    unfold frobSq at hsym ⊢
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsym, ← Finset.mul_sum]; ring
  rw [trace_transpose_mul_self A, htr2, hsum]; unfold frobSq; ring

/-- **Thm 2**: Exact Arbitrary-Rank Symplectic Angular Momentum & Channel-Skew Identity. -/
theorem borelSylvester_momentum_symplectic_identity {r m : ℕ}
    (H P : Matrix (Fin m) (Fin r) ℝ) :
    let G := Hᵀ * H; let D := Pᵀ * P; let F := Pᵀ * H; let J := angularMomentum H P
    (G * D).trace - (F * F).trace = (1 / 2 : ℝ) * frobSq J ∧
    0 ≤ (G * D).trace - (F * F).trace ∧
    (G * D).trace - (Fᵀ * F).trace = (1 / 2 : ℝ) * frobSq J - (1 / 2 : ℝ) * frobSq (F - Fᵀ) := by
  intro G D F J
  let A : Matrix (Fin m) (Fin m) ℝ := H * Pᵀ
  have hAT : Aᵀ = P * Hᵀ := by dsimp [A]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hAJ : A - Aᵀ = J := by dsimp [J, angularMomentum]; rw [hAT]
  have htr1 : (G * D).trace = (Aᵀ * A).trace := by
    calc (G * D).trace = (((Hᵀ * H) * Pᵀ) * P).trace := by dsimp [G, D]; rw [← Matrix.mul_assoc]
      _ = (P * ((Hᵀ * H) * Pᵀ)).trace := Matrix.trace_mul_comm _ P
      _ = (Aᵀ * A).trace := by rw [hAT]; simp only [A, Matrix.mul_assoc]
  have htr2 : (F * F).trace = (A * A).trace := by
    calc (F * F).trace = ((Pᵀ * H * Pᵀ) * H).trace := by dsimp [F]; simp only [Matrix.mul_assoc]
      _ = (H * (Pᵀ * H * Pᵀ)).trace := Matrix.trace_mul_comm _ H
      _ = (A * A).trace := by simp only [A, Matrix.mul_assoc]
  have h1 : (G * D).trace - (F * F).trace = (1 / 2 : ℝ) * frobSq J := by
    rw [htr1, htr2, ← hAJ, frobSq_sub_transpose_eq A]
  have h2 : 0 ≤ (G * D).trace - (F * F).trace := by
    rw [h1]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨h1, h2, by linarith [frobSq_sub_transpose_eq F]⟩

lemma quadForm_gram_nonneg {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (u : Fin q → ℝ) :
    0 ≤ u ⬝ᵥ ((Mᵀ * M) *ᵥ u) := by
  have hdot : u ⬝ᵥ ((Mᵀ * M) *ᵥ u) = (M *ᵥ u) ⬝ᵥ (M *ᵥ u) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hdot]; simp only [dotProduct, ← sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Thm 3**: Exact Generalized Square-Root-Free Variational Gauss–Codazzi Step (`dotProduct` fixed). -/
theorem borelSylvester_schur_step {r m : ℕ}
    (H P P_perp H_next P_next R_H R_P : Matrix (Fin m) (Fin r) ℝ)
    (A A_star A_next M_HH M_HP M_PH M_PP : Matrix (Fin r) (Fin r) ℝ)
    (hSplit : P = H * A + P_perp)
    (hH_step : H_next = H * M_HH + P * M_HP + R_H)
    (hP_step : P_next = H * M_PH + P * M_PP + R_P)
    (hCompat : (M_HH + A * M_HP) * A_star = M_PH + A * M_PP)
    (hOrth : H_nextᵀ * (P_next - H_next * A_next) = 0) :
    let res := P_perp * (M_PP - M_HP * A_star) + R_P - R_H * A_star
    let Sigma_next := (P_next - H_next * A_next)ᵀ * (P_next - H_next * A_next)
    P_next - H_next * A_star = res ∧
    (∀ u : Fin r → ℝ, u ⬝ᵥ (Sigma_next *ᵥ u) ≤ u ⬝ᵥ ((resᵀ * res) *ᵥ u)) ∧
    frobSq (P_next - H_next * A_next) ≤ frobSq res := by
  intro res Sigma_next
  have h1 : P_next - H_next * A_star = res := by
    have hH_exp : H_next * A_star =
        H * ((M_HH + A * M_HP) * A_star) + P_perp * (M_HP * A_star) + R_H * A_star := by
      rw [hH_step, hSplit]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    have hP_exp : P_next = H * (M_PH + A * M_PP) + P_perp * M_PP + R_P := by
      rw [hP_step, hSplit]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    rw [hP_exp, hH_exp, hCompat]
    dsimp [res]; rw [Matrix.mul_sub]; abel
  let Q_next := P_next - H_next * A_next
  let Δ := H_next * (A_next - A_star)
  have hres_split : res = Q_next + Δ := by
    rw [← h1]; dsimp [Q_next, Δ]; rw [Matrix.mul_sub]; abel
  have hQ_orth : Q_nextᵀ * H_next = 0 := by
    simpa [Q_next, Matrix.transpose_mul, Matrix.transpose_transpose] using
      congrArg Matrix.transpose hOrth
  have hgram : resᵀ * res = Sigma_next + Δᵀ * Δ := by
    have hQΔ : Q_nextᵀ * Δ = 0 := by dsimp [Δ]; rw [← Matrix.mul_assoc, hQ_orth, Matrix.zero_mul]
    have hΔQ : Δᵀ * Q_next = 0 := by
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hQΔ
    rw [hres_split, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hQΔ, hΔQ]
    dsimp [Sigma_next, Q_next]; abel
  refine ⟨h1, ?_, ?_⟩
  · intro u; rw [hgram, Matrix.add_mulVec, dotProduct_add]; linarith [quadForm_gram_nonneg Δ u]
  · rw [← trace_transpose_mul_self Q_next, ← trace_transpose_mul_self res, hgram, Matrix.trace_add,
      trace_transpose_mul_self, trace_transpose_mul_self]
    have hnn : 0 ≤ frobSq Δ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith

end
end
end Paper.Library.RatchetFlow.ConesAndBregman.BorelSylvesterFoliation
