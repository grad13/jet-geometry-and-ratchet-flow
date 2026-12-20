module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
/-! # Paper.Library.CoherentFitting.SpacetimeClosure.Core.SecantBregmanRidge — limit-purged `(M2)` Secant-Bregman, Ridge & Prop P4 -/
namespace Paper.Library.CoherentFitting.SpacetimeClosure.DeepClosure
open scoped BigOperators
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
@[expose] public section
noncomputable section
set_option autoImplicit false
lemma ridge_master_bound {m_out m_in : ℕ}
    (A : Fin m_out → Fin m_in → ℝ) (h : Fin m_in → ℝ) (d v : Fin m_out → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, A i j * (∑ k, A k j * v k) + lam * v i = (∑ j, A i j * h j) + d i) :
    ∑ i, ((∑ j, A i j * h j) + d i) * v i ≤ (∑ j, h j ^ 2) + (2 * (∑ i, d i * v i) - lam * (∑ i, v i ^ 2)) := by
  let u : Fin m_in → ℝ := fun j => ∑ k, A k j * v k
  have htr : ∀ w : Fin m_in → ℝ, ∑ i, (∑ j, A i j * w j) * v i = ∑ j, w j * u j := fun w => by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by dsimp [u]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum : ∑ i, (∑ j, A i j * u j + lam * v i) * v i = ∑ i, (∑ j, A i j * h j + d i) * v i := by dsimp [u]; simp_rw [hv]
  have hrhs : ∑ i, (∑ j, A i j * h j + d i) * v i = (∑ j, h j * u j) + ∑ i, d i * v i := by
    simp_rw [add_mul, Finset.sum_add_distrib, htr h]
  have hu2 : ∑ i, (∑ j, A i j * u j) * v i = ∑ j, u j ^ 2 := by
    rw [htr u]; exact Finset.sum_congr rfl fun j _ => (sq (u j)).symm
  have hlv : ∑ i, lam * v i * v i = lam * ∑ i, v i ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [add_mul, Finset.sum_add_distrib, hu2, hlv, htr h] at hsum
  have hsq : 2 * (∑ j, h j * u j) - (∑ j, u j ^ 2) ≤ ∑ j, h j ^ 2 := by
    simpa [Finset.sum_sub_distrib, ← Finset.mul_sum] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      (by nlinarith [sq_nonneg (h j - u j)] : 2 * (h j * u j) - u j ^ 2 ≤ h j ^ 2)
  linarith
/-- Theorem 4(2a): For `(A Aᵀ + lam • I) v = A h` (`0 ≤ lam`), `⟨A h, v⟩ ≤ ‖h‖₂²`. -/
theorem ridge_mahalanobis_unit_ceiling {m_out m_in : ℕ}
    (A : Fin m_out → Fin m_in → ℝ) (h : Fin m_in → ℝ) (v : Fin m_out → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hv : ∀ i, ∑ j, A i j * (∑ k, A k j * v k) + lam * v i = ∑ j, A i j * h j) :
    ∑ i, (∑ j, A i j * h j) * v i ≤ ∑ j, h j ^ 2 := by
  have hm := ridge_master_bound A h (fun _ => 0) v lam (fun i => by simp [hv i])
  simp only [add_zero, zero_mul, Finset.sum_const_zero, mul_zero, zero_sub] at hm
  linarith [mul_nonneg hlam (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (v i))]
/-- Theorem 3 (`(M2)` Secant-Bregman Sandwich): `0 ≤ Act.secantDiv a b ≤ (Act.L_σ / 2) * b ^ 2`. -/
theorem m2_secant_bregman_sandwich (Act : OrderKJetMotherWavelet) (a b : ℝ) :
    0 ≤ Act.secantDiv a b ∧ Act.secantDiv a b ≤ (Act.L_σ / 2) * b ^ 2 :=
  Act.secantDiv_bounds a b

/-- Theorem 2 (`finite-step verification`): 1-hop self-referential adjoint PSD sandwich `0 ≼ W0 diag(Sbar ⊙ d) W0ᵀ ≼ W0 W0ᵀ`. -/
theorem self_referential_direct_adjoint_psd {m_out m_in : ℕ}
    (W0 : Fin m_out → Fin m_in → ℝ) (Sbar d : Fin m_in → ℝ) (δ : Fin m_out → ℝ)
    (η h_norm_sq h_prev_norm_sq : ℝ) (hS : ∀ i, 0 ≤ Sbar i ∧ Sbar i ≤ 1) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1)
    (hη : 0 ≤ η) (_hh : 0 ≤ h_norm_sq) (hh_prev : 0 ≤ h_prev_norm_sq) :
    let A0 : Fin m_out → Fin m_out → ℝ := fun j k => ∑ i, W0 j i * (Sbar i * d i) * W0 k i
    (∀ j, 0 ≤ A0 j j ∧ A0 j j ≤ ∑ i, W0 j i ^ 2) ∧
    (0 ≤ ∑ j, ∑ k, δ j * A0 j k * δ k ∧ ∑ j, ∑ k, δ j * A0 j k * δ k ≤ ∑ i, (∑ j, W0 j i * δ j) ^ 2) ∧
    η * h_norm_sq * (∑ j, δ j ^ 2) ≤
      η * (h_norm_sq * (∑ j, δ j ^ 2) + h_prev_norm_sq * (∑ j, ∑ k, δ j * A0 j k * δ k)) := by
  dsimp only
  have hSd : ∀ i, 0 ≤ Sbar i * d i ∧ Sbar i * d i ≤ 1 := fun i =>
    ⟨mul_nonneg (hS i).1 (hd i).1, by simpa using mul_le_mul (hS i).2 (hd i).2 (hd i).1 zero_le_one⟩
  have hdiag_id : ∀ j i, W0 j i * (Sbar i * d i) * W0 j i = (Sbar i * d i) * W0 j i ^ 2 := fun _ _ => by ring
  have hdiag : ∀ j, 0 ≤ (∑ i, W0 j i * (Sbar i * d i) * W0 j i) ∧
      (∑ i, W0 j i * (Sbar i * d i) * W0 j i) ≤ ∑ i, W0 j i ^ 2 := fun j =>
    ⟨Finset.sum_nonneg fun i _ => by rw [hdiag_id]; exact mul_nonneg (hSd i).1 (sq_nonneg _),
     Finset.sum_le_sum fun i _ => by rw [hdiag_id]; simpa using mul_le_mul_of_nonneg_right (hSd i).2 (sq_nonneg _)⟩
  have hquad_eq : (∑ j, ∑ k, δ j * (∑ i, W0 j i * (Sbar i * d i) * W0 k i) * δ k) =
      ∑ i, (Sbar i * d i) * (∑ j, W0 j i * δ j) ^ 2 := by
    calc (∑ j, ∑ k, δ j * (∑ i, W0 j i * (Sbar i * d i) * W0 k i) * δ k)
        = ∑ j, ∑ i, (Sbar i * d i) * ((W0 j i * δ j) * ∑ k, W0 k i * δ k) :=
          Finset.sum_congr rfl fun j _ => by
            simp_rw [show ∀ k, δ j * (∑ i, W0 j i * (Sbar i * d i) * W0 k i) * δ k =
              ∑ i, (Sbar i * d i) * ((W0 j i * δ j) * (W0 k i * δ k)) from fun k => by
                rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
            rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ = ∑ i, (Sbar i * d i) * (∑ j, W0 j i * δ j) ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, ← Finset.sum_mul, ← sq]
  have hq_nn : 0 ≤ ∑ i, (Sbar i * d i) * (∑ j, W0 j i * δ j) ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hSd i).1 (sq_nonneg _)
  have hq_ub : ∑ i, (Sbar i * d i) * (∑ j, W0 j i * δ j) ^ 2 ≤ ∑ i, (∑ j, W0 j i * δ j) ^ 2 :=
    Finset.sum_le_sum fun i _ => by simpa using mul_le_mul_of_nonneg_right (hSd i).2 (sq_nonneg _)
  rw [hquad_eq]; exact ⟨hdiag, ⟨hq_nn, hq_ub⟩, by linarith [mul_nonneg hη (mul_nonneg hh_prev hq_nn)]⟩
private lemma l2_add_sqrt_le {d : ℕ} (a b : Fin d → ℝ) :
    Real.sqrt (∑ j : Fin d, (a j + b j) ^ 2) ≤ Real.sqrt (∑ j : Fin d, a j ^ 2) + Real.sqrt (∑ j : Fin d, b j ^ 2) := by
  let ea : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm a
  let eb : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm b
  simpa [ea, eb, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using norm_add_le ea eb
private lemma frob_mulVec_le {d_out d_in : ℕ} (M : Fin d_out → Fin d_in → ℝ) (u : Fin d_in → ℝ) :
    Real.sqrt (∑ j : Fin d_out, (∑ i : Fin d_in, M j i * u i) ^ 2) ≤
      Real.sqrt (∑ j : Fin d_out, ∑ i : Fin d_in, M j i ^ 2) * Real.sqrt (∑ i : Fin d_in, u i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M j) u)
private lemma ite_fin_succ_eq {n : ℕ} (f : Fin (n + 1) → ℝ) (r : Fin n) (k : Fin (n + 1)) :
    (if k = r.succ then f k else 0) + (if k ≤ r.castSucc then f k else 0) = if k ≤ r.succ then f k else 0 := by
  split_ifs <;> simp only [Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at *
  all_goals first | omega | ring
private lemma chain_layer_perturbation {ell : ℕ} (dz dh b W_op : Fin (ell + 1) → ℝ)
    (L_σ : ℝ) (hW : ∀ r, 0 ≤ W_op r) (hL : 0 ≤ L_σ) (hdh0 : dh 0 = 0)
    (hdh_succ : ∀ r : Fin ell, dh r.succ ≤ L_σ * dz r.castSucc) (hdz : ∀ r, dz r ≤ b r + W_op r * dh r) :
    let M : Fin (ell + 1) → ℝ := fun r => L_σ * W_op r
    dz (Fin.last ell) ≤ ∑ k : Fin (ell + 1), (∏ q ∈ Finset.univ.filter (fun q => k < q), M q) * b k := by
  intro M
  let P : Fin (ell + 1) → ℝ := fun r => ∏ q ∈ Finset.univ.filter (fun q => r < q), M q; let term := fun k => P k * b k
  have hM : ∀ r, 0 ≤ M r := fun r => mul_nonneg hL (hW r)
  have hP_nn : ∀ r, 0 ≤ P r := fun r => Finset.prod_nonneg fun q _ => hM q
  have hind : ∀ r, P r * dz r ≤ ∑ k, if k ≤ r then term k else 0 := by
    refine Fin.induction ?_ ?_
    · exact (mul_le_mul_of_nonneg_left (hdz 0) (hP_nn 0)).trans_eq (by rw [hdh0, mul_zero, add_zero]; simp [term])
    · intro r ih
      have hP_rec : P r.succ * M r.succ = P r.castSucc := by
        dsimp [P]; rw [mul_comm, ← Finset.prod_insert (show r.succ ∉
          Finset.univ.filter (fun q : Fin (ell + 1) => r.succ < q) by simp)]
        congr 1; ext q; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
      have hstep_r : P r.succ * dz r.succ ≤ term r.succ + P r.castSucc * dz r.castSucc := by
        calc P r.succ * dz r.succ
            ≤ P r.succ * (b r.succ + W_op r.succ * (L_σ * dz r.castSucc)) :=
              mul_le_mul_of_nonneg_left ((hdz r.succ).trans
                (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hdh_succ r) (hW r.succ)))) (hP_nn r.succ)
          _ = term r.succ + P r.castSucc * dz r.castSucc := by dsimp [term]; rw [← hP_rec]; dsimp [M]; ring
      refine hstep_r.trans ((add_le_add le_rfl ih).trans_eq ?_)
      rw [show term r.succ = ∑ k, if k = r.succ then term k else 0 by simp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => ite_fin_succ_eq term r k
  have hlast := hind (Fin.last ell)
  have hPlast : P (Fin.last ell) = 1 :=
    Finset.prod_eq_one fun q hq => False.elim (not_lt_of_ge (Fin.le_last q) (Finset.mem_filter.mp hq).2)
  rw [hPlast, one_mul] at hlast
  exact hlast.trans_eq (Finset.sum_congr rfl fun k _ => by simp only [Fin.le_last k, ↓reduceIte]; rfl)
private lemma p4_tele_le {N : ℕ} (G Lcal err : ℕ → ℝ) (η_eff : ℝ) (hη_eff : 0 < η_eff)
    (hL : ∀ t ≤ N, 0 ≤ Lcal t) (hd : ∀ t < N, Lcal (t + 1) - Lcal t ≤ -η_eff * G t + err t)
    (T : ℕ) (hT : T ≤ N) : ∑ s ∈ Finset.range T, G s ≤ (Lcal 0 + ∑ s ∈ Finset.range T, err s) / η_eff := by
  have hsum := Finset.sum_le_sum fun s (hs : s ∈ Finset.range T) => hd s ((Finset.mem_range.mp hs).trans_le hT)
  rw [Finset.sum_range_sub Lcal T, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [le_div_iff₀ hη_eff]; linarith [hL T hT]
private lemma p4_const_eq (a c η η_eff e : ℝ) : (a * c * η ^ 2) * (e / η_eff) = a * c * (η ^ 2 / η_eff) * e := by ring
private lemma p4_frob_disp_le {d1 d2 : ℕ} (W g : ℕ → Fin d1 → Fin d2 → ℝ)
    (η η_eff E_t : ℝ) (hstep : ∀ s j i, W (s + 1) j i = W s j i - η * g s j i) (t : ℕ)
    (hg : ∑ s ∈ Finset.range t, ∑ j, ∑ i, g s j i ^ 2 ≤ E_t / η_eff) :
    Real.sqrt (∑ j, ∑ i, (W t j i - W 0 j i) ^ 2) ≤ Real.sqrt (η ^ 2 * (t : ℝ) / η_eff * E_t) := by
  have hw : ∀ s j i, W s j i - W 0 j i = -η * ∑ u ∈ Finset.range s, g u j i := fun s j i => by
    induction s with | zero => simp | succ s ih => rw [Finset.sum_range_succ, hstep s j i]; linarith
  refine Real.sqrt_le_sqrt ?_
  have hpt : ∀ j i, (W t j i - W 0 j i) ^ 2 ≤ (η ^ 2 * (t : ℝ)) * ∑ s ∈ Finset.range t, g s j i ^ 2 := fun j i => by
    have hcs : (∑ s ∈ Finset.range t, g s j i) ^ 2 ≤ (t : ℝ) * ∑ s ∈ Finset.range t, g s j i ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t) (fun _ => (1 : ℝ)) (fun s => g s j i)
    rw [hw t j i, mul_pow, neg_sq, mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg η)
  have hswap : (∑ j, ∑ i, ∑ s ∈ Finset.range t, g s j i ^ 2) = ∑ s ∈ Finset.range t, ∑ j, ∑ i, g s j i ^ 2 :=
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  have h1 : ∑ j, ∑ i, (W t j i - W 0 j i) ^ 2 ≤ (η ^ 2 * (t : ℝ)) * ∑ s ∈ Finset.range t, ∑ j, ∑ i, g s j i ^ 2 :=
    (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hpt j i).trans_eq
      (by simp only [← Finset.mul_sum]; rw [hswap])
  exact h1.trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by ring))
private lemma p4_layer_op_and_hidden_le (Act : OrderKJetMotherWavelet) {ell : ℕ} (m : Fin (ell + 2) → ℕ)
    (W0 Wt : (r : Fin (ell + 1)) → Fin (m r.succ) → Fin (m r.castSucc) → ℝ)
    (ht : (k : Fin (ell + 2)) → Fin (m k) → ℝ) (zt : (r : Fin (ell + 1)) → Fin (m r.succ) → ℝ)
    (x : Fin (m 0) → ℝ) (W0_op : Fin (ell + 1) → ℝ) (BW_t : ℝ) (Ht : Fin (ell + 2) → ℝ)
    (hW0_nn : ∀ r, 0 ≤ W0_op r) (hBW_nn : 0 ≤ BW_t)
    (hW0_op : ∀ r (u : Fin (m r.castSucc) → ℝ), ∑ j, (∑ i, W0 r j i * u i) ^ 2 ≤ W0_op r ^ 2 * ∑ i, u i ^ 2)
    (hBW : ∀ r, Real.sqrt (∑ j, ∑ i, (Wt r j i - W0 r j i) ^ 2) ≤ BW_t) (hh0 : ht 0 = x)
    (hz : ∀ r j, zt r j = ∑ i, Wt r j i * ht r.castSucc i)
    (hh_succ : ∀ r j, ht r.succ j = Act.σ (zt r j) - Act.σ 0)
    (hH0 : Ht 0 = Real.sqrt (∑ i, x i ^ 2))
    (hHs : ∀ r : Fin (ell + 1), Ht r.succ = Act.L_σ * (W0_op r + BW_t) * Ht r.castSucc) :
    (∀ r (u : Fin (m r.castSucc) → ℝ), Real.sqrt (∑ j, (∑ i, Wt r j i * u i) ^ 2) ≤
      (W0_op r + BW_t) * Real.sqrt (∑ i, u i ^ 2)) ∧ (∀ p, Real.sqrt (∑ i, ht p i ^ 2) ≤ Ht p) ∧
    (∀ r, Real.sqrt (∑ j, zt r j ^ 2) ≤ (W0_op r + BW_t) * Ht r.castSucc) := by
  have hW_op : ∀ r (u : Fin (m r.castSucc) → ℝ),
      Real.sqrt (∑ j, (∑ i, Wt r j i * u i) ^ 2) ≤ (W0_op r + BW_t) * Real.sqrt (∑ i, u i ^ 2) := fun r u => by
    simp_rw [show ∀ j, ∑ i, Wt r j i * u i = (∑ i, W0 r j i * u i) + (∑ i, (Wt r j i - W0 r j i) * u i) from
      fun j => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
    have h0 : Real.sqrt (∑ j, (∑ i, W0 r j i * u i) ^ 2) ≤ W0_op r * Real.sqrt (∑ i, u i ^ 2) :=
      (Real.sqrt_le_sqrt (hW0_op r u)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hW0_nn r)])
    have hd := (frob_mulVec_le (fun j i => Wt r j i - W0 r j i) u).trans
      (mul_le_mul_of_nonneg_right (hBW r) (Real.sqrt_nonneg _))
    exact (l2_add_sqrt_le _ _).trans ((add_le_add h0 hd).trans_eq (by ring))
  have hH : ∀ p, Real.sqrt (∑ i, ht p i ^ 2) ≤ Ht p := by
    refine Fin.induction (by rw [hH0, hh0]) fun r ih => ?_
    have htz : Real.sqrt (∑ j, ht r.succ j ^ 2) ≤ Act.L_σ * Real.sqrt (∑ j, zt r j ^ 2) := by
      have hsum_le : ∑ j, ht r.succ j ^ 2 ≤ Act.L_σ ^ 2 * ∑ j, zt r j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hl := Act.hσ_lip (zt r j) 0
        rw [sub_zero, ← hh_succ r j] at hl
        calc ht r.succ j ^ 2 = |ht r.succ j| ^ 2 := (sq_abs _).symm
          _ ≤ (Act.L_σ * |zt r j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
          _ = Act.L_σ ^ 2 * zt r j ^ 2 := by rw [mul_pow, sq_abs]
      exact (Real.sqrt_le_sqrt hsum_le).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Act.hL_pos.le])
    have hzr : Real.sqrt (∑ j, zt r j ^ 2) ≤ (W0_op r + BW_t) * Ht r.castSucc := by
      simp_rw [hz r]; exact (hW_op r (ht r.castSucc)).trans (mul_le_mul_of_nonneg_left ih (add_nonneg (hW0_nn r) hBW_nn))
    rw [hHs r]
    exact (htz.trans (mul_le_mul_of_nonneg_left hzr Act.hL_pos.le)).trans_eq (by ring)
  refine ⟨hW_op, hH, fun r => ?_⟩
  simp_rw [hz r]; exact (hW_op r _).trans (mul_le_mul_of_nonneg_left (hH r.castSucc) (add_nonneg (hW0_nn r) hBW_nn))
private lemma p4_single_step_bregman_le (Act : OrderKJetMotherWavelet) {ell : ℕ} (m : Fin (ell + 2) → ℕ)
    (Wt Wt1 gt : (r : Fin (ell + 1)) → Fin (m r.succ) → Fin (m r.castSucc) → ℝ)
    (ht ht1 : (k : Fin (ell + 2)) → Fin (m k) → ℝ) (zt zt1 : (r : Fin (ell + 1)) → Fin (m r.succ) → ℝ)
    (W0_op : Fin (ell + 1) → ℝ) (Ht1 : Fin (ell + 2) → ℝ) (η BW_t C_path : ℝ)
    (hη : 0 ≤ η) (hM_nn : ∀ r, 0 ≤ W0_op r + BW_t)
    (hW_op : ∀ r (u : Fin (m r.castSucc) → ℝ),
      Real.sqrt (∑ j, (∑ i, Wt r j i * u i) ^ 2) ≤ (W0_op r + BW_t) * Real.sqrt (∑ i, u i ^ 2))
    (hH1 : ∀ p, Real.sqrt (∑ i, ht1 p i ^ 2) ≤ Ht1 p) (hh0 : ht 0 = ht1 0)
    (hzt : ∀ r j, zt r j = ∑ i, Wt r j i * ht r.castSucc i) (hzt1 : ∀ r j, zt1 r j = ∑ i, Wt1 r j i * ht1 r.castSucc i)
    (hhs : ∀ r j, ht r.succ j = Act.σ (zt r j) - Act.σ 0)
    (hhs1 : ∀ r j, ht1 r.succ j = Act.σ (zt1 r j) - Act.σ 0)
    (hstep : ∀ r j i, Wt1 r j i = Wt r j i - η * gt r j i)
    (hC : ∀ k : Fin (ell + 1),
      (∏ r ∈ Finset.univ.filter (fun r => k < r), (Act.L_σ * (W0_op r + BW_t)) ^ 2) * Ht1 k.castSucc ^ 2 ≤ C_path) :
    ∑ j : Fin (m (Fin.last ell).succ),
        Act.secantDiv (zt (Fin.last ell) j) (zt1 (Fin.last ell) j - zt (Fin.last ell) j) ≤
      ((Act.L_σ / 2) * ((ell + 1 : ℕ) : ℝ) * C_path * η ^ 2) * (∑ r, ∑ j, ∑ i, gt r j i ^ 2) := by
  let gNorm : Fin (ell + 1) → ℝ := fun r => Real.sqrt (∑ j, ∑ i, gt r j i ^ 2)
  let hDiff : Fin (ell + 2) → ℝ := fun p => Real.sqrt (∑ i, (ht1 p i - ht p i) ^ 2)
  let dzNorm : Fin (ell + 1) → ℝ := fun r => Real.sqrt (∑ j, (zt1 r j - zt r j) ^ 2); let dhNorm := fun r : Fin (ell + 1) => hDiff r.castSucc
  let bVec : Fin (ell + 1) → ℝ := fun r => Ht1 r.castSucc * (η * gNorm r); let W_op := fun r => W0_op r + BW_t
  let M_op := fun r => Act.L_σ * W_op r
  let P : Fin (ell + 1) → ℝ := fun r => ∏ q ∈ Finset.univ.filter (fun q => r < q), M_op q
  have hdz_step : ∀ r, dzNorm r ≤ bVec r + W_op r * dhNorm r := fun r => by
    have hdiff_j : ∀ j, zt1 r j - zt r j = (∑ i, (-η * gt r j i) * ht1 r.castSucc i) +
        (∑ i, Wt r j i * (ht1 r.castSucc i - ht r.castSucc i)) := fun j => by
      rw [hzt1 r j, hzt r j, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hstep r j i]; ring
    dsimp [dzNorm, bVec, W_op, dhNorm, hDiff]; simp_rw [hdiff_j]
    have hfg : Real.sqrt (∑ j, ∑ i, (-η * gt r j i) ^ 2) = η * gNorm r := by
      rw [show (∑ j, ∑ i, (-η * gt r j i) ^ 2) = η ^ 2 * (∑ j, ∑ i, gt r j i ^ 2) by
        simp_rw [mul_pow, neg_sq, ← Finset.mul_sum], Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη]
    have h1 : Real.sqrt (∑ j, (∑ i, (-η * gt r j i) * ht1 r.castSucc i) ^ 2) ≤ Ht1 r.castSucc * (η * gNorm r) := by
      refine (frob_mulVec_le (fun j i => -η * gt r j i) (ht1 r.castSucc)).trans ?_
      rw [hfg, mul_comm]; exact mul_le_mul_of_nonneg_right (hH1 r.castSucc) (mul_nonneg hη (Real.sqrt_nonneg _))
    exact (l2_add_sqrt_le _ _).trans (add_le_add h1 (hW_op r _))
  have hlast : dzNorm (Fin.last ell) ≤ ∑ k, P k * bVec k :=
    chain_layer_perturbation dzNorm dhNorm bVec W_op Act.L_σ hM_nn Act.hL_pos.le
      (by dsimp [dhNorm, hDiff]; simp [hh0]) (fun r => by
        dsimp [dhNorm, hDiff, dzNorm]
        have hsum_le : ∑ i, (ht1 r.castSucc.succ i - ht r.castSucc.succ i) ^ 2 ≤
            Act.L_σ ^ 2 * ∑ i, (zt1 r.castSucc i - zt r.castSucc i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hsub : ht1 r.castSucc.succ i - ht r.castSucc.succ i =
              Act.σ (zt1 r.castSucc i) - Act.σ (zt r.castSucc i) := by
            rw [hhs1, hhs]; ring
          rw [hsub, ← sq_abs (Act.σ (zt1 r.castSucc i) - Act.σ (zt r.castSucc i)),
            ← sq_abs (zt1 r.castSucc i - zt r.castSucc i)]
          calc |Act.σ (zt1 r.castSucc i) - Act.σ (zt r.castSucc i)| ^ 2
              ≤ (Act.L_σ * |zt1 r.castSucc i - zt r.castSucc i|) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (Act.hσ_lip _ _) 2
            _ = Act.L_σ ^ 2 * |zt1 r.castSucc i - zt r.castSucc i| ^ 2 := by ring
        exact (Real.sqrt_le_sqrt hsum_le).trans_eq
          (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Act.hL_pos.le])) hdz_step
  have hcs_last : (∑ k, P k * bVec k) ^ 2 ≤ ((ell + 1 : ℕ) : ℝ) * ∑ k, (P k * bVec k) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun k => P k * bVec k)
  have hsq1 : ∑ j, (zt1 (Fin.last ell) j - zt (Fin.last ell) j) ^ 2 ≤ ((ell + 1 : ℕ) : ℝ) * ∑ k, (P k * bVec k) ^ 2 := by
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hlast 2).trans hcs_last
  have hsum_k : ∑ k, (P k * bVec k) ^ 2 ≤ (C_path * η ^ 2) * (∑ r, ∑ j, ∑ i, gt r j i ^ 2) := by
    refine (Finset.sum_le_sum fun k _ => ?_).trans_eq (Finset.mul_sum _ _ _).symm
    dsimp [bVec]; rw [show (P k * (Ht1 k.castSucc * (η * gNorm k))) ^ 2 =
      ((P k ^ 2 * Ht1 k.castSucc ^ 2) * η ^ 2) * gNorm k ^ 2 by ring,
      show P k ^ 2 = ∏ q ∈ Finset.univ.filter (fun q => k < q), M_op q ^ 2 by
        dsimp [P]; rw [sq, ← Finset.prod_mul_distrib]; simp_rw [← sq],
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC k) (sq_nonneg η))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc ∑ j, Act.secantDiv (zt (Fin.last ell) j) (zt1 (Fin.last ell) j - zt (Fin.last ell) j)
      ≤ ∑ j, (Act.L_σ / 2) * (zt1 (Fin.last ell) j - zt (Fin.last ell) j) ^ 2 :=
        Finset.sum_le_sum fun _ _ => (Act.secantDiv_bounds _ _).2
    _ = (Act.L_σ / 2) * ∑ j, (zt1 (Fin.last ell) j - zt (Fin.last ell) j) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (Act.L_σ / 2) * (((ell + 1 : ℕ) : ℝ) * ((C_path * η ^ 2) * (∑ r, ∑ j, ∑ i, gt r j i ^ 2))) :=
        mul_le_mul_of_nonneg_left (hsq1.trans (mul_le_mul_of_nonneg_left hsum_k (Nat.cast_nonneg _)))
          (by linarith [Act.hL_pos])
    _ = ((Act.L_σ / 2) * ((ell + 1 : ℕ) : ℝ) * C_path * η ^ 2) * (∑ r, ∑ j, ∑ i, gt r j i ^ 2) := by ring
/-- Recursive `ℓ₂` hidden-state ceiling across layers `0 .. ell + 1` in Prop P4. -/
@[irreducible] def p4HiddenCap (Act : OrderKJetMotherWavelet) {ell : ℕ} (m : Fin (ell + 2) → ℕ)
    (x : Fin (m 0) → ℝ) (W0_op : Fin (ell + 1) → ℝ) (B_W : ℕ → ℝ) : Fin (ell + 2) → ℕ → ℝ :=
  Fin.induction (fun _ => Real.sqrt (∑ i, x i ^ 2))
    (fun r H_prev t => Act.L_σ * (W0_op r + B_W t) * H_prev t)
private lemma p4HiddenCap_zero (Act : OrderKJetMotherWavelet) {ell : ℕ} (m : Fin (ell + 2) → ℕ)
    (x : Fin (m 0) → ℝ) (W0_op : Fin (ell + 1) → ℝ) (B_W : ℕ → ℝ) (t : ℕ) :
    p4HiddenCap Act m x W0_op B_W 0 t = Real.sqrt (∑ i, x i ^ 2) := by
  unfold p4HiddenCap; simp
private lemma p4HiddenCap_succ (Act : OrderKJetMotherWavelet) {ell : ℕ} (m : Fin (ell + 2) → ℕ)
    (x : Fin (m 0) → ℝ) (W0_op : Fin (ell + 1) → ℝ) (B_W : ℕ → ℝ) (r : Fin (ell + 1)) (t : ℕ) :
    p4HiddenCap Act m x W0_op B_W r.succ t =
      Act.L_σ * (W0_op r + B_W t) * p4HiddenCap Act m x W0_op B_W r.castSucc t := by
  unfold p4HiddenCap; rw [Fin.induction_succ]
/-- Theorem 5(2) (`finite-step verification`): Prop P4 box-free `ℓ₂` ceilings & cumulative `(M2)` secant-Bregman dissipation bound. -/
theorem prop_P4_bregman_dissipation_ceiling (Act : OrderKJetMotherWavelet) {ell N : ℕ} (m : Fin (ell + 2) → ℕ)
    (W g : (r : Fin (ell + 1)) → ℕ → Fin (m r.succ) → Fin (m r.castSucc) → ℝ)
    (h : (k : Fin (ell + 2)) → ℕ → Fin (m k) → ℝ) (z : (r : Fin (ell + 1)) → ℕ → Fin (m r.succ) → ℝ)
    (x : Fin (m 0) → ℝ) (W0_op : Fin (ell + 1) → ℝ) (Lcal err : ℕ → ℝ)
    {η η_eff C_path : ℝ} (hη : 0 ≤ η) (hη_eff : 0 < η_eff) (hC_nn : 0 ≤ C_path) (hW0_nn : ∀ r, 0 ≤ W0_op r)
    (hW0_op : ∀ (r : Fin (ell + 1)) (u : Fin (m r.castSucc) → ℝ),
      ∑ j, (∑ i, W r 0 j i * u i) ^ 2 ≤ W0_op r ^ 2 * ∑ i, u i ^ 2)
    (hh0 : ∀ t, h 0 t = x) (hz : ∀ r t j, z r t j = ∑ i, W r t j i * h r.castSucc t i)
    (hh_succ : ∀ r t j, h r.succ t j = Act.σ (z r t j) - Act.σ 0)
    (hstep : ∀ r t j i, W r (t + 1) j i = W r t j i - η * g r t j i) (hL_nonneg : ∀ t ≤ N, 0 ≤ Lcal t)
    (hdesc : ∀ t < N, Lcal (t + 1) - Lcal t ≤ -η_eff * (∑ r, ∑ j, ∑ i, g r t j i ^ 2) + err t) :
    let E : ℕ → ℝ := fun t => Lcal 0 + ∑ s ∈ Finset.range t, err s
    let B_W : ℕ → ℝ := fun t => Real.sqrt (η ^ 2 * (t : ℝ) / η_eff * E t)
    let H : (k : Fin (ell + 2)) → ℕ → ℝ := p4HiddenCap Act m x W0_op B_W
    (∀ t < N, ∀ k : Fin (ell + 1),
      (∏ r ∈ Finset.univ.filter (fun r => k < r), (Act.L_σ * (W0_op r + B_W t)) ^ 2) *
        H k.castSucc (t + 1) ^ 2 ≤ C_path) →
    (∀ t ≤ N, ∀ r : Fin (ell + 1),
      Real.sqrt (∑ j, ∑ i, (W r t j i - W r 0 j i) ^ 2) ≤ B_W t ∧
      Real.sqrt (∑ j, z r t j ^ 2) ≤ (W0_op r + B_W t) * H r.castSucc t) ∧
    ∑ t ∈ Finset.range N, ∑ j : Fin (m (Fin.last ell).succ),
        Act.secantDiv (z (Fin.last ell) t j) (z (Fin.last ell) (t + 1) j - z (Fin.last ell) t j) ≤
      (Act.L_σ / 2) * ((ell + 1 : ℕ) : ℝ) * C_path * (η ^ 2 / η_eff) * E N := by
  intro E B_W H hC_path
  let G_step : ℕ → ℝ := fun s => ∑ r, ∑ j, ∑ i, g r s j i ^ 2
  have htele : ∀ T ≤ N, ∑ s ∈ Finset.range T, G_step s ≤ E T / η_eff :=
    p4_tele_le G_step Lcal err η_eff hη_eff hL_nonneg hdesc
  have hBW_nn : ∀ t, 0 ≤ B_W t := fun t => Real.sqrt_nonneg (η ^ 2 * (t : ℝ) / η_eff * E t)
  have hBW : ∀ t ≤ N, ∀ r, Real.sqrt (∑ j, ∑ i, (W r t j i - W r 0 j i) ^ 2) ≤ B_W t := fun t ht r =>
    p4_frob_disp_le (fun s => W r s) (fun s => g r s) η η_eff (E t) (fun s => hstep r s) t
      ((Finset.sum_le_sum fun s _ => Finset.single_le_sum (f := fun r' => ∑ j, ∑ i, g r' s j i ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ r)).trans (htele t ht))
  have hall := fun t (ht : t ≤ N) => p4_layer_op_and_hidden_le Act m (fun r => W r 0) (fun r => W r t)
    (fun p => h p t) (fun r => z r t) x W0_op (B_W t) (fun p => H p t) hW0_nn (hBW_nn t) hW0_op (hBW t ht)
    (hh0 t) (fun r => hz r t) (fun r => hh_succ r t)
    (p4HiddenCap_zero Act m x W0_op B_W t) (fun r => p4HiddenCap_succ Act m x W0_op B_W r t)
  refine ⟨fun t ht r => ⟨hBW t ht r, (hall t ht).2.2 r⟩, ?_⟩
  have hsum_t : ∑ t ∈ Finset.range N, ∑ j : Fin (m (Fin.last ell).succ),
      Act.secantDiv (z (Fin.last ell) t j) (z (Fin.last ell) (t + 1) j - z (Fin.last ell) t j) ≤
      ((Act.L_σ / 2) * ((ell + 1 : ℕ) : ℝ) * C_path * η ^ 2) * ∑ t ∈ Finset.range N, G_step t :=
    (Finset.sum_le_sum fun t ht => by
      have htN : t < N := Finset.mem_range.mp ht
      exact p4_single_step_bregman_le Act m (fun r => W r t) (fun r => W r (t + 1)) (fun r => g r t)
        (fun p => h p t) (fun p => h p (t + 1)) (fun r => z r t) (fun r => z r (t + 1))
        W0_op (fun p => H p (t + 1)) η (B_W t) C_path hη (fun r => add_nonneg (hW0_nn r) (hBW_nn t))
        (hall t htN.le).1 (hall (t + 1) htN).2.1 ((hh0 t).trans (hh0 (t + 1)).symm)
        (fun r => hz r t) (fun r => hz r (t + 1)) (fun r => hh_succ r t) (fun r => hh_succ r (t + 1))
        (fun r => hstep r t) (hC_path t htN)).trans_eq
      (Finset.mul_sum (Finset.range N) G_step ((Act.L_σ / 2) * ((ell + 1 : ℕ) : ℝ) * C_path * η ^ 2)).symm
  have hK_nn : 0 ≤ (Act.L_σ / 2) * ((ell + 1 : ℕ) : ℝ) * C_path * η ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith [Act.hL_pos]) (Nat.cast_nonneg _)) hC_nn) (sq_nonneg η)
  exact hsum_t.trans ((mul_le_mul_of_nonneg_left (htele N le_rfl) hK_nn).trans_eq
    (p4_const_eq ((Act.L_σ / 2) * ((ell + 1 : ℕ) : ℝ)) C_path η η_eff (E N)))
end
end
end Paper.Library.CoherentFitting.SpacetimeClosure.DeepClosure
