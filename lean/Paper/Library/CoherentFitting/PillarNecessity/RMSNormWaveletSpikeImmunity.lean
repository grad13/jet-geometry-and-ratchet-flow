module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.Common.GramLoewner
public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet

/-! # RMSNorm Localized-Kernel & `(M2)` Mother-Wavelet Planted-Spike Immunity (limit-purged)
Standalone pure-Mathlib (`v4.35.0`), strictly limit-purged (limit-purged) and pure-`(M2)` formalization
proving that Pre-Layer RMSNorm (`u_j = γ z_j / rms(z)`) paired with any `OrderKJetMotherWavelet`
discrete-jet weight `m2JetWeight Act u = |jetK Act.σ Act.h Act.k_star u|` simultaneously preserves
an `m`-independent `O(1)` bulk active window, guarantees an `ℓ_∞`-free quantile bulk Gram floor on
arbitrary active subsets `U ⊆ S_active` regardless of unbounded non-bulk outliers, and suppresses
`√m`-scale planted-spike pairing contributions via `Act.φ_tail` (reducing to exact zero for compactly
supported mother wavelets)—even when a single planted spike drives `IPR_4(rmsNorm γ z) ≥ m / 4`. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity
open Matrix
open Paper.Library.Common.LinearAlgebra
open Paper.Library.Common.GramLoewner
export Paper.Library.Common.GramLoewner (gram RelLower)
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — RMSNorm, Kernel-Absorbed Dual Matrices & Subset Gram Primitives -/
def msq {m : ℕ} (z : Fin m → ℝ) : ℝ := (∑ j : Fin m, (z j) ^ 2) / (m : ℝ)
def rms {m : ℕ} (z : Fin m → ℝ) : ℝ := Real.sqrt (msq z)
def rmsNorm {m : ℕ} (γ : ℝ) (z : Fin m → ℝ) : Fin m → ℝ := fun j => γ * z j / rms z
def kernelDual {m r : ℕ} (w : ℝ → ℝ) (V : Matrix (Fin m) (Fin r) ℝ) (u : Fin m → ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun j a => w (u j) * V j a
def subsetProj {m : ℕ} (S : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun j => if j ∈ S then 1 else 0)
def gram_U {m r : ℕ} (U : Finset (Fin m)) (X : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Xᵀ * subsetProj U * X

lemma kernelDual_mulVec_apply {m r : ℕ} (w : ℝ → ℝ) (V : Matrix (Fin m) (Fin r) ℝ)
    (u : Fin m → ℝ) (x : Fin r → ℝ) (j : Fin m) :
    ((kernelDual w V u) *ᵥ x) j = w (u j) * (V *ᵥ x) j := by
  simp only [kernelDual, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

lemma gram_quadForm {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℝ) (x : Fin r → ℝ) :
    x ⬝ᵥ (gram X *ᵥ x) = ∑ j : Fin m, ((X *ᵥ x) j) ^ 2 := by
  have h : x ⬝ᵥ ((Xᵀ * X) *ᵥ x) = (X *ᵥ x) ⬝ᵥ (X *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simpa [gram, dotProduct, sq] using h

lemma gram_U_quadForm {m r : ℕ} (U : Finset (Fin m)) (X : Matrix (Fin m) (Fin r) ℝ) (x : Fin r → ℝ) :
    x ⬝ᵥ (gram_U U X *ᵥ x) = ∑ j ∈ U, ((X *ᵥ x) j) ^ 2 := by
  have h : x ⬝ᵥ ((Xᵀ * subsetProj U * X) *ᵥ x) = (X *ᵥ x) ⬝ᵥ (subsetProj U *ᵥ (X *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  rw [gram_U, h]
  simp only [subsetProj, dotProduct, Matrix.mulVec_diagonal]
  refine (Finset.sum_subset (Finset.subset_univ U) fun j _ hj => by simp [hj]).symm.trans ?_
  exact Finset.sum_congr rfl fun j hj => by simp only [hj, ↓reduceIte, one_mul, sq]

lemma subsetProj_add_compl {m : ℕ} (S : Finset (Fin m)) :
    subsetProj S + subsetProj (Finset.univ \ S) = (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ S <;> simp [subsetProj, hi]
  · simp [subsetProj, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Even a single `√m`-scale planted spike automatically supplies the `O(m)` total energy floor. -/
theorem single_spike_msq_floor {m : ℕ} (z : Fin m → ℝ) (j_star : Fin m) {γ_spike : ℝ}
    (hγs : 0 ≤ γ_spike) (hspike : γ_spike * Real.sqrt (m : ℝ) ≤ |z j_star|) :
    γ_spike ^ 2 * (m : ℝ) ≤ ∑ j : Fin m, (z j) ^ 2 := by
  have hsq : γ_spike ^ 2 * (m : ℝ) ≤ (z j_star) ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hγs (Real.sqrt_nonneg _)) hspike 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), sq_abs] at h1
  exact hsq.trans (Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ j_star))

/-- **Honest High-`IPR_4` Observation (limit-purged)**: single-spike fourth-moment localization `IPR_4 ≥ m / 4`. -/
theorem rmsnorm_single_spike_ipr4_ge {m : ℕ} (z : Fin m → ℝ) (γ : ℝ) (j₀ : Fin m)
    (hrest_pos : 0 < ∑ j ∈ Finset.univ.erase j₀, (z j) ^ 2)
    (hspike_dom : ∑ j ∈ Finset.univ.erase j₀, (z j) ^ 2 ≤ |z j₀| ^ 2) :
    ∑ j : Fin m, (rmsNorm γ z j) ^ 2 = γ ^ 2 * (m : ℝ) ∧
      (1 / 4 : ℝ) * (∑ j : Fin m, (rmsNorm γ z j) ^ 2) ^ 2 ≤ ∑ j : Fin m, (rmsNorm γ z j) ^ 4 ∧
      ((m : ℝ) / 4) * (∑ j : Fin m, (rmsNorm γ z j) ^ 2) ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, (rmsNorm γ z j) ^ 4 := by
  have hm_pos : 0 < m := Fin.pos j₀
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hraw_split := Finset.add_sum_erase Finset.univ (fun j => (z j) ^ 2) (Finset.mem_univ j₀)
  have htot_pos : 0 < ∑ j : Fin m, (z j) ^ 2 := by linarith [sq_nonneg (z j₀)]
  have hmsq_pos : 0 < msq z := div_pos htot_pos hm_real_pos
  have hnorm_sq : ∀ j : Fin m, (rmsNorm γ z j) ^ 2 = (γ ^ 2 / msq z) * (z j) ^ 2 := fun j => by
    dsimp [rmsNorm, rms]
    rw [div_pow, mul_pow, Real.sq_sqrt hmsq_pos.le]
    ring
  have hl2 : ∑ j : Fin m, (rmsNorm γ z j) ^ 2 = γ ^ 2 * (m : ℝ) := by
    simp_rw [hnorm_sq, ← Finset.mul_sum]
    dsimp [msq]
    field_simp [htot_pos.ne', hm_real_pos.ne']
  have hu_split := Finset.add_sum_erase Finset.univ (fun j => (rmsNorm γ z j) ^ 2) (Finset.mem_univ j₀)
  have hu_rest : ∑ j ∈ Finset.univ.erase j₀, (rmsNorm γ z j) ^ 2 ≤ (rmsNorm γ z j₀) ^ 2 := by
    simp_rw [hnorm_sq, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hspike_dom.trans_eq (sq_abs (z j₀))) (div_nonneg (sq_nonneg γ) hmsq_pos.le)
  have hu_sum_nn : 0 ≤ ∑ j : Fin m, (rmsNorm γ z j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_le : (∑ j : Fin m, (rmsNorm γ z j) ^ 2) ^ 2 ≤ 4 * (rmsNorm γ z j₀) ^ 4 := by
    have h2 := pow_le_pow_left₀ hu_sum_nn (by linarith : ∑ j : Fin m, (rmsNorm γ z j) ^ 2 ≤ 2 * (rmsNorm γ z j₀) ^ 2) 2
    linarith [show (2 * (rmsNorm γ z j₀) ^ 2) ^ 2 = 4 * (rmsNorm γ z j₀) ^ 4 by ring]
  have h4_nn : ∀ j : Fin m, 0 ≤ (rmsNorm γ z j) ^ 4 := fun j =>
    (show (rmsNorm γ z j) ^ 4 = ((rmsNorm γ z j) ^ 2) ^ 2 by ring) ▸ sq_nonneg _
  have hsingle4 : (rmsNorm γ z j₀) ^ 4 ≤ ∑ j : Fin m, (rmsNorm γ z j) ^ 4 :=
    Finset.single_le_sum (fun j _ => h4_nn j) (Finset.mem_univ j₀)
  have hipr_raw : (1 / 4 : ℝ) * (∑ j : Fin m, (rmsNorm γ z j) ^ 2) ^ 2 ≤ ∑ j : Fin m, (rmsNorm γ z j) ^ 4 := by linarith
  have hipr_scaled : ((m : ℝ) / 4) * (∑ j : Fin m, (rmsNorm γ z j) ^ 2) ^ 2 ≤
      (m : ℝ) * ∑ j : Fin m, (rmsNorm γ z j) ^ 4 := by
    calc ((m : ℝ) / 4) * (∑ j : Fin m, (rmsNorm γ z j) ^ 2) ^ 2
        = (m : ℝ) * ((1 / 4 : ℝ) * (∑ j : Fin m, (rmsNorm γ z j) ^ 2) ^ 2) := by ring
      _ ≤ (m : ℝ) * ∑ j : Fin m, (rmsNorm γ z j) ^ 4 :=
          mul_le_mul_of_nonneg_left hipr_raw hm_real_pos.le
  exact ⟨hl2, hipr_raw, hipr_scaled⟩

/-! ## Section 2 — Private Kernel Plumbing & Pure-`(M2)` Mother-Wavelet Spike-Immunity Theorems -/

def m2JetWeight (Act : OrderKJetMotherWavelet) (u : ℝ) : ℝ := |jetK Act.σ Act.h Act.k_star u|

def m2JetDual (Act : OrderKJetMotherWavelet) {m r : ℕ}
    (V : Matrix (Fin m) (Fin r) ℝ) (u : Fin m → ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  kernelDual (m2JetWeight Act) V u

private lemma rmsnorm_abs_le_of_rms_ge {m : ℕ} (z : Fin m → ℝ) (j : Fin m) {γ Z_raw r_lo : ℝ}
    (hγ : 0 < γ) (hr_lo : 0 < r_lo) (hrms_ge : r_lo ≤ rms z) (hz : |z j| ≤ Z_raw) :
    |rmsNorm γ z j| ≤ γ * Z_raw / r_lo := by
  have hrms_pos : 0 < rms z := lt_of_lt_of_le hr_lo hrms_ge
  dsimp [rmsNorm]
  rw [abs_div, abs_mul, abs_of_pos hγ, abs_of_pos hrms_pos]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hγ.le) hrms_pos.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg hγ.le ((abs_nonneg (z j)).trans hz)) hr_lo hrms_ge)

private lemma rmsnorm_abs_ge_of_rms_le {m : ℕ} (z : Fin m → ℝ) (j_star : Fin m) {γ γ_spike r_hi : ℝ}
    (hγ : 0 < γ) (hγ_spike : 0 ≤ γ_spike) (hrms_pos : 0 < rms z) (hrms_le : rms z ≤ r_hi)
    (hspike : γ_spike * Real.sqrt (m : ℝ) ≤ |z j_star|) :
    (γ * γ_spike / r_hi) * Real.sqrt (m : ℝ) ≤ |rmsNorm γ z j_star| := by
  dsimp [rmsNorm]
  rw [abs_div, abs_mul, abs_of_pos hγ, abs_of_pos hrms_pos]
  have hnum_nn : 0 ≤ γ * (γ_spike * Real.sqrt (m : ℝ)) :=
    mul_nonneg hγ.le (mul_nonneg hγ_spike (Real.sqrt_nonneg _))
  have h1 := div_le_div_of_nonneg_left hnum_nn hrms_pos hrms_le
  have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hspike hγ.le) hrms_pos.le
  exact (show (γ * γ_spike / r_hi) * Real.sqrt (m : ℝ) =
    γ * (γ_spike * Real.sqrt (m : ℝ)) / r_hi by ring).le.trans (h1.trans h2)

private lemma frobSq_kernel_sub_pairing_le {m r : ℕ} (w : ℝ → ℝ) (V C : Matrix (Fin m) (Fin r) ℝ)
    (u : Fin m → ℝ) (S : Finset (Fin m)) (B : ℝ) (hw_nn : ∀ x : ℝ, 0 ≤ w x)
    (hB : ∀ j ∈ S, w (u j) ≤ B) (hC : ∀ j : Fin m, ∀ b : Fin r, |C j b| ≤ 1) :
    frobSq ((kernelDual w V u)ᵀ * subsetProj S * C) ≤ (r : ℝ) * (S.card : ℝ) * B ^ 2 * frobSq V := by
  have hEntry : ∀ a b : Fin r,
      (((kernelDual w V u)ᵀ * subsetProj S * C) a b) ^ 2 ≤
        ((S.card : ℝ) * B ^ 2) * ∑ j : Fin m, (V j a) ^ 2 := fun a b => by
    have hSC : ∀ j : Fin m, (subsetProj S * C) j b = if j ∈ S then C j b else 0 := fun j => by
      simp [subsetProj, Matrix.mul_apply, Matrix.diagonal_apply]
    have hEq : ((kernelDual w V u)ᵀ * subsetProj S * C) a b = ∑ j ∈ S, V j a * (w (u j) * C j b) := by
      rw [Matrix.mul_assoc]
      simp only [kernelDual, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hSC]
      refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [hj]).symm.trans ?_
      exact Finset.sum_congr rfl fun j hj => by simp only [hj, ↓reduceIte]; ring
    have hW : ∑ j ∈ S, (w (u j) * C j b) ^ 2 ≤ (S.card : ℝ) * B ^ 2 := by
      refine (Finset.sum_le_sum (g := fun _ => B ^ 2) fun j hj => ?_).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
      have habs : |w (u j) * C j b| ≤ B := by
        rw [abs_mul, abs_of_nonneg (hw_nn (u j))]
        exact (mul_le_mul_of_nonneg_left (hC j b) (hw_nn (u j))).trans ((mul_one _).trans_le (hB j hj))
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) habs 2)
    rw [hEq]
    exact ((Finset.sum_mul_sq_le_sq_mul_sq S (fun j => V j a) (fun j => w (u j) * C j b)).trans
      (mul_le_mul (Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg (V j a)) hW
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans_eq (by ring)
  unfold frobSq
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hEntry a b).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

private lemma rmsnorm_kernel_spike_immune_pairing_closure {m r : ℕ} (w φ_tail : ℝ → ℝ)
    (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) (S : Finset (Fin m))
    {γ γ_spike E_tot Z_tail : ℝ} (hγ : 0 < γ) (hγ_spike : 0 ≤ γ_spike)
    (hrms_pos : 0 < rms z) (hrms_le : rms z ≤ Real.sqrt E_tot) (hw_nn : ∀ u : ℝ, 0 ≤ w u)
    (hZ_tail : Z_tail ≤ (γ * γ_spike / Real.sqrt E_tot) * Real.sqrt (m : ℝ))
    (hw_tail : ∀ u : ℝ, Z_tail ≤ |u| → w u ≤ φ_tail |u|)
    (hφ_anti : ∀ ⦃a b : ℝ⦄, Z_tail ≤ a → a ≤ b → φ_tail b ≤ φ_tail a)
    (hS : ∀ j ∈ S, γ_spike * Real.sqrt (m : ℝ) ≤ |z j|) (hC : ∀ j : Fin m, ∀ b : Fin r, |C j b| ≤ 1) :
    let W := kernelDual w V (rmsNorm γ z)
    let F_spike := Wᵀ * subsetProj S * C
    Wᵀ * C - F_spike = Wᵀ * subsetProj (Finset.univ \ S) * C ∧
      frobSq F_spike ≤
        (r : ℝ) * (S.card : ℝ) * (φ_tail ((γ * γ_spike / Real.sqrt E_tot) * Real.sqrt (m : ℝ))) ^ 2 * frobSq V := by
  intro W F_spike
  have hDecomp : Wᵀ * C - F_spike = Wᵀ * subsetProj (Finset.univ \ S) * C := by
    have h1 : Wᵀ * (subsetProj S + subsetProj (Finset.univ \ S)) * C = Wᵀ * C := by
      rw [subsetProj_add_compl, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul] at h1
    rw [← h1, add_sub_cancel_left]
  have hTail : ∀ j ∈ S, w (rmsNorm γ z j) ≤ φ_tail ((γ * γ_spike / Real.sqrt E_tot) * Real.sqrt (m : ℝ)) := by
    intro j hj
    have hge := rmsnorm_abs_ge_of_rms_le z j hγ hγ_spike hrms_pos hrms_le (hS j hj)
    exact (hw_tail _ (hZ_tail.trans hge)).trans (hφ_anti hZ_tail hge)
  exact ⟨hDecomp, frobSq_kernel_sub_pairing_le w V C (rmsNorm γ z) S _ hw_nn hTail hC⟩

/-- **Pure-`(M2)` Master Theorem 1 (limit-purged RMSNorm Planted-Spike Bulk Window & Mother-Wavelet Envelope)**. -/
theorem rmsnorm_m2_planted_spike_bulk_window (Act : OrderKJetMotherWavelet) {m : ℕ}
    (hm : 0 < m) (z : Fin m → ℝ) (S : Finset (Fin m)) {γ E_spike E_bulk c_msq : ℝ}
    (hγ : 0 < γ) (hc_msq : 0 < c_msq)
    (hS_energy : ∑ j ∈ S, (z j) ^ 2 ≤ E_spike * (m : ℝ))
    (hBulk_energy : ∑ j ∈ Finset.univ \ S, (z j) ^ 2 ≤ E_bulk * (m : ℝ))
    (hTotal_floor : c_msq * (m : ℝ) ≤ ∑ j : Fin m, (z j) ^ 2) :
    (Real.sqrt c_msq ≤ rms z ∧ rms z ≤ Real.sqrt (E_spike + E_bulk)) ∧
      (∀ {γ_spike : ℝ}, 0 < γ_spike → (∀ j ∈ S, γ_spike * Real.sqrt (m : ℝ) ≤ |z j|) →
        (S.card : ℝ) ≤ E_spike / γ_spike ^ 2) ∧
      (∀ (j : Fin m) {Z_raw : ℝ}, |z j| ≤ Z_raw →
        |rmsNorm γ z j| ≤ γ * Z_raw / Real.sqrt c_msq ∧
          (rmsNorm γ z j ∈ Act.S_active → Act.κ_wave ≤ m2JetWeight Act (rmsNorm γ z j))) ∧
      (∀ (j_star : Fin m) {γ_spike : ℝ}, 0 ≤ γ_spike → γ_spike * Real.sqrt (m : ℝ) ≤ |z j_star| →
        (γ * γ_spike / Real.sqrt (E_spike + E_bulk)) * Real.sqrt (m : ℝ) ≤ |rmsNorm γ z j_star| ∧
          (Act.Z_tail ≤ (γ * γ_spike / Real.sqrt (E_spike + E_bulk)) * Real.sqrt (m : ℝ) →
            m2JetWeight Act (rmsNorm γ z j_star) ≤
              Act.φ_tail ((γ * γ_spike / Real.sqrt (E_spike + E_bulk)) * Real.sqrt (m : ℝ)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_split := Finset.sum_sdiff (f := fun j => (z j) ^ 2) (Finset.subset_univ S)
  have hrms_lo : Real.sqrt c_msq ≤ rms z := Real.sqrt_le_sqrt ((le_div_iff₀ hm_pos).mpr hTotal_floor)
  have hrms_hi : rms z ≤ Real.sqrt (E_spike + E_bulk) :=
    Real.sqrt_le_sqrt ((div_le_iff₀ hm_pos).mpr (by linarith [hS_energy, hBulk_energy, hsum_split]))
  have hsqrt_c_pos : 0 < Real.sqrt c_msq := Real.sqrt_pos.mpr hc_msq
  have hrms_pos : 0 < rms z := lt_of_lt_of_le hsqrt_c_pos hrms_lo
  refine ⟨⟨hrms_lo, hrms_hi⟩, ?_, fun j {Z_raw} hzj => ?_, fun j_star {γ_spike} hγ_spike hspike => ?_⟩
  · intro γ_spike hγ_spike hS
    rw [le_div_iff₀ (sq_pos_of_pos hγ_spike)]
    refine le_of_mul_le_mul_right ?_ hm_pos
    have hcard_sum : (S.card : ℝ) * γ_spike ^ 2 * (m : ℝ) ≤ ∑ j ∈ S, (z j) ^ 2 := by
      rw [mul_assoc, show (S.card : ℝ) * (γ_spike ^ 2 * (m : ℝ)) =
        ∑ _j ∈ S, γ_spike ^ 2 * (m : ℝ) by simp [Finset.sum_const, nsmul_eq_mul]]
      refine Finset.sum_le_sum fun j hj => ?_
      have h1 := pow_le_pow_left₀ (mul_nonneg hγ_spike.le (Real.sqrt_nonneg _)) (hS j hj) 2
      rwa [mul_pow, Real.sq_sqrt hm_pos.le, sq_abs] at h1
    exact hcard_sum.trans hS_energy
  · exact ⟨rmsnorm_abs_le_of_rms_ge z j hγ hsqrt_c_pos hrms_lo hzj,
      fun hact => Act.hactive_floor _ hact⟩
  · have hge := rmsnorm_abs_ge_of_rms_le z j_star hγ hγ_spike hrms_pos hrms_hi hspike
    refine ⟨hge, fun hZ => ?_⟩
    exact (Act.htail_localized _ (hZ.trans hge)).trans (Act.hφ_anti hZ hge)

/-- **Pure-`(M2)` Master Theorem 2 (limit-purged `ℓ_∞`-Free Quantile Bulk Gram Floor)**. -/
theorem m2_quantile_bulk_gram_floor_without_linf (Act : OrderKJetMotherWavelet) {m r : ℕ}
    (V : Matrix (Fin m) (Fin r) ℝ) (u : Fin m → ℝ) (U : Finset (Fin m))
    (hU : ∀ j ∈ U, u j ∈ Act.S_active) :
    (∀ x : Fin r → ℝ, Act.κ_wave ^ 2 * ∑ j ∈ U, ((V *ᵥ x) j) ^ 2 ≤
      ∑ j : Fin m, (((m2JetDual Act V u) *ᵥ x) j) ^ 2) ∧
      RelLower (gram_U U V) (gram (m2JetDual Act V u)) (Act.κ_wave ^ 2) := by
  have hqf : ∀ x : Fin r → ℝ,
      Act.κ_wave ^ 2 * ∑ j ∈ U, ((V *ᵥ x) j) ^ 2 ≤
        ∑ j : Fin m, (((m2JetDual Act V u) *ᵥ x) j) ^ 2 := fun x => by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg (((m2JetDual Act V u) *ᵥ x) j))
    rw [m2JetDual, kernelDual_mulVec_apply, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ Act.hκ_pos.le (Act.hactive_floor (u j) (hU j hj)) 2) (sq_nonneg _)
  exact ⟨hqf, fun x => by unfold quadForm; rw [gram_U_quadForm, gram_quadForm]; exact hqf x⟩

/-- **Pure-`(M2)` Compactly-Supported Mother-Wavelet Corollary (`φ_tail = 0` exact spike annihilation)**. -/
theorem rmsnorm_m2_compact_exact_zero_spike_pairing (Act : OrderKJetMotherWavelet) {m r : ℕ}
    (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) (S : Finset (Fin m))
    {γ γ_spike E_tot : ℝ} (hγ : 0 < γ) (hγ_spike : 0 ≤ γ_spike)
    (hrms_pos : 0 < rms z) (hrms_le : rms z ≤ Real.sqrt E_tot)
    (hZ_tail : Act.Z_tail ≤ (γ * γ_spike / Real.sqrt E_tot) * Real.sqrt (m : ℝ))
    (hS : ∀ j ∈ S, γ_spike * Real.sqrt (m : ℝ) ≤ |z j|) :
    let W := m2JetDual Act V (rmsNorm γ z)
    Act.φ_tail ((γ * γ_spike / Real.sqrt E_tot) * Real.sqrt (m : ℝ)) = 0 →
      (∀ j ∈ S, m2JetWeight Act (rmsNorm γ z j) = 0) ∧
        Wᵀ * subsetProj S * C = 0 ∧ Wᵀ * C = Wᵀ * subsetProj (Finset.univ \ S) * C := by
  intro W hφ_zero
  have hw0 : ∀ j ∈ S, m2JetWeight Act (rmsNorm γ z j) = 0 := fun j hj => by
    have hge := rmsnorm_abs_ge_of_rms_le z j hγ hγ_spike hrms_pos hrms_le (hS j hj)
    have hle := (Act.htail_localized _ (hZ_tail.trans hge)).trans (Act.hφ_anti hZ_tail hge)
    rw [hφ_zero] at hle
    exact le_antisymm hle (abs_nonneg _)
  have hF0 : Wᵀ * subsetProj S * C = 0 := by
    ext a b
    rw [Matrix.mul_assoc]
    simp only [W, m2JetDual, kernelDual, subsetProj, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.diagonal_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ S <;> simp [hj, hw0]
  have hFull : Wᵀ * C = Wᵀ * subsetProj (Finset.univ \ S) * C := by
    have h1 : Wᵀ * (subsetProj S + subsetProj (Finset.univ \ S)) * C = Wᵀ * C := by
      rw [subsetProj_add_compl, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, hF0, zero_add] at h1
    exact h1.symm
  exact ⟨hw0, hF0, hFull⟩

/-- Pure-`(M2)` RMSNorm spike-immune pairing bound for any `OrderKJetMotherWavelet`. -/
lemma rmsnorm_m2_spike_immune_pairing_bound {m r : ℕ} (Act : OrderKJetMotherWavelet)
    (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) (S : Finset (Fin m))
    {γ γ_spike E_tot : ℝ} (hγ : 0 < γ) (hγ_spike : 0 ≤ γ_spike)
    (hrms_pos : 0 < rms z) (hrms_le : rms z ≤ Real.sqrt E_tot)
    (hZ_tail : Act.Z_tail ≤ (γ * γ_spike / Real.sqrt E_tot) * Real.sqrt (m : ℝ))
    (hS : ∀ j ∈ S, γ_spike * Real.sqrt (m : ℝ) ≤ |z j|)
    (hC : ∀ j : Fin m, ∀ b : Fin r, |C j b| ≤ 1) :
    let W := m2JetDual Act V (rmsNorm γ z)
    let F_spike := Wᵀ * subsetProj S * C
    Wᵀ * C - F_spike = Wᵀ * subsetProj (Finset.univ \ S) * C ∧
      frobSq F_spike ≤
        (r : ℝ) * (S.card : ℝ) *
          (Act.φ_tail ((γ * γ_spike / Real.sqrt E_tot) * Real.sqrt (m : ℝ))) ^ 2 * frobSq V :=
  rmsnorm_kernel_spike_immune_pairing_closure (m2JetWeight Act) Act.φ_tail V C z S
    hγ hγ_spike hrms_pos hrms_le (fun _ => abs_nonneg _) hZ_tail Act.htail_localized Act.hφ_anti hS hC

end
end Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity
