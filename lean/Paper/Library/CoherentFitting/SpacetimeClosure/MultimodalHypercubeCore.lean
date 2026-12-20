module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.CoherentFitting.SpacetimeClosure.PhaseZeroContrastBirth

/-! # `Paper.Library.CoherentFitting.SpacetimeClosure.MultimodalHypercubeCore`
Limit-free hypercube pocket ensemble definitions, symmetric-secant update operator, two-group
folding readout, moment identities, derivative-free logistic Jensen inequality, and exponential
crossing step bound shared by Chapter 15 multimodal power-folding theorems. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.MultimodalHypercubeCore

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
  (symSecant lse softmaxProb lseBregman lseBregman_nonneg)
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm rev_triangle_sq_sum)

noncomputable section
set_option autoImplicit false

/-! ## Part 1 — Public Ensemble, Update, and Folding Definitions -/

/-- Hypercube sign vector `s ε p = ±r₀` indexed by `ε : Fin P → Bool`. -/
def hypercubeSign {P : ℕ} (r₀ : ℝ) (ε : Fin P → Bool) : Fin P → ℝ :=
  fun p => if ε p then r₀ else -r₀

/-- Multimodal hypercube pocket vertices `V_P ε = U *ᵥ hypercubeSign r₀ ε`. -/
def hypercubePocket {d P : ℕ} (U : Matrix (Fin d) (Fin P) ℝ) (r₀ : ℝ)
    (ε : Fin P → Bool) : Fin d → ℝ :=
  U *ᵥ hypercubeSign r₀ ε

/-- Balanced binary logistic loss across `2^P` positive pockets and negative `0` (plus `x_perp`). -/
def hypercubeLogisticLoss {d P M : ℕ} (U : Matrix (Fin d) (Fin P) ℝ) (r₀ : ℝ)
    (x_perp : Fin M → Fin d → ℝ) (w : Fin d → ℝ) (b : ℝ) : ℝ :=
  ((∑ ε : Fin P → Bool, ∑ k : Fin M, Real.log (1 + Real.exp
      (-(w ⬝ᵥ (hypercubePocket U r₀ ε + x_perp k) + b)))) / ((2 : ℝ) ^ P * (M : ℝ)) +
    (∑ k : Fin M, Real.log (1 + Real.exp (w ⬝ᵥ x_perp k + b))) / (M : ℝ)) / 2

/-- Balanced covariance contrast `Σ_+ - Σ_-` for `hypercubePocket U r₀` with shared `x_perp`. -/
def hypercubeCovDiff {d P M : ℕ} (U : Matrix (Fin d) (Fin P) ℝ) (r₀ : ℝ)
    (x_perp : Fin M → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.of fun i j => (∑ ε : Fin P → Bool, ∑ k : Fin M, (hypercubePocket U r₀ ε + x_perp k) i *
    (hypercubePocket U r₀ ε + x_perp k) j) / ((2 : ℝ) ^ P * (M : ℝ))) -
  (Matrix.of fun i j => (∑ k : Fin M, x_perp k i * x_perp k j) / (M : ℝ))

/-- Exact symmetric-secant negative-gradient step for `(w, z₂, w₂)` on the balanced hypercube. -/
def secantGradStep (σ : ℝ → ℝ) (h z₂ η w₂ : ℝ) {d P : ℕ}
    (U : Matrix (Fin d) (Fin P) ℝ) (r₀ : ℝ) (w : Fin d → ℝ) : Fin d → ℝ :=
  fun i => w i + (1 / 4) * η * w₂ * ((∑ ε : Fin P → Bool,
    symSecant σ h (z₂ + w ⬝ᵥ hypercubePocket U r₀ ε) * hypercubePocket U r₀ ε i) / (2 : ℝ) ^ P)

/-- Symmetric two-group (`w₂ = +c_out` amplified, `w₂ = -c_out` shrunk) `4P`-neuron readout. -/
def foldedHypercubeNet (σ : ℝ → ℝ) {d P : ℕ} (U : Matrix (Fin d) (Fin P) ℝ)
    (z₂ c_out α_pos α_neg : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ p : Fin P, (c_out * (σ (z₂ + α_pos * (Uᵀ *ᵥ x) p) + σ (z₂ - α_pos * (Uᵀ *ᵥ x) p)) -
    c_out * (σ (z₂ + α_neg * (Uᵀ *ᵥ x) p) + σ (z₂ - α_neg * (Uᵀ *ᵥ x) p)))

/-! ## Part 2 — Hypercube Moment & Projection Identities -/

def flipAt {P : ℕ} (p : Fin P) : Equiv.Perm (Fin P → Bool) :=
  ⟨fun ε => Function.update ε p (!(ε p)), fun ε => Function.update ε p (!(ε p)),
    fun _ => by funext q; by_cases h : q = p <;> simp [h],
    fun _ => by funext q; by_cases h : q = p <;> simp [h]⟩

def flipAll {P : ℕ} : Equiv.Perm (Fin P → Bool) :=
  ⟨fun ε p => !(ε p), fun ε p => !(ε p), fun _ => by funext _; simp, fun _ => by funext _; simp⟩

lemma card_hc (P : ℕ) : (Fintype.card (Fin P → Bool) : ℝ) = (2 : ℝ) ^ P := by
  simp [Fintype.card_pi, Fintype.card_bool]

lemma vns_dot {n : ℕ} (v : Fin n → ℝ) : vecNormSq v = v ⬝ᵥ v :=
  Finset.sum_congr rfl fun _ _ => sq _

lemma sgn_sq {P : ℕ} (r₀ : ℝ) (ε : Fin P → Bool) (p : Fin P) :
    hypercubeSign r₀ ε p ^ 2 = r₀ ^ 2 := by
  unfold hypercubeSign; cases ε p <;> simp

lemma sgn_flip {P : ℕ} (r₀ : ℝ) (p : Fin P) (ε : Fin P → Bool) :
    hypercubeSign r₀ (flipAt p ε) p = -hypercubeSign r₀ ε p := by
  unfold hypercubeSign flipAt; simp only [Equiv.coe_fn_mk, Function.update_self]
  cases ε p <;> simp

lemma sgn_flipAll {P : ℕ} (r₀ : ℝ) (ε : Fin P → Bool) :
    hypercubeSign r₀ (flipAll ε) = -hypercubeSign r₀ ε := by
  funext p; simp only [hypercubeSign, flipAll, Equiv.coe_fn_mk, Pi.neg_apply]
  by_cases h : ε p = true <;> simp [h]

lemma sum_sgn_zero {P : ℕ} (r₀ : ℝ) (p : Fin P) :
    ∑ ε : Fin P → Bool, hypercubeSign r₀ ε p = 0 := by
  have h := Equiv.sum_comp (flipAt p) (fun ε => hypercubeSign r₀ ε p)
  simp_rw [sgn_flip, Finset.sum_neg_distrib] at h; linarith

lemma sum_sgn_mul {P : ℕ} (r₀ : ℝ) (p q : Fin P) :
    ∑ ε : Fin P → Bool, hypercubeSign r₀ ε p * hypercubeSign r₀ ε q =
      if p = q then (2 : ℝ) ^ P * r₀ ^ 2 else 0 := by
  by_cases hpq : p = q
  · subst hpq; simp only [↓reduceIte]
    simp_rw [show ∀ ε, hypercubeSign r₀ ε p * hypercubeSign r₀ ε p = r₀ ^ 2 from fun ε => by
      rw [← sq]; exact sgn_sq r₀ ε p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_hc]
  · simp only [hpq, ↓reduceIte]
    have h := Equiv.sum_comp (flipAt p) (fun ε => hypercubeSign r₀ ε p * hypercubeSign r₀ ε q)
    have hn : ∀ ε, hypercubeSign r₀ (flipAt p ε) q = hypercubeSign r₀ ε q := fun _ => by
      unfold hypercubeSign flipAt; simp [Function.update_of_ne (Ne.symm hpq)]
    simp_rw [sgn_flip, hn, neg_mul, Finset.sum_neg_distrib] at h; linarith

lemma sum_sgn_dot {P : ℕ} (r₀ : ℝ) (a b : Fin P → ℝ) :
    ∑ ε : Fin P → Bool, (a ⬝ᵥ hypercubeSign r₀ ε) * (b ⬝ᵥ hypercubeSign r₀ ε) =
      (2 : ℝ) ^ P * r₀ ^ 2 * (a ⬝ᵥ b) := by
  trans ∑ p, ∑ q, a p * b q * ∑ ε, hypercubeSign r₀ ε p * hypercubeSign r₀ ε q
  · simp_rw [dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp_rw [sum_sgn_mul]; simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma sum_dot_zero {ι : Type*} [Fintype ι] {d : ℕ} (f : ι → Fin d → ℝ)
    (hf : ∀ i, ∑ k : ι, f k i = 0) (w : Fin d → ℝ) : ∑ k : ι, w ⬝ᵥ f k = 0 := by
  simp only [dotProduct]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hf i, mul_zero]

lemma sum_pkt_zero {d P : ℕ} (U : Matrix (Fin d) (Fin P) ℝ) (r₀ : ℝ) (i : Fin d) :
    ∑ ε : Fin P → Bool, hypercubePocket U r₀ ε i = 0 :=
  sum_dot_zero (hypercubeSign r₀) (sum_sgn_zero r₀) (U i)

lemma t_mul_pkt {d P : ℕ} (U : Matrix (Fin d) (Fin P) ℝ) (hU : Uᵀ * U = 1)
    (r₀ : ℝ) (ε : Fin P → Bool) : Uᵀ *ᵥ hypercubePocket U r₀ ε = hypercubeSign r₀ ε := by
  unfold hypercubePocket; rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

lemma dot_pkt {d P : ℕ} (U : Matrix (Fin d) (Fin P) ℝ) (r₀ : ℝ) (w : Fin d → ℝ)
    (ε : Fin P → Bool) : w ⬝ᵥ hypercubePocket U r₀ ε = (Uᵀ *ᵥ w) ⬝ᵥ hypercubeSign r₀ ε := by
  unfold hypercubePocket; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

lemma nsq_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : vecNormSq (c • v) = c ^ 2 * vecNormSq v := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

lemma dot_sq_le {n : ℕ} (a b : Fin n → ℝ) : (a ⬝ᵥ b) ^ 2 ≤ vecNormSq a * vecNormSq b := by
  simpa [dotProduct, vecNormSq, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

/-! ## Part 3 — Derivative-Free Logistic Jensen, Step Bound & Secant Projection -/

lemma log_exp_avg_ge {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) :
    Real.log (1 + Real.exp ((∑ i : ι, u i) / (Fintype.card ι : ℝ))) ≤
      (∑ i : ι, Real.log (1 + Real.exp (u i))) / (Fintype.card ι : ℝ) := by
  set μ := (∑ i : ι, u i) / (Fintype.card ι : ℝ)
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => by
    have hb := lseBregman_nonneg (![0, μ] : Fin 2 → ℝ) (![0, u i - μ] : Fin 2 → ℝ)
    unfold lseBregman lse at hb
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
      Real.exp_zero, add_sub_cancel, mul_zero, zero_add] at hb
    exact show Real.log (1 + Real.exp μ) + softmaxProb (![0, μ] : Fin 2 → ℝ) 1 * (u i - μ) ≤
      Real.log (1 + Real.exp (u i)) by linarith
  have hz : ∑ i : ι, softmaxProb (![0, μ] : Fin 2 → ℝ) 1 * (u i - μ) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [μ]; field_simp [hn.ne']; ring
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hz,
    add_zero] at hsum
  exact (le_div_iff₀ hn).mpr (by linarith)

lemma sqrt_le_pow_ceil {x γ : ℝ} (hx : 1 ≤ x) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    Real.sqrt x ≤ (1 + γ) ^ Nat.ceil (Real.log x / γ) := by
  have hexp1 : Real.exp (γ / 2) ≤ 1 + γ := by
    have h1 : 1 - γ / 2 ≤ Real.exp (-γ / 2) := by linarith [Real.add_one_le_exp (-γ / 2)]
    have hm := mul_le_mul_of_nonneg_left ((by nlinarith : (1 : ℝ) ≤ (1 + γ) * (1 - γ / 2)).trans
      (mul_le_mul_of_nonneg_left h1 (by linarith))) (Real.exp_pos (γ / 2)).le
    rw [mul_one, ← mul_assoc, mul_comm (Real.exp (γ / 2)) (1 + γ), mul_assoc, ← Real.exp_add] at hm
    simpa [show γ / 2 + -γ / 2 = 0 by ring] using hm
  have hlog : Real.log (Real.sqrt x) ≤ (Nat.ceil (Real.log x / γ) : ℝ) * (γ / 2) := by
    rw [Real.log_sqrt (by linarith)]
    linarith [div_mul_cancel₀ (Real.log x) hγ0.ne',
      mul_le_mul_of_nonneg_right (Nat.le_ceil (Real.log x / γ)) hγ0.le]
  exact (Real.exp_log (Real.sqrt_pos.mpr (by linarith))).symm.trans_le <|
    (Real.exp_le_exp.mpr hlog).trans <|
      (Real.exp_nat_mul _ _).le.trans (pow_le_pow_left₀ (Real.exp_pos _).le hexp1 _)

/-- Balanced covariance contrast `Σ_+ - Σ_- = r₀² • (U * Uᵀ)` (noise cancels identically). -/
lemma hypercube_covDiff_eq {d P M : ℕ} (hP : 1 ≤ P) (hM : 0 < M)
    (U : Matrix (Fin d) (Fin P) ℝ) {r₀ : ℝ} (x_perp : Fin M → Fin d → ℝ)
    (hmean_perp : ∀ i : Fin d, ∑ k : Fin M, x_perp k i = 0) :
    hypercubeCovDiff U r₀ x_perp = (((P : ℝ) * r₀ ^ 2) / (P : ℝ)) • (U * Uᵀ) := by
  have hPp : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set V := hypercubePocket U r₀
  ext i j
  simp only [hypercubeCovDiff, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hc1 : ∑ ε : Fin P → Bool, ∑ k : Fin M, V ε i * x_perp k j = 0 :=
    Finset.sum_eq_zero fun _ _ => by rw [← Finset.mul_sum, hmean_perp j, mul_zero]
  have hc2 : ∑ ε : Fin P → Bool, ∑ k : Fin M, x_perp k i * V ε j = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun _ _ => by rw [← Finset.mul_sum, sum_pkt_zero, mul_zero]
  have hvv : ∑ ε : Fin P → Bool, V ε i * V ε j = (2 : ℝ) ^ P * r₀ ^ 2 * (U * Uᵀ) i j := by
    rw [Matrix.mul_apply]; simpa [V, hypercubePocket, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply] using sum_sgn_dot r₀ (U i) (U j)
  have htot : ∑ ε : Fin P → Bool, ∑ k : Fin M, (V ε + x_perp k) i * (V ε + x_perp k) j =
      (M : ℝ) * ((2 : ℝ) ^ P * r₀ ^ 2 * (U * Uᵀ) i j) +
        (2 : ℝ) ^ P * ∑ k, x_perp k i * x_perp k j := by
    simp_rw [show ∀ ε k, (V ε + x_perp k) i * (V ε + x_perp k) j = V ε i * V ε j +
        V ε i * x_perp k j + x_perp k i * V ε j + x_perp k i * x_perp k j from
        fun _ _ => by simp only [Pi.add_apply]; ring, Finset.sum_add_distrib, hc1, hc2, add_zero]
    rw [show (∑ ε : Fin P → Bool, ∑ _k : Fin M, V ε i * V ε j) = (M : ℝ) * ∑ ε, V ε i * V ε j by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum],
        show (∑ _ε : Fin P → Bool, ∑ k : Fin M, x_perp k i * x_perp k j) =
          (2 : ℝ) ^ P * ∑ k, x_perp k i * x_perp k j by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_hc], hvv]
  rw [htot]; field_simp [hPp.ne', hMp.ne']; ring

/-- Universal `log 2` binary logistic-loss floor for every affine classifier on the hypercube. -/
lemma hypercube_logisticLoss_ge_log_two {d P M : ℕ} (hM : 0 < M)
    (U : Matrix (Fin d) (Fin P) ℝ) (r₀ : ℝ) (x_perp : Fin M → Fin d → ℝ)
    (hmean_perp : ∀ i : Fin d, ∑ k : Fin M, x_perp k i = 0) (w : Fin d → ℝ) (b : ℝ) :
    Real.log 2 ≤ hypercubeLogisticLoss U r₀ x_perp w b := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  set V := hypercubePocket U r₀
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcp : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hsn := sum_dot_zero x_perp hmean_perp w
  have hsp := sum_dot_zero V (sum_pkt_zero U r₀) w
  let uP : (Fin P → Bool) × Fin M → ℝ := fun ek => -(w ⬝ᵥ (V ek.1 + x_perp ek.2) + b)
  have hcp' : (Fintype.card ((Fin P → Bool) × Fin M) : ℝ) = (2 : ℝ) ^ P * M := by
    rw [Fintype.card_prod, Nat.cast_mul, card_hc, Fintype.card_fin]
  have hmP : (∑ ek, uP ek) / (Fintype.card ((Fin P → Bool) × Fin M) : ℝ) = -b := by
    rw [hcp', Fintype.sum_prod_type]
    have hs : ∑ ε : Fin P → Bool, ∑ k : Fin M, uP (ε, k) = -((2 : ℝ) ^ P * M * b) :=
      (Finset.sum_congr rfl fun ε _ => by
        have : ∑ k : Fin M, uP (ε, k) =
            (M : ℝ) * (-(w ⬝ᵥ V ε)) + -(∑ k, w ⬝ᵥ x_perp k) + -((M : ℝ) * b) := by
          simp_rw [show ∀ k, uP (ε, k) = -(w ⬝ᵥ V ε) + -(w ⬝ᵥ x_perp k) + -b from fun k => by
            dsimp [uP]; rw [dotProduct_add]; ring]
          simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        rw [this, hsn, neg_zero, add_zero]).trans (by
          simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hsp,
            mul_zero, neg_zero, zero_add, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, card_hc]; ring)
    rw [hs]; field_simp [hcp.ne', hMp.ne']
  have hmN : (∑ k : Fin M, (w ⬝ᵥ x_perp k + b)) / (Fintype.card (Fin M) : ℝ) = b := by
    simp only [Finset.sum_add_distrib, hsn, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp [hMp.ne']
  have hp := log_exp_avg_ge uP; rw [hmP, hcp', Fintype.sum_prod_type] at hp
  have hn := log_exp_avg_ge (fun k : Fin M => w ⬝ᵥ x_perp k + b); rw [hmN, Fintype.card_fin] at hn
  have h4 : (2 : ℝ) ^ 2 ≤ (1 + Real.exp (-b)) * (1 + Real.exp b) := by
    have : Real.exp (-b) * Real.exp b = 1 := by rw [← Real.exp_add]; simp
    have : Real.exp (b / 2) ^ 2 = Real.exp b := by rw [sq, ← Real.exp_add]; ring_nf
    have : Real.exp (-b / 2) ^ 2 = Real.exp (-b) := by rw [sq, ← Real.exp_add]; ring_nf
    have : Real.exp (b / 2) * Real.exp (-b / 2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    nlinarith [sq_nonneg (Real.exp (b / 2) - Real.exp (-b / 2))]
  have hpair := Real.log_le_log (by norm_num) h4
  rw [Real.log_pow, Real.log_mul (by linarith [Real.exp_pos (-b)])
    (by linarith [Real.exp_pos b]), Nat.cast_ofNat] at hpair
  unfold hypercubeLogisticLoss; linarith

/-! ## Part 4 — Bessel Orthogonality, First-Hitting Growth, SNR & Quench Cap -/

/-- Exact hypercube Bessel orthogonality (cancels `√P` in curved secant remainder bounds). -/
lemma hypercube_bessel_avg_sq_le {P : ℕ} (r₀ : ℝ) (δ : (Fin P → Bool) → ℝ) :
    vecNormSq (fun p : Fin P => (∑ ε : Fin P → Bool, δ ε * hypercubeSign r₀ ε p) / (2 : ℝ) ^ P) ≤
      r₀ ^ 2 * ((∑ ε : Fin P → Bool, (δ ε) ^ 2) / (2 : ℝ) ^ P) := by
  by_cases hr : r₀ = 0
  · subst hr; simp [hypercubeSign, vecNormSq]
  set a : Fin P → ℝ := fun p => (∑ ε, δ ε * hypercubeSign r₀ ε p) / (2 : ℝ) ^ P
  set b : Fin P → ℝ := fun p => a p / r₀ ^ 2
  have hc : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hr2 : (0 : ℝ) < r₀ ^ 2 := sq_pos_of_ne_zero hr
  have hnn : 0 ≤ ∑ ε, (δ ε - b ⬝ᵥ hypercubeSign r₀ ε) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcr : ∑ ε, δ ε * (b ⬝ᵥ hypercubeSign r₀ ε) = (2 : ℝ) ^ P / r₀ ^ 2 * vecNormSq a := by
    simp_rw [dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]; rw [vecNormSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [mul_left_comm (δ _) (b p)]; rw [← Finset.mul_sum,
      show ∑ ε, δ ε * hypercubeSign r₀ ε p = (2 : ℝ) ^ P * a p by dsimp [a]; field_simp [hc.ne']]
    dsimp [b]; field_simp [hr2.ne']
  have hsq : ∑ ε, (b ⬝ᵥ hypercubeSign r₀ ε) ^ 2 = (2 : ℝ) ^ P / r₀ ^ 2 * vecNormSq a := by
    simp_rw [sq]; rw [sum_sgn_dot, ← vns_dot, show vecNormSq b = vecNormSq a / r₀ ^ 4 by
      unfold vecNormSq; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by dsimp [b]; ring]
    field_simp [hr2.ne']
  simp_rw [show ∀ ε, (δ ε - b ⬝ᵥ hypercubeSign r₀ ε) ^ 2 = (δ ε) ^ 2 -
    2 * (δ ε * (b ⬝ᵥ hypercubeSign r₀ ε)) + (b ⬝ᵥ hypercubeSign r₀ ε) ^ 2 from fun _ => by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcr, hsq] at hnn
  have hm := mul_le_mul_of_nonneg_left hnn (div_nonneg hr2.le hc.le)
  rw [mul_zero] at hm; field_simp [hc.ne', hr2.ne'] at hm ⊢; linarith

lemma vecNorm_add_le {n : ℕ} (a b : Fin n → ℝ) : vecNorm (a + b) ≤ vecNorm a + vecNorm b := by
  have ha : 0 ≤ vecNormSq a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ vecNormSq b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd : a ⬝ᵥ b ≤ vecNorm a * vecNorm b := by
    have h1 := dot_sq_le a b; rw [← Real.sq_sqrt ha, ← Real.sq_sqrt hb, ← mul_pow] at h1
    exact le_of_abs_le ((sq_le_sq.mp h1).trans_eq (abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
  refine (Real.sqrt_le_sqrt (by unfold vecNorm; rw [vns_dot, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm b a, ← vns_dot, ← vns_dot]; unfold vecNorm at hd; nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb])).trans_eq
    (Real.sqrt_sq (by unfold vecNorm; positivity))

lemma vecNorm_smul_add_bounds {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (v e : Fin n → ℝ) :
    s * vecNorm v - vecNorm e ≤ vecNorm (s • v + e) ∧
      vecNorm (s • v + e) ≤ s * vecNorm v + vecNorm e := by
  have hns : vecNorm (s • v) = s * vecNorm v := by
    unfold vecNorm; rw [nsq_smul, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]
  have hne : vecNorm (-e) = vecNorm e := by
    unfold vecNorm; congr 1; exact Finset.sum_congr rfl fun _ _ => neg_sq _
  have h1 := vecNorm_add_le (s • v + e) (-e)
  rw [show (s • v + e) + -e = s • v by ext i; simp, hns, hne] at h1
  exact ⟨by linarith, (vecNorm_add_le (s • v) e).trans_eq (by rw [hns])⟩

lemma hypercube_dot_le_rad {d P : ℕ} (U : Matrix (Fin d) (Fin P) ℝ) {r₀ r_win : ℝ}
    (w : Fin d → ℝ) (hw : vecNorm (Uᵀ *ᵥ w) * Real.sqrt ((P : ℝ) * r₀ ^ 2) ≤ r_win)
    (ε : Fin P → Bool) : |w ⬝ᵥ hypercubePocket U r₀ ε| ≤ r_win := by
  have h1 : vecNormSq (Uᵀ *ᵥ w) * vecNormSq (hypercubeSign r₀ ε) =
      (vecNorm (Uᵀ *ᵥ w) * Real.sqrt ((P : ℝ) * r₀ ^ 2)) ^ 2 := by
    rw [show vecNormSq (hypercubeSign r₀ ε) = (P : ℝ) * r₀ ^ 2 by simp [vecNormSq, sgn_sq],
      mul_pow, vecNorm, Real.sq_sqrt (show 0 ≤ vecNormSq (Uᵀ *ᵥ w) from Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (by positivity)]
  rw [dot_pkt, ← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt ((dot_sq_le _ _).trans_eq h1)).trans
    ((Real.sqrt_sq (by unfold vecNorm; positivity)).le.trans hw)

/-- Projection of a secant step splits into linear gain plus a Bessel-bounded remainder (no `√P`). -/
lemma hypercube_proj_lin_plus_err {d P : ℕ} (U : Matrix (Fin d) (Fin P) ℝ) (hU : Uᵀ * U = 1)
    {r₀ c₂ θ η w₂ g₀ : ℝ} (hθ : 0 ≤ θ) (w : Fin d → ℝ) (g δ : (Fin P → Bool) → ℝ)
    (hdec : ∀ ε, g ε = g₀ + c₂ * (w ⬝ᵥ hypercubePocket U r₀ ε) + δ ε)
    (hδ : ∀ ε, |δ ε| ≤ θ * |w ⬝ᵥ hypercubePocket U r₀ ε|) :
    ∃ err : Fin P → ℝ,
      Uᵀ *ᵥ (fun i => w i + (1 / 4) * η * w₂ * ((∑ ε, g ε * hypercubePocket U r₀ ε i) / (2 : ℝ) ^ P)) =
        (1 + (1 / 4) * η * w₂ * c₂ * r₀ ^ 2) • (Uᵀ *ᵥ w) + err ∧
      vecNorm err ≤ (1 / 4) * |η| * |w₂| * θ * r₀ ^ 2 * vecNorm (Uᵀ *ᵥ w) := by
  have hc0 : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  let s : ℝ := (1 / 4) * η * w₂
  let err : Fin P → ℝ := s • (fun p => (∑ ε, δ ε * hypercubeSign r₀ ε p) / (2 : ℝ) ^ P)
  refine ⟨err, ?_, ?_⟩
  · ext p; change ∑ i, Uᵀ p i * (w i + s * ((∑ ε, g ε * hypercubePocket U r₀ ε i) / _)) = _
    simp only [Matrix.transpose_apply, mul_add, Finset.sum_add_distrib, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, err]
    have hsw : ∑ i, U i p * ∑ ε, g ε * hypercubePocket U r₀ ε i = ∑ ε, g ε * hypercubeSign r₀ ε p := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ε _ => ?_
      have ht := congrFun (t_mul_pkt U hU r₀ ε) p
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at ht
      rw [← ht, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hs : ∑ ε, ((Uᵀ *ᵥ w) ⬝ᵥ hypercubeSign r₀ ε) * hypercubeSign r₀ ε p =
        (2 : ℝ) ^ P * r₀ ^ 2 * (Uᵀ *ᵥ w) p := by
      simpa [dotProduct, Pi.single_apply, Finset.sum_ite_eq'] using
        sum_sgn_dot r₀ (Uᵀ *ᵥ w) (Pi.single p 1)
    have hsum : ∑ ε, g ε * hypercubeSign r₀ ε p =
        c₂ * ((2 : ℝ) ^ P * r₀ ^ 2 * (Uᵀ *ᵥ w) p) + ∑ ε, δ ε * hypercubeSign r₀ ε p := by
      simp_rw [show ∀ ε, g ε * hypercubeSign r₀ ε p = g₀ * hypercubeSign r₀ ε p +
        c₂ * (((Uᵀ *ᵥ w) ⬝ᵥ hypercubeSign r₀ ε) * hypercubeSign r₀ ε p) +
        δ ε * hypercubeSign r₀ ε p from fun ε => by rw [hdec ε, dot_pkt]; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, sum_sgn_zero, mul_zero, zero_add, hs]
    rw [show ∑ i, U i p * (s * ((∑ ε, g ε * hypercubePocket U r₀ ε i) / (2 : ℝ) ^ P)) =
      s * ((∑ i, U i p * ∑ ε, g ε * hypercubePocket U r₀ ε i) / (2 : ℝ) ^ P) by
        rw [Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      hsw, hsum]; dsimp [s]; field_simp [hc0.ne']
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; ring
  · have havg : (∑ ε, (w ⬝ᵥ hypercubePocket U r₀ ε) ^ 2) / (2 : ℝ) ^ P =
        r₀ ^ 2 * vecNormSq (Uᵀ *ᵥ w) := by
      simp_rw [dot_pkt, sq]; rw [sum_sgn_dot, ← vns_dot]; field_simp [hc0.ne']
    have hs : ∑ ε : Fin P → Bool, (δ ε) ^ 2 ≤ ∑ ε : Fin P → Bool, θ ^ 2 * (w ⬝ᵥ hypercubePocket U r₀ ε) ^ 2 :=
      Finset.sum_le_sum fun ε _ => by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hδ ε) 2
        rw [sq_abs, mul_pow, sq_abs] at h1; exact h1
    have hδsq : (∑ ε, (δ ε) ^ 2) / (2 : ℝ) ^ P ≤ θ ^ 2 * r₀ ^ 2 * vecNormSq (Uᵀ *ᵥ w) := by
      have hd := div_le_div_of_nonneg_right hs hc0.le
      rw [← Finset.mul_sum, mul_div_assoc, havg] at hd; linarith
    have hns : vecNormSq err ≤ ((1 / 4) * |η| * |w₂| * θ * r₀ ^ 2) ^ 2 * vecNormSq (Uᵀ *ᵥ w) := by
      dsimp [err]; rw [nsq_smul]
      exact (mul_le_mul_of_nonneg_left ((hypercube_bessel_avg_sq_le r₀ δ).trans
        (mul_le_mul_of_nonneg_left hδsq (sq_nonneg r₀))) (sq_nonneg s)).trans_eq (by
          dsimp [s]; simp_rw [mul_pow, sq_abs]; ring)
    exact (Real.sqrt_le_sqrt (hns.trans_eq (by
      rw [mul_pow _ (vecNorm (Uᵀ *ᵥ w)), vecNorm, Real.sq_sqrt (show 0 ≤ vecNormSq (Uᵀ *ᵥ w) from Finset.sum_nonneg fun _ _ => sq_nonneg _)]))).trans_eq
      (Real.sqrt_sq (by unfold vecNorm; positivity))

/-- Pure scalar first-hitting time lemma for two-sided curved geometric amplification/contraction. -/
lemma hypercube_first_hitting_time {d P : ℕ} (hP : 1 ≤ P) (hPd : P ≤ d)
    {γ σ₁ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 3) (hσ₁ : 0 < σ₁) (fPos fNeg : ℕ → ℝ)
    (hfP0 : fPos 0 = σ₁ * Real.sqrt ((P : ℝ) / (d : ℝ)))
    (hfN0 : fNeg 0 = σ₁ * Real.sqrt ((P : ℝ) / (d : ℝ)))
    (hfN_nn : ∀ t, 0 ≤ fNeg t)
    (hstepP : ∀ t, fPos t ≤ 2 * σ₁ →
      (1 + γ / 2) * fPos t ≤ fPos (t + 1) ∧ fPos (t + 1) ≤ (1 + 3 * γ / 2) * fPos t)
    (hstepN : ∀ t, fNeg t ≤ 2 * σ₁ →
      (1 - 3 * γ / 2) * fNeg t ≤ fNeg (t + 1) ∧ fNeg (t + 1) ≤ (1 - γ / 2) * fNeg t) :
    ∃ T_amp : ℕ, 1 ≤ T_amp ∧ (T_amp : ℝ) ≤ 2 * Real.log ((d : ℝ) / (P : ℝ)) / γ + 1 ∧
      (∀ t < T_amp, fPos t ≤ σ₁) ∧ (σ₁ ≤ fPos T_amp ∧ fPos T_amp ≤ 2 * σ₁) ∧
      (∀ t ≤ T_amp, (1 + γ / 2) ^ t * fPos 0 ≤ fPos t ∧ fPos t ≤ (1 + 3 * γ / 2) ^ t * fPos 0 ∧
        (1 - 3 * γ / 2) ^ t * fNeg 0 ≤ fNeg t ∧ fNeg t ≤ (1 - γ / 2) ^ t * fNeg 0) ∧
      0 < fNeg T_amp ∧ fNeg T_amp < fNeg 0 := by
  classical
  have hPp : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdp1 : (1 : ℝ) ≤ (d : ℝ) / P := (one_le_div hPp).mpr (Nat.cast_le.mpr hPd)
  have hprod : Real.sqrt ((d : ℝ) / P) * Real.sqrt ((P : ℝ) / d) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show (d : ℝ) / P * ((P : ℝ) / d) = 1 by field_simp [hPp.ne', hdp.ne'], Real.sqrt_one]
  have hfP0_le : fPos 0 ≤ σ₁ := hfP0 ▸ mul_le_of_le_one_right hσ₁.le (Real.sqrt_le_one.mpr ((div_le_one hdp).mpr (Nat.cast_le.mpr hPd)))
  have hfP0_pos : 0 < fPos 0 := by rw [hfP0]; positivity
  set T_max := max 1 (Nat.ceil (Real.log ((d : ℝ) / P) / (γ / 2)))
  have hreach : (∀ t, 1 ≤ t → t ≤ T_max → fPos t < σ₁) → False := fun hcap => by
    have hlo : ∀ t ≤ T_max, (1 + γ / 2) ^ t * fPos 0 ≤ fPos t := fun t => by
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht; have hft : fPos t ≤ σ₁ := if h0 : t = 0 then h0 ▸ hfP0_le else (hcap t (Nat.one_le_iff_ne_zero.mpr h0) (by omega)).le
        rw [pow_succ', mul_assoc]; exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans (hstepP t (by linarith)).1
    have hpow := (sqrt_le_pow_ceil (γ := γ / 2) hdp1 (by linarith) (by linarith)).trans (pow_le_pow_right₀ (by linarith) (le_max_right 1 _))
    linarith [hcap T_max (le_max_left _ _) le_rfl, (show σ₁ = Real.sqrt ((d : ℝ) / P) * fPos 0 by
      rw [hfP0]; linear_combination -σ₁ * hprod).trans_le
      ((mul_le_mul_of_nonneg_right hpow hfP0_pos.le).trans (hlo T_max le_rfl))]
  have hex : ∃ t : ℕ, 1 ≤ t ∧ σ₁ ≤ fPos t := by by_contra hno; push Not at hno; exact hreach fun t ht _ => hno t ht
  let T_amp := Nat.find hex; have ⟨hT1, hTge⟩ := Nat.find_spec hex
  have hle_max : T_amp ≤ T_max := by
    by_contra hgt; push Not at hgt
    exact hreach fun t ht _ => by have hm := Nat.find_min hex (by omega : t < T_amp); push Not at hm; exact hm ht
  have hTu : (T_amp : ℝ) ≤ 2 * Real.log ((d : ℝ) / P) / γ + 1 := (Nat.cast_le.mpr hle_max).trans <| by
    have hln : 0 ≤ Real.log ((d : ℝ) / P) / (γ / 2) := div_nonneg (Real.log_nonneg hdp1) (by linarith)
    rw [show (T_max : ℝ) = max 1 (Nat.ceil (Real.log ((d : ℝ) / P) / (γ / 2)) : ℝ) by simp [T_max]]
    exact max_le (by linarith [show 2 * Real.log ((d : ℝ) / P) / γ = Real.log ((d : ℝ) / P) / (γ / 2) by ring])
      (by linarith [Nat.ceil_lt_add_one hln, show 2 * Real.log ((d : ℝ) / P) / γ = Real.log ((d : ℝ) / P) / (γ / 2) by ring])
  have hlt_le : ∀ t < T_amp, fPos t ≤ σ₁ := fun t ht => if h0 : t = 0 then h0 ▸ hfP0_le else
    (by have hm := Nat.find_min hex ht; push Not at hm; exact (hm (Nat.one_le_iff_ne_zero.mpr h0)).le)
  have hThi : fPos T_amp ≤ 2 * σ₁ := by
    have hst := (hstepP (T_amp - 1) (by linarith [hlt_le (T_amp - 1) (by omega)])).2
    rw [show T_amp - 1 + 1 = T_amp by omega] at hst; nlinarith [hlt_le (T_amp - 1) (by omega)]
  have htraj : ∀ t ≤ T_amp, (1 + γ / 2) ^ t * fPos 0 ≤ fPos t ∧ fPos t ≤ (1 + 3 * γ / 2) ^ t * fPos 0 ∧
      (1 - 3 * γ / 2) ^ t * fNeg 0 ≤ fNeg t ∧ fNeg t ≤ (1 - γ / 2) ^ t * fNeg 0 := fun t => by
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht; obtain ⟨ihpl, ihpu, ihnl, ihnu⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨hsp1, hsp2⟩ := hstepP t (by linarith [hlt_le t (by omega)])
      obtain ⟨hsn1, hsn2⟩ := hstepN t (by
        have h1 : fNeg t ≤ σ₁ := ihnu.trans <| (mul_le_of_le_one_left (hfN_nn 0)
          (pow_le_one₀ (by linarith) (by linarith))).trans (by rw [hfN0, ← hfP0]; exact hfP0_le)
        linarith)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [pow_succ', mul_assoc]
      · exact (mul_le_mul_of_nonneg_left ihpl (by linarith)).trans hsp1
      · exact hsp2.trans (mul_le_mul_of_nonneg_left ihpu (by linarith))
      · exact (mul_le_mul_of_nonneg_left ihnl (by linarith)).trans hsn1
      · exact hsn2.trans (mul_le_mul_of_nonneg_left ihnu (by linarith))
  obtain ⟨_, _, hnlT, hnuT⟩ := htraj T_amp le_rfl
  have hfN0_pos : 0 < fNeg 0 := by rw [hfN0, ← hfP0]; exact hfP0_pos
  exact ⟨T_amp, hT1, hTu, hlt_le, ⟨hTge, hThi⟩, htraj,
    lt_of_lt_of_le (mul_pos (pow_pos (by linarith) T_amp) hfN0_pos) hnlT,
    hnuT.trans_lt (mul_lt_of_lt_one_left hfN0_pos (pow_lt_one₀ (by linarith) (by linarith) (by omega)))⟩

/-- Reusable `(d, 2^P)`-free SNR-dominance proposition for the hypercube ensemble. -/
abbrev HypercubeSNRDominance {d P : ℕ} (U : Matrix (Fin d) (Fin P) ℝ) (w₀ : Fin d → ℝ)
    (c_out c₂ σ₁ r₀ : ℝ) : Prop :=
  let R_U_sq : ℝ := (P : ℝ) * r₀ ^ 2
  let g_sig : Fin P → ℝ := ((1 / 4) * c_out * c₂ * (R_U_sq / (P : ℝ))) • (Uᵀ *ᵥ w₀)
  ∀ (N : ℕ) (ρ C_var : ℝ), 1 ≤ N → 0 ≤ ρ → 0 < C_var →
    4 * C_var * (P : ℝ) * (1 + ρ ^ 2 / R_U_sq) ≤ (N : ℝ) →
    ∀ (V_samp x_samp : Fin N → Fin d → ℝ) (g_noise_U : Fin P → ℝ),
      (∀ i, vecNormSq (Uᵀ *ᵥ V_samp i) ≤ R_U_sq) → (∀ i, vecNormSq (x_samp i) ≤ ρ ^ 2) →
      vecNormSq g_noise_U ≤ C_var * ((1 / 4) * c_out * c₂) ^ 2 *
        (σ₁ ^ 2 * R_U_sq * (R_U_sq + ρ ^ 2)) / ((N : ℝ) * (d : ℝ)) →
      ((1 / 4) * c_out * c₂) ^ 2 * (σ₁ ^ 2 / (d : ℝ)) *
          ((∑ i, (R_U_sq + vecNormSq (x_samp i)) * vecNormSq (Uᵀ *ᵥ V_samp i)) / (N : ℝ) ^ 2) ≤
        ((1 / 4) * c_out * c₂) ^ 2 * (σ₁ ^ 2 * R_U_sq * (R_U_sq + ρ ^ 2)) / ((N : ℝ) * (d : ℝ)) ∧
      vecNormSq g_noise_U ≤ (1 / 4) * vecNormSq g_sig ∧
      (1 / 2) * vecNormSq g_sig ≤ (g_sig + g_noise_U) ⬝ᵥ g_sig ∧
      (1 / 4) * vecNormSq g_sig ≤ vecNormSq (g_sig + g_noise_U)

/-- Dimension-independent `(d, 2^P)`-free sample-complexity SNR dominance on the hypercube. -/
lemma hypercube_snr_dominance {d P : ℕ} (hP : 1 ≤ P) (hPd : P ≤ d)
    {c_out c₂ σ₁ r₀ : ℝ} (hc₂ : 0 < c₂) (hcout : 0 < c_out) (hσ₁ : 0 < σ₁) (hr₀ : 0 < r₀)
    (U : Matrix (Fin d) (Fin P) ℝ) (w₀ : Fin d → ℝ)
    (hw₀_norm : vecNormSq (Uᵀ *ᵥ w₀) = σ₁ ^ 2 * (P : ℝ) / (d : ℝ)) :
    HypercubeSNRDominance U w₀ c_out c₂ σ₁ r₀ := by
  unfold HypercubeSNRDominance; intro R_U_sq g_sig N ρ C_var hN hρ hCvar hNt V_samp x_samp g_noise_U hV hx hg
  have hPp : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hRUp : 0 < R_U_sq := mul_pos hPp (sq_pos_of_pos hr₀); set κ := (1 / 4) * c_out * c₂
  have hgs : vecNormSq g_sig = κ ^ 2 * (σ₁ ^ 2 * R_U_sq ^ 2) / ((P : ℝ) * d) := by
    dsimp [g_sig, κ]; rw [nsq_smul, hw₀_norm]; field_simp [hPp.ne', hdp.ne']
  have hs := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul
    (by linarith [hx i] : R_U_sq + vecNormSq (x_samp i) ≤ R_U_sq + ρ ^ 2) (hV i)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
    (by simp : ∑ _i : Fin N, (R_U_sq + ρ ^ 2) * R_U_sq = (N : ℝ) * ((R_U_sq + ρ ^ 2) * R_U_sq))
  have hNt' : 4 * C_var * (P : ℝ) * (R_U_sq + ρ ^ 2) ≤ (N : ℝ) * R_U_sq := by
    linarith [mul_le_mul_of_nonneg_right hNt hRUp.le,
      show 4 * C_var * (P : ℝ) * (1 + ρ ^ 2 / R_U_sq) * R_U_sq = 4 * C_var * (P : ℝ) * (R_U_sq + ρ ^ 2) by field_simp [hRUp.ne']]
  have hnle : vecNormSq g_noise_U ≤ (1 / 4) * vecNormSq g_sig := hg.trans <| by
    rw [hgs, show (1 / 4) * (κ ^ 2 * (σ₁ ^ 2 * R_U_sq ^ 2) / ((P : ℝ) * d)) = κ ^ 2 * (σ₁ ^ 2 * R_U_sq ^ 2) / (4 * (P : ℝ) * d) by ring,
      div_le_div_iff₀ (mul_pos hNp hdp) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hNt' (by positivity : 0 ≤ κ ^ 2 * σ₁ ^ 2 * R_U_sq * d)]
  have hrv := rev_triangle_sq_sum g_sig (-g_noise_U) (θ := 1 / 2) (by norm_num) (by norm_num)
    (by change vecNormSq (-g_noise_U) ≤ (1 / 2) ^ 2 * vecNormSq g_sig
        rw [show vecNormSq (-g_noise_U) = vecNormSq g_noise_U from Finset.sum_congr rfl fun _ _ => neg_sq _]; linarith)
  rw [show ∑ i, (g_sig i - (-g_noise_U) i) ^ 2 = vecNormSq (g_sig + g_noise_U) from
    Finset.sum_congr rfl fun _ _ => by simp only [Pi.neg_apply, Pi.add_apply, sub_neg_eq_add]] at hrv
  have hgn : 0 ≤ vecNormSq g_sig := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨(by gcongr : _ ≤ κ ^ 2 * (σ₁ ^ 2 / d) * (((N : ℝ) * ((R_U_sq + ρ ^ 2) * R_U_sq)) / (N : ℝ) ^ 2)).trans_eq
      (by field_simp [hNp.ne', hdp.ne']), hnle,
    by rw [add_dotProduct, ← vns_dot]; linarith [neg_le_of_abs_le ((sq_le_sq.mp ((dot_sq_le g_noise_U g_sig).trans
      ((mul_le_mul_of_nonneg_right hnle hgn).trans_eq (show (1 / 4) * vecNormSq g_sig * vecNormSq g_sig = ((1 / 2) * vecNormSq g_sig) ^ 2 by ring)))).trans_eq (abs_of_nonneg (by positivity)))],
    by norm_num at hrv; exact hrv⟩

/-- Exponential coarse-class self-quenching cap guaranteeing `(3 / 4) * q_F ≤ q_F - B_back * q_C`. -/
lemma coarse_quench_cap {C : ℕ} (hC : 1 ≤ C) {q_C q_F B_back γ_C : ℝ}
    (hqF : 0 < q_F) (hB : 0 ≤ B_back) (hqC_bd : q_C ≤ ((C : ℝ) - 1) * Real.exp (-γ_C))
    (hγC : Real.log (4 * ((C : ℝ) - 1) * max 1 B_back / q_F) ≤ γ_C) :
    ((C : ℝ) - 1) * Real.exp (-γ_C) ≤ q_F / 4 ∧ B_back * q_C ≤ q_F / 4 ∧
      (3 / 4 : ℝ) * q_F ≤ q_F - B_back * q_C := by
  have hq : ((C : ℝ) - 1) * Real.exp (-γ_C) ≤ q_F / 4 ∧ B_back * q_C ≤ q_F / 4 := by
    rcases eq_or_lt_of_le hC with rfl | hC2
    · norm_num; exact ⟨by linarith, by linarith [mul_nonpos_of_nonneg_of_nonpos hB (by simpa using hqC_bd)]⟩
    · have hCm1 : (0 : ℝ) < (C : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ C by exact_mod_cast hC2]
      set M := max 1 B_back; have hMp : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 B_back)
      have h1 := Real.exp_le_exp.mpr (by linarith : -γ_C ≤ -Real.log (4 * ((C : ℝ) - 1) * M / q_F))
      conv_rhs at h1 => rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      have hce : ((C : ℝ) - 1) * Real.exp (-γ_C) ≤ q_F / (4 * M) :=
        (mul_le_mul_of_nonneg_left h1 hCm1.le).trans_eq (by field_simp [hCm1.ne', hMp.ne'])
      exact ⟨hce.trans (div_le_div_of_nonneg_left hqF.le (by norm_num) (by linarith [show (1 : ℝ) ≤ M from le_max_left 1 B_back])),
        ((mul_le_mul_of_nonneg_left hqC_bd hB).trans (mul_le_mul_of_nonneg_left hce hB)).trans
          ((mul_le_mul_of_nonneg_right (show B_back ≤ M from le_max_right 1 B_back) (by positivity)).trans_eq (by field_simp [hMp.ne']))⟩
  exact ⟨hq.1, hq.2, by linarith [hq.2]⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.MultimodalHypercubeCore
