module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.HarmonicLaplacian.Wavelets.ReluHaarWavelets
public import Paper.Library.HarmonicLaplacian.DataAndPackets.HighDimPacketDefs
public import Paper.Library.HarmonicLaplacian.DataAndPackets.PyramidOverlapIntegrals
public import Paper.Chapters.Ch07_MotherWavelets.ReluWaveletsDirichletH1
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch07_MotherWavelets.HighDimPacketReachability

Chapter 9 proofs of Depth-2 ReLU `L¹`-Pyramid Wavelet Packet (`depth2_relu_l1_pyramid_wavelet_packet`), Additive Ridge Parseval & Parity Obstruction (`additive_ridge_parseval_and_parity_obstruction`), Pyramid Finite Interpolation & Overlap Boundary (`pyramid_finite_interpolation_and_overlap_boundary`), and Depth-2 Threshold Dynamic Reachability (`depth2_threshold_dynamic_reachability_and_converses`).
-/

namespace Paper.Chapters.Ch07_MotherWavelets.HighDimPacketReachability

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.HarmonicLaplacian.Wavelets.ReluHaarWavelets
open Paper.Library.HarmonicLaplacian.DataAndPackets.HighDimPacketDefs
open Paper.Library.HarmonicLaplacian.DataAndPackets.PyramidOverlapIntegrals
open Paper.Chapters.Ch07_MotherWavelets.ReluWaveletsDirichletH1
open scoped BigOperators InnerProductSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 2.8 (Exact Depth-2 `ReLU` `m`-Dimensional `ℓ¹`-Pyramid Mother Wavelet Packet)**:
For any dimension `m ≥ 1`, scale `δ > 0`, threshold `0 < τ < δ`, and coordinates `u : Fin m → ℝ`:
1. **Exact Closed-Form `ℓ¹`-Pyramid Identity**:
   `depth2ReluPyramid δ τ u = max ((δ - τ) - ∑ j, |u j|) 0` identically for every `u : Fin m → ℝ`.
2. **Strict Compact Cross-Polytope Support**:
   - `∑ j, |u j| ≥ δ - τ → depth2ReluPyramid δ τ u = 0`,
   - `depth2ReluPyramid δ τ 0 = δ - τ`,
   - `∑ j, |u j| < δ - τ → 0 < depth2ReluPyramid δ τ u`. -/
theorem depth2_relu_l1_pyramid_wavelet_packet
    {m : ℕ} (hm : 1 ≤ m) {δ τ : ℝ} (hδ : 0 < δ) (hτ0 : 0 < τ) (hτδ : τ < δ) :
    (∀ u : Fin m → ℝ,
      depth2ReluPyramid δ τ u = max ((δ - τ) - ∑ j : Fin m, |u j|) 0) ∧
    (∀ u : Fin m → ℝ, δ - τ ≤ ∑ j : Fin m, |u j| → depth2ReluPyramid δ τ u = 0) ∧
    depth2ReluPyramid δ τ (fun _ : Fin m => (0 : ℝ)) = δ - τ ∧
    (∀ u : Fin m → ℝ, ∑ j : Fin m, |u j| < δ - τ → 0 < depth2ReluPyramid δ τ u) := by
  have hhat := (relu_kink_haar_and_hat_wavelets hδ).2.1
  have hhat_le : ∀ z : ℝ, reluHatWavelet δ z ≤ δ := by
    intro z
    rw [hhat z]
    exact max_le (by linarith [abs_nonneg z]) hδ.le
  have hid : ∀ u : Fin m → ℝ,
      depth2ReluPyramid δ τ u = max ((δ - τ) - ∑ j : Fin m, |u j|) 0 := by
    intro u
    unfold depth2ReluPyramid relu
    by_cases hall : ∀ j : Fin m, |u j| ≤ δ
    · have hsum : ∑ j : Fin m, reluHatWavelet δ (u j) = (m : ℝ) * δ - ∑ j : Fin m, |u j| := by
        have hterm : ∀ j : Fin m, reluHatWavelet δ (u j) = δ - |u j| := fun j => by
          rw [hhat (u j), max_eq_left (by linarith [hall j])]
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hsum]
      congr 1
      ring
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hj₀_zero : reluHatWavelet δ (u j₀) = 0 :=
        (relu_kink_haar_and_hat_wavelets hδ).2.2.1 (u j₀) hj₀.le
      have hsum_le : ∑ j : Fin m, reluHatWavelet δ (u j) ≤ ((m : ℝ) - 1) * δ := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin m => reluHatWavelet δ (u j))
          (Finset.mem_univ j₀)
        rw [hj₀_zero, zero_add] at hsplit
        rw [← hsplit]
        calc
          ∑ j ∈ Finset.univ.erase j₀, reluHatWavelet δ (u j)
            ≤ ∑ _j ∈ Finset.univ.erase j₀, δ :=
              Finset.sum_le_sum fun j _ => hhat_le (u j)
          _ = (((Finset.univ.erase j₀).card : ℕ) : ℝ) * δ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((m : ℝ) - 1) * δ := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
                Fintype.card_fin, Nat.cast_sub hm, Nat.cast_one]
      have hnorm_ge : δ < ∑ j : Fin m, |u j| := by
        have hsingle : |u j₀| ≤ ∑ j : Fin m, |u j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (u j)) (Finset.mem_univ j₀)
        linarith
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  refine ⟨hid, ?_, ?_, ?_⟩
  · intro u hu
    rw [hid u, max_eq_right (by linarith)]
  · rw [hid (fun _ => 0)]
    simp only [abs_zero, Finset.sum_const_zero, sub_zero]
    exact max_eq_left (by linarith)
  · intro u hu
    rw [hid u, max_eq_left (by linarith)]
    linarith

/-! ## Section 9: RMSNorm Tangential Projection & Softmax Attention Internal Ratchet (Theorem 2.9) -/

/-- **Theorem 7.3 (Additive Orthogonal-Ridge `H¹` Parseval & Discrete `d`-D Parity Obstruction)**:
1. **(a) Pointwise & empirical orthogonal-ridge `H¹` Parseval (`ReLU` and `tanh`)**:
   `‖∑ a, s a • w a‖² = ∑ a, (s a)²` for `Pi.single a 1` and orthonormal `w`, and
   `dirichletInner p x g g = ∑ a, ∑ i, p i * (s a (x i))²` for arbitrary finite weights `p`.
2. **(b) Exact discrete `d`-D parity obstruction (`d ≥ 2`)**:
   For any `F x = C0 + ∑ a, f a (x a)` on `Fin d → Bool`, `∑ x, boolParity x * F x = 0` and
   `((2 : ℝ) ^ d)⁻¹ * ∑ x, (boolParity x - F x)² = 1 + ((2 : ℝ) ^ d)⁻¹ * ∑ x, (F x)² ≥ 1`. -/
theorem additive_ridge_parseval_and_parity_obstruction :
    (∀ {d : ℕ} (s : Fin d → ℝ),
      euclidNormSq (∑ a : Fin d, s a • Pi.single a (1 : ℝ)) = ∑ a : Fin d, (s a) ^ 2) ∧
    (∀ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {d N : ℕ}
      (p : Fin N → ℝ) (x : Fin N → X) (w : Fin d → X)
      (_horth : ∀ a b : Fin d, inner ℝ (w a) (w b) = if a = b then 1 else 0)
      (s : Fin d → X → ℝ),
      (∀ y : X, ‖∑ a : Fin d, s a y • w a‖ ^ 2 = ∑ a : Fin d, (s a y) ^ 2) ∧
      dirichletInner p x (fun y => ∑ a : Fin d, s a y • w a)
        (fun y => ∑ a : Fin d, s a y • w a) = ∑ a : Fin d, ∑ i : Fin N, p i * (s a (x i)) ^ 2) ∧
    (∀ {d : ℕ}, 2 ≤ d → ∀ (C0 : ℝ) (f : Fin d → Bool → ℝ),
      let F : (Fin d → Bool) → ℝ := fun x => C0 + ∑ a : Fin d, f a (x a)
      ∑ x : Fin d → Bool, boolParity x * F x = 0 ∧
      ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (boolParity x - F x) ^ 2 =
        1 + ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (F x) ^ 2 ∧
      1 ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (boolParity x - F x) ^ 2) := by
  refine ⟨fun {d} s => ?_, ?_, ?_⟩
  · have hc : ∀ k : Fin d, (∑ a : Fin d, s a • Pi.single a (1 : ℝ)) k = s k := fun k => by
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    unfold euclidNormSq; exact Finset.sum_congr rfl fun k _ => by rw [hc k]
  · intro X _ _ d N p x w horth s
    refine ⟨fun y => normSq_orthonormal_sum horth (fun a => s a y), ?_⟩
    unfold dirichletInner
    have hterm : ∀ i : Fin N, p i * inner ℝ (∑ a : Fin d, s a (x i) • w a)
        (∑ a : Fin d, s a (x i) • w a) = ∑ a : Fin d, p i * (s a (x i)) ^ 2 := fun i => by
      rw [real_inner_self_eq_norm_sq, normSq_orthonormal_sum horth, Finset.mul_sum]
    simp_rw [hterm]; exact Finset.sum_comm
  · intro d hd C0 f F
    have hsum_one : ∑ _x : Fin d → Bool, (1 : ℝ) = (2 : ℝ) ^ d := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have hexp : ∑ x : Fin d → Bool, (boolParity x - F x) ^ 2 =
        (2 : ℝ) ^ d - 2 * ∑ x : Fin d → Bool, boolParity x * F x + ∑ x : Fin d → Bool, (F x) ^ 2 := by
      simp_rw [(show ∀ x : Fin d → Bool, (boolParity x - F x) ^ 2 = 1 - 2 * (boolParity x * F x) + (F x) ^ 2 from
        fun x => by have := boolParity_sq x; nlinarith), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_one]
    have hid : ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (boolParity x - F x) ^ 2 =
        1 + ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, (F x) ^ 2 := by
      rw [hexp, sum_boolParity_mul_additive hd C0 f, mul_zero, sub_zero, mul_add, inv_mul_cancel₀ (pow_ne_zero d (by norm_num))]
    exact ⟨sum_boolParity_mul_additive hd C0 f, hid,
      by
        have hsq : 0 ≤ ∑ x : Fin d → Bool, (F x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg (F x)
        linarith [mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d)) hsq]⟩

/-! ## Section 2: Depth-2 `ℓ¹`-Pyramid Interpolation & `H¹` Overlap Boundary (Theorem 7.4) -/

/-- **Theorem 7.4 (Depth-2 `ℓ¹`-Pyramid Finite-Set Interpolation & `H¹` Overlap Boundary)**:
1. **(a) Peak & support isolation**: `l1Pyramid c ρ c = 1`, `ρ ≤ ∑ j, |x j - c j| → l1Pyramid c ρ x = 0`,
   and `ρ⁻¹ * depth2ReluPyramid δ₁ (δ₁ - ρ) (fun j => x j - c j) = l1Pyramid c ρ x`.
2. **(b) Exact finite-set interpolation & `d`-D XOR witness**: Under `2 * ρ ≤ ∑ k, |c i k - c j k|`
   (`i ≠ j`), `∑ i, r i * l1Pyramid (c i) ρ (c j) = r j`; on `{0, 1}^d` at `ρ = 1/2`,
   `∑ u : Fin d → Bool, r u * l1Pyramid (boolCorner u) (1 / 2) (boolCorner v) = r v`.
3. **(c) `H¹` orthogonality breakdown witness**: Coordinate `HasDerivAt` formula `l1PyramidGrad`,
   concentric dot product `d / (ρ₀ * ρ₁) > 0` (2D integral `4 * ρ₁ / ρ₀`), and 2D half-shift `1 > 0`. -/
theorem pyramid_finite_interpolation_and_overlap_boundary :
    (∀ {d : ℕ} (c : Fin d → ℝ) (ρ : ℝ), 0 < ρ →
      l1Pyramid c ρ c = 1 ∧ (∀ x : Fin d → ℝ, ρ ≤ ∑ j : Fin d, |x j - c j| → l1Pyramid c ρ x = 0) ∧
      (1 ≤ d → ∀ δ₁ : ℝ, ρ < δ₁ → ∀ x : Fin d → ℝ,
        ρ⁻¹ * depth2ReluPyramid δ₁ (δ₁ - ρ) (fun j => x j - c j) = l1Pyramid c ρ x)) ∧
    (∀ {d N : ℕ} (c : Fin N → (Fin d → ℝ)) (ρ : ℝ), 0 < ρ →
      (∀ i j : Fin N, i ≠ j → 2 * ρ ≤ ∑ k : Fin d, |c i k - c j k|) →
      ∀ (r : Fin N → ℝ) (j : Fin N), (∑ i : Fin N, r i * l1Pyramid (c i) ρ (c j)) = r j) ∧
    (∀ {d : ℕ} (r : (Fin d → Bool) → ℝ) (v : Fin d → Bool),
      (∑ u : Fin d → Bool, r u * l1Pyramid (boolCorner u) (1 / 2) (boolCorner v)) = r v) ∧
    ((∀ {d : ℕ} (c : Fin d → ℝ) (ρ : ℝ), 0 < ρ →
      ∀ (x : Fin d → ℝ) (j : Fin d), ∑ k : Fin d, |x k - c k| < ρ → x j ≠ c j →
      HasDerivAt (fun t : ℝ => l1Pyramid c ρ (fun k => if k = j then t else x k)) (l1PyramidGrad c ρ x j) (x j)) ∧
     (∀ {d : ℕ}, 1 ≤ d → ∀ (c : Fin d → ℝ) (ρ₀ ρ₁ : ℝ), 0 < ρ₁ → ρ₁ < ρ₀ →
      ∀ x : Fin d → ℝ, ∑ k : Fin d, |x k - c k| < ρ₁ → (∀ j : Fin d, x j ≠ c j) →
      euclidDot (l1PyramidGrad c ρ₀ x) (l1PyramidGrad c ρ₁ x) = (d : ℝ) / (ρ₀ * ρ₁) ∧
      0 < euclidDot (l1PyramidGrad c ρ₀ x) (l1PyramidGrad c ρ₁ x)) ∧
     (∀ ρ₀ ρ₁ : ℝ, 0 < ρ₁ → ρ₁ < ρ₀ →
      ∫ x₁ in (-ρ₁)..ρ₁, ∫ x₂ in (-ρ₁)..ρ₁, euclidDot (l1PyramidGrad (vec2 0 0) ρ₀ (vec2 x₁ x₂))
        (l1PyramidGrad (vec2 0 0) ρ₁ (vec2 x₁ x₂)) = 4 * ρ₁ / ρ₀) ∧
     (∀ ρ : ℝ, 0 < ρ →
      ∫ x₁ in (-ρ)..(3 * ρ / 2), ∫ x₂ in (-ρ)..ρ, euclidDot (l1PyramidGrad (vec2 0 0) ρ (vec2 x₁ x₂))
        (l1PyramidGrad (vec2 (ρ / 2) 0) ρ (vec2 x₁ x₂)) = 1)) := by
  refine ⟨fun {d} c ρ hρ => ⟨by simp [l1Pyramid], fun x hx => l1Pyramid_eq_zero_of_le c hρ x hx,
      fun hd δ₁ hρδ x => ?_⟩,
    fun c ρ hρ hsep r j => l1Pyramid_fintype_interpolation c hρ hsep r j,
    fun r v => l1Pyramid_fintype_interpolation boolCorner (by norm_num) (fun u w huw => by linarith [boolCorner_sep huw]) r v,
    ⟨fun c ρ hρ x j hin hneq => hasDerivAt_l1Pyramid_coord c hρ x j hin hneq,
     fun hd c ρ₀ ρ₁ hρ₁ hρ₁₀ x hin hneq => concentric_grad_dot_pos hd c hρ₁ hρ₁₀ x hin hneq,
     fun ρ₀ ρ₁ hρ₁ hρ₁₀ => vec2_concentric_integral hρ₁ hρ₁₀, fun ρ hρ => vec2_halfshift_integral hρ⟩⟩
  have hid := (depth2_relu_l1_pyramid_wavelet_packet hd (hρ.trans hρδ)
    (sub_pos.mpr hρδ) (sub_lt_self δ₁ hρ)).1 (fun j => x j - c j)
  rw [hid]; unfold l1Pyramid; rw [show δ₁ - (δ₁ - ρ) = ρ by ring]
  by_cases hle : ∑ j : Fin d, |x j - c j| ≤ ρ
  · have hdiv := (div_le_one hρ).mpr hle
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; have hρne : ρ ≠ 0 := hρ.ne'; field_simp
  · have hdiv := (one_lt_div hρ).mpr (lt_of_not_ge hle)
    rw [max_eq_right (by linarith), max_eq_right (by linarith), mul_zero]

/-! ## Section 3: Dynamic Reachability of Depth-2 Thresholds & Converses (Theorem 7.5) -/

/-- **Theorem 7.5 (Dynamic Reachability of Depth-2 Thresholds & Converses)**:
1. **(a) Monotone finite-step reachability**: `b` enters `[(m - 1) * δ, m * δ - m * r)` within
   `Nat.ceil (((m - 1) * δ - b 0) / (η * Δ)) + 1` steps under positive drift `Δ` and `η * v2 < δ - m * r`.
2. **(b) Dead-ReLU ceiling converse**: `b 0 > m * δ` with `b t > m * δ → b (t + 1) = b t` stays stuck.
3. **(c) Zero-wing / wrong-sign drift converse**: `b 0 < (m - 1) * δ` with `b (t + 1) ≤ b t` never enters.
4. **(d) Layer-1 hat-sum bounds**: `layer1HatSum δ u ≤ m * δ` globally, `≥ m * δ - m * r` on corners,
   and `≤ (m - 1) * δ` on single-slab wings. -/
theorem depth2_threshold_dynamic_reachability_and_converses :
    (∀ (b : ℕ → ℝ) (m : ℕ) (δ r η Δ v2 : ℝ),
      b 0 < ((m : ℝ) - 1) * δ → 0 < η → 0 < Δ → η * v2 < δ - (m : ℝ) * r →
      (∀ t : ℕ, b t < ((m : ℝ) - 1) * δ → b t + η * Δ ≤ b (t + 1) ∧ b (t + 1) ≤ b t + η * v2) →
      ∃ t ≤ Nat.ceil ((((m : ℝ) - 1) * δ - b 0) / (η * Δ)) + 1,
        ((m : ℝ) - 1) * δ ≤ b t ∧ b t < (m : ℝ) * δ - (m : ℝ) * r) ∧
    (∀ (b : ℕ → ℝ) (m : ℕ) (δ : ℝ),
      (m : ℝ) * δ < b 0 → (∀ t : ℕ, (m : ℝ) * δ < b t → b (t + 1) = b t) → ∀ t : ℕ, b t = b 0) ∧
    (∀ (b : ℕ → ℝ) (m : ℕ) (δ : ℝ),
      b 0 < ((m : ℝ) - 1) * δ → (∀ t : ℕ, b (t + 1) ≤ b t) → ∀ t : ℕ, b t < ((m : ℝ) - 1) * δ) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ {δ r : ℝ}, 0 < δ → 0 ≤ r → r ≤ δ →
      (∀ u : Fin m → ℝ, layer1HatSum δ u ≤ (m : ℝ) * δ) ∧
      (∀ u : Fin m → ℝ, (∀ j : Fin m, |u j| ≤ r) → (m : ℝ) * δ - (m : ℝ) * r ≤ layer1HatSum δ u) ∧
      (∀ u : Fin m → ℝ, (∃ j₀ : Fin m, δ ≤ |u j₀|) → layer1HatSum δ u ≤ ((m : ℝ) - 1) * δ)) := by
  refine ⟨fun b m δ r η Δ v2 hb0 hη hΔ hv2 hstep => finite_step_window_entry b hb0 hη hΔ hv2 hstep,
    fun b m δ hb0 hstuck t => by induction t with | zero => rfl | succ t ih => exact (hstuck t (ih ▸ hb0)).trans ih,
    fun b m δ hb0 hdec t => (by induction t with | zero => exact le_rfl | succ t ih => exact (hdec t).trans ih : b t ≤ b 0).trans_lt hb0,
    fun {m} hm {δ r} hδ _ _ => ?_⟩
  have hhat := (relu_kink_haar_and_hat_wavelets hδ).2.1
  have hhat_le : ∀ z : ℝ, reluHatWavelet δ z ≤ δ := fun z => by rw [hhat z]; exact max_le (by linarith [abs_nonneg z]) hδ.le
  refine ⟨fun u => (Finset.sum_le_sum fun j _ => hhat_le (u j)).trans_eq (by simp [Finset.card_univ, Fintype.card_fin]),
    fun u hu => ?_, fun u ⟨j₀, hj₀⟩ => ?_⟩
  · calc (m : ℝ) * δ - (m : ℝ) * r = ∑ _j : Fin m, (δ - r) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ layer1HatSum δ u := Finset.sum_le_sum fun j _ => by rw [hhat (u j)]; exact le_trans (by linarith [hu j]) (le_max_left _ _)
  · have hj₀_zero := (relu_kink_haar_and_hat_wavelets hδ).2.2.1 (u j₀) hj₀
    unfold layer1HatSum
    rw [← Finset.add_sum_erase Finset.univ (fun j => reluHatWavelet δ (u j)) (Finset.mem_univ j₀), hj₀_zero, zero_add]
    calc ∑ j ∈ Finset.univ.erase j₀, reluHatWavelet δ (u j)
        ≤ ∑ _j ∈ Finset.univ.erase j₀, δ := Finset.sum_le_sum fun j _ => hhat_le (u j)
      _ = ((m : ℝ) - 1) * δ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j₀),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub hm, Nat.cast_one]

end
end
end Paper.Chapters.Ch07_MotherWavelets.HighDimPacketReachability
