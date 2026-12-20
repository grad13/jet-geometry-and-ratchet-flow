module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Mathlib.Tactic

/-!
# Paper.Library.RatchetFlow.GrassmannAMGM.WaveletKurtosisPinching — Pure-`(M2)` Radial `L^{2p}`-Kurtosis & IPR Pinching

Pure-`(M2)` Mathlib-only Lean 4 (`v4.35.0`) formalization (`0 sorry`, `0 admit`, `0` concrete
activations, `0` limits / MVT, standard 3 axioms only):
- `radially_damped_lp_pinching`: general even-power `L^{2p}`-kurtosis pinching (`p ≥ 1`) for
  any finite-dimensional radially attenuating no-overtaking step gain `(c : Fin m → ℝ)`.
- `radially_damped_ipr_contraction`: exact discrete IPR contraction (`L⁴ / (L²)²`) with explicit
  4-line Chebyshev finite-sum identity.
- `m2_two_zone_wavelet_ipr_contraction`: instantiation on `(W : OrderKJetMotherWavelet)` with
  two-zone active-vs-tail gain `1 + α * W.κ_wave` vs `1 + α * W.φ_tail R_tail`.
-/

namespace Paper.Library.RatchetFlow.GrassmannAMGM.WaveletKurtosisPinching

open scoped BigOperators
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Radially Attenuating `L^{2p}`-Kurtosis & IPR Pinching -/

private lemma sum_add_swap {m : ℕ} (u v : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, (u i * v j + u j * v i) = 2 * (∑ i, u i) * (∑ j, v j) := by
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ i : Fin m, ∑ j : Fin m, u i * v j) = (∑ i, u i) * (∑ j, v j) :=
    (Finset.sum_mul_sum _ _ _ _).symm
  have h2 : (∑ i : Fin m, ∑ j : Fin m, u j * v i) = (∑ i, u i) * (∑ j, v j) := by
    rw [Finset.sum_comm]; exact (Finset.sum_mul_sum _ _ _ _).symm
  rw [h1, h2]; ring

private lemma cheb_pair_nonpos {m : ℕ} (z c : Fin m → ℝ)
    (hc_ge_one : ∀ j, 1 ≤ c j)
    (hc_anti : ∀ i j, z i ^ 2 ≤ z j ^ 2 → c j ≤ c i)
    (q : Fin m → ℝ) (hq : ∀ {a b : Fin m}, z a ^ 2 ≤ z b ^ 2 → q a ≤ q b) :
    ∑ i : Fin m, ∑ j : Fin m,
      z i ^ 2 * z j ^ 2 * (c i ^ 2 - c j ^ 2) * (q i - q j) ≤ 0 := by
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
  have hg_anti : ∀ {a b : Fin m}, z a ^ 2 ≤ z b ^ 2 → c b ^ 2 ≤ c a ^ 2 := fun {a b} hab =>
    pow_le_pow_left₀ (le_trans zero_le_one (hc_ge_one b)) (hc_anti a b hab) 2
  rcases le_total (z i ^ 2) (z j ^ 2) with hij | hji
  · exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr (hg_anti hij)))
      (sub_nonpos.mpr (hq hij))
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (sub_nonpos.mpr (hg_anti hji)))
      (sub_nonneg.mpr (hq hji))

private lemma poly_young_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (p : ℕ) (hp : 1 ≤ p) :
    (p : ℝ) * u * v ^ (p - 1) ≤ u ^ p + ((p : ℝ) - 1) * v ^ p := by
  have hdiff : u ^ p - v ^ p = (u - v) * ∑ k ∈ Finset.range p, u ^ k * v ^ (p - 1 - k) := by
    rw [← geom_sum₂_mul u v p, mul_comm]
  have hsum_v : (p : ℝ) * v ^ (p - 1) = ∑ k ∈ Finset.range p, v ^ k * v ^ (p - 1 - k) := by
    rw [Finset.sum_congr rfl fun k hk => by
      rw [← pow_add, show k + (p - 1 - k) = p - 1 by have := Finset.mem_range.mp hk; omega],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hp_eq : v ^ p = v * v ^ (p - 1) := by cases p with | zero => omega | succ k => simp [pow_succ']
  have hnonneg : 0 ≤ (u ^ p - v ^ p) - (u - v) * ((p : ℝ) * v ^ (p - 1)) := by
    rw [hdiff, hsum_v, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    have hfac : 0 ≤ (u - v) * (u ^ k - v ^ k) := by
      rcases le_total u v with huv | hvu
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr huv) (sub_nonpos.mpr (pow_le_pow_left₀ hu huv k))
      · exact mul_nonneg (sub_nonneg.mpr hvu) (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu k))
    rw [show (u - v) * (u ^ k * v ^ (p - 1 - k) - v ^ k * v ^ (p - 1 - k)) =
      (u - v) * (u ^ k - v ^ k) * v ^ (p - 1 - k) by ring]
    exact mul_nonneg hfac (pow_nonneg hv _)
  calc (p : ℝ) * u * v ^ (p - 1) ≤ (p : ℝ) * u * v ^ (p - 1) +
        ((u ^ p - v ^ p) - (u - v) * ((p : ℝ) * v ^ (p - 1))) := by linarith
    _ = u ^ p + ((p : ℝ) - 1) * v ^ p := by
      calc (p : ℝ) * u * v ^ (p - 1) + ((u ^ p - v ^ p) - (u - v) * ((p : ℝ) * v ^ (p - 1)))
          = u ^ p - v ^ p + (p : ℝ) * (v * v ^ (p - 1)) := by ring
        _ = u ^ p + ((p : ℝ) - 1) * v ^ p := by rw [← hp_eq]; ring

/-- **General Even-Power `L^{2p}`-Kurtosis Pinching (`p ≥ 1`)**:
For any radially attenuating no-overtaking gain `c : Fin m → ℝ`,
`(∑ j, (c j * z j) ^ (2p)) / (∑ j, (c j * z j) ^ 2)^p ≤ (∑ j, z j ^ (2p)) / (∑ j, z j ^ 2)^p`
and `‖z⁺‖_{2p} / ‖z⁺‖₂ ≤ ‖z‖_{2p} / ‖z‖₂`. -/
theorem radially_damped_lp_pinching {m p : ℕ} (hp : 1 ≤ p) (z c : Fin m → ℝ)
    (hc_ge_one : ∀ j, 1 ≤ c j)
    (hc_anti : ∀ i j, z i ^ 2 ≤ z j ^ 2 → c j ≤ c i)
    (hc_mono : ∀ i j, z i ^ 2 ≤ z j ^ 2 → (c i * z i) ^ 2 ≤ (c j * z j) ^ 2)
    (hz : 0 < ∑ j : Fin m, z j ^ 2) :
    let zPlus : Fin m → ℝ := fun j => c j * z j
    0 < ∑ j : Fin m, zPlus j ^ 2 ∧
    (∑ j : Fin m, zPlus j ^ (2 * p)) / (∑ j : Fin m, zPlus j ^ 2) ^ p ≤
      (∑ j : Fin m, z j ^ (2 * p)) / (∑ j : Fin m, z j ^ 2) ^ p ∧
    (∑ j : Fin m, zPlus j ^ (2 * p)) ^ ((1 : ℝ) / (2 * p)) /
        Real.sqrt (∑ j : Fin m, zPlus j ^ 2) ≤
      (∑ j : Fin m, z j ^ (2 * p)) ^ ((1 : ℝ) / (2 * p)) /
        Real.sqrt (∑ j : Fin m, z j ^ 2) := by
  dsimp only
  set zPlus : Fin m → ℝ := fun j => c j * z j
  set X : Fin m → ℝ := fun j => z j ^ 2
  set g : Fin m → ℝ := fun j => c j ^ 2
  set XPlus : Fin m → ℝ := fun j => zPlus j ^ 2
  set S₁ : ℝ := ∑ k : Fin m, X k
  set T₁ : ℝ := ∑ k : Fin m, XPlus k
  have hT_pos : 0 < T₁ := by
    have hle : S₁ ≤ T₁ := Finset.sum_le_sum fun j _ => by
      have hc2 : 1 ≤ c j ^ 2 := by
        have h := hc_ge_one j
        nlinarith
      dsimp [X, XPlus, zPlus]
      rw [mul_pow]
      nlinarith [sq_nonneg (z j)]
    linarith
  have hXP : ∀ j : Fin m, XPlus j = g j * X j := fun j => by dsimp [XPlus, zPlus, g, X]; ring
  have hcheb : S₁ * ∑ i : Fin m, XPlus i ^ p ≤ T₁ * ∑ i : Fin m, X i * XPlus i ^ (p - 1) := by
    have hid : 2 * (S₁ * (∑ i : Fin m, XPlus i ^ p) - T₁ * (∑ i : Fin m, X i * XPlus i ^ (p - 1))) =
        ∑ i : Fin m, ∑ j : Fin m, X i * X j * (g i - g j) * (XPlus i ^ (p - 1) - XPlus j ^ (p - 1)) := by
      have hpt : ∀ i j : Fin m,
          X i * X j * (g i - g j) * (XPlus i ^ (p - 1) - XPlus j ^ (p - 1)) =
            (XPlus i ^ p * X j + XPlus j ^ p * X i) -
              ((X i * XPlus i ^ (p - 1)) * XPlus j + (X j * XPlus j ^ (p - 1)) * XPlus i) := fun i j => by
        have hi : XPlus i ^ p = XPlus i * XPlus i ^ (p - 1) := by
          cases p with | zero => omega | succ k => simp [pow_succ']
        have hj : XPlus j ^ p = XPlus j * XPlus j ^ (p - 1) := by
          cases p with | zero => omega | succ k => simp [pow_succ']
        rw [hi, hj, hXP i, hXP j]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, sum_add_swap]; ring
    have hnonpos := cheb_pair_nonpos z c hc_ge_one hc_anti (fun j => XPlus j ^ (p - 1)) fun {a b} hab =>
      pow_le_pow_left₀ (sq_nonneg _) (hc_mono a b hab) (p - 1)
    linarith
  have hyoung : (p : ℝ) * T₁ * S₁ ^ (p - 1) * (∑ i : Fin m, X i * XPlus i ^ (p - 1)) ≤
      T₁ ^ p * (∑ i : Fin m, X i ^ p) + ((p : ℝ) - 1) * S₁ ^ p * (∑ i : Fin m, XPlus i ^ p) := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => poly_young_pow
      (mul_nonneg hT_pos.le (sq_nonneg (z i))) (mul_nonneg hz.le (sq_nonneg (zPlus i))) p hp
    have h1 : ∑ i : Fin m, (p : ℝ) * (T₁ * X i) * (S₁ * XPlus i) ^ (p - 1) =
        (p : ℝ) * T₁ * S₁ ^ (p - 1) * ∑ i : Fin m, X i * XPlus i ^ (p - 1) := by
      simp_rw [show ∀ i : Fin m, (p : ℝ) * (T₁ * X i) * (S₁ * XPlus i) ^ (p - 1) =
        (p : ℝ) * T₁ * S₁ ^ (p - 1) * (X i * XPlus i ^ (p - 1)) from fun i => by rw [mul_pow]; ring,
        ← Finset.mul_sum]
    have h2 : ∑ i : Fin m, ((T₁ * X i) ^ p + ((p : ℝ) - 1) * (S₁ * XPlus i) ^ p) =
        T₁ ^ p * ∑ i : Fin m, X i ^ p + ((p : ℝ) - 1) * S₁ ^ p * ∑ i : Fin m, XPlus i ^ p := by
      simp_rw [Finset.sum_add_distrib, mul_pow, ← Finset.mul_sum]; ring
    linarith
  have hcle : (∑ i : Fin m, XPlus i ^ p) * S₁ ^ p ≤ (∑ i : Fin m, X i ^ p) * T₁ ^ p := by
    have hSp : S₁ ^ p = S₁ ^ (p - 1) * S₁ := by cases p with | zero => omega | succ k => simp [pow_succ]
    have hmul : (p : ℝ) * S₁ ^ p * ∑ i : Fin m, XPlus i ^ p ≤
        (p : ℝ) * T₁ * S₁ ^ (p - 1) * ∑ i : Fin m, X i * XPlus i ^ (p - 1) := by
      calc (p : ℝ) * S₁ ^ p * ∑ i : Fin m, XPlus i ^ p
          = (p : ℝ) * S₁ ^ (p - 1) * (S₁ * ∑ i : Fin m, XPlus i ^ p) := by rw [hSp]; ring
        _ ≤ (p : ℝ) * S₁ ^ (p - 1) * (T₁ * ∑ i : Fin m, X i * XPlus i ^ (p - 1)) :=
            mul_le_mul_of_nonneg_left hcheb (mul_nonneg (by positivity) (pow_nonneg hz.le _))
        _ = (p : ℝ) * T₁ * S₁ ^ (p - 1) * ∑ i : Fin m, X i * XPlus i ^ (p - 1) := by ring
    nlinarith
  have h2p_lhs : ∑ j : Fin m, zPlus j ^ (2 * p) = ∑ i : Fin m, XPlus i ^ p :=
    Finset.sum_congr rfl fun j _ => by dsimp [XPlus]; rw [← pow_mul, mul_comm]
  have h2p_rhs : ∑ j : Fin m, z j ^ (2 * p) = ∑ i : Fin m, X i ^ p :=
    Finset.sum_congr rfl fun j _ => by dsimp [X]; rw [← pow_mul, mul_comm]
  have hratio : (∑ j : Fin m, zPlus j ^ (2 * p)) / T₁ ^ p ≤ (∑ j : Fin m, z j ^ (2 * p)) / S₁ ^ p := by
    rw [h2p_lhs, h2p_rhs, div_le_div_iff₀ (pow_pos hT_pos p) (pow_pos hz p)]
    exact hcle
  refine ⟨hT_pos, hratio, ?_⟩
  have hL_nn : 0 ≤ (∑ j : Fin m, zPlus j ^ (2 * p)) / T₁ ^ p :=
    div_nonneg (Finset.sum_nonneg fun j _ => by rw [pow_mul]; positivity) (pow_pos hT_pos p).le
  have hrpow := Real.rpow_le_rpow hL_nn hratio (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 * p))
  have hrpow_div : ∀ (A B : ℝ), 0 ≤ A → 0 < B →
      (A / B ^ p) ^ ((1 : ℝ) / (2 * p)) = A ^ ((1 : ℝ) / (2 * p)) / Real.sqrt B := fun A B hA hB => by
    rw [Real.div_rpow hA (pow_pos hB p).le, Real.sqrt_eq_rpow]; congr 1
    rw [← Real.rpow_natCast B p, ← Real.rpow_mul hB.le]; congr 1
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hp_ne]
  rw [hrpow_div _ T₁ (Finset.sum_nonneg fun j _ => by rw [pow_mul]; positivity) hT_pos,
      hrpow_div _ S₁ (Finset.sum_nonneg fun j _ => by rw [pow_mul]; positivity) hz] at hrpow
  exact hrpow

/-- **Exact Discrete Radially-Damped IPR Contraction (`L⁴ / (L²)²`)**:
`IPR_4(z⁺) ≤ IPR_4(z)` plus the explicit 4-line Chebyshev finite-sum identity. -/
theorem radially_damped_ipr_contraction {m : ℕ} (z c : Fin m → ℝ)
    (hc_ge_one : ∀ j, 1 ≤ c j)
    (hc_anti : ∀ i j, z i ^ 2 ≤ z j ^ 2 → c j ≤ c i)
    (hc_mono : ∀ i j, z i ^ 2 ≤ z j ^ 2 → (c i * z i) ^ 2 ≤ (c j * z j) ^ 2)
    (hz : 0 < ∑ j : Fin m, z j ^ 2) :
    let zPlus : Fin m → ℝ := fun j => c j * z j
    let X : Fin m → ℝ := fun j => z j ^ 2
    let g : Fin m → ℝ := fun j => c j ^ 2
    let XPlus : Fin m → ℝ := fun j => zPlus j ^ 2
    let S₁ : ℝ := ∑ k : Fin m, X k
    let T₁ : ℝ := ∑ k : Fin m, XPlus k
    (∑ j : Fin m, zPlus j ^ 4) * S₁ ^ 2 - (∑ j : Fin m, z j ^ 4) * T₁ ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
        X i * X j * (g i - g j) * (S₁ * (XPlus i - XPlus j) + T₁ * (X i - X j)) ∧
    0 < T₁ ∧
    (∑ j : Fin m, zPlus j ^ 4) / T₁ ^ 2 ≤ (∑ j : Fin m, z j ^ 4) / S₁ ^ 2 := by
  dsimp only
  set zPlus : Fin m → ℝ := fun j => c j * z j
  set X : Fin m → ℝ := fun j => z j ^ 2
  set g : Fin m → ℝ := fun j => c j ^ 2
  set XPlus : Fin m → ℝ := fun j => zPlus j ^ 2
  set S₁ : ℝ := ∑ k : Fin m, X k
  set T₁ : ℝ := ∑ k : Fin m, XPlus k
  have hXP : ∀ j : Fin m, XPlus j = g j * X j := fun j => by dsimp [XPlus, zPlus, g, X]; ring
  have hid : (∑ j : Fin m, zPlus j ^ 4) * S₁ ^ 2 - (∑ j : Fin m, z j ^ 4) * T₁ ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
        X i * X j * (g i - g j) * (S₁ * (XPlus i - XPlus j) + T₁ * (X i - X j)) := by
    have hpt1 : ∀ i j : Fin m,
        X i * X j * (g i - g j) * (XPlus i - XPlus j) =
          (XPlus i ^ 2 * X j + XPlus j ^ 2 * X i) -
            (XPlus i * (X j * XPlus j) + XPlus j * (X i * XPlus i)) :=
      fun i j => by rw [hXP i, hXP j]; ring
    have hpt2 : ∀ i j : Fin m,
        X i * X j * (g i - g j) * (X i - X j) =
          ((XPlus i * X i) * X j + (XPlus j * X j) * X i) -
            (X i ^ 2 * XPlus j + X j ^ 2 * XPlus i) :=
      fun i j => by rw [hXP i, hXP j]; ring
    have hs1 : (∑ i : Fin m, ∑ j : Fin m, X i * X j * (g i - g j) * (XPlus i - XPlus j)) =
        2 * (∑ i, XPlus i ^ 2) * S₁ - 2 * T₁ * (∑ i, XPlus i * X i) := by
      simp_rw [hpt1, Finset.sum_sub_distrib, sum_add_swap]
      have hcomm : (∑ j, X j * XPlus j) = ∑ i, XPlus i * X i :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm]
    have hs2 : (∑ i : Fin m, ∑ j : Fin m, X i * X j * (g i - g j) * (X i - X j)) =
        2 * (∑ i, XPlus i * X i) * S₁ - 2 * (∑ i, X i ^ 2) * T₁ := by
      simp_rw [hpt2, Finset.sum_sub_distrib, sum_add_swap]; dsimp only [S₁, T₁]
    have hsplit : (∑ i : Fin m, ∑ j : Fin m,
        X i * X j * (g i - g j) * (S₁ * (XPlus i - XPlus j) + T₁ * (X i - X j))) =
        S₁ * (∑ i, ∑ j, X i * X j * (g i - g j) * (XPlus i - XPlus j)) +
          T₁ * (∑ i, ∑ j, X i * X j * (g i - g j) * (X i - X j)) := by
      simp_rw [show ∀ i j : Fin m, X i * X j * (g i - g j) * (S₁ * (XPlus i - XPlus j) +
        T₁ * (X i - X j)) = S₁ * (X i * X j * (g i - g j) * (XPlus i - XPlus j)) +
          T₁ * (X i * X j * (g i - g j) * (X i - X j)) from fun i j => by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have h4p : ∑ j : Fin m, zPlus j ^ 4 = ∑ j : Fin m, XPlus j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by dsimp [XPlus]; ring
    have h4 : ∑ j : Fin m, z j ^ 4 = ∑ j : Fin m, X j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by dsimp [X]; ring
    rw [hsplit, hs1, hs2, h4p, h4]; ring
  have hlp := radially_damped_lp_pinching (by decide : 1 ≤ 2) z c hc_ge_one hc_anti hc_mono hz
  refine ⟨hid, hlp.1, ?_⟩
  simpa [show 2 * 2 = 4 by norm_num] using hlp.2.1

end
end
end Paper.Library.RatchetFlow.GrassmannAMGM.WaveletKurtosisPinching
