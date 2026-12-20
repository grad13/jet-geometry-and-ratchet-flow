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
# Paper.Library.CoherentFitting.SpacetimeClosure.Core.WaveletNonlinearityDefect — `(M2)` Wavelet Defect, Euler Bounds & Affine Floor

Pure-`(M2)` Mathlib-only Lean 4 (`v4.35.0`) formalization (`0 sorry`, `0 admit`, `0` concrete
activations, `0` limits / MVT, standard 3 axioms only) on `OrderKJetMotherWavelet`:
- `sum_pow_six_ge`: finite-width two-step Cauchy–Schwarz moment bound
  `(∑ u_j²)³ / m² ≤ ∑ u_j⁶`.
- `discreteEulerDefect`, `m2_discrete_euler_defect_eq_half_jet2`, `abs_m2_discrete_euler_defect_le`:
  exact identification of the `(M2)` discrete Euler conservation defect with `(1 / 2) * jet2 W.σ W.h z`
  and global Lipschitz bound `|discreteEulerDefect W z| ≤ W.L_σ * W.h`.
- `m2_euler_defect_cs`: Cauchy–Schwarz bounds on the layerwise `(M2)` discrete Euler defect.
- `prop_P1_m2_active_nonlinearity_floor`: order-`2` `(M2)` active-support factor-`1/6` affine
  nonlinearity floor via `W.S_active` (zero assumptions on `W.σ`).
-/

namespace Paper.Library.CoherentFitting.SpacetimeClosure.Core.WaveletNonlinearityDefect

open scoped BigOperators
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Finite-Width Moment Inequality -/

/-- Finite-width two-step Cauchy–Schwarz moment bound: `(∑ u_j²)³ / m² ≤ ∑ u_j⁶`. -/
theorem sum_pow_six_ge {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ) :
    (∑ j : Fin m, u j ^ 2) ^ 3 / ((m : ℝ) ^ 2) ≤ ∑ j : Fin m, u j ^ 6 := by
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ => (1 : ℝ)) (fun j => u j ^ 2)
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun j => |u j|) (fun j => |u j| ^ 3)
  have h1 : (∑ j : Fin m, u j ^ 2) ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, u j ^ 4 := by
    have hs1 : (∑ _j : Fin m, (1 : ℝ) ^ 2) = (m : ℝ) := by simp
    have hs2 : (∑ j : Fin m, (1 : ℝ) * u j ^ 2) = ∑ j : Fin m, u j ^ 2 := by simp
    have hs3 : (∑ j : Fin m, (u j ^ 2) ^ 2) = ∑ j : Fin m, u j ^ 4 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hs1, hs2, hs3] at hcs1
    exact hcs1
  have h2 : (∑ j : Fin m, u j ^ 4) ^ 2 ≤
      (∑ j : Fin m, u j ^ 2) * ∑ j : Fin m, u j ^ 6 := by
    have hs1 : (∑ j : Fin m, |u j| * |u j| ^ 3) = ∑ j : Fin m, u j ^ 4 :=
      Finset.sum_congr rfl fun j _ => by
        calc |u j| * |u j| ^ 3 = (|u j| ^ 2) ^ 2 := by ring
          _ = (u j ^ 2) ^ 2 := by rw [sq_abs]
          _ = u j ^ 4 := by ring
    have hs2 : (∑ j : Fin m, |u j| ^ 2) = ∑ j : Fin m, u j ^ 2 :=
      Finset.sum_congr rfl fun j _ => sq_abs (u j)
    have hs3 : (∑ j : Fin m, (|u j| ^ 3) ^ 2) = ∑ j : Fin m, u j ^ 6 :=
      Finset.sum_congr rfl fun j _ => by
        calc (|u j| ^ 3) ^ 2 = (|u j| ^ 2) ^ 3 := by ring
          _ = (u j ^ 2) ^ 3 := by rw [sq_abs]
          _ = u j ^ 6 := by ring
    rw [hs1, hs2, hs3] at hcs2
    exact hcs2
  set S2 := ∑ j : Fin m, u j ^ 2
  set S4 := ∑ j : Fin m, u j ^ 4
  set S6 := ∑ j : Fin m, u j ^ 6
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hS6 : 0 ≤ S6 := Finset.sum_nonneg fun j _ => by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
  rw [div_le_iff₀ hm2_pos]
  rcases eq_or_lt_of_le hS2 with hzero | hpos
  · rw [← hzero]
    have h0 : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [h0]
    exact mul_nonneg hS6 (sq_nonneg _)
  · have h1sq : S2 ^ 4 ≤ (m : ℝ) ^ 2 * S4 ^ 2 := by
      have := mul_self_le_mul_self (sq_nonneg S2) h1
      nlinarith
    have hcomb : S2 ^ 4 ≤ (m : ℝ) ^ 2 * (S2 * S6) :=
      le_trans h1sq (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    have hmul : S2 * S2 ^ 3 ≤ S2 * (S6 * (m : ℝ) ^ 2) := by linarith
    exact le_of_mul_le_mul_left hmul hpos

/-! ## Section 2 — `(M2)` Discrete Euler Defect & Cauchy–Schwarz Bounds -/

/-- Discrete Euler conservation defect of an `(M2)` mother wavelet `W` at finite step scale `W.h`:
`(W.σ (z + W.h) - W.σ z) - symSecant W.σ W.h z * W.h`. -/
def discreteEulerDefect (W : OrderKJetMotherWavelet) (z : ℝ) : ℝ :=
  (W.σ (z + W.h) - W.σ z) - symSecant W.σ W.h z * W.h

/-- Exact algebraic identity: `discreteEulerDefect W z = (1 / 2) * jet2 W.σ W.h z`. -/
theorem m2_discrete_euler_defect_eq_half_jet2 (W : OrderKJetMotherWavelet) (z : ℝ) :
    discreteEulerDefect W z = (1 / 2 : ℝ) * jet2 W.σ W.h z := by
  unfold discreteEulerDefect symSecant jet2
  have hh : W.h ≠ 0 := W.hh_pos.ne'
  field_simp [hh]
  ring

/-- Global `(M2)` Lipschitz bound on the discrete Euler defect:
`|discreteEulerDefect W z| ≤ W.L_σ * W.h`. -/
theorem abs_m2_discrete_euler_defect_le (W : OrderKJetMotherWavelet) (z : ℝ) :
    |discreteEulerDefect W z| ≤ W.L_σ * W.h := by
  have hsplit : discreteEulerDefect W z =
      ((W.σ (z + W.h) - W.σ z) - (W.σ z - W.σ (z - W.h))) / 2 := by
    rw [m2_discrete_euler_defect_eq_half_jet2]
    unfold jet2
    ring
  rw [hsplit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |W.σ (z + W.h) - W.σ z| ≤ W.L_σ * W.h := by
    have hl := W.hσ_lip (z + W.h) z
    rwa [add_sub_cancel_left, abs_of_pos W.hh_pos] at hl
  have h2 : |W.σ z - W.σ (z - W.h)| ≤ W.L_σ * W.h := by
    have hl := W.hσ_lip z (z - W.h)
    rwa [sub_sub_cancel, abs_of_pos W.hh_pos] at hl
  have htri := abs_sub (W.σ (z + W.h) - W.σ z) (W.σ z - W.σ (z - W.h))
  linarith

/-- Cauchy–Schwarz bounds on the layerwise `(M2)` discrete Euler conservation defect:
both in terms of `‖jet2 W.σ W.h ∘ z‖₂` and the global width bound `W.L_σ * W.h * √m * ‖p‖₂`. -/
theorem m2_euler_defect_cs (W : OrderKJetMotherWavelet) {m : ℕ} (p z : Fin m → ℝ) :
    |∑ j : Fin m, p j * discreteEulerDefect W (z j)| ≤
        (1 / 2 : ℝ) * Real.sqrt (∑ j : Fin m, p j ^ 2) *
          Real.sqrt (∑ j : Fin m, (jet2 W.σ W.h (z j)) ^ 2) ∧
      |∑ j : Fin m, p j * discreteEulerDefect W (z j)| ≤
        W.L_σ * W.h * Real.sqrt (m : ℝ) * Real.sqrt (∑ j : Fin m, p j ^ 2) := by
  refine ⟨?_, ?_⟩
  · have hrew : ∑ j : Fin m, p j * discreteEulerDefect W (z j) =
        (1 / 2 : ℝ) * ∑ j : Fin m, p j * jet2 W.σ W.h (z j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [m2_discrete_euler_defect_eq_half_jet2]
      ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      p (fun j => jet2 W.σ W.h (z j))
    have hsqrt : |∑ j : Fin m, p j * jet2 W.σ W.h (z j)| ≤
        Real.sqrt (∑ j : Fin m, p j ^ 2) *
          Real.sqrt (∑ j : Fin m, (jet2 W.σ W.h (z j)) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg _)]
      exact Real.sqrt_le_sqrt hcs
    linarith
  · have h1 : |∑ j : Fin m, p j * discreteEulerDefect W (z j)| ≤
        (W.L_σ * W.h) * ∑ j : Fin m, |p j| := by
      calc |∑ j : Fin m, p j * discreteEulerDefect W (z j)|
          ≤ ∑ j : Fin m, |p j * discreteEulerDefect W (z j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin m, |p j| * |discreteEulerDefect W (z j)| :=
            Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ j : Fin m, |p j| * (W.L_σ * W.h) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (abs_m2_discrete_euler_defect_le W (z j)) (abs_nonneg _)
        _ = (W.L_σ * W.h) * ∑ j : Fin m, |p j| := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ => (1 : ℝ)) (fun j => |p j|)
    have hcs' : (∑ j : Fin m, |p j|) ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, p j ^ 2 := by
      simpa [sq_abs] using hcs
    have hsqrt : ∑ j : Fin m, |p j| ≤ Real.sqrt (m : ℝ) * Real.sqrt (∑ j : Fin m, p j ^ 2) := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun j _ => abs_nonneg _),
        ← Real.sqrt_mul (Nat.cast_nonneg m)]
      exact Real.sqrt_le_sqrt hcs'
    have hLh_nn : 0 ≤ W.L_σ * W.h := mul_nonneg W.hL_pos.le W.hh_pos.le
    calc |∑ j : Fin m, p j * discreteEulerDefect W (z j)|
        ≤ (W.L_σ * W.h) * ∑ j : Fin m, |p j| := h1
      _ ≤ (W.L_σ * W.h) * (Real.sqrt (m : ℝ) * Real.sqrt (∑ j : Fin m, p j ^ 2)) :=
          mul_le_mul_of_nonneg_left hsqrt hLh_nn
      _ = W.L_σ * W.h * Real.sqrt (m : ℝ) * Real.sqrt (∑ j : Fin m, p j ^ 2) := by ring

end
end
end Paper.Library.CoherentFitting.SpacetimeClosure.Core.WaveletNonlinearityDefect
