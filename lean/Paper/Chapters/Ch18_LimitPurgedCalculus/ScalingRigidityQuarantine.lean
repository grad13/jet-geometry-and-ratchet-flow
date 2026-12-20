module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.LimitPurged.PolarityCycleRigidity
public import Paper.Library.LimitPurged.DyadicScalingWindow
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch18_LimitPurgedCalculus.ScalingRigidityQuarantine — Multi-Invariant Scaling Rigidity

Chapter 17 theorem unifying:
- Law 1: Signed-polarity directed path propagation and connected-component swallowing.
- Law 2: Complete three-species polarity-cycle obstruction classification and two-path scaling
  holonomy pinning.
- Law 3: Necessary & sufficient dimensionless cut quarantine (existential and universal) and
  1-bit dyadic synthesis.
-/

namespace Paper.Chapters.Ch18_LimitPurgedCalculus.ScalingRigidityQuarantine

open Paper.Library.LimitPurged.PolarityCycleRigidity
open Paper.Library.LimitPurged.DyadicScalingWindow

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 5.1 (Multi-Invariant Scaling Rigidity, Signed-Polarity Cycle Holonomy,
and 1-Bit Dyadic Quarantine)**:
Unifies (1) Signed-Polarity & Connected-Component Swallowing (with arbitrary real offsets `β_e ∈ ℝ`),
(2) the Complete Three-Species Cycle Obstruction Classification + Two-Path Holonomy Pinning,
and (3) Necessary & Sufficient Dimensionless Cut Quarantine (existential and universal) +
1-Bit Dyadic Power-of-Two Synthesis. -/
theorem multi_invariant_scaling_rigidity_and_holonomy :
    (∀ (k : ℕ) (g β : Fin k → ℝ) (su : Fin (k + 1) → ℝ),
      (∀ s, 0 < g s) →
      (∀ s : Fin k, PolarityEdge (g s) (β s) (su s.castSucc) (su s.succ)) →
      ∃ G C : ℝ, 0 < G ∧ PolarityEdge G C (su 0) (su (Fin.last k)) ∧
        (∀ U : ℝ, su (Fin.last k) ≤ U → (U + C) / G < su 0 → False)) ∧
    (∀ (k : ℕ) (a b B : Fin k → ℝ) (u : Fin (k + 1) → ℝ),
      (∀ s, a s ≠ 0) → (∀ s, b s ≠ 0) → (∀ s, 0 ≤ B s) →
      (∀ s : Fin k, BalancedCoupling (a s) (b s) (B s) (u s.castSucc) (u s.succ)) →
      ∃ A C : ℝ, 0 < A ∧ 0 ≤ C ∧ A * |u 0| - C ≤ |u (Fin.last k)| ∧
        (∀ M : ℝ, (M + C) / A < |u 0| → M < |u (Fin.last k)|)) ∧
    (((∀ β : ℝ, β < 0 → ¬ ∃ su : ℝ, PolarityEdge 1 β su su) ∧
      (∀ G β su : ℝ, 1 < G → PolarityEdge G β su su → su ≤ β / (G - 1)) ∧
      (∀ G β su : ℝ, 0 < G → PolarityEdge G β su (-su) → su ≤ β / (1 + G))) ∧
     (∀ {a1 b1 B1 a2 b2 B2 u v : ℝ}, a1 * b2 - a2 * b1 ≠ 0 →
        BalancedCoupling a1 b1 B1 u v → BalancedCoupling a2 b2 B2 u v →
        |u| ≤ (|b2| * B1 + |b1| * B2) / |a1 * b2 - a2 * b1| ∧
        |v| ≤ (|a2| * B1 + |a1| * B2) / |a1 * b2 - a2 * b1|)) ∧
    ((∀ (a b B : ℝ), 0 ≤ B →
      (a = 0 ↔ (∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℝ, ∃ u_inf u_core : ℝ,
        M < |u_inf| ∧ |u_core| ≤ K ∧ BalancedCoupling a b B u_inf u_core))) ∧
     (∀ (a b B K : ℝ), 0 ≤ K →
      ((a = 0 ∧ |b| * K ≤ B) ↔
        ∀ u_inf u_core : ℝ, |u_core| ≤ K → BalancedCoupling a b B u_inf u_core)) ∧
     (∀ {lo hi : ℝ}, 0 < lo → 2 * lo < hi →
      ∃ p : ℤ, lo < (2 : ℝ) ^ p ∧ (2 : ℝ) ^ p < hi)) :=
  ⟨polarity_path_propagation,
   path_polarity_swallowing,
   ⟨three_polarity_cycle_obstructions,
    fun hdet h1 h2 => cycle_two_path_holonomy_pinning hdet h1 h2⟩,
   ⟨dimensionless_cut_quarantine_iff,
    dimensionless_cut_quarantine_forall_iff,
    fun hlo hhi => one_bit_window_contains_zpow_two hlo hhi⟩⟩

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open scoped Matrix

/-- Re-export of `PolarityCycleRigidity.dimensionless_cut_quarantine_forall_iff`. -/
theorem dimensionless_cut_quarantine_forall_iff (a b B K : ℝ) (hK : 0 ≤ K) :
    (a = 0 ∧ |b| * K ≤ B) ↔
      (∀ u_inf u_core : ℝ, |u_core| ≤ K → BalancedCoupling a b B u_inf u_core) :=
  Paper.Library.LimitPurged.PolarityCycleRigidity.dimensionless_cut_quarantine_forall_iff
    a b B K hK

/-- Re-export of `PolarityCycleRigidity.dimensionless_cut_quarantine_unbounded_forall_iff`. -/
theorem dimensionless_cut_quarantine_unbounded_forall_iff (a b B K : ℝ) (hK : 0 ≤ K) :
    (a = 0 ∧ |b| * K ≤ B) ↔
      (∀ M : ℝ, ∃ u_inf : ℝ, M < |u_inf| ∧
        ∀ u_core : ℝ, |u_core| ≤ K → BalancedCoupling a b B u_inf u_core) :=
  Paper.Library.LimitPurged.PolarityCycleRigidity.dimensionless_cut_quarantine_unbounded_forall_iff
    a b B K hK

/-- Re-export of `DyadicScalingWindow.operating_window_triangle_and_phase_transition`. -/
theorem operating_window_triangle_and_phase_transition
    {c_birth ε_priv M_mem lam_max : ℝ}
    (hc : 0 < c_birth) (hε : 0 < ε_priv) (hM : 0 < M_mem) (hlam : 0 < lam_max) :
    (∀ η T : ℝ, 0 < η → 0 < T →
      c_birth ≤ η ^ 2 * T → ε_priv * η * T ≤ M_mem → η ≤ 2 / lam_max →
      (PolarityEdge 2 (-Real.log c_birth) (-Real.log η) (Real.log T) ∧
       PolarityEdge 1 (Real.log (M_mem / ε_priv)) (Real.log T) (-Real.log η) ∧
       PolarityEdge 2 (Real.log (M_mem / (c_birth * ε_priv)))
         (-Real.log η) (-Real.log η)) ∧
      (c_birth * ε_priv / M_mem ≤ η ∧ η ≤ 2 / lam_max) ∧
      (c_birth / η ^ 2 ≤ T ∧ T ≤ M_mem / (ε_priv * η)) ∧
      (c_birth * lam_max ^ 2 / 4 ≤ T ∧ T ≤ M_mem ^ 2 / (c_birth * ε_priv ^ 2))) ∧
    ((∃ η T : ℝ, 0 < η ∧ 0 < T ∧
      c_birth ≤ η ^ 2 * T ∧ ε_priv * η * T ≤ M_mem ∧ η ≤ 2 / lam_max) ↔
      ε_priv ≤ 2 * M_mem / (lam_max * c_birth)) ∧
    (2 * M_mem / (lam_max * c_birth) < ε_priv →
      ¬ ∃ η T : ℝ, 0 < η ∧ 0 < T ∧
        c_birth ≤ η ^ 2 * T ∧ ε_priv * η * T ≤ M_mem ∧ η ≤ 2 / lam_max) ∧
    ((2 * (c_birth * ε_priv / M_mem) < 2 / lam_max ↔
        ε_priv < M_mem / (lam_max * c_birth)) ∧
     (ε_priv < M_mem / (lam_max * c_birth) →
       ∃ p : ℤ, c_birth * ε_priv / M_mem < (2 : ℝ) ^ p ∧ (2 : ℝ) ^ p < 2 / lam_max ∧
         ∃ T : ℝ, 0 < T ∧ c_birth ≤ ((2 : ℝ) ^ p) ^ 2 * T ∧
           ε_priv * (2 : ℝ) ^ p * T ≤ M_mem ∧ (2 : ℝ) ^ p ≤ 2 / lam_max)) ∧
    ((2 * (c_birth * ε_priv / M_mem) ≤ 2 / lam_max ↔
        ε_priv ≤ M_mem / (lam_max * c_birth)) ∧
     (ε_priv ≤ M_mem / (lam_max * c_birth) →
       ∃ p : ℤ, c_birth * ε_priv / M_mem ≤ (2 : ℝ) ^ p ∧ (2 : ℝ) ^ p < 2 / lam_max ∧
         ∃ T : ℝ, 0 < T ∧ c_birth ≤ ((2 : ℝ) ^ p) ^ 2 * T ∧
           ε_priv * (2 : ℝ) ^ p * T ≤ M_mem ∧ (2 : ℝ) ^ p ≤ 2 / lam_max)) :=
  Paper.Library.LimitPurged.DyadicScalingWindow.operating_window_triangle_and_phase_transition
    hc hε hM hlam

/-- **Theorem 5.2 (Width and Depth Scaling Separation)**:
Pure finite algebraic separation across width and depth (no limit operators, no unit-scale
assumptions):
1. **Width — discrete `1 / k` fiber floor vs. `a = 0` cut loss**: every CC-normalized allocation
   (`IsCCAlloc a`) satisfies `1 / k ≤ ccTension a` with equality at `kroneckerAlloc k`, whereas
   cutting to `a = 0` drops below `1 / k` (`0 < 1 / k`) and permits arbitrary external scale
   via `dimensionless_cut_quarantine_iff`.
2. **Width — scaling exponent defect `Δ_γ ≠ 0`**: two couplings with `Δ_γ = a₁ * b₂ - a₂ * b₁ ≠ 0`
   pin both `|u_m|` and `|u_s|` (`cycle_two_path_holonomy_pinning`) and forbid every nonzero
   feasible scaling ray (`general_dim_kernel_ray_scaling_cone_iff`). In particular, `1 / √m`
   (`b₁ = 2`) and `1 / m` mean-field (`b₂ = 1`) have defect `Δ_γ = -1 ≠ 0`, making simultaneous
   `t = 0` pullback ignition and unit-scale feature balance impossible for
   `m > exp (B₁ + 2 * B₂)`.
3. **Depth — `1 / L` ResNet degeneration**: step size `β_L = c / L` forces `ρ_L = 1 - c / L` to
   have gap `1 - ρ_L = c / L < δ` (and increment `< δ * |u|`) for every `L > c / δ`, while
   `0 < 1 - c ≤ ρ_L ^ L` for `c < 1` and `1 ≤ L`, losing constant-scale contraction.
4. **Depth — constant-scale residual bypass (`α_skip = β_skip = 1`, `c_max < lam_min`)**:
   yields an `L`-independent contraction factor `ρ_skip = c_max / lam_min < 1` with positive gap
   `1 - ρ_skip > 0`, geometric distortion ratio `≤ ρ_skip ^ (2 * L) * (E_trans 0 / E_coh 0)`,
   and finite `L ≥ 1` achieving `ρ_skip ^ (2 * L) < ε` for every `ε > 0` (algebraic counterpart
   to `constant_scale_residual_relative_distortion_contraction`). -/
theorem width_and_depth_scaling_separation :
    (∀ (k : ℕ), 1 ≤ k →
      (0 : ℝ) < 1 / (k : ℝ) ∧
      ccTension (kroneckerAlloc k) = 1 / (k : ℝ) ∧
      (∀ a : Fin k → ℝ, IsCCAlloc a → 1 / (k : ℝ) ≤ ccTension a) ∧
      ccTension (fun _ : Fin k => (0 : ℝ)) < 1 / (k : ℝ)) ∧
    (∀ (b B : ℝ), 0 ≤ B →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℝ, ∃ u_inf u_core : ℝ,
        M < |u_inf| ∧ |u_core| ≤ K ∧ BalancedCoupling 0 b B u_inf u_core) ∧
    (∀ (a1 b1 B1 a2 b2 B2 : ℝ), a1 * b2 - a2 * b1 ≠ 0 →
      (∀ u_m u_s : ℝ, BalancedCoupling a1 b1 B1 u_m u_s →
        BalancedCoupling a2 b2 B2 u_m u_s →
        |u_m| ≤ (|b2| * B1 + |b1| * B2) / |a1 * b2 - a2 * b1| ∧
        |u_s| ≤ (|a2| * B1 + |a1| * B2) / |a1 * b2 - a2 * b1|) ∧
      (∀ u_0 d : Fin 2 → ℝ, d ≠ 0 →
        let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a1, b1], ![a2, b2]]
        let B : Fin 2 → ℝ := ![B1, B2]
        (∀ i : Fin 2, |(A *ᵥ u_0) i| ≤ B i) →
        ¬ ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 2, |(A *ᵥ (u_0 + t • d)) i| ≤ B i)) ∧
    ((∀ (B1 B2 m : ℝ), Real.exp (B1 + 2 * B2) < m →
        ¬ ∃ s : ℝ, BalancedCoupling 1 2 B1 (Real.log m) (Real.log s) ∧
          BalancedCoupling 1 1 B2 (Real.log m) (Real.log s)) ∧
     (∀ (m : ℝ), 0 < m →
        (m * (1 / Real.sqrt m) ^ 2 = 1 ∧ m * (1 / Real.sqrt m) = Real.sqrt m) ∧
        (m * (1 / m) = 1 ∧ m * (1 / m) ^ 2 = 1 / m)) ∧
     (∀ (δ : ℝ), 0 < δ →
        (∀ m : ℝ, 1 / δ < m → 1 / m < δ) ∧
        (∀ m : ℝ, 1 / δ ^ 2 < m → 1 / Real.sqrt m < δ))) ∧
    (∀ (c : ℝ), 0 < c →
      (∀ (δ : ℝ), 0 < δ → ∀ (L : ℕ), c / δ < (L : ℝ) →
        1 - (1 - c / (L : ℝ)) < δ ∧
        (∀ u : ℝ, u ≠ 0 → |(1 + c / (L : ℝ)) * u - u| < δ * |u|)) ∧
      (∀ (δ : ℝ), 0 < δ → ∃ L : ℕ, 1 ≤ L ∧ c < (L : ℝ) ∧
        0 < 1 - c / (L : ℝ) ∧ 1 - c / (L : ℝ) < 1 ∧
        1 - (1 - c / (L : ℝ)) < δ) ∧
      (c < 1 → ∀ (L : ℕ), 1 ≤ L → 0 < 1 - c ∧ 1 - c ≤ (1 - c / (L : ℝ)) ^ L)) ∧
    (∀ (c_max lam_min : ℝ), 0 ≤ c_max → 0 < lam_min → c_max < lam_min →
      let ρ_skip : ℝ := c_max / lam_min
      0 ≤ ρ_skip ∧ ρ_skip < 1 ∧ 0 < 1 - ρ_skip ∧
      (∀ (L : ℕ) (E_coh E_trans : ℕ → ℝ),
        0 < E_coh 0 → 0 ≤ E_trans 0 →
        (∀ ℓ, ℓ < L → lam_min ^ 2 * E_coh ℓ ≤ E_coh (ℓ + 1)) →
        (∀ ℓ, ℓ < L → E_trans (ℓ + 1) ≤ c_max ^ 2 * E_trans ℓ) →
        0 < E_coh L ∧
        E_trans L / E_coh L ≤ ρ_skip ^ (2 * L) * (E_trans 0 / E_coh 0)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 1 ≤ L ∧ ρ_skip ^ (2 * L) < ε)) := by
  have hfloor : ∀ (k : ℕ), 1 ≤ k →
      (0 : ℝ) < 1 / (k : ℝ) ∧
      ccTension (kroneckerAlloc k) = 1 / (k : ℝ) ∧
      (∀ a : Fin k → ℝ, IsCCAlloc a → 1 / (k : ℝ) ≤ ccTension a) ∧
      ccTension (fun _ : Fin k => (0 : ℝ)) < 1 / (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hinv_pos : (0 : ℝ) < 1 / (k : ℝ) := div_pos zero_lt_one hk_pos
    refine ⟨hinv_pos, ?_, ?_, ?_⟩
    · unfold ccTension kroneckerAlloc
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [eq_div_iff hk_pos.ne']
      calc (k : ℝ) * (1 / (k : ℝ)) ^ 2 * (k : ℝ)
          = ((k : ℝ) * (1 / (k : ℝ))) ^ 2 := by ring
        _ = 1 := by rw [mul_one_div_cancel hk_pos.ne', one_pow]
    · intro a ha
      have hex := ccTension_excess_identity hk ha
      have hnn : 0 ≤ ∑ j : Fin k, (a j - 1 / (k : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    · simpa [ccTension] using hinv_pos
  have hcut : ∀ (b B : ℝ), 0 ≤ B →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℝ, ∃ u_inf u_core : ℝ,
        M < |u_inf| ∧ |u_core| ≤ K ∧ BalancedCoupling 0 b B u_inf u_core :=
    fun b B hB => (dimensionless_cut_quarantine_iff 0 b B hB).mp rfl
  have hdefect : ∀ (a1 b1 B1 a2 b2 B2 : ℝ), a1 * b2 - a2 * b1 ≠ 0 →
      (∀ u_m u_s : ℝ, BalancedCoupling a1 b1 B1 u_m u_s →
        BalancedCoupling a2 b2 B2 u_m u_s →
        |u_m| ≤ (|b2| * B1 + |b1| * B2) / |a1 * b2 - a2 * b1| ∧
        |u_s| ≤ (|a2| * B1 + |a1| * B2) / |a1 * b2 - a2 * b1|) ∧
      (∀ u_0 d : Fin 2 → ℝ, d ≠ 0 →
        let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a1, b1], ![a2, b2]]
        let B : Fin 2 → ℝ := ![B1, B2]
        (∀ i : Fin 2, |(A *ᵥ u_0) i| ≤ B i) →
        ¬ ∀ t : ℝ, 0 ≤ t → ∀ i : Fin 2, |(A *ᵥ (u_0 + t • d)) i| ≤ B i) := by
    intro a1 b1 B1 a2 b2 B2 hdet
    refine ⟨fun u_m u_s h1 h2 => cycle_two_path_holonomy_pinning hdet h1 h2, ?_⟩
    intro u_0 d hd A B hu0 hray
    let C : Matrix (Fin 0) (Fin 2) ℝ := 0
    let D : Fin 0 → ℝ := 0
    have hcone := general_dim_kernel_ray_scaling_cone_iff A C B D u_0 d hu0
      (fun j => Fin.elim0 j)
    have hAd : A *ᵥ d = 0 :=
      (hcone.mp (fun t ht => ⟨hray t ht, fun j => Fin.elim0 j⟩)).1
    have h0 : a1 * d 0 + b1 * d 1 = 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hAd 0
    have h1 : a2 * d 0 + b2 * d 1 = 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hAd 1
    have hd0_mul : (a1 * b2 - a2 * b1) * d 0 = 0 := by
      calc (a1 * b2 - a2 * b1) * d 0
          = b2 * (a1 * d 0 + b1 * d 1) - b1 * (a2 * d 0 + b2 * d 1) := by ring
        _ = 0 := by
            rw [h0, h1]
            ring
    have hd1_mul : (a1 * b2 - a2 * b1) * d 1 = 0 := by
      calc (a1 * b2 - a2 * b1) * d 1
          = a1 * (a2 * d 0 + b2 * d 1) - a2 * (a1 * d 0 + b1 * d 1) := by ring
        _ = 0 := by
            rw [h0, h1]
            ring
    have hd0 : d 0 = 0 := (mul_eq_zero.mp hd0_mul).resolve_left hdet
    have hd1 : d 1 = 0 := (mul_eq_zero.mp hd1_mul).resolve_left hdet
    apply hd
    ext i
    fin_cases i
    · exact hd0
    · exact hd1
  have hwidth :
      (∀ (B1 B2 m : ℝ), Real.exp (B1 + 2 * B2) < m →
        ¬ ∃ s : ℝ, BalancedCoupling 1 2 B1 (Real.log m) (Real.log s) ∧
          BalancedCoupling 1 1 B2 (Real.log m) (Real.log s)) ∧
      (∀ (m : ℝ), 0 < m →
        (m * (1 / Real.sqrt m) ^ 2 = 1 ∧ m * (1 / Real.sqrt m) = Real.sqrt m) ∧
        (m * (1 / m) = 1 ∧ m * (1 / m) ^ 2 = 1 / m)) ∧
      (∀ (δ : ℝ), 0 < δ →
        (∀ m : ℝ, 1 / δ < m → 1 / m < δ) ∧
        (∀ m : ℝ, 1 / δ ^ 2 < m → 1 / Real.sqrt m < δ)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro B1 B2 m hm ⟨s, hvar, hmf⟩
      have hlog_gt : B1 + 2 * B2 < Real.log m := by
        have h := Real.log_lt_log (Real.exp_pos _) hm
        rwa [Real.log_exp] at h
      have hpin := (cycle_two_path_holonomy_pinning
        (by norm_num : (1 : ℝ) * 1 - 1 * 2 ≠ 0) hvar hmf).1
      have habs2 : |(2 : ℝ)| = 2 := by norm_num
      have hden1 : |(1 : ℝ) * 1 - 1 * 2| = 1 := by norm_num
      rw [abs_one, habs2, hden1, one_mul, div_one] at hpin
      linarith [le_abs_self (Real.log m)]
    · intro m hm
      have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
      have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
      refine ⟨⟨?_, ?_⟩, ⟨mul_one_div_cancel hm.ne', ?_⟩⟩
      · rw [div_pow, one_pow, hsq, mul_one_div_cancel hm.ne']
      · rw [eq_comm]
        calc Real.sqrt m = Real.sqrt m * (Real.sqrt m / Real.sqrt m) := by
              rw [div_self hsqrt_pos.ne', mul_one]
          _ = Real.sqrt m ^ 2 * (1 / Real.sqrt m) := by ring
          _ = m * (1 / Real.sqrt m) := by rw [hsq]
      · rw [eq_div_iff hm.ne']
        calc m * (1 / m) ^ 2 * m = (m * (1 / m)) ^ 2 := by ring
          _ = 1 := by rw [mul_one_div_cancel hm.ne', one_pow]
    · intro δ hδ
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · have hm_pos : 0 < m := lt_trans (div_pos zero_lt_one hδ) hm
        have h1 : 1 < m * δ := (div_lt_iff₀ hδ).mp hm
        exact (div_lt_iff₀ hm_pos).mpr (by linarith [show δ * m = m * δ by ring])
      · have hm_pos : 0 < m := lt_trans (div_pos zero_lt_one (sq_pos_of_pos hδ)) hm
        have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
        have h1 : 1 < m * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hm
        rw [div_lt_iff₀ hsqrt_pos]
        by_contra hle
        push Not at hle
        have hprod := mul_le_mul hle hle (mul_pos hδ hsqrt_pos).le zero_le_one
        have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
        rw [show (δ * Real.sqrt m) * (δ * Real.sqrt m) =
            Real.sqrt m ^ 2 * δ ^ 2 by ring, hsq] at hprod
        linarith
  have hdepth_deg : ∀ (c : ℝ), 0 < c →
      (∀ (δ : ℝ), 0 < δ → ∀ (L : ℕ), c / δ < (L : ℝ) →
        1 - (1 - c / (L : ℝ)) < δ ∧
        (∀ u : ℝ, u ≠ 0 → |(1 + c / (L : ℝ)) * u - u| < δ * |u|)) ∧
      (∀ (δ : ℝ), 0 < δ → ∃ L : ℕ, 1 ≤ L ∧ c < (L : ℝ) ∧
        0 < 1 - c / (L : ℝ) ∧ 1 - c / (L : ℝ) < 1 ∧
        1 - (1 - c / (L : ℝ)) < δ) ∧
      (c < 1 → ∀ (L : ℕ), 1 ≤ L → 0 < 1 - c ∧ 1 - c ≤ (1 - c / (L : ℝ)) ^ L) := by
    intro c hc
    have hstep_gap : ∀ (δ : ℝ), 0 < δ → ∀ (L : ℕ), c / δ < (L : ℝ) →
        c / (L : ℝ) < δ := by
      intro δ hδ L hcd
      have hL_pos : 0 < (L : ℝ) := lt_trans (div_pos hc hδ) hcd
      have h1 : c < (L : ℝ) * δ := (div_lt_iff₀ hδ).mp hcd
      exact (div_lt_iff₀ hL_pos).mpr (by linarith [show δ * (L : ℝ) = (L : ℝ) * δ by ring])
    refine ⟨?_, ?_, ?_⟩
    · intro δ hδ L hcd
      have hL_pos : 0 < (L : ℝ) := lt_trans (div_pos hc hδ) hcd
      have hcL : c / (L : ℝ) < δ := hstep_gap δ hδ L hcd
      refine ⟨by linarith, fun u hu => ?_⟩
      have hsub : (1 + c / (L : ℝ)) * u - u = (c / (L : ℝ)) * u := by ring
      rw [hsub, abs_mul, abs_of_pos (div_pos hc hL_pos)]
      exact mul_lt_mul_of_pos_right hcL (abs_pos.mpr hu)
    · intro δ hδ
      let L : ℕ := Nat.ceil (max c (c / δ)) + 1
      have hceil : max c (c / δ) ≤ (Nat.ceil (max c (c / δ)) : ℝ) := Nat.le_ceil _
      have hL_cast : (L : ℝ) = (Nat.ceil (max c (c / δ)) : ℝ) + 1 := by
        dsimp [L]
        push_cast
        rfl
      have hL_gt_c : c < (L : ℝ) := by linarith [le_max_left c (c / δ)]
      have hL_gt_cd : c / δ < (L : ℝ) := by linarith [le_max_right c (c / δ)]
      have hL_pos : 0 < (L : ℝ) := lt_trans hc hL_gt_c
      have hcL_lt1 : c / (L : ℝ) < 1 := (div_lt_one hL_pos).mpr hL_gt_c
      have hcL_pos : 0 < c / (L : ℝ) := div_pos hc hL_pos
      have hcL_ltδ : c / (L : ℝ) < δ := hstep_gap δ hδ L hL_gt_cd
      exact ⟨L, Nat.succ_pos _, hL_gt_c, by linarith, by linarith, by linarith⟩
    · intro hc1 L hL
      have hL_pos : 0 < (L : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
      have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
      have hcL_le1 : c / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (by linarith)
      have hbern : 1 + (L : ℝ) * (-(c / (L : ℝ))) ≤ (1 + -(c / (L : ℝ))) ^ L :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(c / (L : ℝ))) L
      have heq1 : 1 + (L : ℝ) * (-(c / (L : ℝ))) = 1 - c := by
        rw [mul_neg, mul_div_cancel₀ c hL_pos.ne']
        ring
      have heq2 : 1 + -(c / (L : ℝ)) = 1 - c / (L : ℝ) := by ring
      rw [heq1, heq2] at hbern
      exact ⟨by linarith, hbern⟩
  have hdepth_skip : ∀ (c_max lam_min : ℝ), 0 ≤ c_max → 0 < lam_min → c_max < lam_min →
      let ρ_skip : ℝ := c_max / lam_min
      0 ≤ ρ_skip ∧ ρ_skip < 1 ∧ 0 < 1 - ρ_skip ∧
      (∀ (L : ℕ) (E_coh E_trans : ℕ → ℝ),
        0 < E_coh 0 → 0 ≤ E_trans 0 →
        (∀ ℓ, ℓ < L → lam_min ^ 2 * E_coh ℓ ≤ E_coh (ℓ + 1)) →
        (∀ ℓ, ℓ < L → E_trans (ℓ + 1) ≤ c_max ^ 2 * E_trans ℓ) →
        0 < E_coh L ∧
        E_trans L / E_coh L ≤ ρ_skip ^ (2 * L) * (E_trans 0 / E_coh 0)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 1 ≤ L ∧ ρ_skip ^ (2 * L) < ε) := by
    intro c_max lam_min hc_nn hlam hdom ρ_skip
    have hρ_nn : 0 ≤ ρ_skip := div_nonneg hc_nn hlam.le
    have hρ_lt : ρ_skip < 1 := (div_lt_one hlam).mpr hdom
    refine ⟨hρ_nn, hρ_lt, by linarith, ?_, ?_⟩
    · intro L E_coh E_trans hEc0 hEt0 hcoh htrans
      have hind : ∀ k : ℕ, k ≤ L →
          lam_min ^ (2 * k) * E_coh 0 ≤ E_coh k ∧
          E_trans k ≤ c_max ^ (2 * k) * E_trans 0 := by
        intro k
        induction k with
        | zero =>
          intro _
          simp
        | succ k ih =>
          intro hkL
          have hk : k < L := Nat.lt_of_succ_le hkL
          obtain ⟨hEc_k, hEt_k⟩ := ih (Nat.le_of_lt hk)
          refine ⟨?_, ?_⟩
          · calc lam_min ^ (2 * (k + 1)) * E_coh 0
                = lam_min ^ 2 * (lam_min ^ (2 * k) * E_coh 0) := by
                  rw [mul_add, mul_one, pow_add]
                  ring
              _ ≤ lam_min ^ 2 * E_coh k := mul_le_mul_of_nonneg_left hEc_k (sq_nonneg _)
              _ ≤ E_coh (k + 1) := hcoh k hk
          · calc E_trans (k + 1) ≤ c_max ^ 2 * E_trans k := htrans k hk
              _ ≤ c_max ^ 2 * (c_max ^ (2 * k) * E_trans 0) :=
                  mul_le_mul_of_nonneg_left hEt_k (sq_nonneg _)
              _ = c_max ^ (2 * (k + 1)) * E_trans 0 := by
                  rw [mul_add, mul_one, pow_add]
                  ring
      obtain ⟨hEc_lo, hEt_hi⟩ := hind L le_rfl
      have hden : 0 < lam_min ^ (2 * L) * E_coh 0 := mul_pos (pow_pos hlam _) hEc0
      have hEcL : 0 < E_coh L := lt_of_lt_of_le hden hEc_lo
      refine ⟨hEcL, ?_⟩
      calc E_trans L / E_coh L
          ≤ (c_max ^ (2 * L) * E_trans 0) / E_coh L :=
            div_le_div_of_nonneg_right hEt_hi hEcL.le
        _ ≤ (c_max ^ (2 * L) * E_trans 0) / (lam_min ^ (2 * L) * E_coh 0) :=
            div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hc_nn _) hEt0) hden hEc_lo
        _ = ρ_skip ^ (2 * L) * (E_trans 0 / E_coh 0) := by
            dsimp [ρ_skip]
            rw [div_pow, div_mul_div_comm]
    · intro ε hε
      by_cases hρ0 : ρ_skip = 0
      · refine ⟨1, le_rfl, ?_⟩
        rw [hρ0]
        simpa using hε
      · have hρp : 0 < ρ_skip := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
        let s : ℝ := 1 / ρ_skip - 1
        have hs_pos : 0 < s := by
          have h1 : 1 < 1 / ρ_skip := (lt_div_iff₀ hρp).mpr (by linarith)
          dsimp [s]
          linarith
        let L : ℕ := Nat.ceil (1 / (ε * s)) + 1
        have hL_ge : 1 / (ε * s) < (L : ℝ) := by
          have hceil : 1 / (ε * s) ≤ (Nat.ceil (1 / (ε * s)) : ℝ) := Nat.le_ceil _
          dsimp [L]
          push_cast
          linarith
        have hbern : 1 + (L : ℝ) * s ≤ (1 + s) ^ L :=
          one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ s) L
        have hinv_eq : (1 + s) ^ L = 1 / ρ_skip ^ L := by
          have h1s : 1 + s = 1 / ρ_skip := by
            dsimp [s]
            ring
          rw [h1s, div_pow, one_pow]
        rw [hinv_eq] at hbern
        have h1_lt : 1 / ε < (L : ℝ) * s := by
          have hmul : 1 < (L : ℝ) * (ε * s) :=
            (div_lt_iff₀ (mul_pos hε hs_pos)).mp hL_ge
          exact (div_lt_iff₀ hε).mpr
            (by linarith [show (L : ℝ) * s * ε = (L : ℝ) * (ε * s) by ring])
        have hinv_lt : 1 / ε < 1 / ρ_skip ^ L := by linarith
        have hρL_pos : 0 < ρ_skip ^ L := pow_pos hρp L
        have hρL_lt : ρ_skip ^ L < ε := by
          have hmul : 1 / ε * ρ_skip ^ L < 1 := (lt_div_iff₀ hρL_pos).mp hinv_lt
          have hmul2 : ρ_skip ^ L / ε < 1 := by
            rwa [show 1 / ε * ρ_skip ^ L = ρ_skip ^ L / ε by ring] at hmul
          exact (div_lt_one hε).mp hmul2
        have hρ2L_le : ρ_skip ^ (2 * L) ≤ ρ_skip ^ L := by
          rw [two_mul, pow_add]
          have hpow_le1 : ρ_skip ^ L ≤ 1 := pow_le_one₀ hρ_nn hρ_lt.le
          calc ρ_skip ^ L * ρ_skip ^ L ≤ ρ_skip ^ L * 1 :=
                mul_le_mul_of_nonneg_left hpow_le1 hρL_pos.le
            _ = ρ_skip ^ L := mul_one _
        exact ⟨L, Nat.succ_pos _, lt_of_le_of_lt hρ2L_le hρL_lt⟩
  exact ⟨hfloor, hcut, hdefect, hwidth, hdepth_deg, hdepth_skip⟩

end
end
end Paper.Chapters.Ch18_LimitPurgedCalculus.ScalingRigidityQuarantine
