module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.LimitPurged.ContinuumSeparationCore
public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch18_LimitPurgedCalculus.DiscreteContinuousSeparation

Chapter 19 theorem establishing single-link continuum contamination, ReLU kink zero-radius
collapse, `d`-link exponential blowup, depth-`L` compositional Taylor remainder collapse
(`cor:part5-compositional-taylor-collapse`), `M = 0` discrete-core scale invariance, and a
concrete `O(1)` separation witness.
-/

namespace Paper.Chapters.Ch18_LimitPurgedCalculus.DiscreteContinuousSeparation

open scoped BigOperators
open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.LimitPurged.ContinuumSeparationCore

export Paper.Library.LimitPurged.ContinuumSeparationCore
  (cumLip compRem compMap compLin)

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 5.2 (Single-Link Continuum Contamination and Discrete–Continuous Separation)**. -/
theorem discrete_continuous_separation :
    (∀ (a M δ : ℝ), 0 ≤ M → 0 < δ →
      ∃ z : ℝ, |z| ≤ δ ∧ |relu z - a * z| > M * z ^ 2) ∧
    ((∀ (α M Δ r T : ℝ), 0 < α → 0 < M → 0 < Δ → 0 < r →
      α * r ^ 2 - M * r ^ 3 > 0 → Δ / (α * r ^ 2) ≤ T →
      r < α / M ∧ Δ * M ^ 2 / α ^ 3 < T) ∧
     (∀ (α M Δ r0 rd Td : ℝ) (d : ℕ), 0 < α → 0 < M → 0 < Δ → 0 < r0 → 0 < rd →
      rd ≤ (α / M) ^ d * r0 → Δ / (α * rd ^ 2) ≤ Td →
      Δ / (α * r0 ^ 2) * (M / α) ^ (2 * d) ≤ Td)) ∧
    (∀ (α Δ r0 : ℝ), 0 < α → 0 < Δ → 0 < r0 →
      (∀ r > 0, 0 < α * r ^ 2 - 0 * r ^ 3) ∧
      (∃ T : ℝ, T = Δ / (α * r0 ^ 2) ∧ 0 < T)) :=
  ⟨relu_kink_zero_radius_collapse,
    ⟨single_link_cubic_blowup, d_link_exponential_cascade⟩,
    closed_discrete_core_scale_invariance⟩

/-- Concrete `O(1)` separation witness at `α = 1`, `M = 100`, `Δ = 1`, `r0 = 1`, `d = 3`. -/
theorem concrete_separation_contamination_witness :
    (∀ r T : ℝ, 0 < r → 1 * r ^ 2 - 100 * r ^ 3 > 0 → 1 / (1 * r ^ 2) ≤ T →
      r < 1 / 100 ∧ 10000 < T) ∧
    (∀ r3 T3 : ℝ, 0 < r3 → r3 ≤ (1 / 100 : ℝ) ^ 3 * 1 → 1 / (1 * r3 ^ 2) ≤ T3 →
      (10 : ℝ) ^ 12 ≤ T3) ∧
    ((1 : ℝ) / (1 * (1 : ℝ) ^ 2) = 1 ∧
      ∀ r : ℝ, 0 < r → 0 < (1 : ℝ) * r ^ 2 - 0 * r ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r T hr hnet hT
    have ⟨hr_lt, hT_lt⟩ := single_link_cubic_blowup 1 100 1 r T
      (by norm_num) (by norm_num) (by norm_num) hr hnet hT
    have hval : (1 : ℝ) * 100 ^ 2 / 1 ^ 3 = 10000 := by norm_num
    rw [hval] at hT_lt
    exact ⟨hr_lt, hT_lt⟩
  · intro r3 T3 hr3 hred hT3
    have hT3_le := d_link_exponential_cascade 1 100 1 1 r3 T3 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr3 hred hT3
    have hval : (1 : ℝ) / (1 * (1 : ℝ) ^ 2) * (100 / 1) ^ (2 * 3) = (10 : ℝ) ^ 12 := by norm_num
    rw [hval] at hT3_le
    exact hT3_le
  · refine ⟨by norm_num, ?_⟩
    exact (closed_discrete_core_scale_invariance 1 1 1
      (by norm_num) (by norm_num) (by norm_num)).1

/-- **Compositional Depth-`L` Taylor Remainder Collapse** (Corollary
`cor:part5-compositional-taylor-collapse`): exact closed sum for `K̃_L`, uniform geometric
and unit-gain lower bounds, trust-radius collapse, step explosion, normed-space induction,
and zero-remainder scale-invariance contrast. -/
theorem composed_layer_cubic_remainder_cascade
    (G K : ℕ → ℝ) (G₀ K₀ α Δ r0 : ℝ) (L : ℕ)
    (hL : 1 ≤ L) (hG0 : 1 ≤ G₀) (hK0 : 0 < K₀)
    (hα : 0 < α) (hΔ : 0 < Δ) (hr0 : 0 < r0)
    (hG : ∀ ℓ < L, G₀ ≤ G ℓ) (hK : ∀ ℓ < L, K₀ ≤ K ℓ) :
    (compRem G K L = ∑ j : Fin L,
      (∏ s ∈ Finset.univ.filter (fun s : Fin L => j < s), G s.val) *
        K j.val * (cumLip G j.val) ^ 2) ∧
    (K₀ * G₀ ^ (2 * (L - 1)) ≤ compRem G K L ∧
      (L : ℝ) * K₀ ≤ compRem G K L ∧
      (1 < G₀ → K₀ * G₀ ^ (L - 1) * ((G₀ ^ L - 1) / (G₀ - 1)) ≤ compRem G K L)) ∧
    (∀ (rL TL : ℝ), 0 < rL →
      α * rL ^ 2 - compRem G K L * rL ^ 3 > 0 → Δ / (α * rL ^ 2) ≤ TL →
      rL < α / compRem G K L ∧
      α / compRem G K L ≤ α / (K₀ * G₀ ^ (2 * (L - 1))) ∧
      (Δ * K₀ ^ 2 / α ^ 3) * G₀ ^ (4 * (L - 1)) < TL) ∧
    (∀ (E : ℕ → Type) [∀ ℓ, SeminormedAddCommGroup (E ℓ)] [∀ ℓ, NormedSpace ℝ (E ℓ)]
        (f : ∀ ℓ, E ℓ → E (ℓ + 1)) (Df : ∀ ℓ, E ℓ → E ℓ →ₗ[ℝ] E (ℓ + 1)),
      (∀ ℓ < L, ∀ x y : E ℓ, ‖f ℓ y - f ℓ x‖ ≤ G ℓ * ‖y - x‖) →
      (∀ ℓ < L, ∀ x v : E ℓ, ‖Df ℓ x v‖ ≤ G ℓ * ‖v‖) →
      (∀ ℓ < L, ∀ x y : E ℓ, ‖f ℓ y - f ℓ x - Df ℓ x (y - x)‖ ≤ K ℓ * ‖y - x‖ ^ 2) →
      (∀ x u : E 0, ‖compMap E f L (x + u) - compMap E f L x‖ ≤ cumLip G L * ‖u‖) ∧
      (∀ x u : E 0,
        ‖compMap E f L (x + u) - compMap E f L x - compLin E f Df L x u‖ ≤
          compRem G K L * ‖u‖ ^ 2)) ∧
    ((∀ Kz : ℕ → ℝ, (∀ s < L, Kz s = 0) → compRem G Kz L = 0) ∧
      ((∀ r > 0, 0 < α * r ^ 2 - 0 * r ^ 3) ∧
        (∃ T : ℝ, T = Δ / (α * r0 ^ 2) ∧ 0 < T))) :=
  Paper.Library.LimitPurged.ContinuumSeparationCore.composed_layer_cubic_remainder_cascade
    G K G₀ K₀ α Δ r0 L hL hG0 hK0 hα hΔ hr0 hG hK

/-! ## Finite-Cutoff `(M2)` Extension & Periodic-Wave Exclusion (`Def. 1.1(3)`) -/

/-- Explicit finite-cutoff localization extension of `(M2)` (`OrderKJetMotherWavelet`),
certifying an explicit finite radius `Z_cut ≥ Z_tail` at which `φ_tail Z_cut ≤ ε_cut < κ_wave`
without any `|z| → ∞` limit. -/
structure FiniteCutoffJetMotherWavelet extends OrderKJetMotherWavelet where
  Z_cut : ℝ
  ε_cut : ℝ
  hZ_cut : Z_tail ≤ Z_cut
  hε_cut_nn : 0 ≤ ε_cut
  hε_cut_lt : ε_cut < κ_wave
  hφ_at_cut : φ_tail Z_cut ≤ ε_cut

/-- Uniform finite-cutoff tail bound projecting every field of `FiniteCutoffJetMotherWavelet`. -/
theorem FiniteCutoffJetMotherWavelet.tail_le_eps_cut (W : FiniteCutoffJetMotherWavelet) :
    W.Z_tail ≤ W.Z_cut ∧ 0 ≤ W.ε_cut ∧ W.ε_cut < W.κ_wave ∧
      ∀ z : ℝ, W.Z_cut ≤ |z| → |jetK W.σ W.h W.k_star z| ≤ W.ε_cut :=
  ⟨W.hZ_cut, W.hε_cut_nn, W.hε_cut_lt, fun z hz =>
    ((W.htail_localized z (W.hZ_cut.trans hz)).trans (W.hφ_anti W.hZ_cut hz)).trans W.hφ_at_cut⟩

/-- Concrete non-vacuous `FiniteCutoffJetMotherWavelet` witness instantiating `bSpline1Order2Witness`. -/
def bSpline1FiniteCutoffWitness : FiniteCutoffJetMotherWavelet where
  toOrderKJetMotherWavelet := bSpline1Order2Witness
  Z_cut := 3 / 2
  ε_cut := 0
  hZ_cut := le_rfl
  hε_cut_nn := le_rfl
  hε_cut_lt := by norm_num [bSpline1Order2Witness]
  hφ_at_cut := le_rfl

/-- Non-vacuity check for `bSpline1FiniteCutoffWitness`. -/
theorem bSpline1_finiteCutoff_nonvacuity :
    bSpline1FiniteCutoffWitness.Z_tail ≤ bSpline1FiniteCutoffWitness.Z_cut ∧
      0 ≤ bSpline1FiniteCutoffWitness.ε_cut ∧
      bSpline1FiniteCutoffWitness.ε_cut < bSpline1FiniteCutoffWitness.κ_wave ∧
      ∀ z : ℝ, (3 / 2 : ℝ) ≤ |z| →
        |jetK bSpline1FiniteCutoffWitness.σ bSpline1FiniteCutoffWitness.h
          bSpline1FiniteCutoffWitness.k_star z| ≤ 0 :=
  bSpline1FiniteCutoffWitness.tail_le_eps_cut

/-- **Periodic-Wave Refutation of Finite-Cutoff `(M2)`**: any `p`-periodic (`0 < p`) wave with
persistent discrete `k`-jet amplitude `κ₀ > 0` along `z₀ + n * p` cannot admit a finite-cutoff
tail envelope `(Z_tail, Z_cut, ε_cut, φ_tail)` with `φ_tail Z_cut ≤ ε_cut < κ₀`. -/
theorem periodic_wave_refutes_finite_cutoff_m2
    (σ φ_tail : ℝ → ℝ) {h p z₀ κ₀ Z_tail Z_cut ε_cut : ℝ} {k : ℕ}
    (hp : 0 < p) (hZ_cut : Z_tail ≤ Z_cut) (hφ_at_cut : φ_tail Z_cut ≤ ε_cut) (hε_lt : ε_cut < κ₀)
    (hφ_anti : ∀ ⦃a b : ℝ⦄, Z_tail ≤ a → a ≤ b → φ_tail b ≤ φ_tail a)
    (hosc : ∀ n : ℕ, κ₀ ≤ |jetK σ h k (z₀ + (n : ℝ) * p)|)
    (htail : ∀ z : ℝ, Z_tail ≤ |z| → |jetK σ h k z| ≤ φ_tail |z|) : False := by
  let n : ℕ := (⌊(Z_cut - z₀) / p⌋ + 1).toNat
  have hn : (Z_cut - z₀) / p < (n : ℝ) := by
    have h1 : (Z_cut - z₀) / p < ((⌊(Z_cut - z₀) / p⌋ + 1 : ℤ) : ℝ) := by
      push_cast; exact Int.lt_floor_add_one _
    have h2 : (⌊(Z_cut - z₀) / p⌋ + 1 : ℤ) ≤ (n : ℤ) := Int.self_le_toNat _
    exact lt_of_lt_of_le h1 (by exact_mod_cast h2)
  have hz_ge : Z_cut ≤ z₀ + (n : ℝ) * p := by
    have hmul := (div_lt_iff₀ hp).mp hn
    linarith
  have habs_ge : Z_cut ≤ |z₀ + (n : ℝ) * p| := hz_ge.trans (le_abs_self _)
  have h1 : κ₀ ≤ |jetK σ h k (z₀ + (n : ℝ) * p)| := hosc n
  have h2 : |jetK σ h k (z₀ + (n : ℝ) * p)| ≤ φ_tail |z₀ + (n : ℝ) * p| :=
    htail _ (hZ_cut.trans habs_ge)
  have h3 : φ_tail |z₀ + (n : ℝ) * p| ≤ φ_tail Z_cut := hφ_anti hZ_cut habs_ge
  linarith

/-- Concrete `2 * h`-periodic piecewise-linear triangle wave (pure `Int.floor` + `abs`, zero trig). -/
def triangleWave (h z : ℝ) : ℝ := |z / h - 2 * (⌊(z / h + 1) / 2⌋ : ℝ)|

/-- `triangleWave h` is strictly `2 * h`-periodic for every `h > 0`. -/
theorem triangleWave_periodic {h : ℝ} (hh : 0 < h) (z : ℝ) :
    triangleWave h (z + 2 * h) = triangleWave h z := by
  unfold triangleWave
  have hdiv : (z + 2 * h) / h = z / h + 2 := by field_simp [hh.ne']
  have harg : (z / h + 2 + 1) / 2 = (z / h + 1) / 2 + 1 := by ring
  rw [hdiv, harg, Int.floor_add_one]
  push_cast
  ring_nf

/-- Concrete `2 * h`-periodic triangle-wave refutation of finite-cutoff `(M2)` at `k = 2`. -/
theorem triangleWave_periodic_refutes_finite_cutoff_m2
    {h Z_tail Z_cut ε_cut : ℝ} (hh : 0 < h) (φ_tail : ℝ → ℝ)
    (hZ_cut : Z_tail ≤ Z_cut) (hφ_at_cut : φ_tail Z_cut ≤ ε_cut) (hε_lt : ε_cut < 2)
    (hφ_anti : ∀ ⦃a b : ℝ⦄, Z_tail ≤ a → a ≤ b → φ_tail b ≤ φ_tail a)
    (htail : ∀ z : ℝ, Z_tail ≤ |z| → |jetK (triangleWave h) h 2 z| ≤ φ_tail |z|) : False := by
  have heval_even : ∀ m : ℕ, triangleWave h ((2 * (m : ℝ)) * h) = 0 := fun m => by
    unfold triangleWave
    have h1 : (2 * (m : ℝ)) * h / h = 2 * (m : ℝ) := by field_simp [hh.ne']
    have h2 : (2 * (m : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 := by ring
    have hfl : ⌊(m : ℝ) + (1 / 2 : ℝ)⌋ = (m : ℤ) := by
      rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
    rw [h1, h2, hfl]; push_cast; simp
  have heval_odd : ∀ m : ℕ, triangleWave h ((2 * (m : ℝ) + 1) * h) = 1 := fun m => by
    unfold triangleWave
    have h1 : (2 * (m : ℝ) + 1) * h / h = 2 * (m : ℝ) + 1 := by field_simp [hh.ne']
    have h2 : (2 * (m : ℝ) + 1 + 1) / 2 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    have hfl : ⌊((m + 1 : ℕ) : ℝ)⌋ = ((m + 1 : ℕ) : ℤ) := Int.floor_natCast (m + 1)
    rw [h1, h2, hfl]; push_cast
    rw [show 2 * (m : ℝ) + 1 - 2 * ((m : ℝ) + 1) = -1 by ring]; norm_num
  refine periodic_wave_refutes_finite_cutoff_m2 (triangleWave h) φ_tail (h := h) (p := 2 * h)
    (z₀ := 0) (κ₀ := 2) (k := 2) (by linarith) hZ_cut hφ_at_cut hε_lt hφ_anti (fun n => ?_) htail
  have hjet : jetK (triangleWave h) h 2 (0 + (n : ℝ) * (2 * h)) = -2 := by
    simp only [jetK]
    rw [show 0 + (n : ℝ) * (2 * h) + h + h = (2 * ((n + 1 : ℕ) : ℝ)) * h by push_cast; ring,
      show 0 + (n : ℝ) * (2 * h) + h = (2 * (n : ℝ) + 1) * h by ring,
      show 0 + (n : ℝ) * (2 * h) = (2 * (n : ℝ)) * h by ring,
      heval_even (n + 1), heval_odd n, heval_even n]
    norm_num
  rw [hjet]; norm_num

end
end
end Paper.Chapters.Ch18_LimitPurgedCalculus.DiscreteContinuousSeparation
