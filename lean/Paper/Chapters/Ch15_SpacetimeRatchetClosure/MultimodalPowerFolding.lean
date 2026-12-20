module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.GramLoewner
public import Paper.Library.CoherentFitting.SpacetimeClosure.MultimodalHypercubeCore
public import Paper.Library.CoherentFitting.SpacetimeClosure.NoisyHypercubeBessel
public import Paper.Chapters.Ch07_MotherWavelets.GeluMishActivations

/-! # `Paper.Chapters.Ch15_SpacetimeRatchetClosure.MultimodalPowerFolding`
Limit-free second-jet power amplification (both exact affine-secant and noisy `x_perp ≠ 0` curved
two-point finite-scale secant-cone `θ_curv |u|` versions), exponential valley folding, rank-1 Gram
floor, Era-1 coarse self-quenching handoff, and concrete `silu` activation witness on `2^P`. -/

@[expose] public section
namespace Paper.Chapters.Ch15_SpacetimeRatchetClosure.MultimodalPowerFolding

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet (symSecant jet2)
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner (gram RelLower quadForm quadForm_gram_eq_sum_sq)
open Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet (unitRamp)
open Paper.Library.CoherentFitting.SpacetimeClosure.MultimodalHypercubeCore
open Paper.Library.CoherentFitting.SpacetimeClosure.NoisyHypercubeBessel
open Paper.Chapters.Ch07_MotherWavelets.QuasiMonotoneWavelet (silu)
open Paper.Chapters.Ch07_MotherWavelets.GeluMishActivations (silu_symSecant_two_point_quad_and_even_bounds)

export Paper.Library.CoherentFitting.SpacetimeClosure.MultimodalHypercubeCore
  (hypercubeSign hypercubePocket hypercubeLogisticLoss hypercubeCovDiff secantGradStep
   foldedHypercubeNet)

noncomputable section
set_option autoImplicit false

/-- Full class-balanced noisy symmetric-secant negative-gradient step over `(ε, k)`. -/
def noisySecantGradStep (σ : ℝ → ℝ) (h z₂ η w₂ : ℝ) {d P M : ℕ}
    (U : Matrix (Fin d) (Fin P) ℝ) (r₀ : ℝ) (x_perp : Fin M → Fin d → ℝ)
    (w : Fin d → ℝ) : Fin d → ℝ :=
  fun i => w i + (1 / 4) * η * w₂ *
    ((∑ k : Fin M, ∑ ε : Fin P → Bool,
      symSecant σ h (z₂ + w ⬝ᵥ (hypercubePocket U r₀ ε + x_perp k)) *
        (hypercubePocket U r₀ ε + x_perp k) i) / ((2 : ℝ) ^ P * (M : ℝ)) -
     (∑ k : Fin M, symSecant σ h (z₂ + w ⬝ᵥ x_perp k) * x_perp k i) / (M : ℝ))

/-- At `M = 1` and `x_perp = 0`, `noisySecantGradStep` reduces identically to `secantGradStep`. -/
lemma noisySecantGradStep_eq_secantGradStep_of_zero (σ : ℝ → ℝ) (h z₂ η w₂ : ℝ) {d P : ℕ}
    (U : Matrix (Fin d) (Fin P) ℝ) (r₀ : ℝ) (w : Fin d → ℝ) :
    noisySecantGradStep σ h z₂ η w₂ U r₀ (fun (_ : Fin 1) => (0 : Fin d → ℝ)) w =
      secantGradStep σ h z₂ η w₂ U r₀ w := by
  ext i; simp [noisySecantGradStep, secantGradStep]

/-! ## Part 1 — Exact ReLU Second-Jet Curvature & Rank-1 Gram Floor -/

/-- Exact affine second-jet secant curvature law for `unitRamp` at `z₂ = 0` on `|u| ≤ h`. -/
theorem relu_symSecant_exact_second_jet_curvature {h u : ℝ} (hh : 0 < h) (hu : |u| ≤ h) :
    let c₂ : ℝ := 1 / (2 * h)
    0 < c₂ ∧ c₂ = jet2 unitRamp h 0 / (2 * h ^ 2) ∧ symSecant unitRamp h u = 1 / 2 + c₂ * u ∧
      symSecant unitRamp h u - symSecant unitRamp h 0 = c₂ * u ∧
      (unitRamp u + unitRamp (-u)) / 2 - unitRamp 0 = |u| / 2 ∧
      u ^ 2 / (2 * h) ≤ |u| / 2 ∧ u ^ 2 / (2 * h) ≤ (unitRamp u + unitRamp (-u)) / 2 - unitRamp 0 := by
  intro c₂; obtain ⟨hlo, hhi⟩ := abs_le.mp hu
  have hjet : jet2 unitRamp h 0 = h := by
    simp only [jet2, unitRamp, zero_add, zero_sub, max_eq_left hh.le, max_eq_right (le_refl (0 : ℝ)), max_eq_right (by linarith : -h ≤ 0)]; ring
  have hsec : symSecant unitRamp h u = 1 / 2 + c₂ * u := by
    simp only [symSecant, unitRamp, max_eq_left (by linarith : 0 ≤ u + h), max_eq_right (by linarith : u - h ≤ 0)]; dsimp [c₂]; field_simp [hh.ne']; ring
  have hsec0 : symSecant unitRamp h 0 = 1 / 2 := by
    simp only [symSecant, unitRamp, zero_add, zero_sub, max_eq_left hh.le, max_eq_right (by linarith : -h ≤ 0)]; field_simp [hh.ne']; ring
  have heven : (unitRamp u + unitRamp (-u)) / 2 - unitRamp 0 = |u| / 2 := by
    unfold unitRamp; rcases le_or_gt 0 u with h0 | h0
    · simp [max_eq_left h0, max_eq_right (by linarith : -u ≤ 0), abs_of_nonneg h0]
    · simp [max_eq_right h0.le, max_eq_left (by linarith : 0 ≤ -u), abs_of_neg h0]
  have hquad : u ^ 2 / (2 * h) ≤ |u| / 2 := by rw [← sq_abs u, sq, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith [abs_nonneg u]
  exact ⟨by dsimp [c₂]; positivity, by rw [hjet]; dsimp [c₂]; field_simp [hh.ne'], hsec, by linarith, heven, hquad, heven ▸ hquad⟩

/-- Rank-1 Gram Loewner floor `RelLower 1 (gram H1_fold) (μ_fold ^ 2)` (`σ_min(H1_fold) ≥ |μ_fold|`). -/
theorem foldedHypercubeNet_rank1_gram_floor {m_f : ℕ} (H1_fold : Matrix (Fin m_f) (Fin 1) ℝ)
    {μ_fold : ℝ} (hnorm : μ_fold ^ 2 ≤ vecNormSq (fun i => H1_fold i 0)) :
    RelLower (1 : Matrix (Fin 1) (Fin 1) ℝ) (gram H1_fold) (μ_fold ^ 2) := by
  intro u; rw [show quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) u = (u 0) ^ 2 by simp only [quadForm, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]; ring, quadForm_gram_eq_sum_sq,
    show ∑ i : Fin m_f, (H1_fold *ᵥ u) i ^ 2 = vecNormSq (fun i => H1_fold i 0) * (u 0) ^ 2 by
      unfold vecNormSq; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one]; ring]
  exact mul_le_mul_of_nonneg_right hnorm (sq_nonneg (u 0))

/-! ## Part 2 — Zero Centroid, `log 2` Linear Failure & Positive `U`-Contrast -/

/-- Vanishing centroid, universal `log 2` affine loss floor, and `(R_U² / P) • (U * Uᵀ)` contrast. -/
theorem multimodal_hypercube_zero_centroid_and_linear_failure {d P M : ℕ}
    (hP : 1 ≤ P) (hM : 0 < M) (U : Matrix (Fin d) (Fin P) ℝ) (hU : Uᵀ * U = 1)
    {r₀ ρ : ℝ} (hr₀ : 0 < r₀) (x_perp : Fin M → Fin d → ℝ)
    (hmean_perp : ∀ i : Fin d, ∑ k : Fin M, x_perp k i = 0)
    (horth_perp : ∀ k : Fin M, ∀ p : Fin P, (Uᵀ *ᵥ x_perp k) p = 0)
    (hnorm_perp : ∀ k : Fin M, vecNormSq (x_perp k) ≤ ρ ^ 2) :
    let R_U_sq : ℝ := (P : ℝ) * r₀ ^ 2
    (∀ ε : Fin P → Bool, vecNormSq (hypercubePocket U r₀ ε) = R_U_sq) ∧
      (∀ ε : Fin P → Bool, ∀ k : Fin M, vecNormSq (hypercubePocket U r₀ ε + x_perp k) ≤ R_U_sq + ρ ^ 2) ∧
      (∀ i : Fin d, (∑ ε : Fin P → Bool, hypercubePocket U r₀ ε i) / (2 : ℝ) ^ P = 0) ∧
      (∀ (w : Fin d → ℝ) (b : ℝ), Real.log 2 ≤ hypercubeLogisticLoss U r₀ x_perp w b) ∧
      hypercubeCovDiff U r₀ x_perp = (R_U_sq / (P : ℝ)) • (U * Uᵀ) ∧
      (∀ c : Fin P → ℝ, let v := U *ᵥ c
        v ⬝ᵥ (hypercubeCovDiff U r₀ x_perp *ᵥ v) = (R_U_sq / (P : ℝ)) * vecNormSq v ∧
          (v ≠ 0 → 0 < v ⬝ᵥ (hypercubeCovDiff U r₀ x_perp *ᵥ v))) := by
  intro R_U_sq; set V := hypercubePocket U r₀; have hPp : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hnp : ∀ ε, vecNormSq (V ε) = R_U_sq := fun ε => by
    rw [vns_dot]; dsimp [V, hypercubePocket]; rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, ← vns_dot]; simp [vecNormSq, sgn_sq, R_U_sq]
  have hcov := hypercube_covDiff_eq hP hM U x_perp hmean_perp (r₀ := r₀)
  refine ⟨hnp, fun ε k => by
      have hcr : V ε ⬝ᵥ x_perp k = 0 := by dsimp [V, hypercubePocket]; rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; exact Finset.sum_eq_zero fun p _ => by rw [horth_perp k p, zero_mul]
      rw [vns_dot, dotProduct_add, add_dotProduct, add_dotProduct, hcr, dotProduct_comm (x_perp k), hcr, ← vns_dot, ← vns_dot]; linarith [hnp ε, hnorm_perp k],
    fun i => by rw [sum_pkt_zero, zero_div], fun w b => hypercube_logisticLoss_ge_log_two hM U r₀ x_perp hmean_perp w b, hcov, fun c => ?_⟩
  intro v; have heq : v ⬝ᵥ (hypercubeCovDiff U r₀ x_perp *ᵥ v) = (R_U_sq / (P : ℝ)) * vecNormSq v := by
    rw [hcov, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, vns_dot]; congr 1; rw [← Matrix.mulVec_mulVec v U Uᵀ]; dsimp [v]; rw [Matrix.mulVec_mulVec c Uᵀ U, hU, Matrix.one_mulVec]
  refine ⟨heq, fun hv => heq ▸ mul_pos (div_pos (mul_pos hPp (sq_pos_of_pos hr₀)) hPp) ?_⟩
  by_contra hle; push Not at hle; exact hv (funext fun i => sq_eq_zero_iff.mp <| le_antisymm ((Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)).trans hle) (sq_nonneg _))

/-! ## Shared Folding & Readout Reinforcement Helpers -/

private lemma folded_margin_of_even_diff (σ : ℝ → ℝ) {d P : ℕ} (U : Matrix (Fin d) (Fin P) ℝ)
    (hU : Uᵀ * U = 1) {z₂ c_even c_out r₀ r_win α_pos α_neg : ℝ} (hP : 1 ≤ P)
    (hc_even : 0 < c_even) (hcout : 0 < c_out) (hr₀ : 0 < r₀) (hαn : 0 ≤ α_neg)
    (hαl : α_neg < α_pos) (hαb : α_pos * r₀ ≤ r_win)
    (heven_diff : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ r_win → (c_even / 2) * (u₂ ^ 2 - u₁ ^ 2) ≤
      ((σ (z₂ + u₂) + σ (z₂ - u₂)) / 2 - σ z₂) - ((σ (z₂ + u₁) + σ (z₂ - u₁)) / 2 - σ z₂)) :
    let R_U_sq : ℝ := (P : ℝ) * r₀ ^ 2
    let f_fold := foldedHypercubeNet σ U z₂ c_out α_pos α_neg
    let μ_fold := c_out * c_even * (α_pos ^ 2 - α_neg ^ 2) * R_U_sq
    0 < μ_fold ∧ (∀ ε, μ_fold ≤ f_fold (hypercubePocket U r₀ ε) - f_fold 0) ∧
      (∀ ε₁ ε₂, f_fold (hypercubePocket U r₀ ε₁) = f_fold (hypercubePocket U r₀ ε₂)) ∧
      (∀ ε, f_fold 0 < μ_fold / 2 ∧ μ_fold / 2 ≤ f_fold (hypercubePocket U r₀ ε) - μ_fold / 2) ∧
      (∀ ε, RelLower (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (gram (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => f_fold (hypercubePocket U r₀ ε) - f_fold 0)) (μ_fold ^ 2)) := by
  intro R_U_sq f_fold μ_fold; have hPp : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hf0 : f_fold 0 = 0 := by dsimp [f_fold, foldedHypercubeNet]; simp [Matrix.mulVec_zero]
  have hfv : ∀ ε, f_fold (hypercubePocket U r₀ ε) = (P : ℝ) * (c_out * (σ (z₂ + α_pos * r₀) + σ (z₂ - α_pos * r₀)) - c_out * (σ (z₂ + α_neg * r₀) + σ (z₂ - α_neg * r₀))) := fun ε => by
    dsimp [f_fold, foldedHypercubeNet]; rw [t_mul_pkt U hU]
    have ht : ∀ p : Fin P, c_out * (σ (z₂ + α_pos * hypercubeSign r₀ ε p) + σ (z₂ - α_pos * hypercubeSign r₀ ε p)) -
        c_out * (σ (z₂ + α_neg * hypercubeSign r₀ ε p) + σ (z₂ - α_neg * hypercubeSign r₀ ε p)) =
        c_out * (σ (z₂ + α_pos * r₀) + σ (z₂ - α_pos * r₀)) - c_out * (σ (z₂ + α_neg * r₀) + σ (z₂ - α_neg * r₀)) := fun p => by
      unfold hypercubeSign; cases ε p
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, sub_neg_eq_add]
        rw [show z₂ + -(α_pos * r₀) = z₂ - α_pos * r₀ by ring, show z₂ + -(α_neg * r₀) = z₂ - α_neg * r₀ by ring, add_comm (σ (z₂ - α_pos * r₀)), add_comm (σ (z₂ - α_neg * r₀))]
      · simp only [↓reduceIte]
    simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hμp : 0 < μ_fold := mul_pos (mul_pos (mul_pos hcout hc_even) (sub_pos.mpr (pow_lt_pow_left₀ hαl hαn (by decide)))) (mul_pos hPp (sq_pos_of_pos hr₀))
  have hm : ∀ ε, μ_fold ≤ f_fold (hypercubePocket U r₀ ε) - f_fold 0 := fun ε => by
    rw [hfv ε, hf0, sub_zero]; linarith [mul_le_mul_of_nonneg_left (heven_diff (α_neg * r₀) (α_pos * r₀)
      (mul_nonneg hαn hr₀.le) (mul_le_mul_of_nonneg_right hαl.le hr₀.le) hαb) (by positivity : 0 ≤ (P : ℝ) * (2 * c_out)),
      show (P : ℝ) * (2 * c_out) * ((c_even / 2) * ((α_pos * r₀) ^ 2 - (α_neg * r₀) ^ 2)) = μ_fold by dsimp [μ_fold, R_U_sq]; ring]
  exact ⟨hμp, hm, fun ε₁ ε₂ => by rw [hfv ε₁, hfv ε₂], fun ε => ⟨by linarith, by linarith [hm ε]⟩,
    fun ε => foldedHypercubeNet_rank1_gram_floor _ (by simp only [vecNormSq, Fin.sum_univ_one, Matrix.of_apply]; exact pow_le_pow_left₀ hμp.le (hm ε) 2)⟩

private lemma readout_gain_of_even_diff (σ : ℝ → ℝ) {d P : ℕ} (U : Matrix (Fin d) (Fin P) ℝ)
    {z₂ c_even η₂ r₀ r_win : ℝ} (hP : 1 ≤ P) (hc_even : 0 < c_even) (hη₂ : 0 < η₂) (hr₀ : 0 < r₀)
    (heven_diff : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ r_win → (c_even / 2) * (u₂ ^ 2 - u₁ ^ 2) ≤
      ((σ (z₂ + u₂) + σ (z₂ - u₂)) / 2 - σ z₂) - ((σ (z₂ + u₁) + σ (z₂ - u₁)) / 2 - σ z₂))
    (w : Fin d → ℝ) (hbw : ∀ ε, |w ⬝ᵥ hypercubePocket U r₀ ε| ≤ r_win) (hwsp : 0 < vecNormSq (Uᵀ *ᵥ w)) :
    let R_U_sq : ℝ := (P : ℝ) * r₀ ^ 2
    let act_gain := ((∑ ε : Fin P → Bool, σ (z₂ + w ⬝ᵥ hypercubePocket U r₀ ε)) / (2 : ℝ) ^ P) - σ z₂
    let Δw₂ := (1 / 4) * η₂ * act_gain
    0 < act_gain ∧ 0 < Δw₂ ∧ (1 / 16) * η₂ * c_even ^ 2 * (R_U_sq / (P : ℝ)) ^ 2 * (vecNormSq (Uᵀ *ᵥ w)) ^ 2 ≤ Δw₂ * act_gain := by
  intro R_U_sq act_gain Δw₂; have hPp : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hcp : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hRUp : 0 < R_U_sq := mul_pos hPp (sq_pos_of_pos hr₀)
  have hfl : ∑ ε, σ (z₂ - w ⬝ᵥ hypercubePocket U r₀ ε) = ∑ ε, σ (z₂ + w ⬝ᵥ hypercubePocket U r₀ ε) :=
    (Finset.sum_congr rfl fun ε _ => by rw [dot_pkt, dot_pkt, sgn_flipAll, dotProduct_neg, sub_eq_add_neg]).trans
      (Equiv.sum_comp flipAll (fun ε => σ (z₂ + w ⬝ᵥ hypercubePocket U r₀ ε)))
  have havg : (∑ ε, (w ⬝ᵥ hypercubePocket U r₀ ε) ^ 2) / (2 : ℝ) ^ P = (R_U_sq / (P : ℝ)) * vecNormSq (Uᵀ *ᵥ w) := by
    simp_rw [dot_pkt, sq]; rw [sum_sgn_dot, ← vns_dot]; dsimp [R_U_sq]; field_simp [hPp.ne', hcp.ne']
  have hge : (c_even / 2) * (R_U_sq / (P : ℝ)) * vecNormSq (Uᵀ *ᵥ w) ≤ act_gain := by
    have haeq : act_gain = (∑ ε, ((σ (z₂ + w ⬝ᵥ hypercubePocket U r₀ ε) + σ (z₂ - w ⬝ᵥ hypercubePocket U r₀ ε)) / 2 - σ z₂)) / (2 : ℝ) ^ P := by
      dsimp [act_gain]; rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, hfl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_hc]; field_simp [hcp.ne']; ring
    have hsum : ∑ ε : Fin P → Bool, (c_even / 2) * (w ⬝ᵥ hypercubePocket U r₀ ε) ^ 2 ≤
        ∑ ε : Fin P → Bool, ((σ (z₂ + w ⬝ᵥ hypercubePocket U r₀ ε) + σ (z₂ - w ⬝ᵥ hypercubePocket U r₀ ε)) / 2 - σ z₂) :=
      Finset.sum_le_sum fun ε _ => by
        have hd := heven_diff 0 |w ⬝ᵥ hypercubePocket U r₀ ε| le_rfl (abs_nonneg _) (hbw ε)
        have hev : σ (z₂ + |w ⬝ᵥ hypercubePocket U r₀ ε|) + σ (z₂ - |w ⬝ᵥ hypercubePocket U r₀ ε|) =
            σ (z₂ + w ⬝ᵥ hypercubePocket U r₀ ε) + σ (z₂ - w ⬝ᵥ hypercubePocket U r₀ ε) := by
          rcases le_or_gt 0 (w ⬝ᵥ hypercubePocket U r₀ ε) with h0 | h0
          · rw [abs_of_nonneg h0]
          · rw [abs_of_neg h0, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
        rw [hev, sq_abs, add_zero, sub_zero] at hd; linarith
    have hdiv := div_le_div_of_nonneg_right hsum hcp.le; rw [← haeq, ← Finset.mul_sum, mul_div_assoc, havg] at hdiv; linarith
  have hpos_ge : 0 < (c_even / 2) * (R_U_sq / (P : ℝ)) * vecNormSq (Uᵀ *ᵥ w) := by positivity
  exact ⟨lt_of_lt_of_le hpos_ge hge, mul_pos (mul_pos (by norm_num) hη₂) (lt_of_lt_of_le hpos_ge hge),
    (by ring : _ = (1 / 4) * η₂ * ((c_even / 2) * (R_U_sq / (P : ℝ)) * vecNormSq (Uᵀ *ᵥ w)) ^ 2).trans_le
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos_ge.le hge 2) (by positivity)).trans_eq (by dsimp [Δw₂]; ring))⟩

/-! ## Part 3 — Exact & Curved Rademacher Power Amplification, SNR & Valley Folding -/

/-- Rademacher amplification (`(1 + γ)^t` vs `(1 - γ)^t`), `1/d`-cancelling sample threshold
`N ≥ 4 C_var P (1 + ρ² / R_U²)`, simultaneous `2^P`-pocket folding with rank-1 Gram floor, and
`c₂² > 0` readout reinforcement (exact affine symmetric secant). -/
theorem rademacher_power_amplification_folds_exp_valleys {d P : ℕ}
    (hP : 1 ≤ P) (hPd : P ≤ d) (σ : ℝ → ℝ) {h z₂ c₂ η η₂ c_out σ₁ r₀ : ℝ}
    (hc₂ : 0 < c₂) (hη : 0 < η) (hη₂ : 0 < η₂) (hcout : 0 < c_out) (hσ₁ : 0 < σ₁) (hr₀ : 0 < r₀)
    (hsec : ∀ u : ℝ, |u| ≤ h → symSecant σ h (z₂ + u) - symSecant σ h z₂ = c₂ * u)
    (heven_diff : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ h → (c₂ / 2) * (u₂ ^ 2 - u₁ ^ 2) ≤
      ((σ (z₂ + u₂) + σ (z₂ - u₂)) / 2 - σ z₂) - ((σ (z₂ + u₁) + σ (z₂ - u₁)) / 2 - σ z₂))
    (U : Matrix (Fin d) (Fin P) ℝ) (hU : Uᵀ * U = 1) (w₀ : Fin d → ℝ)
    (hw₀_norm : vecNormSq (Uᵀ *ᵥ w₀) = σ₁ ^ 2 * (P : ℝ) / (d : ℝ))
    (hγ_lt : η * c_out * c₂ * r₀ ^ 2 < 4)
    (hstep_rad : 2 * σ₁ * Real.sqrt ((P : ℝ) * r₀ ^ 2) ≤ h) :
    let R_U_sq : ℝ := (P : ℝ) * r₀ ^ 2
    let γ : ℝ := (1 / 4) * η * c_out * c₂ * (R_U_sq / (P : ℝ))
    let wPos : ℕ → Fin d → ℝ := Nat.rec w₀ (fun _ w => secantGradStep σ h z₂ η c_out U r₀ w)
    let wNeg : ℕ → Fin d → ℝ := Nat.rec w₀ (fun _ w => secantGradStep σ h z₂ η (-c_out) U r₀ w)
    let g_sig : Fin P → ℝ := ((1 / 4) * c_out * c₂ * (R_U_sq / (P : ℝ))) • (Uᵀ *ᵥ w₀)
    0 < γ ∧ γ < 1 ∧ ∃ T_amp : ℕ, 1 ≤ T_amp ∧ (T_amp : ℝ) ≤ Real.log ((d : ℝ) / (P : ℝ)) / γ + 1 ∧
      Real.sqrt ((d : ℝ) / (P : ℝ)) ≤ (1 + γ) ^ T_amp ∧
      (∀ t ≤ T_amp, Uᵀ *ᵥ wPos t = (1 + γ) ^ t • (Uᵀ *ᵥ w₀) ∧
        Uᵀ *ᵥ wNeg t = (1 - γ) ^ t • (Uᵀ *ᵥ w₀)) ∧
      σ₁ ≤ vecNorm (Uᵀ *ᵥ wPos T_amp) ∧
      0 < vecNormSq (Uᵀ *ᵥ wNeg T_amp) ∧ vecNormSq (Uᵀ *ᵥ wNeg T_amp) < vecNormSq (Uᵀ *ᵥ w₀) ∧
      (∀ (N : ℕ) (ρ C_var : ℝ), 1 ≤ N → 0 ≤ ρ → 0 < C_var →
        4 * C_var * (P : ℝ) * (1 + ρ ^ 2 / R_U_sq) ≤ (N : ℝ) →
        ∀ (V_samp x_samp : Fin N → Fin d → ℝ) (g_noise_U : Fin P → ℝ),
          (∀ i, vecNormSq (Uᵀ *ᵥ V_samp i) ≤ R_U_sq) → (∀ i, vecNormSq (x_samp i) ≤ ρ ^ 2) →
          vecNormSq g_noise_U ≤ C_var * ((1 / 4) * c_out * c₂) ^ 2 *
            (σ₁ ^ 2 * R_U_sq * (R_U_sq + ρ ^ 2)) / ((N : ℝ) * (d : ℝ)) →
          ((1 / 4) * c_out * c₂) ^ 2 * (σ₁ ^ 2 / (d : ℝ)) *
              ((∑ i : Fin N, (R_U_sq + vecNormSq (x_samp i)) * vecNormSq (Uᵀ *ᵥ V_samp i)) /
                (N : ℝ) ^ 2) ≤
            ((1 / 4) * c_out * c₂) ^ 2 * (σ₁ ^ 2 * R_U_sq * (R_U_sq + ρ ^ 2)) / ((N : ℝ) * (d : ℝ)) ∧
          vecNormSq g_noise_U ≤ (1 / 4) * vecNormSq g_sig ∧
          (1 / 2) * vecNormSq g_sig ≤ (g_sig + g_noise_U) ⬝ᵥ g_sig ∧
          (1 / 4) * vecNormSq g_sig ≤ vecNormSq (g_sig + g_noise_U)) ∧
      (let α_pos := (1 + γ) ^ T_amp * (σ₁ / Real.sqrt (d : ℝ))
       let α_neg := (1 - γ) ^ T_amp * (σ₁ / Real.sqrt (d : ℝ))
       let f_fold := foldedHypercubeNet σ U z₂ c_out α_pos α_neg
       let μ_fold := c_out * c₂ * (α_pos ^ 2 - α_neg ^ 2) * R_U_sq
       0 < μ_fold ∧ (∀ ε, μ_fold ≤ f_fold (hypercubePocket U r₀ ε) - f_fold 0) ∧
         (∀ ε₁ ε₂, f_fold (hypercubePocket U r₀ ε₁) = f_fold (hypercubePocket U r₀ ε₂)) ∧
         (∀ ε, f_fold 0 < μ_fold / 2 ∧ μ_fold / 2 ≤ f_fold (hypercubePocket U r₀ ε) - μ_fold / 2) ∧
         (∀ ε, RelLower (1 : Matrix (Fin 1) (Fin 1) ℝ)
           (gram (Matrix.of fun (_ : Fin 1) (_ : Fin 1) =>
             f_fold (hypercubePocket U r₀ ε) - f_fold 0)) (μ_fold ^ 2))) ∧
      (∀ w ∈ ({wPos T_amp, wNeg T_amp} : Finset (Fin d → ℝ)),
        let act_gain :=
          ((∑ ε : Fin P → Bool, σ (z₂ + w ⬝ᵥ hypercubePocket U r₀ ε)) / (2 : ℝ) ^ P) - σ z₂
        let Δw₂ := (1 / 4) * η₂ * act_gain
        0 < act_gain ∧ 0 < Δw₂ ∧ (1 / 16) * η₂ * c₂ ^ 2 * (R_U_sq / (P : ℝ)) ^ 2 *
          (vecNormSq (Uᵀ *ᵥ w)) ^ 2 ≤ Δw₂ * act_gain) := by
  classical
  intro R_U_sq γ wPos wNeg g_sig
  have hPp : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega); have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hγ_eq : γ = (1 / 4) * η * c_out * c₂ * r₀ ^ 2 := by dsimp [γ, R_U_sq]; field_simp [hPp.ne']
  have hγp : 0 < γ := by rw [hγ_eq]; positivity
  have hγ1 : γ < 1 := by linarith
  have hdp1 : (1 : ℝ) ≤ (d : ℝ) / P := (one_le_div hPp).mpr (Nat.cast_le.mpr hPd)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdp
  have hprod : Real.sqrt ((d : ℝ) / P) * Real.sqrt ((P : ℝ) / d) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show (d : ℝ) / P * ((P : ℝ) / d) = 1 by field_simp [hPp.ne', hdp.ne'], Real.sqrt_one]
  have hceil := sqrt_le_pow_ceil hdp1 hγp hγ1.le; have hex : ∃ t : ℕ, Real.sqrt ((d : ℝ) / P) ≤ (1 + γ) ^ t := ⟨_, hceil⟩
  let T₀ := Nat.find hex; let T_amp := max 1 T₀; have hT1 : 1 ≤ T_amp := le_max_left 1 T₀
  have hTs : Real.sqrt ((d : ℝ) / P) ≤ (1 + γ) ^ T_amp := (Nat.find_spec hex).trans (pow_le_pow_right₀ (by linarith) (le_max_right 1 T₀))
  have hTu : (T_amp : ℝ) ≤ Real.log ((d : ℝ) / P) / γ + 1 := by
    change ((max 1 T₀ : ℕ) : ℝ) ≤ _; rw [Nat.cast_max]
    exact max_le (by linarith [div_nonneg (Real.log_nonneg hdp1) hγp.le])
      ((Nat.cast_le.mpr (Nat.find_min' hex hceil)).trans (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hdp1) hγp.le)).le)
  have hlt_bd : ∀ k < T_amp, (1 + γ) ^ k ≤ Real.sqrt ((d : ℝ) / P) := fun k hk =>
    if h0 : T₀ = 0 then by rw [show k = 0 by omega, pow_zero]; exact Real.one_le_sqrt.mpr hdp1
    else (lt_of_not_ge (Nat.find_min hex (by rwa [show T_amp = T₀ from max_eq_right (Nat.one_le_iff_ne_zero.mpr h0)] at hk))).le
  have hpow_T : (1 + γ) ^ T_amp ≤ 2 * Real.sqrt ((d : ℝ) / P) := by
    rw [show T_amp = (T_amp - 1) + 1 by omega, pow_succ]
    linarith [mul_le_mul (hlt_bd (T_amp - 1) (by omega)) (by linarith : 1 + γ ≤ 2) (by linarith) (Real.sqrt_nonneg _)]
  have hdot_bd : ∀ w c, 0 ≤ c → c ≤ 2 * Real.sqrt ((d : ℝ) / P) → Uᵀ *ᵥ w = c • (Uᵀ *ᵥ w₀) →
      ∀ ε, |w ⬝ᵥ hypercubePocket U r₀ ε| ≤ h := fun w c hc0 hcle hw =>
    hypercube_dot_le_rad U w (by
      rw [hw, vecNorm_smul, abs_of_nonneg hc0, vecNorm_eq_sigma_sqrt_pd hσ₁.le _ hw₀_norm]
      calc c * (σ₁ * Real.sqrt ((P : ℝ) / d)) * Real.sqrt R_U_sq
          ≤ (2 * Real.sqrt ((d : ℝ) / P)) * (σ₁ * Real.sqrt ((P : ℝ) / d)) * Real.sqrt R_U_sq := by gcongr
        _ = 2 * σ₁ * (Real.sqrt ((d : ℝ) / P) * Real.sqrt ((P : ℝ) / d)) * Real.sqrt R_U_sq := by ring
        _ ≤ h := by rw [hprod, mul_one]; exact hstep_rad)
  have hlin : ∀ (w₂ : ℝ) (w : Fin d → ℝ), (∀ ε, |w ⬝ᵥ hypercubePocket U r₀ ε| ≤ h) →
      Uᵀ *ᵥ secantGradStep σ h z₂ η w₂ U r₀ w = (1 + (1 / 4) * η * w₂ * c₂ * r₀ ^ 2) • (Uᵀ *ᵥ w) := fun w₂ w hb => by
    obtain ⟨e, he, hn⟩ := hypercube_proj_lin_plus_err U hU (r₀ := r₀) (c₂ := c₂) (θ := 0) (η := η) (w₂ := w₂)
      (g₀ := symSecant σ h z₂) le_rfl w (fun ε => symSecant σ h (z₂ + w ⬝ᵥ hypercubePocket U r₀ ε)) (fun _ => 0)
      (fun ε => by linarith [hsec _ (hb ε)]) (fun _ => by simp)
    have hsq := (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp (le_antisymm (by simp at hn; exact hn) (Real.sqrt_nonneg _))
    have he0 : e = 0 := funext fun p => sq_eq_zero_iff.mp <| le_antisymm ((Finset.single_le_sum (fun q _ => sq_nonneg (e q)) (Finset.mem_univ p)).trans hsq.le) (sq_nonneg _)
    change Uᵀ *ᵥ secantGradStep σ h z₂ η w₂ U r₀ w = _; rw [show Uᵀ *ᵥ secantGradStep σ h z₂ η w₂ U r₀ w = _ + e from he, he0, add_zero]
  have htraj : ∀ t ≤ T_amp, Uᵀ *ᵥ wPos t = (1 + γ) ^ t • (Uᵀ *ᵥ w₀) ∧ Uᵀ *ᵥ wNeg t = (1 - γ) ^ t • (Uᵀ *ᵥ w₀) := fun t => by
    induction t with
    | zero => intro _; simp [wPos, wNeg]
    | succ t ih =>
      intro ht; obtain ⟨ihp, ihn⟩ := ih (Nat.le_of_succ_le ht)
      exact ⟨by change Uᵀ *ᵥ secantGradStep σ h z₂ η c_out U r₀ (wPos t) = _
                rw [hlin c_out _ (hdot_bd _ _ (by positivity) ((hlt_bd t (by omega)).trans (by linarith [Real.sqrt_nonneg ((d : ℝ) / P)])) ihp), ihp, smul_smul, ← hγ_eq, pow_succ'],
             by change Uᵀ *ᵥ secantGradStep σ h z₂ η (-c_out) U r₀ (wNeg t) = _
                rw [hlin (-c_out) _ (hdot_bd _ _ (pow_nonneg (by linarith) t) ((pow_le_one₀ (by linarith) (by linarith)).trans ((Real.one_le_sqrt.mpr hdp1).trans (by linarith [Real.sqrt_nonneg ((d : ℝ) / P)]))) ihn),
                  ihn, smul_smul, show 1 + (1 / 4) * η * (-c_out) * c₂ * r₀ ^ 2 = 1 - γ by rw [hγ_eq]; ring, pow_succ']⟩
  have hwPg : σ₁ ≤ vecNorm (Uᵀ *ᵥ wPos T_amp) := by
    have hsq : σ₁ ^ 2 ≤ vecNormSq (Uᵀ *ᵥ wPos T_amp) := by
      rw [(htraj T_amp le_rfl).1, nsq_smul, hw₀_norm]
      have hm := mul_le_mul_of_nonneg_right ((Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hTs 2)) (by positivity : 0 ≤ σ₁ ^ 2 * P / d)
      rwa [show (d : ℝ) / P * (σ₁ ^ 2 * P / d) = σ₁ ^ 2 by field_simp [hPp.ne', hdp.ne']] at hm
    unfold vecNorm; rw [← Real.sqrt_sq hσ₁.le]; exact Real.sqrt_le_sqrt hsq
  have hwNp : 0 < vecNormSq (Uᵀ *ᵥ wNeg T_amp) := by rw [(htraj T_amp le_rfl).2, nsq_smul, hw₀_norm]; exact mul_pos (pow_pos (pow_pos (by linarith) T_amp) 2) (by positivity)
  have hwNl : vecNormSq (Uᵀ *ᵥ wNeg T_amp) < vecNormSq (Uᵀ *ᵥ w₀) := by
    rw [(htraj T_amp le_rfl).2, nsq_smul]; exact mul_lt_of_lt_one_left (by rw [hw₀_norm]; positivity)
      (by have := pow_lt_one₀ (by linarith : 0 ≤ 1 - γ) (by linarith) (by omega : T_amp ≠ 0); nlinarith [pow_nonneg (by linarith : 0 ≤ 1 - γ) T_amp])
  refine ⟨hγp, hγ1, T_amp, hT1, hTu, hTs, htraj, hwPg, hwNp, hwNl,
    hypercube_snr_dominance hP hPd hc₂ hcout hσ₁ hr₀ U w₀ hw₀_norm, ?_, ?_⟩
  · refine folded_margin_of_even_diff σ U hU hP hc₂ hcout hr₀ (mul_nonneg (pow_nonneg (by linarith) _) (by positivity))
      (mul_lt_mul_of_pos_right ((pow_lt_one₀ (by linarith) (by linarith) (by omega)).trans (one_lt_pow₀ (by linarith) (by omega))) (div_pos hσ₁ hsd)) ?_ heven_diff
    have hs : Real.sqrt ((d : ℝ) / P) / Real.sqrt d = 1 / Real.sqrt P := by rw [Real.sqrt_div hdp.le]; field_simp [hsd.ne', (Real.sqrt_pos.mpr hPp).ne']
    have hr : r₀ ≤ Real.sqrt R_U_sq := (Real.sqrt_sq hr₀.le).symm.trans_le (Real.sqrt_le_sqrt (le_mul_of_one_le_left (sq_nonneg r₀) (by exact_mod_cast hP)))
    have h1P : 1 / Real.sqrt P ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hPp)).mpr (Real.one_le_sqrt.mpr (by exact_mod_cast hP))
    calc (1 + γ) ^ T_amp * (σ₁ / Real.sqrt d) * r₀ ≤ (2 * Real.sqrt ((d : ℝ) / P)) * (σ₁ / Real.sqrt d) * r₀ := by gcongr
      _ = 2 * σ₁ * (1 / Real.sqrt P) * r₀ := by rw [← hs]; ring
      _ ≤ 2 * σ₁ * 1 * Real.sqrt R_U_sq := by gcongr
      _ ≤ h := by linarith
  · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl
    · exact readout_gain_of_even_diff σ U hP hc₂ hη₂ hr₀ heven_diff _ (hdot_bd _ _ (by positivity) hpow_T (htraj T_amp le_rfl).1)
        (lt_of_lt_of_le (sq_pos_of_pos hσ₁) (by have h1 := pow_le_pow_left₀ hσ₁.le hwPg 2; rwa [vecNorm, Real.sq_sqrt (show 0 ≤ vecNormSq (Uᵀ *ᵥ wPos T_amp) from Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1))
    · exact readout_gain_of_even_diff σ U hP hc₂ hη₂ hr₀ heven_diff _ (hdot_bd _ _ (pow_nonneg (by linarith) _) ((pow_le_one₀ (by linarith) (by linarith)).trans
        ((Real.one_le_sqrt.mpr hdp1).trans (by linarith [Real.sqrt_nonneg ((d : ℝ) / P)]))) (htraj T_amp le_rfl).2) hwNp

/-- Noisy (`x_perp ≠ 0`) curved-secant Rademacher power amplification under the two-point shifted
secant-cone band `|symSecant σ h (z₂+v+u) - symSecant σ h (z₂+v) - c₂ u| ≤ θ_curv |u|`
(`0 ≤ θ_curv ≤ c₂ / 2`), reverse-geometric transverse-drift control, first-hitting time `T_amp`,
`(d, 2^P)`-free SNR dominance, `2^P`-pocket folding with rank-1 Gram floor, and readout gain. -/
theorem rademacher_curved_secant_power_amplification {d P M : ℕ}
    (hP : 1 ≤ P) (hPd : P ≤ d) (hM : 0 < M) (σ : ℝ → ℝ)
    {h z₂ c₂ c_even θ_curv η η₂ c_out σ₁ r₀ ρ r_perp0 r_win : ℝ}
    (hc₂ : 0 < c₂) (hc_even : 0 < c_even) (hθ_nn : 0 ≤ θ_curv) (hθ_le : θ_curv ≤ c₂ / 2)
    (hη : 0 < η) (hη₂ : 0 < η₂) (hcout : 0 < c_out) (hσ₁ : 0 < σ₁) (hr₀ : 0 < r₀)
    (hρ : 0 ≤ ρ) (hrp0 : 0 ≤ r_perp0)
    (hsec_cone : ∀ v u : ℝ, |v| + |u| ≤ r_win →
      |symSecant σ h (z₂ + v + u) - symSecant σ h (z₂ + v) - c₂ * u| ≤ θ_curv * |u|)
    (heven_diff : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ r_win → (c_even / 2) * (u₂ ^ 2 - u₁ ^ 2) ≤
      ((σ (z₂ + u₂) + σ (z₂ - u₂)) / 2 - σ z₂) - ((σ (z₂ + u₁) + σ (z₂ - u₁)) / 2 - σ z₂))
    (U : Matrix (Fin d) (Fin P) ℝ) (hU : Uᵀ * U = 1)
    (x_perp : Fin M → Fin d → ℝ) (horth_perp : ∀ k p, (Uᵀ *ᵥ x_perp k) p = 0)
    (hnorm_perp : ∀ k, vecNormSq (x_perp k) ≤ ρ ^ 2) (w₀ : Fin d → ℝ)
    (hw₀_norm : vecNormSq (Uᵀ *ᵥ w₀) = σ₁ ^ 2 * (P : ℝ) / (d : ℝ))
    (hw₀_perp : ∀ k, |w₀ ⬝ᵥ x_perp k| ≤ r_perp0) (hγ_le : η * c_out * c₂ * r₀ ^ 2 ≤ 4 / 3)
    (hstep_rad : 2 * σ₁ * Real.sqrt ((P : ℝ) * r₀ ^ 2) + (r_perp0 + (3 / 2) * (ρ ^ 2 / r₀) * σ₁) ≤ r_win) :
    let R_U_sq : ℝ := (P : ℝ) * r₀ ^ 2; let γ : ℝ := (1 / 4) * η * c_out * c₂ * (R_U_sq / (P : ℝ))
    let wPos : ℕ → Fin d → ℝ := Nat.rec w₀ (fun _ w => noisySecantGradStep σ h z₂ η c_out U r₀ x_perp w)
    let wNeg : ℕ → Fin d → ℝ := Nat.rec w₀ (fun _ w => noisySecantGradStep σ h z₂ η (-c_out) U r₀ x_perp w)
    0 < γ ∧ γ ≤ 1 / 3 ∧ ∃ T_amp : ℕ, 1 ≤ T_amp ∧ (T_amp : ℝ) ≤ 2 * Real.log ((d : ℝ) / (P : ℝ)) / γ + 1 ∧
      (∀ t < T_amp, vecNorm (Uᵀ *ᵥ wPos t) ≤ σ₁) ∧
      (σ₁ ≤ vecNorm (Uᵀ *ᵥ wPos T_amp) ∧ vecNorm (Uᵀ *ᵥ wPos T_amp) ≤ 2 * σ₁) ∧
      (∀ t ≤ T_amp, (1 + γ / 2) ^ t * vecNorm (Uᵀ *ᵥ w₀) ≤ vecNorm (Uᵀ *ᵥ wPos t) ∧
        vecNorm (Uᵀ *ᵥ wPos t) ≤ (1 + 3 * γ / 2) ^ t * vecNorm (Uᵀ *ᵥ w₀) ∧
        (1 - 3 * γ / 2) ^ t * vecNorm (Uᵀ *ᵥ w₀) ≤ vecNorm (Uᵀ *ᵥ wNeg t) ∧
        vecNorm (Uᵀ *ᵥ wNeg t) ≤ (1 - γ / 2) ^ t * vecNorm (Uᵀ *ᵥ w₀) ∧
        (∀ k, |wPos t ⬝ᵥ x_perp k| ≤ r_perp0 + (3 / 2) * (ρ ^ 2 / r₀) * σ₁) ∧
        (∀ k, |wNeg t ⬝ᵥ x_perp k| ≤ r_perp0 + (3 / 2) * (ρ ^ 2 / r₀) * σ₁) ∧
        (∀ ε k, |wPos t ⬝ᵥ hypercubePocket U r₀ ε| + |wPos t ⬝ᵥ x_perp k| ≤ r_win) ∧
        (∀ ε k, |wNeg t ⬝ᵥ hypercubePocket U r₀ ε| + |wNeg t ⬝ᵥ x_perp k| ≤ r_win)) ∧
      0 < vecNormSq (Uᵀ *ᵥ wNeg T_amp) ∧ vecNormSq (Uᵀ *ᵥ wNeg T_amp) < vecNormSq (Uᵀ *ᵥ w₀) ∧
      HypercubeSNRDominance U w₀ c_out c₂ σ₁ r₀ ∧
      (let α_pos := vecNorm (Uᵀ *ᵥ wPos T_amp) / Real.sqrt (P : ℝ)
       let α_neg := vecNorm (Uᵀ *ᵥ wNeg T_amp) / Real.sqrt (P : ℝ)
       let f_fold := foldedHypercubeNet σ U z₂ c_out α_pos α_neg
       let μ_fold := c_out * c_even * (α_pos ^ 2 - α_neg ^ 2) * R_U_sq
       0 < μ_fold ∧ (∀ ε, μ_fold ≤ f_fold (hypercubePocket U r₀ ε) - f_fold 0) ∧
         (∀ ε₁ ε₂, f_fold (hypercubePocket U r₀ ε₁) = f_fold (hypercubePocket U r₀ ε₂)) ∧
         (∀ ε, f_fold 0 < μ_fold / 2 ∧ μ_fold / 2 ≤ f_fold (hypercubePocket U r₀ ε) - μ_fold / 2) ∧
         (∀ ε, RelLower (1 : Matrix (Fin 1) (Fin 1) ℝ) (gram (Matrix.of fun (_ : Fin 1) (_ : Fin 1) =>
           f_fold (hypercubePocket U r₀ ε) - f_fold 0)) (μ_fold ^ 2))) ∧
      (∀ w ∈ ({wPos T_amp, wNeg T_amp} : Finset (Fin d → ℝ)),
        let act_gain := ((∑ ε : Fin P → Bool, σ (z₂ + w ⬝ᵥ hypercubePocket U r₀ ε)) / (2 : ℝ) ^ P) - σ z₂
        let Δw₂ := (1 / 4) * η₂ * act_gain
        0 < act_gain ∧ 0 < Δw₂ ∧ (1 / 16) * η₂ * c_even ^ 2 * (R_U_sq / (P : ℝ)) ^ 2 * (vecNormSq (Uᵀ *ᵥ w)) ^ 2 ≤ Δw₂ * act_gain) := by
  classical
  intro R_U_sq γ wPos wNeg
  have hPp : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega); have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hγ_eq : γ = (1 / 4) * η * c_out * c₂ * r₀ ^ 2 := by dsimp [γ, R_U_sq]; field_simp [hPp.ne']
  have hγp : 0 < γ := by rw [hγ_eq]; positivity
  have hγ1 : γ ≤ 1 / 3 := by linarith
  have hw0 := vecNorm_eq_sigma_sqrt_pd hσ₁.le (Uᵀ *ᵥ w₀) hw₀_norm
  have hstep : ∀ (w₂ : ℝ) (w : Fin d → ℝ), |w₂| = c_out → vecNorm (Uᵀ *ᵥ w) ≤ 2 * σ₁ →
      (∀ k, |w ⬝ᵥ x_perp k| ≤ r_perp0 + (3 / 2) * (ρ ^ 2 / r₀) * σ₁) →
      (1 + (1 / 4) * η * w₂ * c₂ * r₀ ^ 2 - γ / 2) * vecNorm (Uᵀ *ᵥ w) ≤ vecNorm (Uᵀ *ᵥ noisySecantGradStep σ h z₂ η w₂ U r₀ x_perp w) ∧
      vecNorm (Uᵀ *ᵥ noisySecantGradStep σ h z₂ η w₂ U r₀ x_perp w) ≤ (1 + (1 / 4) * η * w₂ * c₂ * r₀ ^ 2 + γ / 2) * vecNorm (Uᵀ *ᵥ w) ∧
      (∀ k, |(noisySecantGradStep σ h z₂ η w₂ U r₀ x_perp w - w) ⬝ᵥ x_perp k| ≤ (γ / 2) * (ρ ^ 2 / r₀) * vecNorm (Uᵀ *ᵥ w)) := fun w₂ w hw2 hwn hwp => by
    have hnd := noisy_curved_step_norm_and_drift hM U hU x_perp horth_perp hr₀ hρ hθ_nn hθ_le hη hw2 (hγ_eq ▸ hγ1) hnorm_perp w
      (fun k ε => symSecant σ h (z₂ + w ⬝ᵥ (hypercubePocket U r₀ ε + x_perp k))) (fun k => symSecant σ h (z₂ + w ⬝ᵥ x_perp k))
      (fun k ε => by
        have hV := hypercube_dot_le_rad U w (r₀ := r₀) (r_win := 2 * σ₁ * Real.sqrt ((P : ℝ) * r₀ ^ 2))
          (mul_le_mul_of_nonneg_right hwn (Real.sqrt_nonneg _)) ε
        have h1 := hsec_cone (w ⬝ᵥ x_perp k) (w ⬝ᵥ hypercubePocket U r₀ ε) (by linarith [hV, hwp k, hstep_rad])
        rwa [show z₂ + w ⬝ᵥ x_perp k + w ⬝ᵥ hypercubePocket U r₀ ε = z₂ + w ⬝ᵥ (hypercubePocket U r₀ ε + x_perp k) by rw [dotProduct_add]; ring] at h1)
    exact ⟨by rw [hγ_eq]; exact hnd.1, by rw [hγ_eq]; exact hnd.2.1, fun k => by rw [hγ_eq]; exact hnd.2.2 k⟩
  obtain ⟨T_amp, hT1, hTu, hlt_le, ⟨hTge, hThi⟩, htraj, hNpos, hNlt⟩ :=
    noisy_first_hitting_time_with_perp_drift hP hPd hγp hγ1 hσ₁ hr₀
      (fun t => vecNorm (Uᵀ *ᵥ wPos t)) (fun t => vecNorm (Uᵀ *ᵥ wNeg t))
      (fun t => perpSup hM x_perp (wPos t)) (fun t => perpSup hM x_perp (wNeg t)) hw0 hw0
      (Finset.sup'_le _ _ fun k _ => hw₀_perp k) (Finset.sup'_le _ _ fun k _ => hw₀_perp k) (fun _ => vecNorm_nonneg _)
      (fun t hn gp => let h := hstep c_out (wPos t) (abs_of_pos hcout) hn (fun k => (abs_dot_perp_le_perpSup hM x_perp _ k).trans gp)
        ⟨by rw [← hγ_eq] at h; linarith [h.1], by rw [← hγ_eq] at h; linarith [h.2.1], perpSup_le_of_step hM x_perp _ _ h.2.2⟩)
      (fun t hn gp => let h := hstep (-c_out) (wNeg t) (by rw [abs_neg, abs_of_pos hcout]) hn (fun k => (abs_dot_perp_le_perpSup hM x_perp _ k).trans gp)
        ⟨by rw [hγ_eq] at h ⊢; linarith [h.1], by rw [hγ_eq] at h ⊢; linarith [h.2.1], perpSup_le_of_step hM x_perp _ _ h.2.2⟩)
  have hperpP : ∀ t ≤ T_amp, ∀ k, |wPos t ⬝ᵥ x_perp k| ≤ r_perp0 + (3 / 2) * (ρ ^ 2 / r₀) * σ₁ :=
    fun t ht k => (abs_dot_perp_le_perpSup hM x_perp _ k).trans (htraj t ht).2.2.2.2.2.2.1
  have hperpN : ∀ t ≤ T_amp, ∀ k, |wNeg t ⬝ᵥ x_perp k| ≤ r_perp0 + (3 / 2) * (ρ ^ 2 / r₀) * σ₁ :=
    fun t ht k => (abs_dot_perp_le_perpSup hM x_perp _ k).trans (htraj t ht).2.2.2.2.2.2.2
  have hw0_le : vecNorm (Uᵀ *ᵥ w₀) ≤ σ₁ := hw0 ▸ mul_le_of_le_one_right hσ₁.le (Real.sqrt_le_one.mpr ((div_le_one hdp).mpr (Nat.cast_le.mpr hPd)))
  have hwinP : ∀ t ≤ T_amp, ∀ ε k, |wPos t ⬝ᵥ hypercubePocket U r₀ ε| + |wPos t ⬝ᵥ x_perp k| ≤ r_win := fun t ht =>
    dot_add_perp_le_win U x_perp (wPos t) (if h : t < T_amp then by linarith [hlt_le t h] else (show t = T_amp by omega) ▸ hThi) (hperpP t ht) hstep_rad
  have hwinN : ∀ t ≤ T_amp, ∀ ε k, |wNeg t ⬝ᵥ hypercubePocket U r₀ ε| + |wNeg t ⬝ᵥ x_perp k| ≤ r_win := fun t ht =>
    dot_add_perp_le_win U x_perp (wNeg t) (((htraj t ht).2.2.2.1.trans (mul_le_of_le_one_left (vecNorm_nonneg _) (pow_le_one₀ (by linarith) (by linarith)))).trans (by change vecNorm (Uᵀ *ᵥ w₀) ≤ _; linarith [hw0_le])) (hperpN t ht) hstep_rad
  obtain ⟨hNsq_pos, hNsq_lt⟩ := vecNormSq_pos_lt_of_norm hNpos hNlt
  refine ⟨hγp, hγ1, T_amp, hT1, hTu, hlt_le, ⟨hTge, hThi⟩, fun t ht => let ⟨a, b, c, d, _⟩ := htraj t ht; ⟨a, b, c, d, hperpP t ht, hperpN t ht, hwinP t ht, hwinN t ht⟩,
    hNsq_pos, hNsq_lt, hypercube_snr_dominance hP hPd hc₂ hcout hσ₁ hr₀ U w₀ hw₀_norm,
    folded_margin_of_even_diff σ U hU hP hc_even hcout hr₀ (div_nonneg hNpos.le (Real.sqrt_nonneg _))
      (div_lt_div_of_pos_right (hNlt.trans_le (by change vecNorm (Uᵀ *ᵥ w₀) ≤ _; linarith [hw0_le, hTge])) (Real.sqrt_pos.mpr hPp))
      (alpha_pos_mul_r0_le_win hP hσ₁.le hr₀ hThi (by linarith [show 0 ≤ r_perp0 + (3 / 2) * (ρ ^ 2 / r₀) * σ₁ by positivity])) heven_diff, ?_⟩
  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl
  · exact readout_gain_of_even_diff σ U hP hc_even hη₂ hr₀ heven_diff _ (fun ε => by linarith [hwinP T_amp le_rfl ε ⟨0, hM⟩, abs_nonneg (wPos T_amp ⬝ᵥ x_perp ⟨0, hM⟩)])
      (lt_of_lt_of_le (sq_pos_of_pos hσ₁) (by have h1 := pow_le_pow_left₀ hσ₁.le hTge 2; have h2 : vecNorm (Uᵀ *ᵥ wPos T_amp) ^ 2 = vecNormSq (Uᵀ *ᵥ wPos T_amp) := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _); linarith))
  · exact readout_gain_of_even_diff σ U hP hc_even hη₂ hr₀ heven_diff _ (fun ε => by linarith [hwinN T_amp le_rfl ε ⟨0, hM⟩, abs_nonneg (wNeg T_amp ⬝ᵥ x_perp ⟨0, hM⟩)]) hNsq_pos

/-! ## Part 4 — Era-1 Coarse Self-Quenching to Era-2 Fine Power-Folding Handoff -/

/-- **Era-1 Coarse Self-Quenching to Era-2 Fine Handoff** (exact affine secant). -/
theorem coarse_quench_to_fine_power_folding_handoff {C d P : ℕ}
    (hC : 1 ≤ C) (hP : 1 ≤ P) (hPd : P ≤ d) {q_C q_F B_back γ_C : ℝ} (hqF : 0 < q_F) (hB : 0 ≤ B_back)
    (hqC_bd : q_C ≤ ((C : ℝ) - 1) * Real.exp (-γ_C)) (hγC : Real.log (4 * ((C : ℝ) - 1) * max 1 B_back / q_F) ≤ γ_C)
    (σ : ℝ → ℝ) {h z₂ c₂ η η₂ c_out σ₁ r₀ : ℝ}
    (hc₂ : 0 < c₂) (hη : 0 < η) (hη₂ : 0 < η₂) (hcout : 0 < c_out) (hσ₁ : 0 < σ₁) (hr₀ : 0 < r₀)
    (hsec : ∀ u : ℝ, |u| ≤ h → symSecant σ h (z₂ + u) - symSecant σ h z₂ = c₂ * u)
    (heven_diff : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ h → (c₂ / 2) * (u₂ ^ 2 - u₁ ^ 2) ≤
      ((σ (z₂ + u₂) + σ (z₂ - u₂)) / 2 - σ z₂) - ((σ (z₂ + u₁) + σ (z₂ - u₁)) / 2 - σ z₂))
    (U : Matrix (Fin d) (Fin P) ℝ) (hU : Uᵀ * U = 1) (w₀ : Fin d → ℝ)
    (hw₀_norm : vecNormSq (Uᵀ *ᵥ w₀) = σ₁ ^ 2 * (P : ℝ) / (d : ℝ))
    (hγ_lt : η * c_out * c₂ * r₀ ^ 2 < 4) (hstep_rad : 2 * σ₁ * Real.sqrt ((P : ℝ) * r₀ ^ 2) ≤ h) :
    let R_U_sq : ℝ := (P : ℝ) * r₀ ^ 2; let γ : ℝ := (1 / 4) * η * c_out * c₂ * (R_U_sq / (P : ℝ))
    let q_eff : ℝ := q_F - B_back * q_C
    ((C : ℝ) - 1) * Real.exp (-γ_C) ≤ q_F / 4 ∧ B_back * q_C ≤ q_F / 4 ∧ (3 / 4 : ℝ) * q_F ≤ q_eff ∧
      ∃ T_amp : ℕ, 1 ≤ T_amp ∧ (T_amp : ℝ) ≤ Real.log ((d : ℝ) / (P : ℝ)) / γ + 1 ∧
        let α_pos := (1 + γ) ^ T_amp * (σ₁ / Real.sqrt (d : ℝ)); let α_neg := (1 - γ) ^ T_amp * (σ₁ / Real.sqrt (d : ℝ))
        let f_fold := foldedHypercubeNet σ U z₂ c_out α_pos α_neg; let μ_fold := c_out * c₂ * (α_pos ^ 2 - α_neg ^ 2) * R_U_sq
        0 < μ_fold ∧ 0 < (3 / 4 : ℝ) * q_F * μ_fold ∧ (∀ ε, μ_fold ≤ f_fold (hypercubePocket U r₀ ε) - f_fold 0) ∧
          (∀ ε, (3 / 4 : ℝ) * q_F * μ_fold ≤ q_eff * (f_fold (hypercubePocket U r₀ ε) - f_fold 0)) ∧
          (∀ ε₁ ε₂, f_fold (hypercubePocket U r₀ ε₁) = f_fold (hypercubePocket U r₀ ε₂)) ∧
          (∀ ε, RelLower (1 : Matrix (Fin 1) (Fin 1) ℝ) (gram (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => f_fold (hypercubePocket U r₀ ε) - f_fold 0)) (μ_fold ^ 2)) := by
  obtain ⟨hq1, hq2, hqeff⟩ := coarse_quench_cap hC hqF hB hqC_bd hγC
  obtain ⟨_, _, T_amp, hT1, hTu, _, _, _, _, _, _, ⟨hμp, hm, heq, _, hgram⟩, _⟩ :=
    rademacher_power_amplification_folds_exp_valleys hP hPd σ hc₂ hη hη₂ hcout hσ₁ hr₀ hsec heven_diff U hU w₀ hw₀_norm hγ_lt hstep_rad
  exact ⟨hq1, hq2, hqeff, T_amp, hT1, hTu, hμp, by positivity, hm, fun ε => mul_le_mul hqeff (hm ε) hμp.le (by linarith), heq, hgram⟩

/-- **Era-1 Coarse Self-Quenching to Era-2 Fine Handoff** (noisy two-point secant-cone band). -/
theorem coarse_quench_to_fine_curved_power_folding_handoff {C d P M : ℕ}
    (hC : 1 ≤ C) (hP : 1 ≤ P) (hPd : P ≤ d) (hM : 0 < M) {q_C q_F B_back γ_C : ℝ} (hqF : 0 < q_F) (hB : 0 ≤ B_back)
    (hqC_bd : q_C ≤ ((C : ℝ) - 1) * Real.exp (-γ_C)) (hγC : Real.log (4 * ((C : ℝ) - 1) * max 1 B_back / q_F) ≤ γ_C)
    (σ : ℝ → ℝ) {h z₂ c₂ c_even θ_curv η η₂ c_out σ₁ r₀ ρ r_perp0 r_win : ℝ}
    (hc₂ : 0 < c₂) (hc_even : 0 < c_even) (hθ_nn : 0 ≤ θ_curv) (hθ_le : θ_curv ≤ c₂ / 2)
    (hη : 0 < η) (hη₂ : 0 < η₂) (hcout : 0 < c_out) (hσ₁ : 0 < σ₁) (hr₀ : 0 < r₀) (hρ : 0 ≤ ρ) (hrp0 : 0 ≤ r_perp0)
    (hsec_cone : ∀ v u : ℝ, |v| + |u| ≤ r_win → |symSecant σ h (z₂ + v + u) - symSecant σ h (z₂ + v) - c₂ * u| ≤ θ_curv * |u|)
    (heven_diff : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ r_win → (c_even / 2) * (u₂ ^ 2 - u₁ ^ 2) ≤
      ((σ (z₂ + u₂) + σ (z₂ - u₂)) / 2 - σ z₂) - ((σ (z₂ + u₁) + σ (z₂ - u₁)) / 2 - σ z₂))
    (U : Matrix (Fin d) (Fin P) ℝ) (hU : Uᵀ * U = 1)
    (x_perp : Fin M → Fin d → ℝ) (horth_perp : ∀ k p, (Uᵀ *ᵥ x_perp k) p = 0)
    (hnorm_perp : ∀ k, vecNormSq (x_perp k) ≤ ρ ^ 2) (w₀ : Fin d → ℝ)
    (hw₀_norm : vecNormSq (Uᵀ *ᵥ w₀) = σ₁ ^ 2 * (P : ℝ) / (d : ℝ)) (hw₀_perp : ∀ k, |w₀ ⬝ᵥ x_perp k| ≤ r_perp0)
    (hγ_le : η * c_out * c₂ * r₀ ^ 2 ≤ 4 / 3)
    (hstep_rad : 2 * σ₁ * Real.sqrt ((P : ℝ) * r₀ ^ 2) + (r_perp0 + (3 / 2) * (ρ ^ 2 / r₀) * σ₁) ≤ r_win) :
    let R_U_sq : ℝ := (P : ℝ) * r₀ ^ 2; let γ : ℝ := (1 / 4) * η * c_out * c₂ * (R_U_sq / (P : ℝ))
    let q_eff : ℝ := q_F - B_back * q_C
    let wPos : ℕ → Fin d → ℝ := Nat.rec w₀ (fun _ w => noisySecantGradStep σ h z₂ η c_out U r₀ x_perp w)
    let wNeg : ℕ → Fin d → ℝ := Nat.rec w₀ (fun _ w => noisySecantGradStep σ h z₂ η (-c_out) U r₀ x_perp w)
    ((C : ℝ) - 1) * Real.exp (-γ_C) ≤ q_F / 4 ∧ B_back * q_C ≤ q_F / 4 ∧ (3 / 4 : ℝ) * q_F ≤ q_eff ∧
      ∃ T_amp : ℕ, 1 ≤ T_amp ∧ (T_amp : ℝ) ≤ 2 * Real.log ((d : ℝ) / (P : ℝ)) / γ + 1 ∧
        let α_pos := vecNorm (Uᵀ *ᵥ wPos T_amp) / Real.sqrt (P : ℝ); let α_neg := vecNorm (Uᵀ *ᵥ wNeg T_amp) / Real.sqrt (P : ℝ)
        let f_fold := foldedHypercubeNet σ U z₂ c_out α_pos α_neg; let μ_fold := c_out * c_even * (α_pos ^ 2 - α_neg ^ 2) * R_U_sq
        0 < μ_fold ∧ 0 < (3 / 4 : ℝ) * q_F * μ_fold ∧ (∀ ε, μ_fold ≤ f_fold (hypercubePocket U r₀ ε) - f_fold 0) ∧
          (∀ ε, (3 / 4 : ℝ) * q_F * μ_fold ≤ q_eff * (f_fold (hypercubePocket U r₀ ε) - f_fold 0)) ∧
          (∀ ε₁ ε₂, f_fold (hypercubePocket U r₀ ε₁) = f_fold (hypercubePocket U r₀ ε₂)) ∧
          (∀ ε, RelLower (1 : Matrix (Fin 1) (Fin 1) ℝ) (gram (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => f_fold (hypercubePocket U r₀ ε) - f_fold 0)) (μ_fold ^ 2)) := by
  obtain ⟨hq1, hq2, hqeff⟩ := coarse_quench_cap hC hqF hB hqC_bd hγC
  obtain ⟨_, _, T_amp, hT1, hTu, _, _, _, _, _, _, ⟨hμp, hm, heq, _, hgram⟩, _⟩ :=
    rademacher_curved_secant_power_amplification hP hPd hM σ hc₂ hc_even hθ_nn hθ_le hη hη₂ hcout hσ₁ hr₀ hρ hrp0
      hsec_cone heven_diff U hU x_perp horth_perp hnorm_perp w₀ hw₀_norm hw₀_perp hγ_le hstep_rad
  exact ⟨hq1, hq2, hqeff, T_amp, hT1, hTu, hμp, by positivity, hm, fun ε => mul_le_mul hqeff (hm ε) hμp.le (by linarith), heq, hgram⟩

/-! ## Part 5 — Concrete Curved `(M2)` Activation Witness (`silu`) -/

/-- Concrete noisy (`x_perp ≠ 0`) `silu` witness at `z₂ = 0`, `h = 1`, `r_win = 1 / 32`,
`c₂ = (e² + 2e - 1) / (2 (e + 1)²) > 3 / 8`, `c_even = 2 / 9`, `θ_curv = 5 / 32 ≤ c₂ / 2`. -/
theorem silu_curved_secant_folding_witness {d P M : ℕ} (hP : 1 ≤ P) (hPd : P ≤ d) (hM : 0 < M)
    {η η₂ c_out σ₁ r₀ ρ r_perp0 : ℝ}
    (hη : 0 < η) (hη₂ : 0 < η₂) (hcout : 0 < c_out) (hσ₁ : 0 < σ₁) (hr₀ : 0 < r₀)
    (hρ : 0 ≤ ρ) (hrp0 : 0 ≤ r_perp0)
    (U : Matrix (Fin d) (Fin P) ℝ) (hU : Uᵀ * U = 1)
    (x_perp : Fin M → Fin d → ℝ) (horth_perp : ∀ k p, (Uᵀ *ᵥ x_perp k) p = 0)
    (hnorm_perp : ∀ k, vecNormSq (x_perp k) ≤ ρ ^ 2) (w₀ : Fin d → ℝ)
    (hw₀_norm : vecNormSq (Uᵀ *ᵥ w₀) = σ₁ ^ 2 * (P : ℝ) / (d : ℝ))
    (hw₀_perp : ∀ k, |w₀ ⬝ᵥ x_perp k| ≤ r_perp0)
    (hγ_le : η * c_out * r₀ ^ 2 ≤ 8 / 3)
    (hstep_rad : 2 * σ₁ * Real.sqrt ((P : ℝ) * r₀ ^ 2) + (r_perp0 + (3 / 2) * (ρ ^ 2 / r₀) * σ₁) ≤ 1 / 32) :
    let c₂ : ℝ := (Real.exp 1 ^ 2 + 2 * Real.exp 1 - 1) / (2 * (Real.exp 1 + 1) ^ 2)
    let c_even : ℝ := 2 / 9; let θ_curv : ℝ := 5 / 32; let r_win : ℝ := 1 / 32
    let R_U_sq : ℝ := (P : ℝ) * r₀ ^ 2; let γ : ℝ := (1 / 4) * η * c_out * c₂ * (R_U_sq / (P : ℝ))
    let wPos : ℕ → Fin d → ℝ := Nat.rec w₀ (fun _ w => noisySecantGradStep silu 1 0 η c_out U r₀ x_perp w)
    let wNeg : ℕ → Fin d → ℝ := Nat.rec w₀ (fun _ w => noisySecantGradStep silu 1 0 η (-c_out) U r₀ x_perp w)
    r_win ≤ 1 ∧ (3 / 8 : ℝ) < c₂ ∧ 0 < c_even ∧ 0 < θ_curv ∧ θ_curv ≤ c₂ / 2 ∧
      (∀ v u : ℝ, |v| + |u| ≤ r_win →
        |symSecant silu 1 (v + u) - symSecant silu 1 v - c₂ * u| ≤ θ_curv * |u|) ∧
      (∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ r_win → (c_even / 2) * (u₂ ^ 2 - u₁ ^ 2) ≤
        ((silu (0 + u₂) + silu (0 - u₂)) / 2 - silu 0) - ((silu (0 + u₁) + silu (0 - u₁)) / 2 - silu 0)) ∧
      0 < γ ∧ γ ≤ 1 / 3 ∧ ∃ T_amp : ℕ, 1 ≤ T_amp ∧ (T_amp : ℝ) ≤ 2 * Real.log ((d : ℝ) / (P : ℝ)) / γ + 1 ∧
        σ₁ ≤ vecNorm (Uᵀ *ᵥ wPos T_amp) ∧ vecNorm (Uᵀ *ᵥ wPos T_amp) ≤ 2 * σ₁ ∧
        0 < vecNormSq (Uᵀ *ᵥ wNeg T_amp) ∧ vecNormSq (Uᵀ *ᵥ wNeg T_amp) < vecNormSq (Uᵀ *ᵥ w₀) ∧
        (let α_pos := vecNorm (Uᵀ *ᵥ wPos T_amp) / Real.sqrt (P : ℝ); let α_neg := vecNorm (Uᵀ *ᵥ wNeg T_amp) / Real.sqrt (P : ℝ)
         let f_fold := foldedHypercubeNet silu U 0 c_out α_pos α_neg; let μ_fold := c_out * c_even * (α_pos ^ 2 - α_neg ^ 2) * R_U_sq
         0 < μ_fold ∧ (∀ ε, μ_fold ≤ f_fold (hypercubePocket U r₀ ε) - f_fold 0) ∧
           (∀ ε₁ ε₂, f_fold (hypercubePocket U r₀ ε₁) = f_fold (hypercubePocket U r₀ ε₂)) ∧
           (∀ ε, RelLower (1 : Matrix (Fin 1) (Fin 1) ℝ) (gram (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => f_fold (hypercubePocket U r₀ ε) - f_fold 0)) (μ_fold ^ 2))) := by
  intro c₂ c_even θ_curv r_win R_U_sq γ wPos wNeg
  obtain ⟨hc2_lo, hc2_hi, hθ_le, _, hcone, hev⟩ := silu_symSecant_two_point_quad_and_even_bounds
  have hcone' : ∀ v u : ℝ, |v| + |u| ≤ r_win →
      |symSecant silu 1 (0 + v + u) - symSecant silu 1 (0 + v) - c₂ * u| ≤ θ_curv * |u| :=
    fun v u hvu => by rw [zero_add]; exact hcone v u hvu
  have hev' : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ r_win → (c_even / 2) * (u₂ ^ 2 - u₁ ^ 2) ≤
      ((silu (0 + u₂) + silu (0 - u₂)) / 2 - silu 0) - ((silu (0 + u₁) + silu (0 - u₁)) / 2 - silu 0) :=
    fun u₁ u₂ h1 h12 h2 => by
      rw [zero_add, zero_sub, zero_add, zero_sub]
      exact hev u₁ u₂ h1 h12 (h2.trans (by norm_num [r_win]))
  obtain ⟨hγp, hγ1, T_amp, hT1, hTu, _, ⟨hTge, hThi⟩, _, hNpos, hNlt, _, ⟨hμp, hm, heq, _, hgram⟩, _⟩ :=
    rademacher_curved_secant_power_amplification hP hPd hM silu (h := 1) (z₂ := 0) (r_win := r_win)
      (by linarith : 0 < c₂) (by norm_num : (0 : ℝ) < c_even)
      (by norm_num : (0 : ℝ) ≤ θ_curv) hθ_le hη hη₂ hcout hσ₁ hr₀ hρ hrp0
      hcone' hev' U hU x_perp horth_perp hnorm_perp
      w₀ hw₀_norm hw₀_perp (by nlinarith [show 0 ≤ η * c_out * r₀ ^ 2 by positivity]) hstep_rad
  exact ⟨by norm_num, hc2_lo, by norm_num, by norm_num, hθ_le, hcone, hev', hγp, hγ1, T_amp, hT1, hTu, hTge, hThi, hNpos, hNlt, hμp, hm, heq, hgram⟩

end
end Paper.Chapters.Ch15_SpacetimeRatchetClosure.MultimodalPowerFolding
