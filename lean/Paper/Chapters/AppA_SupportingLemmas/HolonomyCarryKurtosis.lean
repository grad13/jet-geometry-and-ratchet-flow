module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.CoherentFitting.SpectralAndHinges.FlatMinimaPrimitives
public import Paper.Library.CoherentFitting.SpectralAndHinges.KurtosisFiberFreezingThreshold
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# `Paper.Chapters.AppA_SupportingLemmas.HolonomyCarryKurtosis`

Appendix A Supporting Lemmas (`\label{thm:6-5}`, `\label{thm:6-6-flat-upgrades}`,
`\label{thm:6-7-kurtosis-freezing}`):
Holonomy Carry Gate, Stochastic Fiber-Freezing Threshold, and Directional-Kurtosis Law.
-/

namespace Paper.Chapters.AppA_SupportingLemmas.HolonomyCarryKurtosis

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.CoherentFitting.SpectralAndHinges.FlatMinimaPrimitives
open Paper.Library.CoherentFitting.SpectralAndHinges.KurtosisFiberFreezingThreshold
open Matrix
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 6.5 (Nyquist Ceiling & Coherent vs. Incoherent Carry Gating)**:
1. **Part A Nyquist ceiling**: For step size `η > 0` and curvature `lam > 0`,
   `|1 - η * lam| < 1 ↔ lam < 2 / η`.
2. **Part B Coherent Carry gating**: For `M ≥ 1` mini-batches `r m = r_bar + r_tilde m` with
   `∑ m, r_tilde m = 0`, the cycle-averaged Carry `(1 / M) * ∑ m, r m q` equals `r_bar q`.
   In particular, pure incoherent noise (`r_bar q = 0`) cancels identically (`= 0`), whereas
   coherent signal (`r_bar q < 0`) survives with strictly negative average (`< 0`). -/
theorem nyquist_ceiling_and_coherent_carry_gating
    {F : Type*} [AddCommGroup F] [Module ℝ F] :
    (∀ η lam : ℝ, 0 < η → 0 < lam → (|1 - η * lam| < 1 ↔ lam < 2 / η)) ∧
    (∀ (M : ℕ), 1 ≤ M → ∀ (r r_tilde : Fin M → (F →ₗ[ℝ] ℝ)) (r_bar : F →ₗ[ℝ] ℝ),
      (∀ m : Fin M, r m = r_bar + r_tilde m) →
      (∑ m : Fin M, r_tilde m = 0) →
      ∀ q : F,
        (1 / (M : ℝ)) * ∑ m : Fin M, r m q = r_bar q ∧
        (r_bar q = 0 → (1 / (M : ℝ)) * ∑ m : Fin M, r m q = 0) ∧
        (r_bar q < 0 → (1 / (M : ℝ)) * ∑ m : Fin M, r m q < 0)) := by
  refine ⟨?_, ?_⟩
  · intro η lam hη hlam
    rw [abs_lt, lt_div_iff₀ hη]
    constructor
    · intro ⟨hlo, _⟩
      rw [mul_comm]
      linarith
    · intro hlt
      have hmul : 0 < η * lam := mul_pos hη hlam
      rw [mul_comm] at hlt
      constructor <;> linarith
  · intro M hM r r_tilde r_bar h_decomp h_zero_mean q
    have havg : (1 / (M : ℝ)) * ∑ m : Fin M, r m q = r_bar q :=
      carry_cycle_average hM r r_tilde r_bar h_decomp h_zero_mean q
    refine ⟨havg, ?_, ?_⟩
    · intro h0
      rw [havg, h0]
    · intro hneg
      rw [havg]
      exact hneg



/-- **Proposition 5.3b (Sequential 2-Batch Mini-Batch SGD Singular-Fiber Freezing vs. Full-Batch GD)**:
Two-step identity `(1 + η(μ_B + σ))(1 + η(μ_B - σ)) = (1 + η μ_B)² - η² σ²`, full-batch GD escape
`1 < (1 + η μ_B)²`, and 2-batch SGD contraction `< 1` on `2 μ_B / η + μ_B² < σ² < 2 / η² + 2 μ_B / η + μ_B²`. -/
theorem minibatch_singular_freezing
    {η μ_B σ : ℝ} (hη : 0 < η) (hμ : 0 < μ_B) :
    ((1 + η * (μ_B + σ)) * (1 + η * (μ_B - σ)) = (1 + η * μ_B) ^ 2 - η ^ 2 * σ ^ 2) ∧
    (1 < (1 + η * μ_B) ^ 2) ∧
    ((2 * μ_B / η + μ_B ^ 2 < σ ^ 2 ∧ σ ^ 2 < 2 / η ^ 2 + 2 * μ_B / η + μ_B ^ 2) →
      |(1 + η * (μ_B + σ)) * (1 + η * (μ_B - σ))| < 1) := by
  have hid : (1 + η * (μ_B + σ)) * (1 + η * (μ_B - σ)) =
      (1 + η * μ_B) ^ 2 - η ^ 2 * σ ^ 2 := by ring
  have hgd : 1 < (1 + η * μ_B) ^ 2 := by
    have hprod : 0 < η * μ_B := mul_pos hη hμ
    nlinarith
  refine ⟨hid, hgd, ?_⟩
  rintro ⟨hlo, hhi⟩
  rw [hid, abs_lt]
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have h1 : 2 * η * μ_B + η ^ 2 * μ_B ^ 2 < η ^ 2 * σ ^ 2 := by
    have := mul_lt_mul_of_pos_left hlo hη2
    have hmul : η ^ 2 * (2 * μ_B / η + μ_B ^ 2) = 2 * η * μ_B + η ^ 2 * μ_B ^ 2 := by
      field_simp [hη.ne']
    linarith
  have h2 : η ^ 2 * σ ^ 2 < 2 + 2 * η * μ_B + η ^ 2 * μ_B ^ 2 := by
    have := mul_lt_mul_of_pos_left hhi hη2
    have hmul : η ^ 2 * (2 / η ^ 2 + 2 * μ_B / η + μ_B ^ 2) =
        2 + 2 * η * μ_B + η ^ 2 * μ_B ^ 2 := by
      field_simp [hη.ne']
    linarith
  constructor <;> nlinarith

/-- **Multidimensional Singular-Fiber Freezing Effective-Rank Threshold (`d_eff(Σ_X) < 4`)**:
1. Top-eigenvector `O(η²)` Lyapunov coefficient equals `σ² λ₁² (tr_Σ / λ₁ - 4) < 0 ↔ tr_Σ / λ₁ < 4`.
2. When `4 < tr_Σ / λ₁`, `σ² (q_u (tr_Σ - 4 q_u) + 2 (nrm2 - q_u²)) > 0` uniformly over `S^{d-1}`. -/
theorem multidim_effective_rank_threshold
    {σ lam1 tr_Sigma : ℝ} (hσ : 0 < σ) (hlam : 0 < lam1) :
    (σ ^ 2 * lam1 * (tr_Sigma - lam1) - 3 * σ ^ 2 * lam1 ^ 2 =
      σ ^ 2 * lam1 ^ 2 * (tr_Sigma / lam1 - 4)) ∧
    (σ ^ 2 * lam1 * (tr_Sigma - lam1) - 3 * σ ^ 2 * lam1 ^ 2 < 0 ↔
      tr_Sigma / lam1 < 4) ∧
    (∀ q_u nrm2 : ℝ, 0 < q_u → q_u ≤ lam1 → q_u ^ 2 ≤ nrm2 → 4 < tr_Sigma / lam1 →
      0 < σ ^ 2 * (q_u * (tr_Sigma - 4 * q_u) + 2 * (nrm2 - q_u ^ 2))) := by
  have hfac : σ ^ 2 * lam1 * (tr_Sigma - lam1) - 3 * σ ^ 2 * lam1 ^ 2 =
      σ ^ 2 * lam1 ^ 2 * (tr_Sigma / lam1 - 4) := by
    field_simp [hlam.ne']
    ring
  refine ⟨hfac, ?_, ?_⟩
  · rw [hfac]
    have hpos : 0 < σ ^ 2 * lam1 ^ 2 := mul_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hlam)
    constructor
    · intro hlt
      have : tr_Sigma / lam1 - 4 < 0 := by nlinarith
      linarith
    · intro hlt
      have : tr_Sigma / lam1 - 4 < 0 := by linarith
      exact mul_neg_of_pos_of_neg hpos this
  · intro q_u nrm2 hq hq_le hcs hdeff
    have htr : 4 * lam1 < tr_Sigma := (lt_div_iff₀ hlam).mp hdeff
    have h1 : 0 < q_u * (tr_Sigma - 4 * q_u) := mul_pos hq (by linarith)
    have h2 : 0 ≤ 2 * (nrm2 - q_u ^ 2) := by linarith
    exact mul_pos (sq_pos_of_pos hσ) (by linarith)

/-- **Master Theorem 2A (`universal_kurtosis_fiber_freezing_threshold`)**:
For ANY unit vector `u : I → ℝ` with longitudinal–transverse variance factorization
`crossPerpMom w x u = longVar w x u * (totalTrace w x - longVar w x u)`, stochastic fiber
freezing holds **if and only if `d_eff(u) < 1 + κ_4(u)`**. -/
theorem universal_kurtosis_fiber_freezing_threshold {S I : Type*} [Fintype S] [Fintype I]
    (w : S → ℝ) (x : S → I → ℝ) {u : I → ℝ} (_hu : dotProduct u u = 1)
    {σ_ξ_sq : ℝ} (hσ : 0 < σ_ξ_sq) (hlam : 0 < longVar w x u)
    (hfact : crossPerpMom w x u = longVar w x u * (totalTrace w x - longVar w x u)) :
    crossPerpMom w x u = (longVar w x u) ^ 2 * (effDim w x u - 1) ∧
    secondOrderLogDrift w x σ_ξ_sq u =
      (1 / 2 : ℝ) * σ_ξ_sq * (longVar w x u) ^ 2 * (effDim w x u - (1 + dirKurtosis w x u)) ∧
    (secondOrderLogDrift w x σ_ξ_sq u < 0 ↔ effDim w x u < 1 + dirKurtosis w x u) :=
  kurtosis_log_drift_factorization w x hσ hlam hfact

/-- **Theorem 3 (`sparse_heavy_tail_high_dim_freezing_vs_elliptical_barrier`)**:
(1) Arbitrary-dimension rotated sparse-Rademacher ensemble (`|I| ≥ 2`, `p * a² = 1`) has
`d_eff = |I|`, `κ_4 = 1 / p`, and freezes (`secondOrderLogDrift < 0`) whenever `p < 1 / (|I| - 1)`.
(2) Multiplying any Gaussian-moment base ensemble (`κ_4 = 3`) by any independent radial scale
variable (`E[r²] = 1`, `E[r⁴] = α_4 > 0`) inflates kurtosis to `3 α_4` while scaling `crossPerpMom`
identically by `α_4`, keeping the Gaussian `d_eff < 4` threshold strictly invariant. -/
theorem sparse_heavy_tail_high_dim_freezing_vs_elliptical_barrier :
    (∀ {I : Type*} [Fintype I] [DecidableEq I] (_hcard : 2 ≤ Fintype.card I)
      {O : Matrix I I ℝ} (_hO : Oᵀ * O = 1) (i₀ : I) {p a σ_ξ_sq : ℝ}
      (_hp0 : 0 < p) (_hp1 : p ≤ 1) (_hpa : p * a ^ 2 = 1) (_hσ : 0 < σ_ξ_sq),
      let w := sparseRadWeight I p; let x := sparseRadFeat O a; let u := O *ᵥ Pi.single i₀ 1
      (∑ ω : I → Fin 3, w ω) = 1 ∧ (∀ ω : I → Fin 3, 0 ≤ w ω) ∧
      effDim w x u = (Fintype.card I : ℝ) ∧ dirKurtosis w x u = 1 / p ∧
      (p < 1 / ((Fintype.card I : ℝ) - 1) → secondOrderLogDrift w x σ_ξ_sq u < 0)) ∧
    (∀ {R S I : Type*} [Fintype R] [Fintype S] [Fintype I]
      (w_rad : R → ℝ) (r : R → ℝ) (w_base : S → ℝ) (z : S → I → ℝ)
      {u : I → ℝ} (_hu : dotProduct u u = 1) {α_4 σ_ξ_sq : ℝ}
      (_hr2 : (∑ q : R, w_rad q * (r q) ^ 2) = 1) (_hr4 : (∑ q : R, w_rad q * (r q) ^ 4) = α_4)
      (_hα : 0 < α_4) (_hσ : 0 < σ_ξ_sq) (_hlam : 0 < longVar w_base z u)
      (_hgauss4 : fourthMom w_base z u = 3 * (longVar w_base z u) ^ 2)
      (_hfact : crossPerpMom w_base z u =
        longVar w_base z u * (totalTrace w_base z - longVar w_base z u)),
      let w_mix : R × S → ℝ := fun qs => w_rad qs.1 * w_base qs.2
      let x_mix : R × S → I → ℝ := fun qs => r qs.1 • z qs.2
      effDim w_mix x_mix u = effDim w_base z u ∧ dirKurtosis w_mix x_mix u = 3 * α_4 ∧
      secondOrderLogDrift w_mix x_mix σ_ξ_sq u =
        (1 / 2 : ℝ) * σ_ξ_sq * (longVar w_base z u) ^ 2 * α_4 * (effDim w_base z u - 4) ∧
      (secondOrderLogDrift w_mix x_mix σ_ξ_sq u < 0 ↔ effDim w_mix x_mix u < 4)) := by
  refine ⟨?_, ?_⟩
  · intro I _ _ hcard O hO i₀ p a σ_ξ_sq hp0 hp1 hpa hσ w x u
    obtain ⟨hm0, hm2, hm4⟩ := sparseRadMarginal_moments hp0.ne' hpa
    let z : (I → Fin 3) → I → ℝ := fun ω i => sparseRadMarginalVal a (ω i)
    have hw_sum : (∑ ω : I → Fin 3, w ω) = 1 := by
      dsimp [w, sparseRadWeight]; rw [← Fintype.prod_sum (fun (_ : I) c => sparseRadMarginalW p c)]
      exact Finset.prod_eq_one fun _ _ => hm0
    have hw1_nn : ∀ c : Fin 3, 0 ≤ sparseRadMarginalW p c := fun c => by
      fin_cases c <;> simp [sparseRadMarginalW] <;> linarith
    have hw_nn : ∀ ω : I → Fin 3, 0 ≤ w ω := fun ω => Finset.prod_nonneg fun i _ => hw1_nn (ω i)
    have hz2 : ∀ j : I, (∑ ω : I → Fin 3, w ω * (z ω j) ^ 2) = 1 := fun j => by
      dsimp [w, z, sparseRadWeight]
      rw [prod_expect_single hm0 j (fun c => (sparseRadMarginalVal a c) ^ 2), hm2]
    have hz4 : (∑ ω : I → Fin 3, w ω * (z ω i₀) ^ 4) = 1 / p := by
      dsimp [w, z, sparseRadWeight]
      rw [prod_expect_single hm0 i₀ (fun c => (sparseRadMarginalVal a c) ^ 4), hm4]
    have hindep : ∀ j : I, j ≠ i₀ →
        (∑ ω : I → Fin 3, w ω * ((z ω i₀) ^ 2 * (z ω j) ^ 2)) =
          (∑ ω : I → Fin 3, w ω * (z ω i₀) ^ 2) * (∑ ω : I → Fin 3, w ω * (z ω j) ^ 2) :=
      fun j hj => by
        rw [hz2 i₀, hz2 j]; dsimp [w, z, sparseRadWeight]
        rw [prod_expect_pair hm0 hj (fun c => (sparseRadMarginalVal a c) ^ 2)
          (fun c => (sparseRadMarginalVal a c) ^ 2), hm2]
    have hlam_z : 0 < ∑ ω : I → Fin 3, w ω * (z ω i₀) ^ 2 := by rw [hz2 i₀]; norm_num
    have hrot := rotated_ica_principal_axis_kurtosis_threshold w z hO i₀ hσ hlam_z hindep
    change dotProduct u u = 1 ∧ longVar w x u = _ ∧ totalTrace w x = totalTrace w z ∧
      crossPerpMom w x u = _ ∧ (secondOrderLogDrift w x σ_ξ_sq u < 0 ↔ _) at hrot
    have hlong1 : longVar w x u = 1 := by rw [hrot.2.1, hz2 i₀]
    have htr_card : totalTrace w x = (Fintype.card I : ℝ) := by
      rw [hrot.2.2.1]; unfold totalTrace; simp_rw [normSq_eq_sum_sq, Finset.mul_sum]
      rw [Finset.sum_comm]; simp_rw [hz2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hfourth_u : fourthMom w x u = 1 / p := by
      unfold fourthMom
      have hproj : ∀ ω : I → Fin 3, dotProduct (x ω) u = z ω i₀ := fun ω => by
        dsimp [x, u, sparseRadFeat, z]; rw [dotProduct_mulVec_orthogonal hO]
        simp [dotProduct, Pi.single_apply]
      simp_rw [hproj, hz4]
    have heff : effDim w x u = (Fintype.card I : ℝ) := by unfold effDim; rw [htr_card, hlong1, div_one]
    have hkurt : dirKurtosis w x u = 1 / p := by unfold dirKurtosis; rw [hfourth_u, hlong1]; ring
    refine ⟨hw_sum, hw_nn, heff, hkurt, fun hp_lt => hrot.2.2.2.2.mpr ?_⟩
    change effDim w x u < 1 + dirKurtosis w x u; rw [heff, hkurt]
    have hd1 : (0 : ℝ) < (Fintype.card I : ℝ) - 1 := by
      linarith [show (2 : ℝ) ≤ Fintype.card I by exact_mod_cast hcard]
    have hdiv : (Fintype.card I : ℝ) - 1 < 1 / p :=
      (lt_div_iff₀ hp0).mpr (by linarith [(lt_div_iff₀ hd1).mp hp_lt])
    linarith
  · intro R S I _ _ _ w_rad r w_base z u hu α_4 σ_ξ_sq hr2 hr4 hα hσ hlam hgauss4 hfact w_mix x_mix
    have hlong_mix : longVar w_mix x_mix u = longVar w_base z u := by
      unfold longVar
      have h := prod_factor_sum (fun q => w_rad q * (r q) ^ 2)
        (fun s => w_base s * (dotProduct (z s) u) ^ 2)
      rw [hr2, one_mul] at h; refine (Finset.sum_congr rfl fun qs _ => ?_).trans h
      dsimp [w_mix, x_mix]; simp only [smul_dotProduct, smul_eq_mul]; ring
    have htr_mix : totalTrace w_mix x_mix = totalTrace w_base z := by
      unfold totalTrace
      have h := prod_factor_sum (fun q => w_rad q * (r q) ^ 2) (fun s => w_base s * normSq (z s))
      rw [hr2, one_mul] at h; refine (Finset.sum_congr rfl fun qs _ => ?_).trans h
      dsimp [w_mix, x_mix]; unfold normSq; simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    have hfourth_mix : fourthMom w_mix x_mix u = α_4 * fourthMom w_base z u := by
      unfold fourthMom
      have h := prod_factor_sum (fun q => w_rad q * (r q) ^ 4)
        (fun s => w_base s * (dotProduct (z s) u) ^ 4)
      rw [hr4] at h; refine (Finset.sum_congr rfl fun qs _ => ?_).trans h
      dsimp [w_mix, x_mix]; simp only [smul_dotProduct, smul_eq_mul]; ring
    have hcross_mix : crossPerpMom w_mix x_mix u = α_4 * crossPerpMom w_base z u := by
      unfold crossPerpMom
      have h := prod_factor_sum (fun q => w_rad q * (r q) ^ 4)
        (fun s => w_base s * ((dotProduct (z s) u) ^ 2 * normSq (z s - (dotProduct (z s) u) • u)))
      rw [hr4] at h; refine (Finset.sum_congr rfl fun qs _ => ?_).trans h
      dsimp [w_mix, x_mix]
      have hperp_r : normSq (r qs.1 • z qs.2 - (dotProduct (r qs.1 • z qs.2) u) • u) =
          (r qs.1) ^ 2 * normSq (z qs.2 - (dotProduct (z qs.2) u) • u) := by
        have hvec : r qs.1 • z qs.2 - (dotProduct (r qs.1 • z qs.2) u) • u =
            r qs.1 • (z qs.2 - (dotProduct (z qs.2) u) • u) := by
          simp only [smul_dotProduct, smul_eq_mul, mul_smul, smul_sub]
        rw [hvec]; unfold normSq; simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [hperp_r]; simp only [smul_dotProduct, smul_eq_mul]; ring
    have heff_mix : effDim w_mix x_mix u = effDim w_base z u := by unfold effDim; rw [htr_mix, hlong_mix]
    have hkurt_mix : dirKurtosis w_mix x_mix u = 3 * α_4 := by unfold dirKurtosis; rw [hfourth_mix, hlong_mix, hgauss4]; field_simp [hlam.ne']
    have hbase_cross := (universal_kurtosis_fiber_freezing_threshold w_base z hu hσ hlam hfact).1
    have hdrift_mix : secondOrderLogDrift w_mix x_mix σ_ξ_sq u =
        (1 / 2 : ℝ) * σ_ξ_sq * (longVar w_base z u) ^ 2 * α_4 * (effDim w_base z u - 4) := by
      unfold secondOrderLogDrift; rw [hcross_mix, hfourth_mix, hbase_cross, hgauss4]; ring
    have hpos : 0 < (1 / 2 : ℝ) * σ_ξ_sq * (longVar w_base z u) ^ 2 * α_4 := by positivity
    refine ⟨heff_mix, hkurt_mix, hdrift_mix, ?_⟩; rw [hdrift_mix, heff_mix]
    exact ⟨fun h => by by_contra hge; push Not at hge; linarith [mul_nonneg hpos.le (sub_nonneg.mpr hge)],
      fun h => mul_neg_of_pos_of_neg hpos (sub_neg.mpr h)⟩

end
end
end Paper.Chapters.AppA_SupportingLemmas.HolonomyCarryKurtosis
