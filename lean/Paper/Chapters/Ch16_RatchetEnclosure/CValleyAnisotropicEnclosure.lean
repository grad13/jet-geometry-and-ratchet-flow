module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Chapters.Ch16_RatchetEnclosure.ContinuousMeasureValleyEnclosure
public import Paper.Chapters.Ch15_SpacetimeRatchetClosure.ResidualDepthBypass
public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCWiring.ValleyQuotientMargin

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.CValleyAnisotropicEnclosure`

Purges scalar isotropic `C_II`, impossible `λ_coh > a`, and fine cell-mesh factors (`M_1, M_core, 1/λ_tr`):
1. Pure `λ_coh > c_trans` anisotropic SNR amplification (`anisotropic_directional_snr_amplification`),
   impossibility of `λ_coh > a` (`coherent_gain_le_opNorm_impossibility`), and diagonal witness
   (`diagonal_anisotropic_layer_feasible_while_lam_gt_opNorm_impossible`).
2. Final-layer anisotropic floor `ε_floor^{aniso}` (`anisoIntraEnergy`,
   `anisotropic_final_layer_floor_kills_ambient_dim`) killing ambient noise `E_perp = (d - r_low) σ₀²`.
3. Coarse `C`-valley (`A_cell = Fin C`) Borel test-risk enclosure
   (`c_valley_coarse_borel_test_risk_enclosure`, `c_valley_coarse_borel_test_risk_of_ce_loss`).
4. Concrete non-vacuous `{0, 1}^d ⊂ [0, 1]^d` product Borel probability witness
   (`unitCube_c_valley_anisotropic_nonvacuous_witness`, zero `volume`/calculus)
   achieving risk `< 1/4` for every `d ≥ 1` at depth `L ≥ log(d) / (2 log 2)`.
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.CValleyAnisotropicEnclosure

open Matrix MeasureTheory
open scoped BigOperators Classical Matrix
open Paper.Definition.TrainingAxioms.T1_DataLaplacian Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm)
open Paper.Library.CoherentFitting.RatchetEnclosure.DensityValleyGeneralization (vecSq_nonneg l2_logit_perturbation_sqrt_two_margin_transfer)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring (valleyCard valleyAvg lse_valley_quotient_identity_and_margin_discharge)
open Paper.Chapters.Ch15_SpacetimeRatchetClosure.ResidualDepthBypass (orthPerp InDistortionCone orthPerp_pythagoras)

noncomputable section
set_option autoImplicit false

private lemma sum_ite_val_zero {d : ℕ} (hd : 1 ≤ d) (g : Fin d → ℝ) :
    ∑ k : Fin d, (if k.val = 0 then g k else 0) = g ⟨0, hd⟩ := by
  have h : ∀ k : Fin d, (if k.val = 0 then g k else 0) = if k = ⟨0, hd⟩ then g k else 0 := fun k => by
    by_cases hk : k.val = 0
    · have : k = ⟨0, hd⟩ := Fin.ext hk; simp [this]
    · have : k ≠ ⟨0, hd⟩ := fun he => hk (congrArg Fin.val he); simp [hk, this]
  simp [h]

private lemma coord0_Q_props {d : ℕ} (hd : 1 ≤ d) :
    let Q : Matrix (Fin d) (Fin 1) ℝ := fun i _ => if i.val = 0 then 1 else 0
    Qᵀ * Q = 1 ∧ (∀ u : Fin d → ℝ, (Qᵀ *ᵥ u) 0 = u ⟨0, hd⟩) ∧
    (∀ (u : Fin d → ℝ) (i : Fin d), orthPerp Q u i = if i.val = 0 then 0 else u i) := by
  intro Q
  have hQT : ∀ u : Fin d → ℝ, (Qᵀ *ᵥ u) 0 = u ⟨0, hd⟩ := fun u => by
    change ∑ k : Fin d, (if k.val = 0 then (1 : ℝ) else 0) * u k = u ⟨0, hd⟩
    simp only [ite_mul, one_mul, zero_mul]; exact sum_ite_val_zero hd u
  refine ⟨by ext i j; fin_cases i; fin_cases j
             change ∑ k : Fin d, (if k.val = 0 then (1 : ℝ) else 0) * (if k.val = 0 then (1 : ℝ) else 0) = 1
             simp only [ite_mul, one_mul, zero_mul]; simpa using sum_ite_val_zero hd (fun k => if k.val = 0 then (1 : ℝ) else 0),
    hQT, fun u i => by
      change u i - ∑ j : Fin 1, Q i j * (Qᵀ *ᵥ u) j = _; rw [Fin.sum_univ_one, hQT]; dsimp only [Q]
      split_ifs with hi
      · rw [show i = ⟨0, hd⟩ from Fin.ext hi]; simp
      · simp⟩

/-! ## Section 1 — Pure `λ_coh > c_trans` Anisotropic SNR Amplification -/

/-- **Pure `λ_coh > c_trans` Anisotropic SNR Amplification (ZERO `λ_coh > a`)**. -/
theorem anisotropic_directional_snr_amplification
    {m : ℕ → ℕ} {r_task : ℕ} (L : ℕ) (h : ∀ ℓ : ℕ, (Fin (m 0) → ℝ) → Fin (m ℓ) → ℝ) (h0 : ∀ z : Fin (m 0) → ℝ, h 0 z = z)
    (Q : ∀ ℓ : ℕ, Matrix (Fin (m ℓ)) (Fin r_task) ℝ) (hQL : (Q L)ᵀ * Q L = 1)
    {lam_coh c_trans : ℝ} (hct_nn : 0 ≤ c_trans) (hct_lt : c_trans < lam_coh) (x x' : Fin (m 0) → ℝ)
    (hcoh : ∀ ℓ, ℓ < L → lam_coh * vecNorm ((Q ℓ)ᵀ *ᵥ (h ℓ x - h ℓ x')) ≤ vecNorm ((Q (ℓ + 1))ᵀ *ᵥ (h (ℓ + 1) x - h (ℓ + 1) x')))
    (htrans : ∀ ℓ, ℓ < L → vecNorm (orthPerp (Q (ℓ + 1)) (h (ℓ + 1) x - h (ℓ + 1) x')) ≤ c_trans * vecNorm (orthPerp (Q ℓ) (h ℓ x - h ℓ x'))) :
    let Δx := x - x'; let ΔhL := h L x - h L x'
    (0 ≤ c_trans / lam_coh ∧ c_trans / lam_coh < 1) ∧
    (lam_coh ^ L * vecNorm ((Q 0)ᵀ *ᵥ Δx) ≤ vecNorm ((Q L)ᵀ *ᵥ ΔhL) ∧
      vecNorm (orthPerp (Q L) ΔhL) ≤ c_trans ^ L * vecNorm (orthPerp (Q 0) Δx)) ∧
    vecNormSq (orthPerp (Q L) ΔhL) ≤ c_trans ^ (2 * L) * vecNormSq (orthPerp (Q 0) Δx) ∧
    (0 < vecNormSq ((Q 0)ᵀ *ᵥ Δx) → vecNormSq (orthPerp (Q L) ΔhL) / vecNormSq ((Q L)ᵀ *ᵥ ΔhL) ≤ (c_trans / lam_coh) ^ (2 * L) * (vecNormSq (orthPerp (Q 0) Δx) / vecNormSq ((Q 0)ᵀ *ᵥ Δx))) ∧
    (∀ ζ : ℝ, 0 ≤ ζ → InDistortionCone (Q 0) ζ Δx → InDistortionCone (Q L) ((c_trans / lam_coh) ^ L * ζ) ΔhL ∧ vecNormSq ΔhL ≤ (1 + (c_trans / lam_coh) ^ (2 * L) * ζ ^ 2) * vecNormSq ((Q L)ᵀ *ᵥ ΔhL)) := by
  intro Δx ΔhL; have hlam : 0 < lam_coh := lt_of_le_of_lt hct_nn hct_lt; have hrat_nn : 0 ≤ c_trans / lam_coh := div_nonneg hct_nn hlam.le
  have hind : ∀ k : ℕ, k ≤ L → lam_coh ^ k * vecNorm ((Q 0)ᵀ *ᵥ Δx) ≤ vecNorm ((Q k)ᵀ *ᵥ (h k x - h k x')) ∧
      vecNorm (orthPerp (Q k) (h k x - h k x')) ≤ c_trans ^ k * vecNorm (orthPerp (Q 0) Δx) := by
    intro k; induction k with
    | zero => intro _; simp [Δx, h0]
    | succ k ih =>
      intro hkL; have hk : k < L := Nat.lt_of_succ_le hkL; obtain ⟨hPk, hTk⟩ := ih (Nat.le_of_lt hk)
      refine ⟨?_, (htrans k hk).trans ((mul_le_mul_of_nonneg_left hTk hct_nn).trans_eq (by rw [pow_succ]; ring))⟩
      rw [pow_succ, mul_comm (lam_coh ^ k), mul_assoc]; exact (mul_le_mul_of_nonneg_left hPk hlam.le).trans (hcoh k hk)
  obtain ⟨hP, hT⟩ := hind L le_rfl
  have hT_sq : vecNormSq (orthPerp (Q L) ΔhL) ≤ c_trans ^ (2 * L) * vecNormSq (orthPerp (Q 0) Δx) := by
    have hs := pow_le_pow_left₀ (vecNorm_nonneg _) hT 2; rwa [sq_vecNorm, mul_pow, sq_vecNorm, ← pow_mul, mul_comm L 2] at hs
  have hlamL : 0 < lam_coh ^ L := pow_pos hlam L
  refine ⟨⟨hrat_nn, (div_lt_one hlam).mpr hct_lt⟩, ⟨hP, hT⟩, hT_sq, fun hpar0_pos => ?_, fun ζ hζ hcone => ?_⟩
  · have hP_sq : lam_coh ^ (2 * L) * vecNormSq ((Q 0)ᵀ *ᵥ Δx) ≤ vecNormSq ((Q L)ᵀ *ᵥ ΔhL) := by
      have hs := pow_le_pow_left₀ (mul_nonneg hlamL.le (vecNorm_nonneg _)) hP 2
      rwa [mul_pow, sq_vecNorm, sq_vecNorm, ← pow_mul, mul_comm L 2] at hs
    have hden_pos : 0 < lam_coh ^ (2 * L) * vecNormSq ((Q 0)ᵀ *ᵥ Δx) := mul_pos (pow_pos hlam _) hpar0_pos
    exact ((div_le_div_of_nonneg_right hT_sq (lt_of_lt_of_le hden_pos hP_sq).le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hct_nn _) (vecNormSq_nonneg _)) hden_pos hP_sq)).trans_eq
      (by rw [div_pow]; field_simp [(pow_pos hlam _).ne', hpar0_pos.ne'])
  · have hconeL : InDistortionCone (Q L) ((c_trans / lam_coh) ^ L * ζ) ΔhL := by
      unfold InDistortionCone at hcone ⊢
      exact (hT.trans (mul_le_mul_of_nonneg_left hcone (pow_nonneg hct_nn L))).trans
        ((by rw [div_pow]; field_simp [hlamL.ne'] : c_trans ^ L * (ζ * vecNorm ((Q 0)ᵀ *ᵥ Δx)) =
          (c_trans / lam_coh) ^ L * ζ * (lam_coh ^ L * vecNorm ((Q 0)ᵀ *ᵥ Δx))).le.trans
          (mul_le_mul_of_nonneg_left hP (mul_nonneg (pow_nonneg hrat_nn L) hζ)))
    have hsqL : vecNormSq (orthPerp (Q L) ΔhL) ≤ (c_trans / lam_coh) ^ (2 * L) * ζ ^ 2 * vecNormSq ((Q L)ᵀ *ᵥ ΔhL) := by
      have hs := pow_le_pow_left₀ (vecNorm_nonneg _) hconeL 2
      rwa [sq_vecNorm, mul_pow, mul_pow, sq_vecNorm, ← pow_mul, mul_comm L 2] at hs
    exact ⟨hconeL, by linarith [(orthPerp_pythagoras (Q L) hQL ΔhL).2.1]⟩

/-- **Universal Impossibility of `λ_coh > a`**: `‖A‖_op ≤ a` forces `λ_coh ≤ a` (`1 ≤ r_task`). -/
theorem coherent_gain_le_opNorm_impossibility
    {m₁ m₂ r_task : ℕ} (hr : 1 ≤ r_task) (A : Matrix (Fin m₂) (Fin m₁) ℝ)
    (Q₁ : Matrix (Fin m₁) (Fin r_task) ℝ) (Q₂ : Matrix (Fin m₂) (Fin r_task) ℝ)
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1) {a lam_coh : ℝ}
    (hop : ∀ u : Fin m₁ → ℝ, vecNorm (A *ᵥ u) ≤ a * vecNorm u)
    (hcoh : ∀ u : Fin m₁ → ℝ, lam_coh * vecNorm (Q₁ᵀ *ᵥ u) ≤ vecNorm (Q₂ᵀ *ᵥ (A *ᵥ u))) :
    lam_coh ≤ a ∧ ¬ (a < lam_coh) := by
  let v : Fin r_task → ℝ := fun j => if j.val = 0 then 1 else 0; let u : Fin m₁ → ℝ := Q₁ *ᵥ v
  have hv_sq : vecNormSq v = 1 := by
    unfold vecNormSq; simpa [v, sq, ite_mul, one_mul, zero_mul] using sum_ite_val_zero hr (fun _ => (1 : ℝ))
  have hu_sq : vecNormSq u = 1 := by
    have hdot : (Q₁ *ᵥ v) ⬝ᵥ (Q₁ *ᵥ v) = v ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ₁, Matrix.one_mulVec]
    rw [show vecNormSq u = vecNormSq v by simpa [u, vecNormSq, dotProduct, sq] using hdot, hv_sq]
  have hproj : vecNorm (Q₂ᵀ *ᵥ (A *ᵥ u)) ≤ vecNorm (A *ᵥ u) :=
    Real.sqrt_le_sqrt (by linarith [(orthPerp_pythagoras Q₂ hQ₂ (A *ᵥ u)).2.1, vecNormSq_nonneg (orthPerp Q₂ (A *ᵥ u))])
  have hle : lam_coh ≤ a := by
    have h1 := hcoh u; rw [show Q₁ᵀ *ᵥ u = v by dsimp [u]; rw [Matrix.mulVec_mulVec, hQ₁, Matrix.one_mulVec],
      show vecNorm v = 1 by unfold vecNorm; rw [hv_sq, Real.sqrt_one], mul_one] at h1
    have h2 := hop u; rw [show vecNorm u = 1 by unfold vecNorm; rw [hu_sq, Real.sqrt_one], mul_one] at h2
    exact h1.trans (hproj.trans h2)
  exact ⟨hle, not_lt.mpr hle⟩

/-- **Concrete Non-Vacuous Witness (`λ_coh ≤ a` Yet `λ_coh > c_trans`)**:
`A = diag(λ_coh, c_trans, …, c_trans)` (`d ≥ 2`) has exact `‖A‖_op = λ_coh` (`¬ (a < λ_coh)`),
yet `h_ℓ(x) = A^ℓ x` achieves exact separation `λ_coh^L, c_trans^L` and unbounded SNR gain `(λ_coh / c_trans)^(2L)`. -/
theorem diagonal_anisotropic_layer_feasible_while_lam_gt_opNorm_impossible
    {d : ℕ} (hd : 2 ≤ d) {lam_coh c_trans : ℝ} (hct_nn : 0 ≤ c_trans) (hct_lt : c_trans < lam_coh) :
    let A : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i : Fin d => if i.val = 0 then lam_coh else c_trans)
    let Q : Matrix (Fin d) (Fin 1) ℝ := fun i _ => if i.val = 0 then 1 else 0
    let h : ℕ → (Fin d → ℝ) → Fin d → ℝ := fun ℓ x => (A ^ ℓ) *ᵥ x
    Qᵀ * Q = 1 ∧ (∀ u : Fin d → ℝ, vecNorm (A *ᵥ u) ≤ lam_coh * vecNorm u) ∧
    (∀ a : ℝ, (∀ u : Fin d → ℝ, vecNorm (A *ᵥ u) ≤ a * vecNorm u) → lam_coh ≤ a ∧ ¬ (a < lam_coh)) ∧
    (∀ (L : ℕ) (x x' : Fin d → ℝ), vecNorm (Qᵀ *ᵥ (h L x - h L x')) = lam_coh ^ L * vecNorm (Qᵀ *ᵥ (x - x')) ∧
      vecNorm (orthPerp Q (h L x - h L x')) = c_trans ^ L * vecNorm (orthPerp Q (x - x'))) ∧
    (0 < c_trans → ∀ M : ℝ, ∃ L : ℕ, M ≤ (lam_coh / c_trans) ^ (2 * L)) := by
  intro A Q h
  have hlam : 0 < lam_coh := lt_of_le_of_lt hct_nn hct_lt
  obtain ⟨hQ, hQT_apply, hperp_apply⟩ := coord0_Q_props (by omega : 1 ≤ d)
  have hop : ∀ u : Fin d → ℝ, vecNorm (A *ᵥ u) ≤ lam_coh * vecNorm u := fun u => by
    have hsq : vecNormSq (A *ᵥ u) ≤ lam_coh ^ 2 * vecNormSq u := by
      unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      simp only [A, Matrix.mulVec_diagonal]; split_ifs
      · rw [mul_pow]
      · rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hct_nn hct_lt.le 2) (sq_nonneg _)
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]; rfl)
  have hApow : ∀ (L : ℕ) (u : Fin d → ℝ) (i : Fin d), ((A ^ L) *ᵥ u) i = (if i.val = 0 then lam_coh ^ L else c_trans ^ L) * u i := by
    intro L; induction L with
    | zero => intro u i; simp
    | succ L ih => intro u i; rw [pow_succ, ← Matrix.mulVec_mulVec, ih (A *ᵥ u) i]; simp only [A, Matrix.mulVec_diagonal]; split_ifs <;> rw [pow_succ] <;> ring
  have hsep : ∀ (L : ℕ) (x x' : Fin d → ℝ), vecNorm (Qᵀ *ᵥ (h L x - h L x')) = lam_coh ^ L * vecNorm (Qᵀ *ᵥ (x - x')) ∧
      vecNorm (orthPerp Q (h L x - h L x')) = c_trans ^ L * vecNorm (orthPerp Q (x - x')) := by
    intro L x x'; rw [show h L x - h L x' = (A ^ L) *ᵥ (x - x') by dsimp [h]; rw [Matrix.mulVec_sub]]
    refine ⟨?_, ?_⟩
    · have hsq : vecNormSq (Qᵀ *ᵥ ((A ^ L) *ᵥ (x - x'))) = (lam_coh ^ L) ^ 2 * vecNormSq (Qᵀ *ᵥ (x - x')) := by
        unfold vecNormSq; rw [Fin.sum_univ_one, Fin.sum_univ_one, hQT_apply, hQT_apply, hApow]; simp [mul_pow]
      unfold vecNorm; rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hlam.le L)]
    · have hsq : vecNormSq (orthPerp Q ((A ^ L) *ᵥ (x - x'))) = (c_trans ^ L) ^ 2 * vecNormSq (orthPerp Q (x - x')) := by
        unfold vecNormSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [hperp_apply, hperp_apply, hApow]; split_ifs <;> ring
      unfold vecNorm; rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hct_nn L)]
  refine ⟨hQ, hop, fun a ha => coherent_gain_le_opNorm_impossibility le_rfl A Q Q hQ hQ ha fun u => by
    have h1 := (hsep 1 u 0).1; simp only [h, pow_one, Matrix.mulVec_zero, sub_zero] at h1; linarith,
    hsep, fun hct_pos M => ?_⟩
  set δ : ℝ := lam_coh / c_trans - 1; have hδ_pos : 0 < δ := sub_pos.mpr ((one_lt_div hct_pos).mpr hct_lt)
  obtain ⟨L, hL⟩ := exists_nat_gt (M / δ); refine ⟨L, ?_⟩
  have hstep : 1 + (L : ℝ) * δ ≤ (lam_coh / c_trans) ^ L := by simpa [δ] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) L
  have h1 : M < 1 + (L : ℝ) * δ := by have := (div_lt_iff₀ hδ_pos).mp hL; linarith
  have hge1 : (1 : ℝ) ≤ (lam_coh / c_trans) ^ L := one_le_pow₀ (by linarith : (1 : ℝ) ≤ lam_coh / c_trans)
  rw [two_mul, pow_add]; nlinarith

/-! ## Section 2 — Final-Layer Anisotropic Floor `ε_floor^{aniso}` Replaces Scalar `C_II` -/

/-- Population intra-valley squared feature energy `∫ x, ‖h_L x - h_bar (classOf x)‖₂² ∂μ`. -/
def anisoIntraEnergy {d m_L C : ℕ} (μ : Measure (Fin d → ℝ))
    (h_L : (Fin d → ℝ) → Fin m_L → ℝ) (h_bar : Fin C → Fin m_L → ℝ) (classOf : (Fin d → ℝ) → Fin C) : ℝ :=
  ∫ x, vecSq (fun j => h_L x j - h_bar (classOf x) j) ∂μ

lemma anisoIntraEnergy_nonneg {d m_L C : ℕ} (μ : Measure (Fin d → ℝ))
    (h_L : (Fin d → ℝ) → Fin m_L → ℝ) (h_bar : Fin C → Fin m_L → ℝ) (classOf : (Fin d → ℝ) → Fin C) :
    0 ≤ anisoIntraEnergy μ h_L h_bar classOf := integral_nonneg fun _ => vecSq_nonneg _

/-- Exact logarithmic depth threshold suppressing ambient transverse energy `E_perp_int` below `ε_perp`. -/
lemma depth_suppresses_ambient_noise {c_trans E_perp_int ε_perp : ℝ} {L : ℕ}
    (hc0 : 0 < c_trans) (hc1 : c_trans < 1) (hε : 0 < ε_perp) (hE : 0 < E_perp_int)
    (hL : Real.log (E_perp_int / ε_perp) / (2 * Real.log (1 / c_trans)) ≤ (L : ℝ)) :
    c_trans ^ (2 * L) * E_perp_int ≤ ε_perp := by
  have hlog_pos : 0 < Real.log (1 / c_trans) := Real.log_pos ((one_lt_div hc0).mpr hc1)
  have hmul : Real.log (E_perp_int / ε_perp) ≤ ((2 * L : ℕ) : ℝ) * Real.log (1 / c_trans) := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * Real.log (1 / c_trans))).mp hL; push_cast; linarith
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log (div_pos hE hε), Real.exp_nat_mul, Real.exp_log (one_div_pos.mpr hc0), _root_.one_div_pow] at hexp
  have := (div_le_div_iff₀ hε (pow_pos hc0 (2 * L))).mp hexp; linarith

/-- **Final-Layer Anisotropic Floor Replaces Scalar `C_II`** (kills ambient noise `E_perp_int = (d - r_low) σ₀²`). -/
theorem anisotropic_final_layer_floor_kills_ambient_dim
    {d m_L r_low C : ℕ} (L : ℕ) (μ : Measure (Fin d → ℝ))
    (h_L : (Fin d → ℝ) → Fin m_L → ℝ) (h_bar : Fin C → Fin m_L → ℝ) (classOf : (Fin d → ℝ) → Fin C)
    (μ_c : Fin C → Fin d → ℝ) (Q_0 : Matrix (Fin d) (Fin r_low) ℝ) {G_par c_trans E_par_int E_perp_int : ℝ}
    (hmeas : AEStronglyMeasurable (fun x : Fin d → ℝ => vecSq (fun j => h_L x j - h_bar (classOf x) j)) μ)
    (hint_par : Integrable (fun x : Fin d → ℝ => vecNormSq (Q_0ᵀ *ᵥ (x - μ_c (classOf x)))) μ)
    (hint_perp : Integrable (fun x : Fin d → ℝ => vecNormSq (orthPerp Q_0 (x - μ_c (classOf x)))) μ)
    (hE_par : ∫ x, vecNormSq (Q_0ᵀ *ᵥ (x - μ_c (classOf x))) ∂μ ≤ E_par_int)
    (hE_perp : ∫ x, vecNormSq (orthPerp Q_0 (x - μ_c (classOf x))) ∂μ ≤ E_perp_int)
    (haniso : ∀ x : Fin d → ℝ, vecSq (fun j => h_L x j - h_bar (classOf x) j) ≤
      G_par ^ 2 * vecNormSq (Q_0ᵀ *ᵥ (x - μ_c (classOf x))) + c_trans ^ (2 * L) * vecNormSq (orthPerp Q_0 (x - μ_c (classOf x)))) :
    Integrable (fun x : Fin d → ℝ => vecSq (fun j => h_L x j - h_bar (classOf x) j)) μ ∧
    anisoIntraEnergy μ h_L h_bar classOf ≤ G_par ^ 2 * E_par_int + c_trans ^ (2 * L) * E_perp_int ∧
    (∀ {ε_perp : ℝ}, 0 < c_trans → c_trans < 1 → 0 < ε_perp → 0 < E_perp_int →
      Real.log (E_perp_int / ε_perp) / (2 * Real.log (1 / c_trans)) ≤ (L : ℝ) →
      c_trans ^ (2 * L) * E_perp_int ≤ ε_perp ∧ anisoIntraEnergy μ h_L h_bar classOf ≤ G_par ^ 2 * E_par_int + ε_perp) := by
  have hct2_nn : 0 ≤ c_trans ^ (2 * L) := by rw [mul_comm, pow_mul]; exact sq_nonneg _
  have hdom : Integrable (fun x : Fin d → ℝ => G_par ^ 2 * vecNormSq (Q_0ᵀ *ᵥ (x - μ_c (classOf x))) + c_trans ^ (2 * L) * vecNormSq (orthPerp Q_0 (x - μ_c (classOf x)))) μ := (hint_par.const_mul _).add (hint_perp.const_mul _)
  have hint_f : Integrable (fun x : Fin d → ℝ => vecSq (fun j => h_L x j - h_bar (classOf x) j)) μ := hdom.mono' hmeas (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (vecSq_nonneg _)]; exact haniso x)
  have hfloor : anisoIntraEnergy μ h_L h_bar classOf ≤ G_par ^ 2 * E_par_int + c_trans ^ (2 * L) * E_perp_int := by
    unfold anisoIntraEnergy; have h1 := integral_mono hint_f hdom haniso
    rw [integral_add (hint_par.const_mul _) (hint_perp.const_mul _), integral_const_mul, integral_const_mul] at h1
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hE_par (sq_nonneg _)) (mul_le_mul_of_nonneg_left hE_perp hct2_nn))
  exact ⟨hint_f, hfloor, fun {ε_perp} hc0 hc1 hε hE hL =>
    have hsup := depth_suppresses_ambient_noise hc0 hc1 hε hE hL; ⟨hsup, by linarith⟩⟩

/-! ## Section 3 — Coarse `C`-Valley Macro-Partition Generalization Enclosure on Arbitrary Borel `ℝ^d` -/

/-- **Coarse `C`-Valley Macro-Partition Borel Test-Risk Enclosure (`A_cell = Fin C`, ZERO `M_core`, `C_II`, `1/λ_tr`)**. -/
theorem c_valley_coarse_borel_test_risk_enclosure
    {d m_L C : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (h_L : (Fin d → ℝ) → Fin m_L → ℝ) (h_bar : Fin C → Fin m_L → ℝ) (classOf : (Fin d → ℝ) → Fin C)
    (W_out : Matrix (Fin C) (Fin m_L) ℝ) (b_out : Fin C → ℝ) {B_W γ_test Δ_val : ℝ} (hΔ : 0 < Δ_val)
    (hW_op : ∀ u : Fin m_L → ℝ, vecNorm (W_out *ᵥ u) ≤ B_W * vecNorm u)
    (hMargin : ∀ c : Fin C, HasClassMargin (W_out *ᵥ h_bar c + b_out) c (γ_test + Δ_val))
    (hint : Integrable (fun x : Fin d → ℝ => vecSq (fun j => h_L x j - h_bar (classOf x) j)) μ) :
    let f : (Fin d → ℝ) → Fin C → ℝ := fun x => W_out *ᵥ h_L x + b_out
    μ.real {x : Fin d → ℝ | ¬ HasClassMargin (f x) (classOf x) γ_test} ≤ (2 * B_W ^ 2 / Δ_val ^ 2) * anisoIntraEnergy μ h_L h_bar classOf ∧
    μ.real {x : Fin d → ℝ | ¬ HasStrictClassMargin (f x) (classOf x) γ_test} ≤ (2 * B_W ^ 2 / Δ_val ^ 2) * anisoIntraEnergy μ h_L h_bar classOf := by
  intro f
  let g : (Fin d → ℝ) → ℝ := fun x => B_W ^ 2 * vecSq (fun j => h_L x j - h_bar (classOf x) j)
  let ε : ℝ := Δ_val ^ 2 / 2; have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let S_ns : Set (Fin d → ℝ) := {x | ¬ HasClassMargin (f x) (classOf x) γ_test}
  let S_err : Set (Fin d → ℝ) := {x | ¬ HasStrictClassMargin (f x) (classOf x) γ_test}
  have herr_sub : S_err ⊆ {x | ε ≤ g x} := fun x hx => by
    have htr := (l2_logit_perturbation_sqrt_two_margin_transfer (W_out *ᵥ h_bar (classOf x) + b_out) (f x) (classOf x)).2
      (hMargin (classOf x)) (by linarith : γ_test < γ_test + Δ_val)
    rw [show marginErrInd (f x) (classOf x) γ_test = 1 by unfold marginErrInd; simp [show ¬ HasStrictClassMargin (f x) (classOf x) γ_test from hx],
      mul_one, show γ_test + Δ_val - γ_test = Δ_val by ring] at htr
    have hdiff : f x - (W_out *ᵥ h_bar (classOf x) + b_out) = W_out *ᵥ (h_L x - h_bar (classOf x)) := by
      ext c; simp only [f, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]; ring
    have hsq_op : vecSq (f x - (W_out *ᵥ h_bar (classOf x) + b_out)) ≤ g x := by
      rw [hdiff]; have hsq := pow_le_pow_left₀ (vecNorm_nonneg _) (hW_op (h_L x - h_bar (classOf x))) 2
      rw [sq_vecNorm, mul_pow, sq_vecNorm] at hsq; simpa [g, vecSq, vecNormSq, Pi.sub_apply] using hsq
    exact htr.trans hsq_op
  have hmarkov : ε * μ.real {x | ε ≤ g x} ≤ B_W ^ 2 * anisoIntraEnergy μ h_L h_bar classOf :=
    (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ => mul_nonneg (sq_nonneg B_W) (vecSq_nonneg _))
      (hint.const_mul (B_W ^ 2)) ε).trans_eq (by unfold anisoIntraEnergy; exact integral_const_mul (B_W ^ 2) _)
  have hstr_le : μ.real S_err ≤ (2 * B_W ^ 2 / Δ_val ^ 2) * anisoIntraEnergy μ h_L h_bar classOf :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono herr_sub)).trans (((le_div_iff₀' hε_pos).mpr hmarkov).trans_eq (by dsimp [ε]; field_simp [hΔ.ne']))
  exact ⟨(ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (show S_ns ⊆ S_err from fun x hx hs => hx fun c hc => (hs c hc).le))).trans hstr_le, hstr_le⟩

/-- **Direct CE-Loss + Anisotropic Floor Discharge (`γ_test + Δ_val = log(π_min / (2 ε_goal))`, ZERO `1/λ_tr`)**. -/
theorem c_valley_coarse_borel_test_risk_of_ce_loss
    {d m_L r_low C N : ℕ} (L : ℕ) (hN : 1 ≤ N) (hC : 2 ≤ C) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (h_L : (Fin d → ℝ) → Fin m_L → ℝ) (classOf : (Fin d → ℝ) → Fin C) (μ_c : Fin C → Fin d → ℝ)
    (Q_0 : Matrix (Fin d) (Fin r_low) ℝ) (x_tr : Fin N → Fin d → ℝ) (y_tr : Fin N → Fin C)
    (W_out : Matrix (Fin C) (Fin m_L) ℝ) (b_out : Fin C → ℝ)
    {B_W π_min ε_goal γ_test G_par c_trans E_par_int E_perp_int : ℝ}
    (hπ : 0 < π_min) (hε : 0 < ε_goal) (hεπ : ε_goal / π_min ≤ 1 / 2)
    (hNc : ∀ c : Fin C, π_min * (N : ℝ) ≤ (valleyCard y_tr c : ℝ)) (hγ : γ_test < Real.log (π_min / (2 * ε_goal)))
    (hW_op : ∀ u : Fin m_L → ℝ, vecNorm (W_out *ᵥ u) ≤ B_W * vecNorm u)
    (hloss : (1 / (N : ℝ)) * ∑ s : Fin N, infoNCELoss 1 (y_tr s) (W_out *ᵥ h_L (x_tr s) + b_out) ≤ ε_goal)
    (hmeas : AEStronglyMeasurable (fun x : Fin d → ℝ => vecSq (fun j => h_L x j - valleyAvg y_tr (fun s => h_L (x_tr s) j) (classOf x))) μ)
    (hint_par : Integrable (fun x : Fin d → ℝ => vecNormSq (Q_0ᵀ *ᵥ (x - μ_c (classOf x)))) μ)
    (hint_perp : Integrable (fun x : Fin d → ℝ => vecNormSq (orthPerp Q_0 (x - μ_c (classOf x)))) μ)
    (hE_par : ∫ x, vecNormSq (Q_0ᵀ *ᵥ (x - μ_c (classOf x))) ∂μ ≤ E_par_int)
    (hE_perp : ∫ x, vecNormSq (orthPerp Q_0 (x - μ_c (classOf x))) ∂μ ≤ E_perp_int)
    (haniso : ∀ x : Fin d → ℝ, vecSq (fun j => h_L x j - valleyAvg y_tr (fun s => h_L (x_tr s) j) (classOf x)) ≤
      G_par ^ 2 * vecNormSq (Q_0ᵀ *ᵥ (x - μ_c (classOf x))) + c_trans ^ (2 * L) * vecNormSq (orthPerp Q_0 (x - μ_c (classOf x)))) :
    let h_bar : Fin C → Fin m_L → ℝ := fun c j => valleyAvg y_tr (fun s => h_L (x_tr s) j) c
    let f : (Fin d → ℝ) → Fin C → ℝ := fun x => W_out *ᵥ h_L x + b_out
    let Δ_val : ℝ := Real.log (π_min / (2 * ε_goal)) - γ_test
    (∀ c : Fin C, HasClassMargin (W_out *ᵥ h_bar c + b_out) c (γ_test + Δ_val)) ∧
    μ.real {x : Fin d → ℝ | ¬ HasStrictClassMargin (f x) (classOf x) γ_test} ≤ (2 * B_W ^ 2 / Δ_val ^ 2) * anisoIntraEnergy μ h_L h_bar classOf ∧
    (2 * B_W ^ 2 / Δ_val ^ 2) * anisoIntraEnergy μ h_L h_bar classOf ≤ (2 * B_W ^ 2 / Δ_val ^ 2) * (G_par ^ 2 * E_par_int + c_trans ^ (2 * L) * E_perp_int) := by
  intro h_bar f Δ_val
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlin : ∀ c : Fin C, (fun c' => valleyAvg y_tr (fun s => (W_out *ᵥ h_L (x_tr s) + b_out) c') c) = W_out *ᵥ h_bar c + b_out := fun c => by
    ext c'; have hNc_pos : (0 : ℝ) < (valleyCard y_tr c : ℝ) := lt_of_lt_of_le (mul_pos hπ hN_pos) (hNc c)
    simp only [valleyAvg, h_bar, Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
    congr 1
    · rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]; ring
    · change (1 / (valleyCard y_tr c : ℝ)) * ((valleyCard y_tr c : ℝ) * b_out c') = b_out c'; field_simp [hNc_pos.ne']
  have hMargin : ∀ c : Fin C, HasClassMargin (W_out *ᵥ h_bar c + b_out) c (γ_test + Δ_val) := fun c => by
    rw [show γ_test + Δ_val = Real.log (π_min / (2 * ε_goal)) by dsimp [Δ_val]; ring, ← hlin c]
    exact ((lse_valley_quotient_identity_and_margin_discharge hN hC y_tr (fun s => W_out *ᵥ h_L (x_tr s) + b_out)).2 hε hπ hNc hloss c).2.2 hεπ
  obtain ⟨hint_f, hfloor, _⟩ := anisotropic_final_layer_floor_kills_ambient_dim L μ h_L h_bar classOf μ_c Q_0 hmeas hint_par hint_perp hE_par hE_perp haniso
  exact ⟨hMargin, (c_valley_coarse_borel_test_risk_enclosure μ h_L h_bar classOf W_out b_out (sub_pos.mpr hγ) hW_op hMargin hint_f).2,
    mul_le_mul_of_nonneg_left hfloor (by positivity)⟩

/-! ## Section 4 — Concrete Non-Vacuous `{0, 1}^d ⊂ [0, 1]^d` Product-Borel Witness (Arbitrary `d ≥ 1`) -/

/-- One-dimensional uniform Bernoulli(`1/2`) Borel probability measure on `{0, 1} ⊂ [0, 1]`. -/
noncomputable def bernoulli1D : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac (0 : ℝ) + (1 / 2 : ENNReal) • Measure.dirac (1 : ℝ)

instance bernoulli1D_isProbabilityMeasure : IsProbabilityMeasure bernoulli1D :=
  ⟨by simp only [bernoulli1D, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, ENNReal.add_halves]⟩

private lemma bernoulli1D_integrable (g : ℝ → ℝ) : Integrable g bernoulli1D := by
  have hhalf : (1 / 2 : ENNReal) ≠ ⊤ := by simp
  exact ((integrable_dirac (a := (0 : ℝ)) (by simp)).smul_measure hhalf).add_measure
    ((integrable_dirac (a := (1 : ℝ)) (by simp)).smul_measure hhalf)

private lemma bernoulli1D_integral (g : ℝ → ℝ) :
    ∫ t, g t ∂bernoulli1D = (1 / 2 : ℝ) * g 0 + (1 / 2 : ℝ) * g 1 := by
  have hhalf : (1 / 2 : ENNReal) ≠ ⊤ := by simp
  have h0 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (a := (0 : ℝ)) (by simp)).smul_measure hhalf
  have h1 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (a := (1 : ℝ)) (by simp)).smul_measure hhalf
  rw [bernoulli1D, integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    show ((1 / 2 : ENNReal).toReal) = (1 / 2 : ℝ) by norm_num]

private lemma hypercube_integral_eval {d : ℕ} (j : Fin d) (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ x, g (x j) ∂(Measure.pi fun _ : Fin d => bernoulli1D) = ∫ t, g t ∂bernoulli1D := by
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin d => bernoulli1D) j
  exact (integral_map (measurable_pi_apply j).aemeasurable hg.aestronglyMeasurable).symm.trans (by rw [hmp.map_eq])

/-- **Concrete Non-Vacuous `{0, 1}^d ⊂ [0, 1]^d` Hypercube Product-Borel Witness (Arbitrary `d ≥ 1`)**:
Instantiates the `2^d`-point product Borel probability measure `μ_cube = (½ δ_0 + ½ δ_1)^⊗d`
(zero `volume`, zero calculus/limits) with `x₀ ≶ 1/2` (`E_perp = (d - 1) / 4`), continuous 2-ReLU +
`(1/2)^L` anisotropic feature map, and balanced readout `W_out`, proving test risk `< 1/4` for
EVERY `d ≥ 1` whenever `L ≥ log(d) / (2 log 2)`. -/
theorem unitCube_c_valley_anisotropic_nonvacuous_witness (d : ℕ) (hd : 1 ≤ d) :
    let μ_cube : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => bernoulli1D)
    let i₀ : Fin d := ⟨0, hd⟩; let classOf : (Fin d → ℝ) → Fin 2 := fun x => if x i₀ < 1 / 2 then 0 else 1
    let μ_c : Fin 2 → Fin d → ℝ := fun c j => if j.val = 0 then (if c = 0 then (1 / 4 : ℝ) else 3 / 4) else 1 / 2
    let Q_0 : Matrix (Fin d) (Fin 1) ℝ := fun j _ => if j.val = 0 then 1 else 0
    let φ : ℝ → ℝ := fun t => max (-1 : ℝ) (min 1 (16 * (t - 1 / 2)))
    let h_L : ℕ → (Fin d → ℝ) → Fin d → ℝ := fun L x j => if j.val = 0 then φ (x j) else (1 / 2 : ℝ) ^ L * x j
    let h_bar : ℕ → Fin 2 → Fin d → ℝ := fun L c => h_L L (μ_c c)
    let W_out : Matrix (Fin 2) (Fin d) ℝ := fun c j => if j.val = 0 then (if c = 0 then (-1 : ℝ) else 1) else 0
    let f : ℕ → (Fin d → ℝ) → Fin 2 → ℝ := fun L x => W_out *ᵥ h_L L x + 0
    let f_bar : ℕ → Fin 2 → Fin 2 → ℝ := fun L c => W_out *ᵥ h_bar L c + 0
    IsProbabilityMeasure μ_cube ∧ (∫ x, vecNormSq (orthPerp Q_0 (x - μ_c (classOf x))) ∂μ_cube = ((d - 1 : ℕ) : ℝ) / 4) ∧
    (∀ L : ℕ, (∀ c : Fin 2, HasClassMargin (f_bar L c) c 2) ∧
      anisoIntraEnergy μ_cube (h_L L) (h_bar L) classOf = (1 / 2 : ℝ) ^ (2 * L) * (((d - 1 : ℕ) : ℝ) / 4) ∧
      μ_cube.real {x : Fin d → ℝ | ¬ HasStrictClassMargin (f L x) (classOf x) 0} ≤ (1 / 2 : ℝ) ^ (2 * L) * (((d - 1 : ℕ) : ℝ) / 4)) ∧
    (∀ L : ℕ, Real.log (d : ℝ) / (2 * Real.log 2) ≤ (L : ℝ) →
      (1 / 2 : ℝ) ^ (2 * L) * (((d - 1 : ℕ) : ℝ) / 4) < 1 / 4 ∧
      μ_cube.real {x : Fin d → ℝ | ¬ HasStrictClassMargin (f L x) (classOf x) 0} < 1 / 4) ∧
    (∃ L : ℕ, Real.log (d : ℝ) / (2 * Real.log 2) ≤ (L : ℝ) ∧ μ_cube.real {x : Fin d → ℝ | ¬ HasStrictClassMargin (f L x) (classOf x) 0} < 1 / 4) := by
  intro μ_cube i₀ classOf μ_c Q_0 φ h_L h_bar W_out f f_bar
  have : IsProbabilityMeasure μ_cube := inferInstance
  obtain ⟨_, _, hperp_Q0⟩ := coord0_Q_props hd
  have hperp_coord : ∀ (x : Fin d → ℝ) (j : Fin d), orthPerp Q_0 (x - μ_c (classOf x)) j = if j.val = 0 then 0 else x j - 1 / 2 :=
    fun x j => by rw [hperp_Q0]; split_ifs with hj <;> simp [μ_c, hj]
  have hperp_rew : (fun x : Fin d → ℝ => vecNormSq (orthPerp Q_0 (x - μ_c (classOf x)))) = fun x => ∑ j ∈ Finset.univ.erase i₀, (x j - 1 / 2) ^ 2 := by
    funext x; unfold vecNormSq; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hperp_coord x i₀]
    simp only [i₀, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    exact Finset.sum_congr rfl fun j hj => by have hj0 : j.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hj) (Fin.ext h0); rw [hperp_coord x j]; simp [hj0]
  have hint_coord_sq : ∀ j : Fin d, Integrable (fun x : Fin d → ℝ => (x j - 1 / 2) ^ 2) μ_cube := fun j =>
    (MeasureTheory.measurePreserving_eval (fun _ : Fin d => bernoulli1D) j).integrable_comp_of_integrable
      (bernoulli1D_integrable fun t : ℝ => (t - 1 / 2) ^ 2)
  have hE_perp_eq : ∫ x, vecNormSq (orthPerp Q_0 (x - μ_c (classOf x))) ∂μ_cube = ((d - 1 : ℕ) : ℝ) / 4 := by
    rw [hperp_rew, integral_finsetSum _ fun j _ => hint_coord_sq j]
    have hterm : ∀ j ∈ Finset.univ.erase i₀, ∫ x, (x j - 1 / 2) ^ 2 ∂μ_cube = 1 / 4 := fun j _ => by
      rw [hypercube_integral_eval j (fun t : ℝ => (t - 1 / 2) ^ 2) ((measurable_id.sub measurable_const).pow_const 2), bernoulli1D_integral]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hW_apply : ∀ (u : Fin d → ℝ), (W_out *ᵥ u) 0 = -u i₀ ∧ (W_out *ᵥ u) 1 = u i₀ := fun u =>
    ⟨by simp only [Matrix.mulVec, dotProduct, W_out, ↓reduceIte, ite_mul, zero_mul]; simpa using sum_ite_val_zero hd (fun k => (-1 : ℝ) * u k),
     by simp only [Matrix.mulVec, dotProduct, W_out, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, ite_mul, one_mul, zero_mul]; exact sum_ite_val_zero hd u⟩
  have hW_op : ∀ u : Fin d → ℝ, vecNorm (W_out *ᵥ u) ≤ Real.sqrt 2 * vecNorm u := fun u => by
    have hsq : vecNormSq (W_out *ᵥ u) ≤ 2 * vecNormSq u := by
      have := Finset.single_le_sum (f := fun j : Fin d => (u j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
      unfold vecNormSq; rw [Fin.sum_univ_two, (hW_apply u).1, (hW_apply u).2]; nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; rfl)
  let g_par : ℝ → ℝ := fun t => (φ t - (if t < 1 / 2 then (-1 : ℝ) else 1)) ^ 2
  have hgpar_meas : Measurable g_par := ((measurable_const.max (measurable_const.min (measurable_const.mul (measurable_id.sub measurable_const)))).sub
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)).pow_const 2
  have hgpar_int_1d : ∫ t, g_par t ∂bernoulli1D = 0 := by
    rw [bernoulli1D_integral]; dsimp [g_par, φ]; norm_num
  have hmain : ∀ L : ℕ, (∀ c : Fin 2, HasClassMargin (f_bar L c) c 2) ∧
      anisoIntraEnergy μ_cube (h_L L) (h_bar L) classOf = (1 / 2 : ℝ) ^ (2 * L) * (((d - 1 : ℕ) : ℝ) / 4) ∧
      μ_cube.real {x : Fin d → ℝ | ¬ HasStrictClassMargin (f L x) (classOf x) 0} ≤ (1 / 2 : ℝ) ^ (2 * L) * (((d - 1 : ℕ) : ℝ) / 4) := by
    intro L
    have hbar0 : h_bar L 0 i₀ = -1 := by dsimp [h_bar, h_L, μ_c, i₀, φ]; norm_num
    have hbar1 : h_bar L 1 i₀ = 1 := by dsimp [h_bar, h_L, μ_c, i₀, φ]; norm_num
    have hMargin : ∀ c : Fin 2, HasClassMargin (f_bar L c) c 2 := fun c c' hc' => by
      fin_cases c <;> fin_cases c'
      · exact (hc' rfl).elim
      · change 2 ≤ (W_out *ᵥ h_bar L 0 + 0) 0 - (W_out *ᵥ h_bar L 0 + 0) 1; simp only [add_zero]; linarith [(hW_apply (h_bar L 0)).1, (hW_apply (h_bar L 0)).2, hbar0]
      · change 2 ≤ (W_out *ᵥ h_bar L 1 + 0) 1 - (W_out *ᵥ h_bar L 1 + 0) 0; simp only [add_zero]; linarith [(hW_apply (h_bar L 1)).1, (hW_apply (h_bar L 1)).2, hbar1]
      · exact (hc' rfl).elim
    have hsplit_pt : ∀ x : Fin d → ℝ, vecSq (fun j => h_L L x j - h_bar L (classOf x) j) =
        g_par (x i₀) + (1 / 2 : ℝ) ^ (2 * L) * vecNormSq (orthPerp Q_0 (x - μ_c (classOf x))) := fun x => by
      unfold vecSq vecNormSq; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hi₀_term : (h_L L x i₀ - h_bar L (classOf x) i₀) ^ 2 = g_par (x i₀) := by dsimp [g_par, classOf]; split_ifs <;> [rw [hbar0]; rw [hbar1]] <;> simp [h_L, i₀]
      rw [hi₀_term, hperp_coord x i₀]; simp only [i₀, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hj) (Fin.ext h0)
      rw [hperp_coord x j]; simp only [hj0, ↓reduceIte, h_L, h_bar, μ_c]; rw [← mul_sub, mul_pow, ← pow_mul, mul_comm L 2]
    have hint_gpar : Integrable (fun x : Fin d → ℝ => g_par (x i₀)) μ_cube :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin d => bernoulli1D) i₀).integrable_comp_of_integrable
        (bernoulli1D_integrable g_par)
    have hint_perp_fn : Integrable (fun x : Fin d → ℝ => vecNormSq (orthPerp Q_0 (x - μ_c (classOf x)))) μ_cube := by
      rw [hperp_rew]; exact integrable_finsetSum _ fun j _ => hint_coord_sq j
    have hint_f : Integrable (fun x : Fin d → ℝ => vecSq (fun j => h_L L x j - h_bar L (classOf x) j)) μ_cube := by
      have hsum : Integrable (fun x : Fin d → ℝ => g_par (x i₀) + (1 / 2 : ℝ) ^ (2 * L) * vecNormSq (orthPerp Q_0 (x - μ_c (classOf x)))) μ_cube :=
        hint_gpar.add (hint_perp_fn.const_mul ((1 / 2 : ℝ) ^ (2 * L)))
      simpa only [hsplit_pt] using hsum
    have hE_eq : anisoIntraEnergy μ_cube (h_L L) (h_bar L) classOf = (1 / 2 : ℝ) ^ (2 * L) * (((d - 1 : ℕ) : ℝ) / 4) := by
      unfold anisoIntraEnergy; simp_rw [hsplit_pt]
      rw [integral_add hint_gpar (hint_perp_fn.const_mul _), integral_const_mul,
        hypercube_integral_eval i₀ g_par hgpar_meas, hgpar_int_1d, hE_perp_eq, zero_add]
    have hrisk := (c_valley_coarse_borel_test_risk_enclosure μ_cube (h_L L) (h_bar L) classOf W_out 0 (γ_test := 0) (Δ_val := 2) (by norm_num) hW_op (fun c => by simpa [f_bar] using hMargin c) hint_f).2
    rw [show 2 * Real.sqrt 2 ^ 2 / (2 : ℝ) ^ 2 = 1 by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num, one_mul, hE_eq] at hrisk
    exact ⟨hMargin, hE_eq, hrisk⟩
  have hlt_quarter : ∀ L : ℕ, Real.log (d : ℝ) / (2 * Real.log 2) ≤ (L : ℝ) → (1 / 2 : ℝ) ^ (2 * L) * (((d - 1 : ℕ) : ℝ) / 4) < 1 / 4 ∧ μ_cube.real {x : Fin d → ℝ | ¬ HasStrictClassMargin (f L x) (classOf x) 0} < 1 / 4 := by
    intro L hL; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega); have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmul : Real.log (d : ℝ) ≤ ((2 * L : ℕ) : ℝ) * Real.log 2 := by have := (div_le_iff₀ (by positivity : 0 < 2 * Real.log 2)).mp hL; push_cast; linarith
    have hd_le_pow : (d : ℝ) ≤ (2 : ℝ) ^ (2 * L) := by have hexp := Real.exp_le_exp.mpr hmul; rwa [Real.exp_log hd_pos, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    have hd1_lt : ((d - 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : d - 1 < d)
    have hterm_lt : (1 / 2 : ℝ) ^ (2 * L) * (((d - 1 : ℕ) : ℝ) / 4) < 1 / 4 := by rw [_root_.one_div_pow, one_div_mul_eq_div, div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)]; nlinarith
    exact ⟨hterm_lt, lt_of_le_of_lt (hmain L).2.2 hterm_lt⟩
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (Real.log (d : ℝ) / (2 * Real.log 2))
  exact ⟨inferInstance, hE_perp_eq, hmain, hlt_quarter, ⟨L₀, hL₀, (hlt_quarter L₀ hL₀).2⟩⟩

end
end Paper.Chapters.Ch16_RatchetEnclosure.CValleyAnisotropicEnclosure
