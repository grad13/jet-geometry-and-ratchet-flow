module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.MultimodalHypercubeCore

/-! # `Paper.Library.CoherentFitting.SpacetimeClosure.NoisyHypercubeBessel`
Pure algebraic, limit-free noisy (`x_perp ≠ 0`) hypercube Bessel projection bounds,
simultaneous first-hitting-time / reverse-geometric transverse-drift lemmas over `(ε, k)`,
and reusable curved-step / norm-scaling helpers. -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.NoisyHypercubeBessel

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.MultimodalHypercubeCore

noncomputable section
set_option autoImplicit false

/-! ## Part 1 — Pure Vector Norm & Noisy Step Helpers -/

lemma vecNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _
lemma vecNorm_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : vecNorm (c • v) = |c| * vecNorm v := by
  unfold vecNorm; rw [nsq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
lemma vecNorm_sum_le {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → Fin n → ℝ) :
    vecNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vecNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vecNorm, vecNormSq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (vecNorm_add_le (f a) (∑ i ∈ s, f i)).trans (add_le_add_right ih _)
lemma abs_dot_le_vecNorm_mul {n : ℕ} (a b : Fin n → ℝ) : |a ⬝ᵥ b| ≤ vecNorm a * vecNorm b := by
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt (dot_sq_le a b)).trans_eq (Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
lemma vecNorm_le_of_sq_le {n : ℕ} {v : Fin n → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hv : vecNormSq v ≤ ρ ^ 2) : vecNorm v ≤ ρ :=
  (Real.sqrt_le_sqrt hv).trans_eq (Real.sqrt_sq hρ)
lemma vecNorm_eq_sigma_sqrt_pd {d P : ℕ} {σ₁ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (v : Fin P → ℝ) (hv : vecNormSq v = σ₁ ^ 2 * (P : ℝ) / (d : ℝ)) :
    vecNorm v = σ₁ * Real.sqrt ((P : ℝ) / (d : ℝ)) := by
  unfold vecNorm; rw [hv, show σ₁ ^ 2 * (P : ℝ) / (d : ℝ) = σ₁ ^ 2 * ((P : ℝ) / (d : ℝ)) by ring, Real.sqrt_mul (sq_nonneg σ₁), Real.sqrt_sq hσ₁]
lemma vecNormSq_pos_lt_of_norm {n : ℕ} {u v : Fin n → ℝ} (hpos : 0 < vecNorm u) (hlt : vecNorm u < vecNorm v) :
    0 < vecNormSq u ∧ vecNormSq u < vecNormSq v := by
  have hu : 0 ≤ vecNormSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ vecNormSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := pow_pos hpos 2; rw [vecNorm, Real.sq_sqrt hu] at h1
  have h2 := pow_lt_pow_left₀ hlt hpos.le (by decide : 2 ≠ 0); rw [vecNorm, vecNorm, Real.sq_sqrt hu, Real.sq_sqrt hv] at h2
  exact ⟨h1, h2⟩

lemma alpha_pos_mul_r0_le_win {P : ℕ} (hP : 1 ≤ P) {σ₁ r₀ r_win nv : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hr₀ : 0 < r₀) (hnv : nv ≤ 2 * σ₁)
    (hstep_rad : 2 * σ₁ * Real.sqrt ((P : ℝ) * r₀ ^ 2) ≤ r_win) :
    nv / Real.sqrt (P : ℝ) * r₀ ≤ r_win := by
  have hr : r₀ / Real.sqrt (P : ℝ) ≤ Real.sqrt ((P : ℝ) * r₀ ^ 2) :=
    (div_le_self hr₀.le (Real.one_le_sqrt.mpr (by exact_mod_cast hP))).trans
      ((Real.sqrt_sq hr₀.le).symm.trans_le
        (Real.sqrt_le_sqrt (le_mul_of_one_le_left (sq_nonneg r₀) (by exact_mod_cast hP))))
  calc nv / Real.sqrt (P : ℝ) * r₀ = nv * (r₀ / Real.sqrt (P : ℝ)) := by ring
    _ ≤ (2 * σ₁) * Real.sqrt ((P : ℝ) * r₀ ^ 2) := by gcongr
    _ ≤ r_win := hstep_rad

/-- Pure algebraic class-balanced noisy hypercube update over `(ε, k)`. -/
def noisyStepVec {d P M : ℕ} (η w₂ : ℝ) (U : Matrix (Fin d) (Fin P) ℝ) (r₀ : ℝ)
    (x_perp : Fin M → Fin d → ℝ) (s : Fin M → (Fin P → Bool) → ℝ) (s₀ : Fin M → ℝ)
    (w : Fin d → ℝ) : Fin d → ℝ :=
  fun i => w i + (1 / 4) * η * w₂ *
    ((∑ k : Fin M, ∑ ε : Fin P → Bool,
      s k ε * (hypercubePocket U r₀ ε + x_perp k) i) / ((2 : ℝ) ^ P * (M : ℝ)) -
     (∑ k : Fin M, s₀ k * x_perp k i) / (M : ℝ))

/-! ## Part 2 — Simultaneous Bessel Projection & Transverse Drift Bounds -/

/-- Simultaneous `Uᵀ`-projection linear + Bessel error bound and `x_perp` orthogonal drift bound
for `noisyStepVec` under the two-point remainder `|s k ε - s₀ k - c₂ u_ε| ≤ θ |u_ε|`. -/
lemma noisy_proj_step_bounds {d P M : ℕ} (hM : 0 < M)
    (U : Matrix (Fin d) (Fin P) ℝ) (hU : Uᵀ * U = 1) (x_perp : Fin M → Fin d → ℝ)
    (horth_perp : ∀ k : Fin M, ∀ p : Fin P, (Uᵀ *ᵥ x_perp k) p = 0)
    {r₀ ρ c₂ θ η w₂ : ℝ} (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    (hnorm_perp : ∀ k : Fin M, vecNormSq (x_perp k) ≤ ρ ^ 2)
    (w : Fin d → ℝ) (s : Fin M → (Fin P → Bool) → ℝ) (s₀ : Fin M → ℝ)
    (hδ : ∀ k ε, |s k ε - s₀ k - c₂ * (w ⬝ᵥ hypercubePocket U r₀ ε)| ≤ θ * |w ⬝ᵥ hypercubePocket U r₀ ε|) :
    ∃ (errU : Fin P → ℝ) (Δw_perp : Fin d → ℝ),
      Uᵀ *ᵥ noisyStepVec η w₂ U r₀ x_perp s s₀ w = (1 + (1 / 4) * η * w₂ * c₂ * r₀ ^ 2) • (Uᵀ *ᵥ w) + errU ∧
      vecNorm errU ≤ (1 / 4) * |η| * |w₂| * θ * r₀ ^ 2 * vecNorm (Uᵀ *ᵥ w) ∧
      vecNorm Δw_perp ≤ (1 / 4) * |η| * |w₂| * θ * r₀ * ρ * vecNorm (Uᵀ *ᵥ w) ∧
      (∀ k', (noisyStepVec η w₂ U r₀ x_perp s s₀ w - w) ⬝ᵥ x_perp k' = Δw_perp ⬝ᵥ x_perp k') ∧
      (∀ k', |(noisyStepVec η w₂ U r₀ x_perp s s₀ w - w) ⬝ᵥ x_perp k'| ≤
          (1 / 4) * |η| * |w₂| * θ * r₀ * ρ ^ 2 * vecNorm (Uᵀ *ᵥ w)) := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcp : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  set V := hypercubePocket U r₀; set step : ℝ := (1 / 4) * η * w₂
  set δ : Fin M → (Fin P → Bool) → ℝ := fun k ε => s k ε - s₀ k - c₂ * (w ⬝ᵥ V ε)
  set μ : Fin M → ℝ := fun k => (∑ ε : Fin P → Bool, s k ε) / (2 : ℝ) ^ P - s₀ k
  let Δw_U : Fin d → ℝ := fun i =>
    step * ((∑ k : Fin M, (∑ ε : Fin P → Bool, s k ε * V ε i) / (2 : ℝ) ^ P) / (M : ℝ))
  let Δw_perp : Fin d → ℝ := (step / (M : ℝ)) • ∑ k : Fin M, μ k • x_perp k
  have hsplit : ∀ i : Fin d, noisyStepVec η w₂ U r₀ x_perp s s₀ w i = w i + Δw_U i + Δw_perp i := by
    intro i; dsimp [noisyStepVec, Δw_U, Δw_perp, μ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ k : Fin M, ∑ ε : Fin P → Bool, s k ε * (V ε i + x_perp k i) =
        (∑ k, ∑ ε, s k ε * V ε i) + ∑ k, (∑ ε, s k ε) * x_perp k i := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hμeq : ∑ k : Fin M, ((∑ ε, s k ε) / (2 : ℝ) ^ P - s₀ k) * x_perp k i =
        (∑ k, (∑ ε, s k ε) * x_perp k i) / (2 : ℝ) ^ P - ∑ k, s₀ k * x_perp k i := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hsum, hμeq, ← Finset.sum_div]; field_simp [hcp.ne', hMp.ne']; dsimp [step]; ring
  have hper_k : ∀ k : Fin M, ∃ e : Fin P → ℝ,
      Uᵀ *ᵥ (fun i => w i + step * ((∑ ε, s k ε * V ε i) / (2 : ℝ) ^ P)) =
        (1 + step * c₂ * r₀ ^ 2) • (Uᵀ *ᵥ w) + e ∧
      vecNorm e ≤ (1 / 4) * |η| * |w₂| * θ * r₀ ^ 2 * vecNorm (Uᵀ *ᵥ w) := fun k => by
    simpa [step, V, δ, mul_assoc] using
      hypercube_proj_lin_plus_err U hU (r₀ := r₀) (c₂ := c₂) (θ := θ) (η := η) (w₂ := w₂)
        (g₀ := s₀ k) hθ w (s k) (δ k) (fun ε => by dsimp [δ]; ring) (hδ k)
  choose errK herrK_eq herrK_bd using hper_k
  let errU : Fin P → ℝ := (1 / (M : ℝ)) • ∑ k : Fin M, errK k
  have hU_perp : ∀ p : Fin P, (Uᵀ *ᵥ Δw_perp) p = 0 := fun p => by
    dsimp [Δw_perp]
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sum, Finset.sum_apply,
      Finset.sum_eq_zero fun k _ => by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, horth_perp k p, mul_zero], mul_zero]
  have hproj : Uᵀ *ᵥ noisyStepVec η w₂ U r₀ x_perp s s₀ w =
      (1 + step * c₂ * r₀ ^ 2) • (Uᵀ *ᵥ w) + errU := by
    ext p
    have hfn : noisyStepVec η w₂ U r₀ x_perp s s₀ w = (fun i => w i + Δw_U i) + Δw_perp :=
      funext hsplit
    have havg : (Uᵀ *ᵥ (fun i => w i + Δw_U i)) p =
        (1 / (M : ℝ)) * ∑ k : Fin M,
          (Uᵀ *ᵥ (fun i => w i + step * ((∑ ε, s k ε * V ε i) / (2 : ℝ) ^ P))) p := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Δw_U, mul_add,
        Finset.sum_add_distrib]
      have hc : ∑ _k : Fin M, ∑ i : Fin d, U i p * w i = (M : ℝ) * ∑ i : Fin d, U i p * w i := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hsw : ∑ i : Fin d, U i p * (step * ((∑ k, (∑ ε, s k ε * V ε i) / (2 : ℝ) ^ P) / (M : ℝ))) =
          (1 / (M : ℝ)) * ∑ k, ∑ i, U i p * (step * ((∑ ε, s k ε * V ε i) / (2 : ℝ) ^ P)) := by
        rw [show ∑ i, U i p * (step * ((∑ k, (∑ ε, s k ε * V ε i) / (2 : ℝ) ^ P) / (M : ℝ))) =
          (1 / (M : ℝ)) * ∑ i, ∑ k, U i p * (step * ((∑ ε, s k ε * V ε i) / (2 : ℝ) ^ P)) by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring, Finset.sum_comm]
      rw [hc, hsw]; field_simp [hMp.ne']
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    rw [hfn, Matrix.mulVec_add, Pi.add_apply, hU_perp p, add_zero, havg]
    simp_rw [herrK_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [errU]; simp only [Finset.sum_apply]; field_simp [hMp.ne']
  have herrU_bd : vecNorm errU ≤ (1 / 4) * |η| * |w₂| * θ * r₀ ^ 2 * vecNorm (Uᵀ *ᵥ w) := by
    dsimp [errU]; rw [vecNorm_smul, abs_of_pos (one_div_pos.mpr hMp)]
    refine (mul_le_mul_of_nonneg_left ((vecNorm_sum_le Finset.univ errK).trans
      (Finset.sum_le_sum fun k _ => herrK_bd k)) (by positivity)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hMp.ne']
  have havg_abs : (∑ ε : Fin P → Bool, |w ⬝ᵥ V ε|) / (2 : ℝ) ^ P ≤ r₀ * vecNorm (Uᵀ *ᵥ w) := by
    have hcs : (∑ ε : Fin P → Bool, |w ⬝ᵥ V ε|) ^ 2 ≤
        (2 : ℝ) ^ P * ∑ ε : Fin P → Bool, (w ⬝ᵥ V ε) ^ 2 := by
      simpa [card_hc, sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin P → Bool)) (fun _ => (1 : ℝ)) (fun ε => |w ⬝ᵥ V ε|)
    have havg_sq : (∑ ε, (w ⬝ᵥ V ε) ^ 2) / (2 : ℝ) ^ P = r₀ ^ 2 * vecNormSq (Uᵀ *ᵥ w) := by
      simp_rw [V, dot_pkt, sq]; rw [sum_sgn_dot, ← vns_dot]; field_simp [hcp.ne']
    have hdiv : ((∑ ε, |w ⬝ᵥ V ε|) / (2 : ℝ) ^ P) ^ 2 ≤ (r₀ * vecNorm (Uᵀ *ᵥ w)) ^ 2 := by
      have hvsq : vecNorm (Uᵀ *ᵥ w) ^ 2 = vecNormSq (Uᵀ *ᵥ w) :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [div_pow, mul_pow, hvsq, ← havg_sq, div_le_div_iff₀ (pow_pos hcp 2) hcp]
      nlinarith [hcs, hcp]
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (mul_nonneg hr₀ (vecNorm_nonneg _))))
  have hμ_bd : ∀ k : Fin M, |μ k| ≤ θ * r₀ * vecNorm (Uᵀ *ᵥ w) := fun k => by
    have hμeq : μ k = (∑ ε : Fin P → Bool, δ k ε) / (2 : ℝ) ^ P := by
      have hs_eq : ∑ ε, s k ε = (2 : ℝ) ^ P * s₀ k + ∑ ε, δ k ε := by
        simp_rw [show ∀ ε, s k ε = s₀ k + c₂ * (w ⬝ᵥ V ε) + δ k ε from fun ε => by dsimp [δ]; ring,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_hc,
          ← Finset.mul_sum, sum_dot_zero V (sum_pkt_zero U r₀) w, mul_zero, add_zero]
      dsimp [μ]; rw [hs_eq]; field_simp [hcp.ne']; ring
    rw [hμeq, abs_div, abs_of_pos hcp]
    have hsum : ∑ ε, |δ k ε| ≤ θ * ∑ ε, |w ⬝ᵥ V ε| := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ε _ => hδ k ε
    exact (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans hsum) hcp.le).trans
      ((by ring : θ * (∑ ε, |w ⬝ᵥ V ε|) / (2 : ℝ) ^ P = θ * ((∑ ε, |w ⬝ᵥ V ε|) / (2 : ℝ) ^ P)) ▸
        (mul_le_mul_of_nonneg_left havg_abs hθ).trans_eq (by ring))
  have hstep_abs : |step| = (1 / 4) * |η| * |w₂| := by dsimp [step]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hΔp_bd : vecNorm Δw_perp ≤ (1 / 4) * |η| * |w₂| * θ * r₀ * ρ * vecNorm (Uᵀ *ᵥ w) := by
    dsimp [Δw_perp]; rw [vecNorm_smul, abs_div, abs_of_pos hMp, hstep_abs]
    have hsum_bd : ∑ k : Fin M, vecNorm (μ k • x_perp k) ≤ (M : ℝ) * (θ * r₀ * vecNorm (Uᵀ *ᵥ w) * ρ) :=
      (Finset.sum_le_sum fun k _ => (vecNorm_smul (μ k) (x_perp k)).le.trans
        (mul_le_mul (hμ_bd k) (vecNorm_le_of_sq_le hρ (hnorm_perp k)) (vecNorm_nonneg _)
          (mul_nonneg (mul_nonneg hθ hr₀) (vecNorm_nonneg _)))).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left ((vecNorm_sum_le Finset.univ _).trans hsum_bd) (by positivity)).trans_eq (by field_simp [hMp.ne'])
  have hdot_eq : ∀ k' : Fin M,
      (noisyStepVec η w₂ U r₀ x_perp s s₀ w - w) ⬝ᵥ x_perp k' = Δw_perp ⬝ᵥ x_perp k' := fun k' => by
    have hsub : noisyStepVec η w₂ U r₀ x_perp s s₀ w - w = Δw_U + Δw_perp :=
      funext fun i => by simp only [Pi.sub_apply, Pi.add_apply]; linarith [hsplit i]
    have hV_perp : ∀ ε, V ε ⬝ᵥ x_perp k' = 0 := fun ε => by
      dsimp [V, hypercubePocket]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      exact Finset.sum_eq_zero fun p _ => by rw [horth_perp k' p, zero_mul]
    have hDU_perp : Δw_U ⬝ᵥ x_perp k' = 0 := by
      dsimp [Δw_U, dotProduct]
      have hre : ∑ i, step * ((∑ k, (∑ ε, s k ε * V ε i) / (2 : ℝ) ^ P) / (M : ℝ)) * x_perp k' i =
          (step / (M : ℝ)) * ∑ i, ∑ k, (∑ ε, s k ε * V ε i * x_perp k' i) / (2 : ℝ) ^ P := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hre, Finset.sum_comm]
      have hz : ∀ k : Fin M, ∑ i, (∑ ε, s k ε * V ε i * x_perp k' i) / (2 : ℝ) ^ P = 0 := fun k => by
        rw [← Finset.sum_div, Finset.sum_comm]
        have : ∑ ε, ∑ i, s k ε * V ε i * x_perp k' i = ∑ ε, s k ε * (V ε ⬝ᵥ x_perp k') :=
          Finset.sum_congr rfl fun ε _ => by
            dsimp [dotProduct]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; simp [hV_perp]
      simp [hz]
    rw [hsub, add_dotProduct, hDU_perp, zero_add]
  refine ⟨errU, Δw_perp, by simpa [step, mul_assoc] using hproj, herrU_bd, hΔp_bd, hdot_eq,
    fun k' => by
      rw [hdot_eq k']
      exact (abs_dot_le_vecNorm_mul Δw_perp (x_perp k')).trans
        ((mul_le_mul hΔp_bd (vecNorm_le_of_sq_le hρ (hnorm_perp k')) (vecNorm_nonneg _)
          (mul_nonneg (by positivity) (vecNorm_nonneg _))).trans_eq (by ring))⟩

/-! ## Part 3 — Simultaneous First-Hitting Time & Reverse-Geometric Transverse Drift -/

/-- Pure scalar first-hitting time with reverse-geometric control of a transverse-drift envelope
`gPos`/`gNeg` along `0 ≤ t ≤ T_amp`, eliminating trajectory assumptions by induction. -/
lemma noisy_first_hitting_time_with_perp_drift {d P : ℕ} (hP : 1 ≤ P) (hPd : P ≤ d)
    {γ σ₁ r₀ ρ r_perp0 : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 3) (hσ₁ : 0 < σ₁) (hr₀ : 0 < r₀)
    (fP fN gP gN : ℕ → ℝ)
    (hfP0 : fP 0 = σ₁ * Real.sqrt ((P : ℝ) / (d : ℝ)))
    (hfN0 : fN 0 = σ₁ * Real.sqrt ((P : ℝ) / (d : ℝ)))
    (hgP0 : gP 0 ≤ r_perp0) (hgN0 : gN 0 ≤ r_perp0) (hfN_nn : ∀ t, 0 ≤ fN t)
    (hstepP : ∀ t, fP t ≤ 2 * σ₁ → gP t ≤ r_perp0 + (3 / 2) * (ρ ^ 2 / r₀) * σ₁ →
      (1 + γ / 2) * fP t ≤ fP (t + 1) ∧ fP (t + 1) ≤ (1 + 3 * γ / 2) * fP t ∧
      gP (t + 1) ≤ gP t + (γ / 2) * (ρ ^ 2 / r₀) * fP t)
    (hstepN : ∀ t, fN t ≤ 2 * σ₁ → gN t ≤ r_perp0 + (3 / 2) * (ρ ^ 2 / r₀) * σ₁ →
      (1 - 3 * γ / 2) * fN t ≤ fN (t + 1) ∧ fN (t + 1) ≤ (1 - γ / 2) * fN t ∧
      gN (t + 1) ≤ gN t + (γ / 2) * (ρ ^ 2 / r₀) * fN t) :
    ∃ T_amp : ℕ, 1 ≤ T_amp ∧ (T_amp : ℝ) ≤ 2 * Real.log ((d : ℝ) / (P : ℝ)) / γ + 1 ∧
      (∀ t < T_amp, fP t ≤ σ₁) ∧ (σ₁ ≤ fP T_amp ∧ fP T_amp ≤ 2 * σ₁) ∧
      (∀ t ≤ T_amp,
        (1 + γ / 2) ^ t * fP 0 ≤ fP t ∧ fP t ≤ (1 + 3 * γ / 2) ^ t * fP 0 ∧
        (1 - 3 * γ / 2) ^ t * fN 0 ≤ fN t ∧ fN t ≤ (1 - γ / 2) ^ t * fN 0 ∧
        (∑ j ∈ Finset.range t, fP j) ≤ (3 / γ) * σ₁ ∧
        (∑ j ∈ Finset.range t, fN j) ≤ (2 / γ) * σ₁ ∧
        gP t ≤ r_perp0 + (3 / 2) * (ρ ^ 2 / r₀) * σ₁ ∧
        gN t ≤ r_perp0 + (3 / 2) * (ρ ^ 2 / r₀) * σ₁) ∧
      0 < fN T_amp ∧ fN T_amp < fN 0 := by
  classical
  set α_d : ℝ := (γ / 2) * (ρ ^ 2 / r₀)
  have hαd_nn : 0 ≤ α_d := by dsimp [α_d]; positivity
  have hPp : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega); have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdp1 : (1 : ℝ) ≤ (d : ℝ) / P := (one_le_div hPp).mpr (Nat.cast_le.mpr hPd)
  have hprod : Real.sqrt ((d : ℝ) / P) * Real.sqrt ((P : ℝ) / d) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show (d : ℝ) / P * ((P : ℝ) / d) = 1 by field_simp [hPp.ne', hdp.ne'], Real.sqrt_one]
  have hf0_le : fP 0 ≤ σ₁ := hfP0 ▸ mul_le_of_le_one_right hσ₁.le (Real.sqrt_le_one.mpr ((div_le_one hdp).mpr (Nat.cast_le.mpr hPd)))
  have hf0_pos : 0 < fP 0 := by rw [hfP0]; positivity
  have hdrift_cap : ∀ S, S ≤ (3 / γ) * σ₁ → α_d * S ≤ (3 / 2) * (ρ ^ 2 / r₀) * σ₁ := fun S hS =>
    (mul_le_mul_of_nonneg_left hS hαd_nn).trans_eq (by dsimp [α_d]; field_simp [hγ0.ne', hr₀.ne'])
  have h23 : (2 / γ) * σ₁ ≤ (3 / γ) * σ₁ := by
    have := div_le_div_of_nonneg_right (by linarith : 2 * σ₁ ≤ 3 * σ₁) hγ0.le
    simpa [show 2 * σ₁ / γ = (2 / γ) * σ₁ by ring, show 3 * σ₁ / γ = (3 / γ) * σ₁ by ring] using this
  have htelP : ∀ t, (∀ s < t, (1 + γ / 2) * fP s ≤ fP (s + 1)) →
      ∑ s ∈ Finset.range t, fP s ≤ (2 / γ) * (fP t - fP 0) := fun t h => by
    have hsum : (γ / 2) * ∑ s ∈ Finset.range t, fP s ≤ fP t - fP 0 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun s hs => by linarith [h s (Finset.mem_range.mp hs)]).trans_eq
        (Finset.sum_range_sub fP t)
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 / γ)
    rwa [← mul_assoc, show (2 / γ) * (γ / 2) = 1 by field_simp [hγ0.ne'], one_mul] at hm
  have htelN : ∀ t, (∀ s < t, fN (s + 1) ≤ (1 - γ / 2) * fN s) →
      ∑ s ∈ Finset.range t, fN s ≤ (2 / γ) * (fN 0 - fN t) := fun t h => by
    have hsum : (γ / 2) * ∑ s ∈ Finset.range t, fN s ≤ fN 0 - fN t := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun s hs => by linarith [h s (Finset.mem_range.mp hs)]).trans_eq
        (show ∑ s ∈ Finset.range t, (fN s - fN (s + 1)) = fN 0 - fN t by
          have := Finset.sum_range_sub (fun s => -fN s) t
          simpa [sub_eq_add_neg, add_comm] using this)
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 / γ)
    rwa [← mul_assoc, show (2 / γ) * (γ / 2) = 1 by field_simp [hγ0.ne'], one_mul] at hm
  have hGoodP : ∀ t, (∀ s < t, fP s ≤ σ₁) →
      (∀ s ≤ t, gP s ≤ r_perp0 + α_d * ∑ j ∈ Finset.range s, fP j) ∧
      (∀ s < t, (1 + γ / 2) * fP s ≤ fP (s + 1) ∧ fP (s + 1) ≤ (1 + 3 * γ / 2) * fP s) := by
    intro t; induction t with
    | zero => intro _; exact ⟨fun s hs => by simpa [Nat.eq_zero_of_le_zero hs] using hgP0, fun _ hs => by omega⟩
    | succ t ih =>
      intro hcap; obtain ⟨hpd, hst⟩ := ih fun s hs => hcap s (by omega)
      have hS_le : ∑ j ∈ Finset.range t, fP j ≤ (3 / γ) * σ₁ :=
        ((htelP t fun s hs => (hst s hs).1).trans
          (mul_le_mul_of_nonneg_left (by linarith [hcap t (by omega), hf0_pos] : fP t - fP 0 ≤ σ₁)
            (by positivity))).trans (by linarith [h23])
      obtain ⟨hsl, hsu, hdg⟩ := hstepP t (by linarith [hcap t (by omega)])
        ((hpd t le_rfl).trans (by linarith [hdrift_cap _ hS_le]))
      exact ⟨fun s hs => (eq_or_lt_of_le hs).elim
          (fun h => h ▸ by rw [Finset.sum_range_succ]; linarith [hpd t le_rfl, hdg])
          (fun h => hpd s (by omega)),
        fun s hs => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hs)).elim (fun h => h ▸ ⟨hsl, hsu⟩) (hst s)⟩
  have hGoodN : ∀ t, fN t ≤ σ₁ ∧
      (∀ s ≤ t, gN s ≤ r_perp0 + α_d * ∑ j ∈ Finset.range s, fN j) ∧
      (∀ s < t, (1 - 3 * γ / 2) * fN s ≤ fN (s + 1) ∧ fN (s + 1) ≤ (1 - γ / 2) * fN s) := by
    intro t; induction t with
    | zero => exact ⟨hfN0 ▸ hfP0 ▸ hf0_le,
        fun s hs => by simpa [Nat.eq_zero_of_le_zero hs] using hgN0, fun _ hs => by omega⟩
    | succ t ih =>
      obtain ⟨hft, hpd, hst⟩ := ih
      have hS_le : ∑ j ∈ Finset.range t, fN j ≤ (2 / γ) * σ₁ :=
        (htelN t fun s hs => (hst s hs).2).trans
          (mul_le_mul_of_nonneg_left (by linarith [hfN_nn t, hfN0, hfP0, hf0_le]) (by positivity))
      obtain ⟨hsl, hsu, hdg⟩ := hstepN t (by linarith)
        ((hpd t le_rfl).trans (by linarith [hdrift_cap _ (hS_le.trans h23)]))
      exact ⟨by nlinarith [hfN_nn t],
        fun s hs => (eq_or_lt_of_le hs).elim
          (fun h => h ▸ by rw [Finset.sum_range_succ]; linarith [hpd t le_rfl, hdg])
          (fun h => hpd s (by omega)),
        fun s hs => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hs)).elim (fun h => h ▸ ⟨hsl, hsu⟩) (hst s)⟩
  set T_max := max 1 (Nat.ceil (Real.log ((d : ℝ) / P) / (γ / 2)))
  have hreach : (∀ t, 1 ≤ t → t ≤ T_max → fP t < σ₁) → False := fun hcap => by
    obtain ⟨_, hst⟩ := hGoodP T_max fun s hs =>
      if h0 : s = 0 then h0 ▸ hf0_le else (hcap s (Nat.one_le_iff_ne_zero.mpr h0) (by omega)).le
    have hlo : ∀ t ≤ T_max, (1 + γ / 2) ^ t * fP 0 ≤ fP t := fun t => by
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht; rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans (hst t (by omega)).1
    have hpow := (sqrt_le_pow_ceil (γ := γ / 2) hdp1 (by linarith) (by linarith)).trans
      (pow_le_pow_right₀ (by linarith) (le_max_right 1 _))
    linarith [hcap T_max (le_max_left _ _) le_rfl, (show σ₁ = Real.sqrt ((d : ℝ) / P) * fP 0 by
      rw [hfP0]; linear_combination -σ₁ * hprod).trans_le
      ((mul_le_mul_of_nonneg_right hpow hf0_pos.le).trans (hlo T_max le_rfl))]
  have hex : ∃ t : ℕ, 1 ≤ t ∧ σ₁ ≤ fP t := by
    by_contra hno; push Not at hno; exact hreach fun t ht _ => hno t ht
  let T_amp := Nat.find hex; have ⟨hT1, hTge⟩ := Nat.find_spec hex
  have hle_max : T_amp ≤ T_max := by
    by_contra hgt; push Not at hgt
    exact hreach fun t ht _ => by
      have hm := Nat.find_min hex (by omega : t < T_amp); push Not at hm; exact hm ht
  have hTu : (T_amp : ℝ) ≤ 2 * Real.log ((d : ℝ) / P) / γ + 1 := (Nat.cast_le.mpr hle_max).trans <| by
    have hln : 0 ≤ Real.log ((d : ℝ) / P) / (γ / 2) := div_nonneg (Real.log_nonneg hdp1) (by linarith)
    rw [show (T_max : ℝ) = max 1 (Nat.ceil (Real.log ((d : ℝ) / P) / (γ / 2)) : ℝ) by simp [T_max]]
    exact max_le (by linarith [show 2 * Real.log ((d : ℝ) / P) / γ = Real.log ((d : ℝ) / P) / (γ / 2) by ring])
      (by linarith [Nat.ceil_lt_add_one hln, show 2 * Real.log ((d : ℝ) / P) / γ = Real.log ((d : ℝ) / P) / (γ / 2) by ring])
  have hlt_le : ∀ t < T_amp, fP t ≤ σ₁ := fun t ht =>
    if h0 : t = 0 then h0 ▸ hf0_le
    else by have hm := Nat.find_min hex ht; push Not at hm; exact (hm (Nat.one_le_iff_ne_zero.mpr h0)).le
  obtain ⟨hpdP, hstP⟩ := hGoodP T_amp hlt_le
  have hT_32 : fP T_amp ≤ (3 / 2) * σ₁ := by
    have hs := (hstP (T_amp - 1) (by omega)).2
    rw [show T_amp - 1 + 1 = T_amp by omega] at hs; nlinarith [hlt_le (T_amp - 1) (by omega)]
  have hpow_all : ∀ t ≤ T_amp,
      (1 + γ / 2) ^ t * fP 0 ≤ fP t ∧ fP t ≤ (1 + 3 * γ / 2) ^ t * fP 0 ∧
      (1 - 3 * γ / 2) ^ t * fN 0 ≤ fN t ∧ fN t ≤ (1 - γ / 2) ^ t * fN 0 := fun t => by
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht; obtain ⟨ihpl, ihpu, ihnl, ihnu⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨hsp1, hsp2⟩ := hstP t (by omega)
      obtain ⟨hsn1, hsn2⟩ := (hGoodN T_amp).2.2 t (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [pow_succ', mul_assoc]
      · exact (mul_le_mul_of_nonneg_left ihpl (by linarith)).trans hsp1
      · exact hsp2.trans (mul_le_mul_of_nonneg_left ihpu (by linarith))
      · exact (mul_le_mul_of_nonneg_left ihnl (by linarith)).trans hsn1
      · exact hsn2.trans (mul_le_mul_of_nonneg_left ihnu (by linarith))
  have hN0_pos : 0 < fN 0 := by rw [hfN0, ← hfP0]; exact hf0_pos
  refine ⟨T_amp, hT1, hTu, hlt_le, ⟨hTge, by linarith⟩, fun t ht => ?_,
    lt_of_lt_of_le (mul_pos (pow_pos (by linarith) T_amp) hN0_pos) (hpow_all T_amp le_rfl).2.2.1,
    (hpow_all T_amp le_rfl).2.2.2.trans_lt
      (mul_lt_of_lt_one_left hN0_pos
        (pow_lt_one₀ (by linarith : (0 : ℝ) ≤ 1 - γ / 2) (by linarith) (by omega)))⟩
  have hfPt_32 : fP t ≤ (3 / 2) * σ₁ :=
    if h : t < T_amp then by linarith [hlt_le t h] else (show t = T_amp by omega) ▸ hT_32
  have hSP_le : ∑ j ∈ Finset.range t, fP j ≤ (3 / γ) * σ₁ :=
    (htelP t fun s hs => (hstP s (by omega)).1).trans
      ((mul_le_mul_of_nonneg_left (by linarith [hf0_pos] : fP t - fP 0 ≤ (3 / 2) * σ₁)
        (by positivity)).trans_eq (by field_simp [hγ0.ne']))
  have hSN_le : ∑ j ∈ Finset.range t, fN j ≤ (2 / γ) * σ₁ :=
    (htelN t fun s hs => ((hGoodN T_amp).2.2 s (by omega)).2).trans
      (mul_le_mul_of_nonneg_left (by linarith [hfN_nn t, hfN0, hfP0, hf0_le]) (by positivity))
  obtain ⟨h1, h2, h3, h4⟩ := hpow_all t ht
  exact ⟨h1, h2, h3, h4, hSP_le, hSN_le,
    (hpdP t ht).trans (add_le_add_right (hdrift_cap _ hSP_le) _),
    ((hGoodN T_amp).2.1 t ht).trans (add_le_add_right (hdrift_cap _ (hSN_le.trans h23)) _)⟩

/-! ## Part 4 — Reusable Curved Step & Noise-Free Hitting Helpers -/

private lemma curved_step_factor_bounds {r₀ c₂ θ η w₂ c_out : ℝ}
    (hθ_nn : 0 ≤ θ) (hθ_le : θ ≤ c₂ / 2) (hη : 0 < η) (hw2 : |w₂| = c_out)
    (hγ1 : (1 / 4) * η * c_out * c₂ * r₀ ^ 2 ≤ 1 / 3) :
    0 ≤ 1 + (1 / 4) * η * w₂ * c₂ * r₀ ^ 2 ∧
    (1 / 4) * |η| * |w₂| * θ ≤ ((1 / 4) * η * c_out * c₂) / 2 := by
  have hc2 : 0 ≤ c₂ := by linarith
  have hco : 0 ≤ c_out := hw2 ▸ abs_nonneg w₂
  have hγ_nn : 0 ≤ (1 / 4) * η * c_out * c₂ * r₀ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rcases eq_or_eq_neg_of_abs_eq hw2 with rfl | rfl <;> nlinarith
  · rw [abs_of_pos hη, hw2]
    linarith [mul_le_mul_of_nonneg_left hθ_le (by positivity : 0 ≤ (1 / 4) * η * c_out)]

/-- One-step two-sided norm and transverse-drift bounds for `noisyStepVec` with `θ ≤ c₂ / 2`. -/
lemma noisy_curved_step_norm_and_drift {d P M : ℕ} (hM : 0 < M)
    (U : Matrix (Fin d) (Fin P) ℝ) (hU : Uᵀ * U = 1)
    (x_perp : Fin M → Fin d → ℝ) (horth_perp : ∀ k p, (Uᵀ *ᵥ x_perp k) p = 0)
    {r₀ ρ c₂ θ η w₂ c_out : ℝ} (hr₀ : 0 < r₀) (hρ : 0 ≤ ρ)
    (hθ_nn : 0 ≤ θ) (hθ_le : θ ≤ c₂ / 2) (hη : 0 < η)
    (hw2 : |w₂| = c_out) (hγ1 : (1 / 4) * η * c_out * c₂ * r₀ ^ 2 ≤ 1 / 3)
    (hnorm_perp : ∀ k, vecNormSq (x_perp k) ≤ ρ ^ 2)
    (w : Fin d → ℝ) (s : Fin M → (Fin P → Bool) → ℝ) (s₀ : Fin M → ℝ)
    (hδ : ∀ k ε, |s k ε - s₀ k - c₂ * (w ⬝ᵥ hypercubePocket U r₀ ε)| ≤
      θ * |w ⬝ᵥ hypercubePocket U r₀ ε|) :
    let γ : ℝ := (1 / 4) * η * c_out * c₂ * r₀ ^ 2
    let w' := noisyStepVec η w₂ U r₀ x_perp s s₀ w
    (1 + (1 / 4) * η * w₂ * c₂ * r₀ ^ 2 - γ / 2) * vecNorm (Uᵀ *ᵥ w) ≤ vecNorm (Uᵀ *ᵥ w') ∧
    vecNorm (Uᵀ *ᵥ w') ≤ (1 + (1 / 4) * η * w₂ * c₂ * r₀ ^ 2 + γ / 2) * vecNorm (Uᵀ *ᵥ w) ∧
    (∀ k, |(w' - w) ⬝ᵥ x_perp k| ≤ (γ / 2) * (ρ ^ 2 / r₀) * vecNorm (Uᵀ *ᵥ w)) := by
  intro γ w'
  obtain ⟨hs_nn, hf_le⟩ := curved_step_factor_bounds hθ_nn hθ_le hη hw2 hγ1
  obtain ⟨errU, _, heq, herr, _, _, hdp_bd⟩ :=
    noisy_proj_step_bounds hM U hU x_perp horth_perp hr₀.le hρ hθ_nn hnorm_perp w s s₀ hδ
  have herr' : vecNorm errU ≤ (γ / 2) * vecNorm (Uᵀ *ᵥ w) := by
    have hm := mul_le_mul_of_nonneg_right hf_le (mul_nonneg (sq_nonneg r₀) (vecNorm_nonneg (Uᵀ *ᵥ w)))
    calc vecNorm errU
        ≤ (1 / 4) * |η| * |w₂| * θ * r₀ ^ 2 * vecNorm (Uᵀ *ᵥ w) := herr
      _ = (1 / 4) * |η| * |w₂| * θ * (r₀ ^ 2 * vecNorm (Uᵀ *ᵥ w)) := by ring
      _ ≤ (1 / 4) * η * c_out * c₂ / 2 * (r₀ ^ 2 * vecNorm (Uᵀ *ᵥ w)) := hm
      _ = (γ / 2) * vecNorm (Uᵀ *ᵥ w) := by dsimp [γ]; ring
  have hsb := vecNorm_smul_add_bounds hs_nn (Uᵀ *ᵥ w) errU
  refine ⟨by rw [show Uᵀ *ᵥ w' = _ from heq]; linarith,
    by rw [show Uᵀ *ᵥ w' = _ from heq]; linarith,
    fun k => by
      have hm := mul_le_mul_of_nonneg_right hf_le
        (mul_nonneg (mul_nonneg hr₀.le (sq_nonneg ρ)) (vecNorm_nonneg (Uᵀ *ᵥ w)))
      calc |(w' - w) ⬝ᵥ x_perp k|
          ≤ (1 / 4) * |η| * |w₂| * θ * r₀ * ρ ^ 2 * vecNorm (Uᵀ *ᵥ w) := hdp_bd k
        _ = (1 / 4) * |η| * |w₂| * θ * (r₀ * ρ ^ 2 * vecNorm (Uᵀ *ᵥ w)) := by ring
        _ ≤ (1 / 4) * η * c_out * c₂ / 2 * (r₀ * ρ ^ 2 * vecNorm (Uᵀ *ᵥ w)) := hm
        _ = (γ / 2) * (ρ ^ 2 / r₀) * vecNorm (Uᵀ *ᵥ w) := by dsimp [γ]; field_simp [hr₀.ne']⟩

/-- Finite maximum `max_k |w ⬝ᵥ x_perp k|` over a nonempty noise bank `Fin M`. -/
def perpSup {d M : ℕ} (hM : 0 < M) (x_perp : Fin M → Fin d → ℝ) (w : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun k => |w ⬝ᵥ x_perp k|)

lemma abs_dot_perp_le_perpSup {d M : ℕ} (hM : 0 < M) (x_perp : Fin M → Fin d → ℝ)
    (w : Fin d → ℝ) (k : Fin M) : |w ⬝ᵥ x_perp k| ≤ perpSup hM x_perp w :=
  Finset.le_sup' (fun k => |w ⬝ᵥ x_perp k|) (Finset.mem_univ k)

lemma perpSup_le_of_step {d M : ℕ} (hM : 0 < M) (x_perp : Fin M → Fin d → ℝ)
    (w w' : Fin d → ℝ) {δ : ℝ} (hd : ∀ k, |(w' - w) ⬝ᵥ x_perp k| ≤ δ) :
    perpSup hM x_perp w' ≤ perpSup hM x_perp w + δ :=
  Finset.sup'_le _ _ fun k _ => by
    have heq : w' ⬝ᵥ x_perp k = w ⬝ᵥ x_perp k + (w' - w) ⬝ᵥ x_perp k := by rw [sub_dotProduct]; ring
    rw [heq]; linarith [abs_add_le (w ⬝ᵥ x_perp k) ((w' - w) ⬝ᵥ x_perp k),
      abs_dot_perp_le_perpSup hM x_perp w k, hd k]

lemma dot_add_perp_le_win {d P M : ℕ} (U : Matrix (Fin d) (Fin P) ℝ) (x_perp : Fin M → Fin d → ℝ)
    {r₀ σ₁ r_perp0 ρ r_win : ℝ} (w : Fin d → ℝ) (hw : vecNorm (Uᵀ *ᵥ w) ≤ 2 * σ₁)
    (hp : ∀ k, |w ⬝ᵥ x_perp k| ≤ r_perp0 + (3 / 2) * (ρ ^ 2 / r₀) * σ₁)
    (hstep_rad : 2 * σ₁ * Real.sqrt ((P : ℝ) * r₀ ^ 2) + (r_perp0 + (3 / 2) * (ρ ^ 2 / r₀) * σ₁) ≤ r_win)
    (ε : Fin P → Bool) (k : Fin M) : |w ⬝ᵥ hypercubePocket U r₀ ε| + |w ⬝ᵥ x_perp k| ≤ r_win := by
  have hV := hypercube_dot_le_rad U w (r₀ := r₀) (r_win := 2 * σ₁ * Real.sqrt ((P : ℝ) * r₀ ^ 2))
    (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _)) ε
  linarith [hp k, hstep_rad]

end
end Paper.Library.CoherentFitting.SpacetimeClosure.NoisyHypercubeBessel
