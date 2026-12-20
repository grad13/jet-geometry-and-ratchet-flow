module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Paper.Library.CoherentFitting.SpectralAndHinges.FlatMinimaPrimitives — Hessian Split, Dinh Gauge & Carry Averages

Reusable library definitions and helper lemmas extracted from `Ch6FlatMinima`:
1. `partAForm`, `partBForm`, `hessianForm`, `partAForm_ker_eq_zero`: Gauss–Newton + Carry Hessian
   bilinear forms and kernel annihilation of Part A.
2. `dinhTrace`, `dinhTrace_sub_amgm`: Layerwise Dinh scale-gauge trace and completing-the-square.
3. `carry_cycle_average`: Zero-mean mini-batch Carry cycle average cancellation.
4. `theorem_5_1b_psd_local_min_kernel_inclusion`, `theorem_5_2b_scale_pullback_hessian`,
   `theorem_5_3c_K_batch_amgm_suppression`: PSD local-min kernel inclusion, pullback scaling, and
   general `K`-batch AM-GM singular-fiber suppression.
-/

namespace Paper.Library.CoherentFitting.SpectralAndHinges.FlatMinimaPrimitives

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- Part A (covariant Gauss–Newton / pullback metric) bilinear form
`(u, v) ↦ D2l (DPhi u) (DPhi v)`. -/
def partAForm {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi : E →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun u := (D2l (DPhi u)).comp DPhi
  map_add' u₁ u₂ := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, map_smul,
      smul_eq_mul]

@[simp]
lemma partAForm_apply {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi : E →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (u v : E) :
    partAForm DPhi D2l u v = D2l (DPhi u) (DPhi v) := rfl

/-- Part B (singular Carry / second-jet connection) bilinear form
`(u, v) ↦ Dl (D2Phi u v)`. -/
def partBForm {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (D2Phi : E →ₗ[ℝ] E →ₗ[ℝ] F) (Dl : F →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun u := Dl.comp (D2Phi u)
  map_add' u₁ u₂ := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, map_smul,
      smul_eq_mul]

@[simp]
lemma partBForm_apply {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (D2Phi : E →ₗ[ℝ] E →ₗ[ℝ] F) (Dl : F →ₗ[ℝ] ℝ) (u v : E) :
    partBForm D2Phi Dl u v = Dl (D2Phi u v) := rfl

/-- Full second-order Hessian bilinear form `H_L := H_A + H_B`. -/
def hessianForm {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi : E →ₗ[ℝ] F) (D2Phi : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (Dl : F →ₗ[ℝ] ℝ) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  partAForm DPhi D2l + partBForm D2Phi Dl

@[simp]
lemma hessianForm_apply {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi : E →ₗ[ℝ] F) (D2Phi : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (Dl : F →ₗ[ℝ] ℝ) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (u v : E) :
    hessianForm DPhi D2Phi Dl D2l u v = D2l (DPhi u) (DPhi v) + Dl (D2Phi u v) := by
  simp only [hessianForm, LinearMap.add_apply, partAForm_apply, partBForm_apply]

/-- Part A vanishes identically whenever the left argument lies in `LinearMap.ker DPhi`. -/
lemma partAForm_ker_eq_zero {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (DPhi : E →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {u : E} (hu : u ∈ LinearMap.ker DPhi) (v : E) :
    partAForm DPhi D2l u v = 0 := by
  rw [partAForm_apply, LinearMap.mem_ker.mp hu, map_zero, LinearMap.zero_apply]

/-- Layerwise scale-rescaled parameter-space Hessian trace `α⁻¹ ^ 2 * h1 + α ^ 2 * h2`. -/
def dinhTrace (h1 h2 α : ℝ) : ℝ := α⁻¹ ^ 2 * h1 + α ^ 2 * h2

/-- Exact completing-the-square identity for `dinhTrace h1 h2 α - 2 * Real.sqrt (h1 * h2)`. -/
lemma dinhTrace_sub_amgm {h1 h2 α : ℝ} (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2) (hα : α ≠ 0) :
    dinhTrace h1 h2 α - 2 * Real.sqrt (h1 * h2) =
      (α⁻¹ * Real.sqrt h1 - α * Real.sqrt h2) ^ 2 := by
  unfold dinhTrace
  rw [Real.sqrt_mul hh1]
  have h1sq : Real.sqrt h1 ^ 2 = h1 := Real.sq_sqrt hh1
  have h2sq : Real.sqrt h2 ^ 2 = h2 := Real.sq_sqrt hh2
  calc
    α⁻¹ ^ 2 * h1 + α ^ 2 * h2 - 2 * (Real.sqrt h1 * Real.sqrt h2)
        = α⁻¹ ^ 2 * Real.sqrt h1 ^ 2 + α ^ 2 * Real.sqrt h2 ^ 2 -
            2 * (α⁻¹ * α) * (Real.sqrt h1 * Real.sqrt h2) := by
          rw [h1sq, h2sq, inv_mul_cancel₀ hα, mul_one]
    _ = (α⁻¹ * Real.sqrt h1 - α * Real.sqrt h2) ^ 2 := by ring

/-- Cycle-average of mini-batch Carry residuals decomposed into coherent mean `r_bar` and
zero-sum fluctuations `r_tilde`. -/
lemma carry_cycle_average {F : Type*} [AddCommGroup F] [Module ℝ F]
    {M : ℕ} (hM : 1 ≤ M) (r r_tilde : Fin M → (F →ₗ[ℝ] ℝ)) (r_bar : F →ₗ[ℝ] ℝ)
    (h_decomp : ∀ m : Fin M, r m = r_bar + r_tilde m)
    (h_zero_mean : ∑ m : Fin M, r_tilde m = 0) (q : F) :
    (1 / (M : ℝ)) * ∑ m : Fin M, r m q = r_bar q := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hpt : ∀ m : Fin M, r m q = r_bar q + r_tilde m q := fun m => by
    rw [h_decomp m, LinearMap.add_apply]
  have htilde_zero : ∑ m : Fin M, r_tilde m q = 0 := by
    have h0 : (∑ m : Fin M, r_tilde m) q = 0 := by
      rw [h_zero_mean, LinearMap.zero_apply]
    simpa only [LinearMap.sum_apply] using h0
  have hsum_eq : ∑ m : Fin M, r m q = (M : ℝ) * r_bar q := by
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, htilde_zero, add_zero]
  rw [hsum_eq, ← mul_assoc, one_div_mul_cancel hM_ne, one_mul]

/-- **Theorem 5.1b (Pointwise PSD Kernel Inclusion & `K₂ ⊆ K₁⁰ ⊆ ker H_L` at Local Minima)**:
Under `H_L` symmetric PSD, `u ∈ ker DPhi` with `H_B(u, u) = 0` lies in `ker H_L`, and at `Dl ∘ DPhi = 0`
every Porteous vector (`D2Phi z u ∈ range DPhi`) obeys `H_B(u, u) = 0` and `u ∈ ker H_L`. -/
theorem theorem_5_1b_psd_local_min_kernel_inclusion
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (DPhi : E →ₗ[ℝ] F) (D2Phi : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (Dl : F →ₗ[ℝ] ℝ) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hH_symm : ∀ u v : E,
      hessianForm DPhi D2Phi Dl D2l u v = hessianForm DPhi D2Phi Dl D2l v u)
    (hH_psd : ∀ w : E, 0 ≤ hessianForm DPhi D2Phi Dl D2l w w) :
    (∀ u ∈ LinearMap.ker DPhi, partBForm D2Phi Dl u u = 0 →
      u ∈ LinearMap.ker (hessianForm DPhi D2Phi Dl D2l)) ∧
    ((∀ w : E, Dl (DPhi w) = 0) →
      ∀ u ∈ LinearMap.ker DPhi, (∀ z ∈ LinearMap.ker DPhi, D2Phi z u ∈ LinearMap.range DPhi) →
        partBForm D2Phi Dl u u = 0 ∧ u ∈ LinearMap.ker (hessianForm DPhi D2Phi Dl D2l)) := by
  have hpt : ∀ u ∈ LinearMap.ker DPhi, partBForm D2Phi Dl u u = 0 →
      u ∈ LinearMap.ker (hessianForm DPhi D2Phi Dl D2l) := by
    intro u hu hBu
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro v
    rw [LinearMap.zero_apply]
    set H := hessianForm DPhi D2Phi Dl D2l
    have hHu : H u u = 0 := by
      change hessianForm DPhi D2Phi Dl D2l u u = 0
      rw [hessianForm_apply]
      have hA : D2l (DPhi u) (DPhi u) = 0 := partAForm_ker_eq_zero DPhi D2l hu u
      have hB : Dl (D2Phi u u) = 0 := hBu
      rw [hA, hB, add_zero]
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * H u v + t ^ 2 * H v v := by
      intro t
      have h0 := hH_psd (u + t • v)
      have hexp : H (u + t • v) (u + t • v) = H u u + 2 * t * H u v + t ^ 2 * H v v := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hH_symm v u]
        ring
      rw [hexp, hHu, zero_add] at h0
      exact h0
    by_contra hne
    set a := H v v
    set b := H u v
    have htest := hquad (-b / (a + 1))
    have ha_nonneg : 0 ≤ a := hH_psd v
    have hden_pos : 0 < a + 1 := by linarith
    have hcalc : 2 * (-b / (a + 1)) * b + (-b / (a + 1)) ^ 2 * a =
        -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
      field_simp [hden_pos.ne']
      ring
    rw [hcalc] at htest
    have hnum_pos : 0 < b ^ 2 * (a + 2) := mul_pos (sq_pos_of_ne_zero hne) (by linarith)
    have hneg : -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hden_pos.ne')
    linarith
  refine ⟨hpt, ?_⟩
  intro hstat u hu hK2
  rcases hK2 u hu with ⟨z, hz⟩
  have hBu : partBForm D2Phi Dl u u = 0 := by
    rw [partBForm_apply, ← hz, hstat z]
  exact ⟨hBu, hpt u hu hBu⟩

/-- **Theorem 5.2b (Pullback Hessian Scaling under Positively Homogeneous Reparameterization)**:
Pulling back a block-diagonal quadratic form `H₁(u₁, u₁) + H₂(u₂, u₂)` along
`D(ψ_α⁻¹)(u₁, u₂) = (α⁻¹ • u₁, α • u₂)` transforms its value to `dinhTrace (H₁ u₁ u₁) (H₂ u₂ u₂) α`. -/
theorem theorem_5_2b_scale_pullback_hessian
    {E1 E2 : Type*} [AddCommGroup E1] [Module ℝ E1] [AddCommGroup E2] [Module ℝ E2]
    (H1 : E1 →ₗ[ℝ] E1 →ₗ[ℝ] ℝ) (H2 : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ)
    (u1 : E1) (u2 : E2) (α : ℝ) :
    H1 (α⁻¹ • u1) (α⁻¹ • u1) + H2 (α • u2) (α • u2) =
      dinhTrace (H1 u1 u1) (H2 u2 u2) α := by
  unfold dinhTrace
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **General `K`-Batch Product vs. Full-Batch GD Inequality**:
For `K ≥ 1` mini-batches with singular curvatures `μ : Fin K → ℝ`, mean `μ_B = (1/K) ∑ μ_i`,
and `0 ≤ 1 + η * μ_i`, the 1-epoch sequential product obeys `∏ i, (1 + η * μ i) ≤ (1 + η * μ_B)^K`,
with strict inequality whenever `∃ i j, μ i ≠ μ j`. -/
theorem theorem_5_3c_K_batch_amgm_suppression
    {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η) (μ : Fin K → ℝ)
    (hnn : ∀ i : Fin K, 0 ≤ 1 + η * μ i) :
    let μ_B : ℝ := (1 / (K : ℝ)) * ∑ i : Fin K, μ i
    (∏ i : Fin K, (1 + η * μ i) ≤ (1 + η * μ_B) ^ K) ∧
    ((∃ i j : Fin K, μ i ≠ μ j) →
      ∏ i : Fin K, (1 + η * μ i) < (1 + η * μ_B) ^ K) := by
  intro μ_B
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hsum_eq : (1 / (K : ℝ)) * ∑ i : Fin K, (1 + η * μ i) = 1 + η * μ_B := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    dsimp [μ_B]
    field_simp [hK_ne]
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin K)), (0 : ℝ) ≤ 1 / (K : ℝ) := fun _ _ =>
    div_nonneg zero_le_one hK_pos.le
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin K)), (1 / (K : ℝ)) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hK_ne]
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin K))
    (fun _ => (1 / (K : ℝ))) (fun i => 1 + η * μ i) hw_nn hw_sum (fun i _ => hnn i)
  have hmean_eq : ∑ i : Fin K, (1 / (K : ℝ)) * (1 + η * μ i) = 1 + η * μ_B := by
    rw [← Finset.mul_sum, hsum_eq]
  have hprod_rpow : ∏ i : Fin K, (1 + η * μ i) ^ (1 / (K : ℝ)) =
      (∏ i : Fin K, (1 + η * μ i)) ^ (1 / (K : ℝ)) := by
    rw [Real.finsetProd_rpow _ _ (fun i _ => hnn i)]
  rw [hmean_eq, hprod_rpow] at hamgm
  have hprod_nn : 0 ≤ ∏ i : Fin K, (1 + η * μ i) := Finset.prod_nonneg (fun i _ => hnn i)
  have hle : ∏ i : Fin K, (1 + η * μ i) ≤ (1 + η * μ_B) ^ K := by
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hamgm K
    have hlhs : ((∏ i : Fin K, (1 + η * μ i)) ^ (1 / (K : ℝ))) ^ K =
        ∏ i : Fin K, (1 + η * μ i) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn, one_div_mul_cancel hK_ne,
        Real.rpow_one]
    rwa [hlhs] at hpow
  refine ⟨hle, ?_⟩
  rintro ⟨i₀, j₀, hne⟩
  apply lt_of_le_of_ne hle
  intro heq
  have hmean_nn : 0 ≤ 1 + η * μ_B := by
    rw [← hmean_eq]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (div_nonneg zero_le_one hK_pos.le) (hnn i))
  have hgeom_eq : ∏ i : Fin K, (1 + η * μ i) ^ (1 / (K : ℝ)) = 1 + η * μ_B := by
    rw [hprod_rpow, heq, ← Real.rpow_natCast, ← Real.rpow_mul hmean_nn,
      mul_one_div_cancel hK_ne, Real.rpow_one]
  have hall := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' (Finset.univ : Finset (Fin K))
    (fun _ => (1 / (K : ℝ))) (fun i => 1 + η * μ i) hw_nn hw_sum (fun i _ => hnn i)).mp
    (by rw [hmean_eq]; exact hgeom_eq)
  have hi := hall i₀ (Finset.mem_univ i₀) (div_pos zero_lt_one hK_pos).ne'
  have hj := hall j₀ (Finset.mem_univ j₀) (div_pos zero_lt_one hK_pos).ne'
  have h1 : 1 + η * μ i₀ = 1 + η * μ j₀ := by linarith
  have h2 : η * μ i₀ = η * μ j₀ := by linarith
  exact hne (mul_left_cancel₀ hη.ne' h2)

end
end
end Paper.Library.CoherentFitting.SpectralAndHinges.FlatMinimaPrimitives
