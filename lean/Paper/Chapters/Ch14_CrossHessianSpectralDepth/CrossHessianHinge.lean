module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_HingePrimitives
public import Paper.Library.CoherentFitting.SpectralAndHinges.HingePoincare
import Mathlib.Tactic

/-!
# `Paper.Chapters.Ch14_CrossHessianSpectralDepth.CrossHessianHinge`

Chapter 14 (`\label{thm:hinge-master}`):
Poincaré Cross-Hessian Hinge Bound, PSD Range Containment, and Block Kronecker–Schur Reduction.
-/

namespace Paper.Chapters.Ch14_CrossHessianSpectralDepth.CrossHessianHinge

open Paper.Definition.ModelAxioms.M1_HingePrimitives
open Paper.Library.CoherentFitting.SpectralAndHinges.HingePoincare

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 14.2(1) (Finite Secant-Jump Step + Poincaré–Cross-Hessian Master Bound)**:
1. Finite secant-jump triangle step decomposing `g i - g j` into tangential Cross-Hessian
   variation `M_bd * d i j`, label variation `Λ_y * |y i - y j|`, and kink jumps `J i j`.
2. Constant-label bound `empVar g ≤ (M_bd² / λ_in) * geomEnergy W d`.
3. General 3-term bound with label jumps `Λ_y |y_i - y_j|` and ReLU kink jumps `J i j`. -/
theorem poincare_cross_hessian_bound
    {n : ℕ} {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X]
    (W : Fin n → Fin n → ℝ) (g : Fin n → E) (d J : Fin n → Fin n → ℝ) (y : Fin n → ℝ)
    (lam_in M_bd Λ_y : ℝ)
    (hlam : 0 < lam_in) (hM : 0 ≤ M_bd) (hLy : 0 ≤ Λ_y)
    (hW : ∀ i j, 0 ≤ W i j) (hd : ∀ i j, 0 ≤ d i j) (hJ : ∀ i j, 0 ≤ J i j)
    (hpoincare : lam_in * empVar g ≤ dirichletEnergy W g) :
    (∀ (g_sm : X → ℝ → E) (x : Fin n → X) (δ_k : Fin n → E),
      (∀ i, g i = g_sm (x i) (y i) + δ_k i) →
      (∀ i j, ‖x i - x j‖ ≤ d i j) →
      (∀ i j, ‖g_sm (x i) (y i) - g_sm (x j) (y i)‖ ≤ M_bd * ‖x i - x j‖) →
      (∀ i j, ‖g_sm (x j) (y i) - g_sm (x j) (y j)‖ ≤ Λ_y * |y i - y j|) →
      (∀ i j, ‖δ_k i - δ_k j‖ ≤ J i j) →
      ∀ i j, ‖g i - g j‖ ≤ M_bd * d i j + Λ_y * |y i - y j| + J i j) ∧
    ((∀ i j, ‖g i - g j‖ ≤ M_bd * d i j) →
      empVar g ≤ (M_bd ^ 2 / lam_in) * geomEnergy W d) ∧
    ((∀ i j, ‖g i - g j‖ ≤ M_bd * d i j + Λ_y * |y i - y j| + J i j) →
      empVar g ≤ (3 * M_bd ^ 2 / lam_in) * geomEnergy W d +
        (3 * Λ_y ^ 2 / lam_in) * dirichletEnergy W y +
        (3 / lam_in) * geomEnergy W J) := by
  have h1 : empVar g ≤ (1 / lam_in) * dirichletEnergy W g := by
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hlam).mpr (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro g_sm x δ_k hdec hdist htan hlbl hkink i j
    have hsplit : g i - g j =
        (g_sm (x i) (y i) - g_sm (x j) (y i)) +
          ((g_sm (x j) (y i) - g_sm (x j) (y j)) + (δ_k i - δ_k j)) := by
      rw [hdec i, hdec j]
      abel
    have htri1 : ‖g i - g j‖ ≤
        ‖g_sm (x i) (y i) - g_sm (x j) (y i)‖ +
          ‖(g_sm (x j) (y i) - g_sm (x j) (y j)) + (δ_k i - δ_k j)‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    have htri2 := norm_add_le (g_sm (x j) (y i) - g_sm (x j) (y j)) (δ_k i - δ_k j)
    have htan_d : M_bd * ‖x i - x j‖ ≤ M_bd * d i j :=
      mul_le_mul_of_nonneg_left (hdist i j) hM
    linarith [htan i j, hlbl i j, hkink i j]
  · intro hedge
    have hdir := poincare_dirichlet_le_geom W g d hM hW hd hedge
    have hstep := mul_le_mul_of_nonneg_left hdir (by positivity : (0 : ℝ) ≤ 1 / lam_in)
    calc empVar g ≤ (1 / lam_in) * dirichletEnergy W g := h1
      _ ≤ (1 / lam_in) * (M_bd ^ 2 * geomEnergy W d) := hstep
      _ = (M_bd ^ 2 / lam_in) * geomEnergy W d := by ring
  · intro hedge
    have hdir := poincare_dirichlet_three_term_le W g d J y hM hLy hW hd hJ hedge
    have hstep := mul_le_mul_of_nonneg_left hdir (by positivity : (0 : ℝ) ≤ 1 / lam_in)
    calc empVar g ≤ (1 / lam_in) * dirichletEnergy W g := h1
      _ ≤ (1 / lam_in) * (3 * M_bd ^ 2 * geomEnergy W d +
            3 * Λ_y ^ 2 * dirichletEnergy W y + 3 * geomEnergy W J) := hstep
      _ = (3 * M_bd ^ 2 / lam_in) * geomEnergy W d +
            (3 * Λ_y ^ 2 / lam_in) * dirichletEnergy W y +
            (3 / lam_in) * geomEnergy W J := by ring

/-- **Theorem 2.1(2) (PSD Cross-Hessian Range Containment)**:
Under symmetric PSD `D²ℓ`, `G_θ(u, u) = 0` implies `M_GN(u, v) = 0` for all `v`, and at `Dℓ = 0`,
`M(u, v) = 0` for all `v`. -/
theorem psd_range_containment
    {E X F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup F] [Module ℝ F]
    (DthetaPhi : E →ₗ[ℝ] F) (DxPhi : X →ₗ[ℝ] F)
    (D2mix : E →ₗ[ℝ] X →ₗ[ℝ] F) (D2l : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (Dl : F →ₗ[ℝ] ℝ)
    (hD2l_symm : ∀ y₁ y₂ : F, D2l y₁ y₂ = D2l y₂ y₁)
    (hD2l_psd : ∀ y : F, 0 ≤ D2l y y) :
    (∀ u : E, D2l (DthetaPhi u) (DthetaPhi u) = 0 →
      ∀ v : X, crossHessianGN DthetaPhi DxPhi D2l u v = 0) ∧
    (∀ u ∈ LinearMap.ker DthetaPhi, ∀ v : X,
      crossHessianGN DthetaPhi DxPhi D2l u v = 0 ∧
      crossHessian DthetaPhi DxPhi D2mix D2l Dl u v = crossHessianMix D2mix Dl u v) ∧
    (Dl = 0 → ∀ u : E, D2l (DthetaPhi u) (DthetaPhi u) = 0 →
      ∀ v : X, crossHessian DthetaPhi DxPhi D2mix D2l Dl u v = 0) := by
  have hCS : ∀ u : E, D2l (DthetaPhi u) (DthetaPhi u) = 0 →
      ∀ v : X, crossHessianGN DthetaPhi DxPhi D2l u v = 0 := fun u hu v =>
    psd_bilinear_zero_implies_orth D2l hD2l_symm hD2l_psd hu (DxPhi v)
  refine ⟨hCS, ?_, ?_⟩
  · intro u hu v
    have h0 : DthetaPhi u = 0 := LinearMap.mem_ker.mp hu
    have hGN : crossHessianGN DthetaPhi DxPhi D2l u v = 0 := by
      unfold crossHessianGN; rw [h0, map_zero, LinearMap.zero_apply]
    refine ⟨hGN, ?_⟩
    unfold crossHessian; rw [hGN, zero_add]
  · intro hDl u hu v
    unfold crossHessian crossHessianMix
    rw [hCS u hu v]
    simp [hDl]

/-- **Theorem 2.1(3) (General Inner-Product Block Kron Schur Decomposition)**:
Exact completion-of-squares identity, lower bound, and strict equality criterion for
`S := A - B_op ∘ C_inv ∘ B_adj`. -/
theorem block_kron_schur
    {B I : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup I] [InnerProductSpace ℝ I]
    (A : B →ₗ[ℝ] B) (B_op : I →ₗ[ℝ] B) (B_adj : B →ₗ[ℝ] I)
    (C C_inv : I →ₗ[ℝ] I)
    (hadj : ∀ xB : B, ∀ xI : I, @inner ℝ B _ xB (B_op xI) = @inner ℝ I _ (B_adj xB) xI)
    (hCsymm : ∀ z₁ z₂ : I, @inner ℝ I _ z₁ (C z₂) = @inner ℝ I _ (C z₁) z₂)
    (hCinv : ∀ z : I, C (C_inv z) = z)
    (hCpsd : ∀ z : I, 0 ≤ @inner ℝ I _ z (C z)) :
    let S : B →ₗ[ℝ] B := A - B_op.comp (C_inv.comp B_adj)
    let E_quad : B → I → ℝ := fun xB xI =>
      @inner ℝ B _ xB (A xB) + 2 * @inner ℝ B _ xB (B_op xI) + @inner ℝ I _ xI (C xI)
    (∀ xB xI, E_quad xB xI = @inner ℝ B _ xB (S xB) +
      @inner ℝ I _ (xI + C_inv (B_adj xB)) (C (xI + C_inv (B_adj xB)))) ∧
    (∀ xB xI, @inner ℝ B _ xB (S xB) ≤ E_quad xB xI) ∧
    ((∀ z : I, z ≠ 0 → 0 < @inner ℝ I _ z (C z)) →
      ∀ xB xI, E_quad xB xI = @inner ℝ B _ xB (S xB) ↔ xI = -C_inv (B_adj xB)) := by
  intro S E_quad
  have hid : ∀ xB xI, E_quad xB xI = @inner ℝ B _ xB (S xB) +
      @inner ℝ I _ (xI + C_inv (B_adj xB)) (C (xI + C_inv (B_adj xB))) :=
    block_schur_completion_identity A B_op B_adj C C_inv hadj hCsymm hCinv
  refine ⟨hid, fun xB xI => ?_, fun hCpos xB xI => ?_⟩
  · rw [hid xB xI]
    linarith [hCpsd (xI + C_inv (B_adj xB))]
  · rw [hid xB xI]
    constructor
    · intro heq
      have h0 : @inner ℝ I _ (xI + C_inv (B_adj xB)) (C (xI + C_inv (B_adj xB))) = 0 := by linarith
      have hz : xI + C_inv (B_adj xB) = 0 := by
        by_contra hne
        linarith [hCpos _ hne]
      exact eq_neg_of_add_eq_zero_left hz
    · intro hx
      rw [hx, neg_add_cancel, map_zero, inner_zero_right, add_zero]

end
end
end Paper.Chapters.Ch14_CrossHessianSpectralDepth.CrossHessianHinge
