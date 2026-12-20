module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_HingePrimitives
public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.CoherentFitting.SpectralAndHinges.OrbitEquivarianceNoGo
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch14_CrossHessianSpectralDepth.SpatialGatingConvexObstruction

Monograph Chapter 14:
1. Group-indexed orbit equivariance (`G`, `g • x`, `π g y`), exact orbit-quotient factorization,
   empirical risk invariance, and parameter gradient-flow invariance.
2. Depth-2 (`L = 1`) convex-hull non-separability (monotone rank-1 gate & arbitrary-width
   convex-cone Jensen obstruction) vs. depth-3 (`L = 2` hidden layers) compact-support spatial
   gating `σ(b - ∑_k σ(w_k ⬝ᵥ x + c_k))` with explicit cross-polytope witness.
-/

namespace Paper.Chapters.Ch14_CrossHessianSpectralDepth.SpatialGatingConvexObstruction

open Paper.Definition.ModelAxioms.M1_HingePrimitives
open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.CoherentFitting.SpectralAndHinges.OrbitEquivarianceNoGo
open scoped BigOperators Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Group-Indexed Orbit Equivariance, Quotient Risk & Gradient-Flow Invariance -/

/-- Probability-weighted empirical risk on `Fin n` samples `(x, y)`. -/
def empRisk {n : ℕ} {E X F : Type*} (ℓ : F → F → ℝ) (Φ : E → X → F) (p : Fin n → ℝ)
    (x : Fin n → X) (y : Fin n → F) (θ : E) : ℝ := ∑ i : Fin n, p i * ℓ (Φ θ (x i)) (y i)
/-- Finite-group orbit-averaged empirical risk over `(g • x i, π g (y i))`. -/
def orbitEmpRisk {n : ℕ} {G E X F : Type*} [Fintype G] [SMul G X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (π : G → (F ≃L[ℝ] F)) (ℓ : F → F → ℝ) (Φ : E → X → F)
    (p : Fin n → ℝ) (x : Fin n → X) (y : Fin n → F) (θ : E) : ℝ :=
  (1 / (Fintype.card G : ℝ)) * ∑ g : G, empRisk ℓ Φ p (fun i => g • x i) (fun i => π g (y i)) θ
/-- Diagonal `G`-orbit equivalence relation on `X × F`: `(x, y) ~ (g • x, π g y)`. -/
def orbitSetoid (G : Type*) [Group G] {X F : Type*} [MulAction G X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (π : G → (F ≃L[ℝ] F)) (hπ_one : ∀ y : F, π 1 y = y)
    (hπ_mul : ∀ g h : G, ∀ y : F, π (g * h) y = π g (π h y)) : Setoid (X × F) where
  r a b := ∃ g : G, g • a.1 = b.1 ∧ π g a.2 = b.2
  iseqv :=
    ⟨fun a => ⟨1, one_smul G a.1, hπ_one a.2⟩,
     by rintro a b ⟨g, h1, h2⟩; exact ⟨g⁻¹, by rw [← h1, inv_smul_smul],
        by rw [← h2, ← hπ_mul, inv_mul_cancel, hπ_one]⟩,
     by rintro a b c ⟨g₁, h11, h12⟩ ⟨g₂, h21, h22⟩
        exact ⟨g₂ * g₁, by rw [mul_smul, h11, h21], by rw [hπ_mul, h12, h22]⟩⟩

/-- **Group-Indexed Chain-Rule Equivariance & Covariant-Label Cross-Hessian Invariance**:
Generalizes single-element `(g, π)` equivariance to an arbitrary (possibly infinite) index set or
group `G` acting on inputs `g • x` via `actX g` and outputs via `π g`. -/
theorem group_indexed_orbit_equivariance_chain_and_hessian
    {G E X F : Type*} [SMul G X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (actX : G → (X ≃L[ℝ] X)) (hactX : ∀ g : G, ∀ x : X, actX g x = g • x)
    (π : G → (F ≃L[ℝ] F)) (Φ : X → F) (x : X) (y : F)
    (Dx : X → (X →L[ℝ] F)) (Dtheta : X → (E →ₗ[ℝ] F)) (D2mix : X → (E →ₗ[ℝ] X →ₗ[ℝ] F))
    (D2l : F → (F →ₗ[ℝ] F →ₗ[ℝ] ℝ)) (Dl : F → (F →ₗ[ℝ] ℝ))
    (hDl_inv : ∀ g : G, ∀ z : F, Dl (π g y) (π g z) = Dl y z)
    (hD2l_inv : ∀ g : G, ∀ z₁ z₂ : F, D2l (π g y) (π g z₁) (π g z₂) = D2l y z₁ z₂) :
    ((∀ g : G, ∀ z : X, Φ (g • z) = π g (Φ z)) →
      HasFDerivAt Φ (Dx x) x → (∀ g : G, HasFDerivAt Φ (Dx (g • x)) (g • x)) →
      ∀ (g : G) (v : X), Dx (g • x) (g • v) = π g (Dx x v)) ∧
    ((∀ g : G, ∀ u : E, Dtheta (g • x) u = π g (Dtheta x u)) →
     (∀ g : G, ∀ v : X, Dx (g • x) (g • v) = π g (Dx x v)) →
     (∀ g : G, ∀ u : E, ∀ v : X, D2mix (g • x) u (g • v) = π g (D2mix x u v)) →
      ∀ (g : G) (u : E) (v : X),
        crossHessian (Dtheta (g • x)) (Dx (g • x)).toLinearMap (D2mix (g • x))
          (D2l (π g y)) (Dl (π g y)) u (g • v) =
        crossHessian (Dtheta x) (Dx x).toLinearMap (D2mix x) (D2l y) (Dl y) u v) := by
  refine ⟨?_, ?_⟩
  · intro heq hDx hDgx g v
    have hres := fderiv_equivariant_of_linear_equiv Φ x (Dx x) (Dx (g • x))
      (actX g) (π g) (fun z => by rw [hactX g z]; exact heq g z) hDx
      (by rw [hactX g x]; exact hDgx g) v
    simpa [hactX g v] using hres
  · intro hDt hDx hMix g u v
    unfold crossHessian crossHessianGN crossHessianMix
    change D2l (π g y) (Dtheta (g • x) u) (Dx (g • x) (g • v)) +
        Dl (π g y) (D2mix (g • x) u (g • v)) =
      D2l y (Dtheta x u) (Dx x v) + Dl y (D2mix x u v)
    rw [hDt g u, hDx g v, hMix g u v, hD2l_inv g, hDl_inv g]

/-- **Exact Group-Indexed Orbit-Quotient Invariance of Empirical Risk & Gradient Flow**:
For a finite group `G` acting via `g • x` and `π g y`, a `(G, π)`-equivariant model `Φ`, and a
`G`-covariant loss `ℓ`: per-sample loss factors through `Quotient (orbitSetoid ...)`, empirical
and orbit-averaged risks are identically invariant for all `g : G`, and parameter Fréchet
derivatives, Riesz gradients, SGD steps, and continuous gradient-flow dissipation coincide. -/
theorem group_orbit_quotient_risk_and_gradient_flow_invariance
    {n : ℕ} {G E X F : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (π : G → (F ≃L[ℝ] F)) (hπ_one : ∀ y : F, π 1 y = y)
    (hπ_mul : ∀ g h : G, ∀ y : F, π (g * h) y = π g (π h y))
    (ℓ : F → F → ℝ) (Φ : E → X → F)
    (hΦ_equiv : ∀ (θ : E) (g : G) (z : X), Φ θ (g • z) = π g (Φ θ z))
    (hℓ_inv : ∀ (g : G) (z y : F), ℓ (π g z) (π g y) = ℓ z y)
    (p : Fin n → ℝ) (x : Fin n → X) (y : Fin n → F) :
    let s := orbitSetoid G π hπ_one hπ_mul
    (∃ qLoss : E → Quotient s → ℝ,
      (∀ (θ : E) (z : X) (w : F), qLoss θ ⟦(z, w)⟧ = ℓ (Φ θ z) w) ∧
      (∀ (g : G) (z : X) (w : F),
        (⟦(g • z, π g w)⟧ : Quotient s) = (⟦(z, w)⟧ : Quotient s)) ∧
      (∀ θ : E, empRisk ℓ Φ p x y θ = ∑ i : Fin n, p i * qLoss θ ⟦(x i, y i)⟧)) ∧
    (∀ (θ : E) (g : G),
      empRisk ℓ Φ p (fun i => g • x i) (fun i => π g (y i)) θ = empRisk ℓ Φ p x y θ ∧
      orbitEmpRisk π ℓ Φ p x y θ = empRisk ℓ Φ p x y θ) ∧
    (∀ (gradR : E → E),
      (∀ θ : E, HasFDerivAt (empRisk ℓ Φ p x y) (innerSL ℝ (gradR θ)) θ) →
      (∀ (g : G) (θ : E),
        HasFDerivAt (empRisk ℓ Φ p (fun i => g • x i) (fun i => π g (y i)))
          (innerSL ℝ (gradR θ)) θ) ∧
      (∀ θ : E, HasFDerivAt (orbitEmpRisk π ℓ Φ p x y) (innerSL ℝ (gradR θ)) θ) ∧
      (∀ (g : G) (gradR_g : E → E) (η : ℝ) (θ : E),
        HasFDerivAt (empRisk ℓ Φ p (fun i => g • x i) (fun i => π g (y i)))
          (innerSL ℝ (gradR_g θ)) θ →
        gradR_g θ = gradR θ ∧ sgdStep gradR_g η θ = sgdStep gradR η θ) ∧
      (∀ (θ : ℝ → E), (∀ t : ℝ, HasDerivAt θ (-(gradR (θ t))) t) →
        ∀ (g : G) (t : ℝ),
          HasDerivAt (fun u => empRisk ℓ Φ p (fun i => g • x i) (fun i => π g (y i)) (θ u))
            (-‖gradR (θ t)‖ ^ 2) t ∧
          HasDerivAt (fun u => orbitEmpRisk π ℓ Φ p x y (θ u))
            (-‖gradR (θ t)‖ ^ 2) t)) := by
  intro s
  have hpt : ∀ (θ : E) (g : G) (z : X) (w : F), ℓ (Φ θ (g • z)) (π g w) = ℓ (Φ θ z) w :=
    fun θ g z w => by rw [hΦ_equiv θ g z, hℓ_inv g]
  have hemp_g : ∀ (g : G) (θ : E),
      empRisk ℓ Φ p (fun i => g • x i) (fun i => π g (y i)) θ = empRisk ℓ Φ p x y θ :=
    fun g θ => Finset.sum_congr rfl fun i _ => by rw [hpt θ g (x i) (y i)]
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨1⟩; exact Nat.cast_pos.mpr Fintype.card_pos
  have horb_eq : ∀ θ : E, orbitEmpRisk π ℓ Φ p x y θ = empRisk ℓ Φ p x y θ := fun θ => by
    unfold orbitEmpRisk
    simp_rw [hemp_g _ θ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
  refine ⟨?_, fun θ g => ⟨hemp_g g θ, horb_eq θ⟩, ?_⟩
  · let qLoss : E → Quotient s → ℝ := fun θ =>
      Quotient.lift (fun a : X × F => ℓ (Φ θ a.1) a.2) (by
        rintro ⟨z₁, w₁⟩ ⟨z₂, w₂⟩ ⟨g, hg1, hg2⟩; dsimp at hg1 hg2
        rw [← hg1, ← hg2, hpt θ g z₁ w₁])
    refine ⟨qLoss, fun _ _ _ => rfl, fun g z w =>
      Quotient.sound ⟨g⁻¹, inv_smul_smul g z, by rw [← hπ_mul, inv_mul_cancel, hπ_one]⟩,
      fun _ => rfl⟩
  · intro gradR hgrad
    have hfun_g : ∀ g : G,
        empRisk ℓ Φ p (fun i => g • x i) (fun i => π g (y i)) = empRisk ℓ Φ p x y :=
      fun g => funext (hemp_g g)
    have hfun_orb : orbitEmpRisk π ℓ Φ p x y = empRisk ℓ Φ p x y := funext horb_eq
    refine ⟨fun g θ => by rw [hfun_g g]; exact hgrad θ,
      fun θ => by rw [hfun_orb]; exact hgrad θ, ?_, ?_⟩
    · intro g gradR_g η θ hgrad_g
      rw [hfun_g g] at hgrad_g
      have huniq : innerSL ℝ (gradR_g θ) = innerSL ℝ (gradR θ) := hgrad_g.unique (hgrad θ)
      have hself : inner ℝ (gradR_g θ - gradR θ) (gradR_g θ - gradR θ) = 0 := by
        rw [inner_sub_left]
        have hv := congrArg (fun L => L (gradR_g θ - gradR θ)) huniq
        simp only [innerSL_apply_apply] at hv; linarith
      have heq_grad : gradR_g θ = gradR θ := sub_eq_zero.mp (inner_self_eq_zero.mp hself)
      exact ⟨heq_grad, by unfold sgdStep; rw [heq_grad]⟩
    · intro θ hflow g t
      have hdiss : HasDerivAt (fun u => empRisk ℓ Φ p x y (θ u)) (-‖gradR (θ t)‖ ^ 2) t := by
        have hcomp := (hgrad (θ t)).comp_hasDerivAt t (hflow t)
        have hval : (innerSL ℝ (gradR (θ t))) (-(gradR (θ t))) = -‖gradR (θ t)‖ ^ 2 := by
          rw [innerSL_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]
        rw [hval] at hcomp; exact hcomp
      exact ⟨by rw [hfun_g g]; exact hdiss, by rw [hfun_orb]; exact hdiss⟩

/-! ## Section 2: Depth-2 Convex-Hull Non-Separability vs. Depth-3 Compact-Support Spatial Gating -/

/-- Single-neuron rank-1 halfspace/ridge gate `g(x) = σ(w ⬝ᵥ x + c)`. -/
def singleRidgeGate {d : ℕ} (σ : ℝ → ℝ) (w : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) : ℝ := σ (w ⬝ᵥ x + c)
/-- Single-hidden-layer (`L = 1` / depth-2) convex-cone ridge network
`f(x) = b_out + ∑_k a_k σ_k(w_k ⬝ᵥ x + c_k)` (`a_k ≥ 0`). -/
def depthTwoConvexConeNet {d K : ℕ} (σ : Fin K → ℝ → ℝ) (b_out : ℝ)
    (a : Fin K → ℝ) (w : Fin K → Fin d → ℝ) (c : Fin K → ℝ) (x : Fin d → ℝ) : ℝ :=
  b_out + ∑ k : Fin K, a k * σ k (w k ⬝ᵥ x + c k)
/-- Two-hidden-layer (`L = 2` / depth-3) compositional spatial gate
`G(x) = σ(b - ∑_k σ(w_k ⬝ᵥ x + c_k))`. -/
def depthThreeSpatialGate {d K : ℕ} (σ : ℝ → ℝ) (b : ℝ)
    (w : Fin K → Fin d → ℝ) (c : Fin K → ℝ) (x : Fin d → ℝ) : ℝ :=
  σ (b - ∑ k : Fin K, σ (w k ⬝ᵥ x + c k))
/-- Exact `ℓ₁` distance `∑_j |x_j - y_j|` on `Fin d → ℝ`. -/
def l1Dist {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ j : Fin d, |x j - y j|
/-- Signed coordinate normals `{+e_j, -e_j}` (`2 * d` facets of the cross-polytope). -/
def crossPolytopeNormals (d : ℕ) (k : Fin (2 * d)) : Fin d → ℝ :=
  if h : k.val < d then Pi.single ⟨k.val, h⟩ (1 : ℝ) else Pi.single ⟨k.val - d, by omega⟩ (-1 : ℝ)
/-- Signed facet offsets centered at `x₀` matching `crossPolytopeNormals d`. -/
def crossPolytopeOffsets {d : ℕ} (x₀ : Fin d → ℝ) (k : Fin (2 * d)) : ℝ :=
  if h : k.val < d then -(x₀ ⟨k.val, h⟩) else x₀ ⟨k.val - d, by omega⟩
/-- The `2 * d` cross-polytope vertices `x₀ ± R e_j` of radius `R` centered at `x₀`. -/
def crossPolytopeVertices {d : ℕ} (x₀ : Fin d → ℝ) (R : ℝ) (k : Fin (2 * d)) : Fin d → ℝ :=
  if h : k.val < d then x₀ + R • Pi.single ⟨k.val, h⟩ (1 : ℝ)
  else x₀ - R • Pi.single ⟨k.val - d, by omega⟩ (1 : ℝ)

lemma relu_convexOn : ConvexOn ℝ Set.univ relu := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  unfold relu
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right x 0)) (mul_nonneg hb (le_max_right y 0)))
  have h1 : a * x ≤ a * max x 0 := mul_le_mul_of_nonneg_left (le_max_left x 0) ha
  have h2 : b * y ≤ b * max y 0 := mul_le_mul_of_nonneg_left (le_max_left y 0) hb
  linarith

lemma dotProduct_add_convex_comb {d m : ℕ} (w x₀ : Fin d → ℝ) (c : ℝ)
    (x : Fin m → (Fin d → ℝ)) (α : Fin m → ℝ)
    (hα_sum : ∑ i : Fin m, α i = 1) (hx₀ : x₀ = ∑ i : Fin m, α i • x i) :
    w ⬝ᵥ x₀ + c = ∑ i : Fin m, α i * (w ⬝ᵥ x i + c) := by
  have hdot : w ⬝ᵥ x₀ = ∑ i : Fin m, α i * (w ⬝ᵥ x i) := by
    rw [hx₀]; unfold dotProduct
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  calc w ⬝ᵥ x₀ + c
      = (∑ i : Fin m, α i * (w ⬝ᵥ x i)) + ∑ i : Fin m, α i * c := by
        rw [hdot, ← Finset.sum_mul, hα_sum, one_mul]
    _ = ∑ i : Fin m, α i * (w ⬝ᵥ x i + c) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

lemma exists_ge_of_convex_comb_le {m : ℕ}
    (α f : Fin m → ℝ) (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i : Fin m, α i = 1)
    (y : ℝ) (hy : y ≤ ∑ i : Fin m, α i * f i) : ∃ i : Fin m, y ≤ f i := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 => by subst hm0; simp at hα_sum
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ f ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine ⟨i_max, le_trans hy ?_⟩
  calc ∑ i : Fin m, α i * f i
      ≤ ∑ i : Fin m, α i * f i_max :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmax i (Finset.mem_univ i)) (hα_nn i)
    _ = f i_max := by rw [← Finset.sum_mul, hα_sum, one_mul]

lemma fin2d_sum_split {d : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (2 * d) → M) :
    ∑ k : Fin (2 * d), f k =
      (∑ j : Fin d, f ⟨j.val, by omega⟩) + ∑ j : Fin d, f ⟨j.val + d, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * d) => k.val < d)]
  congr 1
  · refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun _ _ => rfl)
  · refine Finset.sum_bij (fun k hk => ⟨k.val - d, by have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        have hv : a.val - d = b.val - d := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨j.val + d, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩)
      (fun k hk => by
        have hge : ¬ k.val < d := (Finset.mem_filter.mp hk).2
        congr 1; exact Fin.ext (by dsimp; omega))

/-- **Depth-2 Single Monotone Rank-1 Gate Convex-Hull Obstruction**:
No monotone rank-1 ridge gate `σ(w ⬝ᵥ x + c)` can separate an interior convex combination
`x₀ = ∑ α_i • x_i` (`α_i ≥ 0`, `∑ α_i = 1`) strictly above all vertices `{x_i}`. -/
theorem depthTwo_single_monotone_gate_convex_hull_obstruction
    {d m : ℕ} (x₀ : Fin d → ℝ) (x : Fin m → (Fin d → ℝ)) (α : Fin m → ℝ)
    (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i : Fin m, α i = 1) (hx₀ : x₀ = ∑ i : Fin m, α i • x i)
    (σ : ℝ → ℝ) (hσ_mono : Monotone σ) (w : Fin d → ℝ) (c : ℝ) :
    (∃ i : Fin m, singleRidgeGate σ w c x₀ ≤ singleRidgeGate σ w c (x i)) ∧
    ¬ (∀ i : Fin m, singleRidgeGate σ w c (x i) < singleRidgeGate σ w c x₀) ∧
    ((∀ i : Fin m, singleRidgeGate σ w c (x i) ≤ 0) → singleRidgeGate σ w c x₀ ≤ 0) := by
  obtain ⟨i, hi⟩ := exists_ge_of_convex_comb_le α (fun i => w ⬝ᵥ x i + c)
    hα_nn hα_sum (w ⬝ᵥ x₀ + c) (dotProduct_add_convex_comb w x₀ c x α hα_sum hx₀).le
  have hgate : singleRidgeGate σ w c x₀ ≤ singleRidgeGate σ w c (x i) := hσ_mono hi
  exact ⟨⟨i, hgate⟩, fun hlt => not_lt_of_ge hgate (hlt i), fun hle => le_trans hgate (hle i)⟩

/-- **Depth-2 Arbitrary-Width Convex-Cone Jensen Obstruction**:
Any single-hidden-layer (`L = 1` / depth-2) convex-cone network `b_out + ∑ a_k σ_k(w_k ⬝ᵥ x + c_k)`
(`a_k ≥ 0`, `σ_k` convex) obeys `f x₀ ≤ ∑ α_i f (x i)` and cannot separate `x₀` above `{x_i}`. -/
theorem depthTwo_convex_cone_jensen_obstruction
    {d m K : ℕ} (x₀ : Fin d → ℝ) (x : Fin m → (Fin d → ℝ)) (α : Fin m → ℝ)
    (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i : Fin m, α i = 1) (hx₀ : x₀ = ∑ i : Fin m, α i • x i)
    (σ : Fin K → ℝ → ℝ) (hσ_conv : ∀ k : Fin K, ConvexOn ℝ Set.univ (σ k))
    (b_out : ℝ) (a : Fin K → ℝ) (ha_nn : ∀ k : Fin K, 0 ≤ a k)
    (w : Fin K → Fin d → ℝ) (c : Fin K → ℝ) :
    let f := depthTwoConvexConeNet σ b_out a w c
    f x₀ ≤ ∑ i : Fin m, α i * f (x i) ∧
    (∃ i : Fin m, f x₀ ≤ f (x i)) ∧
    ¬ (∀ i : Fin m, f (x i) < f x₀) ∧
    ((∀ i : Fin m, f (x i) ≤ 0) → f x₀ ≤ 0) := by
  intro f
  have hjensen : f x₀ ≤ ∑ i : Fin m, α i * f (x i) := by
    have hunit : ∀ k : Fin K,
        σ k (w k ⬝ᵥ x₀ + c k) ≤ ∑ i : Fin m, α i * σ k (w k ⬝ᵥ x i + c k) := fun k => by
      rw [dotProduct_add_convex_comb (w k) x₀ (c k) x α hα_sum hx₀]
      simpa [smul_eq_mul] using (hσ_conv k).map_sum_le
        (fun i _ => hα_nn i) hα_sum (fun i _ => Set.mem_univ _)
    have hsum : ∑ k : Fin K, a k * σ k (w k ⬝ᵥ x₀ + c k) ≤
        ∑ i : Fin m, α i * ∑ k : Fin K, a k * σ k (w k ⬝ᵥ x i + c k) := by
      calc ∑ k : Fin K, a k * σ k (w k ⬝ᵥ x₀ + c k)
          ≤ ∑ k : Fin K, a k * ∑ i : Fin m, α i * σ k (w k ⬝ᵥ x i + c k) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hunit k) (ha_nn k)
        _ = ∑ k : Fin K, ∑ i : Fin m, α i * (a k * σ k (w k ⬝ᵥ x i + c k)) :=
            Finset.sum_congr rfl fun k _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin m, ∑ k : Fin K, α i * (a k * σ k (w k ⬝ᵥ x i + c k)) := Finset.sum_comm
        _ = ∑ i : Fin m, α i * ∑ k : Fin K, a k * σ k (w k ⬝ᵥ x i + c k) :=
            Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    have hb : b_out = ∑ i : Fin m, α i * b_out := by rw [← Finset.sum_mul, hα_sum, one_mul]
    have hrhs : ∑ i : Fin m, α i * f (x i) =
        b_out + ∑ i : Fin m, α i * ∑ k : Fin K, a k * σ k (w k ⬝ᵥ x i + c k) := by
      dsimp [f, depthTwoConvexConeNet]; simp_rw [mul_add, Finset.sum_add_distrib, ← hb]
    calc f x₀ = b_out + ∑ k : Fin K, a k * σ k (w k ⬝ᵥ x₀ + c k) := rfl
      _ ≤ b_out + ∑ i : Fin m, α i * ∑ k : Fin K, a k * σ k (w k ⬝ᵥ x i + c k) := by linarith
      _ = ∑ i : Fin m, α i * f (x i) := hrhs.symm
  obtain ⟨i, hi⟩ := exists_ge_of_convex_comb_le α (fun i => f (x i)) hα_nn hα_sum (f x₀) hjensen
  exact ⟨hjensen, ⟨i, hi⟩, fun hlt => not_lt_of_ge hi (hlt i), fun hle => le_trans hi (hle i)⟩

lemma single_dotProduct {d : ℕ} (j : Fin d) (a : ℝ) (x : Fin d → ℝ) :
    Pi.single j a ⬝ᵥ x = a * x j := by
  unfold dotProduct
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Exact reduction of the `2 * d`-facet depth-3 ReLU spatial gate to `relu (r - l1Dist x x₀)`. -/
lemma depthThree_spatial_gate_eq_relu_l1 {d : ℕ} (x₀ x : Fin d → ℝ) (r : ℝ) :
    depthThreeSpatialGate relu r (crossPolytopeNormals d) (crossPolytopeOffsets x₀) x =
      relu (r - l1Dist x x₀) := by
  unfold depthThreeSpatialGate l1Dist
  congr 1; congr 1
  rw [fin2d_sum_split, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : crossPolytopeNormals d ⟨j.val, by omega⟩ ⬝ᵥ x +
      crossPolytopeOffsets x₀ ⟨j.val, by omega⟩ = x j - x₀ j := by
    simp only [crossPolytopeNormals, crossPolytopeOffsets, j.isLt, ↓reduceDIte,
      single_dotProduct, one_mul, sub_eq_add_neg]
  have h2 : crossPolytopeNormals d ⟨j.val + d, by omega⟩ ⬝ᵥ x +
      crossPolytopeOffsets x₀ ⟨j.val + d, by omega⟩ = x₀ j - x j := by
    have hge : ¬ (j.val + d < d) := by omega
    have hsub : (⟨j.val + d - d, by omega⟩ : Fin d) = j := Fin.ext (by simp)
    simp only [crossPolytopeNormals, crossPolytopeOffsets, hge, ↓reduceDIte, hsub,
      single_dotProduct, neg_one_mul]
    ring
  rw [h1, h2]; unfold relu
  rcases le_total (x₀ j) (x j) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero,
      abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_add,
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub]

/-- **Depth-2 Obstruction vs. Depth-3 Compact-Support Spatial Gating Separation Theorem**:
For any exterior vertices `{x_i}` (`∀ i, x i ≠ x₀`) containing `x₀` in their convex hull:
depth-2 monotone gates and arbitrary-width depth-2 convex-cone ReLU networks fail to separate `x₀`
from `{x_i}`, whereas the explicit depth-3 spatial gate `relu(r - ∑_k relu(w_k ⬝ᵥ x + c_k))`
constructs an exact compactly supported bump strictly positive at `x₀` and identically `0` on
all `{x_i}` and outside the `ℓ₁`-ball of radius `r`. -/
theorem depthThree_compact_support_separation_theorem
    {d m : ℕ} (x₀ : Fin d → ℝ) (x : Fin m → (Fin d → ℝ)) (α : Fin m → ℝ)
    (hα_nn : ∀ i, 0 ≤ α i) (hα_sum : ∑ i : Fin m, α i = 1) (hx₀ : x₀ = ∑ i : Fin m, α i • x i)
    (hsep : ∀ i : Fin m, x i ≠ x₀) :
    (∀ (σ : ℝ → ℝ), Monotone σ → ∀ (w : Fin d → ℝ) (c : ℝ),
      ¬ (∀ i : Fin m, singleRidgeGate σ w c (x i) < singleRidgeGate σ w c x₀)) ∧
    (∀ (K : ℕ) (b_out : ℝ) (a : Fin K → ℝ), (∀ k, 0 ≤ a k) →
      ∀ (w : Fin K → Fin d → ℝ) (c : Fin K → ℝ),
      ¬ (∀ i : Fin m,
        depthTwoConvexConeNet (fun _ => relu) b_out a w c (x i) <
          depthTwoConvexConeNet (fun _ => relu) b_out a w c x₀)) ∧
    (∃ r : ℝ, 0 < r ∧
      let G := depthThreeSpatialGate relu r (crossPolytopeNormals d) (crossPolytopeOffsets x₀)
      G x₀ = r ∧ 0 < G x₀ ∧ (∀ i : Fin m, G (x i) = 0) ∧
      (∀ y : Fin d → ℝ, 0 ≤ G y) ∧
      (∀ y : Fin d → ℝ, r ≤ l1Dist y x₀ → G y = 0) ∧
      (∀ y : Fin d → ℝ, 0 < G y ↔ l1Dist y x₀ < r)) := by
  refine ⟨fun σ hσ w c =>
      (depthTwo_single_monotone_gate_convex_hull_obstruction x₀ x α hα_nn hα_sum hx₀ σ hσ w c).2.1,
    fun K b_out a ha w c =>
      (depthTwo_convex_cone_jensen_obstruction x₀ x α hα_nn hα_sum hx₀
        (fun _ => relu) (fun _ => relu_convexOn) b_out a ha w c).2.2.1, ?_⟩
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 => by subst hm0; simp at hα_sum
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let r : ℝ := Finset.univ.inf' hne (fun i : Fin m => l1Dist (x i) x₀)
  have hpos_i : ∀ i : Fin m, 0 < l1Dist (x i) x₀ := fun i => by
    have hdiff : ∃ j : Fin d, x i j ≠ x₀ j := by
      by_contra hall
      exact hsep i (funext fun j => by by_contra hne_j; exact hall ⟨j, hne_j⟩)
    obtain ⟨j₀, hj₀⟩ := hdiff
    have hj_pos : 0 < |x i j₀ - x₀ j₀| := abs_pos.mpr (sub_ne_zero.mpr hj₀)
    have hle : |x i j₀ - x₀ j₀| ≤ l1Dist (x i) x₀ :=
      Finset.single_le_sum (f := fun j => |x i j - x₀ j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j₀)
    linarith
  have hr_pos : 0 < r := (Finset.lt_inf'_iff hne).mpr fun i _ => hpos_i i
  refine ⟨r, hr_pos, ?_⟩; dsimp only
  have hG : ∀ y, depthThreeSpatialGate relu r (crossPolytopeNormals d) (crossPolytopeOffsets x₀) y =
      relu (r - l1Dist y x₀) := fun y => depthThree_spatial_gate_eq_relu_l1 x₀ y r
  have hl1_0 : l1Dist x₀ x₀ = 0 := by unfold l1Dist; simp
  refine ⟨by rw [hG x₀, hl1_0, sub_zero]; exact max_eq_left hr_pos.le,
    by rw [hG x₀, hl1_0, sub_zero, show relu r = r from max_eq_left hr_pos.le]; exact hr_pos,
    fun i => by rw [hG (x i)]; exact max_eq_right (sub_nonpos.mpr (Finset.inf'_le _ (Finset.mem_univ i))),
    fun y => by rw [hG y]; exact le_max_right _ 0,
    fun y hy => by rw [hG y]; exact max_eq_right (sub_nonpos.mpr hy), fun y => ?_⟩
  rw [hG y]; unfold relu
  exact ⟨fun hpos => by
      by_contra hnot
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hnot))] at hpos
      exact lt_irrefl 0 hpos,
    fun hlt => by rw [max_eq_left (sub_nonneg.mpr hlt.le)]; linarith⟩

/-- **Concrete Cross-Polytope Witness (`d ≥ 1`, any center `x₀`, any radius `R > 0`)**:
The `2 * d` vertices `x₀ ± R e_j` contain `x₀` as their uniform barycenter, sit at `ℓ₁`-distance
`R` from `x₀`, and are separated by the `2 * d`-unit depth-3 spatial gate with bump `R` at `x₀`
and exact `0` on every vertex and outside the `ℓ₁`-ball of radius `R`. -/
theorem crossPolytope_convex_hull_witness {d : ℕ} (hd : 0 < d) (x₀ : Fin d → ℝ) {R : ℝ} (hR : 0 < R) :
    let v := crossPolytopeVertices x₀ R
    let α : Fin (2 * d) → ℝ := fun _ => 1 / ((2 * d : ℕ) : ℝ)
    let G := depthThreeSpatialGate relu R (crossPolytopeNormals d) (crossPolytopeOffsets x₀)
    (∀ k, 0 ≤ α k) ∧ (∑ k : Fin (2 * d), α k = 1) ∧
    x₀ = ∑ k : Fin (2 * d), α k • v k ∧
    (∀ k : Fin (2 * d), l1Dist (v k) x₀ = R ∧ v k ≠ x₀) ∧
    (G x₀ = R ∧ 0 < G x₀ ∧ (∀ k : Fin (2 * d), G (v k) = 0) ∧
      (∀ y : Fin d → ℝ, R ≤ l1Dist y x₀ → G y = 0)) := by
  intro v α G
  have h2d_pos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_sum : ∑ k : Fin (2 * d), α k = 1 := by
    dsimp [α]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [h2d_pos.ne']
  have hsum_v : ∑ k : Fin (2 * d), v k = ((2 * d : ℕ) : ℝ) • x₀ := by
    rw [fin2d_sum_split, ← Finset.sum_add_distrib]
    ext j
    have hpair : ∀ i : Fin d,
        v ⟨i.val, by omega⟩ j + v ⟨i.val + d, by omega⟩ j = 2 * x₀ j := fun i => by
      have hge : ¬ (i.val + d < d) := by omega
      have hsub : (⟨i.val + d - d, by omega⟩ : Fin d) = i := Fin.ext (by simp)
      simp only [v, crossPolytopeVertices, i.isLt, hge, ↓reduceDIte, hsub,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [Finset.sum_apply, Pi.add_apply, hpair, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have hx₀_eq : x₀ = ∑ k : Fin (2 * d), α k • v k := by
    dsimp [α]; rw [← Finset.smul_sum, hsum_v, smul_smul, one_div_mul_cancel h2d_pos.ne', one_smul]
  have hdist_v : ∀ k : Fin (2 * d), l1Dist (v k) x₀ = R ∧ v k ≠ x₀ := fun k => by
    have hl1 : l1Dist (v k) x₀ = R := by
      unfold l1Dist
      by_cases hlt : k.val < d
      · let j₀ : Fin d := ⟨k.val, hlt⟩
        have hterm : ∀ j : Fin d, |v k j - x₀ j| = if j = j₀ then R else 0 := fun j => by
          simp only [v, crossPolytopeVertices, hlt, ↓reduceDIte, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, add_sub_cancel_left]
          by_cases hj : j = j₀
          · subst hj; simp [j₀, abs_of_pos hR]
          · have h0 : (Pi.single j₀ (1 : ℝ) : Fin d → ℝ) j = 0 := by simp [hj]
            rw [show (Pi.single ⟨k.val, hlt⟩ (1 : ℝ) : Fin d → ℝ) j = 0 from h0, mul_zero, abs_zero]
            simp [hj]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · let j₀ : Fin d := ⟨k.val - d, by omega⟩
        have hterm : ∀ j : Fin d, |v k j - x₀ j| = if j = j₀ then R else 0 := fun j => by
          simp only [v, crossPolytopeVertices, hlt, ↓reduceDIte, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, sub_sub_cancel_left, abs_neg]
          by_cases hj : j = j₀
          · subst hj; simp [j₀, abs_of_pos hR]
          · have h0 : (Pi.single j₀ (1 : ℝ) : Fin d → ℝ) j = 0 := by simp [hj]
            rw [show (Pi.single ⟨k.val - d, by omega⟩ (1 : ℝ) : Fin d → ℝ) j = 0 from h0, mul_zero, abs_zero]
            simp [hj]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact ⟨hl1, fun heq => by
      rw [heq] at hl1; have h0 : l1Dist x₀ x₀ = 0 := by unfold l1Dist; simp
      linarith⟩
  have hG_eq : ∀ y, G y = relu (R - l1Dist y x₀) := fun y => depthThree_spatial_gate_eq_relu_l1 x₀ y R
  have hl1_0 : l1Dist x₀ x₀ = 0 := by unfold l1Dist; simp
  exact ⟨fun _ => by dsimp [α]; positivity, hα_sum, hx₀_eq, hdist_v,
    by rw [hG_eq x₀, hl1_0, sub_zero]; exact max_eq_left hR.le,
    by rw [hG_eq x₀, hl1_0, sub_zero, show relu R = R from max_eq_left hR.le]; exact hR,
    fun k => by rw [hG_eq (v k), (hdist_v k).1, sub_self]; unfold relu; simp,
    fun y hy => by rw [hG_eq y]; exact max_eq_right (sub_nonpos.mpr hy)⟩

end
end
end Paper.Chapters.Ch14_CrossHessianSpectralDepth.SpatialGatingConvexObstruction
