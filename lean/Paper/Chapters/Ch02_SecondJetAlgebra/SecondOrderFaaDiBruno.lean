module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.JetGeometry.DiscreteDifferences
public import Paper.Library.JetGeometry.Jet2Monoid
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch02_SecondJetAlgebra.SecondOrderFaaDiBruno — Discrete Faà di Bruno & Depth-`L` Collapse

Proves Theorems 2.1–2.2 of Chapter 2:
- `discrete_second_order_faa_di_bruno` (and `discrete_faa_di_bruno_of_delta2_inner_eq_zero`);
- `jet2_associativity_and_depth_L_collapse`;
- `invJet2`, `compJet2_invJet2_left`, `compJet2_invJet2_right`, and
  `jet2_group_nonabelian_witness` (the invertible 2-jet group `G²(V)`).
-/

namespace Paper.Chapters.Ch02_SecondJetAlgebra.SecondOrderFaaDiBruno

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.JetGeometry.DiscreteDifferences
open Paper.Library.JetGeometry.Jet2Monoid
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Discrete Second-Order Faà di Bruno Identity (Theorem 2.1) -/

/-- **Theorem 2.1 (Exact Discrete Second-Order Faà di Bruno Identity)**:
For arbitrary maps `g : U → V`, `f : V → W` (with zero smoothness assumptions) and any linear
secant map `S : V →ₗ[ℝ] W` satisfying `S (g(x+u+v) - ỹ₁₁) = f(g(x+u+v)) - f(ỹ₁₁)`:
`δ²_{u,v}(f ∘ g)(x) = δ²_{δ_u g(x), δ_v g(x)} f(g(x)) + S(δ²_{u,v} g(x))`. -/
theorem discrete_second_order_faa_di_bruno
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W]
    (g : U → V) (f : V → W) (u v x : U) (S : V →ₗ[ℝ] W)
    (hS : S (g (x + u + v) - y11_tilde g u v x) =
      f (g (x + u + v)) - f (y11_tilde g u v x)) :
    delta2 (f ∘ g) u v x =
      delta2 f (delta1 g u x) (delta1 g v x) (g x) + S (delta2 g u v x) := by
  rw [← sub_y11_tilde_eq_delta2 g u v x, hS]
  unfold delta2 y11_tilde delta1
  simp only [Function.comp_apply]
  have h1 : g x + (g (x + u) - g x) = g (x + u) := by abel
  have h2 : g x + (g (x + v) - g x) = g (x + v) := by abel
  rw [h1, h2]
  abel

/-- When `g` is locally affine along `(u, v)` (`δ²_{u,v} g(x) = 0`), the discrete connection
term `S (δ²_{u,v} g(x))` vanishes identically and only the pullback `δ² f` remains. -/
lemma discrete_faa_di_bruno_of_delta2_inner_eq_zero
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W]
    (g : U → V) (f : V → W) (u v x : U) (S : V →ₗ[ℝ] W)
    (hS : S (g (x + u + v) - y11_tilde g u v x) =
      f (g (x + u + v)) - f (y11_tilde g u v x))
    (hg : delta2 g u v x = 0) :
    delta2 (f ∘ g) u v x = delta2 f (delta1 g u x) (delta1 g v x) (g x) := by
  rw [discrete_second_order_faa_di_bruno g f u v x S hS, hg, map_zero, add_zero]

/-! ## Section 2: 2-Jet Composition Monoid & Depth-`L` Channel Collapse (Theorem 2.2) -/

/-- **Theorem 2.2 (2-Jet Associativity, Depth-`L` Channel Collapse, and Isolation)**:
1. `compJet2` is strictly associative with two-sided identity `idJet2 V`.
2. For any depth-`L` chain, `(chainJet2 layers L).J = linSeg layers 0 L` and
   `(chainJet2 layers L).Q u v` collapses to the exact `L`-term sum of layerwise channels.
3. Orthogonal channel isolation:
   - if `u ∈ ker P_{l₀, 0}`, all channels `l ≥ l₀` vanish;
   - if `im Q_m ⊆ ker P_{L, m+1}` for all `m < l₀`, all channels `m < l₀` vanish;
   - if a single layer `l₀ < L` is active (`Q_m = 0` for `m ≠ l₀`), only channel `l₀` survives. -/
theorem jet2_associativity_and_depth_L_collapse
    {V : Type*} [AddCommGroup V] [Module ℝ V] :
    (∀ c b a : Jet2 V V, compJet2 c (compJet2 b a) = compJet2 (compJet2 c b) a) ∧
    (∀ a : Jet2 V V, compJet2 (idJet2 V) a = a ∧ compJet2 a (idJet2 V) = a) ∧
    (∀ (layers : ℕ → Jet2 V V) (L : ℕ) (u v : V),
      (chainJet2 layers L).J = linSeg layers 0 L ∧
      (chainJet2 layers L).Q u v =
        ∑ l ∈ Finset.range L,
          linSeg layers (l + 1) (L - (l + 1))
            ((layers l).Q (linSeg layers 0 l u) (linSeg layers 0 l v))) ∧
    (∀ (layers : ℕ → Jet2 V V) (L l₀ : ℕ) (u v : V),
      u ∈ LinearMap.ker (linSeg layers 0 l₀) →
      (chainJet2 layers L).Q u v =
        ∑ l ∈ Finset.range (min L l₀),
          linSeg layers (l + 1) (L - (l + 1))
            ((layers l).Q (linSeg layers 0 l u) (linSeg layers 0 l v))) ∧
    (∀ (layers : ℕ → Jet2 V V) (L l₀ : ℕ) (u v : V),
      (∀ m < l₀, ∀ a b : V,
        (layers m).Q a b ∈ LinearMap.ker (linSeg layers (m + 1) (L - (m + 1)))) →
      (chainJet2 layers L).Q u v =
        ∑ l ∈ (Finset.range L).filter (fun l => l₀ ≤ l),
          linSeg layers (l + 1) (L - (l + 1))
            ((layers l).Q (linSeg layers 0 l u) (linSeg layers 0 l v))) ∧
    (∀ (layers : ℕ → Jet2 V V) (L l₀ : ℕ) (u v : V),
      l₀ < L → (∀ m ∈ Finset.range L, m ≠ l₀ → (layers m).Q = 0) →
      (chainJet2 layers L).Q u v =
        linSeg layers (l₀ + 1) (L - (l₀ + 1))
          ((layers l₀).Q (linSeg layers 0 l₀ u) (linSeg layers 0 l₀ v))) := by
  refine ⟨compJet2_assoc, fun a => ⟨compJet2_id_left a, compJet2_id_right a⟩, ?_, ?_, ?_, ?_⟩
  · intro layers L u v
    exact ⟨chainJet2_J layers L, chainJet2_Q layers L u v⟩
  · intro layers L l₀ u v hker
    rw [chainJet2_Q]
    symm
    refine Finset.sum_subset (Finset.range_mono (min_le_left L l₀)) ?_
    intro l hl hnot
    have hl_lt : l < L := Finset.mem_range.mp hl
    have hge : l₀ ≤ l := by
      have : ¬ l < min L l₀ := fun hlt => hnot (Finset.mem_range.mpr hlt)
      omega
    rw [linSeg_eq_zero_of_le layers hge hker, map_zero, LinearMap.zero_apply, map_zero]
  · intro layers L l₀ u v hker
    rw [chainJet2_Q]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro m hm hnot
    have hm_lt : m < l₀ := by
      by_contra hge
      exact hnot (Finset.mem_filter.mpr ⟨hm, Nat.le_of_not_lt hge⟩)
    exact LinearMap.mem_ker.mp (hker m hm_lt _ _)
  · intro layers L l₀ u v hl₀ hzero
    rw [chainJet2_Q]
    refine Finset.sum_eq_single l₀ ?_ ?_
    · intro m hm hne
      rw [hzero m hm hne]
      simp
    · intro hnot
      exact absurd (Finset.mem_range.mpr hl₀) hnot

/-- **Corollary to Theorem 2.2(3) (Simultaneous Upper-Kernel & Lower-Image Layer-`ℓ` Isolation)**:
If `u ∈ ker P_{l₀ + 1, 0}` (killing all channels `m > l₀`) and `im Q_m ⊆ ker P_{L, m + 1}` for
every `m < l₀` (killing all channels `m < l₀`), then the depth-`L` second-jet channel sum
isolates exclusively the single layer `l₀ < L`. -/
theorem jet2_layer_isolation_corollary
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (layers : ℕ → Jet2 V V) (L l₀ : ℕ) (u v : V) (hl₀ : l₀ < L)
    (hupper : u ∈ LinearMap.ker (linSeg layers 0 (l₀ + 1)))
    (hlower : ∀ m < l₀, ∀ a b : V,
      (layers m).Q a b ∈ LinearMap.ker (linSeg layers (m + 1) (L - (m + 1)))) :
    (chainJet2 layers L).Q u v =
      linSeg layers (l₀ + 1) (L - (l₀ + 1))
        ((layers l₀).Q (linSeg layers 0 l₀ u) (linSeg layers 0 l₀ v)) := by
  rw [chainJet2_Q]
  refine Finset.sum_eq_single l₀ ?_ ?_
  · intro m hm hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact LinearMap.mem_ker.mp (hlower m hlt _ _)
    · have hge : l₀ + 1 ≤ m := Nat.succ_le_of_lt hgt
      rw [linSeg_eq_zero_of_le layers hge hupper, map_zero, LinearMap.zero_apply, map_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hl₀) hnot

/-- Concrete non-zero witness for `jet2_layer_isolation_corollary`: on `V = ℝ` with depth `L = 3`,
isolated layer `l₀ = 1`, `u = v = 1`, `J₀ = id`, `J₁ = 0`, `J₂ = id`, `Q₁ = mul`, and `Q_m = 0`
for `m ≠ 1`, all isolation hypotheses hold while `(chainJet2 layers 3).Q 1 1 = 1 ≠ 0`
(with active upper linear transport `linSeg layers 2 1 = id`). -/
theorem jet2_layer_isolation_nonzero_witness :
    ∃ (layers : ℕ → Jet2 ℝ ℝ) (L l₀ : ℕ) (u v : ℝ),
      l₀ < L ∧
      u ∈ LinearMap.ker (linSeg layers 0 (l₀ + 1)) ∧
      (∀ m < l₀, ∀ a b : ℝ,
        (layers m).Q a b ∈ LinearMap.ker (linSeg layers (m + 1) (L - (m + 1)))) ∧
      (chainJet2 layers L).Q u v ≠ 0 := by
  let layers : ℕ → Jet2 ℝ ℝ
    | 0 => ⟨LinearMap.id, 0⟩
    | 1 => ⟨0, LinearMap.mul ℝ ℝ⟩
    | _ => ⟨LinearMap.id, 0⟩
  have hl₀ : (1 : ℕ) < 3 := by omega
  have hupper : (1 : ℝ) ∈ LinearMap.ker (linSeg layers 0 (1 + 1)) := by
    rw [LinearMap.mem_ker]
    simp [linSeg, layers]
  have hlower : ∀ m < 1, ∀ a b : ℝ,
      (layers m).Q a b ∈ LinearMap.ker (linSeg layers (m + 1) (3 - (m + 1))) := by
    intro m hm a b
    have hm0 : m = 0 := by omega
    subst hm0
    simp [layers]
  refine ⟨layers, 3, 1, 1, 1, hl₀, hupper, hlower, ?_⟩
  rw [jet2_layer_isolation_corollary layers 3 1 1 1 hl₀ hupper hlower]
  simp [linSeg, layers]

/-- Two-sided group inverse of an invertible 2-jet `⟨A.toLinearMap, B⟩` in `G²(V)`:
`(A, B)⁻¹ = (A⁻¹, (u, v) ↦ -A⁻¹ (B (A⁻¹ u) (A⁻¹ v)))`. -/
def invJet2 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V ≃ₗ[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] V) : Jet2 V V where
  J := A.symm.toLinearMap
  Q := LinearMap.mk₂ ℝ (fun u v => -A.symm (B (A.symm u) (A.symm v)))
    (fun u₁ u₂ v => by simp only [map_add, LinearMap.add_apply]; abel)
    (fun c u v => by simp only [map_smul, LinearMap.smul_apply, smul_neg])
    (fun u v₁ v₂ => by simp only [map_add]; abel)
    (fun c u v => by simp only [map_smul, smul_neg])

@[simp] lemma invJet2_J {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V ≃ₗ[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] V) :
    (invJet2 A B).J = A.symm.toLinearMap := rfl

@[simp] lemma invJet2_Q {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V ≃ₗ[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (u v : V) :
    (invJet2 A B).Q u v = -A.symm (B (A.symm u) (A.symm v)) := rfl

/-- **Theorem 2.2(1) (Left Inverse in `G²(V)`)**:
`compJet2 (invJet2 A B) ⟨A.toLinearMap, B⟩ = idJet2 V`. -/
theorem compJet2_invJet2_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V ≃ₗ[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] V) :
    compJet2 (invJet2 A B) ⟨A.toLinearMap, B⟩ = idJet2 V := by
  apply jet2_ext
  · ext u
    exact A.symm_apply_apply u
  · ext u v
    change -A.symm (B (A.symm (A u)) (A.symm (A v))) + A.symm (B u v) = 0
    rw [A.symm_apply_apply, A.symm_apply_apply, neg_add_cancel]

/-- **Theorem 2.2(1) (Right Inverse in `G²(V)`)**:
`compJet2 ⟨A.toLinearMap, B⟩ (invJet2 A B) = idJet2 V`. -/
theorem compJet2_invJet2_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V ≃ₗ[ℝ] V) (B : V →ₗ[ℝ] V →ₗ[ℝ] V) :
    compJet2 ⟨A.toLinearMap, B⟩ (invJet2 A B) = idJet2 V := by
  apply jet2_ext
  · ext u
    exact A.apply_symm_apply u
  · ext u v
    change B (A.symm u) (A.symm v) + A (-A.symm (B (A.symm u) (A.symm v))) = 0
    rw [map_neg, A.apply_symm_apply, add_neg_cancel]

/-- Concrete 1D non-abelianness witness for the invertible 2-jet group `G²(ℝ)`:
`g₁ = (2·id, 0)` and `g₂ = (id, mul)` both have invertible first jets yet
`compJet2 g₁ g₂ ≠ compJet2 g₂ g₁` (their `Q`-slots evaluate to `2` vs `4` at `(1, 1)`). -/
theorem jet2_group_nonabelian_witness :
    ∃ (A₁ A₂ : ℝ ≃ₗ[ℝ] ℝ) (B₁ B₂ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ),
      compJet2 ⟨A₁.toLinearMap, B₁⟩ ⟨A₂.toLinearMap, B₂⟩ ≠
        compJet2 ⟨A₂.toLinearMap, B₂⟩ ⟨A₁.toLinearMap, B₁⟩ := by
  let A₁ : ℝ ≃ₗ[ℝ] ℝ :=
    { toFun := fun x => 2 * x
      invFun := fun x => x / 2
      map_add' := fun x y => by ring
      map_smul' := fun c x => by simp only [RingHom.id_apply, smul_eq_mul]; ring
      left_inv := fun x => by ring
      right_inv := fun x => by ring }
  refine ⟨A₁, LinearEquiv.refl ℝ ℝ, 0, LinearMap.mul ℝ ℝ, ?_⟩
  intro heq
  have hQ := congrArg (fun g : Jet2 ℝ ℝ => g.Q 1 1) heq
  change (0 : ℝ) + 2 * (1 * 1) = (2 * 1) * (2 * 1) + 0 at hQ
  norm_num at hQ

end
end
end Paper.Chapters.Ch02_SecondJetAlgebra.SecondOrderFaaDiBruno
