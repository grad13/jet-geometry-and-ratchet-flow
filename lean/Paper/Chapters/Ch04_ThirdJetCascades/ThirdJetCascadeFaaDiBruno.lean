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
public import Paper.Library.JetGeometry.Jet3Monoid
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch04_ThirdJetCascades.ThirdJetCascadeFaaDiBruno — Third-Jet Cascades & Discrete 3rd-Order Faà di Bruno

Proves Theorems 3.3, 3.3b, 3.4, and 3.4b of Chapter 4:
- `third_jet_associativity_cascade_and_selection`;
- `depth_L_third_jet_cascade_decomposition`;
- `discrete_third_order_faa_di_bruno_and_selection`;
- `unconditional_discrete_third_order_faa_di_bruno_and_selection`.
-/

namespace Paper.Chapters.Ch04_ThirdJetCascades.ThirdJetCascadeFaaDiBruno

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open Paper.Library.JetGeometry.DiscreteDifferences
open Paper.Library.JetGeometry.Jet3Monoid
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Third-Jet Selection Rule, Porteous Gauge & Depth-`L` Cascade (Theorems 3.3, 3.3b) -/

lemma compJet3_selection_rule {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (f : Jet3 V W) (g : Jet3 U V) (u1 u2 u3 : U)
    (h1 : g.J u1 = 0) (h2 : g.J u2 = 0) (hc : f.J (g.C u1 u2 u3) = 0) :
    (compJet3 f g).C u1 u2 u3 = f.Q (g.Q u1 u2) (g.J u3) := by
  rw [compJet3_C, h1, h2, hc]
  simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero]

lemma compJet3_pure_quadratic_cascade {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (f : Jet3 V W) (g : Jet3 U V) (u1 u2 u3 : U)
    (hfC : f.C = 0) (hgC : g.C = 0) :
    (compJet3 f g).C u1 u2 u3 =
      f.Q (g.Q u1 u2) (g.J u3) + f.Q (g.Q u1 u3) (g.J u2) + f.Q (g.Q u2 u3) (g.J u1) := by
  rw [compJet3_C, hfC, hgC]
  simp only [LinearMap.zero_apply, map_zero, zero_add, add_zero]

lemma compJet3_porteous_remainder {U V W Z : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℝ U] [Module ℝ V] [Module ℝ W] [Module ℝ Z]
    (l : Jet3 W Z) (Φ : Jet3 V W) (ψ : Jet3 U V) (u1 u2 u3 : U) :
    l.Q ((compJet3 Φ ψ).Q u1 u2) ((compJet3 Φ ψ).J u3) =
      l.Q (Φ.Q (ψ.J u1) (ψ.J u2)) (Φ.J (ψ.J u3)) +
        l.Q (Φ.J (ψ.Q u1 u2)) (Φ.J (ψ.J u3)) := by
  simp only [compJet3_Q, compJet3_J, LinearMap.comp_apply, map_add, LinearMap.add_apply]

lemma compJet3_porteous_fiber_aligned {U V W Z : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℝ U] [Module ℝ V] [Module ℝ W] [Module ℝ Z]
    (l : Jet3 W Z) (Φ : Jet3 V W) (ψ : Jet3 U V) (u1 u2 u3 : U)
    (halign : Φ.J (ψ.Q u1 u2) = 0) :
    l.Q ((compJet3 Φ ψ).Q u1 u2) ((compJet3 Φ ψ).J u3) =
      l.Q (Φ.Q (ψ.J u1) (ψ.J u2)) (Φ.J (ψ.J u3)) := by
  rw [compJet3_porteous_remainder, halign, map_zero, LinearMap.zero_apply, add_zero]

lemma compJet3_porteous_isolated_cascade {U V W Z : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℝ U] [Module ℝ V] [Module ℝ W] [Module ℝ Z]
    (l : Jet3 W Z) (Φ : Jet3 V W) (ψ : Jet3 U V) (u1 u2 u3 : U)
    (h1 : (compJet3 Φ ψ).J u1 = 0) (h2 : (compJet3 Φ ψ).J u2 = 0)
    (hc : l.J ((compJet3 Φ ψ).C u1 u2 u3) = 0)
    (halign : Φ.J (ψ.Q u1 u2) = 0) :
    (compJet3 (compJet3 l Φ) ψ).C u1 u2 u3 =
      l.Q (Φ.Q (ψ.J u1) (ψ.J u2)) (Φ.J (ψ.J u3)) := by
  rw [compJet3_assoc, compJet3_selection_rule l (compJet3 Φ ψ) u1 u2 u3 h1 h2 hc,
    compJet3_porteous_fiber_aligned l Φ ψ u1 u2 u3 halign]

/-- **Theorem 3.3 (Third-Jet Associativity, Pure Cascade Isolation, and Porteous Gauge)**. -/
theorem third_jet_associativity_cascade_and_selection
    {U V W Z : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℝ U] [Module ℝ V] [Module ℝ W] [Module ℝ Z] :
    (∀ (f : Jet3 W Z) (g : Jet3 V W) (h : Jet3 U V),
      compJet3 (compJet3 f g) h = compJet3 f (compJet3 g h)) ∧
    (∀ a : Jet3 U V,
      compJet3 (idJet3 V) a = a ∧ compJet3 a (idJet3 U) = a) ∧
    (∀ (f : Jet3 V W) (g : Jet3 U V) (u1 u2 u3 : U),
      g.J u1 = 0 → g.J u2 = 0 → f.J (g.C u1 u2 u3) = 0 →
      (compJet3 f g).C u1 u2 u3 = f.Q (g.Q u1 u2) (g.J u3)) ∧
    (∀ (f : Jet3 V W) (g : Jet3 U V) (u1 u2 u3 : U),
      f.C = 0 → g.C = 0 →
      (compJet3 f g).C u1 u2 u3 =
        f.Q (g.Q u1 u2) (g.J u3) + f.Q (g.Q u1 u3) (g.J u2) + f.Q (g.Q u2 u3) (g.J u1)) ∧
    (∀ (l : Jet3 W Z) (Φ : Jet3 V W) (ψ : Jet3 U V) (u1 u2 u3 : U),
      Φ.J (ψ.Q u1 u2) = 0 →
      l.Q ((compJet3 Φ ψ).Q u1 u2) ((compJet3 Φ ψ).J u3) =
        l.Q (Φ.Q (ψ.J u1) (ψ.J u2)) (Φ.J (ψ.J u3))) ∧
    (∀ (l : Jet3 W Z) (Φ : Jet3 V W) (ψ : Jet3 U V) (u1 u2 u3 : U),
      (compJet3 Φ ψ).J u1 = 0 → (compJet3 Φ ψ).J u2 = 0 →
      l.J ((compJet3 Φ ψ).C u1 u2 u3) = 0 → Φ.J (ψ.Q u1 u2) = 0 →
      (compJet3 (compJet3 l Φ) ψ).C u1 u2 u3 =
        l.Q (Φ.Q (ψ.J u1) (ψ.J u2)) (Φ.J (ψ.J u3))) :=
  ⟨compJet3_assoc, fun a => ⟨compJet3_id_left a, compJet3_id_right a⟩,
    compJet3_selection_rule, compJet3_pure_quadratic_cascade,
    compJet3_porteous_fiber_aligned, compJet3_porteous_isolated_cascade⟩

/-- **Theorem 3.3b (Depth-`L` Third-Jet Cascade Decomposition & `L + 3 * L.choose 2` Count)**:
1. `jet3ChannelCount L = L + 3 * Nat.choose L 2` (`L` single-layer `C_l` + `3 * L.choose 2` cascades).
2. Prefix/suffix 1-jet propagator factorization `P_{L:l+1} ∘ J_l ∘ P_{l:0} = (chainJet3 L layers).J`.
3. Exact `Fin L` sum expansion of `(chainJet3 L layers).Q`.
4. Exact recursive step of `(chainJet3 (L + 1) layers).C` isolating the `1` top `C` term, the
   `∑ l : Fin L` sum of `3` cross-layer `Q_{L+1}(P Q_l, P u_k)` cascade pairings, and `J_{L+1}(C_≤L)`. -/
theorem depth_L_third_jet_cascade_decomposition
    {V : Type*} [AddCommGroup V] [Module ℝ V] :
    (∀ L : ℕ, jet3ChannelCount L = L + 3 * Nat.choose L 2) ∧
    (∀ (L : ℕ) (layers : Fin L → Jet3 V V) (l : Fin L),
      (jet1Above layers l).comp ((layers l).J.comp (jet1Below layers l)) =
        (chainJet3 L layers).J) ∧
    (∀ (L : ℕ) (layers : Fin L → Jet3 V V) (u1 u2 : V),
      (chainJet3 L layers).Q u1 u2 =
        ∑ l : Fin L,
          jet1Above layers l ((layers l).Q (jet1Below layers l u1) (jet1Below layers l u2))) ∧
    (∀ (L : ℕ) (layers : Fin (L + 1) → Jet3 V V) (u1 u2 u3 : V),
      let lower : Fin L → Jet3 V V := fun i => layers i.castSucc
      let top : Jet3 V V := layers (Fin.last L)
      let P : V →ₗ[ℝ] V := (chainJet3 L lower).J
      (chainJet3 (L + 1) layers).C u1 u2 u3 =
        top.C (P u1) (P u2) (P u3) +
        (∑ l : Fin L,
          (top.Q (jet1Above lower l ((lower l).Q (jet1Below lower l u1) (jet1Below lower l u2))) (P u3) +
           top.Q (jet1Above lower l ((lower l).Q (jet1Below lower l u1) (jet1Below lower l u3))) (P u2) +
           top.Q (jet1Above lower l ((lower l).Q (jet1Below lower l u2) (jet1Below lower l u3))) (P u1))) +
        top.J ((chainJet3 L lower).C u1 u2 u3)) := by
  refine ⟨jet3ChannelCount_eq_choose, jet1Above_comp_J_comp_jet1Below, chainJet3_Q_eq_sum, ?_⟩
  intro L layers u1 u2 u3
  dsimp only
  set lower : Fin L → Jet3 V V := fun i => layers i.castSucc
  set top : Jet3 V V := layers (Fin.last L)
  set P : V →ₗ[ℝ] V := (chainJet3 L lower).J
  change (compJet3 top (chainJet3 L lower)).C u1 u2 u3 = _
  rw [compJet3_C, chainJet3_Q_eq_sum L lower u1 u2,
    chainJet3_Q_eq_sum L lower u1 u3, chainJet3_Q_eq_sum L lower u2 u3]
  have hq : ∀ (f : Fin L → V) (y : V),
      top.Q (∑ l : Fin L, f l) y = ∑ l : Fin L, top.Q (f l) y := fun f y =>
    map_sum (top.Q.flip y) f Finset.univ
  rw [hq _ (P u3), hq _ (P u2), hq _ (P u1), Finset.sum_add_distrib, Finset.sum_add_distrib]
  abel

/-! ## Section 2: Smoothness-Free Discrete Third-Order Faà di Bruno Identity (Theorems 3.4, 3.4b) -/

lemma unconditional_discrete_third_order_faa_di_bruno
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (g : U → V) (f : V → W) (u v w x : U) :
    delta3 (f ∘ g) u v w x =
      delta3 f (delta1 g u x) (delta1 g v x) (delta1 g w x) (g x) +
        delta2 f (delta2 g u v x) (delta1 g w x) (y110 g u v x) +
        delta2 f (delta2 g u w x) (delta1 g v x) (y101 g u w x) +
        delta2 f (delta2 g v w x) (delta1 g u x) (y011 g v w x) +
        delta1 f (delta3 g u v w x) (y111_2 g u v w x) +
        Phi_def f g u v w x := by
  rw [delta3_eq, delta3_eq, Phi_def_eq_raw]
  have hd2 (a b y : V) : delta2 f a b y = f (y + a + b) - f (y + a) - f (y + b) + f y := rfl
  rw [hd2 (delta2 g u v x), hd2 (delta2 g u w x), hd2 (delta2 g v w x)]
  have h1 : g x + delta1 g u x + delta1 g v x + delta1 g w x = y111_1 g u v w x := rfl
  have h2 : g x + delta1 g u x + delta1 g v x = y110 g u v x := rfl
  have h3 : g x + delta1 g u x + delta1 g w x = y101 g u w x := rfl
  have h4 : g x + delta1 g v x + delta1 g w x = y011 g v w x := rfl
  have hu : g x + delta1 g u x = g (x + u) := by unfold delta1; abel
  have hv : g x + delta1 g v x = g (x + v) := by unfold delta1; abel
  have hw : g x + delta1 g w x = g (x + w) := by unfold delta1; abel
  have huv : y110 g u v x + delta2 g u v x = g (x + u + v) := by
    unfold y110 y11_tilde delta2 delta1; abel
  have huw : y101 g u w x + delta2 g u w x = g (x + u + w) := by
    unfold y101 y11_tilde delta2 delta1; abel
  have hvw : y011 g v w x + delta2 g v w x = g (x + v + w) := by
    unfold y011 y11_tilde delta2 delta1; abel
  have huv_w : y110 g u v x + delta2 g u v x + delta1 g w x = y111_1 g u v w x + delta2 g u v x :=
    by unfold y110 y111_1 y11_tilde; abel
  have huw_v : y101 g u w x + delta2 g u w x + delta1 g v x = y111_1 g u v w x + delta2 g u w x :=
    by unfold y101 y111_1 y11_tilde; abel
  have hvw_u : y011 g v w x + delta2 g v w x + delta1 g u x = y111_1 g u v w x + delta2 g v w x :=
    by unfold y011 y111_1 y11_tilde; abel
  have h110_w : y110 g u v x + delta1 g w x = y111_1 g u v w x := by
    unfold y110 y111_1 y11_tilde; abel
  have h101_v : y101 g u w x + delta1 g v x = y111_1 g u v w x := by
    unfold y101 y111_1 y11_tilde; abel
  have h011_u : y011 g v w x + delta1 g u x = y111_1 g u v w x := by
    unfold y011 y111_1 y11_tilde; abel
  have htop : y111_2 g u v w x + delta3 g u v w x = g (x + u + v + w) := by
    rw [← sub_y111_2_eq_delta3]; abel
  have hd1_top : delta1 f (delta3 g u v w x) (y111_2 g u v w x) =
      f (g (x + u + v + w)) - f (y111_2 g u v w x) := by unfold delta1; rw [htop]
  rw [hd1_top, h1, h2, h3, h4, hu, hv, hw, huv_w, huw_v, hvw_u, huv, huw, hvw,
    h110_w, h101_v, h011_u]
  simp only [Function.comp_apply]; abel

lemma discrete_third_order_faa_di_bruno
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W]
    (g : U → V) (f : V → W) (u v w x : U) (S : V →ₗ[ℝ] W)
    (hS : S (g (x + u + v + w) - y111_2 g u v w x) =
      f (g (x + u + v + w)) - f (y111_2 g u v w x)) :
    delta3 (f ∘ g) u v w x =
      delta3 f (delta1 g u x) (delta1 g v x) (delta1 g w x) (g x) +
        delta2 f (delta2 g u v x) (delta1 g w x) (y110 g u v x) +
        delta2 f (delta2 g u w x) (delta1 g v x) (y101 g u w x) +
        delta2 f (delta2 g v w x) (delta1 g u x) (y011 g v w x) +
        S (delta3 g u v w x) +
        Phi_def f g u v w x := by
  rw [unconditional_discrete_third_order_faa_di_bruno g f u v w x,
    ← sub_y111_2_eq_delta3 g u v w x, hS]
  have htop : y111_2 g u v w x + (g (x + u + v + w) - y111_2 g u v w x) = g (x + u + v + w) := by
    abel
  unfold delta1; rw [htop]

lemma discrete_third_order_selection_rule
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W]
    (g : U → V) (f : V → W) (u v w x : U) (S : V →ₗ[ℝ] W)
    (hS : S (g (x + u + v + w) - y111_2 g u v w x) =
      f (g (x + u + v + w)) - f (y111_2 g u v w x))
    (hu1 : delta1 g u x = 0) (hv1 : delta1 g v x = 0)
    (huw : delta2 g u w x = 0) (hvw : delta2 g v w x = 0)
    (hS0 : S (delta3 g u v w x) = 0) :
    delta3 (f ∘ g) u v w x = delta2 f (delta2 g u v x) (delta1 g w x) (g x) := by
  rw [discrete_third_order_faa_di_bruno g f u v w x S hS]
  have hy110 : y110 g u v x = g x := by
    unfold y110 y11_tilde; rw [hu1, hv1, add_zero, add_zero]
  have hphi : Phi_def f g u v w x = 0 := by
    unfold Phi_def; rw [huw, hvw, delta2_zero_right, delta2_zero_right, add_zero]
  rw [hu1, hv1, huw, hvw, hS0, hy110, hphi]
  rw [delta3_zero_left, delta2_zero_left, delta2_zero_left]
  simp only [zero_add, add_zero]

/-- **Theorem 3.4 (Smoothness-Free Discrete Third-Order Faà di Bruno & Selection Rule)**. -/
theorem discrete_third_order_faa_di_bruno_and_selection
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W]
    (g : U → V) (f : V → W) (u v w x : U) (S : V →ₗ[ℝ] W)
    (hS : S (g (x + u + v + w) - y111_2 g u v w x) =
      f (g (x + u + v + w)) - f (y111_2 g u v w x)) :
    (delta3 (f ∘ g) u v w x =
      delta3 f (delta1 g u x) (delta1 g v x) (delta1 g w x) (g x) +
        delta2 f (delta2 g u v x) (delta1 g w x) (y110 g u v x) +
        delta2 f (delta2 g u w x) (delta1 g v x) (y101 g u w x) +
        delta2 f (delta2 g v w x) (delta1 g u x) (y011 g v w x) +
        S (delta3 g u v w x) +
        Phi_def f g u v w x) ∧
    (delta1 g u x = 0 → delta1 g v x = 0 →
      delta2 g u w x = 0 → delta2 g v w x = 0 → S (delta3 g u v w x) = 0 →
      delta3 (f ∘ g) u v w x = delta2 f (delta2 g u v x) (delta1 g w x) (g x)) :=
  ⟨discrete_third_order_faa_di_bruno g f u v w x S hS,
    discrete_third_order_selection_rule g f u v w x S hS⟩

/-- **Theorem 3.4b (Unconditional Additive-Group Discrete Third-Order Faà di Bruno)**. -/
theorem unconditional_discrete_third_order_faa_di_bruno_and_selection
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (g : U → V) (f : V → W) (u v w x : U) :
    (delta3 (f ∘ g) u v w x =
      delta3 f (delta1 g u x) (delta1 g v x) (delta1 g w x) (g x) +
        delta2 f (delta2 g u v x) (delta1 g w x) (y110 g u v x) +
        delta2 f (delta2 g u w x) (delta1 g v x) (y101 g u w x) +
        delta2 f (delta2 g v w x) (delta1 g u x) (y011 g v w x) +
        delta1 f (delta3 g u v w x) (y111_2 g u v w x) +
        Phi_def f g u v w x) ∧
    (delta1 g u x = 0 → delta1 g v x = 0 →
      delta2 g u w x = 0 → delta2 g v w x = 0 → delta3 g u v w x = 0 →
      delta3 (f ∘ g) u v w x = delta2 f (delta2 g u v x) (delta1 g w x) (g x)) := by
  have hmain := unconditional_discrete_third_order_faa_di_bruno g f u v w x
  refine ⟨hmain, ?_⟩
  intro hu1 hv1 huw hvw hd3
  rw [hmain]
  have hy110 : y110 g u v x = g x := by
    unfold y110 y11_tilde; rw [hu1, hv1, add_zero, add_zero]
  have hphi : Phi_def f g u v w x = 0 := by
    unfold Phi_def; rw [huw, hvw, delta2_zero_right, delta2_zero_right, add_zero]
  have hd1_0 : delta1 f (0 : V) (y111_2 g u v w x) = 0 := by
    unfold delta1; simp only [add_zero, sub_self]
  rw [hu1, hv1, huw, hvw, hd3, hd1_0, hy110, hphi]
  rw [delta3_zero_left, delta2_zero_left, delta2_zero_left]
  simp only [zero_add, add_zero]

end
end
end Paper.Chapters.Ch04_ThirdJetCascades.ThirdJetCascadeFaaDiBruno
